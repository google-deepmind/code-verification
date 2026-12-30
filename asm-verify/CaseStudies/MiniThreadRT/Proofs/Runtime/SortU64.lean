/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Runtime.PureHelpers
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.Steps

import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import Iris.BI.DerivedLaws

/-!
# Placement-Generic `MtWpUnified` Specifications of `mt_merge_u64` and `mt_sort_u64`

Proves:
- `mt_merge_u64_spec`: out-of-place merge of two `uint64_t` arrays over arbitrary read fractions
  `dqL dqR : DFrac` and exclusive `.own 1` destination, zero stack usage.
- `mt_sort_u64_spec`: recursive merge sort on a `uint64_t` array using scratch buffer `tmp` and
  `stkCap ≥ sortStackNeed xs.length` bytes of 16-byte-aligned stack space, proved by strong
  induction on `xs.length` composing `mt_merge_u64_spec`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Runtime

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs subPState)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open Iris Iris.BI

/-! ## 1. Generic Stepping, Continuation, & Stack Helpers -/

private theorem mod4_add {pc off : BitVec 64}
    (h1 : pc.toNat % 4 = 0) (h2 : off.toNat % 4 = 0) :
    (pc + off).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; omega

private theorem mod16_sub64 {sp : BitVec 64} (h : sp.toNat % 16 = 0) :
    (sp + 0xffffffffffffffc0#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_add]
  have h1 : (0xffffffffffffffc0#64 : BitVec 64).toNat = 18446744073709551552 := rfl
  rw [h1]; omega

private theorem step_pure_ws {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc pc' : BitVec 64}
    {ws : List (BitVec 32)} {i : Nat} {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some inst)
    (hpure : isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) fnPc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  have hev : evalPureWord? pc w rb = some (pc', rb') := by
    simp [evalPureWord?, hdec, hpure, heval]
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid rb' -∗ wpModeStop .div prog stop tid E pc'))
    (wpOneStep_evalPureWord halign hev) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, hK⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · exact wand_elim_right

private theorem step_ldr64_regOff_ws {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc ea v : BitVec 64}
    {ws : List (BitVec 32)} {i : Nat} {w : BitVec 32} {rn rm rt : Reg} {dq : DFrac}
    {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.ldr .W64 .W64 false rt (.RegOffset rn rm .UXTX 3)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 3) = ea)
    (hrb' : rb.writeReg64 rt v = rb') :
    iprop(codeWords (Extra := Extra) fnPc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ptsTo64 ea dq v ∗
      (regsOwnAt tid rb' -∗ ptsTo64 ea dq v -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  subst hrb'
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
      wpModeStop .div prog stop tid E (pc + 4#64)))
    (wpOneStep_ldr64_regOff (v := v) (dq := dq) halign hdec hrn hea) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hV, hK⟩⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · mt_start as ⟨⟨hRegs, hV⟩, hK⟩
    mt_specialize hK with hRegs hV; mt_exact hK

private theorem step_str64_regOff_ws {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc ea old val : BitVec 64}
    {ws : List (BitVec 32)} {i : Nat} {w : BitVec 32} {rn rm rt : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.str .W64 rt (.RegOffset rn rm .UXTX 3)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 3) = ea)
    (hval : rb.readReg64 rt = val) :
    iprop(codeWords (Extra := Extra) fnPc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) val -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  subst hval
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
      wpModeStop .div prog stop tid E (pc + 4#64)))
    (wpOneStep_str64_regOff (old := old) (r := r) halign hdec hrn hea) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hV, hK⟩⟩⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · mt_start as ⟨⟨hRegs, ⟨hExcl, hV⟩⟩, hK⟩
    mt_specialize hK with hRegs hExcl hV; mt_exact hK

private theorem step_ldr64_postIdx_ws {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc ea off v : BitVec 64}
    {ws : List (BitVec 32)} {i : Nat} {w : BitVec 32} {rn rt : Reg} {dq : DFrac}
    {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.ldr .W64 .W64 false rt (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea)
    (hrb' : (rb.writeReg64 rn (ea + off)).writeReg64 rt v = rb') :
    iprop(codeWords (Extra := Extra) fnPc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ptsTo64 ea dq v ∗
      (regsOwnAt tid rb' -∗ ptsTo64 ea dq v -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  subst hrb'
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
      wpModeStop .div prog stop tid E (pc + 4#64)))
    (wpOneStep_ldr64_postIdx (v := v) (dq := dq) halign hdec hsp hea) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hV, hK⟩⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · mt_start as ⟨⟨hRegs, hV⟩, hK⟩
    mt_specialize hK with hRegs hV; mt_exact hK

private theorem step_str64_postIdx_ws {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc ea off old val : BitVec 64}
    {ws : List (BitVec 32)} {i : Nat} {w : BitVec 32} {rn rt : Reg}
    {rb rb' : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.str .W64 rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea)
    (hval : rb.readReg64 rt = val) (hrb' : rb.writeReg64 rn (ea + off) = rb') :
    iprop(codeWords (Extra := Extra) fnPc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
      (regsOwnAt tid rb' -∗ exclMonAt tid none -∗
        ptsTo64 ea (.own 1) val -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  subst hval; subst hrb'
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid (rb.writeReg64 rn (ea + off)) -∗ exclMonAt tid none -∗
      ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗ wpModeStop .div prog stop tid E (pc + 4#64)))
    (wpOneStep_str64_postIdx (old := old) (r := r) halign hdec hrn hea) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hV, hK⟩⟩⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · mt_start as ⟨⟨hRegs, ⟨hExcl, hV⟩⟩, hK⟩
    mt_specialize hK with hRegs hExcl hV; mt_exact hK

private theorem step_str64_preIdx_ws {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc ea off old val : BitVec 64}
    {ws : List (BitVec 32)} {i : Nat} {w : BitVec 32} {rn rt : Reg}
    {rb rb' : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.str .W64 rt (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea)
    (hval : rb.readReg64 rt = val) (hrb' : rb.writeReg64 rn ea = rb') :
    iprop(codeWords (Extra := Extra) fnPc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
      (regsOwnAt tid rb' -∗ exclMonAt tid none -∗
        ptsTo64 ea (.own 1) val -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  subst hval; subst hrb'
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗
      ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗ wpModeStop .div prog stop tid E (pc + 4#64)))
    (wpOneStep_str64_preIdx (old := old) (r := r) halign hdec hsp hea) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hV, hK⟩⟩⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · mt_start as ⟨⟨hRegs, ⟨hExcl, hV⟩⟩, hK⟩
    mt_specialize hK with hRegs hExcl hV; mt_exact hK

private theorem step_stp64_offset_ws {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc ea off old1 old2 val1 val2 : BitVec 64}
    {ws : List (BitVec 32)} {i : Nat} {w : BitVec 32} {rn rt1 rt2 : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea)
    (hv1 : rb.readReg64 rt1 = val1) (hv2 : rb.readReg64 rt2 = val2) :
    iprop(codeWords (Extra := Extra) fnPc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗
        ptsTo64 ea (.own 1) val1 -∗
        ptsTo64 (ea + 8#64) (.own 1) val2 -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  subst hv1; subst hv2
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗
      ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗
      ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
      wpModeStop .div prog stop tid E (pc + 4#64)))
    (wpOneStep_stp64_offset (old1 := old1) (old2 := old2) (r := r) halign hdec hsp hea) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hV1, ⟨hV2, hK⟩⟩⟩⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · mt_start as ⟨⟨hRegs, ⟨hExcl, ⟨hV1, hV2⟩⟩⟩, hK⟩
    mt_specialize hK with hRegs hExcl hV1 hV2; mt_exact hK

private theorem step_ldp64_offset_ws {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc ea off v1 v2 : BitVec 64}
    {ws : List (BitVec 32)} {i : Nat} {w : BitVec 32} {rn rt1 rt2 : Reg} {dq : DFrac}
    {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea)
    (hrb' : (rb.writeReg64 rt1 v1).writeReg64 rt2 v2 = rb') :
    iprop(codeWords (Extra := Extra) fnPc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
      (regsOwnAt tid rb' -∗
        ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  subst hrb'
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
      ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗
      wpModeStop .div prog stop tid E (pc + 4#64)))
    (wpOneStep_ldp64_offset (v1 := v1) (v2 := v2) (dq := dq) halign hdec hsp hea) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hV1, ⟨hV2, hK⟩⟩⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · mt_start as ⟨⟨hRegs, ⟨hV1, hV2⟩⟩, hK⟩
    mt_specialize hK with hRegs hV1 hV2; mt_exact hK

private theorem forget_excl_wpStop {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {r : ExclRes} :
    iprop(exclMonAt (Extra := Extra) tid r ∗
      (exclMonAt tid none -∗ wpStop prog stop tid E pc)) ⊢
      wpStop prog stop tid E pc :=
  (sep_mono exclMonAt_forget .rfl).trans
    (bupd_frame_right.trans ((bupd_mono wand_elim_right).trans bupd_wpStop))

private theorem rewrite_hyp_wp {Extra : Nat → Iris.GFunctor} {P Q R : MtIPropFor Extra}
    (h : P = Q) : iprop(P ∗ (Q -∗ R)) ⊢ R := by
  rw [h]; exact wand_elim_right

private theorem zero_or_shl0 (x : BitVec 64) : 0#64 ||| (x <<< 0) = x := by
  rw [BitVec.zero_or]; bv_omega

private theorem apply_pure_k3 {Extra : Nat → Iris.GFunctor}
    {P : Prop} {A B C Q : MtIPropFor Extra} (hp : P) :
    iprop((⌜P⌝ -∗ A -∗ B -∗ C -∗ Q) ∗ A ∗ B ∗ C) ⊢ Q := by
  have h1 : iprop(⌜P⌝ -∗ A -∗ B -∗ C -∗ Q) ⊢ iprop(A -∗ B -∗ C -∗ Q) :=
    emp_sep.mpr.trans ((sep_mono (pure_intro hp) .rfl).trans wand_elim_right)
  refine (sep_mono h1 .rfl).trans ?_
  mt_start as ⟨hK, ⟨hA, ⟨hB, hC⟩⟩⟩
  mt_specialize hK with hA hB hC; mt_exact hK

private theorem apply_pure_k4 {Extra : Nat → Iris.GFunctor}
    {P : Prop} {A B C D Q : MtIPropFor Extra} (hp : P) :
    iprop((⌜P⌝ -∗ A -∗ B -∗ C -∗ D -∗ Q) ∗ A ∗ B ∗ C ∗ D) ⊢ Q := by
  have h1 : iprop(⌜P⌝ -∗ A -∗ B -∗ C -∗ D -∗ Q) ⊢ iprop(A -∗ B -∗ C -∗ D -∗ Q) :=
    emp_sep.mpr.trans ((sep_mono (pure_intro hp) .rfl).trans wand_elim_right)
  refine (sep_mono h1 .rfl).trans ?_
  mt_start as ⟨hK, ⟨hA, ⟨hB, ⟨hC, hD⟩⟩⟩⟩
  mt_specialize hK with hA hB hC hD; mt_exact hK

private theorem apply_pure_k5 {Extra : Nat → Iris.GFunctor}
    {P : Prop} {A B C D E Q : MtIPropFor Extra} (hp : P) :
    iprop((⌜P⌝ -∗ A -∗ B -∗ C -∗ D -∗ E -∗ Q) ∗ A ∗ B ∗ C ∗ D ∗ E) ⊢ Q := by
  have h1 : iprop(⌜P⌝ -∗ A -∗ B -∗ C -∗ D -∗ E -∗ Q) ⊢ iprop(A -∗ B -∗ C -∗ D -∗ E -∗ Q) :=
    emp_sep.mpr.trans ((sep_mono (pure_intro hp) .rfl).trans wand_elim_right)
  refine (sep_mono h1 .rfl).trans ?_
  mt_start as ⟨hK, ⟨hA, ⟨hB, ⟨hC, ⟨hD, hE⟩⟩⟩⟩⟩
  mt_specialize hK with hA hB hC hD hE; mt_exact hK

private theorem shift_lsl3_ofNat {n : Nat} (h : 8 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< 3) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-! ## 2. Part A: `mt_merge_u64` Loop & Tail Helpers -/

/-- Left-tail copy loop (`+0x64 .. +0x70` -> `+0x74`): copies `rem` (`rem ≠ []`) from `x12`
    into `x9`, decrementing `x11` to `0`. -/
private theorem merge_copy_loop_left {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc : BitVec 64} {dqL : DFrac}
    (halign : fnPc.toNat % 4 = 0) :
    ∀ (rem dstRem : List (BitVec 64)) (dstPtr srcPtr : BitVec 64) (rb : MachineRegs) (r : ExclRes),
      rem ≠ [] →
      dstRem.length = rem.length →
      8 * rem.length < 2 ^ 64 →
      rb.x9 = dstPtr →
      rb.x11 = BitVec.ofNat 64 rem.length →
      rb.x12 = srcPtr →
      iprop(codeWords (Extra := Extra) fnPc mtMergeU64Words ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToU64sRaw dstPtr (.own 1) dstRem ∗ ptsToU64sRaw srcPtr dqL rem ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.x0 = rb.x0 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
               rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧ PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToU64sRaw dstPtr (.own 1) rem -∗ ptsToU64sRaw srcPtr dqL rem -∗
              wpStop prog stop tid E (fnPc + 0x74#64))) ⊢
        wpStop prog stop tid E (fnPc + 0x64#64) := by
  intro rem
  induction rem with
  | nil => intro _ _ _ _ _ hne; exact False.elim (hne rfl)
  | cons x rest ih =>
    intro dstRem dstPtr srcPtr rb r _ hlen hbound hx9 hx11 hx12
    cases dstRem with
    | nil => simp at hlen
    | cons d0 dstTail =>
      have hlen_t : dstTail.length = rest.length := by simp at hlen; omega
      rw [ptsToU64sRaw_cons dstPtr (.own 1) d0 dstTail (by simp at hbound ⊢; omega),
          ptsToU64sRaw_cons dstPtr (.own 1) x rest (by simp at hbound ⊢; omega),
          ptsToU64sRaw_cons srcPtr dqL x rest (by simp at hbound ⊢; omega)]
      mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨⟨hD0, hDT⟩, ⟨⟨hX, hXT⟩, hK⟩⟩⟩⟩⟩⟩
      -- +64: ldr x13, [x12], #8
      have hdec25 : Arm64.decode 0xf840858d#32 =
          some (.ldr .W64 .W64 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 8#64)) := by decide
      let r25 : MachineRegs := { rb with x12 := srcPtr + 8#64, x13 := x }
      mt_apply (step_ldr64_postIdx_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 25) (ea := srcPtr) (v := x) (dq := dqL)
        (rb := rb) (rb' := r25) (mod4_add halign (by decide)) rfl rfl hdec25 (by intro h; cases h)
        (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx12)
        (by rw [show rb.writeReg64 (.gpr 12#5) (srcPtr + 8#64) = { rb with x12 := srcPtr + 8#64 } from rfl]; rfl))
      mt_frame; mt_intro hRegs hX
      -- +68: subs x11, x11, #1
      have hdec26 : Arm64.decode 0xf100056b#32 =
          some (.addSubImm .W64 .SUBS (.gpr 11#5) (.gpr 11#5) 1#12 false) := by decide
      let r26 : MachineRegs := { r25 with x11 := BitVec.ofNat 64 rest.length, pstate := subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64 }
      have heval26 : AtomSep.evalPureInstr? (fnPc + 0x68#64)
          (.addSubImm .W64 .SUBS (.gpr 11#5) (.gpr 11#5) 1#12 false) r25 =
          some (fnPc + 0x6c#64, r26) := by
        have hpc : fnPc + 0x68#64 + 4#64 = fnPc + 0x6c#64 := by bv_omega
        have hv1 : r25.x11 - 1#64 = BitVec.ofNat 64 rest.length := by
          change rb.x11 - 1#64 = _; rw [hx11]; simp only [List.length_cons]; bv_omega
        have hv2 : subPState r25.x11 1#64 = subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64 := by
          change subPState rb.x11 1#64 = _; rw [hx11]; simp only [List.length_cons]
        change some (fnPc + 0x68#64 + 4#64,
          { r25 with x11 := r25.x11 - 1#64, pstate := subPState r25.x11 1#64 }) =
          some (fnPc + 0x6c#64, r26)
        rw [hpc, hv1, hv2]
      rw [show fnPc + 0x64#64 + 4#64 = fnPc + 0x68#64 by bv_omega]
      mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 26) (mod4_add halign (by decide)) rfl rfl hdec26 rfl heval26)
      mt_frame; mt_intro hRegs
      -- +6c: str x13, [x9], #8
      have hdec27 : Arm64.decode 0xf800852d#32 =
          some (.str .W64 (.gpr 13#5) (.PostIndex (.gpr 9#5) 8#64)) := by decide
      let r27 : MachineRegs := { r26 with x9 := dstPtr + 8#64 }
      mt_apply (step_str64_postIdx_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 27) (ea := dstPtr) (old := d0) (val := x)
        (rb := r26) (rb' := r27) (r := r) (mod4_add halign (by decide)) rfl rfl hdec27 (by decide)
        (by change rb.x9 = dstPtr; exact hx9) rfl rfl)
      mt_frame; mt_intro hRegs hExcl hD0
      -- +70: b.ne 0x64
      have hdec28 : Arm64.decode 0x54ffffa1#32 = some (.bCond .NE 0xfffffffffffffff4#64) := by decide
      rw [show fnPc + 0x6c#64 + 4#64 = fnPc + 0x70#64 by bv_omega]
      cases rest with
      | nil =>
        have hdst_nil : dstTail = [] := List.eq_nil_of_length_eq_zero hlen_t
        subst hdst_nil
        have hcond : ConditionHolds .NE r27.pstate = false := by
          change ConditionHolds .NE (subPState 1#64 1#64) = false; simp
        have heval28 : AtomSep.evalPureInstr? (fnPc + 0x70#64) (.bCond .NE 0xfffffffffffffff4#64) r27 =
            some (fnPc + 0x74#64, r27) := by
          have hpc : fnPc + 0x70#64 + 4#64 = fnPc + 0x74#64 := by bv_omega
          simp [AtomSep.evalPureInstr?, hcond, hpc]
        mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 28) (mod4_add halign (by decide)) rfl rfl hdec28 rfl heval28)
        mt_frame; mt_intro hRegs
        mt_specialize hK with %r27
        have hPost : r27.x0 = rb.x0 ∧ r27.x3 = rb.x3 ∧ r27.x4 = rb.x4 ∧
            r27.x8 = rb.x8 ∧ r27.x10 = rb.x10 ∧ PreservesCalleeRegs rb r27 :=
          ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        mt_apply (apply_pure_k4 hPost)
        mt_frame
      | cons x2 rest2 =>
        have hcond : ConditionHolds .NE r27.pstate = true := by
          change ConditionHolds .NE (subPState (BitVec.ofNat 64 (rest2.length + 2)) 1#64) = true
          simp only [AtomSep.conditionHolds_NE_subPState, bne_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by simp at hbound; omega)] at this; omega
        have heval28 : AtomSep.evalPureInstr? (fnPc + 0x70#64) (.bCond .NE 0xfffffffffffffff4#64) r27 =
            some (fnPc + 0x64#64, r27) := by
          have hpc : fnPc + 0x70#64 + 0xfffffffffffffff4#64 = fnPc + 0x64#64 := by bv_omega
          simp [AtomSep.evalPureInstr?, hcond, hpc]
        mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 28) (mod4_add halign (by decide)) rfl rfl hdec28 rfl heval28)
        mt_frame; mt_intro hRegs
        mt_apply (ih dstTail (dstPtr + 8#64) (srcPtr + 8#64) r27 none (by simp)
          hlen_t (by simp at hbound ⊢; omega) rfl rfl rfl)
        mt_frame; mt_intro %rbF %hF hRegsF hExclF hDTF hXTF
        mt_specialize hK with %rbF
        have hPost : rbF.x0 = rb.x0 ∧ rbF.x3 = rb.x3 ∧ rbF.x4 = rb.x4 ∧
            rbF.x8 = rb.x8 ∧ rbF.x10 = rb.x10 ∧ PreservesCalleeRegs rb rbF :=
          ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1,
           PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
             hF.2.2.2.2.2⟩
        mt_apply (apply_pure_k4 hPost)
        mt_frame

/-- Right-tail copy loop (`+0x88 .. +0x94` -> `+0x98`): copies `rem` (`rem ≠ []`) from `x8`
    into `x9`, decrementing `x10` to `0`. -/
private theorem merge_copy_loop_right {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc : BitVec 64} {dqR : DFrac}
    (halign : fnPc.toNat % 4 = 0) :
    ∀ (rem dstRem : List (BitVec 64)) (dstPtr srcPtr : BitVec 64) (rb : MachineRegs) (r : ExclRes),
      rem ≠ [] →
      dstRem.length = rem.length →
      8 * rem.length < 2 ^ 64 →
      rb.x8 = srcPtr →
      rb.x9 = dstPtr →
      rb.x10 = BitVec.ofNat 64 rem.length →
      iprop(codeWords (Extra := Extra) fnPc mtMergeU64Words ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToU64sRaw dstPtr (.own 1) dstRem ∗ ptsToU64sRaw srcPtr dqR rem ∗
            (∀ rb' : MachineRegs,
              ⌜PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToU64sRaw dstPtr (.own 1) rem -∗ ptsToU64sRaw srcPtr dqR rem -∗
              wpStop prog stop tid E (fnPc + 0x98#64))) ⊢
        wpStop prog stop tid E (fnPc + 0x88#64) := by
  intro rem
  induction rem with
  | nil => intro _ _ _ _ _ hne; exact False.elim (hne rfl)
  | cons y rest ih =>
    intro dstRem dstPtr srcPtr rb r _ hlen hbound hx8 hx9 hx10
    cases dstRem with
    | nil => simp at hlen
    | cons d0 dstTail =>
      have hlen_t : dstTail.length = rest.length := by simp at hlen; omega
      rw [ptsToU64sRaw_cons dstPtr (.own 1) d0 dstTail (by simp at hbound ⊢; omega),
          ptsToU64sRaw_cons dstPtr (.own 1) y rest (by simp at hbound ⊢; omega),
          ptsToU64sRaw_cons srcPtr dqR y rest (by simp at hbound ⊢; omega)]
      mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨⟨hD0, hDT⟩, ⟨⟨hY, hYT⟩, hK⟩⟩⟩⟩⟩⟩
      -- +88: ldr x11, [x8], #8
      have hdec34 : Arm64.decode 0xf840850b#32 =
          some (.ldr .W64 .W64 false (.gpr 11#5) (.PostIndex (.gpr 8#5) 8#64)) := by decide
      let r34 : MachineRegs := { rb with x8 := srcPtr + 8#64, x11 := y }
      mt_apply (step_ldr64_postIdx_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 34) (ea := srcPtr) (v := y) (dq := dqR)
        (rb := rb) (rb' := r34) (mod4_add halign (by decide)) rfl rfl hdec34 (by intro h; cases h)
        (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx8)
        (by rw [show rb.writeReg64 (.gpr 8#5) (srcPtr + 8#64) = { rb with x8 := srcPtr + 8#64 } from rfl]; rfl))
      mt_frame; mt_intro hRegs hY
      -- +8c: subs x10, x10, #1
      have hdec35 : Arm64.decode 0xf100054a#32 =
          some (.addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 1#12 false) := by decide
      let r35 : MachineRegs := { r34 with x10 := BitVec.ofNat 64 rest.length, pstate := subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64 }
      have heval35 : AtomSep.evalPureInstr? (fnPc + 0x8c#64)
          (.addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 1#12 false) r34 =
          some (fnPc + 0x90#64, r35) := by
        have hpc : fnPc + 0x8c#64 + 4#64 = fnPc + 0x90#64 := by bv_omega
        have hv1 : r34.x10 - 1#64 = BitVec.ofNat 64 rest.length := by
          change rb.x10 - 1#64 = _; rw [hx10]; simp only [List.length_cons]; bv_omega
        have hv2 : subPState r34.x10 1#64 = subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64 := by
          change subPState rb.x10 1#64 = _; rw [hx10]; simp only [List.length_cons]
        change some (fnPc + 0x8c#64 + 4#64,
          { r34 with x10 := r34.x10 - 1#64, pstate := subPState r34.x10 1#64 }) =
          some (fnPc + 0x90#64, r35)
        rw [hpc, hv1, hv2]
      rw [show fnPc + 0x88#64 + 4#64 = fnPc + 0x8c#64 by bv_omega]
      mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 35) (mod4_add halign (by decide)) rfl rfl hdec35 rfl heval35)
      mt_frame; mt_intro hRegs
      -- +90: str x11, [x9], #8
      have hdec36 : Arm64.decode 0xf800852b#32 =
          some (.str .W64 (.gpr 11#5) (.PostIndex (.gpr 9#5) 8#64)) := by decide
      let r36 : MachineRegs := { r35 with x9 := dstPtr + 8#64 }
      mt_apply (step_str64_postIdx_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 36) (ea := dstPtr) (old := d0) (val := y)
        (rb := r35) (rb' := r36) (r := r) (mod4_add halign (by decide)) rfl rfl hdec36 (by decide)
        (by change rb.x9 = dstPtr; exact hx9) rfl rfl)
      mt_frame; mt_intro hRegs hExcl hD0
      -- +94: b.ne 0x88
      have hdec37 : Arm64.decode 0x54ffffa1#32 = some (.bCond .NE 0xfffffffffffffff4#64) := by decide
      rw [show fnPc + 0x90#64 + 4#64 = fnPc + 0x94#64 by bv_omega]
      cases rest with
      | nil =>
        have hdst_nil : dstTail = [] := List.eq_nil_of_length_eq_zero hlen_t
        subst hdst_nil
        have hcond : ConditionHolds .NE r36.pstate = false := by
          change ConditionHolds .NE (subPState 1#64 1#64) = false; simp
        have heval37 : AtomSep.evalPureInstr? (fnPc + 0x94#64) (.bCond .NE 0xfffffffffffffff4#64) r36 =
            some (fnPc + 0x98#64, r36) := by
          have hpc : fnPc + 0x94#64 + 4#64 = fnPc + 0x98#64 := by bv_omega
          simp [AtomSep.evalPureInstr?, hcond, hpc]
        mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 37) (mod4_add halign (by decide)) rfl rfl hdec37 rfl heval37)
        mt_frame; mt_intro hRegs
        mt_specialize hK with %r36
        have hPost : PreservesCalleeRegs rb r36 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        mt_apply (apply_pure_k4 hPost)
        mt_frame
      | cons y2 rest2 =>
        have hcond : ConditionHolds .NE r36.pstate = true := by
          change ConditionHolds .NE (subPState (BitVec.ofNat 64 (rest2.length + 2)) 1#64) = true
          simp only [AtomSep.conditionHolds_NE_subPState, bne_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by simp at hbound; omega)] at this; omega
        have heval37 : AtomSep.evalPureInstr? (fnPc + 0x94#64) (.bCond .NE 0xfffffffffffffff4#64) r36 =
            some (fnPc + 0x88#64, r36) := by
          have hpc : fnPc + 0x94#64 + 0xfffffffffffffff4#64 = fnPc + 0x88#64 := by bv_omega
          simp [AtomSep.evalPureInstr?, hcond, hpc]
        mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 37) (mod4_add halign (by decide)) rfl rfl hdec37 rfl heval37)
        mt_frame; mt_intro hRegs
        mt_apply (ih dstTail (dstPtr + 8#64) (srcPtr + 8#64) r36 none (by simp)
          hlen_t (by simp at hbound ⊢; omega) rfl rfl rfl)
        mt_frame; mt_intro %rbF %hF hRegsF hExclF hDTF hYTF
        mt_specialize hK with %rbF
        have hPost : PreservesCalleeRegs rb rbF :=
          PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF
        mt_apply (apply_pure_k4 hPost)
        mt_frame

/-- Right-tail entry (`+0x78 .. +0x98` -> `rb.x30`): copies `rRem` from `right + 8*j` to
    `dst + 8*k` and returns via `ret`. -/
private theorem merge_tail_right {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc dst right : BitVec 64} {dqR : DFrac}
    (halign : fnPc.toNat % 4 = 0)
    {j k : Nat} {rRem dstRem : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (hlen : dstRem.length = rRem.length)
    (hboundR : 8 * (j + rRem.length) < 2 ^ 64)
    (hboundK : 8 * (k + rRem.length) < 2 ^ 64)
    (hx0 : rb.x0 = dst) (hx3 : rb.x3 = right)
    (hx4 : rb.x4 = BitVec.ofNat 64 (j + rRem.length))
    (hx8 : rb.x8 = BitVec.ofNat 64 j)
    (hx9 : rb.x9 = BitVec.ofNat 64 k) :
    iprop(codeWords (Extra := Extra) fnPc mtMergeU64Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * k)) (.own 1) dstRem ∗
          ptsToU64sRaw (right + BitVec.ofNat 64 (8 * j)) dqR rRem ∗
          (∀ rb' : MachineRegs,
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * k)) (.own 1) rRem -∗
            ptsToU64sRaw (right + BitVec.ofNat 64 (8 * j)) dqR rRem -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E (fnPc + 0x78#64) := by
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hDst, ⟨hR, hK⟩⟩⟩⟩⟩⟩
  -- +78: subs x10, x4, x8
  have hdec30 : Arm64.decode 0xeb08008a#32 =
      some (.addSubShift .W64 .SUBS (.gpr 10#5) (.gpr 4#5) (.gpr 8#5) .LSL 0) := by decide
  let r30 : MachineRegs := { rb with x10 := BitVec.ofNat 64 rRem.length, pstate := subPState (BitVec.ofNat 64 (j + rRem.length)) (BitVec.ofNat 64 j) }
  have heval30 : AtomSep.evalPureInstr? (fnPc + 0x78#64)
      (.addSubShift .W64 .SUBS (.gpr 10#5) (.gpr 4#5) (.gpr 8#5) .LSL 0) rb =
      some (fnPc + 0x7c#64, r30) := by
    have hpc : fnPc + 0x78#64 + 4#64 = fnPc + 0x7c#64 := by bv_omega
    have hv1 : rb.x4 - (rb.x8 <<< 0) = BitVec.ofNat 64 rRem.length := by rw [hx4, hx8]; bv_omega
    have hv2 : subPState rb.x4 (rb.x8 <<< 0) = subPState (BitVec.ofNat 64 (j + rRem.length)) (BitVec.ofNat 64 j) := by
      have hsh : rb.x8 <<< 0 = BitVec.ofNat 64 j := by rw [hx8]; bv_omega
      rw [hx4, hsh]
    change some (fnPc + 0x78#64 + 4#64,
      { rb with x10 := rb.x4 - (rb.x8 <<< 0), pstate := subPState rb.x4 (rb.x8 <<< 0) }) =
      some (fnPc + 0x7c#64, r30)
    rw [hpc, hv1, hv2]
  mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 30) (mod4_add halign (by decide)) rfl rfl hdec30 rfl heval30)
  mt_frame; mt_intro hRegs
  -- +7c: b.ls 0x98
  have hdec31 : Arm64.decode 0x540000e9#32 = some (.bCond .LS 0x1c#64) := by decide
  have hdec38 : Arm64.decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide
  cases rRem with
  | nil =>
    cases dstRem with
    | cons _ _ => simp at hlen
    | nil =>
      have hcond : ConditionHolds .LS r30.pstate = true := by
        change ConditionHolds .LS (subPState (BitVec.ofNat 64 (j + 0)) (BitVec.ofNat 64 j)) = true
        simp
      have heval31 : AtomSep.evalPureInstr? (fnPc + 0x7c#64) (.bCond .LS 0x1c#64) r30 =
          some (fnPc + 0x98#64, r30) := by
        have hpc : fnPc + 0x7c#64 + 0x1c#64 = fnPc + 0x98#64 := by bv_omega
        simp [AtomSep.evalPureInstr?, hcond, hpc]
      mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 31) (mod4_add halign (by decide)) rfl rfl hdec31 rfl heval31)
      mt_frame; mt_intro hRegs
      have heval38 : AtomSep.evalPureInstr? (fnPc + 0x98#64) (.ret (.gpr 30#5)) r30 =
          some (rb.x30, r30) := by
        simp [AtomSep.evalPureInstr?, r30, MachineRegs.readReg64, MachineRegs.readGpr]
      mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 38) (mod4_add halign (by decide)) rfl rfl hdec38 rfl heval38)
      mt_frame; mt_intro hRegs
      mt_apply (forget_excl_wpStop (r := r))
      mt_frame; mt_intro hExcl
      mt_specialize hK with %r30
      have hPost : PreservesCalleeRegs rb r30 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      mt_apply (apply_pure_k4 hPost)
      mt_frame
  | cons y rTail =>
    have hcond : ConditionHolds .LS r30.pstate = false := by
      change ConditionHolds .LS (subPState (BitVec.ofNat 64 (j + (rTail.length + 1))) (BitVec.ofNat 64 j)) = false
      simp only [AtomSep.conditionHolds_LS_subPState, decide_eq_false_iff_not]
      have hlt : j + (rTail.length + 1) < 2 ^ 64 := by simp at hboundR; omega
      bv_omega
    have heval31 : AtomSep.evalPureInstr? (fnPc + 0x7c#64) (.bCond .LS 0x1c#64) r30 =
        some (fnPc + 0x80#64, r30) := by
      have hpc : fnPc + 0x7c#64 + 4#64 = fnPc + 0x80#64 := by bv_omega
      simp [AtomSep.evalPureInstr?, hcond, hpc]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 31) (mod4_add halign (by decide)) rfl rfl hdec31 rfl heval31)
    mt_frame; mt_intro hRegs
    -- +80: add x9, x0, x9, lsl #3
    have hdec32 : Arm64.decode 0x8b090c09#32 =
        some (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 3) := by decide
    let r32 : MachineRegs := { r30 with x9 := dst + BitVec.ofNat 64 (8 * k) }
    have heval32 : AtomSep.evalPureInstr? (fnPc + 0x80#64)
        (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 3) r30 =
        some (fnPc + 0x84#64, r32) := by
      have hpc : fnPc + 0x80#64 + 4#64 = fnPc + 0x84#64 := by bv_omega
      have hv : rb.x0 + (rb.x9 <<< 3) = dst + BitVec.ofNat 64 (8 * k) := by
        rw [hx0, hx9, shift_lsl3_ofNat (n := k) (by simp at hboundK; omega)]
      change some (fnPc + 0x80#64 + 4#64, { r30 with x9 := rb.x0 + (rb.x9 <<< 3) }) =
        some (fnPc + 0x84#64, r32)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 32) (mod4_add halign (by decide)) rfl rfl hdec32 rfl heval32)
    mt_frame; mt_intro hRegs
    -- +84: add x8, x3, x8, lsl #3
    have hdec33 : Arm64.decode 0x8b080c68#32 =
        some (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 3#5) (.gpr 8#5) .LSL 3) := by decide
    let r33 : MachineRegs := { r32 with x8 := right + BitVec.ofNat 64 (8 * j) }
    have heval33 : AtomSep.evalPureInstr? (fnPc + 0x84#64)
        (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 3#5) (.gpr 8#5) .LSL 3) r32 =
        some (fnPc + 0x88#64, r33) := by
      have hpc : fnPc + 0x84#64 + 4#64 = fnPc + 0x88#64 := by bv_omega
      have hv : rb.x3 + (rb.x8 <<< 3) = right + BitVec.ofNat 64 (8 * j) := by
        rw [hx3, hx8, shift_lsl3_ofNat (n := j) (by simp at hboundR; omega)]
      change some (fnPc + 0x84#64 + 4#64, { r32 with x8 := rb.x3 + (rb.x8 <<< 3) }) =
        some (fnPc + 0x88#64, r33)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 33) (mod4_add halign (by decide)) rfl rfl hdec33 rfl heval33)
    mt_frame; mt_intro hRegs
    -- +88..+94: copy loop
    mt_apply (merge_copy_loop_right (dqR := dqR) halign (y :: rTail) dstRem
      (dst + BitVec.ofNat 64 (8 * k)) (right + BitVec.ofNat 64 (8 * j)) r33 r
      (by simp) hlen (by simp at hboundR ⊢; omega) rfl rfl rfl)
    mt_frame; mt_intro %rb1 %h1 hRegs1 hExcl1 hDst1 hR1
    -- +98: ret
    have hx30 : rb1.x30 = rb.x30 := h1.x30_eq
    have heval38 : AtomSep.evalPureInstr? (fnPc + 0x98#64) (.ret (.gpr 30#5)) rb1 =
        some (rb.x30, rb1) := by
      simp [AtomSep.evalPureInstr?, hx30, MachineRegs.readReg64, MachineRegs.readGpr]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 38) (mod4_add halign (by decide)) rfl rfl hdec38 rfl heval38)
    mt_frame; mt_intro hRegs2
    mt_specialize hK with %rb1
    have hPost : PreservesCalleeRegs rb rb1 :=
      PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h1
    mt_apply (apply_pure_k4 hPost)
    mt_frame

/-- Combined tail entry (`+0x4c .. +0x98` -> `rb.x30`): copies `lRem` then `rRem` into
    `dst + 8*(i+j)`, writing `lRem ++ rRem`. -/
private theorem merge_tail_left {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc dst left right : BitVec 64} {dqL dqR : DFrac}
    (halign : fnPc.toNat % 4 = 0)
    {i j : Nat} {lRem rRem dstRem : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (hlen : dstRem.length = lRem.length + rRem.length)
    (hbound : 8 * (i + lRem.length + (j + rRem.length)) < 2 ^ 64)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = left)
    (hx2 : rb.x2 = BitVec.ofNat 64 (i + lRem.length))
    (hx3 : rb.x3 = right)
    (hx4 : rb.x4 = BitVec.ofNat 64 (j + rRem.length))
    (hx8 : rb.x8 = BitVec.ofNat 64 j)
    (hx9 : rb.x9 = BitVec.ofNat 64 (i + j))
    (hx10 : rb.x10 = BitVec.ofNat 64 i) :
    iprop(codeWords (Extra := Extra) fnPc mtMergeU64Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) dstRem ∗
          ptsToU64sRaw (left + BitVec.ofNat 64 (8 * i)) dqL lRem ∗
          ptsToU64sRaw (right + BitVec.ofNat 64 (8 * j)) dqR rRem ∗
          (∀ rb' : MachineRegs,
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) (lRem ++ rRem) -∗
            ptsToU64sRaw (left + BitVec.ofNat 64 (8 * i)) dqL lRem -∗
            ptsToU64sRaw (right + BitVec.ofNat 64 (8 * j)) dqR rRem -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E (fnPc + 0x4c#64) := by
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hDst, ⟨hL, ⟨hR, hK⟩⟩⟩⟩⟩⟩⟩
  -- +4c: subs x11, x2, x10
  have hdec19 : Arm64.decode 0xeb0a004b#32 =
      some (.addSubShift .W64 .SUBS (.gpr 11#5) (.gpr 2#5) (.gpr 10#5) .LSL 0) := by decide
  let r19 : MachineRegs := { rb with x11 := BitVec.ofNat 64 lRem.length, pstate := subPState (BitVec.ofNat 64 (i + lRem.length)) (BitVec.ofNat 64 i) }
  have heval19 : AtomSep.evalPureInstr? (fnPc + 0x4c#64)
      (.addSubShift .W64 .SUBS (.gpr 11#5) (.gpr 2#5) (.gpr 10#5) .LSL 0) rb =
      some (fnPc + 0x50#64, r19) := by
    have hpc : fnPc + 0x4c#64 + 4#64 = fnPc + 0x50#64 := by bv_omega
    have hv1 : rb.x2 - (rb.x10 <<< 0) = BitVec.ofNat 64 lRem.length := by rw [hx2, hx10]; bv_omega
    have hv2 : subPState rb.x2 (rb.x10 <<< 0) = subPState (BitVec.ofNat 64 (i + lRem.length)) (BitVec.ofNat 64 i) := by
      have hsh : rb.x10 <<< 0 = BitVec.ofNat 64 i := by rw [hx10]; bv_omega
      rw [hx2, hsh]
    change some (fnPc + 0x4c#64 + 4#64,
      { rb with x11 := rb.x2 - (rb.x10 <<< 0), pstate := subPState rb.x2 (rb.x10 <<< 0) }) =
      some (fnPc + 0x50#64, r19)
    rw [hpc, hv1, hv2]
  mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 19) (mod4_add halign (by decide)) rfl rfl hdec19 rfl heval19)
  mt_frame; mt_intro hRegs
  -- +50: b.ls 0x78
  have hdec20 : Arm64.decode 0x54000149#32 = some (.bCond .LS 0x28#64) := by decide
  cases lRem with
  | nil =>
    have hcond : ConditionHolds .LS r19.pstate = true := by
      change ConditionHolds .LS (subPState (BitVec.ofNat 64 (i + 0)) (BitVec.ofNat 64 i)) = true
      simp
    have heval20 : AtomSep.evalPureInstr? (fnPc + 0x50#64) (.bCond .LS 0x28#64) r19 =
        some (fnPc + 0x78#64, r19) := by
      have hpc : fnPc + 0x50#64 + 0x28#64 = fnPc + 0x78#64 := by bv_omega
      simp [AtomSep.evalPureInstr?, hcond, hpc]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 20) (mod4_add halign (by decide)) rfl rfl hdec20 rfl heval20)
    mt_frame; mt_intro hRegs
    mt_apply (merge_tail_right (dst := dst) (right := right) (dqR := dqR) halign
      (j := j) (k := i + j) (rRem := rRem) (dstRem := dstRem) (rb := r19) (r := r)
      (by simpa using hlen) (by simp at hbound; omega) (by simp at hbound; omega)
      hx0 hx3 hx4 hx8 hx9)
    mt_frame; mt_intro %rbF %hF hRegsF hExclF hDstF hRF
    mt_specialize hK with %rbF
    have hPost : PreservesCalleeRegs rb rbF :=
      PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF
    mt_apply (apply_pure_k5 hPost)
    mt_frame
  | cons x lTail =>
    have hcond : ConditionHolds .LS r19.pstate = false := by
      change ConditionHolds .LS (subPState (BitVec.ofNat 64 (i + (lTail.length + 1))) (BitVec.ofNat 64 i)) = false
      simp only [AtomSep.conditionHolds_LS_subPState, decide_eq_false_iff_not]
      have hlt : i + (lTail.length + 1) < 2 ^ 64 := by simp at hbound; omega
      bv_omega
    have heval20 : AtomSep.evalPureInstr? (fnPc + 0x50#64) (.bCond .LS 0x28#64) r19 =
        some (fnPc + 0x54#64, r19) := by
      have hpc : fnPc + 0x50#64 + 4#64 = fnPc + 0x54#64 := by bv_omega
      simp [AtomSep.evalPureInstr?, hcond, hpc]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 20) (mod4_add halign (by decide)) rfl rfl hdec20 rfl heval20)
    mt_frame; mt_intro hRegs
    -- +54: add x13, x9, x2
    have hdec21 : Arm64.decode 0x8b02012d#32 =
        some (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 9#5) (.gpr 2#5) .LSL 0) := by decide
    let r21 : MachineRegs := { rb with
      x11 := BitVec.ofNat 64 (lTail.length + 1),
      x13 := BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))),
      pstate := subPState (BitVec.ofNat 64 (i + (lTail.length + 1))) (BitVec.ofNat 64 i) }
    have heval21 : AtomSep.evalPureInstr? (fnPc + 0x54#64)
        (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 9#5) (.gpr 2#5) .LSL 0) r19 =
        some (fnPc + 0x58#64, r21) := by
      have hpc : fnPc + 0x54#64 + 4#64 = fnPc + 0x58#64 := by bv_omega
      have hadd : rb.x9 + (rb.x2 <<< 0) = BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))) := by
        rw [hx9, hx2]; simp only [List.length_cons]; bv_omega
      change some (fnPc + 0x54#64 + 4#64,
        { rb with
          x11 := BitVec.ofNat 64 (lTail.length + 1),
          x13 := rb.x9 + (rb.x2 <<< 0),
          pstate := subPState (BitVec.ofNat 64 (i + (lTail.length + 1))) (BitVec.ofNat 64 i) }) =
        some (fnPc + 0x58#64, r21)
      rw [hpc, hadd]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 21) (mod4_add halign (by decide)) rfl rfl hdec21 rfl heval21)
    mt_frame; mt_intro hRegs
    -- +58: add x9, x0, x9, lsl #3
    have hdec22 : Arm64.decode 0x8b090c09#32 =
        some (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 3) := by decide
    let r22 : MachineRegs := { rb with
      x9 := dst + BitVec.ofNat 64 (8 * (i + j)),
      x11 := BitVec.ofNat 64 (lTail.length + 1),
      x13 := BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))),
      pstate := subPState (BitVec.ofNat 64 (i + (lTail.length + 1))) (BitVec.ofNat 64 i) }
    have heval22 : AtomSep.evalPureInstr? (fnPc + 0x58#64)
        (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 3) r21 =
        some (fnPc + 0x5c#64, r22) := by
      have hpc : fnPc + 0x58#64 + 4#64 = fnPc + 0x5c#64 := by bv_omega
      have hv : rb.x0 + (rb.x9 <<< 3) = dst + BitVec.ofNat 64 (8 * (i + j)) := by
        rw [hx0, hx9, shift_lsl3_ofNat (n := i + j) (by simp at hbound; omega)]
      change some (fnPc + 0x58#64 + 4#64,
        { rb with
          x9 := rb.x0 + (rb.x9 <<< 3),
          x11 := BitVec.ofNat 64 (lTail.length + 1),
          x13 := BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))),
          pstate := subPState (BitVec.ofNat 64 (i + (lTail.length + 1))) (BitVec.ofNat 64 i) }) =
        some (fnPc + 0x5c#64, r22)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 22) (mod4_add halign (by decide)) rfl rfl hdec22 rfl heval22)
    mt_frame; mt_intro hRegs
    -- +5c: add x12, x1, x10, lsl #3
    have hdec23 : Arm64.decode 0x8b0a0c2c#32 =
        some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 1#5) (.gpr 10#5) .LSL 3) := by decide
    let r23 : MachineRegs := { rb with
      x9 := dst + BitVec.ofNat 64 (8 * (i + j)),
      x11 := BitVec.ofNat 64 (lTail.length + 1),
      x12 := left + BitVec.ofNat 64 (8 * i),
      x13 := BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))),
      pstate := subPState (BitVec.ofNat 64 (i + (lTail.length + 1))) (BitVec.ofNat 64 i) }
    have heval23 : AtomSep.evalPureInstr? (fnPc + 0x5c#64)
        (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 1#5) (.gpr 10#5) .LSL 3) r22 =
        some (fnPc + 0x60#64, r23) := by
      have hpc : fnPc + 0x5c#64 + 4#64 = fnPc + 0x60#64 := by bv_omega
      have hv : rb.x1 + (rb.x10 <<< 3) = left + BitVec.ofNat 64 (8 * i) := by
        rw [hx1, hx10, shift_lsl3_ofNat (n := i) (by simp at hbound; omega)]
      change some (fnPc + 0x5c#64 + 4#64,
        { rb with
          x9 := dst + BitVec.ofNat 64 (8 * (i + j)),
          x11 := BitVec.ofNat 64 (lTail.length + 1),
          x12 := rb.x1 + (rb.x10 <<< 3),
          x13 := BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))),
          pstate := subPState (BitVec.ofNat 64 (i + (lTail.length + 1))) (BitVec.ofNat 64 i) }) =
        some (fnPc + 0x60#64, r23)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 23) (mod4_add halign (by decide)) rfl rfl hdec23 rfl heval23)
    mt_frame; mt_intro hRegs
    -- +60: sub x10, x13, x10
    have hdec24 : Arm64.decode 0xcb0a01aa#32 =
        some (.addSubShift .W64 .SUB (.gpr 10#5) (.gpr 13#5) (.gpr 10#5) .LSL 0) := by decide
    let kNext : Nat := i + (lTail.length + 1) + j
    let r24 : MachineRegs := { rb with
      x9 := dst + BitVec.ofNat 64 (8 * (i + j)),
      x10 := BitVec.ofNat 64 kNext,
      x11 := BitVec.ofNat 64 (lTail.length + 1),
      x12 := left + BitVec.ofNat 64 (8 * i),
      x13 := BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))),
      pstate := subPState (BitVec.ofNat 64 (i + (lTail.length + 1))) (BitVec.ofNat 64 i) }
    have heval24 : AtomSep.evalPureInstr? (fnPc + 0x60#64)
        (.addSubShift .W64 .SUB (.gpr 10#5) (.gpr 13#5) (.gpr 10#5) .LSL 0) r23 =
        some (fnPc + 0x64#64, r24) := by
      have hpc : fnPc + 0x60#64 + 4#64 = fnPc + 0x64#64 := by bv_omega
      have hsub : BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))) - (rb.x10 <<< 0) =
          BitVec.ofNat 64 kNext := by
        rw [hx10]; dsimp only [kNext]; bv_omega
      change some (fnPc + 0x60#64 + 4#64,
        { rb with
          x9 := dst + BitVec.ofNat 64 (8 * (i + j)),
          x10 := BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))) - (rb.x10 <<< 0),
          x11 := BitVec.ofNat 64 (lTail.length + 1),
          x12 := left + BitVec.ofNat 64 (8 * i),
          x13 := BitVec.ofNat 64 ((i + j) + (i + (lTail.length + 1))),
          pstate := subPState (BitVec.ofNat 64 (i + (lTail.length + 1))) (BitVec.ofNat 64 i) }) =
        some (fnPc + 0x64#64, r24)
      rw [hpc, hsub]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 24) (mod4_add halign (by decide)) rfl rfl hdec24 rfl heval24)
    mt_frame; mt_intro hRegs
    -- Split dstRem at (lTail.length + 1)
    have hsplit_dst : ptsToU64sRaw (Extra := Extra) (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) dstRem =
        iprop(ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) (dstRem.take (lTail.length + 1)) ∗
              ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * kNext)) (.own 1) (dstRem.drop (lTail.length + 1))) := by
      have h := ptsToU64sRaw_split_at (Extra := Extra) (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1)
        dstRem (lTail.length + 1) (by simp at hlen; omega) (by simp at hlen hbound; omega)
      have haddr : dst + BitVec.ofNat 64 (8 * (i + j)) + BitVec.ofNat 64 (8 * (lTail.length + 1)) =
          dst + BitVec.ofNat 64 (8 * kNext) := by
        rw [BitVec.add_assoc]; congr 1; dsimp only [kNext]; bv_omega
      simpa [haddr] using h
    have hrecomb_dst : ptsToU64sRaw (Extra := Extra) (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) ((x :: lTail) ++ rRem) =
        iprop(ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) (x :: lTail) ∗
              ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * kNext)) (.own 1) rRem) := by
      have h := ptsToU64sRaw_append (Extra := Extra) (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1)
        (x :: lTail) rRem (by simp at hbound ⊢; omega)
      have haddr : dst + BitVec.ofNat 64 (8 * (i + j)) + BitVec.ofNat 64 (8 * (lTail.length + 1)) =
          dst + BitVec.ofNat 64 (8 * kNext) := by
        rw [BitVec.add_assoc]; congr 1; dsimp only [kNext]; bv_omega
      simpa [haddr] using h
    rw [hsplit_dst, hrecomb_dst]
    mt_cases hDst as ⟨hDstL, hDstR⟩
    -- +64..+70: left copy loop
    mt_apply (merge_copy_loop_left (dqL := dqL) halign (x :: lTail) (dstRem.take (lTail.length + 1))
      (dst + BitVec.ofNat 64 (8 * (i + j))) (left + BitVec.ofNat 64 (8 * i)) r24 r
      (by simp) (by simp [List.length_take]; simp at hlen; omega) (by simp at hbound ⊢; omega)
      rfl rfl rfl)
    mt_frame; mt_intro %rb1 %h1 hRegs1 hExcl1 hDstL1 hL1
    -- +74: mov x9, x10
    have hdec29 : Arm64.decode 0xaa0a03e9#32 =
        some (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 10#5) .LSL 0) := by decide
    let r29 : MachineRegs := { rb1 with x9 := BitVec.ofNat 64 kNext }
    have heval29 : AtomSep.evalPureInstr? (fnPc + 0x74#64)
        (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 10#5) .LSL 0) rb1 =
        some (fnPc + 0x78#64, r29) := by
      have hpc : fnPc + 0x74#64 + 4#64 = fnPc + 0x78#64 := by bv_omega
      have hx10_1 : 0#64 ||| (rb1.x10 <<< 0) = BitVec.ofNat 64 kNext := by
        rw [h1.2.2.2.2.1]; exact zero_or_shl0 _
      change some (fnPc + 0x74#64 + 4#64, { rb1 with x9 := 0#64 ||| (rb1.x10 <<< 0) }) =
        some (fnPc + 0x78#64, r29)
      rw [hpc, hx10_1]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 29) (mod4_add halign (by decide)) rfl rfl hdec29 rfl heval29)
    mt_frame; mt_intro hRegs2
    -- +78..+98: right tail
    mt_apply (merge_tail_right (dst := dst) (right := right) (dqR := dqR) halign
      (j := j) (k := kNext) (rRem := rRem) (dstRem := dstRem.drop (lTail.length + 1)) (rb := r29) (r := none)
      (by simp [List.length_drop]; simp at hlen; omega)
      (by simp at hbound; omega) (by dsimp only [kNext]; simp at hbound; omega)
      (by change rb1.x0 = dst; rw [h1.1]; exact hx0)
      (by change rb1.x3 = right; rw [h1.2.1]; exact hx3)
      (by change rb1.x4 = _; rw [h1.2.2.1]; exact hx4)
      (by change rb1.x8 = _; rw [h1.2.2.2.1]; exact hx8) rfl)
    mt_frame; mt_intro %rbF %hF hRegsF hExclF hDstRF hRF
    have hx30_eq : rb1.x30 = rb.x30 := h1.2.2.2.2.2.x30_eq
    have hx30_r29 : r29.x30 = rb.x30 := hx30_eq
    rw [hx30_r29]
    mt_specialize hK with %rbF
    have hPost : PreservesCalleeRegs rb rbF :=
      PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (PreservesCalleeRegs.trans h1.2.2.2.2.2
          (PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF))
    mt_apply (apply_pure_k5 hPost)
    mt_frame

private theorem evalPure_ccmp_false {pc : BitVec 64} {rn rm : Reg} {nzcv : BitVec 4}
    {cond : CondCode} {rb : MachineRegs} (h : ConditionHolds cond rb.pstate = false) :
    AtomSep.evalPureInstr? pc (.condCompareReg .W64 true rn rm nzcv cond) rb =
      some (pc + 4#64, rb.setPState (PState.ofBits4 nzcv)) := by
  simp only [AtomSep.evalPureInstr?, AtomSep.evalCondComparePure, h, Bool.false_eq_true, ↓reduceIte]

private theorem evalPure_ccmp_true {pc : BitVec 64} {rn rm : Reg} {nzcv : BitVec 4}
    {cond : CondCode} {rb : MachineRegs} (h : ConditionHolds cond rb.pstate = true) :
    AtomSep.evalPureInstr? pc (.condCompareReg .W64 true rn rm nzcv cond) rb =
      some (pc + 4#64, rb.setPState (subPState (rb.readReg64 rn) (rb.readReg64 rm))) := by
  simp only [AtomSep.evalPureInstr?, AtomSep.evalCondComparePure, h, ↓reduceIte]
  rfl

/-- Main two-pointer merge loop (`+0x20 .. +0x48` -> `+0x4c` -> `rb.x30`). -/
private theorem merge_main_loop {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc dst left right : BitVec 64} {dqL dqR : DFrac}
    (halign : fnPc.toNat % 4 = 0) :
    ∀ (fuel : Nat) (i j : Nat) (lRem rRem dstRem : List (BitVec 64)) (rb : MachineRegs) (r : ExclRes),
      lRem.length + rRem.length = fuel →
      lRem ≠ [] → rRem ≠ [] →
      dstRem.length = lRem.length + rRem.length →
      8 * (i + lRem.length + (j + rRem.length)) < 2 ^ 64 →
      rb.x0 = dst → rb.x1 = left →
      rb.x2 = BitVec.ofNat 64 (i + lRem.length) →
      rb.x3 = right →
      rb.x4 = BitVec.ofNat 64 (j + rRem.length) →
      rb.x8 = BitVec.ofNat 64 j →
      rb.x9 = BitVec.ofNat 64 (i + j) →
      rb.x10 = BitVec.ofNat 64 i →
      iprop(codeWords (Extra := Extra) fnPc mtMergeU64Words ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) dstRem ∗
            ptsToU64sRaw (left + BitVec.ofNat 64 (8 * i)) dqL lRem ∗
            ptsToU64sRaw (right + BitVec.ofNat 64 (8 * j)) dqR rRem ∗
            (∀ rb' : MachineRegs,
              ⌜PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) (mergeU64 lRem rRem) -∗
              ptsToU64sRaw (left + BitVec.ofNat 64 (8 * i)) dqL lRem -∗
              ptsToU64sRaw (right + BitVec.ofNat 64 (8 * j)) dqR rRem -∗
              wpStop prog stop tid E rb.x30)) ⊢
        wpStop prog stop tid E (fnPc + 0x20#64) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ lRem _ _ _ _ hfuel hl; cases lRem <;> simp at hfuel hl
  | succ fuel ih =>
    intro i j lRem rRem dstRem rb r hfuel hl hr hlen hbound hx0 hx1 hx2 hx3 hx4 hx8 hx9 hx10
    cases lRem with
    | nil => exact False.elim (hl rfl)
    | cons x lTail =>
      cases rRem with
      | nil => exact False.elim (hr rfl)
      | cons y rTail =>
        cases dstRem with
        | nil => simp at hlen
        | cons d0 dstTail =>
          have hdst_addr : dst + BitVec.ofNat 64 (8 * (i + j)) + 8#64 =
              dst + BitVec.ofNat 64 (8 * (i + j + 1)) := by
            rw [BitVec.add_assoc]; congr 1; bv_omega
          have hl_addr : left + BitVec.ofNat 64 (8 * i) + 8#64 =
              left + BitVec.ofNat 64 (8 * (i + 1)) := by
            rw [BitVec.add_assoc]; congr 1; bv_omega
          have hr_addr : right + BitVec.ofNat 64 (8 * j) + 8#64 =
              right + BitVec.ofNat 64 (8 * (j + 1)) := by
            rw [BitVec.add_assoc]; congr 1; bv_omega
          rw [ptsToU64sRaw_cons (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) d0 dstTail
                (by simp at hlen hbound ⊢; omega),
              ptsToU64sRaw_cons (left + BitVec.ofNat 64 (8 * i)) dqL x lTail
                (by simp at hbound ⊢; omega),
              ptsToU64sRaw_cons (right + BitVec.ofNat 64 (8 * j)) dqR y rTail
                (by simp at hbound ⊢; omega),
              hdst_addr, hl_addr, hr_addr]
          mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨⟨hD0, hDT⟩, ⟨⟨hX, hLT⟩, ⟨⟨hY, hRT⟩, hK⟩⟩⟩⟩⟩⟩⟩
          -- +20: ldr x11, [x1, x10, lsl #3]
          have hdec8 : Arm64.decode 0xf86a782b#32 =
              some (.ldr .W64 .W64 false (.gpr 11#5) (.RegOffset (.gpr 1#5) (.gpr 10#5) .UXTX 3)) := by decide
          let r8 : MachineRegs := { rb with x11 := x }
          mt_apply (step_ldr64_regOff_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 8) (ea := left + BitVec.ofNat 64 (8 * i))
            (v := x) (dq := dqL) (rb := rb) (rb' := r8) (mod4_add halign (by decide)) rfl rfl hdec8 (by decide)
            (by change rb.x1 + (rb.x10 <<< 3) = _; rw [hx1, hx10, shift_lsl3_ofNat (by simp at hbound; omega)]) rfl)
          mt_frame [hCode, hErased, hRegs, hX]; mt_intro hRegs hX
          -- +24: ldr x12, [x3, x8, lsl #3]
          have hdec9 : Arm64.decode 0xf868786c#32 =
              some (.ldr .W64 .W64 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 8#5) .UXTX 3)) := by decide
          let r9 : MachineRegs := { rb with x11 := x, x12 := y }
          rw [show fnPc + 0x20#64 + 4#64 = fnPc + 0x24#64 by bv_omega]
          mt_apply (step_ldr64_regOff_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 9) (ea := right + BitVec.ofNat 64 (8 * j))
            (v := y) (dq := dqR) (rb := r8) (rb' := r9) (mod4_add halign (by decide)) rfl rfl hdec9 (by decide)
            (by change rb.x3 + (rb.x8 <<< 3) = _; rw [hx3, hx8, shift_lsl3_ofNat (by simp at hbound; omega)]) rfl)
          mt_frame [hCode, hErased, hRegs, hY]; mt_intro hRegs hY
          -- +28: cmp x11, x12
          have hdec10 : Arm64.decode 0xeb0c017f#32 =
              some (.addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 12#5) .LSL 0) := by decide
          let r10 : MachineRegs := { rb with x11 := x, x12 := y, pstate := subPState x y }
          have heval10 : AtomSep.evalPureInstr? (fnPc + 0x28#64)
              (.addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 12#5) .LSL 0) r9 =
              some (fnPc + 0x2c#64, r10) := by
            have hpc : fnPc + 0x28#64 + 4#64 = fnPc + 0x2c#64 := by bv_omega
            have hsh : y <<< 0 = y := by bv_omega
            change some (fnPc + 0x28#64 + 4#64, { r9 with pstate := subPState x (y <<< 0) }) =
              some (fnPc + 0x2c#64, r10)
            rw [hpc, hsh]
          rw [show fnPc + 0x24#64 + 4#64 = fnPc + 0x28#64 by bv_omega]
          mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 10) (mod4_add halign (by decide)) rfl rfl hdec10 rfl heval10)
          mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
          have hdec11 : Arm64.decode 0x9a8a854a#32 =
              some (.condSelect .W64 .CSINC (.gpr 10#5) (.gpr 10#5) (.gpr 10#5) .HI) := by decide
          have hdec12 : Arm64.decode 0x9a8c316b#32 =
              some (.condSelect .W64 .CSEL (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .CC) := by decide
          have hdec13 : Arm64.decode 0x9a889508#32 =
              some (.condSelect .W64 .CSINC (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .LS) := by decide
          have hdec14 : Arm64.decode 0xeb02015f#32 =
              some (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 2#5) .LSL 0) := by decide
          have hdec15 : Arm64.decode 0xf829780b#32 =
              some (.str .W64 (.gpr 11#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 3)) := by decide
          have hdec16 : Arm64.decode 0x91000529#32 =
              some (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) := by decide
          have hdec17 : Arm64.decode 0xfa443102#32 =
              some (.condCompareReg .W64 true (.gpr 8#5) (.gpr 4#5) 2#4 .CC) := by decide
          have hdec18 : Arm64.decode 0x54fffec3#32 = some (.bCond .CC 0xffffffffffffffd8#64) := by decide
          by_cases hxy : x.ule y = true
          · -- Branch 1: x ≤u y, pick x, i ← i + 1, j unchanged
            have hHI : ConditionHolds .HI r10.pstate = false := by
              change ConditionHolds .HI (subPState x y) = false
              simp only [AtomSep.conditionHolds_HI_subPState, decide_eq_false_iff_not]
              simp only [BitVec.ule, decide_eq_true_eq] at hxy; bv_omega
            have hLS : ConditionHolds .LS r10.pstate = true := by
              change ConditionHolds .LS (subPState x y) = true
              simp only [AtomSep.conditionHolds_LS_subPState, decide_eq_true_eq]
              simp only [BitVec.ule, decide_eq_true_eq] at hxy; bv_omega
            -- +2c: cinc x10, x10, ls
            let r11 : MachineRegs := { rb with x10 := BitVec.ofNat 64 (i + 1), x11 := x, x12 := y, pstate := subPState x y }
            have heval11 : AtomSep.evalPureInstr? (fnPc + 0x2c#64)
                (.condSelect .W64 .CSINC (.gpr 10#5) (.gpr 10#5) (.gpr 10#5) .HI) r10 =
                some (fnPc + 0x30#64, r11) := by
              have hpc : fnPc + 0x2c#64 + 4#64 = fnPc + 0x30#64 := by bv_omega
              have hadd : rb.x10 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [hx10]; bv_omega
              simp only [AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure, hHI, Bool.false_eq_true,
                ↓reduceIte, hpc, Option.some.injEq, Prod.mk.injEq, _root_.true_and]
              change { rb with x10 := rb.x10 + 1#64, x11 := x, x12 := y, pstate := subPState x y } = r11
              rw [hadd]
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 11) (mod4_add halign (by decide)) rfl rfl hdec11 rfl heval11)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            -- +30: csel x11, x11, x12, lo -> picks x (if x == y, y = x)
            have heval12 : AtomSep.evalPureInstr? (fnPc + 0x30#64)
                (.condSelect .W64 .CSEL (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .CC) r11 =
                some (fnPc + 0x34#64, r11) := by
              have hpc : fnPc + 0x30#64 + 4#64 = fnPc + 0x34#64 := by bv_omega
              have hpick : (if ConditionHolds .CC (subPState x y) = true then x else y) = x := by
                simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq]
                simp only [BitVec.ule, decide_eq_true_eq] at hxy
                by_cases hlt : x < y
                · simp [hlt]
                · simp [hlt]; bv_omega
              change some (fnPc + 0x30#64 + 4#64,
                { rb with x10 := BitVec.ofNat 64 (i + 1), x11 := if ConditionHolds .CC (subPState x y) = true then x else y, x12 := y, pstate := subPState x y }) =
                some (fnPc + 0x34#64, r11)
              rw [hpc, hpick]
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 12) (mod4_add halign (by decide)) rfl rfl hdec12 rfl heval12)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            -- +34: cinc x8, x8, hi -> unchanged
            have heval13 : AtomSep.evalPureInstr? (fnPc + 0x34#64)
                (.condSelect .W64 .CSINC (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .LS) r11 =
                some (fnPc + 0x38#64, r11) := by
              have hpc : fnPc + 0x34#64 + 4#64 = fnPc + 0x38#64 := by bv_omega
              have hLS11 : ConditionHolds .LS r11.pstate = true := hLS
              simp only [AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure, hLS11, ↓reduceIte, hpc,
                Option.some.injEq, Prod.mk.injEq, _root_.true_and]
              rfl
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 13) (mod4_add halign (by decide)) rfl rfl hdec13 rfl heval13)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            -- +38: cmp x10, x2
            let r14 : MachineRegs := { rb with x10 := BitVec.ofNat 64 (i + 1), x11 := x, x12 := y, pstate := subPState (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (i + (lTail.length + 1))) }
            have heval14 : AtomSep.evalPureInstr? (fnPc + 0x38#64)
                (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 2#5) .LSL 0) r11 =
                some (fnPc + 0x3c#64, r14) := by
              have hpc : fnPc + 0x38#64 + 4#64 = fnPc + 0x3c#64 := by bv_omega
              have hsh : rb.x2 <<< 0 = BitVec.ofNat 64 (i + (lTail.length + 1)) := by
                rw [hx2]; simp only [List.length_cons]; bv_omega
              change some (fnPc + 0x38#64 + 4#64,
                { rb with x10 := BitVec.ofNat 64 (i + 1), x11 := x, x12 := y, pstate := subPState (BitVec.ofNat 64 (i + 1)) (rb.x2 <<< 0) }) =
                some (fnPc + 0x3c#64, r14)
              rw [hpc, hsh]
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 14) (mod4_add halign (by decide)) rfl rfl hdec14 rfl heval14)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            -- +3c: str x11, [x0, x9, lsl #3]
            mt_apply (step_str64_regOff_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 15) (ea := dst + BitVec.ofNat 64 (8 * (i + j)))
              (old := d0) (val := x) (rb := r14) (r := r) (mod4_add halign (by decide)) rfl rfl hdec15 (by decide)
              (by change rb.x0 + (rb.x9 <<< 3) = _; rw [hx0, hx9, shift_lsl3_ofNat (by simp at hbound; omega)]) rfl)
            mt_frame [hCode, hErased, hRegs, hExcl, hD0]; mt_intro hRegs hExcl hD0
            -- +40: add x9, x9, #1
            let r16 : MachineRegs := { rb with x9 := BitVec.ofNat 64 (i + 1 + j), x10 := BitVec.ofNat 64 (i + 1), x11 := x, x12 := y, pstate := subPState (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (i + (lTail.length + 1))) }
            have heval16 : AtomSep.evalPureInstr? (fnPc + 0x40#64)
                (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) r14 =
                some (fnPc + 0x44#64, r16) := by
              have hpc : fnPc + 0x40#64 + 4#64 = fnPc + 0x44#64 := by bv_omega
              have hadd : rb.x9 + 1#64 = BitVec.ofNat 64 (i + 1 + j) := by rw [hx9]; bv_omega
              change some (fnPc + 0x40#64 + 4#64, { rb with x9 := rb.x9 + 1#64, x10 := BitVec.ofNat 64 (i + 1), x11 := x, x12 := y, pstate := subPState (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (i + (lTail.length + 1))) }) =
                some (fnPc + 0x44#64, r16)
              rw [hpc, hadd]
            rw [show fnPc + 0x3c#64 + 4#64 = fnPc + 0x40#64 by bv_omega]
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 16) (mod4_add halign (by decide)) rfl rfl hdec16 rfl heval16)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            have hmerge_eq : mergeU64 (x :: lTail) (y :: rTail) = x :: mergeU64 lTail (y :: rTail) := by
              simp [mergeU64, hxy]
            rw [hmerge_eq,
              ptsToU64sRaw_cons (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) x (mergeU64 lTail (y :: rTail))
                (by rw [mergeU64_length]; simp at hbound ⊢; omega),
              hdst_addr]
            cases lTail with
            | nil =>
              -- +44: ccmp x8, x4, #0x2, lo (CC is false -> nzcv = 2 -> C = 1 -> b.lo false)
              have hCC : ConditionHolds .CC r16.pstate = false := by
                simp only [r16, List.length_nil, Nat.zero_add, AtomSep.conditionHolds_CC_subPState,
                  decide_eq_false_iff_not]
                bv_omega
              let r17 : MachineRegs := { rb with x9 := BitVec.ofNat 64 (i + 1 + j), x10 := BitVec.ofNat 64 (i + 1), x11 := x, x12 := y, pstate := PState.ofBits4 2#4 }
              have hst : r16.setPState (PState.ofBits4 2#4) = r17 := rfl
              have heval17 : AtomSep.evalPureInstr? (fnPc + 0x44#64)
                  (.condCompareReg .W64 true (.gpr 8#5) (.gpr 4#5) 2#4 .CC) r16 =
                  some (fnPc + 0x48#64, r17) := by
                have hpc : fnPc + 0x44#64 + 4#64 = fnPc + 0x48#64 := by rw [BitVec.add_assoc]; rfl
                rw [evalPure_ccmp_false hCC, hpc, hst]
              mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 17) (mod4_add halign (by decide)) rfl rfl hdec17 rfl heval17)
              mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
              -- +48: b.lo 0x20 (not taken -> +4c)
              have hcond18 : ConditionHolds .CC r17.pstate = false := by
                change ConditionHolds .CC (PState.ofBits4 2#4) = false; decide
              have heval18 : AtomSep.evalPureInstr? (fnPc + 0x48#64) (.bCond .CC 0xffffffffffffffd8#64) r17 =
                  some (fnPc + 0x4c#64, r17) := by
                have hpc : fnPc + 0x48#64 + 4#64 = fnPc + 0x4c#64 := by rw [BitVec.add_assoc]; rfl
                simp [AtomSep.evalPureInstr?, hcond18, hpc]
              mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 18) (mod4_add halign (by decide)) rfl rfl hdec18 rfl heval18)
              mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
              have haddr_k : dst + BitVec.ofNat 64 (8 * (i + j + 1)) = dst + BitVec.ofNat 64 (8 * (i + 1 + j)) := by
                congr 2; omega
              rw [haddr_k]
              mt_apply (merge_tail_left (dst := dst) (left := left) (right := right) (dqL := dqL) (dqR := dqR) halign
                (i := i + 1) (j := j) (lRem := []) (rRem := y :: rTail) (dstRem := dstTail) (rb := r17) (r := none)
                (by simp at hlen ⊢; omega) (by simp at hbound ⊢; omega)
                hx0 hx1 (by simpa using hx2) hx3 hx4 hx8 rfl rfl)
              mt_frame [hCode, hErased, hRegs, hExcl, hDT, hLT]
              rw [ptsToU64sRaw_cons (right + BitVec.ofNat 64 (8 * j)) dqR y rTail (by simp at hbound ⊢; omega), hr_addr]
              mt_frame [hY, hRT]
              mt_intro %rbF %hF hRegsF hExclF hDstTF hLTF hRF
              have hmer : [] ++ (y :: rTail) = mergeU64 [] (y :: rTail) := by simp [mergeU64]
              mt_apply (rewrite_hyp_wp (show ptsToU64sRaw (Extra := Extra) (dst + BitVec.ofNat 64 (8 * (i + 1 + j))) (.own 1) ([] ++ (y :: rTail)) =
                ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (i + 1 + j))) (.own 1) (mergeU64 [] (y :: rTail)) by rw [hmer]))
              mt_frame [hDstTF]; mt_intro hDstTF'
              mt_cases hRF as ⟨hY', hRT'⟩
              mt_specialize hK with %rbF
              have hPost : PreservesCalleeRegs rb rbF :=
                PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF
              mt_apply (apply_pure_k5 hPost)
              mt_frame [hK, hRegsF, hExclF, hD0, hDstTF', hX, hLTF, hY', hRT']
            | cons x2 lTail2 =>
              -- +44: ccmp x8, x4, #0x2, lo (CC is true -> subPState j (j + rTail.length + 1) -> b.lo true)
              have hCC : ConditionHolds .CC r16.pstate = true := by
                change ConditionHolds .CC (subPState (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (i + (lTail2.length + 2)))) = true
                simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq]
                have hb1 : i + (lTail2.length + 2) < 2 ^ 64 := by simp at hbound; omega
                rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb1]; omega
              let r17 : MachineRegs := { rb with x9 := BitVec.ofNat 64 (i + 1 + j), x10 := BitVec.ofNat 64 (i + 1), x11 := x, x12 := y, pstate := subPState (BitVec.ofNat 64 j) (BitVec.ofNat 64 (j + (rTail.length + 1))) }
              have heval17 : AtomSep.evalPureInstr? (fnPc + 0x44#64)
                  (.condCompareReg .W64 true (.gpr 8#5) (.gpr 4#5) 2#4 .CC) r16 =
                  some (fnPc + 0x48#64, r17) := by
                have hpc : fnPc + 0x44#64 + 4#64 = fnPc + 0x48#64 := by rw [BitVec.add_assoc]; rfl
                have hps : subPState (r16.readReg64 (.gpr 8#5)) (r16.readReg64 (.gpr 4#5)) =
                    subPState (BitVec.ofNat 64 j) (BitVec.ofNat 64 (j + (rTail.length + 1))) := by
                  change subPState rb.x8 rb.x4 = _; rw [hx8, hx4]; simp only [List.length_cons]
                have hst : r16.setPState (subPState (BitVec.ofNat 64 j) (BitVec.ofNat 64 (j + (rTail.length + 1)))) = r17 := rfl
                rw [evalPure_ccmp_true hCC, hpc, hps, hst]
              mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 17) (mod4_add halign (by decide)) rfl rfl hdec17 rfl heval17)
              mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
              -- +48: b.lo 0x20 (taken!)
              have hcond18 : ConditionHolds .CC r17.pstate = true := by
                change ConditionHolds .CC (subPState (BitVec.ofNat 64 j) (BitVec.ofNat 64 (j + (rTail.length + 1)))) = true
                simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq]
                have hb1 : j + (rTail.length + 1) < 2 ^ 64 := by simp at hbound; omega
                rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb1]; omega
              have heval18 : AtomSep.evalPureInstr? (fnPc + 0x48#64) (.bCond .CC 0xffffffffffffffd8#64) r17 =
                  some (fnPc + 0x20#64, r17) := by
                have hpc : fnPc + 0x48#64 + 0xffffffffffffffd8#64 = fnPc + 0x20#64 := by rw [BitVec.add_assoc]; rfl
                simp [AtomSep.evalPureInstr?, hcond18, hpc]
              mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 18) (mod4_add halign (by decide)) rfl rfl hdec18 rfl heval18)
              mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
              have haddr_k : dst + BitVec.ofNat 64 (8 * (i + j + 1)) = dst + BitVec.ofNat 64 (8 * (i + 1 + j)) := by
                congr 2; omega
              rw [haddr_k]
              mt_apply (ih (i + 1) j (x2 :: lTail2) (y :: rTail) dstTail r17 none
                (by simp at hfuel ⊢; omega) (by simp) (by simp)
                (by simp at hlen ⊢; omega) (by simp at hbound ⊢; omega)
                hx0 hx1 (by rw [hx2]; simp [show i + 1 + (lTail2.length + 1) = i + (lTail2.length + 2) by omega])
                hx3 hx4 hx8 rfl rfl)
              mt_frame [hCode, hErased, hRegs, hExcl, hDT, hLT]
              rw [ptsToU64sRaw_cons (right + BitVec.ofNat 64 (8 * j)) dqR y rTail (by simp at hbound ⊢; omega), hr_addr]
              mt_frame [hY, hRT]
              mt_intro %rbF %hF hRegsF hExclF hDstTF hLTF hRF
              mt_cases hRF as ⟨hY', hRT'⟩
              mt_specialize hK with %rbF
              have hPost : PreservesCalleeRegs rb rbF :=
                PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF
              mt_apply (apply_pure_k5 hPost)
              mt_frame [hK, hRegsF, hExclF, hD0, hDstTF, hX, hLTF, hY', hRT']
          · -- Branch 2: y <u x, pick y, j ← j + 1, i unchanged
            have hxy_f : x.ule y = false := Bool.eq_false_iff.mpr hxy
            have hyltx : y.toNat < x.toNat := by
              simp only [BitVec.ule, decide_eq_false_iff_not] at hxy_f; omega
            have hHI : ConditionHolds .HI r10.pstate = true := by
              change ConditionHolds .HI (subPState x y) = true
              simp only [AtomSep.conditionHolds_HI_subPState, decide_eq_true_eq, BitVec.lt_def]; omega
            have hCCxy : ConditionHolds .CC r10.pstate = false := by
              change ConditionHolds .CC (subPState x y) = false
              simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not, BitVec.lt_def]; omega
            have hLS : ConditionHolds .LS r10.pstate = false := by
              change ConditionHolds .LS (subPState x y) = false
              simp only [AtomSep.conditionHolds_LS_subPState, decide_eq_false_iff_not, BitVec.le_def]; omega
            -- +2c: cinc x10, x10, ls -> unchanged
            have heval11 : AtomSep.evalPureInstr? (fnPc + 0x2c#64)
                (.condSelect .W64 .CSINC (.gpr 10#5) (.gpr 10#5) (.gpr 10#5) .HI) r10 =
                some (fnPc + 0x30#64, r10) := by
              have hpc : fnPc + 0x2c#64 + 4#64 = fnPc + 0x30#64 := by rw [BitVec.add_assoc]; rfl
              simp only [AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure, hHI, ↓reduceIte, hpc,
                Option.some.injEq, Prod.mk.injEq, _root_.true_and]
              rfl
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 11) (mod4_add halign (by decide)) rfl rfl hdec11 rfl heval11)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            -- +30: csel x11, x11, x12, lo -> picks y
            let r12 : MachineRegs := { rb with x11 := y, x12 := y, pstate := subPState x y }
            have heval12 : AtomSep.evalPureInstr? (fnPc + 0x30#64)
                (.condSelect .W64 .CSEL (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .CC) r10 =
                some (fnPc + 0x34#64, r12) := by
              have hpc : fnPc + 0x30#64 + 4#64 = fnPc + 0x34#64 := by rw [BitVec.add_assoc]; rfl
              simp only [AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure, hCCxy, Bool.false_eq_true,
                ↓reduceIte, hpc, Option.some.injEq, Prod.mk.injEq, _root_.true_and]
              rfl
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 12) (mod4_add halign (by decide)) rfl rfl hdec12 rfl heval12)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            -- +34: cinc x8, x8, hi -> j + 1
            let r13 : MachineRegs := { rb with x8 := BitVec.ofNat 64 (j + 1), x11 := y, x12 := y, pstate := subPState x y }
            have heval13 : AtomSep.evalPureInstr? (fnPc + 0x34#64)
                (.condSelect .W64 .CSINC (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .LS) r12 =
                some (fnPc + 0x38#64, r13) := by
              have hpc : fnPc + 0x34#64 + 4#64 = fnPc + 0x38#64 := by rw [BitVec.add_assoc]; rfl
              have hLS12 : ConditionHolds .LS r12.pstate = false := hLS
              have hadd : rb.x8 + 1#64 = BitVec.ofNat 64 (j + 1) := by
                rw [hx8]; apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              simp only [AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure, hLS12, Bool.false_eq_true,
                ↓reduceIte, hpc, Option.some.injEq, Prod.mk.injEq, _root_.true_and]
              change { rb with x8 := rb.x8 + 1#64, x11 := y, x12 := y, pstate := subPState x y } = r13
              rw [hadd]
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 13) (mod4_add halign (by decide)) rfl rfl hdec13 rfl heval13)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            -- +38: cmp x10, x2
            let r14 : MachineRegs := { rb with x8 := BitVec.ofNat 64 (j + 1), x11 := y, x12 := y, pstate := subPState (BitVec.ofNat 64 i) (BitVec.ofNat 64 (i + (lTail.length + 1))) }
            have heval14 : AtomSep.evalPureInstr? (fnPc + 0x38#64)
                (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 2#5) .LSL 0) r13 =
                some (fnPc + 0x3c#64, r14) := by
              have hpc : fnPc + 0x38#64 + 4#64 = fnPc + 0x3c#64 := by rw [BitVec.add_assoc]; rfl
              have hps : subPState rb.x10 (rb.x2 <<< 0) = subPState (BitVec.ofNat 64 i) (BitVec.ofNat 64 (i + (lTail.length + 1))) := by
                rw [hx10, hx2]; simp only [List.length_cons, BitVec.shiftLeft_zero]
              change some (fnPc + 0x38#64 + 4#64,
                { rb with x8 := BitVec.ofNat 64 (j + 1), x11 := y, x12 := y, pstate := subPState rb.x10 (rb.x2 <<< 0) }) =
                some (fnPc + 0x3c#64, r14)
              rw [hpc, hps]
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 14) (mod4_add halign (by decide)) rfl rfl hdec14 rfl heval14)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            -- +3c: str x11, [x0, x9, lsl #3]
            mt_apply (step_str64_regOff_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 15) (ea := dst + BitVec.ofNat 64 (8 * (i + j)))
              (old := d0) (val := y) (rb := r14) (r := r) (mod4_add halign (by decide)) rfl rfl hdec15 (by decide)
              (by change rb.x0 + (rb.x9 <<< 3) = _; rw [hx0, hx9, shift_lsl3_ofNat (by simp at hbound; omega)]) rfl)
            mt_frame [hCode, hErased, hRegs, hExcl, hD0]; mt_intro hRegs hExcl hD0
            -- +40: add x9, x9, #1
            let r16 : MachineRegs := { rb with x8 := BitVec.ofNat 64 (j + 1), x9 := BitVec.ofNat 64 (i + (j + 1)), x11 := y, x12 := y, pstate := subPState (BitVec.ofNat 64 i) (BitVec.ofNat 64 (i + (lTail.length + 1))) }
            have heval16 : AtomSep.evalPureInstr? (fnPc + 0x40#64)
                (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) r14 =
                some (fnPc + 0x44#64, r16) := by
              have hpc : fnPc + 0x40#64 + 4#64 = fnPc + 0x44#64 := by rw [BitVec.add_assoc]; rfl
              have hadd : rb.x9 + 1#64 = BitVec.ofNat 64 (i + (j + 1)) := by
                rw [hx9]; apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              change some (fnPc + 0x40#64 + 4#64, { rb with x8 := BitVec.ofNat 64 (j + 1), x9 := rb.x9 + 1#64, x11 := y, x12 := y, pstate := subPState (BitVec.ofNat 64 i) (BitVec.ofNat 64 (i + (lTail.length + 1))) }) =
                some (fnPc + 0x44#64, r16)
              rw [hpc, hadd]
            rw [show fnPc + 0x3c#64 + 4#64 = fnPc + 0x40#64 by rw [BitVec.add_assoc]; rfl]
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 16) (mod4_add halign (by decide)) rfl rfl hdec16 rfl heval16)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            -- +44: ccmp x8, x4, #0x2, lo (CC is always true here!)
            have hCC : ConditionHolds .CC r16.pstate = true := by
              change ConditionHolds .CC (subPState (BitVec.ofNat 64 i) (BitVec.ofNat 64 (i + (lTail.length + 1)))) = true
              simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq]
              have hb1 : i + (lTail.length + 1) < 2 ^ 64 := by simp at hbound; omega
              rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb1]; omega
            let r17 : MachineRegs := { rb with x8 := BitVec.ofNat 64 (j + 1), x9 := BitVec.ofNat 64 (i + (j + 1)), x11 := y, x12 := y, pstate := subPState (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 (j + (rTail.length + 1))) }
            have heval17 : AtomSep.evalPureInstr? (fnPc + 0x44#64)
                (.condCompareReg .W64 true (.gpr 8#5) (.gpr 4#5) 2#4 .CC) r16 =
                some (fnPc + 0x48#64, r17) := by
              have hpc : fnPc + 0x44#64 + 4#64 = fnPc + 0x48#64 := by rw [BitVec.add_assoc]; rfl
              have hps : subPState (r16.readReg64 (.gpr 8#5)) (r16.readReg64 (.gpr 4#5)) =
                  subPState (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 (j + (rTail.length + 1))) := by
                change subPState (BitVec.ofNat 64 (j + 1)) rb.x4 = _
                rw [hx4]; simp only [List.length_cons]
              have hst : r16.setPState (subPState (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 (j + (rTail.length + 1)))) = r17 := rfl
              rw [evalPure_ccmp_true hCC, hpc, hps, hst]
            mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 17) (mod4_add halign (by decide)) rfl rfl hdec17 rfl heval17)
            mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
            have hmerge_eq : mergeU64 (x :: lTail) (y :: rTail) = y :: mergeU64 (x :: lTail) rTail := by
              simp [mergeU64, hxy_f]
            rw [hmerge_eq,
              ptsToU64sRaw_cons (dst + BitVec.ofNat 64 (8 * (i + j))) (.own 1) y (mergeU64 (x :: lTail) rTail)
                (by rw [mergeU64_length]; simp at hbound ⊢; omega),
              hdst_addr]
            cases rTail with
            | nil =>
              have hcond18 : ConditionHolds .CC r17.pstate = false := by
                simp only [r17, List.length_nil, Nat.zero_add, AtomSep.conditionHolds_CC_subPState,
                  decide_eq_false_iff_not, BitVec.lt_def]; omega
              have heval18 : AtomSep.evalPureInstr? (fnPc + 0x48#64) (.bCond .CC 0xffffffffffffffd8#64) r17 =
                  some (fnPc + 0x4c#64, r17) := by
                have hpc : fnPc + 0x48#64 + 4#64 = fnPc + 0x4c#64 := by rw [BitVec.add_assoc]; rfl
                simp [AtomSep.evalPureInstr?, hcond18, hpc]
              mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 18) (mod4_add halign (by decide)) rfl rfl hdec18 rfl heval18)
              mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
              have haddr_k : dst + BitVec.ofNat 64 (8 * (i + j + 1)) = dst + BitVec.ofNat 64 (8 * (i + (j + 1))) := rfl
              rw [haddr_k]
              mt_apply (merge_tail_left (dst := dst) (left := left) (right := right) (dqL := dqL) (dqR := dqR) halign
                (i := i) (j := j + 1) (lRem := x :: lTail) (rRem := []) (dstRem := dstTail) (rb := r17) (r := none)
                (by simp at hlen ⊢; omega) (by simp at hbound ⊢; omega)
                hx0 hx1 hx2 hx3 (by simpa using hx4) rfl rfl hx10)
              mt_frame [hCode, hErased, hRegs, hExcl, hDT, hRT]
              rw [ptsToU64sRaw_cons (left + BitVec.ofNat 64 (8 * i)) dqL x lTail (by simp at hbound ⊢; omega), hl_addr]
              mt_frame [hX, hLT]
              mt_intro %rbF %hF hRegsF hExclF hDstTF hLF hRTF
              have hmer : (x :: lTail) ++ [] = mergeU64 (x :: lTail) [] := by simp [mergeU64]
              mt_apply (rewrite_hyp_wp (show ptsToU64sRaw (Extra := Extra) (dst + BitVec.ofNat 64 (8 * (i + (j + 1)))) (.own 1) ((x :: lTail) ++ []) =
                ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (i + (j + 1)))) (.own 1) (mergeU64 (x :: lTail) []) by rw [hmer]))
              mt_frame [hDstTF]; mt_intro hDstTF'
              mt_cases hLF as ⟨hX', hLT'⟩
              mt_specialize hK with %rbF
              have hPost : PreservesCalleeRegs rb rbF :=
                PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF
              mt_apply (apply_pure_k5 hPost)
              mt_frame [hK, hRegsF, hExclF, hD0, hDstTF', hX', hLT', hY, hRTF]
            | cons y2 rTail2 =>
              have hcond18 : ConditionHolds .CC r17.pstate = true := by
                change ConditionHolds .CC (subPState (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 (j + (rTail2.length + 2)))) = true
                simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq]
                have hb1 : j + (rTail2.length + 2) < 2 ^ 64 := by simp at hbound; omega
                rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb1]; omega
              have heval18 : AtomSep.evalPureInstr? (fnPc + 0x48#64) (.bCond .CC 0xffffffffffffffd8#64) r17 =
                  some (fnPc + 0x20#64, r17) := by
                have hpc : fnPc + 0x48#64 + 0xffffffffffffffd8#64 = fnPc + 0x20#64 := by rw [BitVec.add_assoc]; rfl
                simp [AtomSep.evalPureInstr?, hcond18, hpc]
              mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := fnPc) (i := 18) (mod4_add halign (by decide)) rfl rfl hdec18 rfl heval18)
              mt_frame [hCode, hErased, hRegs]; mt_intro hRegs
              have haddr_k : dst + BitVec.ofNat 64 (8 * (i + j + 1)) = dst + BitVec.ofNat 64 (8 * (i + (j + 1))) := rfl
              rw [haddr_k]
              mt_apply (ih i (j + 1) (x :: lTail) (y2 :: rTail2) dstTail r17 none
                (by simp at hfuel ⊢; omega) (by simp) (by simp)
                (by simp at hlen ⊢; omega) (by simp at hbound ⊢; omega)
                hx0 hx1 hx2 hx3
                (by rw [hx4]; simp [show j + 1 + (rTail2.length + 1) = j + (rTail2.length + 2) by omega])
                rfl rfl hx10)
              mt_frame [hCode, hErased, hRegs, hExcl, hDT, hRT]
              rw [ptsToU64sRaw_cons (left + BitVec.ofNat 64 (8 * i)) dqL x lTail (by simp at hbound ⊢; omega), hl_addr]
              mt_frame [hX, hLT]
              mt_intro %rbF %hF hRegsF hExclF hDstTF hLF hRTF
              mt_cases hLF as ⟨hX', hLT'⟩
              mt_specialize hK with %rbF
              have hPost : PreservesCalleeRegs rb rbF :=
                PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF
              mt_apply (apply_pure_k5 hPost)
              mt_frame [hK, hRegsF, hExclF, hD0, hDstTF, hX', hLT', hY, hRTF]

/-! ## 3. Public `mt_merge_u64_spec` -/

/-- Placement-generic `MtWpUnified` (`wpStop Program.pureMem`) specification of `mt_merge_u64`.
    Merges `lxs` (`dqL`) and `rxs` (`dqR`) into `dst` (`.own 1`), preserving all callee-saved
    registers and both input slices, with zero stack usage. -/
public theorem mt_merge_u64_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {mergePc dst left right : BitVec 64} {dqL dqR : DFrac}
    {dstOld lxs rxs : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (halign : mergePc.toNat % 4 = 0)
    (hdst : dstOld.length = lxs.length + rxs.length)
    (hbound : 8 * (lxs.length + rxs.length) < 2 ^ 64)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = left)
    (hx2 : rb.x2 = BitVec.ofNat 64 lxs.length)
    (hx3 : rb.x3 = right)
    (hx4 : rb.x4 = BitVec.ofNat 64 rxs.length) :
    iprop(codeWords (Extra := Extra) mergePc mtMergeU64Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToU64sRaw dst (.own 1) dstOld ∗ ptsToU64sRaw left dqL lxs ∗ ptsToU64sRaw right dqR rxs ∗
          (∀ rb' : MachineRegs,
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToU64sRaw dst (.own 1) (mergeU64 lxs rxs) -∗
            ptsToU64sRaw left dqL lxs -∗ ptsToU64sRaw right dqR rxs -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E mergePc := by
  have hd0 : dst = dst + BitVec.ofNat 64 (8 * (0 + 0)) := by bv_omega
  have hl0 : left = left + BitVec.ofNat 64 (8 * 0) := by bv_omega
  have hr0 : right = right + BitVec.ofNat 64 (8 * 0) := by bv_omega
  rw [hd0, hl0, hr0]
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hDst, ⟨hL, ⟨hR, hK⟩⟩⟩⟩⟩⟩⟩
  -- +00..+08: mov x10, xzr; mov x8, xzr; mov x9, xzr
  have hdec0 : Arm64.decode 0xaa1f03ea#32 =
      some (.logicalShift .W64 .ORR (.gpr 10#5) .xzr .xzr .LSL 0) := by decide
  have hdec1 : Arm64.decode 0xaa1f03e8#32 =
      some (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) := by decide
  have hdec2 : Arm64.decode 0xaa1f03e9#32 =
      some (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) := by decide
  have hdec3 : Arm64.decode 0xb4000202#32 = some (.cbz .W64 false (.gpr 2#5) 0x40#64) := by decide
  have hdec4 : Arm64.decode 0xb40001e4#32 = some (.cbz .W64 false (.gpr 4#5) 0x3c#64) := by decide
  let r0 : MachineRegs := { rb with x10 := 0#64 }
  have heval0 : AtomSep.evalPureInstr? mergePc (.logicalShift .W64 .ORR (.gpr 10#5) .xzr .xzr .LSL 0) rb =
      some (mergePc + 4#64, r0) := by
    have h0 : 0#64 ||| (0#64 <<< 0) = 0#64 := zero_or_shl0 0#64
    change some (mergePc + 4#64, { rb with x10 := 0#64 ||| (0#64 <<< 0) }) = some (mergePc + 4#64, r0)
    rw [h0]
  mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 0) halign rfl (by bv_omega) hdec0 rfl heval0)
  mt_frame; mt_intro hRegs
  let r1 : MachineRegs := { rb with x8 := 0#64, x10 := 0#64 }
  have heval1 : AtomSep.evalPureInstr? (mergePc + 4#64) (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) r0 =
      some (mergePc + 8#64, r1) := by
    have hpc : mergePc + 4#64 + 4#64 = mergePc + 8#64 := by bv_omega
    have h0 : 0#64 ||| (0#64 <<< 0) = 0#64 := zero_or_shl0 0#64
    change some (mergePc + 4#64 + 4#64, { rb with x8 := 0#64 ||| (0#64 <<< 0), x10 := 0#64 }) = some (mergePc + 8#64, r1)
    rw [hpc, h0]
  mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 1) (mod4_add halign (by decide)) rfl rfl hdec1 rfl heval1)
  mt_frame; mt_intro hRegs
  let r2 : MachineRegs := { rb with x8 := 0#64, x9 := 0#64, x10 := 0#64 }
  have heval2 : AtomSep.evalPureInstr? (mergePc + 8#64) (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) r1 =
      some (mergePc + 0xc#64, r2) := by
    have hpc : mergePc + 8#64 + 4#64 = mergePc + 0xc#64 := by bv_omega
    have h0 : 0#64 ||| (0#64 <<< 0) = 0#64 := zero_or_shl0 0#64
    change some (mergePc + 8#64 + 4#64, { rb with x8 := 0#64, x9 := 0#64 ||| (0#64 <<< 0), x10 := 0#64 }) = some (mergePc + 0xc#64, r2)
    rw [hpc, h0]
  mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 2) (mod4_add halign (by decide)) rfl rfl hdec2 rfl heval2)
  mt_frame; mt_intro hRegs
  cases lxs with
  | nil =>
    have heval3 : AtomSep.evalPureInstr? (mergePc + 0xc#64) (.cbz .W64 false (.gpr 2#5) 0x40#64) r2 =
        some (mergePc + 0x4c#64, r2) := by
      have hpc : mergePc + 0xc#64 + 0x40#64 = mergePc + 0x4c#64 := by bv_omega
      simp [AtomSep.evalPureInstr?, r2, hx2, hpc,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 3) (mod4_add halign (by decide)) rfl rfl hdec3 rfl heval3)
    mt_frame; mt_intro hRegs
    mt_apply (merge_tail_left (dst := dst) (left := left) (right := right) (dqL := dqL) (dqR := dqR) halign
      (i := 0) (j := 0) (lRem := []) (rRem := rxs) (dstRem := dstOld) (rb := r2) (r := r)
      hdst (by simpa using hbound) hx0 hx1 (by simpa using hx2) hx3 (by simpa using hx4) rfl rfl rfl)
    mt_frame; mt_intro %rbF %hF hRegsF hExclF hDstF hLF hRF
    have hmer : [] ++ rxs = mergeU64 [] rxs := by simp [mergeU64]
    mt_apply (rewrite_hyp_wp (show ptsToU64sRaw (Extra := Extra) (dst + BitVec.ofNat 64 (8 * (0 + 0))) (.own 1) ([] ++ rxs) =
      ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (0 + 0))) (.own 1) (mergeU64 [] rxs) by rw [hmer]))
    mt_frame; mt_intro hDstF'
    mt_specialize hK with %rbF
    have hPost : PreservesCalleeRegs rb rbF :=
      PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF
    mt_apply (apply_pure_k5 hPost)
    mt_frame
  | cons x lTail =>
    have hnzL : (BitVec.ofNat 64 (lTail.length + 1) == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by simp at hbound; omega)] at this; omega
    have heval3 : AtomSep.evalPureInstr? (mergePc + 0xc#64) (.cbz .W64 false (.gpr 2#5) 0x40#64) r2 =
        some (mergePc + 0x10#64, r2) := by
      have hpc : mergePc + 0xc#64 + 4#64 = mergePc + 0x10#64 := by bv_omega
      simp [AtomSep.evalPureInstr?, r2, hx2, hnzL, hpc,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
    mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 3) (mod4_add halign (by decide)) rfl rfl hdec3 rfl heval3)
    mt_frame; mt_intro hRegs
    cases rxs with
    | nil =>
      have heval4 : AtomSep.evalPureInstr? (mergePc + 0x10#64) (.cbz .W64 false (.gpr 4#5) 0x3c#64) r2 =
          some (mergePc + 0x4c#64, r2) := by
        have hpc : mergePc + 0x10#64 + 0x3c#64 = mergePc + 0x4c#64 := by bv_omega
        simp [AtomSep.evalPureInstr?, r2, hx4, hpc,
          MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
      mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 4) (mod4_add halign (by decide)) rfl rfl hdec4 rfl heval4)
      mt_frame; mt_intro hRegs
      mt_apply (merge_tail_left (dst := dst) (left := left) (right := right) (dqL := dqL) (dqR := dqR) halign
        (i := 0) (j := 0) (lRem := x :: lTail) (rRem := []) (dstRem := dstOld) (rb := r2) (r := r)
        hdst (by simpa using hbound) hx0 hx1 (by simpa using hx2) hx3 (by simpa using hx4) rfl rfl rfl)
      mt_frame; mt_intro %rbF %hF hRegsF hExclF hDstF hLF hRF
      have hmer : (x :: lTail) ++ [] = mergeU64 (x :: lTail) [] := by simp [mergeU64]
      mt_apply (rewrite_hyp_wp (show ptsToU64sRaw (Extra := Extra) (dst + BitVec.ofNat 64 (8 * (0 + 0))) (.own 1) ((x :: lTail) ++ []) =
        ptsToU64sRaw (dst + BitVec.ofNat 64 (8 * (0 + 0))) (.own 1) (mergeU64 (x :: lTail) []) by rw [hmer]))
      mt_frame; mt_intro hDstF'
      mt_specialize hK with %rbF
      have hPost : PreservesCalleeRegs rb rbF :=
        PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF
      mt_apply (apply_pure_k5 hPost)
      mt_frame
    | cons y rTail =>
      have hnzR : (BitVec.ofNat 64 (rTail.length + 1) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by simp at hbound; omega)] at this; omega
      have heval4 : AtomSep.evalPureInstr? (mergePc + 0x10#64) (.cbz .W64 false (.gpr 4#5) 0x3c#64) r2 =
          some (mergePc + 0x14#64, r2) := by
        have hpc : mergePc + 0x10#64 + 4#64 = mergePc + 0x14#64 := by bv_omega
        simp [AtomSep.evalPureInstr?, r2, hx4, hnzR, hpc,
          MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
      mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 4) (mod4_add halign (by decide)) rfl rfl hdec4 rfl heval4)
      mt_frame; mt_intro hRegs
      -- +14..+1c: mov x9, xzr; mov x8, xzr; mov x10, xzr (idempotent on r2!)
      have heval5 : AtomSep.evalPureInstr? (mergePc + 0x14#64) (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) r2 =
          some (mergePc + 0x18#64, r2) := by
        have hpc : mergePc + 0x14#64 + 4#64 = mergePc + 0x18#64 := by bv_omega
        have h0 : 0#64 ||| (0#64 <<< 0) = 0#64 := zero_or_shl0 0#64
        change some (mergePc + 0x14#64 + 4#64, { r2 with x9 := 0#64 ||| (0#64 <<< 0) }) = some (mergePc + 0x18#64, r2)
        rw [hpc, h0]
      mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 5) (mod4_add halign (by decide)) rfl rfl hdec2 rfl heval5)
      mt_frame; mt_intro hRegs
      have heval6 : AtomSep.evalPureInstr? (mergePc + 0x18#64) (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) r2 =
          some (mergePc + 0x1c#64, r2) := by
        have hpc : mergePc + 0x18#64 + 4#64 = mergePc + 0x1c#64 := by bv_omega
        have h0 : 0#64 ||| (0#64 <<< 0) = 0#64 := zero_or_shl0 0#64
        change some (mergePc + 0x18#64 + 4#64, { r2 with x8 := 0#64 ||| (0#64 <<< 0) }) = some (mergePc + 0x1c#64, r2)
        rw [hpc, h0]
      mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 6) (mod4_add halign (by decide)) rfl rfl hdec1 rfl heval6)
      mt_frame; mt_intro hRegs
      have heval7 : AtomSep.evalPureInstr? (mergePc + 0x1c#64) (.logicalShift .W64 .ORR (.gpr 10#5) .xzr .xzr .LSL 0) r2 =
          some (mergePc + 0x20#64, r2) := by
        have hpc : mergePc + 0x1c#64 + 4#64 = mergePc + 0x20#64 := by bv_omega
        have h0 : 0#64 ||| (0#64 <<< 0) = 0#64 := zero_or_shl0 0#64
        change some (mergePc + 0x1c#64 + 4#64, { r2 with x10 := 0#64 ||| (0#64 <<< 0) }) = some (mergePc + 0x20#64, r2)
        rw [hpc, h0]
      mt_apply (step_pure_ws (ws := mtMergeU64Words) (fnPc := mergePc) (i := 7) (mod4_add halign (by decide)) rfl rfl hdec0 rfl heval7)
      mt_frame; mt_intro hRegs
      mt_apply (merge_main_loop (dst := dst) (left := left) (right := right) (dqL := dqL) (dqR := dqR) halign
        ((x :: lTail).length + (y :: rTail).length) 0 0 (x :: lTail) (y :: rTail) dstOld r2 r
        rfl (by simp) (by simp) hdst (by simpa using hbound)
        hx0 hx1 (by simpa using hx2) hx3 (by simpa using hx4) rfl rfl rfl)
      mt_frame

/-! ## 4. Part B: `mt_sort_u64` Copy Loop, Stack Frame Split, & Recursive Specification -/

/-- Copy-back loop (`+0x60 .. +0x6c` -> `+0x70`): copies `src` (`src ≠ []`) from `x20` (`tmp`)
    into `x21` (`a`), decrementing `x19` to `0`. -/
private theorem sort_copy_loop {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {sortPc : BitVec 64} {wMerge : BitVec 32}
    (halign : sortPc.toNat % 4 = 0) :
    ∀ (src dstOld : List (BitVec 64)) (aPtr tmpPtr : BitVec 64) (rb : MachineRegs) (r : ExclRes),
      src ≠ [] →
      dstOld.length = src.length →
      8 * src.length < 2 ^ 64 →
      rb.x19 = BitVec.ofNat 64 src.length →
      rb.x20 = tmpPtr →
      rb.x21 = aPtr →
      iprop(codeWords (Extra := Extra) sortPc (mtSortU64Words wMerge) ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToU64sRaw aPtr (.own 1) dstOld ∗ ptsToU64sRaw tmpPtr (.own 1) src ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.sp = rb.sp ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
               rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToU64sRaw aPtr (.own 1) src -∗ ptsToU64sRaw tmpPtr (.own 1) src -∗
              wpStop prog stop tid E (sortPc + 0x70#64))) ⊢
        wpStop prog stop tid E (sortPc + 0x60#64) := by
  intro src
  induction src with
  | nil => intro _ _ _ _ _ hne; exact False.elim (hne rfl)
  | cons x rest ih =>
    intro dstOld aPtr tmpPtr rb r _ hlen hbound hx19 hx20 hx21
    cases dstOld with
    | nil => simp at hlen
    | cons d0 dstTail =>
      have hlen_t : dstTail.length = rest.length := by simp at hlen; omega
      rw [ptsToU64sRaw_cons aPtr (.own 1) d0 dstTail (by simp at hbound ⊢; omega),
          ptsToU64sRaw_cons aPtr (.own 1) x rest (by simp at hbound ⊢; omega),
          ptsToU64sRaw_cons tmpPtr (.own 1) x rest (by simp at hbound ⊢; omega)]
      mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨⟨hD0, hDT⟩, ⟨⟨hX, hXT⟩, hK⟩⟩⟩⟩⟩⟩
      -- +60: ldr x8, [x20], #8
      have hdec24 : Arm64.decode 0xf8408688#32 =
          some (.ldr .W64 .W64 false (.gpr 8#5) (.PostIndex (.gpr 20#5) 8#64)) := by decide
      let r24 : MachineRegs := { rb with x20 := tmpPtr + 8#64, x8 := x }
      mt_apply (step_ldr64_postIdx_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 24) (ea := tmpPtr) (v := x) (dq := .own 1)
        (rb := rb) (rb' := r24) (mod4_add halign (by decide)) rfl rfl hdec24 (by intro h; cases h)
        (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx20)
        (by rw [show rb.writeReg64 (.gpr 20#5) (tmpPtr + 8#64) = { rb with x20 := tmpPtr + 8#64 } from rfl]; rfl))
      mt_frame; mt_intro hRegs hX
      -- +64: subs x19, x19, #1
      have hdec25 : Arm64.decode 0xf1000673#32 =
          some (.addSubImm .W64 .SUBS (.gpr 19#5) (.gpr 19#5) 1#12 false) := by decide
      let r25 : MachineRegs := { r24 with x19 := BitVec.ofNat 64 rest.length, pstate := subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64 }
      have heval25 : AtomSep.evalPureInstr? (sortPc + 0x64#64)
          (.addSubImm .W64 .SUBS (.gpr 19#5) (.gpr 19#5) 1#12 false) r24 =
          some (sortPc + 0x68#64, r25) := by
        have hpc : sortPc + 0x64#64 + 4#64 = sortPc + 0x68#64 := by bv_omega
        have hv1 : r24.x19 - 1#64 = BitVec.ofNat 64 rest.length := by
          change rb.x19 - 1#64 = _; rw [hx19]; simp only [List.length_cons]; bv_omega
        have hv2 : subPState r24.x19 1#64 = subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64 := by
          change subPState rb.x19 1#64 = _; rw [hx19]; simp only [List.length_cons]
        change some (sortPc + 0x64#64 + 4#64,
          { r24 with x19 := r24.x19 - 1#64, pstate := subPState r24.x19 1#64 }) =
          some (sortPc + 0x68#64, r25)
        rw [hpc, hv1, hv2]
      rw [show sortPc + 0x60#64 + 4#64 = sortPc + 0x64#64 by bv_omega]
      mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 25) (mod4_add halign (by decide)) rfl rfl hdec25 rfl heval25)
      mt_frame; mt_intro hRegs
      -- +68: str x8, [x21], #8
      have hdec26 : Arm64.decode 0xf80086a8#32 =
          some (.str .W64 (.gpr 8#5) (.PostIndex (.gpr 21#5) 8#64)) := by decide
      let r26 : MachineRegs := { r25 with x21 := aPtr + 8#64 }
      mt_apply (step_str64_postIdx_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 26) (ea := aPtr) (old := d0) (val := x)
        (rb := r25) (rb' := r26) (r := r) (mod4_add halign (by decide)) rfl rfl hdec26 (by decide)
        (by change rb.x21 = aPtr; exact hx21) rfl rfl)
      mt_frame; mt_intro hRegs hExcl hD0
      -- +6c: b.ne 0x60
      have hdec27 : Arm64.decode 0x54ffffa1#32 = some (.bCond .NE 0xfffffffffffffff4#64) := by decide
      rw [show sortPc + 0x68#64 + 4#64 = sortPc + 0x6c#64 by bv_omega]
      cases rest with
      | nil =>
        have hdst_nil : dstTail = [] := List.eq_nil_of_length_eq_zero hlen_t
        subst hdst_nil
        have hcond : ConditionHolds .NE r26.pstate = false := by
          change ConditionHolds .NE (subPState 1#64 1#64) = false; simp
        have heval27 : AtomSep.evalPureInstr? (sortPc + 0x6c#64) (.bCond .NE 0xfffffffffffffff4#64) r26 =
            some (sortPc + 0x70#64, r26) := by
          have hpc : sortPc + 0x6c#64 + 4#64 = sortPc + 0x70#64 := by bv_omega
          simp [AtomSep.evalPureInstr?, hcond, hpc]
        mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 27) (mod4_add halign (by decide)) rfl rfl hdec27 rfl heval27)
        mt_frame; mt_intro hRegs
        mt_specialize hK with %r26
        have hPost : r26.sp = rb.sp ∧ r26.x25 = rb.x25 ∧ r26.x26 = rb.x26 ∧
            r26.x27 = rb.x27 ∧ r26.x28 = rb.x28 ∧ r26.x29 = rb.x29 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        mt_apply (apply_pure_k4 hPost)
        mt_frame
      | cons x2 rest2 =>
        have hcond : ConditionHolds .NE r26.pstate = true := by
          change ConditionHolds .NE (subPState (BitVec.ofNat 64 (rest2.length + 2)) 1#64) = true
          simp only [AtomSep.conditionHolds_NE_subPState, bne_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by simp at hbound; omega)] at this; omega
        have heval27 : AtomSep.evalPureInstr? (sortPc + 0x6c#64) (.bCond .NE 0xfffffffffffffff4#64) r26 =
            some (sortPc + 0x60#64, r26) := by
          have hpc : sortPc + 0x6c#64 + 0xfffffffffffffff4#64 = sortPc + 0x60#64 := by bv_omega
          simp [AtomSep.evalPureInstr?, hcond, hpc]
        mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 27) (mod4_add halign (by decide)) rfl rfl hdec27 rfl heval27)
        mt_frame; mt_intro hRegs
        mt_apply (ih dstTail (aPtr + 8#64) (tmpPtr + 8#64) r26 none (by simp)
          hlen_t (by simp at hbound ⊢; omega) rfl rfl rfl)
        mt_frame; mt_intro %rbF %hF hRegsF hExclF hDTF hXTF
        mt_specialize hK with %rbF
        mt_apply (apply_pure_k4 hF)
        mt_frame

/-- Split a 64-byte stack frame (`ptsToBytes base (.own 1) bs` with `bs.length = 64`) into
    eight `ptsTo64` slots (`+0x00, +0x08, +0x10, +0x18, +0x20, +0x28, +0x30, +0x38`). -/
private theorem ptsToBytes_split64_to_slots {Extra : Nat → Iris.GFunctor}
    (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 64) :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64,
      ptsToBytes (Extra := Extra) base (.own 1) bs =
        iprop(ptsTo64 base (.own 1) v0 ∗
              ptsTo64 (base + 0x08#64) (.own 1) v1 ∗
              ptsTo64 (base + 0x10#64) (.own 1) v2 ∗
              ptsTo64 (base + 0x18#64) (.own 1) v3 ∗
              ptsTo64 (base + 0x20#64) (.own 1) v4 ∗
              ptsTo64 (base + 0x28#64) (.own 1) v5 ∗
              ptsTo64 (base + 0x30#64) (.own 1) v6 ∗
              ptsTo64 (base + 0x38#64) (.own 1) v7) := by
  have h8 : bs.length % 8 = 0 := by omega
  have hU := ptsToU64sRaw_of_ptsToBytes (Extra := Extra) base (.own 1) bs h8
  have hlenU : (bytesToU64s bs).length = 8 := by
    have h1 := u64ArrayBytes_length (bytesToU64s bs)
    rw [u64ArrayBytes_bytesToU64s bs h8, hlen] at h1; omega
  rcases h_eq : bytesToU64s bs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [h_eq] at hlenU
  · simp [h_eq] at hlenU
  · simp [h_eq] at hlenU
  · simp [h_eq] at hlenU
  · simp [h_eq] at hlenU
  · simp [h_eq] at hlenU
  · simp [h_eq] at hlenU
  · simp [h_eq] at hlenU
  · cases rest with
    | cons _ _ => simp [h_eq] at hlenU
    | nil =>
      refine ⟨v0, v1, v2, v3, v4, v5, v6, v7, ?_⟩
      rw [hU, h_eq]
      rw [ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
          ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
          ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
          ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
          ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
          ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
          ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
          ptsToU64sRaw_singleton]
      have ha1 : base + 8#64 + 8#64 = base + 0x10#64 := by bv_omega
      have ha2 : base + 0x10#64 + 8#64 = base + 0x18#64 := by bv_omega
      have ha3 : base + 0x18#64 + 8#64 = base + 0x20#64 := by bv_omega
      have ha4 : base + 0x20#64 + 8#64 = base + 0x28#64 := by bv_omega
      have ha5 : base + 0x28#64 + 8#64 = base + 0x30#64 := by bv_omega
      have ha6 : base + 0x30#64 + 8#64 = base + 0x38#64 := by bv_omega
      simp only [ha1, ha2, ha3, ha4, ha5, ha6]

/-- Recombine eight `ptsTo64` slots back into a 64-byte `ptsToBytes`. -/
private theorem ptsToBytes_join64_of_slots {Extra : Nat → Iris.GFunctor}
    (base v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) base (.own 1) v0 ∗
          ptsTo64 (base + 0x08#64) (.own 1) v1 ∗
          ptsTo64 (base + 0x10#64) (.own 1) v2 ∗
          ptsTo64 (base + 0x18#64) (.own 1) v3 ∗
          ptsTo64 (base + 0x20#64) (.own 1) v4 ∗
          ptsTo64 (base + 0x28#64) (.own 1) v5 ∗
          ptsTo64 (base + 0x30#64) (.own 1) v6 ∗
          ptsTo64 (base + 0x38#64) (.own 1) v7) =
      ptsToBytes base (.own 1) (u64ArrayBytes [v0, v1, v2, v3, v4, v5, v6, v7]) := by
  rw [← ptsToU64sRaw_eq_ptsToBytes]
  rw [ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
      ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
      ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
      ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
      ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
      ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
      ptsToU64sRaw_cons (Extra := Extra) _ (.own 1) _ _ (by simp),
      ptsToU64sRaw_singleton]
  have ha1 : base + 8#64 + 8#64 = base + 0x10#64 := by bv_omega
  have ha2 : base + 0x10#64 + 8#64 = base + 0x18#64 := by bv_omega
  have ha3 : base + 0x18#64 + 8#64 = base + 0x20#64 := by bv_omega
  have ha4 : base + 0x20#64 + 8#64 = base + 0x28#64 := by bv_omega
  have ha5 : base + 0x28#64 + 8#64 = base + 0x30#64 := by bv_omega
  have ha6 : base + 0x30#64 + 8#64 = base + 0x38#64 := by bv_omega
  simp only [ha1, ha2, ha3, ha4, ha5, ha6]

/-- Internal strong-induction proof of `mt_sort_u64_spec` parameterized by `n = xs.length`. -/
private theorem mt_sort_u64_aux {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {sortPc mergePc : BitVec 64} {wMerge : BitVec 32}
    (halignS : sortPc.toNat % 4 = 0)
    (halignM : mergePc.toNat % 4 = 0)
    (hdecMerge : Arm64.decode wMerge = some (.bl (mergePc - (sortPc + 0x5c#64)))) :
    ∀ (n : Nat) (a tmp : BitVec 64) (xs tmpOld : List (BitVec 64))
      (stkCap : Nat) (stkBytes : List (BitVec 8)) (rb : MachineRegs) (r : ExclRes),
      xs.length = n →
      tmpOld.length = n →
      8 * n < 2 ^ 64 →
      sortStackNeed n ≤ stkCap →
      stkCap < 2 ^ 64 →
      stkBytes.length = stkCap →
      rb.sp.toNat % 16 = 0 →
      rb.x0 = a → rb.x1 = tmp → rb.x2 = BitVec.ofNat 64 n →
      iprop(codeWords (Extra := Extra) sortPc (mtSortU64Words wMerge) ∗
            codeWords mergePc mtMergeU64Words ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToU64sRaw a (.own 1) xs ∗ ptsToU64sRaw tmp (.own 1) tmpOld ∗
            ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
            (∀ rb' : MachineRegs,
              ⌜PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToU64sRaw a (.own 1) (sortU64 xs) -∗
              (∃ tmp' : List (BitVec 64), ⌜tmp'.length = n⌝ ∗ ptsToU64sRaw tmp (.own 1) tmp') -∗
              (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
                ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E sortPc := by
  intro n
  refine Nat.strongRecOn n (fun n ih => ?_)
  intro a tmp xs tmpOld stkCap stkBytes rb r hlenX hlenT hbound hstk hstkCap hstkLen hsp hx0 hx1 hx2
  mt_start as ⟨#hCodeS, ⟨#hCodeM, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hA, ⟨hTmp, ⟨hStk, hK⟩⟩⟩⟩⟩⟩⟩⟩
  -- +00: cmp x2, #2
  have hdec0 : Arm64.decode 0xf100085f#32 =
      some (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 2#12 false) := by decide
  have hdec1 : Arm64.decode 0x540003e3#32 = some (.bCond .CC 0x7c#64) := by decide
  have hdec32 : Arm64.decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide
  let r0 : MachineRegs := { rb with pstate := subPState (BitVec.ofNat 64 n) 2#64 }
  have heval0 : AtomSep.evalPureInstr? sortPc (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 2#12 false) rb =
      some (sortPc + 4#64, r0) := by
    have hps : subPState rb.x2 (BitVec.zeroExtend 64 2#12) = subPState (BitVec.ofNat 64 n) 2#64 := by
      have h2 : BitVec.zeroExtend 64 2#12 = 2#64 := by decide
      rw [hx2, h2]
    change some (sortPc + 4#64, { rb with pstate := subPState rb.x2 (BitVec.zeroExtend 64 2#12) }) = some (sortPc + 4#64, r0)
    rw [hps]
  mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 0) halignS rfl (by bv_omega) hdec0 rfl heval0)
  mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
  by_cases hn2 : n < 2
  · -- Base case: n < 2, branch to +80 (ret)
    have hcond : ConditionHolds .CC r0.pstate = true := by
      change ConditionHolds .CC (subPState (BitVec.ofNat 64 n) 2#64) = true
      simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq]
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (2#64 : BitVec 64).toNat = 2 := rfl; omega
    have heval1 : AtomSep.evalPureInstr? (sortPc + 4#64) (.bCond .CC 0x7c#64) r0 =
        some (sortPc + 0x80#64, r0) := by
      have hpc : sortPc + 4#64 + 0x7c#64 = sortPc + 0x80#64 := by rw [BitVec.add_assoc]; rfl
      simp [AtomSep.evalPureInstr?, hcond, hpc]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 1) (mod4_add halignS (by decide)) rfl rfl hdec1 rfl heval1)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    have heval32 : AtomSep.evalPureInstr? (sortPc + 0x80#64) (.ret (.gpr 30#5)) r0 =
        some (rb.x30, r0) := by
      simp [AtomSep.evalPureInstr?, r0, MachineRegs.readReg64, MachineRegs.readGpr]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 32) (mod4_add halignS (by decide)) rfl rfl hdec32 rfl heval32)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    mt_apply (forget_excl_wpStop (r := r))
    mt_frame [hExcl]; mt_intro hExcl
    have hsort_base : sortU64 xs = xs := by unfold sortU64; simp [show xs.length ≤ 1 by omega]
    rw [hsort_base]
    mt_specialize hK with %r0
    have hPost : PreservesCalleeRegs rb r0 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    mt_apply (apply_pure_k5 hPost)
    mt_frame [hK, hRegs, hExcl, hA]
    mt_splitl [hTmp]
    · mt_exists tmpOld; mt_splitl []
      · mt_pure; exact hlenT
      · mt_exact hTmp
    · mt_exists stkBytes; mt_splitl []
      · mt_pure; exact hstkLen
      · mt_exact hStk
  · -- Recursive case: 2 ≤ n
    have hn_ge2 : 2 ≤ n := by omega
    have hstk64 : 64 ≤ stkCap := by
      have h1 := sortStackNeed_left_le hn_ge2; omega
    have hcond : ConditionHolds .CC r0.pstate = false := by
      change ConditionHolds .CC (subPState (BitVec.ofNat 64 n) 2#64) = false
      simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not]
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (2#64 : BitVec 64).toNat = 2 := rfl; omega
    have heval1 : AtomSep.evalPureInstr? (sortPc + 4#64) (.bCond .CC 0x7c#64) r0 =
        some (sortPc + 8#64, r0) := by
      have hpc : sortPc + 4#64 + 4#64 = sortPc + 8#64 := by rw [BitVec.add_assoc]; rfl
      simp [AtomSep.evalPureInstr?, hcond, hpc]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 1) (mod4_add halignS (by decide)) rfl rfl hdec1 rfl heval1)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- Split stack into lower (stkCap - 64) bytes + upper 64-byte frame at sp' = rb.sp - 64
    let sp' : BitVec 64 := rb.sp + 0xffffffffffffffc0#64
    have hsp'_eq : sp' = rb.sp - 64#64 := by dsimp only [sp']; bv_omega
    have hsp'_align : sp'.toNat % 16 = 0 := mod16_sub64 hsp
    have hlow_addr : rb.sp - BitVec.ofNat 64 stkCap = sp' - BitVec.ofNat 64 (stkCap - 64) := by
      rw [hsp'_eq]; bv_omega
    have hframe_addr : rb.sp - BitVec.ofNat 64 stkCap + BitVec.ofNat 64 (stkCap - 64) = sp' := by
      rw [hsp'_eq]; bv_omega
    have hstk_split : ptsToBytes (Extra := Extra) (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes =
        iprop(ptsToBytes (sp' - BitVec.ofNat 64 (stkCap - 64)) (.own 1) (stkBytes.take (stkCap - 64)) ∗
              ptsToBytes sp' (.own 1) (stkBytes.drop (stkCap - 64))) := by
      have h1 : stkBytes = stkBytes.take (stkCap - 64) ++ stkBytes.drop (stkCap - 64) :=
        (List.take_append_drop (stkCap - 64) stkBytes).symm
      conv => lhs; rw [h1]
      rw [ptsToBytes_append _ (.own 1) _ _ (by simp [List.length_take, List.length_drop, hstkLen]; omega)]
      have hmin : (stkBytes.take (stkCap - 64)).length = stkCap - 64 := by
        rw [List.length_take, hstkLen]; omega
      rw [hmin, hframe_addr, hlow_addr]
    obtain ⟨sv0, sv1, sv2, sv3, sv4, sv5, sv6, sv7, hframe_slots⟩ :=
      ptsToBytes_split64_to_slots (Extra := Extra) sp' (stkBytes.drop (stkCap - 64))
        (by simp [List.length_drop, hstkLen]; omega)
    mt_apply (rewrite_hyp_wp (hstk_split.trans (by rw [hframe_slots])))
    mt_frame [hStk]; mt_intro hStk'
    mt_cases hStk' as ⟨hStkLow, ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, hS7⟩⟩⟩⟩⟩⟩⟩⟩
    -- +08: str x30, [sp, #-0x40]!
    let r2 : MachineRegs := { rb with sp := sp', pstate := subPState (BitVec.ofNat 64 n) 2#64 }
    have hdec2 : Arm64.decode 0xf81c0ffe#32 =
        some (.str .W64 (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffc0#64)) := by decide
    mt_apply (step_str64_preIdx_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 2) (ea := sp') (old := sv0) (val := rb.x30)
      (rb := r0) (rb' := r2) (r := r) (mod4_add halignS (by decide)) rfl rfl hdec2 (fun _ => hsp) rfl rfl rfl)
    mt_frame [hCodeS, hErased, hRegs, hExcl, hS0]; mt_intro hRegs hExcl hS0
    -- +0c: stp x22, x21, [sp, #0x20]
    have hdec3 : Arm64.decode 0xa90257f6#32 =
        some (.stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x20#64)) := by decide
    have ha28 : sp' + 0x20#64 + 8#64 = sp' + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    rw [show sortPc + 8#64 + 4#64 = sortPc + 0xc#64 by rw [BitVec.add_assoc]; rfl]
    mt_apply (step_stp64_offset_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 3) (ea := sp' + 0x20#64)
      (old1 := sv4) (old2 := sv5) (val1 := rb.x22) (val2 := rb.x21) (rb := r2) (r := none)
      (mod4_add halignS (by decide)) rfl rfl hdec3 (fun _ => hsp'_align) rfl rfl rfl)
    mt_frame [hCodeS, hErased, hRegs, hExcl, hS4]
    rw [ha28]; mt_frame [hS5]
    mt_intro hRegs hExcl hS4 hS5
    -- +10: lsr x22, x2, #1
    have hdec4 : Arm64.decode 0xd341fc56#32 =
        some (.bitfield .W64 .UBFM (.gpr 22#5) (.gpr 2#5) 1 63) := by decide
    let mid : Nat := n / 2
    let r4 : MachineRegs := { rb with sp := sp', x22 := BitVec.ofNat 64 mid, pstate := subPState (BitVec.ofNat 64 n) 2#64 }
    have heval4 : AtomSep.evalPureInstr? (sortPc + 0x10#64)
        (.bitfield .W64 .UBFM (.gpr 22#5) (.gpr 2#5) 1 63) r2 =
        some (sortPc + 0x14#64, r4) := by
      have hpc : sortPc + 0x10#64 + 4#64 = sortPc + 0x14#64 := by rw [BitVec.add_assoc]; rfl
      have hlsr : Arm64.evalBitfield .W64 .UBFM r2.x22 r2.x2 1 63 = BitVec.ofNat 64 mid := by
        change Arm64.evalBitfield .W64 .UBFM rb.x22 rb.x2 1 63 = _
        rw [hx2]; unfold Arm64.evalBitfield
        change (BitVec.ofNat 64 n >>> 1) = BitVec.ofNat 64 mid
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by dsimp only [mid]; omega)]
        exact Nat.shiftRight_eq_div_pow n 1
      change some (sortPc + 0x10#64 + 4#64, { rb with sp := sp', x22 := Arm64.evalBitfield .W64 .UBFM r2.x22 r2.x2 1 63, pstate := subPState (BitVec.ofNat 64 n) 2#64 }) =
        some (sortPc + 0x14#64, r4)
      rw [hpc, hlsr]
    rw [show sortPc + 0xc#64 + 4#64 = sortPc + 0x10#64 by rw [BitVec.add_assoc]; rfl]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 4) (mod4_add halignS (by decide)) rfl rfl hdec4 rfl heval4)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +14: mov x21, x0
    have hdec5 : Arm64.decode 0xaa0003f5#32 =
        some (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0) := by decide
    let r5 : MachineRegs := { rb with sp := sp', x21 := a, x22 := BitVec.ofNat 64 mid, pstate := subPState (BitVec.ofNat 64 n) 2#64 }
    have heval5 : AtomSep.evalPureInstr? (sortPc + 0x14#64)
        (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0) r4 =
        some (sortPc + 0x18#64, r5) := by
      have hpc : sortPc + 0x14#64 + 4#64 = sortPc + 0x18#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (rb.x0 <<< 0) = a := by rw [hx0]; exact zero_or_shl0 a
      change some (sortPc + 0x14#64 + 4#64, { rb with sp := sp', x21 := 0#64 ||| (rb.x0 <<< 0), x22 := BitVec.ofNat 64 mid, pstate := subPState (BitVec.ofNat 64 n) 2#64 }) =
        some (sortPc + 0x18#64, r5)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 5) (mod4_add halignS (by decide)) rfl rfl hdec5 rfl heval5)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +18: stp x20, x19, [sp, #0x30]
    have hdec6 : Arm64.decode 0xa9034ff4#32 =
        some (.stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x30#64)) := by decide
    have ha38 : sp' + 0x30#64 + 8#64 = sp' + 0x38#64 := by rw [BitVec.add_assoc]; rfl
    mt_apply (step_stp64_offset_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 6) (ea := sp' + 0x30#64)
      (old1 := sv6) (old2 := sv7) (val1 := rb.x20) (val2 := rb.x19) (rb := r5) (r := none)
      (mod4_add halignS (by decide)) rfl rfl hdec6 (fun _ => hsp'_align) rfl rfl rfl)
    mt_frame [hCodeS, hErased, hRegs, hExcl, hS6]
    rw [ha38]; mt_frame [hS7]
    mt_intro hRegs hExcl hS6 hS7
    -- +1c: mov x19, x2
    have hdec7 : Arm64.decode 0xaa0203f3#32 =
        some (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0) := by decide
    let r7 : MachineRegs := { rb with sp := sp', x19 := BitVec.ofNat 64 n, x21 := a, x22 := BitVec.ofNat 64 mid, pstate := subPState (BitVec.ofNat 64 n) 2#64 }
    have heval7 : AtomSep.evalPureInstr? (sortPc + 0x1c#64)
        (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0) r5 =
        some (sortPc + 0x20#64, r7) := by
      have hpc : sortPc + 0x1c#64 + 4#64 = sortPc + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (rb.x2 <<< 0) = BitVec.ofNat 64 n := by rw [hx2]; exact zero_or_shl0 _
      change some (sortPc + 0x1c#64 + 4#64, { rb with sp := sp', x19 := 0#64 ||| (rb.x2 <<< 0), x21 := a, x22 := BitVec.ofNat 64 mid, pstate := subPState (BitVec.ofNat 64 n) 2#64 }) =
        some (sortPc + 0x20#64, r7)
      rw [hpc, hv]
    rw [show sortPc + 0x18#64 + 4#64 = sortPc + 0x1c#64 by rw [BitVec.add_assoc]; rfl]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 7) (mod4_add halignS (by decide)) rfl rfl hdec7 rfl heval7)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +20: mov x20, x1
    have hdec8 : Arm64.decode 0xaa0103f4#32 =
        some (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0) := by decide
    let r8 : MachineRegs := { rb with sp := sp', x19 := BitVec.ofNat 64 n, x20 := tmp, x21 := a, x22 := BitVec.ofNat 64 mid, pstate := subPState (BitVec.ofNat 64 n) 2#64 }
    have heval8 : AtomSep.evalPureInstr? (sortPc + 0x20#64)
        (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0) r7 =
        some (sortPc + 0x24#64, r8) := by
      have hpc : sortPc + 0x20#64 + 4#64 = sortPc + 0x24#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (rb.x1 <<< 0) = tmp := by rw [hx1]; exact zero_or_shl0 tmp
      change some (sortPc + 0x20#64 + 4#64, { rb with sp := sp', x19 := BitVec.ofNat 64 n, x20 := 0#64 ||| (rb.x1 <<< 0), x21 := a, x22 := BitVec.ofNat 64 mid, pstate := subPState (BitVec.ofNat 64 n) 2#64 }) =
        some (sortPc + 0x24#64, r8)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 8) (mod4_add halignS (by decide)) rfl rfl hdec8 rfl heval8)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +24: mov x2, x22
    have hdec9 : Arm64.decode 0xaa1603e2#32 =
        some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0) := by decide
    let r9 : MachineRegs := { rb with sp := sp', x2 := BitVec.ofNat 64 mid, x19 := BitVec.ofNat 64 n, x20 := tmp, x21 := a, x22 := BitVec.ofNat 64 mid, pstate := subPState (BitVec.ofNat 64 n) 2#64 }
    have heval9 : AtomSep.evalPureInstr? (sortPc + 0x24#64)
        (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0) r8 =
        some (sortPc + 0x28#64, r9) := by
      have hpc : sortPc + 0x24#64 + 4#64 = sortPc + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (BitVec.ofNat 64 mid <<< 0) = BitVec.ofNat 64 mid := zero_or_shl0 _
      change some (sortPc + 0x24#64 + 4#64, { rb with sp := sp', x2 := 0#64 ||| (BitVec.ofNat 64 mid <<< 0), x19 := BitVec.ofNat 64 n, x20 := tmp, x21 := a, x22 := BitVec.ofNat 64 mid, pstate := subPState (BitVec.ofNat 64 n) 2#64 }) =
        some (sortPc + 0x28#64, r9)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 9) (mod4_add halignS (by decide)) rfl rfl hdec9 rfl heval9)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +28: stp x24, x23, [sp, #0x10]
    have hdec10 : Arm64.decode 0xa9015ff8#32 =
        some (.stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x10#64)) := by decide
    have ha18 : sp' + 0x10#64 + 8#64 = sp' + 0x18#64 := by rw [BitVec.add_assoc]; rfl
    mt_apply (step_stp64_offset_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 10) (ea := sp' + 0x10#64)
      (old1 := sv2) (old2 := sv3) (val1 := rb.x24) (val2 := rb.x23) (rb := r9) (r := none)
      (mod4_add halignS (by decide)) rfl rfl hdec10 (fun _ => hsp'_align) rfl rfl rfl)
    mt_frame [hCodeS, hErased, hRegs, hExcl, hS2]
    rw [ha18]; mt_frame [hS3]
    mt_intro hRegs hExcl hS2 hS3
    -- +2c: bl mt_sort_u64 (self, -0x2c)
    have hdec11 : Arm64.decode 0x97fffff5#32 = some (.bl 0xffffffffffffffd4#64) := by decide
    let r11 : MachineRegs := { rb with sp := sp', x2 := BitVec.ofNat 64 mid, x19 := BitVec.ofNat 64 n, x20 := tmp, x21 := a, x22 := BitVec.ofNat 64 mid, x30 := sortPc + 0x30#64, pstate := subPState (BitVec.ofNat 64 n) 2#64 }
    have heval11 : AtomSep.evalPureInstr? (sortPc + 0x2c#64) (.bl 0xffffffffffffffd4#64) r9 =
        some (sortPc, r11) := by
      have hpc1 : sortPc + 0x2c#64 + 0xffffffffffffffd4#64 = sortPc := by rw [BitVec.add_assoc]; simp
      have hpc2 : sortPc + 0x2c#64 + 4#64 = sortPc + 0x30#64 := by rw [BitVec.add_assoc]; rfl
      change some (sortPc + 0x2c#64 + 0xffffffffffffffd4#64, { rb with sp := sp', x2 := BitVec.ofNat 64 mid, x19 := BitVec.ofNat 64 n, x20 := tmp, x21 := a, x22 := BitVec.ofNat 64 mid, x30 := sortPc + 0x2c#64 + 4#64, pstate := subPState (BitVec.ofNat 64 n) 2#64 }) =
        some (sortPc, r11)
      rw [hpc1, hpc2]
    rw [show sortPc + 0x28#64 + 4#64 = sortPc + 0x2c#64 by rw [BitVec.add_assoc]; rfl]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 11) (mod4_add halignS (by decide)) rfl rfl hdec11 rfl heval11)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- Split a and tmp at mid
    mt_apply (rewrite_hyp_wp (ptsToU64sRaw_split_at (Extra := Extra) a (.own 1) xs mid (by dsimp only [mid]; omega) (by omega)))
    mt_frame [hA]; mt_intro hA'
    mt_cases hA' as ⟨hAL, hAR⟩
    mt_apply (rewrite_hyp_wp (ptsToU64sRaw_split_at (Extra := Extra) tmp (.own 1) tmpOld mid (by dsimp only [mid]; omega) (by omega)))
    mt_frame [hTmp]; mt_intro hTmp'
    mt_cases hTmp' as ⟨hTmpL, hTmpR⟩
    -- Recursive call 1: sort left half (mid < n)
    mt_apply (ih mid (by dsimp only [mid]; omega) a tmp (xs.take mid) (tmpOld.take mid)
      (stkCap - 64) (stkBytes.take (stkCap - 64)) r11 none
      (by simp [List.length_take, hlenX]; dsimp only [mid]; omega)
      (by simp [List.length_take, hlenT]; dsimp only [mid]; omega)
      (by dsimp only [mid]; omega)
      (by have := sortStackNeed_left_le hn_ge2; dsimp only [mid]; omega)
      (by omega)
      (by rw [List.length_take, hstkLen]; omega)
      hsp'_align hx0 hx1 rfl)
    mt_frame [hCodeS, hCodeM, hErased, hRegs, hExcl, hAL, hTmpL, hStkLow]
    mt_intro %rbL %hL_pres hRegsL hExclL hAL_sorted hTmpL_ex hStkL_ex
    mt_cases hTmpL_ex as ⟨%tmpL', ⟨%htmpL'_len, hTmpL'⟩⟩
    mt_cases hStkL_ex as ⟨%stkL', ⟨%hstkL'_len, hStkL'⟩⟩
    -- +30: add x23, x21, x22, lsl #3
    have hdec12 : Arm64.decode 0x8b160eb7#32 =
        some (.addSubShift .W64 .ADD (.gpr 23#5) (.gpr 21#5) (.gpr 22#5) .LSL 3) := by decide
    let aMid : BitVec 64 := a + BitVec.ofNat 64 (8 * mid)
    let r12 : MachineRegs := { rbL with x23 := aMid }
    have heval12 : AtomSep.evalPureInstr? (sortPc + 0x30#64)
        (.addSubShift .W64 .ADD (.gpr 23#5) (.gpr 21#5) (.gpr 22#5) .LSL 3) rbL =
        some (sortPc + 0x34#64, r12) := by
      have hpc : sortPc + 0x30#64 + 4#64 = sortPc + 0x34#64 := by rw [BitVec.add_assoc]; rfl
      have hv : rbL.x21 + (rbL.x22 <<< 3) = aMid := by
        rw [hL_pres.x21_eq, hL_pres.x22_eq, shift_lsl3_ofNat (n := mid) (by dsimp only [mid]; omega)]
      change some (sortPc + 0x30#64 + 4#64, { rbL with x23 := rbL.x21 + (rbL.x22 <<< 3) }) =
        some (sortPc + 0x34#64, r12)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 12) (mod4_add halignS (by decide)) rfl rfl hdec12 rfl heval12)
    mt_frame [hCodeS, hErased, hRegsL]; mt_intro hRegs
    -- +34: sub x24, x19, x19, lsr #1
    have hdec13 : Arm64.decode 0xcb530678#32 =
        some (.addSubShift .W64 .SUB (.gpr 24#5) (.gpr 19#5) (.gpr 19#5) .LSR 1) := by decide
    let rLen : Nat := n - mid
    let r13 : MachineRegs := { rbL with x23 := aMid, x24 := BitVec.ofNat 64 rLen }
    have heval13 : AtomSep.evalPureInstr? (sortPc + 0x34#64)
        (.addSubShift .W64 .SUB (.gpr 24#5) (.gpr 19#5) (.gpr 19#5) .LSR 1) r12 =
        some (sortPc + 0x38#64, r13) := by
      have hpc : sortPc + 0x34#64 + 4#64 = sortPc + 0x38#64 := by rw [BitVec.add_assoc]; rfl
      have hv : rbL.x19 - (rbL.x19 >>> 1) = BitVec.ofNat 64 rLen := by
        rw [hL_pres.x19_eq]
        have hlsr : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 mid := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by dsimp only [mid]; omega)]
          exact Nat.shiftRight_eq_div_pow n 1
        rw [hlsr]; apply BitVec.eq_of_toNat_eq
        have hn_lt : n < 2 ^ 64 := by omega
        have hm_lt : mid < 2 ^ 64 := by dsimp only [mid]; omega
        have hr_lt : rLen < 2 ^ 64 := by dsimp only [rLen]; omega
        have hle : BitVec.ofNat 64 mid ≤ BitVec.ofNat 64 n := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hn_lt]
          dsimp only [mid]; omega
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hr_lt]
      change some (sortPc + 0x34#64 + 4#64, { rbL with x23 := aMid, x24 := rbL.x19 - (rbL.x19 >>> 1) }) =
        some (sortPc + 0x38#64, r13)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 13) (mod4_add halignS (by decide)) rfl rfl hdec13 rfl heval13)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +38: add x1, x20, x22, lsl #3
    have hdec14 : Arm64.decode 0x8b160e81#32 =
        some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 20#5) (.gpr 22#5) .LSL 3) := by decide
    let tmpMid : BitVec 64 := tmp + BitVec.ofNat 64 (8 * mid)
    let r14 : MachineRegs := { rbL with x1 := tmpMid, x23 := aMid, x24 := BitVec.ofNat 64 rLen }
    have heval14 : AtomSep.evalPureInstr? (sortPc + 0x38#64)
        (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 20#5) (.gpr 22#5) .LSL 3) r13 =
        some (sortPc + 0x3c#64, r14) := by
      have hpc : sortPc + 0x38#64 + 4#64 = sortPc + 0x3c#64 := by rw [BitVec.add_assoc]; rfl
      have hv : rbL.x20 + (rbL.x22 <<< 3) = tmpMid := by
        rw [hL_pres.x20_eq, hL_pres.x22_eq, shift_lsl3_ofNat (n := mid) (by dsimp only [mid]; omega)]
      change some (sortPc + 0x38#64 + 4#64, { rbL with x1 := rbL.x20 + (rbL.x22 <<< 3), x23 := aMid, x24 := BitVec.ofNat 64 rLen }) =
        some (sortPc + 0x3c#64, r14)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 14) (mod4_add halignS (by decide)) rfl rfl hdec14 rfl heval14)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +3c: mov x0, x23
    have hdec15 : Arm64.decode 0xaa1703e0#32 =
        some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0) := by decide
    let r15 : MachineRegs := { rbL with x0 := aMid, x1 := tmpMid, x23 := aMid, x24 := BitVec.ofNat 64 rLen }
    have heval15 : AtomSep.evalPureInstr? (sortPc + 0x3c#64)
        (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0) r14 =
        some (sortPc + 0x40#64, r15) := by
      have hpc : sortPc + 0x3c#64 + 4#64 = sortPc + 0x40#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (aMid <<< 0) = aMid := zero_or_shl0 aMid
      change some (sortPc + 0x3c#64 + 4#64, { rbL with x0 := 0#64 ||| (aMid <<< 0), x1 := tmpMid, x23 := aMid, x24 := BitVec.ofNat 64 rLen }) =
        some (sortPc + 0x40#64, r15)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 15) (mod4_add halignS (by decide)) rfl rfl hdec15 rfl heval15)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +40: mov x2, x24
    have hdec16 : Arm64.decode 0xaa1803e2#32 =
        some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 24#5) .LSL 0) := by decide
    let r16 : MachineRegs := { rbL with x0 := aMid, x1 := tmpMid, x2 := BitVec.ofNat 64 rLen, x23 := aMid, x24 := BitVec.ofNat 64 rLen }
    have heval16 : AtomSep.evalPureInstr? (sortPc + 0x40#64)
        (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 24#5) .LSL 0) r15 =
        some (sortPc + 0x44#64, r16) := by
      have hpc : sortPc + 0x40#64 + 4#64 = sortPc + 0x44#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (BitVec.ofNat 64 rLen <<< 0) = BitVec.ofNat 64 rLen := zero_or_shl0 _
      change some (sortPc + 0x40#64 + 4#64, { rbL with x0 := aMid, x1 := tmpMid, x2 := 0#64 ||| (BitVec.ofNat 64 rLen <<< 0), x23 := aMid, x24 := BitVec.ofNat 64 rLen }) =
        some (sortPc + 0x44#64, r16)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 16) (mod4_add halignS (by decide)) rfl rfl hdec16 rfl heval16)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +44: bl mt_sort_u64 (self, -0x44)
    have hdec17 : Arm64.decode 0x97ffffef#32 = some (.bl 0xffffffffffffffbc#64) := by decide
    let r17 : MachineRegs := { rbL with x0 := aMid, x1 := tmpMid, x2 := BitVec.ofNat 64 rLen, x23 := aMid, x24 := BitVec.ofNat 64 rLen, x30 := sortPc + 0x48#64 }
    have heval17 : AtomSep.evalPureInstr? (sortPc + 0x44#64) (.bl 0xffffffffffffffbc#64) r16 =
        some (sortPc, r17) := by
      have hpc1 : sortPc + 0x44#64 + 0xffffffffffffffbc#64 = sortPc := by rw [BitVec.add_assoc]; simp
      have hpc2 : sortPc + 0x44#64 + 4#64 = sortPc + 0x48#64 := by rw [BitVec.add_assoc]; rfl
      change some (sortPc + 0x44#64 + 0xffffffffffffffbc#64, { rbL with x0 := aMid, x1 := tmpMid, x2 := BitVec.ofNat 64 rLen, x23 := aMid, x24 := BitVec.ofNat 64 rLen, x30 := sortPc + 0x44#64 + 4#64 }) =
        some (sortPc, r17)
      rw [hpc1, hpc2]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 17) (mod4_add halignS (by decide)) rfl rfl hdec17 rfl heval17)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- Recursive call 2: sort right half (rLen < n)
    have hr17_sp : r17.sp = sp' := hL_pres.sp_eq
    mt_apply (ih rLen (by dsimp only [rLen, mid]; omega) aMid tmpMid (xs.drop mid) (tmpOld.drop mid)
      (stkCap - 64) stkL' r17 none
      (by simp [List.length_drop, hlenX, rLen])
      (by simp [List.length_drop, hlenT, rLen])
      (by dsimp only [rLen, mid]; omega)
      (by have := sortStackNeed_right_le hn_ge2; dsimp only [rLen, mid]; omega)
      (by omega) hstkL'_len (by rw [hr17_sp]; exact hsp'_align) rfl rfl rfl)
    mt_frame [hCodeS, hCodeM, hErased, hRegs, hExclL, hAR, hTmpR]
    rw [hr17_sp]; mt_frame [hStkL']
    mt_intro %rbR %hR_pres hRegsR hExclR hAR_sorted hTmpR_ex hStkR_ex
    mt_cases hTmpR_ex as ⟨%tmpR', ⟨%htmpR'_len, hTmpR'⟩⟩
    mt_cases hStkR_ex as ⟨%stkR', ⟨%hstkR'_len, hStkR'⟩⟩
    -- +48..+58: mov x0, x20; mov x1, x21; mov x2, x22; mov x3, x23; mov x4, x24
    have hdec18 : Arm64.decode 0xaa1403e0#32 =
        some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) := by decide
    have hdec19 : Arm64.decode 0xaa1503e1#32 =
        some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0) := by decide
    have hdec20 : Arm64.decode 0xaa1603e2#32 =
        some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0) := by decide
    have hdec21 : Arm64.decode 0xaa1703e3#32 =
        some (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 23#5) .LSL 0) := by decide
    have hdec22 : Arm64.decode 0xaa1803e4#32 =
        some (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 24#5) .LSL 0) := by decide
    have hR20 : rbR.x20 = tmp := hR_pres.x20_eq.trans hL_pres.x20_eq
    have hR21 : rbR.x21 = a := hR_pres.x21_eq.trans hL_pres.x21_eq
    have hR22 : rbR.x22 = BitVec.ofNat 64 mid := hR_pres.x22_eq.trans hL_pres.x22_eq
    have hR23 : rbR.x23 = aMid := hR_pres.2.2.2.2.1
    have hR24 : rbR.x24 = BitVec.ofNat 64 rLen := hR_pres.2.2.2.2.2.1
    let r18 : MachineRegs := { rbR with x0 := tmp }
    have heval18 : AtomSep.evalPureInstr? (sortPc + 0x48#64)
        (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) rbR =
        some (sortPc + 0x4c#64, r18) := by
      have hpc : sortPc + 0x48#64 + 4#64 = sortPc + 0x4c#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (rbR.x20 <<< 0) = tmp := by rw [hR20]; exact zero_or_shl0 tmp
      change some (sortPc + 0x48#64 + 4#64, { rbR with x0 := 0#64 ||| (rbR.x20 <<< 0) }) =
        some (sortPc + 0x4c#64, r18)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 18) (mod4_add halignS (by decide)) rfl rfl hdec18 rfl heval18)
    mt_frame [hCodeS, hErased, hRegsR]; mt_intro hRegs
    let r19 : MachineRegs := { rbR with x0 := tmp, x1 := a }
    have heval19 : AtomSep.evalPureInstr? (sortPc + 0x4c#64)
        (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0) r18 =
        some (sortPc + 0x50#64, r19) := by
      have hpc : sortPc + 0x4c#64 + 4#64 = sortPc + 0x50#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (rbR.x21 <<< 0) = a := by rw [hR21]; exact zero_or_shl0 a
      change some (sortPc + 0x4c#64 + 4#64, { rbR with x0 := tmp, x1 := 0#64 ||| (rbR.x21 <<< 0) }) =
        some (sortPc + 0x50#64, r19)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 19) (mod4_add halignS (by decide)) rfl rfl hdec19 rfl heval19)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    let r20 : MachineRegs := { rbR with x0 := tmp, x1 := a, x2 := BitVec.ofNat 64 mid }
    have heval20 : AtomSep.evalPureInstr? (sortPc + 0x50#64)
        (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0) r19 =
        some (sortPc + 0x54#64, r20) := by
      have hpc : sortPc + 0x50#64 + 4#64 = sortPc + 0x54#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (rbR.x22 <<< 0) = BitVec.ofNat 64 mid := by rw [hR22]; exact zero_or_shl0 _
      change some (sortPc + 0x50#64 + 4#64, { rbR with x0 := tmp, x1 := a, x2 := 0#64 ||| (rbR.x22 <<< 0) }) =
        some (sortPc + 0x54#64, r20)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 20) (mod4_add halignS (by decide)) rfl rfl hdec20 rfl heval20)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    let r21 : MachineRegs := { rbR with x0 := tmp, x1 := a, x2 := BitVec.ofNat 64 mid, x3 := aMid }
    have heval21 : AtomSep.evalPureInstr? (sortPc + 0x54#64)
        (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 23#5) .LSL 0) r20 =
        some (sortPc + 0x58#64, r21) := by
      have hpc : sortPc + 0x54#64 + 4#64 = sortPc + 0x58#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (rbR.x23 <<< 0) = aMid := by rw [hR23]; exact zero_or_shl0 aMid
      change some (sortPc + 0x54#64 + 4#64, { rbR with x0 := tmp, x1 := a, x2 := BitVec.ofNat 64 mid, x3 := 0#64 ||| (rbR.x23 <<< 0) }) =
        some (sortPc + 0x58#64, r21)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 21) (mod4_add halignS (by decide)) rfl rfl hdec21 rfl heval21)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    let r22 : MachineRegs := { rbR with x0 := tmp, x1 := a, x2 := BitVec.ofNat 64 mid, x3 := aMid, x4 := BitVec.ofNat 64 rLen }
    have heval22 : AtomSep.evalPureInstr? (sortPc + 0x58#64)
        (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 24#5) .LSL 0) r21 =
        some (sortPc + 0x5c#64, r22) := by
      have hpc : sortPc + 0x58#64 + 4#64 = sortPc + 0x5c#64 := by rw [BitVec.add_assoc]; rfl
      have hv : 0#64 ||| (rbR.x24 <<< 0) = BitVec.ofNat 64 rLen := by rw [hR24]; exact zero_or_shl0 _
      change some (sortPc + 0x58#64 + 4#64, { rbR with x0 := tmp, x1 := a, x2 := BitVec.ofNat 64 mid, x3 := aMid, x4 := 0#64 ||| (rbR.x24 <<< 0) }) =
        some (sortPc + 0x5c#64, r22)
      rw [hpc, hv]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 22) (mod4_add halignS (by decide)) rfl rfl hdec22 rfl heval22)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- +5c: bl mt_merge_u64
    let r23 : MachineRegs := { rbR with x0 := tmp, x1 := a, x2 := BitVec.ofNat 64 mid, x3 := aMid, x4 := BitVec.ofNat 64 rLen, x30 := sortPc + 0x60#64 }
    have heval23 : AtomSep.evalPureInstr? (sortPc + 0x5c#64)
        (.bl (mergePc - (sortPc + 0x5c#64))) r22 =
        some (mergePc, r23) := by
      have hpc1 : sortPc + 0x5c#64 + (mergePc - (sortPc + 0x5c#64)) = mergePc := by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hpc2 : sortPc + 0x5c#64 + 4#64 = sortPc + 0x60#64 := by rw [BitVec.add_assoc]; rfl
      change some (sortPc + 0x5c#64 + (mergePc - (sortPc + 0x5c#64)),
        { rbR with x0 := tmp, x1 := a, x2 := BitVec.ofNat 64 mid, x3 := aMid, x4 := BitVec.ofNat 64 rLen, x30 := sortPc + 0x5c#64 + 4#64 }) = some (mergePc, r23)
      rw [hpc1, hpc2]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 23) (mod4_add halignS (by decide)) rfl rfl hdecMerge rfl heval23)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- Recombine tmpL' ++ tmpR' into ptsToU64sRaw tmp (.own 1) (tmpL' ++ tmpR')
    have htmp_join : ptsToU64sRaw (Extra := Extra) tmp (.own 1) (tmpL' ++ tmpR') =
        iprop(ptsToU64sRaw tmp (.own 1) tmpL' ∗ ptsToU64sRaw tmpMid (.own 1) tmpR') := by
      simpa [htmpL'_len, tmpMid] using
        ptsToU64sRaw_append (Extra := Extra) tmp (.own 1) tmpL' tmpR'
          (by rw [htmpL'_len, htmpR'_len]; dsimp only [rLen, mid]; omega)
    have hlen_lS : (sortU64 (xs.take mid)).length = mid := by
      rw [sortU64_length, List.length_take, hlenX]; dsimp only [mid]; omega
    have hlen_rS : (sortU64 (xs.drop mid)).length = rLen := by
      rw [sortU64_length, List.length_drop, hlenX]
    -- Call mt_merge_u64_spec
    mt_apply (mt_merge_u64_spec (mergePc := mergePc) (dst := tmp) (left := a) (right := aMid)
      (dqL := .own 1) (dqR := .own 1)
      (dstOld := tmpL' ++ tmpR') (lxs := sortU64 (xs.take mid)) (rxs := sortU64 (xs.drop mid))
      (rb := r23) (r := none)
      halignM
      (by rw [List.length_append, htmpL'_len, htmpR'_len, hlen_lS, hlen_rS])
      (by rw [hlen_lS, hlen_rS]; dsimp only [rLen, mid]; omega)
      rfl rfl (by rw [hlen_lS]) rfl (by rw [hlen_rS]))
    mt_frame [hCodeM, hErased, hRegs, hExclR, hAL_sorted, hAR_sorted]
    rw [htmp_join]; mt_frame [hTmpL', hTmpR']
    mt_intro %rbM %hM_pres hRegsM hExclM hTmpMerged hAL_m hAR_m
    have hsort_eq : mergeU64 (sortU64 (xs.take mid)) (sortU64 (xs.drop mid)) = sortU64 xs := by
      symm; rw [sortU64]; split
      · omega
      · simp only [hlenX, mid]
    mt_apply (rewrite_hyp_wp (show ptsToU64sRaw (Extra := Extra) tmp (.own 1) (mergeU64 (sortU64 (xs.take mid)) (sortU64 (xs.drop mid))) =
      ptsToU64sRaw tmp (.own 1) (sortU64 xs) by rw [hsort_eq]))
    mt_frame [hTmpMerged]; mt_intro hTmpMerged'
    -- Recombine a halves into ptsToU64sRaw a (.own 1) (sortU64 (xs.take mid) ++ sortU64 (xs.drop mid))
    have ha_join : ptsToU64sRaw (Extra := Extra) a (.own 1)
        (sortU64 (xs.take mid) ++ sortU64 (xs.drop mid)) =
        iprop(ptsToU64sRaw a (.own 1) (sortU64 (xs.take mid)) ∗
              ptsToU64sRaw aMid (.own 1) (sortU64 (xs.drop mid))) := by
      simpa [hlen_lS, aMid] using
        ptsToU64sRaw_append (Extra := Extra) a (.own 1) (sortU64 (xs.take mid)) (sortU64 (xs.drop mid))
          (by rw [hlen_lS, hlen_rS]; dsimp only [rLen, mid]; omega)
    -- +60..+6c: copy tmp -> a
    have hM19 : rbM.x19 = BitVec.ofNat 64 n :=
      hM_pres.x19_eq.trans (hR_pres.x19_eq.trans hL_pres.x19_eq)
    have hM20 : rbM.x20 = tmp := hM_pres.x20_eq.trans hR20
    have hM21 : rbM.x21 = a := hM_pres.x21_eq.trans hR21
    mt_apply (sort_copy_loop (sortPc := sortPc) (wMerge := wMerge) halignS
      (sortU64 xs) (sortU64 (xs.take mid) ++ sortU64 (xs.drop mid)) a tmp rbM none
      (by intro h; have := congrArg List.length h; rw [sortU64_length, hlenX] at this; simp at this; omega)
      (by rw [List.length_append, hlen_lS, hlen_rS, sortU64_length, hlenX]; dsimp only [rLen, mid]; omega)
      (by rw [sortU64_length, hlenX]; exact hbound)
      (by rw [sortU64_length, hlenX]; exact hM19) hM20 hM21)
    mt_frame [hCodeS, hErased, hRegsM, hExclM, hTmpMerged']
    rw [ha_join]; mt_frame [hAL_m, hAR_m]
    mt_intro %rbC %hC hRegsC hExclC hA_final hTmp_final
    have hC_sp : rbC.sp = sp' :=
      hC.1.trans (hM_pres.sp_eq.trans (hR_pres.sp_eq.trans hL_pres.sp_eq))
    -- +70: ldp x20, x19, [sp, #0x30]
    have hdec28 : Arm64.decode 0xa9434ff4#32 =
        some (.ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x30#64)) := by decide
    let rb28 : MachineRegs := { rbC with x19 := rb.x19, x20 := rb.x20 }
    mt_apply (step_ldp64_offset_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 28) (ea := sp' + 0x30#64)
      (v1 := rb.x20) (v2 := rb.x19) (dq := .own 1) (rb := rbC) (rb' := rb28)
      (mod4_add halignS (by decide)) rfl rfl hdec28
      (fun _ => by rw [hC_sp]; exact hsp'_align)
      (by change rbC.sp + 0x30#64 = _; rw [hC_sp])
      (by rw [show rbC.writeReg64 (.gpr 20#5) rb.x20 = { rbC with x20 := rb.x20 } from rfl]; rfl))
    mt_frame [hCodeS, hErased, hRegsC, hS6]
    rw [ha38]; mt_frame [hS7]
    mt_intro hRegs hS6 hS7
    -- +74: ldp x22, x21, [sp, #0x20]
    have hdec29 : Arm64.decode 0xa94257f6#32 =
        some (.ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x20#64)) := by decide
    let rb29 : MachineRegs := { rbC with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22 }
    rw [show sortPc + 0x70#64 + 4#64 = sortPc + 0x74#64 by rw [BitVec.add_assoc]; rfl]
    mt_apply (step_ldp64_offset_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 29) (ea := sp' + 0x20#64)
      (v1 := rb.x22) (v2 := rb.x21) (dq := .own 1) (rb := rb28) (rb' := rb29)
      (mod4_add halignS (by decide)) rfl rfl hdec29
      (fun _ => by change rbC.sp.toNat % 16 = 0; rw [hC_sp]; exact hsp'_align)
      (by change rbC.sp + 0x20#64 = _; rw [hC_sp])
      (by rw [show rb28.writeReg64 (.gpr 22#5) rb.x22 = { rbC with x19 := rb.x19, x20 := rb.x20, x22 := rb.x22 } from rfl]; rfl))
    mt_frame [hCodeS, hErased, hRegs, hS4]
    rw [ha28]; mt_frame [hS5]
    mt_intro hRegs hS4 hS5
    -- +78: ldp x24, x23, [sp, #0x10]
    have hdec30 : Arm64.decode 0xa9415ff8#32 =
        some (.ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x10#64)) := by decide
    let rb30 : MachineRegs := { rbC with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24 }
    rw [show sortPc + 0x74#64 + 4#64 = sortPc + 0x78#64 by rw [BitVec.add_assoc]; rfl]
    mt_apply (step_ldp64_offset_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 30) (ea := sp' + 0x10#64)
      (v1 := rb.x24) (v2 := rb.x23) (dq := .own 1) (rb := rb29) (rb' := rb30)
      (mod4_add halignS (by decide)) rfl rfl hdec30
      (fun _ => by change rbC.sp.toNat % 16 = 0; rw [hC_sp]; exact hsp'_align)
      (by change rbC.sp + 0x10#64 = _; rw [hC_sp])
      (by rw [show rb29.writeReg64 (.gpr 24#5) rb.x24 = { rbC with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x24 := rb.x24 } from rfl]; rfl))
    mt_frame [hCodeS, hErased, hRegs, hS2]
    rw [ha18]; mt_frame [hS3]
    mt_intro hRegs hS2 hS3
    -- +7c: ldr x30, [sp], #0x40
    have hdec31 : Arm64.decode 0xf84407fe#32 =
        some (.ldr .W64 .W64 false (.gpr 30#5) (.PostIndex .sp 0x40#64)) := by decide
    have hsp_restore : sp' + 0x40#64 = rb.sp := by dsimp only [sp']; rw [BitVec.add_assoc]; simp
    let rbDone : MachineRegs := { rbC with sp := rb.sp, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x30 := rb.x30 }
    rw [show sortPc + 0x78#64 + 4#64 = sortPc + 0x7c#64 by rw [BitVec.add_assoc]; rfl]
    mt_apply (step_ldr64_postIdx_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 31) (ea := sp')
      (v := rb.x30) (dq := .own 1) (rb := rb30) (rb' := rbDone)
      (mod4_add halignS (by decide)) rfl rfl hdec31
      (fun _ => by change rbC.sp.toNat % 16 = 0; rw [hC_sp]; exact hsp'_align)
      (by change rbC.sp = sp'; exact hC_sp)
      (by rw [hsp_restore, show rb30.writeReg64 .sp rb.sp = { rbC with sp := rb.sp, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24 } from rfl]; rfl))
    mt_frame [hCodeS, hErased, hRegs, hS0]; mt_intro hRegs hS0
    -- +80: ret
    have heval32 : AtomSep.evalPureInstr? (sortPc + 0x80#64) (.ret (.gpr 30#5)) rbDone =
        some (rb.x30, rbDone) := by
      change some (rb.x30, rbDone) = some (rb.x30, rbDone); rfl
    rw [show sortPc + 0x7c#64 + 4#64 = sortPc + 0x80#64 by rw [BitVec.add_assoc]; rfl]
    mt_apply (step_pure_ws (ws := mtSortU64Words wMerge) (fnPc := sortPc) (i := 32) (mod4_add halignS (by decide)) rfl rfl hdec32 rfl heval32)
    mt_frame [hCodeS, hErased, hRegs]; mt_intro hRegs
    -- Close continuation
    mt_specialize hK with %rbDone
    have hPost : PreservesCalleeRegs rb rbDone :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl,
       hC.2.1.trans (hM_pres.2.2.2.2.2.2.1.trans (hR_pres.2.2.2.2.2.2.1.trans hL_pres.2.2.2.2.2.2.1)),
       hC.2.2.1.trans (hM_pres.2.2.2.2.2.2.2.1.trans (hR_pres.2.2.2.2.2.2.2.1.trans hL_pres.2.2.2.2.2.2.2.1)),
       hC.2.2.2.1.trans (hM_pres.2.2.2.2.2.2.2.2.1.trans (hR_pres.2.2.2.2.2.2.2.2.1.trans hL_pres.2.2.2.2.2.2.2.2.1)),
       hC.2.2.2.2.1.trans (hM_pres.2.2.2.2.2.2.2.2.2.1.trans (hR_pres.2.2.2.2.2.2.2.2.2.1.trans hL_pres.2.2.2.2.2.2.2.2.2.1)),
       hC.2.2.2.2.2.trans (hM_pres.2.2.2.2.2.2.2.2.2.2.1.trans (hR_pres.2.2.2.2.2.2.2.2.2.2.1.trans hL_pres.2.2.2.2.2.2.2.2.2.2.1)),
       rfl, rfl⟩
    mt_apply (apply_pure_k5 hPost)
    mt_frame [hK, hRegs, hExclC, hA_final]
    mt_splitl [hTmp_final]
    · mt_exists (sortU64 xs); mt_splitl []
      · mt_pure; rw [sortU64_length, hlenX]
      · mt_exact hTmp_final
    · let frameBytes := u64ArrayBytes [rb.x30, sv1,
        rb.x24, rb.x23, rb.x22, rb.x21, rb.x20, rb.x19]
      mt_exists (stkR' ++ frameBytes); mt_splitl []
      · mt_pure
        rw [List.length_append, hstkR'_len, u64ArrayBytes_length]; simp; omega
      · rw [ptsToBytes_append _ (.own 1) stkR' frameBytes
              (by rw [hstkR'_len, u64ArrayBytes_length]; simp; omega),
            hstkR'_len, hframe_addr, hlow_addr,
            ← ptsToBytes_join64_of_slots]
        mt_frame [hStkR']
        mt_frame [hS0]
        mt_frame [hS1]
        mt_frame [hS2]
        mt_frame [hS3]
        mt_frame [hS4]
        mt_frame [hS5]
        mt_frame [hS6]
        mt_exact hS7

/-! ## 5. Public `mt_sort_u64_spec` -/

/-- Placement-generic `MtWpUnified` (`wpStop Program.pureMem`) specification of `mt_sort_u64`.
    Sorts `xs` in-place at `a` using scratch buffer `tmp` (`tmpOld.length = xs.length`) and
    `stkCap ≥ sortStackNeed xs.length` bytes of 16-byte-aligned stack space below `rb.sp`,
    returning `ptsToU64sRaw a (.own 1) (sortU64 xs)` plus updated `tmp'` and `stk'` of the same
    lengths and `PreservesCalleeRegs rb rb'`. -/
public theorem mt_sort_u64_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {sortPc mergePc a tmp : BitVec 64} {wMerge : BitVec 32}
    {xs tmpOld : List (BitVec 64)} {stkCap : Nat} {stkBytes : List (BitVec 8)}
    {rb : MachineRegs} {r : ExclRes}
    (halignS : sortPc.toNat % 4 = 0)
    (halignM : mergePc.toNat % 4 = 0)
    (hdecMerge : Arm64.decode wMerge = some (.bl (mergePc - (sortPc + 0x5c#64))))
    (htmp : tmpOld.length = xs.length)
    (hbound : 8 * xs.length < 2 ^ 64)
    (hstk : sortStackNeed xs.length ≤ stkCap)
    (hstkCap : stkCap < 2 ^ 64)
    (hstkLen : stkBytes.length = stkCap)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = a) (hx1 : rb.x1 = tmp) (hx2 : rb.x2 = BitVec.ofNat 64 xs.length) :
    iprop(codeWords (Extra := Extra) sortPc (mtSortU64Words wMerge) ∗
          codeWords mergePc mtMergeU64Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToU64sRaw a (.own 1) xs ∗ ptsToU64sRaw tmp (.own 1) tmpOld ∗
          ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
          (∀ rb' : MachineRegs,
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToU64sRaw a (.own 1) (sortU64 xs) -∗
            (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64sRaw tmp (.own 1) tmp') -∗
            (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
              ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E sortPc :=
  mt_sort_u64_aux halignS halignM hdecMerge xs.length a tmp xs tmpOld stkCap stkBytes rb r
    rfl htmp hbound hstk hstkCap hstkLen hsp hx0 hx1 hx2

end CaseStudies.MiniThreadRT.Proofs.Runtime
