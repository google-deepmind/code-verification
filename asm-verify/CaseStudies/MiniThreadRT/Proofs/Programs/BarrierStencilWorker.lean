/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencilMemSteps

import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Core.BV.FlagsCore
import Iris.BI.DerivedLaws

/-!
# Placement-Generic Specs for `stencil_step_range` and `stencil_worker`

Proves:
1. Entailment-form `wpStop` stepping combinators for pure, byte-buffer, word, and pair instructions.
2. `stencil_step_range_spec`: computes `stencilRange srcBs start stop` into `dst[start..stop)`
   while preserving arbitrary fractional read permission `ptsToBytes src dq srcBs`.
3. `barrier_shift_round`: round-`r` barrier shift recombining `W` disjoint write slices into full
   ownership and splitting into `W` read fractions (and vice versa), with zero extra ghost state.
4. `stencil_worker_spec`: parametric over an abstract `rt : MiniThreadRTIface Extra addrs`,
   running 4 barrier-synchronized ping-pong stencil rounds and tail-calling `mt_wg_done`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencil

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep (MachineRegs)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime

/-! ## 1. Placement-Generic Program Addresses & Relocation Predicates -/

/-- Linked symbol addresses for `barrier_stencil`'s functions and static globals. -/
public structure BarrierStencilAddrs where
  stencilStepRangeAddr : BitVec 64
  stencilWorkerAddr : BitVec 64
  gDataAddr : BitVec 64
  gBufAAddr : BitVec 64
  gBufBAddr : BitVec 64
  gRefAAddr : BitVec 64
  gRefBAddr : BitVec 64
  gBarAddr : BitVec 64
  gWgAddr : BitVec 64
  gArgsAddr : BitVec 64
  gStacksAddr : BitVec 64

/-- Predicate stating that `wAdrp` at `pc` followed by `wAdd` at `pc + 4` loads `target` into `rd`. -/
@[expose] public def IsAdrpAddPair (pc : BitVec 64) (rd : Reg) (target : BitVec 64)
    (wAdrp wAdd : BitVec 32) : Prop :=
  ∀ rb : MachineRegs, ∃ rb1 : MachineRegs,
    evalPureWord? pc wAdrp rb = some (pc + 4#64, rb1) ∧
    evalPureWord? (pc + 4#64) wAdd rb1 = some (pc + 8#64, rb.writeReg64 rd target)

/-- Predicate stating that `w` at `pc` is a `BL target` instruction. -/
@[expose] public def IsBlWord (pc target : BitVec 64) (w : BitVec 32) : Prop :=
  ∀ rb : MachineRegs,
    evalPureWord? pc w rb = some (target, rb.writeReg64 .x30 (pc + 4#64))

/-- Predicate stating that `w` at `pc` is an unconditional branch `B target`. -/
@[expose] public def IsBWord (pc target : BitVec 64) (w : BitVec 32) : Prop :=
  ∀ rb : MachineRegs, evalPureWord? pc w rb = some (target, rb)

/-! ## 2. Entailment-Form `wpStop` Stepping Combinators -/

section StepHelpers

variable {Extra : Nat → Iris.GFunctor}

/-- Fast 4-byte alignment preservation without invoking `bv_omega` in large proof contexts. -/
public theorem align4_add (pc off : BitVec 64) (h1 : pc.toNat % 4 = 0) (h2 : off.toNat % 4 = 0) :
    (pc + off).toNat % 4 = 0 := by bv_omega

/-- Fast constant-offset reassociation without invoking `bv_omega` in large proof contexts. -/
public theorem add_bv64_assoc (pc a b c : BitVec 64) (h : a + b = c) :
    pc + a + b = pc + c := by rw [BitVec.add_assoc, h]

/-- Hypothesis transformation in `MT-IPM` along any entailment `P ⊢ Q`. -/
public theorem ipm_elim_entails {P Q G : MtIPropFor Extra} (h : P ⊢ Q) :
    iprop(P ∗ (Q -∗ G)) ⊢ G := by
  mt_start as ⟨hP, hK⟩
  mt_apply hK
  mt_apply h
  mt_exact hP

/-- Rewrite `regsOwnAt tid rb1` to `regsOwnAt tid rb2` in `MT-IPM` along `rb1 = rb2`. -/
public theorem ipm_regs_rw (tid : Tid) {rb1 rb2 : MachineRegs} {G : MtIPropFor Extra}
    (h : rb1 = rb2) :
    iprop(regsOwnAt (Extra := Extra) tid rb1 ∗ (regsOwnAt tid rb2 -∗ G)) ⊢ G := by
  subst h; exact ipm_elim_entails .rfl

/-- Rewrite `ptsToBytes a1 dq bs1` to `ptsToBytes a2 dq bs2` in `MT-IPM`. -/
public theorem ipm_ptsToBytes_rw {a1 a2 : BitVec 64} {dq : DFrac} {bs1 bs2 : List (BitVec 8)}
    {G : MtIPropFor Extra} (ha : a1 = a2) (hbs : bs1 = bs2) :
    iprop(ptsToBytes (Extra := Extra) a1 dq bs1 ∗ (ptsToBytes a2 dq bs2 -∗ G)) ⊢ G := by
  subst ha; subst hbs; exact ipm_elim_entails .rfl

/-- Lift any `.tot` `wpOneStepModeStop` rule into an entailment-form `wpStop` rule with `£ 1`. -/
public theorem wpStop_of_oneStep_lc {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {A B : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot Program.pureMem stop (wpStop Program.pureMem stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B))) :
    iprop(A ∗ ((£ 1 : MtIPropFor Extra) -∗ B -∗ wpStop Program.pureMem stop tid E pc')) ⊢
      wpStop Program.pureMem stop tid E pc :=
  wpStop_step_run_lc hstep .rfl (by
    mt_start as ⟨hLc, ⟨hB, hK⟩⟩
    mt_specialize hK with hLc hB
    mt_exact hK)

public theorem wpStop_step_pure_lc_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc pc' : BitVec 64} {ws : List (BitVec 32)}
    {idx : Nat} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[idx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * idx))
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗
            wpStop Program.pureMem stop tid E pc')) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup idx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, hCont⟩⟩⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_evalPureWord (Extra := Extra) halign heval))
  mt_splitl [hRegs]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_exact hTr
  · mt_exact hCont

public theorem wpStop_step_pure_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc pc' : BitVec 64} {ws : List (BitVec 32)}
    {idx : Nat} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[idx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * idx))
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pc')) ⊢
      wpStop Program.pureMem stop tid E pc := by
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, hCont⟩⟩⟩
  mt_apply (wpStop_step_pure_lc_at halign hget haddr heval)
  mt_frame
  mt_intro _ hRegs'
  mt_specialize hCont with hRegs'
  mt_exact hCont

/-- Convenience sequential pure step advancing from `basePc + 4*idx` to `basePc + 4*(idx+1)`. -/
public theorem wpStop_step_pure_next_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc : BitVec 64} {ws : List (BitVec 32)}
    (idx : Nat) {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : basePc.toNat % 4 = 0)
    (hget : ws[idx]? = some word)
    (heval : evalPureWord? (basePc + BitVec.ofNat 64 (4 * idx)) word rb =
      some (basePc + BitVec.ofNat 64 (4 * idx) + 4#64, rb')) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗
            wpStop Program.pureMem stop tid E (basePc + BitVec.ofNat 64 (4 * (idx + 1))))) ⊢
      wpStop Program.pureMem stop tid E (basePc + BitVec.ofNat 64 (4 * idx)) := by
  have hnext : basePc + BitVec.ofNat 64 (4 * idx) + 4#64 = basePc + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * idx) + 4#64 = BitVec.ofNat 64 (4 * (idx + 1)) by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1]
  have hal : (basePc + BitVec.ofNat 64 (4 * idx)).toNat % 4 = 0 := by bv_omega
  rw [hnext] at heval
  exact wpStop_step_pure_at hal hget rfl heval

public theorem wpStop_step_adrp_add_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc target : BitVec 64} {ws : List (BitVec 32)}
    {idx : Nat} {rd : Reg} {wAdrp wAdd : BitVec 32} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget1 : ws[idx]? = some wAdrp)
    (hget2 : ws[idx + 1]? = some wAdd)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * idx))
    (hpair : IsAdrpAddPair pc rd target wAdrp wAdd) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 rd target) -∗
            wpStop Program.pureMem stop tid E (pc + 8#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  obtain ⟨rb1, h1, h2⟩ := hpair rb
  have haddr2 : pc + 4#64 = basePc + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [haddr, BitVec.add_assoc, show BitVec.ofNat 64 (4 * idx) + 4#64 =
      BitVec.ofNat 64 (4 * (idx + 1)) by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1]
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, hCont⟩⟩⟩
  mt_apply (wpStop_step_pure_at halign hget1 haddr h1)
  mt_frame
  mt_intro hRegs1
  mt_apply (wpStop_step_pure_at (by bv_omega) hget2 haddr2 h2)
  mt_frame

/-- Step `LDRB Wt, [Xn, #off]` reading byte `i` of `ptsToBytes base dq bs`. -/
public theorem wpStop_step_ldrb_offset_bytes {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc base off : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rt : Reg} {dq : DFrac}
    {bs : List (BitVec 8)} {i : Nat} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp)
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hea : rb.readReg64 rn + off = base + BitVec.ofNat 64 i) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToBytes base dq bs ∗
          (regsOwnAt tid (rb.writeReg .W32 rt ((bs[i]'hi).zeroExtend 64)) -∗
            ptsToBytes base dq bs -∗ wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hBuf, hCont⟩⟩⟩⟩
  mt_apply (ipm_elim_entails (ptsToBytes_focus_byte_ro (Extra := Extra) (base := base) (dq := dq) (bs := bs) hi hlen))
  mt_splitl [hBuf]; · mt_exact hBuf
  mt_intro ⟨hByte, hBack⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_ldrb_offset (Extra := Extra)
    (b := bs[i]'hi) (dq := dq) halign hdec hrn hea))
  mt_splitl [hRegs, hByte]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_exact hByte
  · mt_intro _ ⟨hRegs', hByte'⟩
    mt_specialize hBack with hByte'
    mt_specialize hCont with hRegs' hBack
    mt_exact hCont

/-- Step `LDRB Wt, [Xn, Xm]` reading byte `i` of `ptsToBytes base dq bs`. -/
public theorem wpStop_step_ldrb_regOff_bytes {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc base : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rm rt : Reg} {dq : DFrac}
    {bs : List (BitVec 8)} {i : Nat} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp)
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hea : rb.readReg64 rn + rb.readReg64 rm = base + BitVec.ofNat 64 i) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToBytes base dq bs ∗
          (regsOwnAt tid (rb.writeReg .W32 rt ((bs[i]'hi).zeroExtend 64)) -∗
            ptsToBytes base dq bs -∗ wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hBuf, hCont⟩⟩⟩⟩
  mt_apply (ipm_elim_entails (ptsToBytes_focus_byte_ro (Extra := Extra) (base := base) (dq := dq) (bs := bs) hi hlen))
  mt_splitl [hBuf]; · mt_exact hBuf
  mt_intro ⟨hByte, hBack⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_ldrb_regOff (Extra := Extra)
    (b := bs[i]'hi) (dq := dq) halign hdec hrn hea))
  mt_splitl [hRegs, hByte]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_exact hByte
  · mt_intro _ ⟨hRegs', hByte'⟩
    mt_specialize hBack with hByte'
    mt_specialize hCont with hRegs' hBack
    mt_exact hCont

/-- Step `STRB Wt, [Xn, Xm]` updating byte `i` of `ptsToBytes base (.own 1) bs`. -/
public theorem wpStop_step_strb_regOff_bytes {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc base : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rm rt : Reg}
    {bs : List (BitVec 8)} {i : Nat} {rb : MachineRegs} {ex : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.str .W8 rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp)
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hea : rb.readReg64 rn + rb.readReg64 rm = base + BitVec.ofNat 64 i) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid ex ∗ ptsToBytes base (.own 1) bs ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            ptsToBytes base (.own 1) (bs.set i ((rb.readReg64 rt).truncate 8)) -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hBuf, hCont⟩⟩⟩⟩⟩
  mt_apply (ipm_elim_entails (ptsToBytes_focus_byte (Extra := Extra) (base := base) (dq := .own 1) (bs := bs) hi hlen))
  mt_splitl [hBuf]; · mt_exact hBuf
  mt_intro ⟨hByte, hBack⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_strb_regOff (Extra := Extra)
    (old := bs[i]'hi) (r := ex) halign hdec hrn hea))
  mt_splitl [hRegs, hEx, hByte]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_exact hByte
  · mt_intro _ ⟨hRegs', ⟨hEx', hByte'⟩⟩
    mt_specialize hBack with %((rb.readReg64 rt).truncate 8) hByte'
    mt_specialize hCont with hRegs' hEx' hBack
    mt_exact hCont

public theorem wpStop_step_ldr64_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rt : Reg} {dq : DFrac} {v : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v ∗
          (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hMem, hCont⟩⟩⟩⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_ldr64 (Extra := Extra)
    (v := v) (dq := dq) halign hdec hrn hea))
  mt_splitl [hRegs, hMem]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_exact hMem
  · mt_intro _ ⟨hRegs', hMem'⟩
    mt_specialize hCont with hRegs' hMem'
    mt_exact hCont

public theorem wpStop_step_str64_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rt : Reg} {old : BitVec 64} {rb : MachineRegs} {ex : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid ex ∗ ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hMem, hCont⟩⟩⟩⟩⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_str64 (Extra := Extra)
    (old := old) (r := ex) halign hdec hrn hea))
  mt_splitl [hRegs, hEx, hMem]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_exact hMem
  · mt_intro _ ⟨hRegs', ⟨hEx', hMem'⟩⟩
    mt_specialize hCont with hRegs' hEx' hMem'
    mt_exact hCont

public theorem wpStop_step_str64_preIdx_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rt : Reg} {old : BitVec 64} {rb : MachineRegs} {ex : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.str .W64 rt (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid ex ∗ ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hMem, hCont⟩⟩⟩⟩⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_str64_preIdx (Extra := Extra)
    (old := old) (r := ex) halign hdec hsp hea))
  mt_splitl [hRegs, hEx, hMem]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_exact hMem
  · mt_intro _ ⟨hRegs', ⟨hEx', hMem'⟩⟩
    mt_specialize hCont with hRegs' hEx' hMem'
    mt_exact hCont

public theorem wpStop_step_ldr64_postIdx_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rt : Reg} {dq : DFrac} {v : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v ∗
          (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hMem, hCont⟩⟩⟩⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_ldr64_postIdx (Extra := Extra)
    (v := v) (dq := dq) halign hdec hsp hea))
  mt_splitl [hRegs, hMem]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_exact hMem
  · mt_intro _ ⟨hRegs', hMem'⟩
    mt_specialize hCont with hRegs' hMem'
    mt_exact hCont

public theorem wpStop_step_stp64_offset_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rt1 rt2 : Reg} {old1 old2 : BitVec 64}
    {rb : MachineRegs} {ex : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid ex ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗
            ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_stp64_offset (Extra := Extra)
    (old1 := old1) (old2 := old2) (r := ex) halign hdec hsp hea))
  mt_splitl [hRegs, hEx, hM1, hM2]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hM1]; · mt_exact hM1
    mt_exact hM2
  · mt_intro _ ⟨hRegs', ⟨hEx', ⟨hM1', hM2'⟩⟩⟩
    mt_specialize hCont with hRegs' hEx' hM1' hM2'
    mt_exact hCont

public theorem wpStop_step_stp64_preIdx_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rt1 rt2 : Reg} {old1 old2 : BitVec 64}
    {rb : MachineRegs} {ex : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid ex ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
          (regsOwnAt tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗
            ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_stp64_preIdx (Extra := Extra)
    (old1 := old1) (old2 := old2) (r := ex) halign hdec hsp hea))
  mt_splitl [hRegs, hEx, hM1, hM2]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hM1]; · mt_exact hM1
    mt_exact hM2
  · mt_intro _ ⟨hRegs', ⟨hEx', ⟨hM1', hM2'⟩⟩⟩
    mt_specialize hCont with hRegs' hEx' hM1' hM2'
    mt_exact hCont

public theorem wpStop_step_ldp64_offset_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rt1 rt2 : Reg} {dq : DFrac} {v1 v2 : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
          (regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
            ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_ldp64_offset (Extra := Extra)
    (v1 := v1) (v2 := v2) (dq := dq) halign hdec hsp hea))
  mt_splitl [hRegs, hM1, hM2]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hM1]; · mt_exact hM1
    mt_exact hM2
  · mt_intro _ ⟨hRegs', ⟨hM1', hM2'⟩⟩
    mt_specialize hCont with hRegs' hM1' hM2'
    mt_exact hCont

public theorem wpStop_step_ldp64_postIdx_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {cidx : Nat} {word : BitVec 32} {rn rt1 rt2 : Reg} {dq : DFrac} {v1 v2 : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : ws[cidx]? = some word)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * cidx))
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
          (regsOwnAt tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
            ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hW : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word :=
    codeWords_lookup cidx hget haddr
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩
  mt_apply (wpStop_of_oneStep_lc (wpOneStep_ldp64_postIdx (Extra := Extra)
    (v1 := v1) (v2 := v2) (dq := dq) halign hdec hsp hea))
  mt_splitl [hRegs, hM1, hM2]
  · mt_splitl []; · mt_apply hW; mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hM1]; · mt_exact hM1
    mt_exact hM2
  · mt_intro _ ⟨hRegs', ⟨hM1', hM2'⟩⟩
    mt_specialize hCont with hRegs' hM1' hM2'
    mt_exact hCont

end StepHelpers

/-! ## 2b. Compact Pure-Instruction Evaluators (Linear `O(k)` Register Terms for `mt_step`) -/

section PureEvalHelpers

public theorem eval_mov64_val {pc : BitVec 64} {w : BitVec 32} {rd rm : Reg} {rb : MachineRegs}
    {vm : BitVec 64}
    (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd vm) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    shiftVal, shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, AtomSep.applyOptPState, ← hm]

public theorem eval_mov32_val {pc : BitVec 64} {w : BitVec 32} {rd rm : Reg} {rb : MachineRegs}
    {vm : BitVec 64}
    (hdec : Arm64.decode w = some (.logicalShift .W32 .ORR rd .xzr rm .LSL 0))
    (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd ((vm.truncate 32).zeroExtend 64)) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    shiftVal, shift32, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, AtomSep.applyOptPState, ← hm]

public theorem eval_add_imm64_val {pc : BitVec 64} {w : BitVec 32} {rd rn : Reg} {imm : BitVec 12}
    {sh : Bool} {rb : MachineRegs} {vn : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .ADD rd rn imm sh))
    (hn : rb.readReg64 rn = vn) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (vn + if sh then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64)) := by
  simp only [evalPureWord?, hdec]
  cases sh <;>
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn]

public theorem eval_sub_imm64_val {pc : BitVec 64} {w : BitVec 32} {rd rn : Reg} {imm : BitVec 12}
    {sh : Bool} {rb : MachineRegs} {vn : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUB rd rn imm sh))
    (hn : rb.readReg64 rn = vn) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (vn - if sh then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64)) := by
  simp only [evalPureWord?, hdec]
  cases sh <;>
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn]

public theorem eval_add_reg64_val {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg} {rb : MachineRegs}
    {vn vm : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .ADD rd rn rm .LSL 0))
    (hn : rb.readReg64 rn = vn) (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (vn + vm)) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn, ← hm]

public theorem eval_sub_reg64_val {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg} {rb : MachineRegs}
    {vn vm : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUB rd rn rm .LSL 0))
    (hn : rb.readReg64 rn = vn) (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (vn - vm)) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn, ← hm]

public theorem eval_eor32_val {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg} {rb : MachineRegs}
    {vn vm : BitVec 64}
    (hdec : Arm64.decode w = some (.logicalShift .W32 .EOR rd rn rm .LSL 0))
    (hn : rb.readReg64 rn = vn) (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd ((vn.truncate 32 ^^^ vm.truncate 32).zeroExtend 64)) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    shiftVal, shift32, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
    MachineRegs.writeReg, MachineRegs.writeReg64, AtomSep.applyOptPState, ← hn, ← hm]

public theorem eval_movz32 {pc : BitVec 64} {w : BitVec 32} {rd : Reg} {imm : BitVec 16}
    {hw : Nat} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.moveWide .W32 .MOVZ rd imm hw)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd ((((imm.zeroExtend 64) <<< hw).truncate 32).zeroExtend 64)) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64]

public theorem eval_udiv64_val {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg} {rb : MachineRegs}
    {vn vm : BitVec 64}
    (hdec : Arm64.decode w = some (.dataProc2 .W64 .UDIV rd rn rm))
    (hn : rb.readReg64 rn = vn) (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (if vm == 0#64 then 0#64 else vn / vm)) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn, ← hm]

public theorem eval_subs_reg64_val {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg} {rb : MachineRegs}
    {vn vm : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUBS rd rn rm .LSL 0))
    (hn : rb.readReg64 rn = vn) (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb =
      some (pc + 4#64, (rb.writeReg64 rd (vn - vm)).setPState (AtomSep.subPState vn vm)) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn, ← hm]

public theorem eval_subs_imm64_val {pc : BitVec 64} {w : BitVec 32} {rd rn : Reg} {imm : BitVec 12}
    {rb : MachineRegs} {vn : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUBS rd rn imm false))
    (hn : rb.readReg64 rn = vn) :
    evalPureWord? pc w rb =
      some (pc + 4#64, (rb.writeReg64 rd (vn - imm.zeroExtend 64)).setPState (AtomSep.subPState vn (imm.zeroExtend 64))) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn]

public theorem eval_adds_reg64_val {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg} {rb : MachineRegs}
    {vn vm : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .ADDS rd rn rm .LSL 0))
    (hn : rb.readReg64 rn = vn) (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb =
      some (pc + 4#64, (rb.writeReg64 rd (vn + vm)).setPState (AtomSep.addPState vn vm)) := by
  simp only [evalPureWord?, hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn, ← hm]

public theorem eval_csel64_val {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg} {cc : CondCode}
    {rb : MachineRegs} {vn vm : BitVec 64}
    (hdec : Arm64.decode w = some (.condSelect .W64 .CSEL rd rn rm cc))
    (hn : rb.readReg64 rn = vn) (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (if ConditionHolds cc rb.pstate then vn else vm)) := by
  simp only [evalPureWord?, hdec]
  by_cases hc : ConditionHolds cc rb.pstate <;>
    simp [hc, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn, ← hm]

public theorem eval_csinc64_val {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg} {cc : CondCode}
    {rb : MachineRegs} {vn vm : BitVec 64}
    (hdec : Arm64.decode w = some (.condSelect .W64 .CSINC rd rn rm cc))
    (hn : rb.readReg64 rn = vn) (hm : rb.readReg64 rm = vm) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (if ConditionHolds cc rb.pstate then vn else vm + 1#64)) := by
  simp only [evalPureWord?, hdec]
  by_cases hc : ConditionHolds cc rb.pstate <;>
    simp [hc, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, ← hn, ← hm]

public theorem eval_flat {pc pc' : BitVec 64} {w : BitVec 32} {rb rb' rbFlat : MachineRegs}
    (h : evalPureWord? pc w rb = some (pc', rb')) (heq : rb' = rbFlat) :
    evalPureWord? pc w rb = some (pc', rbFlat) := heq ▸ h

end PureEvalHelpers

/-! ## 3. `stencil_step_range` Verification (28 Instructions, Pure Sequential) -/

/-- Exact 28-instruction machine code of `stencil_step_range` (zero relocations). -/
@[expose] public def stencilStepRangeWords : List (BitVec 32) :=
  [ 0xeb03005f#32, 0x54000342#32, 0xd1000488#32, 0xcb040049#32,
    0x5280002a#32, 0xaa0003eb#32, 0xaa0203ec#32, 0xf100059f#32,
    0x8b02016d#32, 0x8b0a004f#32, 0x9a9f358e#32, 0xab0a013f#32,
    0xd1000463#32, 0xcb0e01ae#32, 0x394001ad#32, 0x9a8f010f#32,
    0x394001ce#32, 0x386f680f#32, 0x9100058c#32, 0xeb03005f#32,
    0x9100056b#32, 0x9100054a#32, 0x4a0e01ad#32, 0x4a0f01ad#32,
    0x3822682d#32, 0x91000421#32, 0x54fffda1#32, 0xd65f03c0#32 ]

section StencilStepRange

variable {Extra : Nat → Iris.GFunctor}

private theorem stencilByte_eq_xor {src : List (BitVec 8)} {i l r : Nat}
    (hi : i < src.length) (hl : l < src.length) (hr : r < src.length)
    (hl_eq : l = if i == 0 then 0 else i - 1)
    (hr_eq : r = if i + 1 == src.length then src.length - 1 else i + 1) :
    ((src[i]'hi).zeroExtend 64 ^^^ (src[l]'hl).zeroExtend 64 ^^^ (src[r]'hr).zeroExtend 64).truncate 8 =
      stencilByte src i := by
  simp only [stencilByte, ← hl_eq, ← hr_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr,
    Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
    hk, show k < 64 by omega, decide_true, Bool.true_and]
  cases (src[i]'hi).getLsbD k <;> cases (src[l]'hl).getLsbD k <;> cases (src[r]'hr).getLsbD k <;> rfl

private theorem eval_cmp_x2_x3 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xeb03005f#32 rb =
      some (pc + 4#64, { rb with pstate := AtomSep.subPState rb.x2 rb.x3 }) := by
  simp only [evalPureWord?,
    show Arm64.decode 0xeb03005f#32 = some (.addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState]

private theorem eval_bhs_0x6c (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 4#64) 0x54000342#32 rb =
      some (if ConditionHolds .CS rb.pstate then pc + 0x6c#64 else pc + 8#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x54000342#32 = some (.bCond .CS 0x68#64) by decide]
  by_cases hc : ConditionHolds .CS rb.pstate <;>
    simp [hc, isPureRegInstr, AtomSep.evalPureInstr?,
      show pc + 4#64 + 0x68#64 = pc + 0x6c#64 by bv_omega,
      show pc + 4#64 + 4#64 = pc + 8#64 by bv_omega]

private theorem eval_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  rfl

private theorem eval_cmp_x12_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xf100059f#32 rb =
      some (pc + 4#64, { rb with pstate := AtomSep.subPState rb.x12 1#64 }) := by
  simp only [evalPureWord?,
    show Arm64.decode 0xf100059f#32 = some (.addSubImm .W64 .SUBS .xzr .x12 1#12 false) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState]

private theorem eval_csinc_x14 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9a9f358e#32 rb =
      some (pc + 4#64, { rb with x14 := if ConditionHolds .CC rb.pstate then rb.x12 else 1#64 }) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x9a9f358e#32 = some (.condSelect .W64 .CSINC .x14 .x12 .xzr .CC) by decide]
  by_cases hc : ConditionHolds .CC rb.pstate <;>
    simp [hc, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]

private theorem eval_cmn_x9_x10 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xab0a013f#32 rb =
      some (pc + 4#64, { rb with pstate := AtomSep.addPState rb.x9 rb.x10 }) := by
  simp only [evalPureWord?,
    show Arm64.decode 0xab0a013f#32 = some (.addSubShift .W64 .ADDS .xzr .x9 .x10 .LSL 0) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState]

private theorem eval_csel_x15 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9a8f010f#32 rb =
      some (pc + 4#64, { rb with x15 := if ConditionHolds .EQ rb.pstate then rb.x8 else rb.x15 }) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x9a8f010f#32 = some (.condSelect .W64 .CSEL .x15 .x8 .x15 .EQ) by decide]
  by_cases hz : ConditionHolds .EQ rb.pstate <;>
    simp [hz, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]

private theorem eval_bne_0x1c (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x68#64) 0x54fffda1#32 rb =
      some (if ConditionHolds .NE rb.pstate then pc + 0x1c#64 else pc + 0x6c#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x54fffda1#32 = some (.bCond .NE 18446744073709551540#64) by decide]
  by_cases hz : ConditionHolds .NE rb.pstate <;>
    simp [hz, isPureRegInstr, AtomSep.evalPureInstr?,
      show pc + 0x68#64 + 18446744073709551540#64 = pc + 0x1c#64 by bv_omega,
      show pc + 0x68#64 + 4#64 = pc + 0x6c#64 by bv_omega]

private theorem stencil_step_range_loop {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc src dst : BitVec 64}
    {dq : DFrac} {srcBs : List (BitVec 8)} {start stopIdx len : Nat}
    (halign : pc.toNat % 4 = 0)
    (hlen : srcBs.length = len) (hlen_bound : len ≤ 65536)
    (hstop_le : stopIdx ≤ len) :
    ∀ (rem k : Nat) (acc : List (BitVec 8)) (rb0 rb : MachineRegs) (ex : ExclRes)
      (_hrem : rem = stopIdx - start - k)
      (_hk : k < stopIdx - start)
      (hacc_len : acc.length = stopIdx - start),
      (∀ (j : Nat) (hj : j < k), acc[j]'(by omega) = stencilByte srcBs (start + j)) →
      PreservesCalleeRegs rb0 rb →
      rb.x30 = rb0.x30 →
      rb.x0 = src →
      rb.x1 = dst + BitVec.ofNat 64 k →
      rb.x2 = BitVec.ofNat 64 start →
      rb.x3 = BitVec.ofNat 64 (stopIdx - k) →
      rb.x4 = BitVec.ofNat 64 len →
      rb.x8 = BitVec.ofNat 64 (len - 1) →
      rb.x9 = BitVec.ofNat 64 start - BitVec.ofNat 64 len →
      rb.x10 = BitVec.ofNat 64 (k + 1) →
      rb.x11 = src + BitVec.ofNat 64 k →
      rb.x12 = BitVec.ofNat 64 (start + k) →
      iprop(codeWords (Extra := Extra) pc stencilStepRangeWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid ex ∗
            ptsToBytes src dq srcBs ∗
            ptsToBytes (dst + BitVec.ofNat 64 start) (.own 1) acc ∗
            (∀ (rb' : MachineRegs) (_ : PreservesCalleeRegs rb0 rb'),
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes src dq srcBs -∗
              ptsToBytes (dst + BitVec.ofNat 64 start) (.own 1) (stencilRange srcBs start stopIdx) -∗
              wpStop Program.pureMem stop tid E rb0.x30)) ⊢
        wpStop Program.pureMem stop tid E (pc + 0x1c#64) := by
  intro rem
  induction rem with
  | zero =>
    intro k _ _ _ _ hrem hk; omega
  | succ rem' ih =>
    intro k acc rb0 rb ex hrem hk hacc_len hacc_inv hcal hx30
      hx0 hx1 hx2 hx3 hx4 hx8 hx9 hx10 hx11 hx12
    have hsrc_len_le : srcBs.length ≤ 2 ^ 64 := by omega
    have hacc_len_le : acc.length ≤ 2 ^ 64 := by omega
    let i := start + k
    let l := if i == 0 then 0 else i - 1
    let r := if i + 1 == len then len - 1 else i + 1
    have hi_lt : i < srcBs.length := by omega
    have hl_lt : l < srcBs.length := by simp only [l, beq_iff_eq]; split <;> omega
    have hr_lt : r < srcBs.length := by simp only [r, beq_iff_eq]; split <;> omega
    have hk_acc : k < acc.length := by omega
    -- Address & flag equalities upfront so every step produces linear O(1) register updates
    have hx13_eq : rb.x11 + rb.x2 = src + BitVec.ofNat 64 i := by
      rw [hx11, hx2, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have hcsinc_eq : (if ConditionHolds .CC (AtomSep.subPState rb.x12 1#64) then rb.x12 else 1#64) =
        if i == 0 then 0#64 else 1#64 := by
      rw [hx12, AtomSep.conditionHolds_CC_subPState]
      by_cases hi0 : i = 0
      · simp [hi0, i]
      · have hnotlt : ¬ (BitVec.ofNat 64 (start + k) < 1#64) := by
          simp only [BitVec.lt_def, BitVec.toNat_ofNat]; simp [i] at hi0; omega
        have hbeq : (i == 0) = false := beq_eq_false_iff_ne.mpr hi0
        simp [hnotlt, hbeq]
    have hx14_eq : src + BitVec.ofNat 64 i - (if ConditionHolds .CC (AtomSep.subPState rb.x12 1#64) then rb.x12 else 1#64) =
        src + BitVec.ofNat 64 l := by
      rw [hcsinc_eq]
      simp only [l]
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, beq_iff_eq, ↓reduceIte]
        have hsub : BitVec.ofNat 64 i - 1#64 = BitVec.ofNat 64 (i - 1) := by
          have h1 : i = (i - 1) + 1 := by omega
          conv => lhs; rw [h1, BitVec.ofNat_add]
          bv_omega
        rw [show src + BitVec.ofNat 64 i - 1#64 = src + (BitVec.ofNat 64 i - 1#64) by bv_omega, hsub]
    have hcmn_z : ConditionHolds .EQ (AtomSep.addPState rb.x9 rb.x10) = (i + 1 == len) := by
      rw [AtomSep.conditionHolds_EQ_addPState, hx9, hx10]
      have hsum : BitVec.ofNat 64 start - BitVec.ofNat 64 len + BitVec.ofNat 64 (k + 1) =
          BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 len := by
        have : start + (k + 1) = i + 1 := by omega
        rw [← this, BitVec.ofNat_add]; bv_omega
      rw [hsum]
      by_cases heq : i + 1 = len
      · simp [heq]
      · have hne : BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 len ≠ 0#64 := by
          intro h0
          have h1 : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 len := by bv_omega
          have h2 := congrArg BitVec.toNat h1
          simp only [BitVec.toNat_ofNat] at h2
          omega
        simp only [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr heq]
    have hx15_eq : (if ConditionHolds .EQ (AtomSep.addPState rb.x9 rb.x10) = true then rb.x8 else rb.x2 + rb.x10) =
        BitVec.ofNat 64 r := by
      rw [hcmn_z, hx8, hx2, hx10, ← BitVec.ofNat_add]
      have : start + (k + 1) = i + 1 := by omega
      rw [this]; simp only [r]
      split <;> rfl
    have hx3_sub : rb.x3 - 1#64 = BitVec.ofNat 64 (stopIdx - (k + 1)) := by
      rw [hx3]
      have h1 : stopIdx - k = (stopIdx - (k + 1)) + 1 := by omega
      conv => lhs; rw [h1, BitVec.ofNat_add]
      bv_omega
    have hdst_ea : rb.x1 + rb.x2 = dst + BitVec.ofNat 64 start + BitVec.ofNat 64 k := by
      rw [hx1, hx2]; bv_omega
    mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hSrc, ⟨hDst, hCont⟩⟩⟩⟩⟩⟩
    -- +0x1c..+0x34 (7 pure steps, strictly depth-1 flat `{ rb with ... }` records!)
    let ps1 := AtomSep.subPState rb.x12 1#64
    let v14_1 := if ConditionHolds .CC ps1 then rb.x12 else 1#64
    let ps2 := AtomSep.addPState rb.x9 rb.x10
    let rb1 : MachineRegs := { rb with pstate := ps1 }
    let rb2 : MachineRegs := { rb with x13 := src + BitVec.ofNat 64 i, pstate := ps1 }
    let rb3 : MachineRegs := { rb with x13 := src + BitVec.ofNat 64 i, x15 := rb.x2 + rb.x10, pstate := ps1 }
    let rb4 : MachineRegs := { rb with x13 := src + BitVec.ofNat 64 i, x14 := v14_1, x15 := rb.x2 + rb.x10, pstate := ps1 }
    let rb5 : MachineRegs := { rb with x13 := src + BitVec.ofNat 64 i, x14 := v14_1, x15 := rb.x2 + rb.x10, pstate := ps2 }
    let rb6 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x13 := src + BitVec.ofNat 64 i, x14 := v14_1, x15 := rb.x2 + rb.x10, pstate := ps2 }
    let rb7 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x13 := src + BitVec.ofNat 64 i, x14 := src + BitVec.ofNat 64 l, x15 := rb.x2 + rb.x10, pstate := ps2 }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x1c#64) (ws := stencilStepRangeWords) (idx := 7) (align4_add pc 0x1c#64 halign rfl) rfl rfl
      (eval_flat (eval_subs_imm64_val (rb := rb) (rd := .xzr) (rn := .x12) (imm := 1#12) (vn := rb.x12) (by decide) rfl) (rfl : _ = rb1)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x1c#64 4#64 0x20#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x20#64) (ws := stencilStepRangeWords) (idx := 8) (align4_add pc 0x20#64 halign rfl) rfl rfl
      (eval_flat (rbFlat := rb2) (eval_add_reg64_val (rb := rb1) (rd := .x13) (rn := .x11) (rm := .x2) (vn := rb.x11) (vm := rb.x2) (by decide) rfl rfl)
        (by change { rb with x13 := rb.x11 + rb.x2, pstate := ps1 } = rb2; rw [hx13_eq])))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x20#64 4#64 0x24#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x24#64) (ws := stencilStepRangeWords) (idx := 9) (align4_add pc 0x24#64 halign rfl) rfl rfl
      (eval_flat (eval_add_reg64_val (rb := rb2) (rd := .x15) (rn := .x2) (rm := .x10) (vn := rb.x2) (vm := rb.x10) (by decide) rfl rfl) (rfl : _ = rb3)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x24#64 4#64 0x28#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x28#64) (ws := stencilStepRangeWords) (idx := 10) (align4_add pc 0x28#64 halign rfl) rfl rfl
      (eval_flat (eval_csinc64_val (rb := rb3) (rd := .x14) (rn := .x12) (rm := .xzr) (cc := .CC) (vn := rb.x12) (vm := 0#64) (by decide) rfl rfl) (rfl : _ = rb4)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x28#64 4#64 0x2c#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x2c#64) (ws := stencilStepRangeWords) (idx := 11) (align4_add pc 0x2c#64 halign rfl) rfl rfl
      (eval_flat (eval_adds_reg64_val (rb := rb4) (rd := .xzr) (rn := .x9) (rm := .x10) (vn := rb.x9) (vm := rb.x10) (by decide) rfl rfl) (rfl : _ = rb5)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x2c#64 4#64 0x30#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x30#64) (ws := stencilStepRangeWords) (idx := 12) (align4_add pc 0x30#64 halign rfl) rfl rfl
      (eval_flat (rbFlat := rb6) (eval_sub_imm64_val (rb := rb5) (rd := .x3) (rn := .x3) (imm := 1#12) (sh := false) (vn := rb.x3) (by decide) rfl)
        (by change { rb with x3 := rb.x3 - 1#64, x13 := src + BitVec.ofNat 64 i, x14 := v14_1, x15 := rb.x2 + rb.x10, pstate := ps2 } = rb6; rw [hx3_sub])))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x30#64 4#64 0x34#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x34#64) (ws := stencilStepRangeWords) (idx := 13) (align4_add pc 0x34#64 halign rfl) rfl rfl
      (eval_flat (rbFlat := rb7) (eval_sub_reg64_val (rb := rb6) (rd := .x14) (rn := .x13) (rm := .x14) (vn := src + BitVec.ofNat 64 i) (vm := v14_1) (by decide) rfl rfl)
        (by change { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x13 := src + BitVec.ofNat 64 i, x14 := src + BitVec.ofNat 64 i - v14_1, x15 := rb.x2 + rb.x10, pstate := ps2 } = rb7; dsimp only [v14_1, ps1]; rw [hx14_eq])))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x34#64 4#64 0x38#64 rfl]
    -- +0x38: ldrb w13, [x13]
    let bi := (srcBs[i]'hi_lt).zeroExtend 64
    let bl := (srcBs[l]'hl_lt).zeroExtend 64
    let br := (srcBs[r]'hr_lt).zeroExtend 64
    let rb8 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x13 := (bi.truncate 32).zeroExtend 64, x14 := src + BitVec.ofNat 64 l, x15 := rb.x2 + rb.x10, pstate := ps2 }
    mt_apply (wpStop_step_ldrb_offset_bytes (basePc := pc) (pc := pc + 0x38#64) (ws := stencilStepRangeWords) (cidx := 14) (align4_add pc 0x38#64 halign rfl) rfl rfl
      (rn := .x13) (rt := .x13) (off := 0#64) (dq := dq) (bs := srcBs) (rb := rb7) (by decide) (by decide) hi_lt hsrc_len_le
      (BitVec.add_zero _))
    mt_frame; mt_intro hRegs hSrc
    mt_apply (ipm_regs_rw tid (show rb7.writeReg .W32 .x13 bi = rb8 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x38#64 4#64 0x3c#64 rfl]
    -- +0x3c: csel x15, x8, x15, eq
    let rb9 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x13 := (bi.truncate 32).zeroExtend 64, x14 := src + BitVec.ofNat 64 l, x15 := BitVec.ofNat 64 r, pstate := ps2 }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x3c#64) (ws := stencilStepRangeWords) (idx := 15) (align4_add pc 0x3c#64 halign rfl) rfl rfl
      (eval_flat (rbFlat := rb9) (eval_csel64_val (rb := rb8) (rd := .x15) (rn := .x8) (rm := .x15) (cc := .EQ) (vn := rb.x8) (vm := rb.x2 + rb.x10) (by decide) rfl rfl)
        (by change { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x13 := (bi.truncate 32).zeroExtend 64, x14 := src + BitVec.ofNat 64 l, x15 := if ConditionHolds .EQ ps2 then rb.x8 else rb.x2 + rb.x10, pstate := ps2 } = rb9; dsimp only [ps2]; rw [hx15_eq])))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x3c#64 4#64 0x40#64 rfl]
    -- +0x40: ldrb w14, [x14]
    let rb10 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x13 := (bi.truncate 32).zeroExtend 64, x14 := (bl.truncate 32).zeroExtend 64, x15 := BitVec.ofNat 64 r, pstate := ps2 }
    mt_apply (wpStop_step_ldrb_offset_bytes (basePc := pc) (pc := pc + 0x40#64) (ws := stencilStepRangeWords) (cidx := 16) (align4_add pc 0x40#64 halign rfl) rfl rfl
      (rn := .x14) (rt := .x14) (off := 0#64) (dq := dq) (bs := srcBs) (rb := rb9) (by decide) (by decide) hl_lt hsrc_len_le
      (BitVec.add_zero _))
    mt_frame; mt_intro hRegs hSrc
    mt_apply (ipm_regs_rw tid (show rb9.writeReg .W32 .x14 bl = rb10 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x40#64 4#64 0x44#64 rfl]
    -- +0x44: ldrb w15, [x0, x15]
    let rb11 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x13 := (bi.truncate 32).zeroExtend 64, x14 := (bl.truncate 32).zeroExtend 64, x15 := (br.truncate 32).zeroExtend 64, pstate := ps2 }
    mt_apply (wpStop_step_ldrb_regOff_bytes (basePc := pc) (pc := pc + 0x44#64) (ws := stencilStepRangeWords) (cidx := 17) (align4_add pc 0x44#64 halign rfl) rfl rfl
      (rn := .x0) (rm := .x15) (rt := .x15) (dq := dq) (bs := srcBs) (rb := rb10) (by decide) (by decide) hr_lt hsrc_len_le
      (show rb.x0 + BitVec.ofNat 64 r = src + BitVec.ofNat 64 r by rw [hx0]))
    mt_frame; mt_intro hRegs hSrc
    mt_apply (ipm_regs_rw tid (show rb10.writeReg .W32 .x15 br = rb11 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x44#64 4#64 0x48#64 rfl]
    -- +0x48..+0x5c (6 pure steps, still depth-1!)
    let ps3 := AtomSep.subPState rb.x2 (BitVec.ofNat 64 (stopIdx - (k + 1)))
    let v13_1 := ((((bi.truncate 32).zeroExtend 64).truncate 32 ^^^ ((bl.truncate 32).zeroExtend 64).truncate 32)).zeroExtend 64
    let v13_2 := ((v13_1.truncate 32 ^^^ ((br.truncate 32).zeroExtend 64).truncate 32)).zeroExtend 64
    let rb12 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x12 := rb.x12 + 1#64, x13 := (bi.truncate 32).zeroExtend 64, x14 := (bl.truncate 32).zeroExtend 64, x15 := (br.truncate 32).zeroExtend 64, pstate := ps2 }
    let rb13 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x12 := rb.x12 + 1#64, x13 := (bi.truncate 32).zeroExtend 64, x14 := (bl.truncate 32).zeroExtend 64, x15 := (br.truncate 32).zeroExtend 64, pstate := ps3 }
    let rb14 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x11 := rb.x11 + 1#64, x12 := rb.x12 + 1#64, x13 := (bi.truncate 32).zeroExtend 64, x14 := (bl.truncate 32).zeroExtend 64, x15 := (br.truncate 32).zeroExtend 64, pstate := ps3 }
    let rb15 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x10 := rb.x10 + 1#64, x11 := rb.x11 + 1#64, x12 := rb.x12 + 1#64, x13 := (bi.truncate 32).zeroExtend 64, x14 := (bl.truncate 32).zeroExtend 64, x15 := (br.truncate 32).zeroExtend 64, pstate := ps3 }
    let rb16 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x10 := rb.x10 + 1#64, x11 := rb.x11 + 1#64, x12 := rb.x12 + 1#64, x13 := v13_1, x14 := (bl.truncate 32).zeroExtend 64, x15 := (br.truncate 32).zeroExtend 64, pstate := ps3 }
    let rb17 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x10 := rb.x10 + 1#64, x11 := rb.x11 + 1#64, x12 := rb.x12 + 1#64, x13 := v13_2, x14 := (bl.truncate 32).zeroExtend 64, x15 := (br.truncate 32).zeroExtend 64, pstate := ps3 }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x48#64) (ws := stencilStepRangeWords) (idx := 18) (align4_add pc 0x48#64 halign rfl) rfl rfl
      (eval_flat (eval_add_imm64_val (rb := rb11) (rd := .x12) (rn := .x12) (imm := 1#12) (sh := false) (vn := rb.x12) (by decide) rfl) (rfl : _ = rb12)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x48#64 4#64 0x4c#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x4c#64) (ws := stencilStepRangeWords) (idx := 19) (align4_add pc 0x4c#64 halign rfl) rfl rfl
      (eval_flat (eval_subs_reg64_val (rb := rb12) (rd := .xzr) (rn := .x2) (rm := .x3) (vn := rb.x2) (vm := BitVec.ofNat 64 (stopIdx - (k + 1))) (by decide) rfl rfl) (rfl : _ = rb13)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x4c#64 4#64 0x50#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x50#64) (ws := stencilStepRangeWords) (idx := 20) (align4_add pc 0x50#64 halign rfl) rfl rfl
      (eval_flat (eval_add_imm64_val (rb := rb13) (rd := .x11) (rn := .x11) (imm := 1#12) (sh := false) (vn := rb.x11) (by decide) rfl) (rfl : _ = rb14)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x50#64 4#64 0x54#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x54#64) (ws := stencilStepRangeWords) (idx := 21) (align4_add pc 0x54#64 halign rfl) rfl rfl
      (eval_flat (eval_add_imm64_val (rb := rb14) (rd := .x10) (rn := .x10) (imm := 1#12) (sh := false) (vn := rb.x10) (by decide) rfl) (rfl : _ = rb15)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x54#64 4#64 0x58#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x58#64) (ws := stencilStepRangeWords) (idx := 22) (align4_add pc 0x58#64 halign rfl) rfl rfl
      (eval_flat (eval_eor32_val (rb := rb15) (rd := .x13) (rn := .x13) (rm := .x14) (vn := (bi.truncate 32).zeroExtend 64) (vm := (bl.truncate 32).zeroExtend 64) (by decide) rfl rfl) (rfl : _ = rb16)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x58#64 4#64 0x5c#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x5c#64) (ws := stencilStepRangeWords) (idx := 23) (align4_add pc 0x5c#64 halign rfl) rfl rfl
      (eval_flat (eval_eor32_val (rb := rb16) (rd := .x13) (rn := .x13) (rm := .x15) (vn := v13_1) (vm := (br.truncate 32).zeroExtend 64) (by decide) rfl rfl) (rfl : _ = rb17)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x5c#64 4#64 0x60#64 rfl]
    -- +0x60: strb w13, [x1, x2]
    mt_apply (wpStop_step_strb_regOff_bytes (basePc := pc) (pc := pc + 0x60#64) (ws := stencilStepRangeWords) (cidx := 24) (align4_add pc 0x60#64 halign rfl) rfl rfl
      (rn := .x1) (rm := .x2) (rt := .x13) (bs := acc) (rb := rb17) (ex := ex) (by decide) (by decide) hk_acc hacc_len_le
      hdst_ea)
    mt_frame; mt_intro hRegs hEx hDst
    rw [add_bv64_assoc pc 0x60#64 4#64 0x64#64 rfl]
    -- +0x64: add x1, x1, #1
    let rbEnd : MachineRegs := { rb with x1 := rb.x1 + 1#64, x3 := BitVec.ofNat 64 (stopIdx - (k + 1)), x10 := rb.x10 + 1#64, x11 := rb.x11 + 1#64, x12 := rb.x12 + 1#64, x13 := v13_2, x14 := (bl.truncate 32).zeroExtend 64, x15 := (br.truncate 32).zeroExtend 64, pstate := ps3 }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x64#64) (ws := stencilStepRangeWords) (idx := 25) (align4_add pc 0x64#64 halign rfl) rfl rfl
      (eval_flat (eval_add_imm64_val (rb := rb17) (rd := .x1) (rn := .x1) (imm := 1#12) (sh := false) (vn := rb.x1) (by decide) rfl) (rfl : _ = rbEnd)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x64#64 4#64 0x68#64 rfl]
    -- +0x68: b.ne +0x1c
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x68#64) (ws := stencilStepRangeWords) (idx := 26) (align4_add pc 0x68#64 halign rfl) rfl rfl
      (eval_bne_0x1c pc rbEnd))
    mt_frame; mt_intro hRegs
    -- Identify written byte with `stencilByte srcBs i`
    have hbyte_eq : (rb17.readReg64 .x13).truncate 8 = stencilByte srcBs i := by
      have h1 := stencilByte_eq_xor hi_lt hl_lt hr_lt rfl (by rw [hlen])
      rw [← h1]
      change v13_2.truncate 8 = _
      simp only [v13_2, v13_1, bi, bl, br]
      apply BitVec.eq_of_getLsbD_eq; intro m hm
      simp [BitVec.truncate, BitVec.zeroExtend, hm]
    -- Check loop termination flag `z`
    have hz_loop : ConditionHolds .NE rbEnd.pstate = decide (rem' ≠ 0) := by
      change ConditionHolds .NE (AtomSep.subPState rb.x2 (BitVec.ofNat 64 (stopIdx - (k + 1)))) = decide (rem' ≠ 0)
      rw [AtomSep.conditionHolds_NE_subPState, hx2]
      by_cases h0 : rem' = 0
      · have hse : start = stopIdx - (k + 1) := by omega
        simp [h0, hse]
      · have hne : BitVec.ofNat 64 start ≠ BitVec.ofNat 64 (stopIdx - (k + 1)) := by
          intro he
          have h2 := congrArg BitVec.toNat he
          simp only [BitVec.toNat_ofNat] at h2
          omega
        simp [h0, hne]
    rw [hz_loop]
    by_cases h0 : rem' = 0
    · simp only [show (decide (rem' ≠ 0) = true) = False by simp [h0], ↓reduceIte]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x6c#64) (ws := stencilStepRangeWords) (idx := 27) (align4_add pc 0x6c#64 halign rfl) rfl rfl
        (eval_ret (pc + 0x6c#64) rbEnd))
      mt_frame; mt_intro hRegs
      have hx30_end : rbEnd.x30 = rb0.x30 := hx30
      rw [hx30_end]
      have hacc_final : acc.set k (stencilByte srcBs i) = stencilRange srcBs start stopIdx := by
        apply List.ext_getElem
        · simp [stencilRange, hacc_len]
        · intro j hj1 hj2
          simp only [stencilRange, List.getElem_map, List.getElem_range]
          by_cases hjk : j = k
          · subst hjk; simp [List.getElem_set_self, i]
          · have hjlt : j < k := by simp [hacc_len] at hj1; omega
            rw [List.getElem_set_ne (by omega)]
            exact hacc_inv j hjlt
      have hcal' : PreservesCalleeRegs rb0 rbEnd := hcal
      mt_apply (ipm_ptsToBytes_rw (a1 := dst + BitVec.ofNat 64 start) (dq := .own 1) rfl (show acc.set k ((rb17.readReg64 .x13).truncate 8) = stencilRange srcBs start stopIdx by rw [hbyte_eq, hacc_final]))
      mt_splitl [hDst]; · mt_exact hDst
      mt_intro hDst
      mt_specialize hCont with %rbEnd %hcal' hRegs hEx hSrc hDst
      mt_exact hCont
    · simp only [show (decide (rem' ≠ 0) = true) = True by simp [h0], ↓reduceIte]
      have hrem_next : rem' = stopIdx - start - (k + 1) := by omega
      have hk_next : k + 1 < stopIdx - start := by omega
      have hacc_next_len : (acc.set k (stencilByte srcBs i)).length = stopIdx - start := by
        simp [hacc_len]
      have hacc_next_inv : ∀ (j : Nat) (hj : j < k + 1),
          (acc.set k (stencilByte srcBs i))[j]'(by omega) = stencilByte srcBs (start + j) := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk; simp [List.getElem_set_self, i]
        · rw [List.getElem_set_ne (by omega)]; exact hacc_inv j (by omega)
      have hih := ih (k + 1) (acc.set k (stencilByte srcBs i)) rb0 rbEnd none
        hrem_next hk_next hacc_next_len hacc_next_inv
        hcal hx30 hx0
        (show rb.x1 + 1#64 = dst + BitVec.ofNat 64 (k + 1) by
          rw [hx1, BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add])
        hx2 rfl hx4 hx8 hx9
        (show rb.x10 + 1#64 = BitVec.ofNat 64 (k + 1 + 1) by
          rw [hx10, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add])
        (show rb.x11 + 1#64 = src + BitVec.ofNat 64 (k + 1) by
          rw [hx11, BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add])
        (show rb.x12 + 1#64 = BitVec.ofNat 64 (start + (k + 1)) by
          rw [hx12, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_assoc])
      mt_apply (ipm_ptsToBytes_rw (a1 := dst + BitVec.ofNat 64 start) (dq := .own 1) rfl (show acc.set k ((rb17.readReg64 .x13).truncate 8) = acc.set k (stencilByte srcBs i) by rw [hbyte_eq]))
      mt_splitl [hDst]; · mt_exact hDst
      mt_intro hDst
      mt_apply hih
      mt_frame

/-- Full specification for `stencil_step_range(src, dst, start, stop, len)` with arbitrary
    read fraction `dq` on `src` and exclusive ownership of only the output slice `dst[start..stop)`. -/
public theorem stencil_step_range_spec {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc src dst : BitVec 64}
    {dq : DFrac} {srcBs dstOld : List (BitVec 8)} {start stopIdx len : Nat}
    {rb : MachineRegs} {ex : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hlen : srcBs.length = len) (hlen_bound : len ≤ 65536)
    (hstart_le : start ≤ stopIdx) (hstop_le : stopIdx ≤ len)
    (hdst_len : dstOld.length = stopIdx - start)
    (hx0 : rb.x0 = src) (hx1 : rb.x1 = dst)
    (hx2 : rb.x2 = BitVec.ofNat 64 start) (hx3 : rb.x3 = BitVec.ofNat 64 stopIdx)
    (hx4 : rb.x4 = BitVec.ofNat 64 len) :
    iprop(codeWords (Extra := Extra) pc stencilStepRangeWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid ex ∗
          ptsToBytes src dq srcBs ∗
          ptsToBytes (dst + BitVec.ofNat 64 start) (.own 1) dstOld ∗
          (∀ (rb' : MachineRegs) (ex' : ExclRes) (_ : PreservesCalleeRegs rb rb'),
            regsOwnAt tid rb' -∗ exclMonAt tid ex' -∗
            ptsToBytes src dq srcBs -∗
            ptsToBytes (dst + BitVec.ofNat 64 start) (.own 1) (stencilRange srcBs start stopIdx) -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hSrc, ⟨hDst, hCont⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc) (ws := stencilStepRangeWords) (idx := 0) halign rfl (by bv_omega) (eval_cmp_x2_x3 pc rb))
  mt_frame; mt_intro hRegs
  mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 4#64) (ws := stencilStepRangeWords) (idx := 1) (by bv_omega) rfl rfl
    (eval_bhs_0x6c pc { rb with pstate := AtomSep.subPState rb.x2 rb.x3 }))
  mt_frame; mt_intro hRegs
  have hcarry : ConditionHolds .CS (AtomSep.subPState rb.x2 rb.x3) = decide (stopIdx ≤ start) := by
    rw [AtomSep.conditionHolds_CS_subPState, hx2, hx3]
    simp only [BitVec.le_def, BitVec.toNat_ofNat,
      show start % 2 ^ 64 = start by omega, show stopIdx % 2 ^ 64 = stopIdx by omega]
  simp only [hcarry]
  by_cases hempty : stopIdx ≤ start
  · simp only [hempty, _root_.decide_true, ↓reduceIte]
    let rb1 : MachineRegs := { rb with pstate := AtomSep.subPState rb.x2 rb.x3 }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x6c#64) (ws := stencilStepRangeWords) (idx := 27) (by bv_omega) rfl rfl
      (eval_ret (pc + 0x6c#64) rb1))
    mt_frame; mt_intro hRegs
    have hnil1 : dstOld = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hnil2 : stencilRange srcBs start stopIdx = [] := by
      simp [stencilRange, show stopIdx - start = 0 by omega]
    subst hnil1; rw [hnil2]
    have hcal0 : PreservesCalleeRegs rb rb1 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    mt_specialize hCont with %rb1 %ex %hcal0 hRegs hEx hSrc hDst
    mt_exact hCont
  · simp only [hempty, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlen_sub : BitVec.ofNat 64 len - 1#64 = BitVec.ofNat 64 (len - 1) := by
      have h1 : len = (len - 1) + 1 := by omega
      conv => lhs; rw [h1, BitVec.ofNat_add]
      bv_omega
    let ps0 := AtomSep.subPState rb.x2 rb.x3
    let rb0' : MachineRegs := { rb with pstate := ps0 }
    let rba : MachineRegs := { rb with x8 := rb.x4 - 1#64, pstate := ps0 }
    let rbb : MachineRegs := { rb with x8 := rb.x4 - 1#64, x9 := rb.x2 - rb.x4, pstate := ps0 }
    let rbc : MachineRegs := { rb with x8 := rb.x4 - 1#64, x9 := rb.x2 - rb.x4, x10 := 1#64, pstate := ps0 }
    let rbd : MachineRegs := { rb with x8 := rb.x4 - 1#64, x9 := rb.x2 - rb.x4, x10 := 1#64, x11 := rb.x0, pstate := ps0 }
    let rbInit : MachineRegs := { rb with x8 := rb.x4 - 1#64, x9 := rb.x2 - rb.x4, x10 := 1#64, x11 := rb.x0, x12 := rb.x2, pstate := ps0 }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 8#64) (ws := stencilStepRangeWords) (idx := 2) (by bv_omega) rfl rfl
      (eval_flat (eval_sub_imm64_val (rb := rb0') (rd := .x8) (rn := .x4) (imm := 1#12) (sh := false) (vn := rb.x4) (by decide) rfl) (rfl : _ = rba)))
    mt_frame; mt_intro hRegs
    rw [show pc + 8#64 + 4#64 = pc + 0xc#64 by bv_omega]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xc#64) (ws := stencilStepRangeWords) (idx := 3) (by bv_omega) rfl rfl
      (eval_flat (eval_sub_reg64_val (rb := rba) (rd := .x9) (rn := .x2) (rm := .x4) (vn := rb.x2) (vm := rb.x4) (by decide) rfl rfl) (rfl : _ = rbb)))
    mt_frame; mt_intro hRegs
    rw [show pc + 0xc#64 + 4#64 = pc + 0x10#64 by bv_omega]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x10#64) (ws := stencilStepRangeWords) (idx := 4) (by bv_omega) rfl rfl
      (eval_flat (eval_movz32 (rb := rbb) (rd := .x10) (imm := 1#16) (hw := 0) (by decide)) (rfl : _ = rbc)))
    mt_frame; mt_intro hRegs
    rw [show pc + 0x10#64 + 4#64 = pc + 0x14#64 by bv_omega]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x14#64) (ws := stencilStepRangeWords) (idx := 5) (by bv_omega) rfl rfl
      (eval_flat (eval_mov64_val (rb := rbc) (rd := .x11) (rm := .x0) (vm := rb.x0) (by decide) rfl) (rfl : _ = rbd)))
    mt_frame; mt_intro hRegs
    rw [show pc + 0x14#64 + 4#64 = pc + 0x18#64 by bv_omega]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x18#64) (ws := stencilStepRangeWords) (idx := 6) (by bv_omega) rfl rfl
      (eval_flat (eval_mov64_val (rb := rbd) (rd := .x12) (rm := .x2) (vm := rb.x2) (by decide) rfl) (rfl : _ = rbInit)))
    mt_frame; mt_intro hRegs
    rw [show pc + 0x18#64 + 4#64 = pc + 0x1c#64 by bv_omega]
    have hloop := stencil_step_range_loop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
      (pc := pc) (src := src) (dst := dst) (dq := dq) (srcBs := srcBs)
      (start := start) (stopIdx := stopIdx) (len := len)
      halign hlen hlen_bound hstop_le (stopIdx - start) 0 dstOld rb rbInit ex
      (by omega) (by omega) hdst_len (fun _ hj => by omega)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl hx0 (show rb.x1 = dst + BitVec.ofNat 64 0 by rw [hx1]; bv_omega)
      hx2 (show rb.x3 = BitVec.ofNat 64 (stopIdx - 0) by simpa using hx3) hx4
      (show rb.x4 - 1#64 = BitVec.ofNat 64 (len - 1) by rw [hx4, hlen_sub])
      (show rb.x2 - rb.x4 = BitVec.ofNat 64 start - BitVec.ofNat 64 len by rw [hx2, hx4])
      rfl
      (show rb.x0 = src + BitVec.ofNat 64 0 by rw [hx0]; bv_omega)
      (show rb.x2 = BitVec.ofNat 64 (start + 0) by simpa using hx2)
    mt_apply hloop
    mt_frame
    mt_intro %rb' %hcal' hRegs' hEx' hSrc' hDst'
    mt_specialize hCont with %rb' %none %hcal' hRegs' hEx' hSrc' hDst'
    mt_exact hCont

end StencilStepRange

/-! ## 4. Barrier Ping-Pong Protocol (`barP`, `barQ`, `barrier_shift_round`) -/

section BarrierProtocol

variable {Extra : Nat → Iris.GFunctor}

/-- Write-slice predicate for worker `i`: exclusive ownership of arbitrary `segEnd - segStart` bytes
    at `buf + segStart W len i`. -/
@[expose] public def workerWriteSlice (buf : BitVec 64) (W len : Nat) (i : Fin W) : MtIPropFor Extra :=
  iprop(∃ s : List (BitVec 8),
    ⌜s.length = segEnd W len i.val - segStart W len i.val⌝ ∗
    ptsToBytes (buf + BitVec.ofNat 64 (segStart W len i.val)) (.own 1) s)

/-- Pre-barrier resource handed in by worker `i` at the end of round `r`. -/
@[expose] public def barP (bufA bufB : BitVec 64) (W : Nat) (bs0 : List (BitVec 8))
    (r : Nat) (i : Fin W) : MtIPropFor Extra :=
  let src := if r % 2 == 0 then bufA else bufB
  let dst := if r % 2 == 0 then bufB else bufA
  let cur := stencilRounds r bs0
  iprop(ptsToBytes src (.own (workerFrac W i)) cur ∗
        ptsToBytes (dst + BitVec.ofNat 64 (segStart W bs0.length i.val)) (.own 1)
          (stencilRange cur (segStart W bs0.length i.val) (segEnd W bs0.length i.val)))

/-- Post-barrier resource received by worker `i` after round `r`. -/
@[expose] public def barQ (bufA bufB : BitVec 64) (W : Nat) (bs0 : List (BitVec 8))
    (r : Nat) (i : Fin W) : MtIPropFor Extra :=
  let nextSrc := if r % 2 == 0 then bufB else bufA
  let nextDst := if r % 2 == 0 then bufA else bufB
  iprop(ptsToBytes nextSrc (.own (workerFrac W i)) (stencilRounds (r + 1) bs0) ∗
        workerWriteSlice nextDst W bs0.length i)

/-- Purely spatial (zero ghost-state!) round-`r` barrier shift:
    recombines `W` read fractions of `src` into full ownership and splits it into `W` write slices,
    while reassembling `W` computed slices of `dst` into `stencilRounds (r + 1) bs0` and splitting it
    into `W` read fractions. -/
public theorem barrier_shift_round (bufA bufB : BitVec 64) (W : Nat) (bs0 : List (BitVec 8))
    (hW1 : 1 ≤ W) (hW4 : W ≤ 4) (hlen : bs0.length ≤ 2 ^ 64) (E : CoPset) (r : Nat) :
    bigSepFin W (barP (Extra := Extra) bufA bufB W bs0 r) ⊢
      iprop(|={E}=> bigSepFin W (barQ bufA bufB W bs0 r)) := by
  let src := if r % 2 == 0 then bufA else bufB
  let dst := if r % 2 == 0 then bufB else bufA
  let cur := stencilRounds r bs0
  have hcurLen : cur.length = bs0.length := stencilRounds_length r bs0
  have hcurLenLe : cur.length ≤ 2 ^ 64 := hcurLen ▸ hlen
  have hWpos : 0 < W := by omega
  have hsepP : bigSepFin W (barP (Extra := Extra) bufA bufB W bs0 r) ⊣⊢
      iprop(bigSepFin W (fun i => ptsToBytes src (.own (workerFrac W i)) cur) ∗
            bigSepFin W (fun i =>
              ptsToBytes (dst + BitVec.ofNat 64 (segStart W bs0.length i.val)) (.own 1)
                (stencilRange cur (segStart W bs0.length i.val) (segEnd W bs0.length i.val)))) :=
    bigSepFin_sep _ _
  have hsepQ : bigSepFin W (barQ (Extra := Extra) bufA bufB W bs0 r) ⊣⊢
      iprop(bigSepFin W (fun i => ptsToBytes dst (.own (workerFrac W i)) (stencilRounds (r + 1) bs0)) ∗
            bigSepFin W (fun i => workerWriteSlice src W bs0.length i)) :=
    bigSepFin_sep _ _
  have hsrcToSlices :
      bigSepFin W (fun i => ptsToBytes (Extra := Extra) src (.own (workerFrac W i)) cur) ⊢
        bigSepFin W (fun i => workerWriteSlice src W bs0.length i) := by
    refine (ptsToBytes_split_fracs hW1 hW4).2.trans ?_
    refine (ptsToBytes_split_slices hWpos hcurLenLe).1.trans ?_
    refine bigSepFin_mono fun i => ?_
    rw [hcurLen]
    have hse := segEnd_le_len (len := bs0.length) hWpos i.isLt
    have hsl := segStart_le_segEnd W bs0.length i.val
    mt_start as hSlice
    unfold workerWriteSlice
    mt_exists ((cur.drop (segStart W bs0.length i.val)).take (segEnd W bs0.length i.val - segStart W bs0.length i.val))
    mt_splitl []
    · mt_pure; simp [hcurLen]; omega
    · mt_exact hSlice
  have hdstToFracs :
      bigSepFin W (fun i =>
        ptsToBytes (Extra := Extra) (dst + BitVec.ofNat 64 (segStart W bs0.length i.val)) (.own 1)
          (stencilRange cur (segStart W bs0.length i.val) (segEnd W bs0.length i.val))) ⊢
        bigSepFin W (fun i => ptsToBytes dst (.own (workerFrac W i)) (stencilRounds (r + 1) bs0)) := by
    have hreasm :
        bigSepFin W (fun i =>
          ptsToBytes (Extra := Extra) (dst + BitVec.ofNat 64 (segStart W bs0.length i.val)) (.own 1)
            (stencilRange cur (segStart W bs0.length i.val) (segEnd W bs0.length i.val))) ⊣⊢
          ptsToBytes dst (.own 1) (stencilStep cur) := by
      simpa [hcurLen] using ptsToBytes_reassemble_stencil (Extra := Extra) (addr := dst) (src := cur) hWpos hcurLenLe
    rw [stencilRounds_succ_right]
    exact hreasm.1.trans (ptsToBytes_split_fracs hW1 hW4).1
  refine Entails.trans (hsepP.1.trans ?_) (Iris.fupd_intro (E := E))
  exact ((BI.sep_mono hsrcToSlices hdstToFracs).trans BI.sep_comm.1).trans hsepQ.2

end BarrierProtocol

/-! ## 5. `stencil_worker` Verification (Parametric over Abstract `MiniThreadRTIface`) -/

/-- Template words of `stencil_worker` parameterized by its 11 relocated instruction words. -/
@[expose] public def stencilWorkerWords
    (w1c w20 w24 w28 w2c w30 w58 w60 w74 w78 w88 : BitVec 32) : List (BitVec 32) :=
  [ 0xa9bc67fe#32, 0xa90257f6#32, 0xf9400816#32, 0xaa1f03f9#32,
    0xa9034ff4#32, 0xa9405414#32, 0xa9015ff8#32,
    w1c, w20, w24, w28, w2c, w30,
    0x37000099#32, 0xaa1303e0#32, 0xaa1703e1#32, 0x14000003#32,
    0xaa1703e0#32, 0xaa1303e1#32, 0xaa1403e2#32, 0xaa1503e3#32,
    0xaa1603e4#32, w58, 0xaa1803e0#32, w60,
    0x91000739#32, 0xf100133f#32, 0x54fffe41#32,
    0xa9434ff4#32, w74, w78, 0xa94257f6#32,
    0xa9415ff8#32, 0xa8c467fe#32, w88 ]

/-- Placement-generic persistent code predicate for `stencil_worker`. -/
public def stencilWorkerCode {Extra : Nat → Iris.GFunctor}
    (paddrs : BarrierStencilAddrs) (addrs : MtRuntimeAddrs) : MtIPropFor Extra :=
  iprop(∃ (w1c w20 w24 w28 w2c w30 w58 w60 w74 w78 w88 : BitVec 32)
          (barWaitPc wgDonePc : BitVec 64),
    ⌜paddrs.stencilWorkerAddr.toNat % 4 = 0 ∧
     addrs.barrierWaitAddr = some barWaitPc ∧
     addrs.wgDoneAddr = some wgDonePc ∧
     IsAdrpAddPair (paddrs.stencilWorkerAddr + 0x1c#64) .x19 paddrs.gBufAAddr w1c w20 ∧
     IsAdrpAddPair (paddrs.stencilWorkerAddr + 0x24#64) .x23 paddrs.gBufBAddr w24 w28 ∧
     IsAdrpAddPair (paddrs.stencilWorkerAddr + 0x2c#64) .x24 paddrs.gBarAddr w2c w30 ∧
     IsBlWord (paddrs.stencilWorkerAddr + 0x58#64) paddrs.stencilStepRangeAddr w58 ∧
     IsBlWord (paddrs.stencilWorkerAddr + 0x60#64) barWaitPc w60 ∧
     IsAdrpAddPair (paddrs.stencilWorkerAddr + 0x74#64) .x0 paddrs.gWgAddr w74 w78 ∧
     IsBWord (paddrs.stencilWorkerAddr + 0x88#64) wgDonePc w88⌝ ∗
    codeWords paddrs.stencilWorkerAddr
      (stencilWorkerWords w1c w20 w24 w28 w2c w30 w58 w60 w74 w78 w88))

public theorem stencilWorkerCode_eq {Extra : Nat → Iris.GFunctor}
    (paddrs : BarrierStencilAddrs) (addrs : MtRuntimeAddrs) :
    stencilWorkerCode (Extra := Extra) paddrs addrs =
      iprop(∃ (w1c w20 w24 w28 w2c w30 w58 w60 w74 w78 w88 : BitVec 32)
              (barWaitPc wgDonePc : BitVec 64),
        ⌜paddrs.stencilWorkerAddr.toNat % 4 = 0 ∧
         addrs.barrierWaitAddr = some barWaitPc ∧
         addrs.wgDoneAddr = some wgDonePc ∧
         IsAdrpAddPair (paddrs.stencilWorkerAddr + 0x1c#64) .x19 paddrs.gBufAAddr w1c w20 ∧
         IsAdrpAddPair (paddrs.stencilWorkerAddr + 0x24#64) .x23 paddrs.gBufBAddr w24 w28 ∧
         IsAdrpAddPair (paddrs.stencilWorkerAddr + 0x2c#64) .x24 paddrs.gBarAddr w2c w30 ∧
         IsBlWord (paddrs.stencilWorkerAddr + 0x58#64) paddrs.stencilStepRangeAddr w58 ∧
         IsBlWord (paddrs.stencilWorkerAddr + 0x60#64) barWaitPc w60 ∧
         IsAdrpAddPair (paddrs.stencilWorkerAddr + 0x74#64) .x0 paddrs.gWgAddr w74 w78 ∧
         IsBWord (paddrs.stencilWorkerAddr + 0x88#64) wgDonePc w88⌝ ∗
        codeWords paddrs.stencilWorkerAddr
          (stencilWorkerWords w1c w20 w24 w28 w2c w30 w58 w60 w74 w78 w88)) := by
  unfold stencilWorkerCode; rfl

public instance instPersistentStencilWorkerCode {Extra : Nat → Iris.GFunctor}
    (paddrs : BarrierStencilAddrs) (addrs : MtRuntimeAddrs) :
    Persistent (stencilWorkerCode (Extra := Extra) paddrs addrs) := by
  unfold stencilWorkerCode; infer_instance

section StencilWorker

variable {Extra : Nat → Iris.GFunctor}

private theorem eval_tbnz_w25 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x34#64) 0x37000099#32 rb =
      some (if rb.x25.getLsbD 0 then pc + 0x44#64 else pc + 0x38#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x37000099#32 = some (.tbz .W32 true .x25 0 0x10#64) by decide]
  by_cases hb : rb.x25.getLsbD 0 <;>
    simp [hb, isPureRegInstr, AtomSep.evalPureInstr?,
      MachineRegs.readReg64, MachineRegs.readGpr,
      show pc + 0x34#64 + 0x10#64 = pc + 0x44#64 by bv_omega,
      show pc + 0x34#64 + 4#64 = pc + 0x38#64 by bv_omega]

private theorem eval_b_0x4c (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x40#64) 0x14000003#32 rb = some (pc + 0x4c#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x14000003#32 = some (.b 0xc#64) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, show pc + 0x40#64 + 0xc#64 = pc + 0x4c#64 by bv_omega]

private theorem eval_cmp_x25_4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xf100133f#32 rb =
      some (pc + 4#64, { rb with pstate := AtomSep.subPState rb.x25 4#64 }) := by
  simp only [evalPureWord?,
    show Arm64.decode 0xf100133f#32 = some (.addSubImm .W64 .SUBS .xzr .x25 4#12 false) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState]

private theorem eval_bne_0x34 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x6c#64) 0x54fffe41#32 rb =
      some (if ConditionHolds .NE rb.pstate then pc + 0x34#64 else pc + 0x70#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x54fffe41#32 = some (.bCond .NE 18446744073709551560#64) by decide]
  by_cases hz : ConditionHolds .NE rb.pstate <;>
    simp [hz, isPureRegInstr, AtomSep.evalPureInstr?,
      show pc + 0x6c#64 + 18446744073709551560#64 = pc + 0x34#64 by bv_omega,
      show pc + 0x6c#64 + 4#64 = pc + 0x70#64 by bv_omega]

public theorem split_stack_64_to_8words (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 64) :
    ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
      iprop(∃ (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64),
        ptsTo64 base (.own 1) v0 ∗ ptsTo64 (base + 8#64) (.own 1) v1 ∗
        ptsTo64 (base + 16#64) (.own 1) v2 ∗ ptsTo64 (base + 24#64) (.own 1) v3 ∗
        ptsTo64 (base + 32#64) (.own 1) v4 ∗ ptsTo64 (base + 40#64) (.own 1) v5 ∗
        ptsTo64 (base + 48#64) (.own 1) v6 ∗ ptsTo64 (base + 56#64) (.own 1) v7) := by
  have step1 := ptsToBytes_split_ptsTo64 (Extra := Extra) base (.own 1) bs (by omega) (by omega)
  have h1 : (bs.drop 8).length = 56 := by simp [hlen]
  have step2 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 8#64) (.own 1) (bs.drop 8) (by omega) (by omega)
  have h2 : ((bs.drop 8).drop 8).length = 48 := by simp [hlen]
  have step3 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 16#64) (.own 1) ((bs.drop 8).drop 8) (by omega) (by omega)
  have h3 : (((bs.drop 8).drop 8).drop 8).length = 40 := by simp [hlen]
  have step4 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 24#64) (.own 1) (((bs.drop 8).drop 8).drop 8) (by omega) (by omega)
  have h4 : ((((bs.drop 8).drop 8).drop 8).drop 8).length = 32 := by simp [hlen]
  have step5 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 32#64) (.own 1) ((((bs.drop 8).drop 8).drop 8).drop 8) (by omega) (by omega)
  have h5 : (((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).length = 24 := by simp [hlen]
  have step6 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 40#64) (.own 1) (((((bs.drop 8).drop 8).drop 8).drop 8).drop 8) (by omega) (by omega)
  have h6 : ((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).length = 16 := by simp [hlen]
  have step7 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 48#64) (.own 1) ((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by omega) (by omega)
  have h7 : (((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).length = 8 := by simp [hlen]
  have step8 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 56#64) (.own 1) (((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by omega) (by omega)
  have h8 : ((((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [hlen])
  rw [step1, step2, show base + 8#64 + 8#64 = base + 16#64 by bv_omega,
    step3, show base + 16#64 + 8#64 = base + 24#64 by bv_omega,
    step4, show base + 24#64 + 8#64 = base + 32#64 by bv_omega,
    step5, show base + 32#64 + 8#64 = base + 40#64 by bv_omega,
    step6, show base + 40#64 + 8#64 = base + 48#64 by bv_omega,
    step7, show base + 48#64 + 8#64 = base + 56#64 by bv_omega,
    step8, h8, ptsToBytes_nil]
  mt_start as ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, ⟨h5, ⟨h6, ⟨h7, _⟩⟩⟩⟩⟩⟩⟩⟩
  mt_exists (Arm64.word64OfBytesLE bs 0)
  mt_exists (Arm64.word64OfBytesLE (bs.drop 8) 0)
  mt_exists (Arm64.word64OfBytesLE ((bs.drop 8).drop 8) 0)
  mt_exists (Arm64.word64OfBytesLE (((bs.drop 8).drop 8).drop 8) 0)
  mt_exists (Arm64.word64OfBytesLE ((((bs.drop 8).drop 8).drop 8).drop 8) 0)
  mt_exists (Arm64.word64OfBytesLE (((((bs.drop 8).drop 8).drop 8).drop 8).drop 8) 0)
  mt_exists (Arm64.word64OfBytesLE ((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0)
  mt_exists (Arm64.word64OfBytesLE (((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0)
  mt_splitl [h0]; · mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_splitl [h3]; · mt_exact h3
  mt_splitl [h4]; · mt_exact h4
  mt_splitl [h5]; · mt_exact h5
  mt_splitl [h6]; · mt_exact h6
  mt_exact h7

/-- Helper: execute rounds `r, r + 1, ..., 3` of `stencil_worker`'s ping-pong loop (`r < 4`). -/
private theorem stencil_worker_rounds
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {paddrs : BarrierStencilAddrs}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {N_mu N_gen : AtomSep.MtIris.Namespace} {γ_bar : rt.BarrierHandle}
    {W : Nat} {i : Fin W} {bs0 : List (BitVec 8)}
    {w1c w20 w24 w28 w2c w30 w58 w60 w74 w78 w88 : BitVec 32}
    {barWaitPc : BitVec 64}
    (halignW : paddrs.stencilWorkerAddr.toNat % 4 = 0)
    (halignS : paddrs.stencilStepRangeAddr.toNat % 4 = 0)
    (hbw : addrs.barrierWaitAddr = some barWaitPc)
    (hblS : IsBlWord (paddrs.stencilWorkerAddr + 0x58#64) paddrs.stencilStepRangeAddr w58)
    (hblB : IsBlWord (paddrs.stencilWorkerAddr + 0x60#64) barWaitPc w60)
    (hWpos : 0 < W) (hlen_bound : bs0.length ≤ 65536) :
    let ws := stencilWorkerWords w1c w20 w24 w28 w2c w30 w58 w60 w74 w78 w88
    ∀ (rem r : Nat) (rb : MachineRegs) (ex : ExclRes) (stkBs : List (BitVec 8)),
      rem = 4 - r →
      r < 4 →
      rb.sp.toNat % 16 = 0 →
      stkBs.length = 32 →
      rb.x19 = paddrs.gBufAAddr →
      rb.x20 = BitVec.ofNat 64 (segStart W bs0.length i.val) →
      rb.x21 = BitVec.ofNat 64 (segEnd W bs0.length i.val) →
      rb.x22 = BitVec.ofNat 64 bs0.length →
      rb.x23 = paddrs.gBufBAddr →
      rb.x24 = paddrs.gBarAddr →
      rb.x25 = BitVec.ofNat 64 r →
      iprop(rt.RuntimeCode ∗
            rt.Barrier N_mu N_gen paddrs.gBarAddr γ_bar W
              (barP paddrs.gBufAAddr paddrs.gBufBAddr W bs0)
              (barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0) ∗
            codeWords paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
            codeWords paddrs.stencilWorkerAddr ws ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid ex ∗
            ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
            rt.BarrierTok γ_bar r i ∗
            ptsToBytes (if r % 2 == 0 then paddrs.gBufAAddr else paddrs.gBufBAddr)
              (.own (workerFrac W i)) (stencilRounds r bs0) ∗
            workerWriteSlice (if r % 2 == 0 then paddrs.gBufBAddr else paddrs.gBufAAddr)
              W bs0.length i ∗
            (∀ (rb' : MachineRegs) (stkBs' : List (BitVec 8))
              (_ : rb'.sp = rb.sp ∧ stkBs'.length = 32),
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
              rt.BarrierTok γ_bar 4 i ∗
              barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0 3 i -∗
              wpStop Program.pureMem stop tid ⊤ (paddrs.stencilWorkerAddr + 0x70#64))) ⊢
        wpStop Program.pureMem stop tid ⊤ (paddrs.stencilWorkerAddr + 0x34#64) := by
  intro ws rem
  induction rem with
  | zero => intro r _ _ _ hrem hr; omega
  | succ rem' ih =>
    intro r rb ex stkBs hrem hr hsp hstk hx19 hx20 hx21 hx22 hx23 hx24 hx25
    let pc := paddrs.stencilWorkerAddr
    have hpc_align : pc.toNat % 4 = 0 := halignW
    have hse := segEnd_le_len (len := bs0.length) hWpos i.isLt
    have hsl := segStart_le_segEnd W bs0.length i.val
    mt_start as ⟨#hRt, ⟨#hBar, ⟨#hCodeS, ⟨#hCodeW, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hStk, ⟨hTok, ⟨hSrc, ⟨hDstW, hCont⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    unfold workerWriteSlice
    mt_cases hDstW as ⟨%oldDst, ⟨%holdDstLen, hDst⟩⟩
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x34#64) (ws := ws) (idx := 13) (by bv_omega) rfl rfl (eval_tbnz_w25 pc rb))
    mt_frame; mt_intro hRegs
    have hbit0 : rb.x25.getLsbD 0 = decide (r % 2 = 1) := by
      rw [hx25]; simp [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero]
    simp only [hbit0]
    let curSrc := if r % 2 == 0 then paddrs.gBufAAddr else paddrs.gBufBAddr
    let curDst := if r % 2 == 0 then paddrs.gBufBAddr else paddrs.gBufAAddr
    have hAfterBranch :
        ∀ rb1 : MachineRegs,
          PreservesCalleeRegs rb rb1 →
          rb1.x0 = curSrc → rb1.x1 = curDst →
          rb1.x19 = paddrs.gBufAAddr →
          rb1.x20 = BitVec.ofNat 64 (segStart W bs0.length i.val) →
          rb1.x21 = BitVec.ofNat 64 (segEnd W bs0.length i.val) →
          rb1.x22 = BitVec.ofNat 64 bs0.length →
          rb1.x23 = paddrs.gBufBAddr →
          rb1.x24 = paddrs.gBarAddr →
          rb1.x25 = BitVec.ofNat 64 r →
          iprop(regsOwnAt (Extra := Extra) tid rb1 ∗ exclMonAt tid ex ∗
                ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
                rt.BarrierTok γ_bar r i ∗
                ptsToBytes curSrc (.own (workerFrac W i)) (stencilRounds r bs0) ∗
                ptsToBytes (curDst + BitVec.ofNat 64 (segStart W bs0.length i.val)) (.own 1) oldDst ∗
                (∀ (rb' : MachineRegs) (stkBs' : List (BitVec 8))
                  (_ : rb'.sp = rb.sp ∧ stkBs'.length = 32),
                  regsOwnAt tid rb' -∗ exclMonAt tid none -∗
                  ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
                  rt.BarrierTok γ_bar 4 i ∗
                  barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0 3 i -∗
                  wpStop Program.pureMem stop tid ⊤ (pc + 0x70#64)) ∗
                rt.RuntimeCode ∗
                rt.Barrier N_mu N_gen paddrs.gBarAddr γ_bar W
                  (barP paddrs.gBufAAddr paddrs.gBufBAddr W bs0)
                  (barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0) ∗
                codeWords paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
                codeWords pc ws ∗ erasedTrace) ⊢
            wpStop Program.pureMem stop tid ⊤ (pc + 0x4c#64) := by
      intro rb1 hcal1 hx0_1 hx1_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1
      mt_start as ⟨hRegs, ⟨hEx, ⟨hStk, ⟨hTok, ⟨hSrc, ⟨hDst, ⟨hCont, ⟨#hRt, ⟨#hBar, ⟨#hCodeS, ⟨#hCodeW, #hTr⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      let r1a : MachineRegs := { rb1 with x2 := BitVec.ofNat 64 (segStart W bs0.length i.val) }
      let r1b : MachineRegs := { rb1 with x2 := BitVec.ofNat 64 (segStart W bs0.length i.val), x3 := BitVec.ofNat 64 (segEnd W bs0.length i.val) }
      let r1c : MachineRegs := { rb1 with x2 := BitVec.ofNat 64 (segStart W bs0.length i.val), x3 := BitVec.ofNat 64 (segEnd W bs0.length i.val), x4 := BitVec.ofNat 64 bs0.length }
      let rbCall1 : MachineRegs := { rb1 with x2 := BitVec.ofNat 64 (segStart W bs0.length i.val), x3 := BitVec.ofNat 64 (segEnd W bs0.length i.val), x4 := BitVec.ofNat 64 bs0.length, x30 := pc + 0x58#64 + 4#64 }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x4c#64) (ws := ws) (idx := 19) (by bv_omega) rfl rfl
        (eval_flat (eval_mov64_val (rb := rb1) (rd := .x2) (rm := .x20) (vm := BitVec.ofNat 64 (segStart W bs0.length i.val)) (by decide) hx20_1) (rfl : _ = r1a)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x4c#64 + 4#64 = pc + 0x50#64 by bv_omega]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x50#64) (ws := ws) (idx := 20) (by bv_omega) rfl rfl
        (eval_flat (eval_mov64_val (rb := r1a) (rd := .x3) (rm := .x21) (vm := BitVec.ofNat 64 (segEnd W bs0.length i.val)) (by decide) hx21_1) (rfl : _ = r1b)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x50#64 + 4#64 = pc + 0x54#64 by bv_omega]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x54#64) (ws := ws) (idx := 21) (by bv_omega) rfl rfl
        (eval_flat (eval_mov64_val (rb := r1b) (rd := .x4) (rm := .x22) (vm := BitVec.ofNat 64 bs0.length) (by decide) hx22_1) (rfl : _ = r1c)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x54#64 + 4#64 = pc + 0x58#64 by bv_omega]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x58#64) (ws := ws) (idx := 22) (by bv_omega) rfl rfl
        (eval_flat (hblS r1c) (rfl : _ = rbCall1)))
      mt_frame; mt_intro hRegs
      mt_apply (stencil_step_range_spec (Extra := Extra) (dq := .own (workerFrac W i)) (rb := rbCall1) (ex := ex) halignS (stencilRounds_length r bs0)
        hlen_bound hsl hse holdDstLen
        hx0_1 hx1_1 rfl rfl rfl)
      mt_frame
      mt_intro %rb2 %ex2 %hcal2 hRegs hEx hSrc hDst
      rw [show rbCall1.x30 = pc + 0x5c#64 by change pc + 0x58#64 + 4#64 = pc + 0x5c#64; bv_omega]
      have hx24_2 : rb2.x24 = paddrs.gBarAddr := hcal2.2.2.2.2.2.1.trans hx24_1
      have hsp2 : rb2.sp = rb.sp := hcal2.2.2.2.2.2.2.2.2.2.2.2.2.trans hcal1.2.2.2.2.2.2.2.2.2.2.2.2
      let r2a : MachineRegs := { rb2 with x0 := paddrs.gBarAddr }
      let rbCall2 : MachineRegs := { rb2 with x0 := paddrs.gBarAddr, x30 := pc + 0x60#64 + 4#64 }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x5c#64) (ws := ws) (idx := 23) (by bv_omega) rfl rfl
        (eval_flat (eval_mov64_val (rb := rb2) (rd := .x0) (rm := .x24) (vm := paddrs.gBarAddr) (by decide) hx24_2) (rfl : _ = r2a)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x5c#64 + 4#64 = pc + 0x60#64 by bv_omega]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x60#64) (ws := ws) (idx := 24) (by bv_omega) rfl rfl
        (eval_flat (hblB r2a) (rfl : _ = rbCall2)))
      mt_frame; mt_intro hRegs
      mt_apply (rt.barrier_wait_spec (N_mu := N_mu) (N_gen := N_gen) (γ := γ_bar)
        (P := barP paddrs.gBufAAddr paddrs.gBufBAddr W bs0)
        (Q := barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0) (r := r) (i := i)
        (rb := rbCall2) (ex := ex2) hbw
        (show rb2.sp.toNat % 16 = 0 by rw [hsp2]; exact hsp)
        rfl
        hstk)
      mt_splitl []; · mt_exact hRt
      mt_splitl []; · mt_exact hBar
      mt_splitl []; · mt_exact hTr
      mt_splitl [hRegs]; · mt_exact hRegs
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hStk]; · rw [show rbCall2.sp - 32#64 = rb.sp - 32#64 by change rb2.sp - 32#64 = rb.sp - 32#64; rw [hsp2]]; mt_exact hStk
      mt_splitl [hTok]; · mt_exact hTok
      mt_splitl [hSrc, hDst]
      · dsimp only [barP]
        mt_splitl [hSrc]; · mt_exact hSrc
        mt_exact hDst
      mt_intro %rb3 hcal3
      mt_cases hcal3 as %hcal3
      mt_intro %stkBs' hstk'
      mt_cases hstk' as %hstk'
      mt_intro hRegs hEx hStk hTok hQ
      rw [show rbCall2.x30 = pc + 0x64#64 by change pc + 0x60#64 + 4#64 = pc + 0x64#64; bv_omega]
      have hx25_3 : rb3.x25 = BitVec.ofNat 64 r := by
        have h1 : rb3.x25 = rb2.x25 := hcal3.2.2.2.2.2.2.1
        have h2 : rb2.x25 = rb1.x25 := hcal2.2.2.2.2.2.2.1
        rw [h1, h2, hx25_1]
      have hx25_inc : rb3.x25 + 1#64 = BitVec.ofNat 64 (r + 1) := by
        rw [hx25_3, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      let r3a : MachineRegs := { rb3 with x25 := rb3.x25 + 1#64 }
      let rbNext : MachineRegs := { rb3 with x25 := rb3.x25 + 1#64, pstate := AtomSep.subPState (rb3.x25 + 1#64) 4#64 }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x64#64) (ws := ws) (idx := 25) (by bv_omega) rfl rfl
        (eval_flat (eval_add_imm64_val (rb := rb3) (rd := .x25) (rn := .x25) (imm := 1#12) (sh := false) (vn := rb3.x25) (by decide) rfl) (rfl : _ = r3a)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x64#64 + 4#64 = pc + 0x68#64 by bv_omega]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x68#64) (ws := ws) (idx := 26) (by bv_omega) rfl rfl
        (eval_flat (eval_subs_imm64_val (rb := r3a) (rd := .xzr) (rn := .x25) (imm := 4#12) (vn := rb3.x25 + 1#64) (by decide) rfl) (rfl : _ = rbNext)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x68#64 + 4#64 = pc + 0x6c#64 by bv_omega]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x6c#64) (ws := ws) (idx := 27) (by bv_omega) rfl rfl
        (eval_bne_0x34 pc rbNext))
      mt_frame; mt_intro hRegs
      have hcmp4 : ConditionHolds .NE rbNext.pstate = decide (rem' ≠ 0) := by
        change ConditionHolds .NE (AtomSep.subPState (rb3.x25 + 1#64) 4#64) = decide (rem' ≠ 0)
        rw [AtomSep.conditionHolds_NE_subPState, hx25_inc]
        by_cases h0 : rem' = 0
        · have hr3 : r + 1 = 4 := by omega
          simp [h0, hr3]
        · have hlt4 : r + 1 < 4 := by omega
          have hne : BitVec.ofNat 64 (r + 1) ≠ 4#64 := by
            intro h
            have h2 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at h2; omega
          simp [h0, hne]
      rw [hcmp4]
      by_cases h0 : rem' = 0
      · have hr3 : r = 3 := by omega
        subst hr3
        simp only [show (decide (rem' ≠ 0) = true) = False by simp [h0], ↓reduceIte]
        have hsp3 : rb3.sp = rb.sp := hcal3.2.2.2.2.2.2.2.2.2.2.2.2.trans hsp2
        have hp : rbNext.sp = rb.sp ∧ stkBs'.length = 32 := ⟨hsp3, hstk'⟩
        have hstk_rw : rbCall2.sp - 32#64 = rb.sp - 32#64 := by change rb2.sp - 32#64 = rb.sp - 32#64; rw [hsp2]
        mt_apply (ipm_ptsToBytes_rw (dq := .own 1) (bs1 := stkBs') hstk_rw rfl); mt_splitl [hStk]; · mt_exact hStk
        mt_intro hStk
        mt_specialize hCont with %rbNext %stkBs' %hp hRegs hEx hStk
        mt_apply hCont
        mt_splitl [hTok]; · mt_exact hTok
        mt_exact hQ
      · simp only [show (decide (rem' ≠ 0) = true) = True by simp [h0], ↓reduceIte]
        have hpar : ((r + 1) % 2 == 0) = !(r % 2 == 0) := by
          have : r % 2 = 0 ∨ r % 2 = 1 := by omega
          rcases this with h | h <;> simp [Nat.add_mod, h]
        have hnextSrc : (if (r + 1) % 2 == 0 then paddrs.gBufAAddr else paddrs.gBufBAddr) =
            (if r % 2 == 0 then paddrs.gBufBAddr else paddrs.gBufAAddr) := by
          rw [hpar]; cases (r % 2 == 0) <;> rfl
        have hnextDst : (if (r + 1) % 2 == 0 then paddrs.gBufBAddr else paddrs.gBufAAddr) =
            (if r % 2 == 0 then paddrs.gBufAAddr else paddrs.gBufBAddr) := by
          rw [hpar]; cases (r % 2 == 0) <;> rfl
        have hsp3 : rb3.sp = rb.sp := hcal3.2.2.2.2.2.2.2.2.2.2.2.2.trans hsp2
        have hstk_rw : rbCall2.sp - 32#64 = rbNext.sp - 32#64 := by change rb2.sp - 32#64 = rb3.sp - 32#64; rw [hsp2, hsp3]
        have hih := ih (r + 1) rbNext none stkBs' (by omega) (by omega)
          (show rb3.sp.toNat % 16 = 0 by rw [hsp3]; exact hsp) hstk'
          (hcal3.1.trans (hcal2.1.trans hx19_1))
          (hcal3.2.1.trans (hcal2.2.1.trans hx20_1))
          (hcal3.2.2.1.trans (hcal2.2.2.1.trans hx21_1))
          (hcal3.2.2.2.1.trans (hcal2.2.2.2.1.trans hx22_1))
          (hcal3.2.2.2.2.1.trans (hcal2.2.2.2.2.1.trans hx23_1))
          (hcal3.2.2.2.2.2.1.trans hx24_2)
          hx25_inc
        mt_apply hih
        mt_splitl []; · mt_exact hRt
        mt_splitl []; · mt_exact hBar
        mt_splitl []; · mt_exact hCodeS
        mt_splitl []; · mt_exact hCodeW
        mt_splitl []; · mt_exact hTr
        mt_splitl [hRegs]; · mt_exact hRegs
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hStk]; · rw [← hstk_rw]; mt_exact hStk
        mt_splitl [hTok]; · mt_exact hTok
        mt_apply (ipm_elim_entails (show barQ (Extra := Extra) paddrs.gBufAAddr paddrs.gBufBAddr W bs0 r i ⊢
          iprop(ptsToBytes (if r % 2 == 0 then paddrs.gBufBAddr else paddrs.gBufAAddr) (.own (workerFrac W i)) (stencilRounds (r + 1) bs0) ∗
                workerWriteSlice (if r % 2 == 0 then paddrs.gBufAAddr else paddrs.gBufBAddr) W bs0.length i) from .rfl))
        mt_splitl [hQ]; · mt_exact hQ
        mt_intro ⟨hSrc', hDst'⟩
        mt_splitl [hSrc']; · rw [hnextSrc]; mt_exact hSrc'
        mt_splitl [hDst']; · rw [hnextDst]; mt_exact hDst'
        mt_intro %rb4 %stkBs4 %hp4_in hRegs4 hEx4 hStk4 hOut4
        have hsp4' : rb4.sp = rb.sp := hp4_in.1.trans hsp3
        have hstk4_rw : rbNext.sp - 32#64 = rb.sp - 32#64 := by change rb3.sp - 32#64 = rb.sp - 32#64; rw [hsp3]
        mt_apply (ipm_ptsToBytes_rw (dq := .own 1) (bs1 := stkBs4) hstk4_rw rfl); mt_splitl [hStk4]; · mt_exact hStk4
        mt_intro hStk4
        have hp4 : rb4.sp = rb.sp ∧ stkBs4.length = 32 := ⟨hsp4', hp4_in.2⟩
        mt_specialize hCont with %rb4 %stkBs4 %hp4 hRegs4 hEx4 hStk4 hOut4
        mt_exact hCont
    by_cases heven : r % 2 = 1
    · simp only [heven, _root_.decide_true, ↓reduceIte]
      let rbOdd0 : MachineRegs := { rb with x0 := paddrs.gBufBAddr }
      let rbOdd1 : MachineRegs := { rb with x0 := paddrs.gBufBAddr, x1 := paddrs.gBufAAddr }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x44#64) (ws := ws) (idx := 17) (by bv_omega) rfl rfl
        (eval_flat (eval_mov64_val (rb := rb) (rd := .x0) (rm := .x23) (vm := paddrs.gBufBAddr) (by decide) hx23) (rfl : _ = rbOdd0)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x44#64 + 4#64 = pc + 0x48#64 by bv_omega]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x48#64) (ws := ws) (idx := 18) (by bv_omega) rfl rfl
        (eval_flat (eval_mov64_val (rb := rbOdd0) (rd := .x1) (rm := .x19) (vm := paddrs.gBufAAddr) (by decide) hx19) (rfl : _ = rbOdd1)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x48#64 + 4#64 = pc + 0x4c#64 by bv_omega]
      have hcurSrc : curSrc = paddrs.gBufBAddr := by simp [curSrc, heven]
      have hcurDst : curDst = paddrs.gBufAAddr := by simp [curDst, heven]
      mt_apply (hAfterBranch rbOdd1
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        hcurSrc.symm hcurDst.symm
        hx19 hx20 hx21 hx22 hx23 hx24 hx25)
      mt_frame
      mt_splitl [hSrc]; · rw [hcurSrc]; mt_exact hSrc
      rw [hcurDst]; mt_exact hDst
    · have heven0 : r % 2 = 0 := by omega
      simp only [heven, decide_false, Bool.false_eq_true, ↓reduceIte]
      let rbEv0 : MachineRegs := { rb with x0 := paddrs.gBufAAddr }
      let rbEv1 : MachineRegs := { rb with x0 := paddrs.gBufAAddr, x1 := paddrs.gBufBAddr }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x38#64) (ws := ws) (idx := 14) (by bv_omega) rfl rfl
        (eval_flat (eval_mov64_val (rb := rb) (rd := .x0) (rm := .x19) (vm := paddrs.gBufAAddr) (by decide) hx19) (rfl : _ = rbEv0)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x38#64 + 4#64 = pc + 0x3c#64 by bv_omega]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x3c#64) (ws := ws) (idx := 15) (by bv_omega) rfl rfl
        (eval_flat (eval_mov64_val (rb := rbEv0) (rd := .x1) (rm := .x23) (vm := paddrs.gBufBAddr) (by decide) hx23) (rfl : _ = rbEv1)))
      mt_frame; mt_intro hRegs
      rw [show pc + 0x3c#64 + 4#64 = pc + 0x40#64 by bv_omega]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x40#64) (ws := ws) (idx := 16) (by bv_omega) rfl rfl
        (eval_b_0x4c pc rbEv1))
      mt_frame; mt_intro hRegs
      have hcurSrc : curSrc = paddrs.gBufAAddr := by simp [curSrc, heven0]
      have hcurDst : curDst = paddrs.gBufBAddr := by simp [curDst, heven0]
      mt_apply (hAfterBranch rbEv1
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        hcurSrc.symm hcurDst.symm
        hx19 hx20 hx21 hx22 hx23 hx24 hx25)
      mt_frame

/-- Complete parametric specification for `stencil_worker(raw)` over an abstract
    `rt : MiniThreadRTIface Extra addrs`. Executes 4 barrier-synchronized stencil rounds and
    tail-calls `mt_wg_done(&g_wg)` transferring worker `i`'s share of the final `g_buf_a`
    (`stencilRounds 4 bs0`) to the WaitGroup. -/
public theorem stencil_worker_spec
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {paddrs : BarrierStencilAddrs}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {N_mu N_gen N_wg : AtomSep.MtIris.Namespace} {γ_bar : rt.BarrierHandle} {γ_wg : rt.WgHandle}
    {W : Nat} {i : Fin W} {bs0 : List (BitVec 8)} {argAddr : BitVec 64}
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {ex : ExclRes}
    (halignS : paddrs.stencilStepRangeAddr.toNat % 4 = 0)
    (hWpos : 0 < W) (hlen_bound : bs0.length ≤ 65536)
    (hx0 : rb.x0 = argAddr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hstk : stkBs.length = 96) :
    let Q_wg : Fin W → MtIPropFor Extra :=
      fun j => ptsToBytes paddrs.gBufAAddr (.own (workerFrac W j)) (stencilRounds 4 bs0)
    iprop(rt.RuntimeCode ∗
          rt.Barrier N_mu N_gen paddrs.gBarAddr γ_bar W
            (barP paddrs.gBufAAddr paddrs.gBufBAddr W bs0)
            (barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0) ∗
          rt.WaitGroup N_wg paddrs.gWgAddr γ_wg W Q_wg ∗
          codeWords paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
          stencilWorkerCode paddrs addrs ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid ex ∗
          ptsToBytes (rb.sp - 96#64) (.own 1) stkBs ∗
          ptsTo64 argAddr (.own 1) (BitVec.ofNat 64 (segStart W bs0.length i.val)) ∗
          ptsTo64 (argAddr + 8#64) (.own 1) (BitVec.ofNat 64 (segEnd W bs0.length i.val)) ∗
          ptsTo64 (argAddr + 16#64) (.own 1) (BitVec.ofNat 64 bs0.length) ∗
          rt.BarrierTok γ_bar 0 i ∗
          ptsToBytes paddrs.gBufAAddr (.own (workerFrac W i)) bs0 ∗
          workerWriteSlice paddrs.gBufBAddr W bs0.length i ∗
          rt.WgWorkerTok γ_wg i.val ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗
            wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ paddrs.stencilWorkerAddr := by
  intro Q_wg
  let pc := paddrs.stencilWorkerAddr
  mt_start as ⟨#hRt, ⟨#hBar, ⟨#hWg, ⟨#hCodeS, ⟨#hCodeW0, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hStkAll, ⟨hArg0, ⟨hArg1, ⟨hArg2, ⟨hTok, ⟨hBufA, ⟨hBufB, ⟨hWgTok, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  unfold stencilWorkerCode at *
  mt_cases hCodeW0 as ⟨%w1c, ⟨%w20, ⟨%w24, ⟨%w28, ⟨%w2c, ⟨%w30, ⟨%w58, ⟨%w60, ⟨%w74, ⟨%w78, ⟨%w88, ⟨%barWaitPc, ⟨%wgDonePc, ⟨%hmeta, hCodeW⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨halignW, hbw, hwgd, hpairA, hpairB, hpairBar, hblS, hblB, hpairWg, hbWg⟩ := hmeta
  have hpc_align : pc.toNat % 4 = 0 := halignW
  have hsplitStk := ptsToBytes_split_at (Extra := Extra) (rb.sp - 96#64) (.own 1) stkBs 32 (by omega) (by omega)
  have hstk32Len : (stkBs.take 32).length = 32 := by simp [hstk]
  have hstk64Len : (stkBs.drop 32).length = 64 := by simp [hstk]
  have hsp64 : rb.sp - 96#64 + BitVec.ofNat 64 32 = rb.sp - 64#64 := by bv_omega
  mt_apply (ipm_elim_entails (show ptsToBytes (Extra := Extra) (rb.sp - 96#64) (.own 1) stkBs ⊢
      iprop(ptsToBytes (rb.sp - 96#64) (.own 1) (stkBs.take 32) ∗
            ptsToBytes (rb.sp - 64#64) (.own 1) (stkBs.drop 32)) by rw [hsplitStk, hsp64]))
  mt_splitl [hStkAll]; · mt_exact hStkAll
  mt_intro ⟨hStk32, hStk64⟩
  mt_apply (ipm_elim_entails (split_stack_64_to_8words (Extra := Extra) (rb.sp - 64#64) (stkBs.drop 32) hstk64Len))
  mt_splitl [hStk64]; · mt_exact hStk64
  mt_intro ⟨%v0, ⟨%v1, ⟨%v2, ⟨%v3, ⟨%v4, ⟨%v5, ⟨%v6, ⟨%v7, ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, hS7⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let sp' := rb.sp - 64#64
  have hsp'_align : sp'.toNat % 16 = 0 := by
    have : sp' = rb.sp - 64#64 := rfl; bv_omega
  let ws := stencilWorkerWords w1c w20 w24 w28 w2c w30 w58 w60 w74 w78 w88
  -- Prologue +0x00..+0x30 (strictly depth-1 flat `{ rb with ... }` records!)
  let rb1 : MachineRegs := { rb with sp := sp' }
  let rb2a : MachineRegs := { rb with x22 := BitVec.ofNat 64 bs0.length, sp := sp' }
  let rb2 : MachineRegs := { rb with x22 := BitVec.ofNat 64 bs0.length, x25 := 0#64, sp := sp' }
  let rb3 : MachineRegs := { rb with x20 := BitVec.ofNat 64 (segStart W bs0.length i.val), x21 := BitVec.ofNat 64 (segEnd W bs0.length i.val), x22 := BitVec.ofNat 64 bs0.length, x25 := 0#64, sp := sp' }
  let rb4a : MachineRegs := { rb with x19 := paddrs.gBufAAddr, x20 := BitVec.ofNat 64 (segStart W bs0.length i.val), x21 := BitVec.ofNat 64 (segEnd W bs0.length i.val), x22 := BitVec.ofNat 64 bs0.length, x25 := 0#64, sp := sp' }
  let rb4b : MachineRegs := { rb with x19 := paddrs.gBufAAddr, x20 := BitVec.ofNat 64 (segStart W bs0.length i.val), x21 := BitVec.ofNat 64 (segEnd W bs0.length i.val), x22 := BitVec.ofNat 64 bs0.length, x23 := paddrs.gBufBAddr, x25 := 0#64, sp := sp' }
  let rbLoop : MachineRegs := { rb with x19 := paddrs.gBufAAddr, x20 := BitVec.ofNat 64 (segStart W bs0.length i.val), x21 := BitVec.ofNat 64 (segEnd W bs0.length i.val), x22 := BitVec.ofNat 64 bs0.length, x23 := paddrs.gBufBAddr, x24 := paddrs.gBarAddr, x25 := 0#64, sp := sp' }
  mt_apply (wpStop_step_stp64_preIdx_at (basePc := pc) (pc := pc) (ea := sp') (ws := ws) (cidx := 0) hpc_align rfl (by bv_omega)
    (rn := .sp) (rt1 := .x30) (rt2 := .x25) (off := -64#64) (old1 := v0) (old2 := v1) (rb := rb) (ex := ex) (by decide) (fun _ => hsp)
    (by simp [MachineRegs.readReg64, sp']; bv_omega))
  mt_frame; mt_intro hRegs hEx hS0 hS1
  mt_apply (ipm_regs_rw tid (show rb.writeReg64 .sp sp' = rb1 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_stp64_offset_at (basePc := pc) (pc := pc + 4#64) (ea := sp' + 32#64) (ws := ws) (cidx := 1) (by bv_omega) rfl rfl
    (rn := .sp) (rt1 := .x22) (rt2 := .x21) (off := 32#64) (old1 := v4) (old2 := v5) (rb := rb1) (ex := none) (by decide)
    (fun _ => hsp'_align) rfl)
  rw [show sp' + 32#64 + 8#64 = sp' + 40#64 by bv_omega, show pc + 4#64 + 4#64 = pc + 8#64 by bv_omega]
  mt_frame; mt_intro hRegs hEx hS4 hS5
  mt_apply (wpStop_step_ldr64_at (basePc := pc) (pc := pc + 8#64) (ea := argAddr + 16#64) (ws := ws) (cidx := 2) (by bv_omega) rfl rfl
    (rn := .x0) (rt := .x22) (off := 16#64) (dq := .own 1) (v := BitVec.ofNat 64 bs0.length) (rb := rb1) (by decide) (by decide)
    (show rb.x0 + 16#64 = argAddr + 16#64 by rw [hx0]))
  rw [show pc + 8#64 + 4#64 = pc + 0xc#64 by bv_omega]
  mt_frame; mt_intro hRegs hArg2
  mt_apply (ipm_regs_rw tid (show rb1.writeReg64 .x22 (BitVec.ofNat 64 bs0.length) = rb2a from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xc#64) (ws := ws) (idx := 3) (by bv_omega) rfl rfl
    (eval_flat (eval_mov64_val (rb := rb2a) (rd := .x25) (rm := .xzr) (vm := 0#64) (by decide) rfl) (rfl : _ = rb2)))
  mt_frame; mt_intro hRegs
  rw [show pc + 0xc#64 + 4#64 = pc + 0x10#64 by bv_omega]
  mt_apply (wpStop_step_stp64_offset_at (basePc := pc) (pc := pc + 0x10#64) (ea := sp' + 48#64) (ws := ws) (cidx := 4) (by bv_omega) rfl rfl
    (rn := .sp) (rt1 := .x20) (rt2 := .x19) (off := 48#64) (old1 := v6) (old2 := v7) (rb := rb2) (ex := none) (by decide)
    (fun _ => hsp'_align) rfl)
  rw [show sp' + 48#64 + 8#64 = sp' + 56#64 by bv_omega, show pc + 0x10#64 + 4#64 = pc + 0x14#64 by bv_omega]
  mt_frame; mt_intro hRegs hEx hS6 hS7
  mt_apply (wpStop_step_ldp64_offset_at (basePc := pc) (pc := pc + 0x14#64) (ea := argAddr) (ws := ws) (cidx := 5) (by bv_omega) rfl rfl
    (rn := .x0) (rt1 := .x20) (rt2 := .x21) (off := 0#64) (dq := .own 1)
    (v1 := BitVec.ofNat 64 (segStart W bs0.length i.val))
    (v2 := BitVec.ofNat 64 (segEnd W bs0.length i.val)) (rb := rb2) (by decide) (fun h => by cases h)
    (show rb.x0 + 0#64 = argAddr by rw [BitVec.add_zero, hx0]))
  rw [show pc + 0x14#64 + 4#64 = pc + 0x18#64 by bv_omega]
  mt_frame; mt_intro hRegs hArg0 hArg1
  mt_apply (ipm_regs_rw tid (show (rb2.writeReg64 .x20 (BitVec.ofNat 64 (segStart W bs0.length i.val))).writeReg64 .x21 (BitVec.ofNat 64 (segEnd W bs0.length i.val)) = rb3 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_stp64_offset_at (basePc := pc) (pc := pc + 0x18#64) (ea := sp' + 16#64) (ws := ws) (cidx := 6) (by bv_omega) rfl rfl
    (rn := .sp) (rt1 := .x24) (rt2 := .x23) (off := 16#64) (old1 := v2) (old2 := v3) (rb := rb3) (ex := none) (by decide)
    (fun _ => hsp'_align) rfl)
  rw [show sp' + 16#64 + 8#64 = sp' + 24#64 by bv_omega, show pc + 0x18#64 + 4#64 = pc + 0x1c#64 by bv_omega]
  mt_frame; mt_intro hRegs hEx hS2 hS3
  mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x1c#64) (ws := ws) (idx := 7) (rb := rb3) (by bv_omega) rfl rfl rfl hpairA)
  mt_frame; mt_intro hRegs
  mt_apply (ipm_regs_rw tid (show rb3.writeReg64 .x19 paddrs.gBufAAddr = rb4a from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  rw [show pc + 0x1c#64 + 8#64 = pc + 0x24#64 by bv_omega]
  mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x24#64) (ws := ws) (idx := 9) (rb := rb4a) (by bv_omega) rfl rfl rfl hpairB)
  mt_frame; mt_intro hRegs
  mt_apply (ipm_regs_rw tid (show rb4a.writeReg64 .x23 paddrs.gBufBAddr = rb4b from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  rw [show pc + 0x24#64 + 8#64 = pc + 0x2c#64 by bv_omega]
  mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x2c#64) (ws := ws) (idx := 11) (rb := rb4b) (by bv_omega) rfl rfl rfl hpairBar)
  mt_frame; mt_intro hRegs
  mt_apply (ipm_regs_rw tid (show rb4b.writeReg64 .x24 paddrs.gBarAddr = rbLoop from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  rw [show pc + 0x2c#64 + 8#64 = pc + 0x34#64 by bv_omega]
  -- 4-round ping-pong stencil loop
  have hrounds := stencil_worker_rounds (Extra := Extra) rt (paddrs := paddrs) (stop := stop)
    (tid := tid) (N_mu := N_mu) (N_gen := N_gen) (γ_bar := γ_bar) (W := W) (i := i) (bs0 := bs0)
    (w1c := w1c) (w20 := w20) (w24 := w24) (w28 := w28) (w2c := w2c) (w30 := w30)
    (w74 := w74) (w78 := w78) (w88 := w88)
    halignW halignS hbw hblS hblB hWpos hlen_bound
    4 0 rbLoop none (stkBs.take 32) rfl (by decide)
    hsp'_align hstk32Len rfl rfl rfl rfl rfl rfl rfl
  mt_apply hrounds
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hBar
  mt_splitl []; · mt_exact hCodeS
  mt_splitl []; · mt_exact hCodeW
  mt_splitl []; · mt_exact hTr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk32]
  · rw [show rbLoop.sp - 32#64 = rb.sp - 96#64 by change rb.sp - 64#64 - 32#64 = rb.sp - 96#64; bv_omega]
    mt_exact hStk32
  mt_splitl [hTok]; · mt_exact hTok
  mt_splitl [hBufA]; · simp only [show (0 : Nat) % 2 == 0 from rfl, ↓reduceIte, stencilRounds]; mt_exact hBufA
  mt_splitl [hBufB]; · simp only [show (0 : Nat) % 2 == 0 from rfl, ↓reduceIte]; mt_exact hBufB
  mt_intro %rb4 %stkBs4 %hp4_in hRegs hEx hStk32 hOut
  have hsp4_eq : rb4.sp = sp' := hp4_in.1
  have hsp4_align : rb4.sp.toNat % 16 = 0 := hsp4_eq ▸ hsp'_align
  -- Epilogue +0x70..+0x88 (depth-1 flat records over `rb4`)
  let rb5 : MachineRegs := { rb4 with x19 := rb.x19, x20 := rb.x20 }
  let rb6 : MachineRegs := { rb4 with x0 := paddrs.gWgAddr, x19 := rb.x19, x20 := rb.x20 }
  let rb7 : MachineRegs := { rb4 with x0 := paddrs.gWgAddr, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22 }
  let rb8 : MachineRegs := { rb4 with x0 := paddrs.gWgAddr, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24 }
  let rbTail : MachineRegs := { rb4 with x0 := paddrs.gWgAddr, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x30 := rb.x30, sp := sp' + 64#64 }
  mt_apply (wpStop_step_ldp64_offset_at (basePc := pc) (pc := pc + 0x70#64) (ea := sp' + 48#64) (ws := ws) (cidx := 28) (by bv_omega) rfl rfl
    (rn := .sp) (rt1 := .x20) (rt2 := .x19) (off := 48#64) (dq := .own 1) (v1 := rb.x20) (v2 := rb.x19) (rb := rb4) (by decide) (fun _ => hsp4_align)
    (show rb4.sp + 48#64 = sp' + 48#64 by rw [hsp4_eq]))
  rw [show sp' + 48#64 + 8#64 = sp' + 56#64 by bv_omega, show pc + 0x70#64 + 4#64 = pc + 0x74#64 by bv_omega]
  mt_frame; mt_intro hRegs hS6 hS7
  mt_apply (ipm_regs_rw tid (show (rb4.writeReg64 .x20 rb.x20).writeReg64 .x19 rb.x19 = rb5 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x74#64) (ws := ws) (idx := 29) (rb := rb5) (by bv_omega) rfl rfl rfl hpairWg)
  mt_frame; mt_intro hRegs
  mt_apply (ipm_regs_rw tid (show rb5.writeReg64 .x0 paddrs.gWgAddr = rb6 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  rw [show pc + 0x74#64 + 8#64 = pc + 0x7c#64 by bv_omega]
  mt_apply (wpStop_step_ldp64_offset_at (basePc := pc) (pc := pc + 0x7c#64) (ea := sp' + 32#64) (ws := ws) (cidx := 31) (by bv_omega) rfl rfl
    (rn := .sp) (rt1 := .x22) (rt2 := .x21) (off := 32#64) (dq := .own 1) (v1 := rb.x22) (v2 := rb.x21) (rb := rb6) (by decide)
    (fun _ => hsp4_align)
    (show rb4.sp + 32#64 = sp' + 32#64 by rw [hsp4_eq]))
  rw [show sp' + 32#64 + 8#64 = sp' + 40#64 by bv_omega, show pc + 0x7c#64 + 4#64 = pc + 0x80#64 by bv_omega]
  mt_frame; mt_intro hRegs hS4 hS5
  mt_apply (ipm_regs_rw tid (show (rb6.writeReg64 .x22 rb.x22).writeReg64 .x21 rb.x21 = rb7 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_ldp64_offset_at (basePc := pc) (pc := pc + 0x80#64) (ea := sp' + 16#64) (ws := ws) (cidx := 32) (by bv_omega) rfl rfl
    (rn := .sp) (rt1 := .x24) (rt2 := .x23) (off := 16#64) (dq := .own 1) (v1 := rb.x24) (v2 := rb.x23) (rb := rb7) (by decide)
    (fun _ => hsp4_align)
    (show rb4.sp + 16#64 = sp' + 16#64 by rw [hsp4_eq]))
  rw [show sp' + 16#64 + 8#64 = sp' + 24#64 by bv_omega, show pc + 0x80#64 + 4#64 = pc + 0x84#64 by bv_omega]
  mt_frame; mt_intro hRegs hS2 hS3
  mt_apply (ipm_regs_rw tid (show (rb7.writeReg64 .x24 rb.x24).writeReg64 .x23 rb.x23 = rb8 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_ldp64_postIdx_at (basePc := pc) (pc := pc + 0x84#64) (ea := sp') (ws := ws) (cidx := 33) (by bv_omega) rfl rfl
    (rn := .sp) (rt1 := .x30) (rt2 := .x25) (off := 64#64) (dq := .own 1) (v1 := rb.x30) (v2 := rb.x25) (rb := rb8) (by decide)
    (fun _ => hsp4_align) hsp4_eq)
  rw [show pc + 0x84#64 + 4#64 = pc + 0x88#64 by bv_omega]
  mt_frame; mt_intro hRegs hS0 hS1
  mt_apply (ipm_regs_rw tid (show ((rb8.writeReg64 .sp (sp' + 64#64)).writeReg64 .x30 rb.x30).writeReg64 .x25 rb.x25 = rbTail from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x88#64) (ws := ws) (idx := 34) (by bv_omega) rfl rfl (hbWg rbTail))
  mt_frame; mt_intro hRegs
  -- Tail-call `rt.wg_done_spec`!
  mt_cases hOut as ⟨_, hQ3⟩
  mt_apply (ipm_elim_entails (show barQ (Extra := Extra) paddrs.gBufAAddr paddrs.gBufBAddr W bs0 3 i ⊢
    iprop(ptsToBytes paddrs.gBufAAddr (.own (workerFrac W i)) (stencilRounds 4 bs0) ∗
          workerWriteSlice paddrs.gBufBAddr W bs0.length i) from .rfl))
  mt_splitl [hQ3]; · mt_exact hQ3
  mt_intro ⟨hFinalA, _⟩
  mt_apply (rt.wg_done_spec (N := N_wg) (γ := γ_wg) (M := W) (Q := Q_wg) (i := i)
    (rb := rbTail) (r := none) hwgd CoPset.subseteq_top rfl)
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hWg
  mt_splitl []; · mt_exact hTr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hWgTok]; · mt_exact hWgTok
  mt_splitl [hFinalA]
  · unfold Q_wg; mt_exact hFinalA
  mt_intro %rbFinal %exFinal hRegsFinal _
  rw [show rbTail.x30 = rb.x30 from rfl]
  mt_specialize hRet with %rbFinal
  mt_apply hRet
  mt_splitl [hRegsFinal]; · mt_exact hRegsFinal
  mt_exact hTr

end StencilWorker

end CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencil
