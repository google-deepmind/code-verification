/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueMemSteps
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueDefs
import ProofLib.Arm64.Concurrent.Lib.Ipm

/-!
# Verified Specification of `summarize_bytes` & Shared `wpStop` Stepping Helpers

Parametric over any `Extra` and independent of `Runtime.Impl`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure

/-! ## 1. Shared Modality-in-`wpStop` & Byte-List Helpers -/

public theorem wpStop_fupd_cut {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {A B : MtIPropFor Extra}
    (h : A ⊢ |={E, E}=> B) :
    iprop(A ∗ (B -∗ wpStop prog stop tid E pc)) ⊢ wpStop prog stop tid E pc := by
  refine Entails.trans ?_ wpStop_fupd
  refine (sep_mono h .rfl).trans (fupd_sep_frame_r.trans (AtomSep.MtIris.fupd_mono ?_))
  exact BI.sep_symm.trans (BI.wand_elim .rfl)

public theorem wpStop_bupd_cut {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {A B : MtIPropFor Extra}
    (h : A ⊢ |==> B) :
    iprop(A ∗ (B -∗ wpStop prog stop tid E pc)) ⊢ wpStop prog stop tid E pc :=
  wpStop_fupd_cut (h.trans bupd_fupd)

public theorem pure_cut {Extra : Nat → Iris.GFunctor} {P : Prop} {Q : MtIPropFor Extra} (h : P) :
    iprop(⌜P⌝ -∗ Q) ⊢ Q := by
  refine BI.emp_sep.mpr.trans (entails_cut (A := iprop(emp)) (B := iprop(⌜P⌝)) ?_)
  mt_start; mt_pure; exact h

public theorem ptsToBytes_cons_inv {Extra : Nat → Iris.GFunctor} {addr : BitVec 64} {dq : DFrac}
    {b : BitVec 8} {bs : List (BitVec 8)} (hlen : bs.length + 1 ≤ 2 ^ 64) :
    iprop(ptsTo8 (Extra := Extra) addr dq b ∗ ptsToBytes (addr + 1#64) dq bs) ⊢
      ptsToBytes addr dq (b :: bs) := by
  have h1 : b :: bs = [b] ++ bs := rfl
  rw [h1, ptsToBytes_append addr dq [b] bs (by simp; omega)]
  refine sep_mono ?_ (by simp)
  rw [ptsToBytes_eq, ptsTo8_eq]

public theorem sumBytes_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    sumBytes (b :: bs) = b.zeroExtend 64 + sumBytes bs := by
  have h := sumBytes_append [b] bs
  have h1 : sumBytes [b] = b.zeroExtend 64 := by simp [sumBytes]
  simpa [h1] using h

public theorem xorBytes_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    xorBytes (b :: bs) = b.zeroExtend 64 ^^^ xorBytes bs := by
  have h := xorBytes_append [b] bs
  have h1 : xorBytes [b] = b.zeroExtend 64 := by simp [xorBytes]
  simpa [h1] using h

/-! ## 2. `summarize_bytes` (`0x1010370`, 14 insns) -/

private theorem swWord {Extra : Nat → Iris.GFunctor} (i : Nat) {w : BitVec 32} {pc : BitVec 64}
    (hget : summarizeBytesWords[i]? = some w)
    (haddr : pc = summarizeBytesPc + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ⊢ codeWord pc w :=
  codeWords_lookup (pc := summarizeBytesPc) (ws := summarizeBytesWords) i hget haddr

private theorem eval_cbz_x1_zero (rb : MachineRegs) (h : rb.x1 = 0#64) :
    evalPureWord? 0x1010370#64 0xb4000121#32 rb = some (0x1010394#64, rb) := by
  have hdec : Arm64.decode 0xb4000121#32 = some (.cbz .W64 false .x1 0x24#64) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]
  change some (if (rb.x1 == 0#64) = true then 0x1010370#64 + 0x24#64 else 0x1010370#64 + 4#64, rb) = _
  rw [h]; rfl

private theorem eval_cbz_x1_nz (rb : MachineRegs) (h : rb.x1 ≠ 0#64) :
    evalPureWord? 0x1010370#64 0xb4000121#32 rb = some (0x1010374#64, rb) := by
  have hdec : Arm64.decode 0xb4000121#32 = some (.cbz .W64 false .x1 0x24#64) := by decide
  have hne : (rb.x1 == 0#64) = false := beq_eq_false_iff_ne.mpr h
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]
  change some (if (rb.x1 == 0#64) = true then 0x1010370#64 + 0x24#64 else 0x1010370#64 + 4#64, rb) = _
  rw [hne]; rfl

private theorem eval_mov_x9_xzr (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03e9#32 rb = some (pc + 4#64, { rb with x9 := 0#64 }) := by
  have hdec : Arm64.decode 0xaa1f03e9#32 = some (.logicalShift .W64 .ORR .x9 .xzr .xzr .LSL 0) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte]
  change some (pc + 4#64, { rb with x9 := 0#64 ||| (0#64 <<< 0) }) = _
  rfl

private theorem eval_mov_x8_xzr (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03e8#32 rb = some (pc + 4#64, { rb with x8 := 0#64 }) := by
  have hdec : Arm64.decode 0xaa1f03e8#32 = some (.logicalShift .W64 .ORR .x8 .xzr .xzr .LSL 0) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ↓reduceIte]
  change some (pc + 4#64, { rb with x8 := 0#64 ||| (0#64 <<< 0) }) = _
  rfl

private theorem eval_subs_x1_1 (rb : MachineRegs) :
    evalPureWord? 0x1010380#64 0xf1000421#32 rb =
      some (0x1010384#64, { rb with x1 := rb.x1 - 1#64, pstate := subPState rb.x1 1#64 }) := by
  have hdec : Arm64.decode 0xf1000421#32 = some (.addSubImm .W64 .SUBS .x1 .x1 1#12 false) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]
  rfl

private theorem eval_add_x9_x10 (rb : MachineRegs) :
    evalPureWord? 0x1010384#64 0x8b0a0129#32 rb =
      some (0x1010388#64, { rb with x9 := rb.x9 + rb.x10 }) := by
  have hdec : Arm64.decode 0x8b0a0129#32 = some (.addSubShift .W64 .ADD .x9 .x9 .x10 .LSL 0) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]
  change some (0x1010388#64, { rb with x9 := rb.x9 + (rb.x10 <<< 0) }) = _
  simp only [BitVec.shiftLeft_zero]

private theorem eval_eor_x8_x10 (rb : MachineRegs) :
    evalPureWord? 0x1010388#64 0xca0a0108#32 rb =
      some (0x101038c#64, { rb with x8 := rb.x8 ^^^ rb.x10 }) := by
  have hdec : Arm64.decode 0xca0a0108#32 = some (.logicalShift .W64 .EOR .x8 .x8 .x10 .LSL 0) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]
  change some (0x101038c#64, { rb with x8 := rb.x8 ^^^ (rb.x10 <<< 0) }) = _
  simp only [BitVec.shiftLeft_zero]

private theorem eval_bne_loop_z (rb : MachineRegs) (hz : rb.pstate.z = true) :
    evalPureWord? 0x101038c#64 0x54ffff81#32 rb = some (0x1010390#64, rb) := by
  have hdec : Arm64.decode 0x54ffff81#32 = some (.bCond .NE (-16#64)) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ConditionHolds, hz,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem eval_bne_loop_nz (rb : MachineRegs) (hz : rb.pstate.z = false) :
    evalPureWord? 0x101038c#64 0x54ffff81#32 rb = some (0x101037c#64, rb) := by
  have hdec : Arm64.decode 0x54ffff81#32 = some (.bCond .NE (-16#64)) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, ConditionHolds, hz,
    Bool.not_false, ↓reduceIte]
  rfl

private theorem eval_b_epilogue (rb : MachineRegs) :
    evalPureWord? 0x1010390#64 0x14000003#32 rb = some (0x101039c#64, rb) := by
  have hdec : Arm64.decode 0x14000003#32 = some (.b 12#64) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]
  rfl

private theorem eval_ret_sum (rb : MachineRegs) :
    evalPureWord? 0x10103a4#64 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  have hdec : Arm64.decode 0xd65f03c0#32 = some (.ret .x30) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]
  rfl

private theorem summarize_bytes_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {outSum outXor oldSum oldXor sVal xVal : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (hx2 : rb.x2 = outSum) (hx3 : rb.x3 = outXor) (hx9 : rb.x9 = sVal) (hx8 : rb.x8 = xVal) :
    iprop(codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 outSum (.own 1) oldSum ∗ ptsTo64 outXor (.own 1) oldXor ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsTo64 outSum (.own 1) sVal -∗ ptsTo64 outXor (.own 1) xVal -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E 0x101039c#64 := by
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hR, ⟨hM, ⟨hS, ⟨hX, hk⟩⟩⟩⟩⟩⟩
  -- 0x101039c: str x9, [x2]
  mt_apply (wpStop_str64_off (pc := 0x101039c#64) (ea := outSum) (off := 0#64)
    (word := 0xf9000049#32) (old := oldSum) (rn := .x2) (rt := .x9) (rb := rb) (r := r)
    (by decide) (by decide) (by decide) (by change rb.x2 + 0#64 = outSum; rw [hx2, BitVec.add_zero]))
  mt_splitl []; · mt_apply (swWord 11 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hS]; · mt_exact hS
  mt_intro hR hM hS
  -- 0x10103a0: str x8, [x3]
  mt_apply (wpStop_str64_off (pc := 0x10103a0#64) (ea := outXor) (off := 0#64)
    (word := 0xf9000068#32) (old := oldXor) (rn := .x3) (rt := .x8) (rb := rb) (r := none)
    (by decide) (by decide) (by decide) (by change rb.x3 + 0#64 = outXor; rw [hx3, BitVec.add_zero]))
  mt_splitl []; · mt_apply (swWord 12 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hX]; · mt_exact hX
  mt_intro hR hM hX
  -- 0x10103a4: ret
  mt_apply (wpStop_pure_step (pc := 0x10103a4#64) (word := 0xd65f03c0#32) (rb := rb)
    (by decide) (eval_ret_sum rb))
  mt_splitl []; · mt_apply (swWord 13 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_specialize hk with %rb
  mt_apply (pure_cut (PreservesCalleeRegs.refl rb))
  mt_intro hpres
  have hSrew : ptsTo64 (Extra := Extra) outSum (.own 1) (rb.readReg64 .x9) ⊢
      ptsTo64 outSum (.own 1) sVal := by
    have : rb.readReg64 .x9 = sVal := hx9
    rw [this]
  have hXrew : ptsTo64 (Extra := Extra) outXor (.own 1) (rb.readReg64 .x8) ⊢
      ptsTo64 outXor (.own 1) xVal := by
    have : rb.readReg64 .x8 = xVal := hx8
    rw [this]
  mt_apply (entails_cut hSrew); mt_splitl [hS]; · mt_exact hS
  mt_intro hS'
  mt_apply (entails_cut hXrew); mt_splitl [hX]; · mt_exact hX
  mt_intro hX'
  mt_specialize hk with hpres hR hM hS' hX'
  mt_exact hk

public theorem summarize_bytes_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {buf outSum outXor oldSum oldXor : BitVec 64} {dq : DFrac}
    {bs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (hlen : bs.length < 2 ^ 64)
    (hx0 : rb.x0 = buf) (hx1 : rb.x1 = BitVec.ofNat 64 bs.length)
    (hx2 : rb.x2 = outSum) (hx3 : rb.x3 = outXor) :
    iprop(codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes buf dq bs ∗ ptsTo64 outSum (.own 1) oldSum ∗ ptsTo64 outXor (.own 1) oldXor ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes buf dq bs -∗
            ptsTo64 outSum (.own 1) (sumBytes bs) -∗ ptsTo64 outXor (.own 1) (xorBytes bs) -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E summarizeBytesPc := by
  have hloop : ∀ (rem : List (BitVec 8)) (ptr accS accX : BitVec 64) (rbL : MachineRegs),
      0 < rem.length → rem.length < 2 ^ 64 →
      rbL.x0 = ptr → rbL.x1 = BitVec.ofNat 64 rem.length →
      rbL.x2 = outSum → rbL.x3 = outXor →
      rbL.x9 = accS → rbL.x8 = accX →
      iprop(codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ∗
            erasedTrace ∗ regsOwnAt tid rbL ∗ exclMonAt tid r ∗
            ptsToBytes ptr dq rem ∗ ptsTo64 outSum (.own 1) oldSum ∗ ptsTo64 outXor (.own 1) oldXor ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rbL rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes ptr dq rem -∗
              ptsTo64 outSum (.own 1) (accS + sumBytes rem) -∗
              ptsTo64 outXor (.own 1) (accX ^^^ xorBytes rem) -∗
              wpStop Program.pureMem stop tid E rbL.x30)) ⊢
        wpStop Program.pureMem stop tid E 0x101037c#64 := by
    intro rem
    induction rem with
    | nil => intro _ _ _ _ hpos; simp at hpos
    | cons b rest ih =>
      intro ptr accS accX rbL _ hlt h0 h1 h2 h3 h9 h8
      mt_start as ⟨#hCode, ⟨#hTr, ⟨hR, ⟨hM, ⟨hBs, ⟨hS, ⟨hX, hk⟩⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (ptsToBytes_cons (addr := ptr) (dq := dq) (b := b) (bs := rest)
        (by simp only [List.length_cons] at hlt; omega)))
      mt_splitl [hBs]; · mt_exact hBs
      mt_intro ⟨hByte, hRest⟩
      -- 0x101037c: ldrb w10, [x0], #1
      mt_apply (wpStop_ldrb_postIdx (pc := 0x101037c#64) (ea := ptr) (off := 1#64)
        (word := 0x3840140a#32) (b := b) (rn := .x0) (rt := .x10) (dq := dq) (rb := rbL)
        (by decide) (by decide) (by decide) (by exact h0))
      mt_splitl []; · mt_apply (swWord 3 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hByte]; · mt_exact hByte
      mt_intro hR hByte
      let rb1 : MachineRegs := { rbL with x0 := ptr + 1#64, x10 := b.zeroExtend 64 }
      have hrb1Eq : (rbL.writeReg64 .x0 (ptr + 1#64)).writeReg32 .x10 (b.zeroExtend 32) = rb1 := by
        change { rbL with x0 := ptr + 1#64, x10 := (b.zeroExtend 32).zeroExtend 64 } = rb1
        have hze : (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by bv_omega
        rw [hze]
      mt_apply (entails_cut
        (A := regsOwnAt tid ((rbL.writeReg64 .x0 (ptr + 1#64)).writeReg32 .x10 (b.zeroExtend 32)))
        (B := regsOwnAt tid rb1) (by rw [hrb1Eq]))
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x1010380: subs x1, x1, #1
      mt_apply (wpStop_pure_step (pc := 0x1010380#64) (word := 0xf1000421#32) (rb := rb1)
        (by decide) (eval_subs_x1_1 rb1))
      mt_splitl []; · mt_apply (swWord 4 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      let rb2 : MachineRegs := { rb1 with x1 := rb1.x1 - 1#64, pstate := subPState rb1.x1 1#64 }
      -- 0x1010384: add x9, x9, x10
      mt_apply (wpStop_pure_step (pc := 0x1010384#64) (word := 0x8b0a0129#32) (rb := rb2)
        (by decide) (eval_add_x9_x10 rb2))
      mt_splitl []; · mt_apply (swWord 5 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      let rb3 : MachineRegs := { rb2 with x9 := rb2.x9 + rb2.x10 }
      -- 0x1010388: eor x8, x8, x10
      mt_apply (wpStop_pure_step (pc := 0x1010388#64) (word := 0xca0a0108#32) (rb := rb3)
        (by decide) (eval_eor_x8_x10 rb3))
      mt_splitl []; · mt_apply (swWord 6 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      let rb4 : MachineRegs := { rb3 with x8 := rb3.x8 ^^^ rb3.x10 }
      have hrb1x1 : rb1.x1 = BitVec.ofNat 64 (rest.length + 1) := h1
      have hsub : rb1.x1 - 1#64 = BitVec.ofNat 64 rest.length := by
        rw [hrb1x1]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hrb4x9 : rb4.x9 = accS + b.zeroExtend 64 := by change rbL.x9 + b.zeroExtend 64 = _; rw [h9]
      have hrb4x8 : rb4.x8 = accX ^^^ b.zeroExtend 64 := by change rbL.x8 ^^^ b.zeroExtend 64 = _; rw [h8]
      have hpr4 : PreservesCalleeRegs rbL rb4 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      cases hrest : rest with
      | nil =>
        have hz : rb4.pstate.z = true := by
          have : rb1.x1 = 1#64 := by rw [hrb1x1, hrest]; rfl
          change (subPState rb1.x1 1#64).z = true
          rw [this]; decide
        -- 0x101038c: b.ne (fallthrough)
        mt_apply (wpStop_pure_step (pc := 0x101038c#64) (word := 0x54ffff81#32) (rb := rb4)
          (by decide) (eval_bne_loop_z rb4 hz))
        mt_splitl []; · mt_apply (swWord 7 rfl (by decide)); mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_intro hR
        -- 0x1010390: b 0x101039c
        mt_apply (wpStop_pure_step (pc := 0x1010390#64) (word := 0x14000003#32) (rb := rb4)
          (by decide) (eval_b_epilogue rb4))
        mt_splitl []; · mt_apply (swWord 8 rfl (by decide)); mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_intro hR
        mt_apply (summarize_bytes_epilogue (outSum := outSum) (outXor := outXor) (oldSum := oldSum)
          (oldXor := oldXor) (sVal := accS + b.zeroExtend 64) (xVal := accX ^^^ b.zeroExtend 64)
          (rb := rb4) (r := r) h2 h3 hrb4x9 hrb4x8)
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hM]; · mt_exact hM
        mt_splitl [hS]; · mt_exact hS
        mt_splitl [hX]; · mt_exact hX
        mt_intro %rb' %hpr' hR' hM' hS' hX'
        mt_specialize hk with %rb'
        mt_apply (pure_cut (hpr4.trans hpr'))
        mt_intro hprH
        mt_specialize hk with hprH hR' hM'
        mt_apply (entails_cut (ptsToBytes_cons_inv (addr := ptr) (dq := dq) (b := b) (bs := []) (by simp)))
        mt_splitl [hByte, hRest]; · mt_frame
        mt_intro hBs'
        have hSrew : ptsTo64 (Extra := Extra) outSum (.own 1) (accS + b.zeroExtend 64) ⊢
            ptsTo64 outSum (.own 1) (accS + sumBytes [b]) := by simp [sumBytes]
        have hXrew : ptsTo64 (Extra := Extra) outXor (.own 1) (accX ^^^ b.zeroExtend 64) ⊢
            ptsTo64 outXor (.own 1) (accX ^^^ xorBytes [b]) := by simp [xorBytes]
        mt_apply (entails_cut hSrew); mt_splitl [hS']; · mt_exact hS'
        mt_intro hS''
        mt_apply (entails_cut hXrew); mt_splitl [hX']; · mt_exact hX'
        mt_intro hX''
        mt_specialize hk with hBs' hS'' hX''
        mt_exact hk
      | cons b2 rest2 =>
        have hz : rb4.pstate.z = false := by
          have hne : rb1.x1 ≠ 1#64 := by
            intro heq
            have h1' : rb1.x1 - 1#64 = 0#64 := by rw [heq]; rfl
            rw [hsub, hrest] at h1'
            have hlt2 : (b2 :: rest2).length < 2 ^ 64 := by
              rw [← hrest]; simp only [List.length_cons] at hlt; omega
            have htn := congrArg BitVec.toNat h1'
            simp only [BitVec.toNat_ofNat] at htn
            rw [Nat.mod_eq_of_lt hlt2] at htn
            simp at htn
          change (subPState rb1.x1 1#64).z = false
          rw [AtomSep.subPState_z, beq_eq_false_iff_ne.mpr hne]
        -- 0x101038c: b.ne 0x101037c (taken)
        mt_apply (wpStop_pure_step (pc := 0x101038c#64) (word := 0x54ffff81#32) (rb := rb4)
          (by decide) (eval_bne_loop_nz rb4 hz))
        mt_splitl []; · mt_apply (swWord 7 rfl (by decide)); mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_intro hR
        have hih := ih (ptr + 1#64) (accS + b.zeroExtend 64) (accX ^^^ b.zeroExtend 64) rb4
          (by simp [hrest]) (by simp only [List.length_cons] at hlt; omega)
          rfl (by change rb1.x1 - 1#64 = _; rw [hsub, hrest]) h2 h3 hrb4x9 hrb4x8
        rw [hrest] at hih
        mt_apply hih
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hM]; · mt_exact hM
        mt_splitl [hRest]; · mt_exact hRest
        mt_splitl [hS]; · mt_exact hS
        mt_splitl [hX]; · mt_exact hX
        mt_intro %rb' %hpr' hR' hM' hRest' hS' hX'
        mt_specialize hk with %rb'
        mt_apply (pure_cut (hpr4.trans hpr'))
        mt_intro hprH
        mt_specialize hk with hprH hR' hM'
        mt_apply (entails_cut (ptsToBytes_cons_inv (addr := ptr) (dq := dq) (b := b) (bs := b2 :: rest2)
          (by rw [← hrest]; simp only [List.length_cons] at hlt; omega)))
        mt_splitl [hByte, hRest']; · mt_frame
        mt_intro hBs'
        have hSrew : ptsTo64 (Extra := Extra) outSum (.own 1) (accS + b.zeroExtend 64 + sumBytes (b2 :: rest2)) ⊢
            ptsTo64 outSum (.own 1) (accS + sumBytes (b :: b2 :: rest2)) := by
          rw [sumBytes_cons b (b2 :: rest2), BitVec.add_assoc]
        have hXrew : ptsTo64 (Extra := Extra) outXor (.own 1) ((accX ^^^ b.zeroExtend 64) ^^^ xorBytes (b2 :: rest2)) ⊢
            ptsTo64 outXor (.own 1) (accX ^^^ xorBytes (b :: b2 :: rest2)) := by
          rw [xorBytes_cons b (b2 :: rest2), BitVec.xor_assoc]
        mt_apply (entails_cut hSrew); mt_splitl [hS']; · mt_exact hS'
        mt_intro hS''
        mt_apply (entails_cut hXrew); mt_splitl [hX']; · mt_exact hX'
        mt_intro hX''
        mt_specialize hk with hBs' hS'' hX''
        mt_exact hk
  -- Entry at 0x1010370: cbz x1, 0x1010394
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hR, ⟨hM, ⟨hBs, ⟨hS, ⟨hX, hk⟩⟩⟩⟩⟩⟩⟩
  cases hbs : bs with
  | nil =>
    have hx10 : rb.x1 = 0#64 := by simp [hx1, hbs]
    mt_apply (wpStop_pure_step (pc := 0x1010370#64) (word := 0xb4000121#32) (rb := rb)
      (by decide) (eval_cbz_x1_zero rb hx10))
    mt_splitl []; · mt_apply (swWord 0 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rb1 : MachineRegs := { rb with x8 := 0#64 }
    mt_apply (wpStop_pure_step (pc := 0x1010394#64) (pc' := 0x1010398#64) (word := 0xaa1f03e8#32)
      (rb := rb) (rb' := rb1) (by decide) (eval_mov_x8_xzr 0x1010394#64 rb))
    mt_splitl []; · mt_apply (swWord 9 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rb2 : MachineRegs := { rb1 with x9 := 0#64 }
    mt_apply (wpStop_pure_step (pc := 0x1010398#64) (pc' := 0x101039c#64) (word := 0xaa1f03e9#32)
      (rb := rb1) (rb' := rb2) (by decide) (eval_mov_x9_xzr 0x1010398#64 rb1))
    mt_splitl []; · mt_apply (swWord 10 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    have hpr2 : PreservesCalleeRegs rb rb2 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    mt_apply (summarize_bytes_epilogue (outSum := outSum) (outXor := outXor) (oldSum := oldSum)
      (oldXor := oldXor) (sVal := 0#64) (xVal := 0#64) (rb := rb2) (r := r) hx2 hx3 rfl rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hS]; · mt_exact hS
    mt_splitl [hX]; · mt_exact hX
    mt_intro %rb' %hpr' hR' hM' hS' hX'
    mt_specialize hk with %rb'
    mt_apply (pure_cut (hpr2.trans hpr'))
    mt_intro hprH
    have hS0 : ptsTo64 (Extra := Extra) outSum (.own 1) 0#64 ⊢ ptsTo64 outSum (.own 1) (sumBytes []) := by
      simp [sumBytes]
    have hX0 : ptsTo64 (Extra := Extra) outXor (.own 1) 0#64 ⊢ ptsTo64 outXor (.own 1) (xorBytes []) := by
      simp [xorBytes]
    mt_apply (entails_cut hS0); mt_splitl [hS']; · mt_exact hS'
    mt_intro hS''
    mt_apply (entails_cut hX0); mt_splitl [hX']; · mt_exact hX'
    mt_intro hX''
    mt_specialize hk with hprH hR' hM' hBs hS'' hX''
    mt_exact hk
  | cons b0 rest0 =>
    have hx1ne : rb.x1 ≠ 0#64 := by
      intro heq
      rw [hx1, hbs] at heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, List.length_cons] at this
      rw [Nat.mod_eq_of_lt (by rw [hbs] at hlen; exact hlen)] at this
      omega
    mt_apply (wpStop_pure_step (pc := 0x1010370#64) (word := 0xb4000121#32) (rb := rb)
      (by decide) (eval_cbz_x1_nz rb hx1ne))
    mt_splitl []; · mt_apply (swWord 0 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rb1 : MachineRegs := { rb with x9 := 0#64 }
    mt_apply (wpStop_pure_step (pc := 0x1010374#64) (pc' := 0x1010378#64) (word := 0xaa1f03e9#32)
      (rb := rb) (rb' := rb1) (by decide) (eval_mov_x9_xzr 0x1010374#64 rb))
    mt_splitl []; · mt_apply (swWord 1 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rb2 : MachineRegs := { rb1 with x8 := 0#64 }
    mt_apply (wpStop_pure_step (pc := 0x1010378#64) (pc' := 0x101037c#64) (word := 0xaa1f03e8#32)
      (rb := rb1) (rb' := rb2) (by decide) (eval_mov_x8_xzr 0x1010378#64 rb1))
    mt_splitl []; · mt_apply (swWord 2 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    have hpr2 : PreservesCalleeRegs rb rb2 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    mt_apply (hloop (b0 :: rest0) buf 0#64 0#64 rb2 (by simp) (by rw [hbs] at hlen; exact hlen)
      hx0 (by rw [hx1, hbs]) hx2 hx3 rfl rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hBs]; · mt_exact hBs
    mt_splitl [hS]; · mt_exact hS
    mt_splitl [hX]; · mt_exact hX
    mt_intro %rb' %hpr' hR' hM' hBs' hS' hX'
    mt_specialize hk with %rb'
    mt_apply (pure_cut (hpr2.trans hpr'))
    mt_intro hprH
    have hS0 : ptsTo64 (Extra := Extra) outSum (.own 1) (0#64 + sumBytes (b0 :: rest0)) ⊢
        ptsTo64 outSum (.own 1) (sumBytes (b0 :: rest0)) := by simp
    have hX0 : ptsTo64 (Extra := Extra) outXor (.own 1) (0#64 ^^^ xorBytes (b0 :: rest0)) ⊢
        ptsTo64 outXor (.own 1) (xorBytes (b0 :: rest0)) := by simp
    mt_apply (entails_cut hS0); mt_splitl [hS']; · mt_exact hS'
    mt_intro hS''
    mt_apply (entails_cut hX0); mt_splitl [hX']; · mt_exact hX'
    mt_intro hX''
    mt_specialize hk with hprH hR' hM' hBs' hS'' hX''
    mt_exact hk

end CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
