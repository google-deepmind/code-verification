/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueDefs
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueGhost

import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueSummarize
import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueStepHelpers
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Core.BV.FlagsCore

/-!
# `prodcons_queue`: Parametric Specification of `consumer_worker`

Proves `consumer_worker_spec` parametrically over an abstract
`rt : MiniThreadRTIface Extra prodconsQueueAddrs` (never importing `Runtime.Impl` or
internal runtime implementation modules).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Pure

section Consumer

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR Nat)]
variable [InConstG Extra (AuthSetUR Nat)]
variable [InConstG Extra ExclTokUR]

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
private theorem cwWord (i : Nat) {w : BitVec 32} {pc : BitVec 64}
    (hget : consumerWorkerWords[i]? = some w)
    (hpc : pc = consumerWorkerPc + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords ⊢ codeWord pc w :=
  codeWords_lookup (pc := consumerWorkerPc) (ws := consumerWorkerWords) i hget hpc

/-- Saved-register frame for `consumer_worker` (`[spF + 16, spF + 112)`). -/
private def ConsumerFrame (spF x29s retPc : BitVec 64) : MtIPropFor Extra :=
  iprop(ptsTo64 (spF + 16#64) (.own 1) x29s ∗ ptsTo64 (spF + 24#64) (.own 1) retPc ∗
        ∃ (s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 : BitVec 64),
          ptsTo64 (spF + 32#64) (.own 1) s28 ∗ ptsTo64 (spF + 40#64) (.own 1) s27 ∗
          ptsTo64 (spF + 48#64) (.own 1) s26 ∗ ptsTo64 (spF + 56#64) (.own 1) s25 ∗
          ptsTo64 (spF + 64#64) (.own 1) s24 ∗ ptsTo64 (spF + 72#64) (.own 1) s23 ∗
          ptsTo64 (spF + 80#64) (.own 1) s22 ∗ ptsTo64 (spF + 88#64) (.own 1) s21 ∗
          ptsTo64 (spF + 96#64) (.own 1) s20 ∗ ptsTo64 (spF + 104#64) (.own 1) s19)

/-- Callee-saved registers excluding `x30` (clobbered by `bl`). -/
private def PreservesSavedNoLrC (a b : MachineRegs) : Prop :=
  b.sp = a.sp ∧ b.x19 = a.x19 ∧ b.x20 = a.x20 ∧ b.x21 = a.x21 ∧ b.x22 = a.x22 ∧
  b.x23 = a.x23 ∧ b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧ b.x27 = a.x27 ∧
  b.x28 = a.x28 ∧ b.x29 = a.x29

private theorem preservesSavedNoLrC_of_callee {a b : MachineRegs}
    (h : PreservesCalleeRegs a b) : PreservesSavedNoLrC a b := by
  rcases h with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, hsp⟩
  exact ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩

/-- Constant callee-saved register invariant maintained throughout `consumer_worker`'s loop. -/
private def ConsumerRegsOk (spF : BitVec 64) (rb : MachineRegs) : Prop :=
  rb.sp = spF ∧
  rb.x19 = gQMuAddr ∧
  rb.x20 = gNotEmptyAddr ∧
  rb.x21 = 0x1030000#64 ∧
  rb.x22 = gResMuAddr ∧
  rb.x25 = 0x1020000#64 ∧
  rb.x26 = 0x1030000#64 ∧
  rb.x27 = 0x1030000#64 ∧
  rb.x28 = 0x1030000#64 ∧
  rb.x29 = 0x1030000#64

private theorem consumerRegsOk_of_preserves {spF : BitVec 64} {a b : MachineRegs}
    (ha : ConsumerRegsOk spF a) (hpr : PreservesSavedNoLrC a b) : ConsumerRegsOk spF b :=
  ⟨hpr.1.trans ha.1,
   hpr.2.1.trans ha.2.1,
   hpr.2.2.1.trans ha.2.2.1,
   hpr.2.2.2.1.trans ha.2.2.2.1,
   hpr.2.2.2.2.1.trans ha.2.2.2.2.1,
   hpr.2.2.2.2.2.2.2.1.trans ha.2.2.2.2.2.1,
   hpr.2.2.2.2.2.2.2.2.1.trans ha.2.2.2.2.2.2.1,
   hpr.2.2.2.2.2.2.2.2.2.1.trans ha.2.2.2.2.2.2.2.1,
   hpr.2.2.2.2.2.2.2.2.2.2.1.trans ha.2.2.2.2.2.2.2.2.1,
   hpr.2.2.2.2.2.2.2.2.2.2.2.trans ha.2.2.2.2.2.2.2.2.2⟩

private theorem consumerRegsOk_of_callee {spF : BitVec 64} {a b : MachineRegs}
    (ha : ConsumerRegsOk spF a) (hpr : PreservesCalleeRegs a b) : ConsumerRegsOk spF b :=
  consumerRegsOk_of_preserves ha (preservesSavedNoLrC_of_callee hpr)

/-! ## 1. Consumer Epilogue (`0x1010618` .. `0x1010648`, 13 insns) -/

private theorem consumer_epilogue
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : ProdconsGhosts} {γWg : rt.WgHandle}
    (cid : Fin 2) (len nchunks k : Nat)
    {spF x29s retPc : BitVec 64} {rb : MachineRegs}
    (hsp : rb.sp = spF) (hsp16 : spF.toNat % 16 = 0) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g len nchunks) ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          erasedTrace ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) tid rb' ∗ erasedTrace) -∗
              wpStop Program.pureMem stop tid ⊤ retPc)) ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          QInv g len nchunks ∗
          ConsumerFrame spF x29s retPc ∗
          rt.WgWorkerTok γWg (2 + cid.val) ∗
          ghostHalf (γPopOf g cid) k ∗ ghostHalf (γAccOf g cid) k ∗
          ghostVar g.γAllPop .discard 1) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x1010618#64 := by
  mt_start as ⟨#hRT, ⟨#hCode, ⟨#hQMu, ⟨#hWg, ⟨#hTr, ⟨#hExit,
    ⟨hR, ⟨hM, ⟨hQ, ⟨hFrame, ⟨hWgTok, ⟨hPop, ⟨hAcc, hAll⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x1010618..0x1010620 (insns 80..82): nop; adr x0, g_q_mu; bl mt_mutex_unlock
  let rb1 : MachineRegs := { rb with x0 := gQMuAddr, x30 := 0x1010624#64 }
  have hseq1 : evalPureSeq consumerWorkerPc consumerWorkerWords 80 3 rb = some (mutexUnlockPc, rb1) := by
    let r1a : MachineRegs := { rb with x0 := gQMuAddr }
    refine evalPureSeq_cons (rb1 := rb) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1a) rfl
      (by rw [evalWord_adr (rd := .x0) (off := gQMuAddr - 0x101061c#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bl (off := mutexUnlockPc - 0x1010620#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 80 3 (by decide) hseq1)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (rt.mutex_unlock_spec (N := nQMu) (E := ⊤) (pc := mutexUnlockPc) (m := gQMuAddr)
    (R := QInv g len nchunks) (rb := rb1) (r := none) rfl (Namespace.sub_top nQMu) rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hQMu
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hQ]; · mt_exact hQ
  mt_intro hR hM
  -- Note: mutex_unlock_spec preserves rb1 directly (regsOwnAt tid rb1)!
  have hsp1 : rb1.sp = spF := hsp
  -- Unpack ConsumerFrame
  have hUnpack : ConsumerFrame (Extra := Extra) spF x29s retPc ⊢
      iprop(ptsTo64 (spF + 16#64) (.own 1) x29s ∗ ptsTo64 (spF + 24#64) (.own 1) retPc ∗
        ∃ (s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 : BitVec 64),
          ptsTo64 (spF + 32#64) (.own 1) s28 ∗ ptsTo64 (spF + 40#64) (.own 1) s27 ∗
          ptsTo64 (spF + 48#64) (.own 1) s26 ∗ ptsTo64 (spF + 56#64) (.own 1) s25 ∗
          ptsTo64 (spF + 64#64) (.own 1) s24 ∗ ptsTo64 (spF + 72#64) (.own 1) s23 ∗
          ptsTo64 (spF + 80#64) (.own 1) s22 ∗ ptsTo64 (spF + 88#64) (.own 1) s21 ∗
          ptsTo64 (spF + 96#64) (.own 1) s20 ∗ ptsTo64 (spF + 104#64) (.own 1) s19) := by
    unfold ConsumerFrame; exact .rfl
  mt_apply (entails_cut hUnpack); mt_splitl [hFrame]; · mt_exact hFrame
  mt_intro ⟨hf10, ⟨hf18, hrest⟩⟩
  mt_cases hrest as ⟨%s28, hrest⟩; mt_cases hrest as ⟨%s27, hrest⟩
  mt_cases hrest as ⟨%s26, hrest⟩; mt_cases hrest as ⟨%s25, hrest⟩
  mt_cases hrest as ⟨%s24, hrest⟩; mt_cases hrest as ⟨%s23, hrest⟩
  mt_cases hrest as ⟨%s22, hrest⟩; mt_cases hrest as ⟨%s21, hrest⟩
  mt_cases hrest as ⟨%s20, hrest⟩
  mt_cases hrest as ⟨%s19, ⟨hf20, ⟨hf28, ⟨hf30, ⟨hf38, ⟨hf40, ⟨hf48, ⟨hf50, ⟨hf58, ⟨hf60, hf68⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x1010624 (insn 83): ldp x20, x19, [sp, #0x60]
  mt_apply (wpStop_ldp64_off (pc := 0x1010624#64) (ea := spF + 96#64) (off := 96#64)
    (word := 0xa9464ff4#32) (v1 := s20) (v2 := s19) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
    (dq := .own 1) (rb := rb1) (by decide) (by decide)
    (fun _ => by rw [hsp1]; exact hsp16) (by change rb1.sp + 96#64 = _; rw [hsp1]))
  mt_splitl []; · mt_apply (cwWord 83 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf60]; · mt_exact hf60
  mt_splitl [hf68]; · rw [show spF + 96#64 + 8#64 = spF + 104#64 by bv_omega]; mt_exact hf68
  mt_intro hR _ _
  let rb2 : MachineRegs := { rb1 with x20 := s20, x19 := s19 }
  -- 0x1010628..0x101062c (insns 84..85): nop; adr x0, g_wg
  let rb3 : MachineRegs := { rb2 with x0 := gWgAddr }
  have hseq2 : evalPureSeq consumerWorkerPc consumerWorkerWords 84 2 rb2 = some (0x1010630#64, rb3) := by
    refine evalPureSeq_cons (rb1 := rb2) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_adr (rd := .x0) (off := gWgAddr - 0x101062c#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 84 2 (by decide) hseq2)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x1010630 (insn 86): ldp x22, x21, [sp, #0x50]
  mt_apply (wpStop_ldp64_off (pc := 0x1010630#64) (ea := spF + 80#64) (off := 80#64)
    (word := 0xa94557f6#32) (v1 := s22) (v2 := s21) (rn := .sp) (rt1 := .x22) (rt2 := .x21)
    (dq := .own 1) (rb := rb3) (by decide) (by decide)
    (fun _ => by change rb1.sp.toNat % 16 = 0; rw [hsp1]; exact hsp16)
    (by change rb1.sp + 80#64 = _; rw [hsp1]))
  mt_splitl []; · mt_apply (cwWord 86 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf50]; · mt_exact hf50
  mt_splitl [hf58]; · rw [show spF + 80#64 + 8#64 = spF + 88#64 by bv_omega]; mt_exact hf58
  mt_intro hR _ _
  let rb4 : MachineRegs := { rb3 with x22 := s22, x21 := s21 }
  -- 0x1010634 (insn 87): ldp x24, x23, [sp, #0x40]
  mt_apply (wpStop_ldp64_off (pc := 0x1010634#64) (ea := spF + 64#64) (off := 64#64)
    (word := 0xa9445ff8#32) (v1 := s24) (v2 := s23) (rn := .sp) (rt1 := .x24) (rt2 := .x23)
    (dq := .own 1) (rb := rb4) (by decide) (by decide)
    (fun _ => by change rb1.sp.toNat % 16 = 0; rw [hsp1]; exact hsp16)
    (by change rb1.sp + 64#64 = _; rw [hsp1]))
  mt_splitl []; · mt_apply (cwWord 87 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf40]; · mt_exact hf40
  mt_splitl [hf48]; · rw [show spF + 64#64 + 8#64 = spF + 72#64 by bv_omega]; mt_exact hf48
  mt_intro hR _ _
  let rb5 : MachineRegs := { rb4 with x24 := s24, x23 := s23 }
  -- 0x1010638 (insn 88): ldp x26, x25, [sp, #0x30]
  mt_apply (wpStop_ldp64_off (pc := 0x1010638#64) (ea := spF + 48#64) (off := 48#64)
    (word := 0xa94367fa#32) (v1 := s26) (v2 := s25) (rn := .sp) (rt1 := .x26) (rt2 := .x25)
    (dq := .own 1) (rb := rb5) (by decide) (by decide)
    (fun _ => by change rb1.sp.toNat % 16 = 0; rw [hsp1]; exact hsp16)
    (by change rb1.sp + 48#64 = _; rw [hsp1]))
  mt_splitl []; · mt_apply (cwWord 88 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf30]; · mt_exact hf30
  mt_splitl [hf38]; · rw [show spF + 48#64 + 8#64 = spF + 56#64 by bv_omega]; mt_exact hf38
  mt_intro hR _ _
  let rb6 : MachineRegs := { rb5 with x26 := s26, x25 := s25 }
  -- 0x101063c (insn 89): ldp x28, x27, [sp, #0x20]
  mt_apply (wpStop_ldp64_off (pc := 0x101063c#64) (ea := spF + 32#64) (off := 32#64)
    (word := 0xa9426ffc#32) (v1 := s28) (v2 := s27) (rn := .sp) (rt1 := .x28) (rt2 := .x27)
    (dq := .own 1) (rb := rb6) (by decide) (by decide)
    (fun _ => by change rb1.sp.toNat % 16 = 0; rw [hsp1]; exact hsp16)
    (by change rb1.sp + 32#64 = _; rw [hsp1]))
  mt_splitl []; · mt_apply (cwWord 89 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf20]; · mt_exact hf20
  mt_splitl [hf28]; · rw [show spF + 32#64 + 8#64 = spF + 40#64 by bv_omega]; mt_exact hf28
  mt_intro hR _ _
  let rb7 : MachineRegs := { rb6 with x28 := s28, x27 := s27 }
  -- 0x1010640 (insn 90): ldp x29, x30, [sp, #0x10]
  mt_apply (wpStop_ldp64_off (pc := 0x1010640#64) (ea := spF + 16#64) (off := 16#64)
    (word := 0xa9417bfd#32) (v1 := x29s) (v2 := retPc) (rn := .sp) (rt1 := .x29) (rt2 := .x30)
    (dq := .own 1) (rb := rb7) (by decide) (by decide)
    (fun _ => by change rb1.sp.toNat % 16 = 0; rw [hsp1]; exact hsp16)
    (by change rb1.sp + 16#64 = _; rw [hsp1]))
  mt_splitl []; · mt_apply (cwWord 90 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf10]; · mt_exact hf10
  mt_splitl [hf18]; · rw [show spF + 16#64 + 8#64 = spF + 24#64 by bv_omega]; mt_exact hf18
  mt_intro hR _ _
  let rb8 : MachineRegs := { rb7 with x29 := x29s, x30 := retPc }
  -- 0x1010644..0x1010648 (insns 91..92): add sp, sp, #0x70; b mt_wg_done
  let rb9 : MachineRegs := { rb8 with sp := spF + 112#64 }
  have hseq3 : evalPureSeq consumerWorkerPc consumerWorkerWords 91 2 rb8 = some (wgDonePc, rb9) := by
    refine evalPureSeq_cons (rb1 := rb9) rfl
      (by rw [evalWord_addImm64 (rd := .sp) (rn := .sp) (imm := 0x70#12) (sh := false) (by decide)]
          change some (0x1010648#64, rb8.writeReg64 .sp (rb1.sp + 112#64)) = _
          rw [hsp1]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_b (off := wgDonePc - 0x1010648#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 91 2 (by decide) hseq3)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Tail-call mt_wg_done(&g_wg) with WorkerPost g ⟨2 + cid.val, _⟩
  mt_apply (rt.wg_done_spec (N := nWg) (E := ⊤) (pc := wgDonePc) (wg := gWgAddr)
    (γ := γWg) (M := 4) (i := ⟨2 + cid.val, by omega⟩) (Q := WorkerPost g)
    (rb := rb9) (r := none) rfl (Namespace.sub_top nWg) rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hWg
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hWgTok]; · mt_exact hWgTok
  mt_splitl [hPop, hAcc, hAll]
  · mt_apply (workerPost_cons g cid k); mt_frame
  mt_intro %rbEnd _ hRend _
  mt_specialize hExit with %rbEnd
  mt_apply hExit
  mt_splitl [hRend]; · mt_exact hRend
  mt_exact hTr

/-! ## 2. Inner Wait Loop (`0x1010548` .. `0x101056c`, 10 insns, via `mt_loeb`) -/

private theorem consumer_wait_loop
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : ProdconsGhosts} (len nchunks : Nat)
    {spF : BitVec 64} {stkBs : List (BitVec 8)} {rb : MachineRegs}
    (hregs : ConsumerRegsOk spF rb) (hsp16 : spF.toNat % 16 = 0) (hstk : stkBs.length = 32) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g len nchunks) ∗
          rt.Cond nNotEmpty gNotEmptyAddr ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ptsToBytes (spF - 32#64) (.own 1) stkBs ∗
          QInv g len nchunks ∗
          (∀ (rb' : MachineRegs) (stkBs' : List (BitVec 8))
             (head tail : Nat) (arr : Fin 8 → BitVec 64 × BitVec 64) (q : List Nat)
             (done0 done1 : Bool) (p0 p1 c0 c1 : Nat),
            ⌜ConsumerRegsOk spF rb' ∧ stkBs'.length = 32 ∧
              head < 8 ∧ tail < 8 ∧ q.length ≤ 8 ∧ tail = (head + q.length) % 8 ∧
              RingQueueMatches len nchunks head arr q ∧
              p0 + p1 = c0 + c1 + q.length ∧
              ((q.length > 0 ∧ rb'.x8 = (BitVec.ofNat 32 q.length).zeroExtend 64 ∧ rb'.x9 = 0#64) ∨
               (q.length = 0 ∧ (if done0 then 1 else 0) + (if done1 then 1 else 0) ≥ 2 ∧
                 rb'.x9 = 1#64))⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes (spF - 32#64) (.own 1) stkBs' -∗
            ptsTo32 gQHeadAddr (.own 1) (BitVec.ofNat 32 head) -∗
            ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 tail) -∗
            ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q.length) -∗
            ptsTo32 gProdDoneAddr (.own 1)
              (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))) -∗
            ptsToRing arr -∗
            sepBigMt (q.map (fun idx => setElem g.γRem idx)) -∗
            ghostHalf g.γPush0 p0 -∗ ghostHalf g.γPush1 p1 -∗
            ghostVar g.γPop0 (.own Qp.quarter) c0 -∗ ghostVar g.γPop1 (.own Qp.quarter) c1 -∗
            (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ nchunks⌝) else iprop(emp)) -∗
            (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ nchunks⌝) else iprop(emp)) -∗
            (ghostHalf g.γAllPop 0 ∨
              (⌜done0 = true ∧ done1 = true ∧ q = []⌝ ∗ ghostVar g.γAllPop .discard 1)) -∗
            wpStop Program.pureMem stop tid ⊤ 0x1010570#64)) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x1010548#64 := by
  have hgen :
      (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(∀ (rb0 : MachineRegs) (stk0 : List (BitVec 8)),
        ⌜ConsumerRegsOk spF rb0 ∧ stk0.length = 32⌝ -∗
        rt.RuntimeCode -∗
        codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords -∗
        rt.Mutex nQMu gQMuAddr (QInv g len nchunks) -∗
        rt.Cond nNotEmpty gNotEmptyAddr -∗
        erasedTrace -∗
        regsOwnAt tid rb0 -∗ exclMonAt tid none -∗
        ptsToBytes (spF - 32#64) (.own 1) stk0 -∗
        QInv g len nchunks -∗
        (∀ (rb' : MachineRegs) (stkBs' : List (BitVec 8))
           (head tail : Nat) (arr : Fin 8 → BitVec 64 × BitVec 64) (q : List Nat)
           (done0 done1 : Bool) (p0 p1 c0 c1 : Nat),
          ⌜ConsumerRegsOk spF rb' ∧ stkBs'.length = 32 ∧
            head < 8 ∧ tail < 8 ∧ q.length ≤ 8 ∧ tail = (head + q.length) % 8 ∧
            RingQueueMatches len nchunks head arr q ∧
            p0 + p1 = c0 + c1 + q.length ∧
            ((q.length > 0 ∧ rb'.x8 = (BitVec.ofNat 32 q.length).zeroExtend 64 ∧ rb'.x9 = 0#64) ∨
             (q.length = 0 ∧ (if done0 then 1 else 0) + (if done1 then 1 else 0) ≥ 2 ∧
               rb'.x9 = 1#64))⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          ptsToBytes (spF - 32#64) (.own 1) stkBs' -∗
          ptsTo32 gQHeadAddr (.own 1) (BitVec.ofNat 32 head) -∗
          ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 tail) -∗
          ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q.length) -∗
          ptsTo32 gProdDoneAddr (.own 1)
            (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))) -∗
          ptsToRing arr -∗
          sepBigMt (q.map (fun idx => setElem g.γRem idx)) -∗
          ghostHalf g.γPush0 p0 -∗ ghostHalf g.γPush1 p1 -∗
          ghostVar g.γPop0 (.own Qp.quarter) c0 -∗ ghostVar g.γPop1 (.own Qp.quarter) c1 -∗
          (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ nchunks⌝) else iprop(emp)) -∗
          (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ nchunks⌝) else iprop(emp)) -∗
          (ghostHalf g.γAllPop 0 ∨
            (⌜done0 = true ∧ done1 = true ∧ q = []⌝ ∗ ghostVar g.γAllPop .discard 1)) -∗
          wpStop Program.pureMem stop tid ⊤ 0x1010570#64) -∗
        wpStop Program.pureMem stop tid ⊤ 0x1010548#64) := by
    mt_start as _
    mt_loeb as hIH
    mt_intro %rb0 %stk0 %h0 #hRT #hCode #hQMu #hNE #hTr hR hM hStk hQ hk
    rcases h0 with ⟨hregs0, hstk0⟩
    -- 0x1010548..0x1010550 (insns 28..30): mov x0, x20; mov x1, x19; bl mt_cond_wait
    let rb1 : MachineRegs := { rb0 with x0 := gNotEmptyAddr, x1 := gQMuAddr, x30 := 0x1010554#64 }
    have hseq1 : evalPureSeq consumerWorkerPc consumerWorkerWords 28 3 rb0 = some (condWaitPc, rb1) := by
      let r1a : MachineRegs := { rb0 with x0 := gNotEmptyAddr }
      let r1b : MachineRegs := { r1a with x1 := gQMuAddr }
      refine evalPureSeq_cons (rb1 := r1a) rfl
        (by rw [evalWord_mov64 (rd := .x0) (rm := .x20) (by decide)]
            have : rb0.readReg64 .x20 = gNotEmptyAddr := hregs0.2.2.1
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r1b) rfl
        (by rw [evalWord_mov64 (rd := .x1) (rm := .x19) (by decide)]
            have : r1a.readReg64 .x19 = gQMuAddr := hregs0.2.1
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_one rfl ?_
      rw [evalWord_bl (off := condWaitPc - 0x1010550#64) (by decide)]; rfl
    mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 28 3 (by decide) hseq1)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- Call mt_cond_wait(&g_not_empty, &g_q_mu)
    mt_apply (rt.cond_wait_spec (N_c := nNotEmpty) (N_m := nQMu) (E := ⊤) (pc := condWaitPc)
      (c := gNotEmptyAddr) (m := gQMuAddr) (R := QInv g len nchunks) (stkBs := stk0)
      (rb := rb1) (r := none) rfl (Namespace.sub_top nNotEmpty) (Namespace.sub_top nQMu)
      (by change rb0.sp.toNat % 16 = 0; rw [hregs0.1]; exact hsp16) rfl rfl hstk0)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hNE
    mt_splitl []; · mt_exact hQMu
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hStk]; · rw [show rb1.sp = spF from hregs0.1]; mt_exact hStk
    mt_splitl [hQ]; · mt_exact hQ
    mt_intro %rb2 %hpr2 %stk2 %hstk2 hR hM hStk hQ2
    have hStkRew : ptsToBytes (Extra := Extra) (rb1.sp - 32#64) (.own 1) stk2 ⊢
        ptsToBytes (spF - 32#64) (.own 1) stk2 := by
      have : rb1.sp = spF := hregs0.1; rw [this]
    mt_apply (entails_cut hStkRew); mt_splitl [hStk]; · mt_exact hStk
    mt_intro hStk
    have hregs2 : ConsumerRegsOk spF rb2 := consumerRegsOk_of_callee (a := rb1) hregs0 hpr2
    -- Open QInv
    mt_apply (entails_cut (qInv_open g len nchunks)); mt_splitl [hQ2]; · mt_exact hQ2
    mt_intro hQ2
    mt_cases hQ2 as ⟨%head, hQ2⟩; mt_cases hQ2 as ⟨%tail, hQ2⟩
    mt_cases hQ2 as ⟨%arr, hQ2⟩; mt_cases hQ2 as ⟨%q, hQ2⟩
    mt_cases hQ2 as ⟨%done0, hQ2⟩; mt_cases hQ2 as ⟨%done1, hQ2⟩
    mt_cases hQ2 as ⟨%p0, hQ2⟩; mt_cases hQ2 as ⟨%p1, hQ2⟩
    mt_cases hQ2 as ⟨%c0, hQ2⟩; mt_cases hQ2 as ⟨%c1, hQ2⟩
    mt_cases hQ2 as ⟨%hQp, ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1, ⟨hd0, ⟨hd1, hall⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- 0x1010554 (insn 31): ldr w8, [x25, #0x844]
    mt_apply (wpStop_ldr32_off (pc := 0x1010554#64) (ea := gQCountAddr) (off := 0x844#64)
      (word := 0xb9484728#32) (v := BitVec.ofNat 32 q.length) (rn := .x25) (rt := .x8)
      (dq := .own 1) (rb := rb2) (by decide) (by decide) (by decide)
      (by change rb2.x25 + 0x844#64 = _; rw [hregs2.2.2.2.2.2.1]; decide))
    mt_splitl []; · mt_apply (cwWord 31 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hqc]; · mt_exact hqc
    mt_intro hR hqc
    let rb3 : MachineRegs := { rb2 with x8 := (BitVec.ofNat 32 q.length).zeroExtend 64 }
    by_cases hq0 : q.length = 0
    · -- q.length = 0: cmp w8, #0; cset w9, eq (-> 1); cbnz w8 (not taken) -> 0x1010564
      let rb4 : MachineRegs :=
        { rb3 with pstate := subPState 0#32 0#32, x9 := 1#64 }
      have hseq2 : evalPureSeq consumerWorkerPc consumerWorkerWords 32 3 rb3 = some (0x1010564#64, rb4) := by
        let r2a : MachineRegs := { rb3 with pstate := subPState 0#32 0#32 }
        refine evalPureSeq_cons (rb1 := r2a) rfl
          (by rw [evalWord_cmpImm32 (rn := .x8) (imm := 0#12) (by decide)]
              have hx8 : (rb3.readReg64 .x8).truncate 32 = 0#32 := by
                change ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 = 0#32
                rw [hq0]; decide
              change some (0x101055c#64, rb3.setPState (subPState ((rb3.readReg64 .x8).truncate 32) 0#32)) = _
              rw [hx8]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := rb4) rfl
          (by rw [evalWord_csinc32 (rd := .x9) (rn := .xzr) (rm := .xzr) (cc := .NE) (by decide)]
              have hc : ConditionHolds .NE r2a.pstate = false := by
                change ConditionHolds .NE (subPState 0#32 0#32) = false; decide
              rw [hc]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_cbnz32 (rt := .x8) (off := 0x1010570#64 - 0x1010560#64) (by decide)]
        have hne : ((rb4.readReg64 .x8).truncate 32 ≠ 0#32) = False := by
          change (((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 ≠ 0#32) = False
          rw [hq0]; decide
        simp only [hne, ↓reduceIte]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 32 3 (by decide) hseq2)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x1010564 (insn 35): ldr w10, [x26, #0x8d4]
      let doneCnt : Nat := (if done0 then 1 else 0) + (if done1 then 1 else 0)
      mt_apply (wpStop_ldr32_off (pc := 0x1010564#64) (ea := gProdDoneAddr) (off := 0x8d4#64)
        (word := 0xb948d74a#32) (v := BitVec.ofNat 32 doneCnt) (rn := .x26) (rt := .x10)
        (dq := .own 1) (rb := rb4) (by decide) (by decide) (by decide)
        (by change rb2.x26 + 0x8d4#64 = _; rw [hregs2.2.2.2.2.2.2.1]; decide))
      mt_splitl []; · mt_apply (cwWord 35 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hpd]; · mt_exact hpd
      mt_intro hR hpd
      let rb5 : MachineRegs := { rb4 with x10 := (BitVec.ofNat 32 doneCnt).zeroExtend 64 }
      -- 0x1010568 (insn 36): cmp w10, #2
      let rb6 : MachineRegs := { rb5 with pstate := subPState (BitVec.ofNat 32 doneCnt) 2#32 }
      have hev36 : evalPureWord? 0x1010568#64 0x7100095f#32 rb5 = some (0x101056c#64, rb6) := by
        rw [evalWord_cmpImm32 (rn := .x10) (imm := 2#12) (by decide)]
        have htr : ((BitVec.ofNat 32 doneCnt).zeroExtend 64).truncate 32 = BitVec.ofNat 32 doneCnt := by bv_omega
        change some (0x101056c#64, rb5.setPState (subPState (((BitVec.ofNat 32 doneCnt).zeroExtend 64).truncate 32) 2#32)) = _
        rw [htr]; rfl
      mt_apply (wpStop_pure_step (pc := 0x1010568#64) (pc' := 0x101056c#64)
        (word := 0x7100095f#32) (rb := rb5) (rb' := rb6) (by decide) hev36)
      mt_splitl []; · mt_apply (cwWord 36 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      by_cases hdone : doneCnt < 2
      · -- doneCnt < 2: 0x101056c (insn 37): b.lo 0x1010548 (taken! strips ▷ from hIH!)
        have hcond : ConditionHolds .CC rb6.pstate = true := by
          change ConditionHolds .CC (subPState (BitVec.ofNat 32 doneCnt) 2#32) = true
          have h01 : doneCnt = 0 ∨ doneCnt = 1 := by omega
          rcases h01 with h | h <;> (rw [h]; decide)
        mt_apply (wpStop_pure_step_later (pc := 0x101056c#64) (pc' := 0x1010548#64)
          (word := 0x54fffee3#32) (rb := rb6) (rb' := rb6) (by decide)
          (by rw [evalWord_bCond (cc := .CC) (off := 0x1010548#64 - 0x101056c#64) (rb := rb6) (by decide), hcond]; rfl))
        mt_splitl []; · mt_apply (cwWord 37 rfl (by decide)); mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_next
        mt_intro hR
        mt_apply (entails_cut (qInv_close g len nchunks (done0 := done0) (done1 := done1) hQp))
        mt_splitl [hqh, hqt, hqc, hpd, harr, hqs, hp0, hp1, hc0, hc1, hd0, hd1, hall]; · mt_frame
        mt_intro hQback
        mt_specialize hIH with %rb6 %stk2
        mt_apply (pure_cut (show ConsumerRegsOk spF rb6 ∧ stk2.length = 32 from ⟨hregs2, hstk2⟩))
        mt_intro h0'
        mt_specialize hIH with h0' hRT hCode hQMu hNE hTr hR hM hStk hQback hk
        mt_frame
      · -- doneCnt ≥ 2: 0x101056c (insn 37): b.lo falls through to 0x1010570!
        have hdoneGe : doneCnt ≥ 2 := by omega
        have hdone2 : doneCnt = 2 := by
          have : doneCnt ≤ 2 := by dsimp only [doneCnt]; cases done0 <;> cases done1 <;> simp
          omega
        have hcond : ConditionHolds .CC rb6.pstate = false := by
          change ConditionHolds .CC (subPState (BitVec.ofNat 32 doneCnt) 2#32) = false
          rw [hdone2]; decide
        mt_apply (wpStop_pure_step (pc := 0x101056c#64) (pc' := 0x1010570#64)
          (word := 0x54fffee3#32) (rb := rb6) (rb' := rb6) (by decide)
          (by rw [evalWord_bCond (cc := .CC) (off := 0x1010548#64 - 0x101056c#64) (rb := rb6) (by decide), hcond]; rfl))
        mt_splitl []; · mt_apply (cwWord 37 rfl (by decide)); mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_intro hR
        mt_specialize hk with %rb6 %stk2 %head %tail %arr %q %done0 %done1 %p0 %p1 %c0 %c1
        mt_apply (pure_cut (show ConsumerRegsOk spF rb6 ∧ stk2.length = 32 ∧
            head < 8 ∧ tail < 8 ∧ q.length ≤ 8 ∧ tail = (head + q.length) % 8 ∧
            RingQueueMatches len nchunks head arr q ∧ p0 + p1 = c0 + c1 + q.length ∧
            ((q.length > 0 ∧ rb6.x8 = (BitVec.ofNat 32 q.length).zeroExtend 64 ∧ rb6.x9 = 0#64) ∨
             (q.length = 0 ∧ (if done0 then 1 else 0) + (if done1 then 1 else 0) ≥ 2 ∧
               rb6.x9 = 1#64)) from
          ⟨hregs2, hstk2, hQp.1, hQp.2.1, hQp.2.2.1, hQp.2.2.2.1, hQp.2.2.2.2.1, hQp.2.2.2.2.2,
           Or.inr ⟨hq0, hdoneGe, rfl⟩⟩))
        mt_intro hcond'
        mt_specialize hk with hcond' hR hM hStk hqh hqt hqc hpd harr hqs hp0 hp1 hc0 hc1 hd0 hd1 hall
        mt_exact hk
    · -- q.length > 0: cmp w8, #0; cset w9, eq (-> 0); cbnz w8, 0x1010570 (taken!)
      have hqpos : q.length > 0 := by omega
      have hne32 : BitVec.ofNat 32 q.length ≠ 0#32 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      let rb4 : MachineRegs :=
        { rb3 with pstate := subPState (BitVec.ofNat 32 q.length) 0#32, x9 := 0#64 }
      have hseq2 : evalPureSeq consumerWorkerPc consumerWorkerWords 32 3 rb3 = some (0x1010570#64, rb4) := by
        let r2a : MachineRegs := { rb3 with pstate := subPState (BitVec.ofNat 32 q.length) 0#32 }
        refine evalPureSeq_cons (rb1 := r2a) rfl
          (by rw [evalWord_cmpImm32 (rn := .x8) (imm := 0#12) (by decide)]
              have htr : ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 = BitVec.ofNat 32 q.length := by bv_omega
              change some (0x101055c#64, rb3.setPState (subPState (((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32) 0#32)) = _
              rw [htr]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := rb4) rfl
          (by rw [evalWord_csinc32 (rd := .x9) (rn := .xzr) (rm := .xzr) (cc := .NE) (by decide)]
              have hc : ConditionHolds .NE r2a.pstate = true := by
                change ConditionHolds .NE (subPState (BitVec.ofNat 32 q.length) 0#32) = true
                rw [AtomSep.conditionHolds_NE_subPState]; exact bne_iff_ne.mpr hne32
              rw [hc]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_cbnz32 (rt := .x8) (off := 0x1010570#64 - 0x1010560#64) (by decide)]
        have hnz : ((rb4.readReg64 .x8).truncate 32 ≠ 0#32) = True := eq_true (by
          change ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 ≠ 0#32
          have htr : ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 = BitVec.ofNat 32 q.length := by bv_omega
          rw [htr]; exact hne32)
        simp only [hnz, ↓reduceIte]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 32 3 (by decide) hseq2)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_specialize hk with %rb4 %stk2 %head %tail %arr %q %done0 %done1 %p0 %p1 %c0 %c1
      mt_apply (pure_cut (show ConsumerRegsOk spF rb4 ∧ stk2.length = 32 ∧
          head < 8 ∧ tail < 8 ∧ q.length ≤ 8 ∧ tail = (head + q.length) % 8 ∧
          RingQueueMatches len nchunks head arr q ∧ p0 + p1 = c0 + c1 + q.length ∧
          ((q.length > 0 ∧ rb4.x8 = (BitVec.ofNat 32 q.length).zeroExtend 64 ∧ rb4.x9 = 0#64) ∨
           (q.length = 0 ∧ (if done0 then 1 else 0) + (if done1 then 1 else 0) ≥ 2 ∧
             rb4.x9 = 1#64)) from
        ⟨hregs2, hstk2, hQp.1, hQp.2.1, hQp.2.2.1, hQp.2.2.2.1, hQp.2.2.2.2.1, hQp.2.2.2.2.2,
         Or.inl ⟨hqpos, rfl, rfl⟩⟩))
      mt_intro hcond'
      mt_specialize hk with hcond' hR hM hStk hqh hqt hqc hpd harr hqs hp0 hp1 hc0 hc1 hd0 hd1 hall
      mt_exact hk
  mt_start as ⟨#hRT, ⟨#hCode, ⟨#hQMu, ⟨#hNE, ⟨#hTr, ⟨hR, ⟨hM, ⟨hStk, ⟨hQ, hk⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (A := iprop(emp)) hgen)
  mt_splitl []; · mt_frame
  mt_intro hG
  mt_specialize hG with %rb %stkBs
  mt_apply (pure_cut (show ConsumerRegsOk spF rb ∧ stkBs.length = 32 from ⟨hregs, hstk⟩))
  mt_intro h0
  mt_specialize hG with h0 hRT hCode hQMu hNE hTr hR hM hStk hQ hk
  mt_exact hG

/-! ## 3. Consumer Pop-Summarize-Accumulate Body (`0x1010570` .. `0x1010614`) -/

private theorem consumer_step_from_570
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : ProdconsGhosts} {γWg : rt.WgHandle}
    (cid : Fin 2) (dataBytes : List (BitVec 8))
    (hlen : dataBytes.length ≤ 65536)
    {spF x29s retPc : BitVec 64} (hsp16 : spF.toNat % 16 = 0)
    (k : Nat) {stkBs : List (BitVec 8)} {ox os : BitVec 64} {rb : MachineRegs}
    {head tail : Nat} {arr : Fin 8 → BitVec 64 × BitVec 64} {q : List Nat}
    {done0 done1 : Bool} {p0 p1 c0 c1 : Nat}
    (hregs : ConsumerRegsOk spF rb) (_hstk : stkBs.length = 32)
    (hhead : head < 8) (htail : tail < 8) (hqle : q.length ≤ 8)
    (hteq : tail = (head + q.length) % 8)
    (hm : RingQueueMatches dataBytes.length ((dataBytes.length + 255) / 256) head arr q)
    (hbal : p0 + p1 = c0 + c1 + q.length)
    (hbranch :
      (q.length > 0 ∧ rb.x8 = (BitVec.ofNat 32 q.length).zeroExtend 64 ∧ rb.x9 = 0#64) ∨
      (q.length = 0 ∧ (if done0 then 1 else 0) + (if done1 then 1 else 0) ≥ 2 ∧ rb.x9 = 1#64)) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ∗
          codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length ((dataBytes.length + 255) / 256)) ∗
          rt.Cond nNotFull gNotFullAddr ∗
          rt.Cond nNotEmpty gNotEmptyAddr ∗
          rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          inv nFin.mask (FinalInv g dataBytes) ∗
          ptsToBytes gDataAddr .discard dataBytes ∗
          erasedTrace ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) tid rb' ∗ erasedTrace) -∗
              wpStop Program.pureMem stop tid ⊤ retPc)) ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ptsToBytes (spF - 32#64) (.own 1) stkBs ∗
          ptsTo64 spF (.own 1) ox ∗ ptsTo64 (spF + 8#64) (.own 1) os ∗
          ConsumerFrame spF x29s retPc ∗
          rt.WgWorkerTok γWg (2 + cid.val) ∗
          ghostHalf (γPopOf g cid) k ∗ ghostHalf (γAccOf g cid) k ∗
          ptsTo32 gQHeadAddr (.own 1) (BitVec.ofNat 32 head) ∗
          ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 tail) ∗
          ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q.length) ∗
          ptsTo32 gProdDoneAddr (.own 1)
            (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))) ∗
          ptsToRing arr ∗
          sepBigMt (q.map (fun idx => setElem g.γRem idx)) ∗
          ghostHalf g.γPush0 p0 ∗ ghostHalf g.γPush1 p1 ∗
          ghostVar g.γPop0 (.own Qp.quarter) c0 ∗ ghostVar g.γPop1 (.own Qp.quarter) c1 ∗
          (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ ((dataBytes.length + 255) / 256)⌝) else iprop(emp)) ∗
          (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ ((dataBytes.length + 255) / 256)⌝) else iprop(emp)) ∗
          (ghostHalf g.γAllPop 0 ∨
            (⌜done0 = true ∧ done1 = true ∧ q = []⌝ ∗ ghostVar g.γAllPop .discard 1)) ∗
          ▷ (∀ (rb' : MachineRegs) (ox' os' : BitVec 64),
              ⌜ConsumerRegsOk spF rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (spF - 32#64) (.own 1) stkBs -∗
              ptsTo64 spF (.own 1) ox' -∗ ptsTo64 (spF + 8#64) (.own 1) os' -∗
              ConsumerFrame spF x29s retPc -∗
              rt.WgWorkerTok γWg (2 + cid.val) -∗
              ghostHalf (γPopOf g cid) (k + 1) -∗ ghostHalf (γAccOf g cid) (k + 1) -∗
              wpStop Program.pureMem stop tid ⊤ 0x1010524#64)) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x1010570#64 := by
  let nchunks := (dataBytes.length + 255) / 256
  mt_start as ⟨#hRT, ⟨#hSumCode, ⟨#hCode, ⟨#hQMu, ⟨#hNF, ⟨#hNE, ⟨#hResMu, ⟨#hWg,
    ⟨#hFin, ⟨#hData, ⟨#hTr, ⟨#hExit,
    ⟨hR, ⟨hM, ⟨hStk, ⟨hLocX, ⟨hLocS, ⟨hFrame, ⟨hWgTok, ⟨hPop, ⟨hAcc,
    ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1, ⟨hd0, ⟨hd1, ⟨hall, hNext⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rcases hbranch with ⟨hqpos, hx8, hx9⟩ | ⟨hq0, hdoneGe, hx9⟩
  · -- Pop branch: w9 = 0, q = idx :: q'
    cases hq : q with
    | nil => rw [hq] at hqpos; simp at hqpos
    | cons idx q' =>
      subst hq
      have hpop := ringQueueMatches_pop hhead hm
      rcases hpop with ⟨hidxLt, harrHead, _⟩
      -- 0x1010570..0x101057c (insns 38..41): cbnz w9 (not taken); adrp x12, 0x1030000; nop; adr x11, g_q
      let rb1 : MachineRegs := { rb with x12 := 0x1030000#64, x11 := gQAddr }
      have hseq1 : evalPureSeq consumerWorkerPc consumerWorkerWords 38 4 rb = some (0x1010580#64, rb1) := by
        let r1a : MachineRegs := { rb with x12 := 0x1030000#64 }
        refine evalPureSeq_cons (pc1 := 0x1010574#64) (rb1 := rb) rfl
          (by rw [evalWord_cbnz32 (rt := .x9) (off := 0x1010618#64 - 0x1010570#64) (by decide)]
              have : ((rb.readReg64 .x9).truncate 32 ≠ 0#32) = False := by
                change (rb.x9.truncate 32 ≠ 0#32) = False; rw [hx9]; decide
              simp only [this, ↓reduceIte]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r1a) rfl
          (by rw [evalWord_adrp (rd := .x12) (off := 0x20000#64) (by decide)]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r1a) rfl (evalWord_nop (by decide)) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_adr (rd := .x11) (off := gQAddr - 0x101057c#64) (by decide)]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 38 4 (by decide) hseq1)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x1010580 (insn 42): ldr w9, [x12, #0x8dc]
      mt_apply (wpStop_ldr32_off (pc := 0x1010580#64) (ea := gQHeadAddr) (off := 0x8dc#64)
        (word := 0xb948dd89#32) (v := BitVec.ofNat 32 head) (rn := .x12) (rt := .x9)
        (dq := .own 1) (rb := rb1) (by decide) (by decide) (by decide)
        (by change 0x1030000#64 + 0x8dc#64 = gQHeadAddr; decide))
      mt_splitl []; · mt_apply (cwWord 42 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hqh]; · mt_exact hqh
      mt_intro hR hqh
      let rb2 : MachineRegs := { rb1 with x9 := (BitVec.ofNat 32 head).zeroExtend 64 }
      -- 0x1010584..0x1010588 (insns 43..44): sub w8, w8, #1; mov x0, x19
      have hsubQ : BitVec.ofNat 32 (idx :: q').length - 1#32 = BitVec.ofNat 32 q'.length := by
        have hqle' : q'.length + 1 ≤ 8 := by simpa only [List.length_cons] using hqle
        simp only [List.length_cons]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show q'.length + 1 < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show q'.length < 2 ^ 32 by omega)]
        omega
      let rb3 : MachineRegs :=
        { rb2 with x8 := (BitVec.ofNat 32 q'.length).zeroExtend 64, x0 := gQMuAddr }
      have hseq2 : evalPureSeq consumerWorkerPc consumerWorkerWords 43 2 rb2 = some (0x101058c#64, rb3) := by
        let r2a : MachineRegs := { rb2 with x8 := (BitVec.ofNat 32 q'.length).zeroExtend 64 }
        refine evalPureSeq_cons (rb1 := r2a) rfl
          (by rw [evalWord_subImm32 (rd := .x8) (rn := .x8) (imm := 1#12) (by decide)]
              have : (rb2.readReg64 .x8).truncate 32 - 1#32 = BitVec.ofNat 32 q'.length := by
                change rb.x8.truncate 32 - 1#32 = _
                rw [hx8]
                have htr : ((BitVec.ofNat 32 (idx :: q').length).zeroExtend 64).truncate 32 =
                    BitVec.ofNat 32 (idx :: q').length := by bv_omega
                rw [htr, hsubQ]
              change some (0x1010588#64, rb2.writeReg32 .x8 ((rb2.readReg64 .x8).truncate 32 - 1#32)) = _
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_mov64 (rd := .x0) (rm := .x19) (by decide)]
        have : r2a.readReg64 .x19 = gQMuAddr := hregs.2.1
        rw [this]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 43 2 (by decide) hseq2)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x101058c (insn 45): str w8, [x25, #0x844]
      mt_apply (wpStop_str32_off (pc := 0x101058c#64) (ea := gQCountAddr) (off := 0x844#64)
        (word := 0xb9084728#32) (old := BitVec.ofNat 32 (idx :: q').length) (rn := .x25) (rt := .x8)
        (rb := rb3) (r := none) (by decide) (by decide) (by decide)
        (by change rb.x25 + 0x844#64 = _; rw [hregs.2.2.2.2.2.1]; decide))
      mt_splitl []; · mt_apply (cwWord 45 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hqc]; · mt_exact hqc
      mt_intro hR hM hqc
      have hqcRew : ptsTo32 (Extra := Extra) gQCountAddr (.own 1) ((rb3.readReg64 .x8).truncate 32) ⊢
          ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q'.length) := by
        have : (rb3.readReg64 .x8).truncate 32 = BitVec.ofNat 32 q'.length := by
          change ((BitVec.ofNat 32 q'.length).zeroExtend 64).truncate 32 = _; bv_omega
        rw [this]
      mt_apply (entails_cut hqcRew); mt_splitl [hqc]; · mt_exact hqc
      mt_intro hqc
      -- 0x1010590..0x1010598 (insns 46..48): add x11, x11, x9, lsl #4; add w10, w9, #1; cmp w10, #8
      have hslotOff : ((BitVec.ofNat 32 head).zeroExtend 64) <<< 4 = BitVec.ofNat 64 (16 * head) := by
        rcases (show head = 0 ∨ head = 1 ∨ head = 2 ∨ head = 3 ∨ head = 4 ∨ head = 5 ∨ head = 6 ∨ head = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hheadAdd1 : BitVec.ofNat 32 head + 1#32 = BitVec.ofNat 32 (head + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      let rb4 : MachineRegs :=
        { rb3 with
          x11 := gQAddr + BitVec.ofNat 64 (16 * head)
          x10 := (BitVec.ofNat 32 (head + 1)).zeroExtend 64
          pstate := subPState (BitVec.ofNat 32 (head + 1)) 8#32 }
      have hseq3 : evalPureSeq consumerWorkerPc consumerWorkerWords 46 3 rb3 = some (0x101059c#64, rb4) := by
        let r3a : MachineRegs := { rb3 with x11 := gQAddr + BitVec.ofNat 64 (16 * head) }
        let r3b : MachineRegs := { r3a with x10 := (BitVec.ofNat 32 (head + 1)).zeroExtend 64 }
        refine evalPureSeq_cons (rb1 := r3a) rfl
          (by rw [evalWord_addShift64 (rd := .x11) (rn := .x11) (rm := .x9) (amt := 4) (by decide) (by omega)]
              change some (0x1010594#64, rb3.writeReg64 .x11 (gQAddr + (((BitVec.ofNat 32 head).zeroExtend 64) <<< 4))) = _
              rw [hslotOff]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r3b) rfl
          (by rw [evalWord_addImm32 (rd := .x10) (rn := .x9) (imm := 1#12) (by decide)]
              have htr : ((BitVec.ofNat 32 head).zeroExtend 64).truncate 32 = BitVec.ofNat 32 head := by bv_omega
              change some (0x1010598#64, r3a.writeReg32 .x10 ((((BitVec.ofNat 32 head).zeroExtend 64).truncate 32) + 1#32)) = _
              rw [htr, hheadAdd1]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_cmpImm32 (rn := .x10) (imm := 8#12) (by decide)]
        have htr : ((BitVec.ofNat 32 (head + 1)).zeroExtend 64).truncate 32 = BitVec.ofNat 32 (head + 1) := by bv_omega
        change some (0x101059c#64, r3b.setPState (subPState (((BitVec.ofNat 32 (head + 1)).zeroExtend 64).truncate 32) 8#32)) = _
        rw [htr]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 46 3 (by decide) hseq3)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- Focus ptsToRing at ⟨head, hhead⟩
      mt_apply (entails_cut (ptsToRing_focus arr ⟨head, hhead⟩))
      mt_splitl [harr]; · mt_exact harr
      mt_intro ⟨hSlot, hRingBack⟩
      have hSlotOpen : ptsToSlot (Extra := Extra) head (arr ⟨head, hhead⟩).1 (arr ⟨head, hhead⟩).2 ⊢
          iprop(ptsTo64 (gQAddr + BitVec.ofNat 64 (16 * head)) (.own 1) (gDataAddr + BitVec.ofNat 64 (chunkOff idx)) ∗
                ptsTo64 (gQAddr + BitVec.ofNat 64 (16 * head) + 8#64) (.own 1) (BitVec.ofNat 64 (chunkLen dataBytes.length idx))) := by
        rw [harrHead]; unfold ptsToSlot
        have ha8 : gQAddr + BitVec.ofNat 64 (16 * head) + 8#64 = gQAddr + BitVec.ofNat 64 (16 * head + 8) := by
          rw [BitVec.ofNat_add]; bv_omega
        rw [ha8]
      mt_apply (entails_cut hSlotOpen); mt_splitl [hSlot]; · mt_exact hSlot
      mt_intro ⟨hSl0, hSl8⟩
      -- 0x101059c (insn 49): ldp x23, x24, [x11]
      mt_apply (wpStop_ldp64_off (pc := 0x101059c#64) (ea := gQAddr + BitVec.ofNat 64 (16 * head)) (off := 0#64)
        (word := 0xa9406177#32)
        (v1 := gDataAddr + BitVec.ofNat 64 (chunkOff idx))
        (v2 := BitVec.ofNat 64 (chunkLen dataBytes.length idx))
        (rn := .x11) (rt1 := .x23) (rt2 := .x24)
        (dq := .own 1) (rb := rb4) (by decide) (by decide) (fun h => by cases h)
        (by change gQAddr + BitVec.ofNat 64 (16 * head) + 0#64 = _; exact BitVec.add_zero _))
      mt_splitl []; · mt_apply (cwWord 49 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hSl0]; · mt_exact hSl0
      mt_splitl [hSl8]; · mt_exact hSl8
      mt_intro hR hSl0 hSl8
      have hSlotClose :
          iprop(ptsTo64 (Extra := Extra) (gQAddr + BitVec.ofNat 64 (16 * head)) (.own 1) (gDataAddr + BitVec.ofNat 64 (chunkOff idx)) ∗
                ptsTo64 (gQAddr + BitVec.ofNat 64 (16 * head) + 8#64) (.own 1) (BitVec.ofNat 64 (chunkLen dataBytes.length idx))) ⊢
            ptsToSlot head (arr ⟨head, hhead⟩).1 (arr ⟨head, hhead⟩).2 := by
        rw [harrHead]; unfold ptsToSlot
        have ha8 : gQAddr + BitVec.ofNat 64 (16 * head) + 8#64 = gQAddr + BitVec.ofNat 64 (16 * head + 8) := by
          rw [BitVec.ofNat_add]; bv_omega
        rw [ha8]
      mt_apply (entails_cut hSlotClose); mt_splitl [hSl0, hSl8]; · mt_frame
      mt_intro hSlotBack
      mt_specialize hRingBack with %(arr ⟨head, hhead⟩).1 %(arr ⟨head, hhead⟩).2 hSlotBack
      have hRingEq : ptsToRing (Extra := Extra) (ringUpdate arr ⟨head, hhead⟩ ((arr ⟨head, hhead⟩).1, (arr ⟨head, hhead⟩).2)) ⊢
          ptsToRing arr := by
        have hfun : ringUpdate arr ⟨head, hhead⟩ ((arr ⟨head, hhead⟩).1, (arr ⟨head, hhead⟩).2) = arr := by
          funext j
          by_cases hjeq : j = ⟨head, hhead⟩
          · subst hjeq; simp [ringUpdate_self]
          · exact ringUpdate_ne arr _ hjeq
        rw [hfun]
      mt_apply (entails_cut hRingEq); mt_splitl [hRingBack]; · mt_exact hRingBack
      mt_intro harr
      let rb5 : MachineRegs :=
        { rb4 with
          x23 := gDataAddr + BitVec.ofNat 64 (chunkOff idx)
          x24 := BitVec.ofNat 64 (chunkLen dataBytes.length idx) }
      -- 0x10105a0 (insn 50): csinc w9, wzr, w9, eq
      have hcsinc : (if ConditionHolds .EQ rb5.pstate = true then 0#32 else BitVec.ofNat 32 head + 1#32) =
          BitVec.ofNat 32 ((head + 1) % 8) := by
        change (if ConditionHolds .EQ (subPState (BitVec.ofNat 32 (head + 1)) 8#32) = true then
            0#32 else BitVec.ofNat 32 head + 1#32) = _
        rcases (show head = 0 ∨ head = 1 ∨ head = 2 ∨ head = 3 ∨ head = 4 ∨ head = 5 ∨ head = 6 ∨ head = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      let rb6 : MachineRegs := { rb5 with x9 := (BitVec.ofNat 32 ((head + 1) % 8)).zeroExtend 64 }
      have hev50 : evalPureWord? 0x10105a0#64 0x1a8907e9#32 rb5 = some (0x10105a4#64, rb6) := by
        rw [evalWord_csinc32 (rd := .x9) (rn := .xzr) (rm := .x9) (cc := .EQ) (by decide)]
        have htr : ((BitVec.ofNat 32 head).zeroExtend 64).truncate 32 = BitVec.ofNat 32 head := by bv_omega
        change some (0x10105a4#64, rb5.writeReg32 .x9
          (if ConditionHolds .EQ rb5.pstate = true then 0#32
           else (((BitVec.ofNat 32 head).zeroExtend 64).truncate 32) + 1#32)) = _
        rw [htr, hcsinc]; rfl
      mt_apply (wpStop_pure_step (pc := 0x10105a0#64) (pc' := 0x10105a4#64)
        (word := 0x1a8907e9#32) (rb := rb5) (rb' := rb6) (by decide) hev50)
      mt_splitl []; · mt_apply (cwWord 50 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x10105a4 (insn 51): str w9, [x12, #0x8dc]
      mt_apply (wpStop_str32_off (pc := 0x10105a4#64) (ea := gQHeadAddr) (off := 0x8dc#64)
        (word := 0xb908dd89#32) (old := BitVec.ofNat 32 head) (rn := .x12) (rt := .x9)
        (rb := rb6) (r := none) (by decide) (by decide) (by decide)
        (by change 0x1030000#64 + 0x8dc#64 = gQHeadAddr; decide))
      mt_splitl []; · mt_apply (cwWord 51 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hqh]; · mt_exact hqh
      mt_intro hR hM hqh
      have hqhRew : ptsTo32 (Extra := Extra) gQHeadAddr (.own 1) ((rb6.readReg64 .x9).truncate 32) ⊢
          ptsTo32 gQHeadAddr (.own 1) (BitVec.ofNat 32 ((head + 1) % 8)) := by
        have : (rb6.readReg64 .x9).truncate 32 = BitVec.ofNat 32 ((head + 1) % 8) := by
          change ((BitVec.ofNat 32 ((head + 1) % 8)).zeroExtend 64).truncate 32 = _; bv_omega
        rw [this]
      mt_apply (entails_cut hqhRew); mt_splitl [hqh]; · mt_exact hqh
      mt_intro hqh
      -- Ghost update: cons_pop_ghost!
      mt_apply (wpStop_fupd_cut (cons_pop_ghost g dataBytes cid k idx (done0 := done0) (done1 := done1)
        hhead htail hqle hteq hm hbal))
      mt_splitl [hqh, hqt, hqc, hpd, harr, hqs, hp0, hp1, hc0, hc1, hd0, hd1, hall, hPop]
      · mt_splitl []; · mt_exact hFin
        mt_frame
      mt_intro ⟨hQnew, ⟨hPop', hRemEl⟩⟩
      -- 0x10105a8 (insn 52): bl mt_mutex_unlock
      let rb7 : MachineRegs := { rb6 with x30 := 0x10105ac#64 }
      mt_apply (wpStop_pure_step (pc := 0x10105a8#64) (pc' := mutexUnlockPc)
        (word := 0x97ffff25#32) (rb := rb6) (rb' := rb7) (by decide)
        (by rw [evalWord_bl (off := mutexUnlockPc - 0x10105a8#64) (by decide)]; rfl))
      mt_splitl []; · mt_apply (cwWord 52 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (rt.mutex_unlock_spec (N := nQMu) (E := ⊤) (pc := mutexUnlockPc) (m := gQMuAddr)
        (R := QInv g dataBytes.length nchunks) (rb := rb7) (r := none) rfl (Namespace.sub_top nQMu) rfl)
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hQMu
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hQnew]; · mt_exact hQnew
      mt_intro hR hM
      -- 0x10105ac..0x10105b4 (insns 53..55): nop; adr x0, g_not_full; bl mt_cond_signal
      let rb8 : MachineRegs := { rb7 with x0 := gNotFullAddr, x30 := 0x10105b8#64 }
      have hseq4 : evalPureSeq consumerWorkerPc consumerWorkerWords 53 3 rb7 = some (condSignalPc, rb8) := by
        let r4a : MachineRegs := { rb7 with x0 := gNotFullAddr }
        refine evalPureSeq_cons (rb1 := rb7) rfl (evalWord_nop (by decide)) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r4a) rfl
          (by rw [evalWord_adr (rd := .x0) (off := gNotFullAddr - 0x10105b0#64) (by decide)]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_bl (off := condSignalPc - 0x10105b4#64) (by decide)]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 53 3 (by decide) hseq4)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (rt.cond_signal_spec (N_c := nNotFull) (E := ⊤) (pc := condSignalPc)
        (c := gNotFullAddr) (rb := rb8) (r := none) rfl (Namespace.sub_top nNotFull) rfl)
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hNF
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_intro %rb9 %hpr9 hR hM
      have hregs9 : ConsumerRegsOk spF rb9 := consumerRegsOk_of_callee (a := rb8) hregs hpr9
      have hx23_9 : rb9.x23 = gDataAddr + BitVec.ofNat 64 (chunkOff idx) := hpr9.2.2.2.2.1
      have hx24_9 : rb9.x24 = BitVec.ofNat 64 (chunkLen dataBytes.length idx) := hpr9.2.2.2.2.2.1
      -- 0x10105b8..0x10105c4 (insns 56..59): add x2, sp, #8; mov x3, sp; mov x0, x23; mov x1, x24
      let rb10 : MachineRegs :=
        { rb9 with
          x2 := spF + 8#64
          x3 := spF
          x0 := gDataAddr + BitVec.ofNat 64 (chunkOff idx)
          x1 := BitVec.ofNat 64 (chunkLen dataBytes.length idx) }
      have hseq5 : evalPureSeq consumerWorkerPc consumerWorkerWords 56 4 rb9 = some (0x10105c8#64, rb10) := by
        let r5a : MachineRegs := { rb9 with x2 := spF + 8#64 }
        let r5b : MachineRegs := { r5a with x3 := spF }
        let r5c : MachineRegs := { r5b with x0 := gDataAddr + BitVec.ofNat 64 (chunkOff idx) }
        refine evalPureSeq_cons (rb1 := r5a) rfl
          (by rw [evalWord_addImm64 (rd := .x2) (rn := .sp) (imm := 8#12) (sh := false) (by decide)]
              change some (0x10105bc#64, rb9.writeReg64 .x2 (rb9.sp + 8#64)) = _
              rw [hregs9.1]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r5b) rfl
          (by rw [evalWord_addImm64 (rd := .x3) (rn := .sp) (imm := 0#12) (sh := false) (by decide)]
              change some (0x10105c0#64, r5a.writeReg64 .x3 (rb9.sp + 0#64)) = _
              rw [hregs9.1, BitVec.add_zero]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r5c) rfl
          (by rw [evalWord_mov64 (rd := .x0) (rm := .x23) (by decide)]
              have : r5b.readReg64 .x23 = gDataAddr + BitVec.ofNat 64 (chunkOff idx) := hx23_9
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_mov64 (rd := .x1) (rm := .x24) (by decide)]
        have : r5c.readReg64 .x24 = BitVec.ofNat 64 (chunkLen dataBytes.length idx) := hx24_9
        rw [this]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 56 4 (by decide) hseq5)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x10105c8 (insn 60): stp xzr, xzr, [sp]
      mt_apply (wpStop_stp64_off (pc := 0x10105c8#64) (ea := spF) (off := 0#64)
        (word := 0xa9007fff#32) (old1 := ox) (old2 := os) (rn := .sp) (rt1 := .xzr) (rt2 := .xzr)
        (rb := rb10) (r := none) (by decide) (by decide)
        (fun _ => by change rb9.sp.toNat % 16 = 0; rw [hregs9.1]; exact hsp16)
        (by change rb9.sp + 0#64 = _; rw [hregs9.1, BitVec.add_zero]))
      mt_splitl []; · mt_apply (cwWord 60 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hLocX]; · mt_exact hLocX
      mt_splitl [hLocS]; · mt_exact hLocS
      mt_intro hR hM hLocX hLocS
      -- 0x10105cc (insn 61): bl summarize_bytes
      let rb11 : MachineRegs := { rb10 with x30 := 0x10105d0#64 }
      mt_apply (wpStop_pure_step (pc := 0x10105cc#64) (pc' := summarizeBytesPc)
        (word := 0x97ffff69#32) (rb := rb10) (rb' := rb11) (by decide)
        (by rw [evalWord_bl (off := summarizeBytesPc - 0x10105cc#64) (by decide)]; rfl))
      mt_splitl []; · mt_apply (cwWord 61 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- Split persistent g_data into chunkSlice dataBytes idx
      have hChunkSlice : ptsToBytes (Extra := Extra) gDataAddr .discard dataBytes ⊢
          ptsToBytes (gDataAddr + BitVec.ofNat 64 (chunkOff idx)) .discard (chunkSlice dataBytes idx) := by
        have hmid := ptsToBytes_split_mid (Extra := Extra) (addr := gDataAddr) (dq := .discard)
          (bs := dataBytes) (off := chunkOff idx) (n := chunkLen dataBytes.length idx)
          (chunkOff_add_len_le dataBytes.length idx hidxLt) (by omega)
        have heq : (dataBytes.drop (chunkOff idx)).take (chunkLen dataBytes.length idx) =
            chunkSlice dataBytes idx := by
          rw [chunkSlice_eq_take256]
          dsimp only [chunkOff, chunkLen]
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop]; omega
          · intro i h1 h2; simp only [List.getElem_take, List.getElem_drop]
        rwa [heq] at hmid
      have hcsLen : (chunkSlice dataBytes idx).length = chunkLen dataBytes.length idx :=
        chunkSlice_length dataBytes idx
      mt_apply (summarize_bytes_spec (buf := gDataAddr + BitVec.ofNat 64 (chunkOff idx))
        (outSum := spF + 8#64) (outXor := spF) (oldSum := 0#64) (oldXor := 0#64)
        (dq := .discard) (bs := chunkSlice dataBytes idx) (rb := rb11) (r := none)
        (by rw [hcsLen]; dsimp only [chunkLen]; omega)
        rfl (by change BitVec.ofNat 64 (chunkLen dataBytes.length idx) = _; rw [hcsLen]) rfl rfl)
      mt_splitl []; · mt_exact hSumCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl []; · mt_apply hChunkSlice; mt_exact hData
      mt_splitl [hLocS]; · mt_exact hLocS
      mt_splitl [hLocX]; · mt_exact hLocX
      mt_intro %rb12 %hpr12 hR hM _ hLocS hLocX
      have hregs12 : ConsumerRegsOk spF rb12 := consumerRegsOk_of_callee (a := rb11) hregs9 hpr12
      have hx24_12 : rb12.x24 = BitVec.ofNat 64 (chunkLen dataBytes.length idx) :=
        hpr12.2.2.2.2.2.1.trans hx24_9
      -- 0x10105d0..0x10105d4 (insns 62..63): mov x0, x22; bl mt_mutex_lock
      let rb13 : MachineRegs := { rb12 with x0 := gResMuAddr, x30 := 0x10105d8#64 }
      have hseq6 : evalPureSeq consumerWorkerPc consumerWorkerWords 62 2 rb12 = some (mutexLockPc, rb13) := by
        let r6a : MachineRegs := { rb12 with x0 := gResMuAddr }
        refine evalPureSeq_cons (rb1 := r6a) rfl
          (by rw [evalWord_mov64 (rd := .x0) (rm := .x22) (by decide)]
              have : rb12.readReg64 .x22 = gResMuAddr := hregs12.2.2.2.2.1
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_bl (off := mutexLockPc - 0x10105d4#64) (by decide)]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 62 2 (by decide) hseq6)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (rt.mutex_lock_spec (N := nResMu) (E := ⊤) (pc := mutexLockPc) (m := gResMuAddr)
        (R := ResInv g dataBytes) (rb := rb13) (r := none) rfl (Namespace.sub_top nResMu) rfl)
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hResMu
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_intro %rb14 %hpr14 hR hM hRes
      have hregs14 : ConsumerRegsOk spF rb14 := consumerRegsOk_of_callee (a := rb13) hregs12 hpr14
      have hx24_14 : rb14.x24 = BitVec.ofNat 64 (chunkLen dataBytes.length idx) :=
        hpr14.2.2.2.2.2.1.trans hx24_12
      -- Open ResInv with hRemEl
      mt_apply (entails_cut (resInv_open_for_accum g dataBytes idx))
      mt_splitl [hRes, hRemEl]; · mt_frame
      mt_intro hResO
      mt_cases hResO as ⟨%D, hResO⟩; mt_cases hResO as ⟨%a0, hResO⟩; mt_cases hResO as ⟨%a1, hResO⟩
      mt_cases hResO as ⟨%hRp, ⟨hauth, ⟨hRemEl, ⟨ha0, ⟨ha1, ⟨htc, ⟨htb, ⟨hts, htx⟩⟩⟩⟩⟩⟩⟩⟩
      -- 0x10105d8 (insn 64): ldr x8, [x29, #0x8e8]
      mt_apply (wpStop_ldr64_any (pc := 0x10105d8#64) (ea := gTotChunksAddr) (off := 0x8e8#64)
        (word := 0xf94477a8#32) (v := BitVec.ofNat 64 D.length) (rn := .x29) (rt := .x8)
        (dq := .own 1) (rb := rb14) (by decide) (by decide) (fun h => by cases h)
        (by change rb14.x29 + 0x8e8#64 = _; rw [hregs14.2.2.2.2.2.2.2.2.2]; decide))
      mt_splitl []; · mt_apply (cwWord 64 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [htc]; · mt_exact htc
      mt_intro hR htc
      let rb15 : MachineRegs := { rb14 with x8 := BitVec.ofNat 64 D.length }
      -- 0x10105dc (insn 65): ldr x9, [x27, #0x8f0]
      mt_apply (wpStop_ldr64_any (pc := 0x10105dc#64) (ea := gTotBytesAddr) (off := 0x8f0#64)
        (word := 0xf9447b69#32) (v := BitVec.ofNat 64 (listBytesLen dataBytes D)) (rn := .x27) (rt := .x9)
        (dq := .own 1) (rb := rb15) (by decide) (by decide) (fun h => by cases h)
        (by change rb14.x27 + 0x8f0#64 = _; rw [hregs14.2.2.2.2.2.2.2.1]; decide))
      mt_splitl []; · mt_apply (cwWord 65 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [htb]; · mt_exact htb
      mt_intro hR htb
      let rb16 : MachineRegs := { rb15 with x9 := BitVec.ofNat 64 (listBytesLen dataBytes D) }
      -- 0x10105e0 (insn 66): mov x0, x22
      let rb17 : MachineRegs := { rb16 with x0 := gResMuAddr }
      mt_apply (wpStop_pure_step (pc := 0x10105e0#64) (pc' := 0x10105e4#64)
        (word := 0xaa1603e0#32) (rb := rb16) (rb' := rb17) (by decide)
        (by rw [evalWord_mov64 (rd := .x0) (rm := .x22) (by decide)]
            have : rb16.readReg64 .x22 = gResMuAddr := hregs14.2.2.2.2.1
            rw [this]; rfl))
      mt_splitl []; · mt_apply (cwWord 66 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x10105e4 (insn 67): ldp x12, x10, [sp]
      mt_apply (wpStop_ldp64_off (pc := 0x10105e4#64) (ea := spF) (off := 0#64)
        (word := 0xa9402bec#32)
        (v1 := xorBytes (chunkSlice dataBytes idx))
        (v2 := sumBytes (chunkSlice dataBytes idx))
        (rn := .sp) (rt1 := .x12) (rt2 := .x10)
        (dq := .own 1) (rb := rb17) (by decide) (by decide)
        (fun _ => by change rb14.sp.toNat % 16 = 0; rw [hregs14.1]; exact hsp16)
        (by change rb14.sp + 0#64 = _; rw [hregs14.1, BitVec.add_zero]))
      mt_splitl []; · mt_apply (cwWord 67 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hLocX]; · mt_exact hLocX
      mt_splitl [hLocS]; · mt_exact hLocS
      mt_intro hR hLocX hLocS
      let rb18 : MachineRegs :=
        { rb17 with x12 := xorBytes (chunkSlice dataBytes idx), x10 := sumBytes (chunkSlice dataBytes idx) }
      -- 0x10105e8 (insn 68): ldr x11, [x21, #0x8f8]
      mt_apply (wpStop_ldr64_any (pc := 0x10105e8#64) (ea := gTotSumAddr) (off := 0x8f8#64)
        (word := 0xf9447eab#32) (v := listBytesSum dataBytes D) (rn := .x21) (rt := .x11)
        (dq := .own 1) (rb := rb18) (by decide) (by decide) (fun h => by cases h)
        (by change rb14.x21 + 0x8f8#64 = _; rw [hregs14.2.2.2.1]; decide))
      mt_splitl []; · mt_apply (cwWord 68 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hts]; · mt_exact hts
      mt_intro hR hts
      let rb19 : MachineRegs := { rb18 with x11 := listBytesSum dataBytes D }
      -- 0x10105ec (insn 69): ldr x13, [x28, #0x900]
      mt_apply (wpStop_ldr64_any (pc := 0x10105ec#64) (ea := gTotXorAddr) (off := 0x900#64)
        (word := 0xf944838d#32) (v := listBytesXor dataBytes D) (rn := .x28) (rt := .x13)
        (dq := .own 1) (rb := rb19) (by decide) (by decide) (fun h => by cases h)
        (by change rb14.x28 + 0x900#64 = _; rw [hregs14.2.2.2.2.2.2.2.2.1]; decide))
      mt_splitl []; · mt_apply (cwWord 69 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [htx]; · mt_exact htx
      mt_intro hR htx
      let rb20 : MachineRegs := { rb19 with x13 := listBytesXor dataBytes D }
      -- 0x10105f0..0x10105f4 (insns 70..71): add x8, x8, #1; add x9, x9, x24
      let rb21 : MachineRegs :=
        { rb20 with
          x8 := BitVec.ofNat 64 D.length + 1#64
          x9 := BitVec.ofNat 64 (listBytesLen dataBytes D) + BitVec.ofNat 64 (chunkLen dataBytes.length idx) }
      have hseq7 : evalPureSeq consumerWorkerPc consumerWorkerWords 70 2 rb20 = some (0x10105f8#64, rb21) := by
        let r7a : MachineRegs := { rb20 with x8 := BitVec.ofNat 64 D.length + 1#64 }
        refine evalPureSeq_cons (rb1 := r7a) rfl
          (by rw [evalWord_addImm64 (rd := .x8) (rn := .x8) (imm := 1#12) (sh := false) (by decide)]; rfl)
          (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_addShift64 (rd := .x9) (rn := .x9) (rm := .x24) (amt := 0) (by decide) (by omega)]
        have h24 : r7a.readReg64 .x24 = BitVec.ofNat 64 (chunkLen dataBytes.length idx) := hx24_14
        rw [h24, BitVec.shiftLeft_zero]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 70 2 (by decide) hseq7)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x10105f8 (insn 72): str x8, [x29, #0x8e8]
      mt_apply (wpStop_str64_off (pc := 0x10105f8#64) (ea := gTotChunksAddr) (off := 0x8e8#64)
        (word := 0xf90477a8#32) (old := BitVec.ofNat 64 D.length) (rn := .x29) (rt := .x8)
        (rb := rb21) (r := none) (by decide) (by decide) (by decide)
        (by change rb14.x29 + 0x8e8#64 = _; rw [hregs14.2.2.2.2.2.2.2.2.2]; decide))
      mt_splitl []; · mt_apply (cwWord 72 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [htc]; · mt_exact htc
      mt_intro hR hM htc
      -- 0x10105fc (insn 73): add x8, x11, x10
      let rb22 : MachineRegs := { rb21 with x8 := listBytesSum dataBytes D + sumBytes (chunkSlice dataBytes idx) }
      mt_apply (wpStop_pure_step (pc := 0x10105fc#64) (pc' := 0x1010600#64)
        (word := 0x8b0a0168#32) (rb := rb21) (rb' := rb22) (by decide)
        (by rw [evalWord_addShift64 (rd := .x8) (rn := .x11) (rm := .x10) (amt := 0) (by decide) (by omega),
              BitVec.shiftLeft_zero]; rfl))
      mt_splitl []; · mt_apply (cwWord 73 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x1010600 (insn 74): str x9, [x27, #0x8f0]
      mt_apply (wpStop_str64_off (pc := 0x1010600#64) (ea := gTotBytesAddr) (off := 0x8f0#64)
        (word := 0xf9047b69#32) (old := BitVec.ofNat 64 (listBytesLen dataBytes D)) (rn := .x27) (rt := .x9)
        (rb := rb22) (r := none) (by decide) (by decide) (by decide)
        (by change rb14.x27 + 0x8f0#64 = _; rw [hregs14.2.2.2.2.2.2.2.1]; decide))
      mt_splitl []; · mt_apply (cwWord 74 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [htb]; · mt_exact htb
      mt_intro hR hM htb
      -- 0x1010604 (insn 75): eor x9, x13, x12
      let rb23 : MachineRegs := { rb22 with x9 := listBytesXor dataBytes D ^^^ xorBytes (chunkSlice dataBytes idx) }
      mt_apply (wpStop_pure_step (pc := 0x1010604#64) (pc' := 0x1010608#64)
        (word := 0xca0c01a9#32) (rb := rb22) (rb' := rb23) (by decide)
        (by rw [evalWord_eorShift64 (rd := .x9) (rn := .x13) (rm := .x12) (by decide)]; rfl))
      mt_splitl []; · mt_apply (cwWord 75 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x1010608 (insn 76): str x8, [x21, #0x8f8]
      mt_apply (wpStop_str64_off (pc := 0x1010608#64) (ea := gTotSumAddr) (off := 0x8f8#64)
        (word := 0xf9047ea8#32) (old := listBytesSum dataBytes D) (rn := .x21) (rt := .x8)
        (rb := rb23) (r := none) (by decide) (by decide) (by decide)
        (by change rb14.x21 + 0x8f8#64 = _; rw [hregs14.2.2.2.1]; decide))
      mt_splitl []; · mt_apply (cwWord 76 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hts]; · mt_exact hts
      mt_intro hR hM hts
      -- 0x101060c (insn 77): str x9, [x28, #0x900]
      mt_apply (wpStop_str64_off (pc := 0x101060c#64) (ea := gTotXorAddr) (off := 0x900#64)
        (word := 0xf9048389#32) (old := listBytesXor dataBytes D) (rn := .x28) (rt := .x9)
        (rb := rb23) (r := none) (by decide) (by decide) (by decide)
        (by change rb14.x28 + 0x900#64 = _; rw [hregs14.2.2.2.2.2.2.2.2.1]; decide))
      mt_splitl []; · mt_apply (cwWord 77 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [htx]; · mt_exact htx
      mt_intro hR hM htx
      -- Ghost update: resInv_close_after_accum!
      mt_apply (wpStop_fupd_cut (resInv_close_after_accum g dataBytes cid k idx
        hRp.1 hRp.2.1 hRp.2.2.1 hRp.2.2.2.1 hRp.2.2.2.2.1 hRp.2.2.2.2.2))
      mt_splitl [hauth, hRemEl, ha0, ha1, htc, htb, hts, htx, hAcc]
      · mt_splitl []; · mt_exact hFin
        mt_frame
      mt_intro ⟨hResNew, hAcc'⟩
      -- 0x1010610 (insn 78): bl mt_mutex_unlock
      let rb24 : MachineRegs := { rb23 with x30 := 0x1010614#64 }
      mt_apply (wpStop_pure_step (pc := 0x1010610#64) (pc' := mutexUnlockPc)
        (word := 0x97ffff0b#32) (rb := rb23) (rb' := rb24) (by decide)
        (by rw [evalWord_bl (off := mutexUnlockPc - 0x1010610#64) (by decide)]; rfl))
      mt_splitl []; · mt_apply (cwWord 78 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (rt.mutex_unlock_spec (N := nResMu) (E := ⊤) (pc := mutexUnlockPc) (m := gResMuAddr)
        (R := ResInv g dataBytes) (rb := rb24) (r := none) rfl (Namespace.sub_top nResMu) rfl)
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hResMu
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hResNew]; · mt_exact hResNew
      mt_intro hR hM
      -- 0x1010614 (insn 79): b 0x1010524 (strips ▷ from hNext!)
      mt_apply (wpStop_pure_step_later (pc := 0x1010614#64) (pc' := 0x1010524#64)
        (word := 0x17ffffc4#32) (rb := rb24) (rb' := rb24) (by decide)
        (by rw [evalWord_b (off := 0x1010524#64 - 0x1010614#64) (by decide)]; rfl))
      mt_splitl []; · mt_apply (cwWord 79 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_next
      mt_intro hR
      mt_specialize hNext with %rb24 %(xorBytes (chunkSlice dataBytes idx)) %(sumBytes (chunkSlice dataBytes idx))
      mt_apply (pure_cut (show ConsumerRegsOk spF rb24 from hregs14))
      mt_intro hregs24
      mt_specialize hNext with hregs24 hR hM hStk hLocX hLocS hFrame hWgTok hPop' hAcc'
      mt_exact hNext
  · -- Exit branch: w9 = 1, q.length = 0, doneCnt ≥ 2
    -- 0x1010570 (insn 38): cbnz w9, 0x1010618 (taken!)
    mt_apply (wpStop_pure_step (pc := 0x1010570#64) (pc' := 0x1010618#64)
      (word := 0x35000549#32) (rb := rb) (rb' := rb) (by decide)
      (by rw [evalWord_cbnz32 (rt := .x9) (off := 0x1010618#64 - 0x1010570#64) (by decide)]
          have : ((rb.readReg64 .x9).truncate 32 ≠ 0#32) = True := eq_true (by
            change rb.x9.truncate 32 ≠ 0#32; rw [hx9]; decide)
          simp only [this, ↓reduceIte]; rfl))
    mt_splitl []; · mt_apply (cwWord 38 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- Ghost update: cons_done_ghost!
    mt_apply (wpStop_fupd_cut (cons_done_ghost g dataBytes (done0 := done0) (done1 := done1)
      hhead htail hq0 hteq hm hbal hdoneGe))
    mt_splitl [hqh, hqt, hqc, hpd, harr, hqs, hp0, hp1, hc0, hc1, hd0, hd1, hall]
    · mt_splitl []; · mt_exact hFin
      mt_frame
    mt_intro ⟨hQnew, hAll⟩
    mt_apply (consumer_epilogue rt (g := g) (γWg := γWg) cid dataBytes.length nchunks k
      (spF := spF) (x29s := x29s) (retPc := retPc) (rb := rb) hregs.1 hsp16)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hQMu
    mt_splitl []; · mt_exact hWg
    mt_splitl []; · mt_exact hTr
    mt_splitl []; · mt_modintro; mt_exact hExit
    mt_frame

/-! ## 4. Outer Consumer Loop (`0x1010524` .. `0x1010614`, via `mt_loeb`) -/

private theorem consumer_outer_loop
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : ProdconsGhosts} {γWg : rt.WgHandle}
    (cid : Fin 2) (dataBytes : List (BitVec 8))
    (hlen : dataBytes.length ≤ 65536)
    {spF x29s retPc : BitVec 64} (hsp16 : spF.toNat % 16 = 0)
    (k : Nat) {stkBs : List (BitVec 8)} {ox os : BitVec 64} {rb : MachineRegs}
    (hregs : ConsumerRegsOk spF rb) (hstk : stkBs.length = 32) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ∗
          codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length ((dataBytes.length + 255) / 256)) ∗
          rt.Cond nNotFull gNotFullAddr ∗
          rt.Cond nNotEmpty gNotEmptyAddr ∗
          rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          inv nFin.mask (FinalInv g dataBytes) ∗
          ptsToBytes gDataAddr .discard dataBytes ∗
          erasedTrace ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) tid rb' ∗ erasedTrace) -∗
              wpStop Program.pureMem stop tid ⊤ retPc)) ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ptsToBytes (spF - 32#64) (.own 1) stkBs ∗
          ptsTo64 spF (.own 1) ox ∗ ptsTo64 (spF + 8#64) (.own 1) os ∗
          ConsumerFrame spF x29s retPc ∗
          rt.WgWorkerTok γWg (2 + cid.val) ∗
          ghostHalf (γPopOf g cid) k ∗ ghostHalf (γAccOf g cid) k) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x1010524#64 := by
  let nchunks := (dataBytes.length + 255) / 256
  have hgen :
      iprop(□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) tid rb' ∗ erasedTrace) -∗
            wpStop Program.pureMem stop tid ⊤ retPc)) ⊢
      iprop(∀ (k0 : Nat) (rb0 : MachineRegs) (stk0 : List (BitVec 8)) (ox0 os0 : BitVec 64),
        ⌜ConsumerRegsOk spF rb0 ∧ stk0.length = 32⌝ -∗
        rt.RuntimeCode -∗
        codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords -∗
        codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords -∗
        rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length nchunks) -∗
        rt.Cond nNotFull gNotFullAddr -∗
        rt.Cond nNotEmpty gNotEmptyAddr -∗
        rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) -∗
        rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) -∗
        inv nFin.mask (FinalInv g dataBytes) -∗
        ptsToBytes gDataAddr .discard dataBytes -∗
        erasedTrace -∗
        regsOwnAt tid rb0 -∗ exclMonAt tid none -∗
        ptsToBytes (spF - 32#64) (.own 1) stk0 -∗
        ptsTo64 spF (.own 1) ox0 -∗ ptsTo64 (spF + 8#64) (.own 1) os0 -∗
        ConsumerFrame spF x29s retPc -∗
        rt.WgWorkerTok γWg (2 + cid.val) -∗
        ghostHalf (γPopOf g cid) k0 -∗ ghostHalf (γAccOf g cid) k0 -∗
        wpStop Program.pureMem stop tid ⊤ 0x1010524#64) := by
    mt_start as #hExit
    mt_loeb as hIH
    mt_intro %k0 %rb0 %stk0 %ox0 %os0 %h0 #hRT #hSumCode #hCode #hQMu #hNF #hNE #hResMu #hWg
      #hFin #hData #hTr hR hM hStk hLocX hLocS hFrame hWgTok hPop hAcc
    rcases h0 with ⟨hregs0, hstk0⟩
    -- 0x1010524..0x1010528 (insns 19..20): mov x0, x19; bl mt_mutex_lock
    let rb1 : MachineRegs := { rb0 with x0 := gQMuAddr, x30 := 0x101052c#64 }
    have hseq1 : evalPureSeq consumerWorkerPc consumerWorkerWords 19 2 rb0 = some (mutexLockPc, rb1) := by
      let r1a : MachineRegs := { rb0 with x0 := gQMuAddr }
      refine evalPureSeq_cons (rb1 := r1a) rfl
        (by rw [evalWord_mov64 (rd := .x0) (rm := .x19) (by decide)]
            have : rb0.readReg64 .x19 = gQMuAddr := hregs0.2.1
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_one rfl ?_
      rw [evalWord_bl (off := mutexLockPc - 0x1010528#64) (by decide)]; rfl
    mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 19 2 (by decide) hseq1)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (rt.mutex_lock_spec (N := nQMu) (E := ⊤) (pc := mutexLockPc) (m := gQMuAddr)
      (R := QInv g dataBytes.length nchunks) (rb := rb1) (r := none) rfl (Namespace.sub_top nQMu) rfl)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hQMu
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_intro %rb2 %hpr2 hR hM hQ
    have hregs2 : ConsumerRegsOk spF rb2 := consumerRegsOk_of_callee (a := rb1) hregs0 hpr2
    -- Open QInv
    mt_apply (entails_cut (qInv_open g dataBytes.length nchunks)); mt_splitl [hQ]; · mt_exact hQ
    mt_intro hQ
    mt_cases hQ as ⟨%head, hQ⟩; mt_cases hQ as ⟨%tail, hQ⟩
    mt_cases hQ as ⟨%arr, hQ⟩; mt_cases hQ as ⟨%q, hQ⟩
    mt_cases hQ as ⟨%done0, hQ⟩; mt_cases hQ as ⟨%done1, hQ⟩
    mt_cases hQ as ⟨%p0, hQ⟩; mt_cases hQ as ⟨%p1, hQ⟩
    mt_cases hQ as ⟨%c0, hQ⟩; mt_cases hQ as ⟨%c1, hQ⟩
    mt_cases hQ as ⟨%hQp, ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1, ⟨hd0, ⟨hd1, hall⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- 0x101052c (insn 21): ldr w8, [x25, #0x844]
    mt_apply (wpStop_ldr32_off (pc := 0x101052c#64) (ea := gQCountAddr) (off := 0x844#64)
      (word := 0xb9484728#32) (v := BitVec.ofNat 32 q.length) (rn := .x25) (rt := .x8)
      (dq := .own 1) (rb := rb2) (by decide) (by decide) (by decide)
      (by change rb2.x25 + 0x844#64 = _; rw [hregs2.2.2.2.2.2.1]; decide))
    mt_splitl []; · mt_apply (cwWord 21 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hqc]; · mt_exact hqc
    mt_intro hR hqc
    let rb3 : MachineRegs := { rb2 with x8 := (BitVec.ofNat 32 q.length).zeroExtend 64 }
    by_cases hq0 : q.length = 0
    · -- q.length = 0: cmp w8, #0; cset w9, eq (-> 1); cbnz w8 (not taken) -> 0x101053c
      let rb4 : MachineRegs := { rb3 with pstate := subPState 0#32 0#32, x9 := 1#64 }
      have hseq2 : evalPureSeq consumerWorkerPc consumerWorkerWords 22 3 rb3 = some (0x101053c#64, rb4) := by
        let r2a : MachineRegs := { rb3 with pstate := subPState 0#32 0#32 }
        refine evalPureSeq_cons (rb1 := r2a) rfl
          (by rw [evalWord_cmpImm32 (rn := .x8) (imm := 0#12) (by decide)]
              have hx8 : (rb3.readReg64 .x8).truncate 32 = 0#32 := by
                change ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 = 0#32
                rw [hq0]; decide
              change some (0x1010534#64, rb3.setPState (subPState ((rb3.readReg64 .x8).truncate 32) 0#32)) = _
              rw [hx8]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := rb4) rfl
          (by rw [evalWord_csinc32 (rd := .x9) (rn := .xzr) (rm := .xzr) (cc := .NE) (by decide)]
              have hc : ConditionHolds .NE r2a.pstate = false := by
                change ConditionHolds .NE (subPState 0#32 0#32) = false; decide
              rw [hc]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_cbnz32 (rt := .x8) (off := 0x1010570#64 - 0x1010538#64) (by decide)]
        have hne : ((rb4.readReg64 .x8).truncate 32 ≠ 0#32) = False := by
          change (((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 ≠ 0#32) = False
          rw [hq0]; decide
        simp only [hne, ↓reduceIte]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 22 3 (by decide) hseq2)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- 0x101053c (insn 25): ldr w10, [x26, #0x8d4]
      let doneCnt : Nat := (if done0 then 1 else 0) + (if done1 then 1 else 0)
      mt_apply (wpStop_ldr32_off (pc := 0x101053c#64) (ea := gProdDoneAddr) (off := 0x8d4#64)
        (word := 0xb948d74a#32) (v := BitVec.ofNat 32 doneCnt) (rn := .x26) (rt := .x10)
        (dq := .own 1) (rb := rb4) (by decide) (by decide) (by decide)
        (by change rb2.x26 + 0x8d4#64 = _; rw [hregs2.2.2.2.2.2.2.1]; decide))
      mt_splitl []; · mt_apply (cwWord 25 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hpd]; · mt_exact hpd
      mt_intro hR hpd
      let rb5 : MachineRegs := { rb4 with x10 := (BitVec.ofNat 32 doneCnt).zeroExtend 64 }
      -- 0x1010540 (insn 26): cmp w10, #1
      let rb6 : MachineRegs := { rb5 with pstate := subPState (BitVec.ofNat 32 doneCnt) 1#32 }
      have hev26 : evalPureWord? 0x1010540#64 0x7100055f#32 rb5 = some (0x1010544#64, rb6) := by
        rw [evalWord_cmpImm32 (rn := .x10) (imm := 1#12) (by decide)]
        have htr : ((BitVec.ofNat 32 doneCnt).zeroExtend 64).truncate 32 = BitVec.ofNat 32 doneCnt := by bv_omega
        change some (0x1010544#64, rb5.setPState (subPState (((BitVec.ofNat 32 doneCnt).zeroExtend 64).truncate 32) 1#32)) = _
        rw [htr]; rfl
      mt_apply (wpStop_pure_step (pc := 0x1010540#64) (pc' := 0x1010544#64)
        (word := 0x7100055f#32) (rb := rb5) (rb' := rb6) (by decide) hev26)
      mt_splitl []; · mt_apply (cwWord 26 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      by_cases hdone : doneCnt < 2
      · -- doneCnt < 2: 0x1010544 (insn 27): b.hi 0x1010570 (not taken -> 0x1010548)
        have hcond : ConditionHolds .HI rb6.pstate = false := by
          change ConditionHolds .HI (subPState (BitVec.ofNat 32 doneCnt) 1#32) = false
          have h01 : doneCnt = 0 ∨ doneCnt = 1 := by omega
          rcases h01 with h | h <;> (rw [h]; decide)
        mt_apply (wpStop_pure_step (pc := 0x1010544#64) (pc' := 0x1010548#64)
          (word := 0x54000168#32) (rb := rb6) (rb' := rb6) (by decide)
          (by rw [evalWord_bCond (cc := .HI) (off := 0x1010570#64 - 0x1010544#64) (rb := rb6) (by decide), hcond]; rfl))
        mt_splitl []; · mt_apply (cwWord 27 rfl (by decide)); mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_intro hR
        -- Repack QInv and enter consumer_wait_loop!
        mt_apply (entails_cut (qInv_close g dataBytes.length nchunks (done0 := done0) (done1 := done1) hQp))
        mt_splitl [hqh, hqt, hqc, hpd, harr, hqs, hp0, hp1, hc0, hc1, hd0, hd1, hall]; · mt_frame
        mt_intro hQback
        mt_apply (consumer_wait_loop rt (g := g) dataBytes.length nchunks
          (spF := spF) (stkBs := stk0) (rb := rb6) hregs2 hsp16 hstk0)
        mt_splitl []; · mt_exact hRT
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hQMu
        mt_splitl []; · mt_exact hNE
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hM]; · mt_exact hM
        mt_splitl [hStk]; · mt_exact hStk
        mt_splitl [hQback]; · mt_exact hQback
        mt_intro %rbW %stkW %hdW %tlW %arrW %qW %d0W %d1W %p0W %p1W %c0W %c1W %hW
          hR hM hStk hqh hqt hqc hpd harr hqs hp0 hp1 hc0 hc1 hd0 hd1 hall
        rcases hW with ⟨hregsW, hstkW, hhdW, htlW, hqleW, hteqW, hmW, hbalW, hbrW⟩
        mt_apply (consumer_step_from_570 rt (g := g) (γWg := γWg) cid dataBytes hlen
          (spF := spF) (x29s := x29s) (retPc := retPc) hsp16 k0 (stkBs := stkW)
          (ox := ox0) (os := os0) (rb := rbW) hregsW hstkW hhdW htlW hqleW hteqW hmW hbalW hbrW)
        mt_splitl []; · mt_exact hRT
        mt_splitl []; · mt_exact hSumCode
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hQMu
        mt_splitl []; · mt_exact hNF
        mt_splitl []; · mt_exact hNE
        mt_splitl []; · mt_exact hResMu
        mt_splitl []; · mt_exact hWg
        mt_splitl []; · mt_exact hFin
        mt_splitl []; · mt_exact hData
        mt_splitl []; · mt_exact hTr
        mt_splitl []; · mt_modintro; mt_exact hExit
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hM]; · mt_exact hM
        mt_splitl [hStk]; · mt_exact hStk
        mt_splitl [hLocX]; · mt_exact hLocX
        mt_splitl [hLocS]; · mt_exact hLocS
        mt_splitl [hFrame]; · mt_exact hFrame
        mt_splitl [hWgTok]; · mt_exact hWgTok
        mt_splitl [hPop]; · mt_exact hPop
        mt_splitl [hAcc]; · mt_exact hAcc
        mt_splitl [hqh]; · mt_exact hqh
        mt_splitl [hqt]; · mt_exact hqt
        mt_splitl [hqc]; · mt_exact hqc
        mt_splitl [hpd]; · mt_exact hpd
        mt_splitl [harr]; · mt_exact harr
        mt_splitl [hqs]; · mt_exact hqs
        mt_splitl [hp0]; · mt_exact hp0
        mt_splitl [hp1]; · mt_exact hp1
        mt_splitl [hc0]; · mt_exact hc0
        mt_splitl [hc1]; · mt_exact hc1
        mt_splitl [hd0]; · mt_exact hd0
        mt_splitl [hd1]; · mt_exact hd1
        mt_splitl [hall]; · mt_exact hall
        mt_next
        mt_intro %rbN %oxN %osN %hregsN hRN hMN hStkN hLocXN hLocSN hFrameN hWgTokN hPopN hAccN
        mt_specialize hIH with %(k0 + 1) %rbN %stkW %oxN %osN
        mt_apply (pure_cut (show ConsumerRegsOk spF rbN ∧ stkW.length = 32 from ⟨hregsN, hstkW⟩))
        mt_intro h0N
        mt_specialize hIH with h0N hRT hSumCode hCode hQMu hNF hNE hResMu hWg hFin hData hTr
          hRN hMN hStkN hLocXN hLocSN hFrameN hWgTokN hPopN hAccN
        mt_frame
      · -- doneCnt ≥ 2: 0x1010544 (insn 27): b.hi 0x1010570 (taken!)
        have hdoneGe : doneCnt ≥ 2 := by omega
        have hdone2 : doneCnt = 2 := by
          have : doneCnt ≤ 2 := by dsimp only [doneCnt]; cases done0 <;> cases done1 <;> simp
          omega
        have hcond : ConditionHolds .HI rb6.pstate = true := by
          change ConditionHolds .HI (subPState (BitVec.ofNat 32 doneCnt) 1#32) = true
          rw [hdone2]; decide
        mt_apply (wpStop_pure_step (pc := 0x1010544#64) (pc' := 0x1010570#64)
          (word := 0x54000168#32) (rb := rb6) (rb' := rb6) (by decide)
          (by rw [evalWord_bCond (cc := .HI) (off := 0x1010570#64 - 0x1010544#64) (rb := rb6) (by decide), hcond]; rfl))
        mt_splitl []; · mt_apply (cwWord 27 rfl (by decide)); mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_intro hR
        mt_apply (consumer_step_from_570 rt (g := g) (γWg := γWg) cid dataBytes hlen
          (spF := spF) (x29s := x29s) (retPc := retPc) hsp16 k0 (stkBs := stk0)
          (ox := ox0) (os := os0) (rb := rb6) hregs2 hstk0
          hQp.1 hQp.2.1 hQp.2.2.1 hQp.2.2.2.1 hQp.2.2.2.2.1 hQp.2.2.2.2.2
          (Or.inr ⟨hq0, hdoneGe, rfl⟩))
        mt_splitl []; · mt_exact hRT
        mt_splitl []; · mt_exact hSumCode
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hQMu
        mt_splitl []; · mt_exact hNF
        mt_splitl []; · mt_exact hNE
        mt_splitl []; · mt_exact hResMu
        mt_splitl []; · mt_exact hWg
        mt_splitl []; · mt_exact hFin
        mt_splitl []; · mt_exact hData
        mt_splitl []; · mt_exact hTr
        mt_splitl []; · mt_modintro; mt_exact hExit
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hM]; · mt_exact hM
        mt_splitl [hStk]; · mt_exact hStk
        mt_splitl [hLocX]; · mt_exact hLocX
        mt_splitl [hLocS]; · mt_exact hLocS
        mt_splitl [hFrame]; · mt_exact hFrame
        mt_splitl [hWgTok]; · mt_exact hWgTok
        mt_splitl [hPop]; · mt_exact hPop
        mt_splitl [hAcc]; · mt_exact hAcc
        mt_splitl [hqh]; · mt_exact hqh
        mt_splitl [hqt]; · mt_exact hqt
        mt_splitl [hqc]; · mt_exact hqc
        mt_splitl [hpd]; · mt_exact hpd
        mt_splitl [harr]; · mt_exact harr
        mt_splitl [hqs]; · mt_exact hqs
        mt_splitl [hp0]; · mt_exact hp0
        mt_splitl [hp1]; · mt_exact hp1
        mt_splitl [hc0]; · mt_exact hc0
        mt_splitl [hc1]; · mt_exact hc1
        mt_splitl [hd0]; · mt_exact hd0
        mt_splitl [hd1]; · mt_exact hd1
        mt_splitl [hall]; · mt_exact hall
        mt_next
        mt_intro %rbN %oxN %osN %hregsN hRN hMN hStkN hLocXN hLocSN hFrameN hWgTokN hPopN hAccN
        mt_specialize hIH with %(k0 + 1) %rbN %stk0 %oxN %osN
        mt_apply (pure_cut (show ConsumerRegsOk spF rbN ∧ stk0.length = 32 from ⟨hregsN, hstk0⟩))
        mt_intro h0N
        mt_specialize hIH with h0N hRT hSumCode hCode hQMu hNF hNE hResMu hWg hFin hData hTr
          hRN hMN hStkN hLocXN hLocSN hFrameN hWgTokN hPopN hAccN
        mt_frame
    · -- q.length > 0: cmp w8, #0; cset w9, eq (-> 0); cbnz w8, 0x1010570 (taken!)
      have hqpos : q.length > 0 := by omega
      have hne32 : BitVec.ofNat 32 q.length ≠ 0#32 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      let rb4 : MachineRegs :=
        { rb3 with pstate := subPState (BitVec.ofNat 32 q.length) 0#32, x9 := 0#64 }
      have hseq2 : evalPureSeq consumerWorkerPc consumerWorkerWords 22 3 rb3 = some (0x1010570#64, rb4) := by
        let r2a : MachineRegs := { rb3 with pstate := subPState (BitVec.ofNat 32 q.length) 0#32 }
        refine evalPureSeq_cons (rb1 := r2a) rfl
          (by rw [evalWord_cmpImm32 (rn := .x8) (imm := 0#12) (by decide)]
              have htr : ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 = BitVec.ofNat 32 q.length := by bv_omega
              change some (0x1010534#64, rb3.setPState (subPState (((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32) 0#32)) = _
              rw [htr]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := rb4) rfl
          (by rw [evalWord_csinc32 (rd := .x9) (rn := .xzr) (rm := .xzr) (cc := .NE) (by decide)]
              have hc : ConditionHolds .NE r2a.pstate = true := by
                change ConditionHolds .NE (subPState (BitVec.ofNat 32 q.length) 0#32) = true
                rw [AtomSep.conditionHolds_NE_subPState]; exact bne_iff_ne.mpr hne32
              rw [hc]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_cbnz32 (rt := .x8) (off := 0x1010570#64 - 0x1010538#64) (by decide)]
        have hnz : ((rb4.readReg64 .x8).truncate 32 ≠ 0#32) = True := eq_true (by
          change ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 ≠ 0#32
          have htr : ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 = BitVec.ofNat 32 q.length := by bv_omega
          rw [htr]; exact hne32)
        simp only [hnz, ↓reduceIte]; rfl
      mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 22 3 (by decide) hseq2)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (consumer_step_from_570 rt (g := g) (γWg := γWg) cid dataBytes hlen
        (spF := spF) (x29s := x29s) (retPc := retPc) hsp16 k0 (stkBs := stk0)
        (ox := ox0) (os := os0) (rb := rb4) (done0 := done0) (done1 := done1) hregs2 hstk0
        hQp.1 hQp.2.1 hQp.2.2.1 hQp.2.2.2.1 hQp.2.2.2.2.1 hQp.2.2.2.2.2
        (Or.inl ⟨hqpos, rfl, rfl⟩))
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hSumCode
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hQMu
      mt_splitl []; · mt_exact hNF
      mt_splitl []; · mt_exact hNE
      mt_splitl []; · mt_exact hResMu
      mt_splitl []; · mt_exact hWg
      mt_splitl []; · mt_exact hFin
      mt_splitl []; · mt_exact hData
      mt_splitl []; · mt_exact hTr
      mt_splitl []; · mt_modintro; mt_exact hExit
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hStk]; · mt_exact hStk
      mt_splitl [hLocX]; · mt_exact hLocX
      mt_splitl [hLocS]; · mt_exact hLocS
      mt_splitl [hFrame]; · mt_exact hFrame
      mt_splitl [hWgTok]; · mt_exact hWgTok
      mt_splitl [hPop]; · mt_exact hPop
      mt_splitl [hAcc]; · mt_exact hAcc
      mt_splitl [hqh]; · mt_exact hqh
      mt_splitl [hqt]; · mt_exact hqt
      mt_splitl [hqc]; · mt_exact hqc
      mt_splitl [hpd]; · mt_exact hpd
      mt_splitl [harr]; · mt_exact harr
      mt_splitl [hqs]; · mt_exact hqs
      mt_splitl [hp0]; · mt_exact hp0
      mt_splitl [hp1]; · mt_exact hp1
      mt_splitl [hc0]; · mt_exact hc0
      mt_splitl [hc1]; · mt_exact hc1
      mt_splitl [hd0]; · mt_exact hd0
      mt_splitl [hd1]; · mt_exact hd1
      mt_splitl [hall]; · mt_exact hall
      mt_next
      mt_intro %rbN %oxN %osN %hregsN hRN hMN hStkN hLocXN hLocSN hFrameN hWgTokN hPopN hAccN
      mt_specialize hIH with %(k0 + 1) %rbN %stk0 %oxN %osN
      mt_apply (pure_cut (show ConsumerRegsOk spF rbN ∧ stk0.length = 32 from ⟨hregsN, hstk0⟩))
      mt_intro h0N
      mt_specialize hIH with h0N hRT hSumCode hCode hQMu hNF hNE hResMu hWg hFin hData hTr
        hRN hMN hStkN hLocXN hLocSN hFrameN hWgTokN hPopN hAccN
      mt_frame
  mt_start as ⟨#hRT, ⟨#hSumCode, ⟨#hCode, ⟨#hQMu, ⟨#hNF, ⟨#hNE, ⟨#hResMu, ⟨#hWg,
    ⟨#hFin, ⟨#hData, ⟨#hTr, ⟨#hExit,
    ⟨hR, ⟨hM, ⟨hStk, ⟨hLocX, ⟨hLocS, ⟨hFrame, ⟨hWgTok, ⟨hPop, hAcc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hgen)
  mt_splitl []; · mt_modintro; mt_exact hExit
  mt_intro hG
  mt_specialize hG with %k %rb %stkBs %ox %os
  mt_apply (pure_cut (show ConsumerRegsOk spF rb ∧ stkBs.length = 32 from ⟨hregs, hstk⟩))
  mt_intro h0
  mt_specialize hG with h0 hRT hSumCode hCode hQMu hNF hNE hResMu hWg hFin hData hTr
    hR hM hStk hLocX hLocS hFrame hWgTok hPop hAcc
  mt_exact hG

/-! ## 5. Full `consumer_worker` Entry Spec (`0x10104d8`) -/

/-- Parametric specification of `consumer_worker` (`0x10104d8`, 93 insns). -/
public theorem consumer_worker_spec
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : ProdconsGhosts} {γWg : rt.WgHandle}
    (cid : Fin 2) (dataBytes : List (BitVec 8))
    (hlen : dataBytes.length ≤ 65536)
    {stackTop : BitVec 64} {stackBytes : List (BitVec 8)} {rb : MachineRegs}
    (hsp16 : stackTop.toNat % 16 = 0) (hstkLen : stackBytes.length = 8192)
    (hsp : rb.sp = stackTop) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ∗
          codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length ((dataBytes.length + 255) / 256)) ∗
          rt.Cond nNotFull gNotFullAddr ∗
          rt.Cond nNotEmpty gNotEmptyAddr ∗
          rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          inv nFin.mask (FinalInv g dataBytes) ∗
          ptsToBytes gDataAddr .discard dataBytes ∗
          erasedTrace ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) tid rb' ∗ erasedTrace) -∗
              wpStop Program.pureMem stop tid ⊤ rb.x30)) ∗
          ptsToBytes (stackTop - 8192#64) (.own 1) stackBytes ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          rt.WgWorkerTok γWg (2 + cid.val) ∗
          ghostHalf (γPopOf g cid) 0 ∗ ghostHalf (γAccOf g cid) 0) ⊢
      wpStop Program.pureMem stop tid ⊤ consumerWorkerPc := by
  let spF : BitVec 64 := stackTop - 112#64
  have hspF16 : spF.toNat % 16 = 0 := mod16_sub hsp16 (by decide)
  -- Split 8192B stack into unused [stackTop - 8192, spF - 32), 32B scratch [spF - 32, spF), 112B frame [spF, stackTop)
  have hstkSplit : ptsToBytes (Extra := Extra) (stackTop - 8192#64) (.own 1) stackBytes ⊢
      iprop(ptsToBytes (spF - 32#64) (.own 1) ((stackBytes.drop 8048).take 32) ∗
            ptsToBytes spF (.own 1) (stackBytes.drop 8080)) := by
    rw [ptsToBytes_split_at (stackTop - 8192#64) (.own 1) stackBytes 8048 (by omega) (by omega)]
    have ha1 : stackTop - 8192#64 + BitVec.ofNat 64 8048 = spF - 32#64 := by
      dsimp only [spF]; bv_omega
    rw [ha1, ptsToBytes_split_at (spF - 32#64) (.own 1) (stackBytes.drop 8048) 32
      (by simp [hstkLen]) (by simp [hstkLen])]
    have ha2 : spF - 32#64 + BitVec.ofNat 64 32 = spF := by bv_omega
    rw [ha2, List.drop_drop]
    mt_start as ⟨_, hrest⟩; mt_exact hrest
  have hFrameSplit : ptsToBytes (Extra := Extra) spF (.own 1) (stackBytes.drop 8080) ⊢
      iprop(∃ (l0 l8 o10 o18 o20 o28 o30 o38 o40 o48 o50 o58 o60 o68 : BitVec 64),
        ptsTo64 spF (.own 1) l0 ∗ ptsTo64 (spF + 8#64) (.own 1) l8 ∗
        ptsTo64 (spF + 16#64) (.own 1) o10 ∗ ptsTo64 (spF + 24#64) (.own 1) o18 ∗
        ptsTo64 (spF + 32#64) (.own 1) o20 ∗ ptsTo64 (spF + 40#64) (.own 1) o28 ∗
        ptsTo64 (spF + 48#64) (.own 1) o30 ∗ ptsTo64 (spF + 56#64) (.own 1) o38 ∗
        ptsTo64 (spF + 64#64) (.own 1) o40 ∗ ptsTo64 (spF + 72#64) (.own 1) o48 ∗
        ptsTo64 (spF + 80#64) (.own 1) o50 ∗ ptsTo64 (spF + 88#64) (.own 1) o58 ∗
        ptsTo64 (spF + 96#64) (.own 1) o60 ∗ ptsTo64 (spF + 104#64) (.own 1) o68) := by
    have h112 := ptsToBytes_split_frame112 (Extra := Extra) (sp := stackTop) (bs := stackBytes.drop 8080)
      (by simp [hstkLen])
    rw [show stackTop - 112#64 = spF from rfl,
        show stackTop - 104#64 = spF + 8#64 by dsimp only [spF]; bv_omega,
        show stackTop - 96#64 = spF + 16#64 by dsimp only [spF]; bv_omega,
        show stackTop - 88#64 = spF + 24#64 by dsimp only [spF]; bv_omega,
        show stackTop - 80#64 = spF + 32#64 by dsimp only [spF]; bv_omega,
        show stackTop - 72#64 = spF + 40#64 by dsimp only [spF]; bv_omega,
        show stackTop - 64#64 = spF + 48#64 by dsimp only [spF]; bv_omega,
        show stackTop - 56#64 = spF + 56#64 by dsimp only [spF]; bv_omega,
        show stackTop - 48#64 = spF + 64#64 by dsimp only [spF]; bv_omega,
        show stackTop - 40#64 = spF + 72#64 by dsimp only [spF]; bv_omega,
        show stackTop - 32#64 = spF + 80#64 by dsimp only [spF]; bv_omega,
        show stackTop - 24#64 = spF + 88#64 by dsimp only [spF]; bv_omega,
        show stackTop - 16#64 = spF + 96#64 by dsimp only [spF]; bv_omega,
        show stackTop - 8#64 = spF + 104#64 by dsimp only [spF]; bv_omega] at h112
    exact h112
  mt_start as ⟨#hRT, ⟨#hSumCode, ⟨#hCode, ⟨#hQMu, ⟨#hNF, ⟨#hNE, ⟨#hResMu, ⟨#hWg,
    ⟨#hFin, ⟨#hData, ⟨#hTr, ⟨#hExit,
    ⟨hStkAll, ⟨hR, ⟨hM, ⟨hWgTok, ⟨hPop, hAcc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hstkSplit); mt_splitl [hStkAll]; · mt_exact hStkAll
  mt_intro ⟨hStk32, hFrameBytes⟩
  mt_apply (entails_cut hFrameSplit); mt_splitl [hFrameBytes]; · mt_exact hFrameBytes
  mt_intro hF
  mt_cases hF as ⟨%l0, hF⟩; mt_cases hF as ⟨%l8, hF⟩
  mt_cases hF as ⟨%o10, hF⟩; mt_cases hF as ⟨%o18, hF⟩
  mt_cases hF as ⟨%o20, hF⟩; mt_cases hF as ⟨%o28, hF⟩
  mt_cases hF as ⟨%o30, hF⟩; mt_cases hF as ⟨%o38, hF⟩
  mt_cases hF as ⟨%o40, hF⟩; mt_cases hF as ⟨%o48, hF⟩
  mt_cases hF as ⟨%o50, hF⟩; mt_cases hF as ⟨%o58, hF⟩
  mt_cases hF as ⟨%o60, hF⟩
  mt_cases hF as ⟨%o68, ⟨hLocX, ⟨hLocS, ⟨hf10, ⟨hf18, ⟨hf20, ⟨hf28, ⟨hf30, ⟨hf38, ⟨hf40, ⟨hf48, ⟨hf50, ⟨hf58, ⟨hf60, hf68⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x10104d8 (insn 0): sub sp, sp, #0x70
  let rb1 : MachineRegs := { rb with sp := spF }
  mt_apply (wpStop_pure_step (pc := 0x10104d8#64) (pc' := 0x10104dc#64)
    (word := 0xd101c3ff#32) (rb := rb) (rb' := rb1) (by decide)
    (by rw [evalWord_subImm64 (rd := .sp) (rn := .sp) (imm := 0x70#12) (sh := false) (by decide)]
        change some (0x10104dc#64, rb.writeReg64 .sp (rb.sp - 112#64)) = _
        rw [hsp]; rfl))
  mt_splitl []; · mt_apply (cwWord 0 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10104dc (insn 1): stp x29, x30, [sp, #0x10]
  mt_apply (wpStop_stp64_off (pc := 0x10104dc#64) (ea := spF + 16#64) (off := 16#64)
    (word := 0xa9017bfd#32) (old1 := o10) (old2 := o18) (rn := .sp) (rt1 := .x29) (rt2 := .x30)
    (rb := rb1) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cwWord 1 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf10]; · mt_exact hf10
  mt_splitl [hf18]; · rw [show spF + 16#64 + 8#64 = spF + 24#64 by bv_omega]; mt_exact hf18
  mt_intro hR hM hf10 hf18
  -- 0x10104e0 (insn 2): adrp x29, 0x1030000
  let rb2 : MachineRegs := { rb1 with x29 := 0x1030000#64 }
  mt_apply (wpStop_pure_step (pc := 0x10104e0#64) (pc' := 0x10104e4#64)
    (word := 0x9000011d#32) (rb := rb1) (rb' := rb2) (by decide)
    (by rw [evalWord_adrp (rd := .x29) (off := 0x20000#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cwWord 2 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10104e4 (insn 3): stp x28, x27, [sp, #0x20]
  mt_apply (wpStop_stp64_off (pc := 0x10104e4#64) (ea := spF + 32#64) (off := 32#64)
    (word := 0xa9026ffc#32) (old1 := o20) (old2 := o28) (rn := .sp) (rt1 := .x28) (rt2 := .x27)
    (rb := rb2) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cwWord 3 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf20]; · mt_exact hf20
  mt_splitl [hf28]; · rw [show spF + 32#64 + 8#64 = spF + 40#64 by bv_omega]; mt_exact hf28
  mt_intro hR hM hf20 hf28
  -- 0x10104e8..0x10104ec (insns 4..5): adrp x27, 0x1030000; adrp x28, 0x1030000
  let rb3 : MachineRegs := { rb2 with x27 := 0x1030000#64, x28 := 0x1030000#64 }
  have hseqP1 : evalPureSeq consumerWorkerPc consumerWorkerWords 4 2 rb2 = some (0x10104f0#64, rb3) := by
    let rp1a : MachineRegs := { rb2 with x27 := 0x1030000#64 }
    refine evalPureSeq_cons (rb1 := rp1a) rfl
      (by rw [evalWord_adrp (rd := .x27) (off := 0x20000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_adrp (rd := .x28) (off := 0x20000#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 4 2 (by decide) hseqP1)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10104f0 (insn 6): stp x26, x25, [sp, #0x30]
  mt_apply (wpStop_stp64_off (pc := 0x10104f0#64) (ea := spF + 48#64) (off := 48#64)
    (word := 0xa90367fa#32) (old1 := o30) (old2 := o38) (rn := .sp) (rt1 := .x26) (rt2 := .x25)
    (rb := rb3) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cwWord 6 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf30]; · mt_exact hf30
  mt_splitl [hf38]; · rw [show spF + 48#64 + 8#64 = spF + 56#64 by bv_omega]; mt_exact hf38
  mt_intro hR hM hf30 hf38
  -- 0x10104f4..0x10104f8 (insns 7..8): adrp x25, 0x1020000; adrp x26, 0x1030000
  let rb4 : MachineRegs := { rb3 with x25 := 0x1020000#64, x26 := 0x1030000#64 }
  have hseqP2 : evalPureSeq consumerWorkerPc consumerWorkerWords 7 2 rb3 = some (0x10104fc#64, rb4) := by
    let rp2a : MachineRegs := { rb3 with x25 := 0x1020000#64 }
    refine evalPureSeq_cons (rb1 := rp2a) rfl
      (by rw [evalWord_adrp (rd := .x25) (off := 0x10000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_adrp (rd := .x26) (off := 0x20000#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 7 2 (by decide) hseqP2)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10104fc (insn 9): stp x22, x21, [sp, #0x50]
  mt_apply (wpStop_stp64_off (pc := 0x10104fc#64) (ea := spF + 80#64) (off := 80#64)
    (word := 0xa90557f6#32) (old1 := o50) (old2 := o58) (rn := .sp) (rt1 := .x22) (rt2 := .x21)
    (rb := rb4) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cwWord 9 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf50]; · mt_exact hf50
  mt_splitl [hf58]; · rw [show spF + 80#64 + 8#64 = spF + 88#64 by bv_omega]; mt_exact hf58
  mt_intro hR hM hf50 hf58
  -- 0x1010500..0x1010504 (insns 10..11): nop; adr x22, g_res_mu
  let rb5 : MachineRegs := { rb4 with x22 := gResMuAddr }
  have hseqP3 : evalPureSeq consumerWorkerPc consumerWorkerWords 10 2 rb4 = some (0x1010508#64, rb5) := by
    refine evalPureSeq_cons (rb1 := rb4) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_adr (rd := .x22) (off := gResMuAddr - 0x1010504#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 10 2 (by decide) hseqP3)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x1010508 (insn 12): stp x20, x19, [sp, #0x60]
  mt_apply (wpStop_stp64_off (pc := 0x1010508#64) (ea := spF + 96#64) (off := 96#64)
    (word := 0xa9064ff4#32) (old1 := o60) (old2 := o68) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
    (rb := rb5) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cwWord 12 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf60]; · mt_exact hf60
  mt_splitl [hf68]; · rw [show spF + 96#64 + 8#64 = spF + 104#64 by bv_omega]; mt_exact hf68
  mt_intro hR hM hf60 hf68
  -- 0x101050c..0x101051c (insns 13..17): nop; adr x19, g_q_mu; nop; adr x20, g_not_empty; adrp x21, 0x1030000
  let rb6 : MachineRegs := { rb5 with x19 := gQMuAddr, x20 := gNotEmptyAddr, x21 := 0x1030000#64 }
  have hseqP4 : evalPureSeq consumerWorkerPc consumerWorkerWords 13 5 rb5 = some (0x1010520#64, rb6) := by
    let rp4a : MachineRegs := { rb5 with x19 := gQMuAddr }
    let rp4b : MachineRegs := { rp4a with x20 := gNotEmptyAddr }
    refine evalPureSeq_cons (rb1 := rb5) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := rp4a) rfl
      (by rw [evalWord_adr (rd := .x19) (off := gQMuAddr - 0x1010510#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := rp4a) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := rp4b) rfl
      (by rw [evalWord_adr (rd := .x20) (off := gNotEmptyAddr - 0x1010518#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_adrp (rd := .x21) (off := 0x20000#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := consumerWorkerPc) (ws := consumerWorkerWords) 13 5 (by decide) hseqP4)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x1010520 (insn 18): stp x24, x23, [sp, #0x40]
  mt_apply (wpStop_stp64_off (pc := 0x1010520#64) (ea := spF + 64#64) (off := 64#64)
    (word := 0xa9045ff8#32) (old1 := o40) (old2 := o48) (rn := .sp) (rt1 := .x24) (rt2 := .x23)
    (rb := rb6) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cwWord 18 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf40]; · mt_exact hf40
  mt_splitl [hf48]; · rw [show spF + 64#64 + 8#64 = spF + 72#64 by bv_omega]; mt_exact hf48
  mt_intro hR hM hf40 hf48
  -- Pack ConsumerFrame spF rb.x29 rb.x30
  have hPackF :
      iprop(ptsTo64 (Extra := Extra) (spF + 16#64) (.own 1) (rb1.readReg64 .x29) ∗
            ptsTo64 (spF + 16#64 + 8#64) (.own 1) (rb1.readReg64 .x30) ∗
            ptsTo64 (spF + 32#64) (.own 1) (rb2.readReg64 .x28) ∗
            ptsTo64 (spF + 32#64 + 8#64) (.own 1) (rb2.readReg64 .x27) ∗
            ptsTo64 (spF + 48#64) (.own 1) (rb3.readReg64 .x26) ∗
            ptsTo64 (spF + 48#64 + 8#64) (.own 1) (rb3.readReg64 .x25) ∗
            ptsTo64 (spF + 64#64) (.own 1) (rb6.readReg64 .x24) ∗
            ptsTo64 (spF + 64#64 + 8#64) (.own 1) (rb6.readReg64 .x23) ∗
            ptsTo64 (spF + 80#64) (.own 1) (rb4.readReg64 .x22) ∗
            ptsTo64 (spF + 80#64 + 8#64) (.own 1) (rb4.readReg64 .x21) ∗
            ptsTo64 (spF + 96#64) (.own 1) (rb5.readReg64 .x20) ∗
            ptsTo64 (spF + 96#64 + 8#64) (.own 1) (rb5.readReg64 .x19)) ⊢
        ConsumerFrame spF rb.x29 rb.x30 := by
    rw [show spF + 16#64 + 8#64 = spF + 24#64 by bv_omega,
        show spF + 32#64 + 8#64 = spF + 40#64 by bv_omega,
        show spF + 48#64 + 8#64 = spF + 56#64 by bv_omega,
        show spF + 64#64 + 8#64 = spF + 72#64 by bv_omega,
        show spF + 80#64 + 8#64 = spF + 88#64 by bv_omega,
        show spF + 96#64 + 8#64 = spF + 104#64 by bv_omega]
    mt_start as ⟨a10, ⟨a18, ⟨a20, ⟨a28, ⟨a30, ⟨a38, ⟨a40, ⟨a48, ⟨a50, ⟨a58, ⟨a60, a68⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    unfold ConsumerFrame
    mt_splitl [a10]; · mt_exact a10
    mt_splitl [a18]; · mt_exact a18
    mt_exists rb2.readReg64 .x28, rb2.readReg64 .x27, rb3.readReg64 .x26, rb3.readReg64 .x25,
      rb6.readReg64 .x24, rb6.readReg64 .x23, rb4.readReg64 .x22, rb4.readReg64 .x21,
      rb5.readReg64 .x20, rb5.readReg64 .x19
    mt_frame
  mt_apply (entails_cut hPackF)
  mt_splitl [hf10, hf18, hf20, hf28, hf30, hf38, hf40, hf48, hf50, hf58, hf60, hf68]
  · mt_splitl [hf10]; · mt_exact hf10
    mt_splitl [hf18]; · mt_exact hf18
    mt_splitl [hf20]; · mt_exact hf20
    mt_splitl [hf28]; · mt_exact hf28
    mt_splitl [hf30]; · mt_exact hf30
    mt_splitl [hf38]; · mt_exact hf38
    mt_splitl [hf40]; · mt_exact hf40
    mt_splitl [hf48]; · mt_exact hf48
    mt_splitl [hf50]; · mt_exact hf50
    mt_splitl [hf58]; · mt_exact hf58
    mt_splitl [hf60]; · mt_exact hf60
    mt_exact hf68
  mt_intro hFrame
  mt_apply (consumer_outer_loop rt (g := g) (γWg := γWg) cid dataBytes hlen
    (spF := spF) (x29s := rb.x29) (retPc := rb.x30) hspF16 0
    (stkBs := (stackBytes.drop 8048).take 32) (ox := l0) (os := l8) (rb := rb6)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [hstkLen]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hSumCode
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hQMu
  mt_splitl []; · mt_exact hNF
  mt_splitl []; · mt_exact hNE
  mt_splitl []; · mt_exact hResMu
  mt_splitl []; · mt_exact hWg
  mt_splitl []; · mt_exact hFin
  mt_splitl []; · mt_exact hData
  mt_splitl []; · mt_exact hTr
  mt_splitl []; · mt_modintro; mt_exact hExit
  mt_frame

end Consumer

end CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
