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
import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueProducer
import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueConsumer
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Core.BV.FlagsCore

/-!
# `prodcons_queue`: Parametric Specification of `c_main` (`0x101064c`, 122 insns)

Proves `c_main_spec` parametrically over an abstract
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

section Main

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR Nat)]
variable [InConstG Extra (AuthSetUR Nat)]
variable [InConstG Extra ExclTokUR]

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
private theorem cmWord (i : Nat) {w : BitVec 32} {pc : BitVec 64}
    (hget : cMainWords[i]? = some w)
    (hpc : pc = cMainPc + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord pc w :=
  codeWords_lookup (pc := cMainPc) (ws := cMainWords) i hget hpc

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
private theorem mtOrL {P Q : MtIPropFor Extra} : P ⊢ iprop(P ∨ Q) := BI.or_intro_l

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
private theorem mtOrR {P Q : MtIPropFor Extra} : Q ⊢ iprop(P ∨ Q) := BI.or_intro_r

/-- Saved 96B callee-saved register frame for `c_main` at `[spF + 16, spF + 112)`. -/
private def MainFrame (spF x29s retPc : BitVec 64) : MtIPropFor Extra :=
  iprop(ptsTo64 (spF + 16#64) (.own 1) x29s ∗ ptsTo64 (spF + 24#64) (.own 1) retPc ∗
        ∃ (s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 : BitVec 64),
          ptsTo64 (spF + 32#64) (.own 1) s28 ∗ ptsTo64 (spF + 40#64) (.own 1) s27 ∗
          ptsTo64 (spF + 48#64) (.own 1) s26 ∗ ptsTo64 (spF + 56#64) (.own 1) s25 ∗
          ptsTo64 (spF + 64#64) (.own 1) s24 ∗ ptsTo64 (spF + 72#64) (.own 1) s23 ∗
          ptsTo64 (spF + 80#64) (.own 1) s22 ∗ ptsTo64 (spF + 88#64) (.own 1) s21 ∗
          ptsTo64 (spF + 96#64) (.own 1) s20 ∗ ptsTo64 (spF + 104#64) (.own 1) s19)

/-- Constant callee-saved registers maintained across `c_main` from `mt_wg_init` to verification. -/
private def MainRegsOk (spF : BitVec 64) (len nchunks : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = spF ∧
  rb.x19 = BitVec.ofNat 64 len ∧
  rb.x20 = BitVec.ofNat 64 nchunks ∧
  rb.x21 = gWgAddr ∧
  rb.x26 = 0x1030000#64 ∧
  rb.x27 = 0x1030000#64 ∧
  rb.x28 = 0x1030000#64 ∧
  rb.x29 = 0x1030000#64

private theorem mainRegsOk_of_callee {spF : BitVec 64} {len nchunks : Nat} {a b : MachineRegs}
    (ha : MainRegsOk spF len nchunks a) (hpr : PreservesCalleeRegs a b) :
    MainRegsOk spF len nchunks b := by
  rcases hpr with ⟨h19, h20, h21, _, _, _, _, h26, h27, h28, h29, _, hsp⟩
  exact ⟨hsp.trans ha.1, h19.trans ha.2.1, h20.trans ha.2.2.1, h21.trans ha.2.2.2.1,
         h26.trans ha.2.2.2.2.1, h27.trans ha.2.2.2.2.2.1, h28.trans ha.2.2.2.2.2.2.1,
         h29.trans ha.2.2.2.2.2.2.2⟩

private theorem nchunks_bitvec_eq {len : Nat} (hlen : len ≤ 65536) :
    (BitVec.ofNat 64 len + 255#64) >>> 8 = BitVec.ofNat 64 ((len + 255) / 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 255 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show len + 255 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (len + 255) / 256 < 2 ^ 64 by omega),
      Nat.shiftRight_eq_div_pow]

private theorem condHolds_NE_subPState_self (x : BitVec 64) :
    ConditionHolds .NE (subPState x x) = false := by
  rw [AtomSep.conditionHolds_NE_subPState]; simp

/-! ## 1. Post-Wait Verification & Epilogue (`0x10107a8` .. `0x1010824`) -/

omit [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
private theorem c_main_wait_and_verify
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {g : ProdconsGhosts} {γWg : rt.WgHandle}
    (dataBytes : List (BitVec 8)) (hlen : dataBytes.length ≤ 65536)
    {spF x29s retPc l0 l8 : BitVec 64} {rb : MachineRegs}
    (hsp16 : spF.toNat % 16 = 0)
    (hregs : MainRegsOk spF dataBytes.length ((dataBytes.length + 255) / 256) rb) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ∗
          codeWords (Extra := Extra) cMainPc cMainWords ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          inv nFin.mask (FinalInv g dataBytes) ∗
          ptsToBytes gDataAddr .discard dataBytes ∗
          erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          ptsTo64 spF (.own 1) l0 ∗ ptsTo64 (spF + 8#64) (.own 1) l8 ∗
          MainFrame spF x29s retPc ∗
          rt.WgAdder γWg 4 ∗ rt.WgWaiter γWg ∗
          (∀ rbEnd : MachineRegs, regsOwnAt (Extra := Extra) mainTid rbEnd -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x10107a8#64 := by
  let nchunks := (dataBytes.length + 255) / 256
  mt_start as ⟨#hRT, ⟨#hSumCode, ⟨#hCode, ⟨#hWg, ⟨#hFin, ⟨#hData, ⟨#hTr,
    ⟨hR, ⟨hM, ⟨hLocX, ⟨hLocS, ⟨hFrame, ⟨hWgAdd, ⟨hWgWait, hRetK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x10107a8 (insn 87): mov x0, x21 — mint £ 1 via wpStop_pure_step_lc!
  let rb1 : MachineRegs := { rb with x0 := gWgAddr }
  mt_apply (wpStop_pure_step_lc (pc := 0x10107a8#64) (pc' := 0x10107ac#64)
    (word := 0xaa1503e0#32) (rb := rb) (rb' := rb1) (by decide)
    (by rw [evalWord_mov64 (rd := .x0) (rm := .x21) (by decide)]
        have : rb.readReg64 .x21 = gWgAddr := hregs.2.2.2.1
        rw [this]; rfl))
  mt_splitl []; · mt_apply (cmWord 87 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hLC hR
  -- 0x10107ac (insn 88): bl mt_wg_wait
  let rb2 : MachineRegs := { rb1 with x30 := 0x10107b0#64 }
  mt_apply (wpStop_pure_step (pc := 0x10107ac#64) (pc' := wgWaitPc)
    (word := 0x97fffeb3#32) (rb := rb1) (rb' := rb2) (by decide)
    (by rw [evalWord_bl (off := wgWaitPc - 0x10107ac#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cmWord 88 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Call mt_wg_wait(&g_wg)
  mt_apply (rt.wg_wait_spec (N := nWg) (E := ⊤) (pc := wgWaitPc) (wg := gWgAddr)
    (γ := γWg) (M := 4) (Q := WorkerPost g) (rb := rb2) rfl (Namespace.sub_top nWg) rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hWg
  mt_splitl []; · mt_exact hTr
  mt_splitl [hLC]; · mt_exact hLC
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hWgAdd]; · mt_exact hWgAdd
  mt_splitl [hWgWait]; · mt_exact hWgWait
  mt_intro %rb3 %hpr3 hR _ hBigPost
  have hregs3 : MainRegsOk spF dataBytes.length nchunks rb3 :=
    mainRegsOk_of_callee (a := rb2) hregs hpr3
  -- Extract persistent TotalsFrozen dataBytes!
  mt_apply (wpStop_fupd_cut (main_extract_totals g dataBytes))
  mt_splitl [hBigPost]
  · mt_splitl []; · mt_exact hFin
    mt_exact hBigPost
  mt_intro #hFrozen
  mt_apply (entails_cut (totalsFrozen_open dataBytes))
  mt_splitl []; · mt_exact hFrozen
  mt_intro ⟨#hFC, ⟨#hFB, ⟨#hFS, #hFX⟩⟩⟩
  -- 0x10107b0..0x10107c0 (insns 89..93): add x2, sp, #8; mov x3, sp; nop; adr x0, g_data; mov x1, x19
  let rb4 : MachineRegs :=
    { rb3 with
      x2 := spF + 8#64
      x3 := spF
      x0 := gDataAddr
      x1 := BitVec.ofNat 64 dataBytes.length }
  have hseq1 : evalPureSeq cMainPc cMainWords 89 5 rb3 = some (0x10107c4#64, rb4) := by
    let r1a : MachineRegs := { rb3 with x2 := spF + 8#64 }
    let r1b : MachineRegs := { r1a with x3 := spF }
    let r1c : MachineRegs := { r1b with x0 := gDataAddr }
    refine evalPureSeq_cons (rb1 := r1a) rfl
      (by rw [evalWord_addImm64 (rd := .x2) (rn := .sp) (imm := 8#12) (sh := false) (by decide)]
          change some (0x10107b4#64, rb3.writeReg64 .x2 (rb3.sp + 8#64)) = _
          rw [hregs3.1]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1b) rfl
      (by rw [evalWord_addImm64 (rd := .x3) (rn := .sp) (imm := 0#12) (sh := false) (by decide)]
          change some (0x10107b8#64, r1a.writeReg64 .x3 (rb3.sp + 0#64)) = _
          rw [hregs3.1, BitVec.add_zero]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1b) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1c) rfl
      (by rw [evalWord_adr (rd := .x0) (off := gDataAddr - 0x10107bc#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_mov64 (rd := .x1) (rm := .x19) (by decide)]
    have : r1c.readReg64 .x19 = BitVec.ofNat 64 dataBytes.length := hregs3.2.1
    rw [this]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 89 5 (by decide) hseq1)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10107c4 (insn 94): stp xzr, xzr, [sp]
  mt_apply (wpStop_stp64_off (pc := 0x10107c4#64) (ea := spF) (off := 0#64)
    (word := 0xa9007fff#32) (old1 := l0) (old2 := l8) (rn := .sp) (rt1 := .xzr) (rt2 := .xzr)
    (rb := rb4) (r := none) (by decide) (by decide)
    (fun _ => by change rb3.sp.toNat % 16 = 0; rw [hregs3.1]; exact hsp16)
    (by change rb3.sp + 0#64 = _; rw [hregs3.1, BitVec.add_zero]))
  mt_splitl []; · mt_apply (cmWord 94 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hLocX]; · mt_exact hLocX
  mt_splitl [hLocS]; · mt_exact hLocS
  mt_intro hR hM hLocX hLocS
  -- 0x10107c8 (insn 95): bl summarize_bytes
  let rb5 : MachineRegs := { rb4 with x30 := 0x10107cc#64 }
  mt_apply (wpStop_pure_step (pc := 0x10107c8#64) (pc' := summarizeBytesPc)
    (word := 0x97fffeea#32) (rb := rb4) (rb' := rb5) (by decide)
    (by rw [evalWord_bl (off := summarizeBytesPc - 0x10107c8#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cmWord 95 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (summarize_bytes_spec (buf := gDataAddr) (outSum := spF + 8#64) (outXor := spF)
    (oldSum := 0#64) (oldXor := 0#64) (dq := .discard) (bs := dataBytes) (rb := rb5) (r := none)
    (by omega) rfl rfl rfl rfl)
  mt_splitl []; · mt_exact hSumCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl []; · mt_exact hData
  mt_splitl [hLocS]; · mt_exact hLocS
  mt_splitl [hLocX]; · mt_exact hLocX
  mt_intro %rb6 %hpr6 hR _ _ hLocS hLocX
  have hregs6 : MainRegsOk spF dataBytes.length nchunks rb6 :=
    mainRegsOk_of_callee (a := rb5) hregs3 hpr6
  -- Check 1: g_tot_chunks == (len + 255) >> 8 (insns 96..99)
  mt_apply (wpStop_ldr64_any (pc := 0x10107cc#64) (ea := gTotChunksAddr) (off := 0x8e8#64)
    (word := 0xf94477a8#32) (v := BitVec.ofNat 64 nchunks) (rn := .x29) (rt := .x8)
    (dq := .discard) (rb := rb6) (by decide) (by decide) (fun h => by cases h)
    (by change rb6.x29 + 0x8e8#64 = _; rw [hregs6.2.2.2.2.2.2.2]; decide))
  mt_splitl []; · mt_apply (cmWord 96 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl []; · mt_exact hFC
  mt_intro hR _
  let rb7 : MachineRegs := { rb6 with x8 := BitVec.ofNat 64 nchunks }
  let rb8 : MachineRegs :=
    { rb7 with
      x9 := BitVec.ofNat 64 dataBytes.length + 255#64
      pstate := subPState (BitVec.ofNat 64 nchunks) (BitVec.ofNat 64 nchunks) }
  have hseqC1 : evalPureSeq cMainPc cMainWords 97 3 rb7 = some (0x10107dc#64, rb8) := by
    let rc1a : MachineRegs := { rb7 with x9 := BitVec.ofNat 64 dataBytes.length + 255#64 }
    refine evalPureSeq_cons (rb1 := rc1a) rfl
      (by rw [evalWord_addImm64 (rd := .x9) (rn := .x19) (imm := 0xff#12) (sh := false) (by decide)]
          change some (0x10107d4#64, rb7.writeReg64 .x9 (rb6.x19 + 255#64)) = _
          rw [hregs6.2.1]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := rb8) rfl
      (by rw [evalWord_cmpReg64_lsr8 (rn := .x8) (rm := .x9) (by decide)]
          change some (0x10107d8#64, rc1a.setPState (subPState (BitVec.ofNat 64 nchunks)
            ((BitVec.ofNat 64 dataBytes.length + 255#64) >>> 8))) = _
          rw [nchunks_bitvec_eq hlen]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bCond (cc := .NE) (off := 0x1010828#64 - 0x10107d8#64) (rb := rb8) (by decide),
        condHolds_NE_subPState_self]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 97 3 (by decide) hseqC1)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Check 2: g_tot_bytes == len (insns 100..102)
  mt_apply (wpStop_ldr64_any (pc := 0x10107dc#64) (ea := gTotBytesAddr) (off := 0x8f0#64)
    (word := 0xf9447b88#32) (v := BitVec.ofNat 64 dataBytes.length) (rn := .x28) (rt := .x8)
    (dq := .discard) (rb := rb8) (by decide) (by decide) (fun h => by cases h)
    (by change rb6.x28 + 0x8f0#64 = _; rw [hregs6.2.2.2.2.2.2.1]; decide))
  mt_splitl []; · mt_apply (cmWord 100 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl []; · mt_exact hFB
  mt_intro hR _
  let rb9 : MachineRegs := { rb8 with x8 := BitVec.ofNat 64 dataBytes.length }
  let rb10 : MachineRegs :=
    { rb9 with pstate := subPState (BitVec.ofNat 64 dataBytes.length) (BitVec.ofNat 64 dataBytes.length) }
  have hseqC2 : evalPureSeq cMainPc cMainWords 101 2 rb9 = some (0x10107e8#64, rb10) := by
    refine evalPureSeq_cons (rb1 := rb10) rfl
      (by rw [evalWord_cmpReg64 (rn := .x8) (rm := .x19) (by decide)]
          have : rb9.readReg64 .x19 = BitVec.ofNat 64 dataBytes.length := hregs6.2.1
          rw [this]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bCond (cc := .NE) (off := 0x1010828#64 - 0x10107e4#64) (rb := rb10) (by decide),
        condHolds_NE_subPState_self]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 101 2 (by decide) hseqC2)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Check 3: g_tot_sum == seq_sum (insns 103..106)
  mt_apply (wpStop_ldr64_any (pc := 0x10107e8#64) (ea := gTotSumAddr) (off := 0x8f8#64)
    (word := 0xf9447f68#32) (v := sumBytes dataBytes) (rn := .x27) (rt := .x8)
    (dq := .discard) (rb := rb10) (by decide) (by decide) (fun h => by cases h)
    (by change rb6.x27 + 0x8f8#64 = _; rw [hregs6.2.2.2.2.2.1]; decide))
  mt_splitl []; · mt_apply (cmWord 103 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl []; · mt_exact hFS
  mt_intro hR _
  let rb11 : MachineRegs := { rb10 with x8 := sumBytes dataBytes }
  mt_apply (wpStop_ldr64_any (pc := 0x10107ec#64) (ea := spF + 8#64) (off := 8#64)
    (word := 0xf94007e9#32) (v := sumBytes dataBytes) (rn := .sp) (rt := .x9)
    (dq := .own 1) (rb := rb11) (by decide) (by decide)
    (fun _ => by change rb6.sp.toNat % 16 = 0; rw [hregs6.1]; exact hsp16)
    (by change rb6.sp + 8#64 = _; rw [hregs6.1]))
  mt_splitl []; · mt_apply (cmWord 104 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hLocS]; · mt_exact hLocS
  mt_intro hR _
  let rb12 : MachineRegs := { rb11 with x9 := sumBytes dataBytes }
  let rb13 : MachineRegs := { rb12 with pstate := subPState (sumBytes dataBytes) (sumBytes dataBytes) }
  have hseqC3 : evalPureSeq cMainPc cMainWords 105 2 rb12 = some (0x10107f8#64, rb13) := by
    refine evalPureSeq_cons (rb1 := rb13) rfl
      (by rw [evalWord_cmpReg64 (rn := .x8) (rm := .x9) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bCond (cc := .NE) (off := 0x1010828#64 - 0x10107f4#64) (rb := rb13) (by decide),
        condHolds_NE_subPState_self]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 105 2 (by decide) hseqC3)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Check 4: g_tot_xor == seq_xor (insns 107..110)
  mt_apply (wpStop_ldr64_any (pc := 0x10107f8#64) (ea := gTotXorAddr) (off := 0x900#64)
    (word := 0xf9448348#32) (v := xorBytes dataBytes) (rn := .x26) (rt := .x8)
    (dq := .discard) (rb := rb13) (by decide) (by decide) (fun h => by cases h)
    (by change rb6.x26 + 0x900#64 = _; rw [hregs6.2.2.2.2.1]; decide))
  mt_splitl []; · mt_apply (cmWord 107 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl []; · mt_exact hFX
  mt_intro hR _
  let rb14 : MachineRegs := { rb13 with x8 := xorBytes dataBytes }
  mt_apply (wpStop_ldr64_any (pc := 0x10107fc#64) (ea := spF) (off := 0#64)
    (word := 0xf94003e9#32) (v := xorBytes dataBytes) (rn := .sp) (rt := .x9)
    (dq := .own 1) (rb := rb14) (by decide) (by decide)
    (fun _ => by change rb6.sp.toNat % 16 = 0; rw [hregs6.1]; exact hsp16)
    (by change rb6.sp + 0#64 = _; rw [hregs6.1, BitVec.add_zero]))
  mt_splitl []; · mt_apply (cmWord 108 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hLocX]; · mt_exact hLocX
  mt_intro hR _
  let rb15 : MachineRegs := { rb14 with x9 := xorBytes dataBytes }
  let rb16 : MachineRegs := { rb15 with pstate := subPState (xorBytes dataBytes) (xorBytes dataBytes) }
  have hseqC4 : evalPureSeq cMainPc cMainWords 109 2 rb15 = some (0x1010808#64, rb16) := by
    refine evalPureSeq_cons (rb1 := rb16) rfl
      (by rw [evalWord_cmpReg64 (rn := .x8) (rm := .x9) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bCond (cc := .NE) (off := 0x1010828#64 - 0x1010804#64) (rb := rb16) (by decide),
        condHolds_NE_subPState_self]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 109 2 (by decide) hseqC4)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Epilogue (insns 111..118): restore 6 pairs, add sp #0x70, ret!
  have hUnpack : MainFrame (Extra := Extra) spF x29s retPc ⊢
      iprop(ptsTo64 (spF + 16#64) (.own 1) x29s ∗ ptsTo64 (spF + 24#64) (.own 1) retPc ∗
        ∃ (s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 : BitVec 64),
          ptsTo64 (spF + 32#64) (.own 1) s28 ∗ ptsTo64 (spF + 40#64) (.own 1) s27 ∗
          ptsTo64 (spF + 48#64) (.own 1) s26 ∗ ptsTo64 (spF + 56#64) (.own 1) s25 ∗
          ptsTo64 (spF + 64#64) (.own 1) s24 ∗ ptsTo64 (spF + 72#64) (.own 1) s23 ∗
          ptsTo64 (spF + 80#64) (.own 1) s22 ∗ ptsTo64 (spF + 88#64) (.own 1) s21 ∗
          ptsTo64 (spF + 96#64) (.own 1) s20 ∗ ptsTo64 (spF + 104#64) (.own 1) s19) := by
    unfold MainFrame; exact .rfl
  mt_apply (entails_cut hUnpack); mt_splitl [hFrame]; · mt_exact hFrame
  mt_intro ⟨hf10, ⟨hf18, hrest⟩⟩
  mt_cases hrest as ⟨%s28, hrest⟩; mt_cases hrest as ⟨%s27, hrest⟩
  mt_cases hrest as ⟨%s26, hrest⟩; mt_cases hrest as ⟨%s25, hrest⟩
  mt_cases hrest as ⟨%s24, hrest⟩; mt_cases hrest as ⟨%s23, hrest⟩
  mt_cases hrest as ⟨%s22, hrest⟩; mt_cases hrest as ⟨%s21, hrest⟩
  mt_cases hrest as ⟨%s20, hrest⟩
  mt_cases hrest as ⟨%s19, ⟨hf20, ⟨hf28, ⟨hf30, ⟨hf38, ⟨hf40, ⟨hf48, ⟨hf50, ⟨hf58, ⟨hf60, hf68⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_ldp64_off (pc := 0x1010808#64) (ea := spF + 96#64) (off := 96#64)
    (word := 0xa9464ff4#32) (v1 := s20) (v2 := s19) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
    (dq := .own 1) (rb := rb16) (by decide) (by decide)
    (fun _ => by change rb6.sp.toNat % 16 = 0; rw [hregs6.1]; exact hsp16)
    (by change rb6.sp + 96#64 = _; rw [hregs6.1]))
  mt_splitl []; · mt_apply (cmWord 111 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf60]; · mt_exact hf60
  mt_splitl [hf68]; · rw [show spF + 96#64 + 8#64 = spF + 104#64 by bv_omega]; mt_exact hf68
  mt_intro hR _ _
  let rb17 : MachineRegs := { rb16 with x20 := s20, x19 := s19 }
  mt_apply (wpStop_ldp64_off (pc := 0x101080c#64) (ea := spF + 80#64) (off := 80#64)
    (word := 0xa94557f6#32) (v1 := s22) (v2 := s21) (rn := .sp) (rt1 := .x22) (rt2 := .x21)
    (dq := .own 1) (rb := rb17) (by decide) (by decide)
    (fun _ => by change rb6.sp.toNat % 16 = 0; rw [hregs6.1]; exact hsp16)
    (by change rb6.sp + 80#64 = _; rw [hregs6.1]))
  mt_splitl []; · mt_apply (cmWord 112 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf50]; · mt_exact hf50
  mt_splitl [hf58]; · rw [show spF + 80#64 + 8#64 = spF + 88#64 by bv_omega]; mt_exact hf58
  mt_intro hR _ _
  let rb18 : MachineRegs := { rb17 with x22 := s22, x21 := s21 }
  mt_apply (wpStop_ldp64_off (pc := 0x1010810#64) (ea := spF + 64#64) (off := 64#64)
    (word := 0xa9445ff8#32) (v1 := s24) (v2 := s23) (rn := .sp) (rt1 := .x24) (rt2 := .x23)
    (dq := .own 1) (rb := rb18) (by decide) (by decide)
    (fun _ => by change rb6.sp.toNat % 16 = 0; rw [hregs6.1]; exact hsp16)
    (by change rb6.sp + 64#64 = _; rw [hregs6.1]))
  mt_splitl []; · mt_apply (cmWord 113 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf40]; · mt_exact hf40
  mt_splitl [hf48]; · rw [show spF + 64#64 + 8#64 = spF + 72#64 by bv_omega]; mt_exact hf48
  mt_intro hR _ _
  let rb19 : MachineRegs := { rb18 with x24 := s24, x23 := s23 }
  mt_apply (wpStop_ldp64_off (pc := 0x1010814#64) (ea := spF + 48#64) (off := 48#64)
    (word := 0xa94367fa#32) (v1 := s26) (v2 := s25) (rn := .sp) (rt1 := .x26) (rt2 := .x25)
    (dq := .own 1) (rb := rb19) (by decide) (by decide)
    (fun _ => by change rb6.sp.toNat % 16 = 0; rw [hregs6.1]; exact hsp16)
    (by change rb6.sp + 48#64 = _; rw [hregs6.1]))
  mt_splitl []; · mt_apply (cmWord 114 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf30]; · mt_exact hf30
  mt_splitl [hf38]; · rw [show spF + 48#64 + 8#64 = spF + 56#64 by bv_omega]; mt_exact hf38
  mt_intro hR _ _
  let rb20 : MachineRegs := { rb19 with x26 := s26, x25 := s25 }
  mt_apply (wpStop_ldp64_off (pc := 0x1010818#64) (ea := spF + 32#64) (off := 32#64)
    (word := 0xa9426ffc#32) (v1 := s28) (v2 := s27) (rn := .sp) (rt1 := .x28) (rt2 := .x27)
    (dq := .own 1) (rb := rb20) (by decide) (by decide)
    (fun _ => by change rb6.sp.toNat % 16 = 0; rw [hregs6.1]; exact hsp16)
    (by change rb6.sp + 32#64 = _; rw [hregs6.1]))
  mt_splitl []; · mt_apply (cmWord 115 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf20]; · mt_exact hf20
  mt_splitl [hf28]; · rw [show spF + 32#64 + 8#64 = spF + 40#64 by bv_omega]; mt_exact hf28
  mt_intro hR _ _
  let rb21 : MachineRegs := { rb20 with x28 := s28, x27 := s27 }
  mt_apply (wpStop_ldp64_off (pc := 0x101081c#64) (ea := spF + 16#64) (off := 16#64)
    (word := 0xa9417bfd#32) (v1 := x29s) (v2 := retPc) (rn := .sp) (rt1 := .x29) (rt2 := .x30)
    (dq := .own 1) (rb := rb21) (by decide) (by decide)
    (fun _ => by change rb6.sp.toNat % 16 = 0; rw [hregs6.1]; exact hsp16)
    (by change rb6.sp + 16#64 = _; rw [hregs6.1]))
  mt_splitl []; · mt_apply (cmWord 116 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf10]; · mt_exact hf10
  mt_splitl [hf18]; · rw [show spF + 16#64 + 8#64 = spF + 24#64 by bv_omega]; mt_exact hf18
  mt_intro hR _ _
  let rb22 : MachineRegs := { rb21 with x29 := x29s, x30 := retPc }
  let rb23 : MachineRegs := { rb22 with sp := spF + 112#64 }
  have hseqRet : evalPureSeq cMainPc cMainWords 117 2 rb22 = some (retPc, rb23) := by
    refine evalPureSeq_cons (rb1 := rb23) rfl
      (by rw [evalWord_addImm64 (rd := .sp) (rn := .sp) (imm := 0x70#12) (sh := false) (by decide)]
          change some (0x1010824#64, rb22.writeReg64 .sp (rb6.sp + 112#64)) = _
          rw [hregs6.1]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_ret (by decide)]
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 117 2 (by decide) hseqRet)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_specialize hRetK with %rb23 hR
  mt_exact hRetK

/-! ## 2. Spawn Phase (`0x1010704` .. `0x10107a4`) -/

private theorem c_main_spawn_phase
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {g : ProdconsGhosts} {γWg : rt.WgHandle}
    (dataBytes : List (BitVec 8)) (hlen : dataBytes.length ≤ 65536)
    {spF x29s retPc l0 l8 : BitVec 64} {rb : MachineRegs}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {argsInitBs stacksInitBs : List (BitVec 8)}
    (hsp16 : spF.toNat % 16 = 0)
    (hargsLen : argsInitBs.length = 96) (hstacksLen : stacksInitBs.length = 32768)
    (hregs : MainRegsOk spF dataBytes.length ((dataBytes.length + 255) / 256) rb) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ∗
          codeWords (Extra := Extra) producerWorkerPc producerWorkerWords ∗
          codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords ∗
          codeWords (Extra := Extra) cMainPc cMainWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length ((dataBytes.length + 255) / 256)) ∗
          rt.Cond nNotFull gNotFullAddr ∗
          rt.Cond nNotEmpty gNotEmptyAddr ∗
          rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          inv nFin.mask (FinalInv g dataBytes) ∗
          ptsToBytes gDataAddr .discard dataBytes ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid dqTp tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ptsTo64 spF (.own 1) l0 ∗ ptsTo64 (spF + 8#64) (.own 1) l8 ∗
          MainFrame spF x29s retPc ∗
          rt.WgAdder γWg 0 ∗ rt.WgWaiter γWg ∗
          ptsToBytes gArgsAddr (.own 1) argsInitBs ∗
          ptsToBytes gStacksAddr (.own 1) stacksInitBs ∗
          (ghostHalf g.γPush0 0 ∗ exclTok g.γPDone0 ∗
            sepBigMt ((prodIndicesFrom ((dataBytes.length + 255) / 256) 0).map (fun idx => setElem g.γRem idx))) ∗
          (ghostHalf g.γPush1 0 ∗ exclTok g.γPDone1 ∗
            sepBigMt ((prodIndicesFrom ((dataBytes.length + 255) / 256) 1).map (fun idx => setElem g.γRem idx))) ∗
          (ghostHalf g.γPop0 0 ∗ ghostHalf g.γAcc0 0) ∗
          (ghostHalf g.γPop1 0 ∗ ghostHalf g.γAcc1 0) ∗
          (∀ rbEnd : MachineRegs, regsOwnAt (Extra := Extra) mainTid rbEnd -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x1010704#64 := by
  let nchunks := (dataBytes.length + 255) / 256
  have hArgsSplit : ptsToBytes (Extra := Extra) gArgsAddr (.own 1) argsInitBs ⊢
      iprop(∃ (a0 a8 a10 a18 a20 a28 : BitVec 64),
        ptsTo64 gArgsAddr (.own 1) a0 ∗ ptsTo64 (gArgsAddr + 8#64) (.own 1) a8 ∗
        ptsTo64 (gArgsAddr + 16#64) (.own 1) a10 ∗
        ptsTo64 (gArgsAddr + 24#64) (.own 1) a18 ∗ ptsTo64 (gArgsAddr + 32#64) (.own 1) a20 ∗
        ptsTo64 (gArgsAddr + 40#64) (.own 1) a28) := by
    rw [ptsToBytes_split_ptsTo64 gArgsAddr (.own 1) argsInitBs (by omega) (by omega),
        ptsToBytes_split_ptsTo64 (gArgsAddr + 8#64) (.own 1) (argsInitBs.drop 8) (by simp [hargsLen]) (by simp [hargsLen]),
        show gArgsAddr + 8#64 + 8#64 = gArgsAddr + 16#64 by decide,
        ptsToBytes_split_ptsTo64 (gArgsAddr + 16#64) (.own 1) ((argsInitBs.drop 8).drop 8) (by simp [hargsLen]) (by simp [hargsLen]),
        show gArgsAddr + 16#64 + 8#64 = gArgsAddr + 24#64 by decide,
        ptsToBytes_split_ptsTo64 (gArgsAddr + 24#64) (.own 1) (((argsInitBs.drop 8).drop 8).drop 8) (by simp [hargsLen]) (by simp [hargsLen]),
        show gArgsAddr + 24#64 + 8#64 = gArgsAddr + 32#64 by decide,
        ptsToBytes_split_ptsTo64 (gArgsAddr + 32#64) (.own 1) ((((argsInitBs.drop 8).drop 8).drop 8).drop 8) (by simp [hargsLen]) (by simp [hargsLen]),
        show gArgsAddr + 32#64 + 8#64 = gArgsAddr + 40#64 by decide,
        ptsToBytes_split_ptsTo64 (gArgsAddr + 40#64) (.own 1) (((((argsInitBs.drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hargsLen]) (by simp [hargsLen])]
    mt_start as ⟨p0, ⟨p1, ⟨p2, ⟨p3, ⟨p4, ⟨p5, _⟩⟩⟩⟩⟩⟩
    mt_exists (Arm64.word64OfBytesLE argsInitBs 0),
      (Arm64.word64OfBytesLE (argsInitBs.drop 8) 0),
      (Arm64.word64OfBytesLE ((argsInitBs.drop 8).drop 8) 0),
      (Arm64.word64OfBytesLE (((argsInitBs.drop 8).drop 8).drop 8) 0),
      (Arm64.word64OfBytesLE ((((argsInitBs.drop 8).drop 8).drop 8).drop 8) 0),
      (Arm64.word64OfBytesLE (((((argsInitBs.drop 8).drop 8).drop 8).drop 8).drop 8) 0)
    mt_frame
  let s0Bs : List (BitVec 8) := stacksInitBs.take 8192
  let s1Bs : List (BitVec 8) := (stacksInitBs.drop 8192).take 8192
  let s2Bs : List (BitVec 8) := (stacksInitBs.drop 16384).take 8192
  let s3Bs : List (BitVec 8) := stacksInitBs.drop 24576
  have hs0L : s0Bs.length = 8192 := by simp [s0Bs, hstacksLen]
  have hs1L : s1Bs.length = 8192 := by simp [s1Bs, hstacksLen]
  have hs2L : s2Bs.length = 8192 := by simp [s2Bs, hstacksLen]
  have hs3L : s3Bs.length = 8192 := by simp [s3Bs, hstacksLen]
  have hStacksSplit : ptsToBytes (Extra := Extra) gStacksAddr (.own 1) stacksInitBs ⊢
      iprop(ptsToBytes (0x1032970#64 - 8192#64) (.own 1) s0Bs ∗
            ptsToBytes (0x1034970#64 - 8192#64) (.own 1) s1Bs ∗
            ptsToBytes (0x1036970#64 - 8192#64) (.own 1) s2Bs ∗
            ptsToBytes (0x1038970#64 - 8192#64) (.own 1) s3Bs) := by
    rw [ptsToBytes_split_at gStacksAddr (.own 1) stacksInitBs 8192 (by omega) (by omega),
        ptsToBytes_split_at (gStacksAddr + BitVec.ofNat 64 8192) (.own 1) (stacksInitBs.drop 8192) 8192
          (by simp [hstacksLen]) (by simp [hstacksLen]),
        List.drop_drop,
        ptsToBytes_split_at (gStacksAddr + BitVec.ofNat 64 8192 + BitVec.ofNat 64 8192) (.own 1)
          (stacksInitBs.drop 16384) 8192 (by simp [hstacksLen]) (by simp [hstacksLen]),
        List.drop_drop]
    change iprop(ptsToBytes gStacksAddr (.own 1) s0Bs ∗
          ptsToBytes (gStacksAddr + BitVec.ofNat 64 8192) (.own 1) s1Bs ∗
          ptsToBytes (gStacksAddr + BitVec.ofNat 64 8192 + BitVec.ofNat 64 8192) (.own 1) s2Bs ∗
          ptsToBytes (gStacksAddr + BitVec.ofNat 64 8192 + BitVec.ofNat 64 8192 + BitVec.ofNat 64 8192) (.own 1) s3Bs) ⊢ _
    rw [show gStacksAddr + BitVec.ofNat 64 8192 + BitVec.ofNat 64 8192 + BitVec.ofNat 64 8192 = 0x1038970#64 - 8192#64 by decide,
        show gStacksAddr + BitVec.ofNat 64 8192 + BitVec.ofNat 64 8192 = 0x1036970#64 - 8192#64 by decide,
        show gStacksAddr + BitVec.ofNat 64 8192 = 0x1034970#64 - 8192#64 by decide,
        show gStacksAddr = 0x1032970#64 - 8192#64 by decide]
  mt_start as ⟨#hRT, ⟨#hSumCode, ⟨#hProdCode, ⟨#hConsCode, ⟨#hCode,
    ⟨#hQMu, ⟨#hNF, ⟨#hNE, ⟨#hResMu, ⟨#hWg, ⟨#hFin, ⟨#hData, ⟨#hTr,
    ⟨hSingle, ⟨hR, ⟨hM, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hLocX, ⟨hLocS, ⟨hFrame,
    ⟨hWgAdd, ⟨hWgWait, ⟨hArgsAll, ⟨hStacksAll,
    ⟨⟨hP0Push, ⟨hP0Done, hP0Toks⟩⟩, ⟨⟨hP1Push, ⟨hP1Done, hP1Toks⟩⟩,
    ⟨⟨hC0Pop, hC0Acc⟩, ⟨⟨hC1Pop, hC1Acc⟩, hRetK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hArgsSplit); mt_splitl [hArgsAll]; · mt_exact hArgsAll
  mt_intro hA
  mt_cases hA as ⟨%a0, hA⟩; mt_cases hA as ⟨%a8, hA⟩; mt_cases hA as ⟨%a10, hA⟩
  mt_cases hA as ⟨%a18, hA⟩; mt_cases hA as ⟨%a20, hA⟩
  mt_cases hA as ⟨%a28, ⟨ha0, ⟨ha8, ⟨ha10, ⟨ha18, ⟨ha20, ha28⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hStacksSplit); mt_splitl [hStacksAll]; · mt_exact hStacksAll
  mt_intro ⟨hS0, ⟨hS1, ⟨hS2, hS3⟩⟩⟩
  -- 0x1010704..0x1010710 (insns 46..49): nop; adr x22, g_args; mov x0, x21; mov w1, #1
  let rb1 : MachineRegs := { rb with x22 := gArgsAddr, x0 := gWgAddr, x1 := 1#64 }
  have hseq1 : evalPureSeq cMainPc cMainWords 46 4 rb = some (0x1010714#64, rb1) := by
    let r1a : MachineRegs := { rb with x22 := gArgsAddr }
    let r1b : MachineRegs := { r1a with x0 := gWgAddr }
    refine evalPureSeq_cons (rb1 := rb) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1a) rfl
      (by rw [evalWord_adr (rd := .x22) (off := gArgsAddr - 0x1010708#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1b) rfl
      (by rw [evalWord_mov64 (rd := .x0) (rm := .x21) (by decide)]
          have : r1a.readReg64 .x21 = gWgAddr := hregs.2.2.2.1
          rw [this]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_movz32 (rd := .x1) (imm := 1#16) (hw := 0) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 46 4 (by decide) hseq1)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x1010714 (insn 50): stp xzr, x19, [x22]
  mt_apply (wpStop_stp64_off (pc := 0x1010714#64) (ea := gArgsAddr) (off := 0#64)
    (word := 0xa9004edf#32) (old1 := a0) (old2 := a8) (rn := .x22) (rt1 := .xzr) (rt2 := .x19)
    (rb := rb1) (r := none) (by decide) (by decide) (fun h => by cases h)
    (by change gArgsAddr + 0#64 = gArgsAddr; decide))
  mt_splitl []; · mt_apply (cmWord 50 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [ha0]; · mt_exact ha0
  mt_splitl [ha8]; · mt_exact ha8
  mt_intro hR hM ha0 ha8
  have ha8Rew : ptsTo64 (Extra := Extra) (gArgsAddr + 8#64) (.own 1) (rb1.readReg64 .x19) ⊢
      ptsTo64 (gArgsAddr + 8#64) (.own 1) (BitVec.ofNat 64 dataBytes.length) := by
    change ptsTo64 _ _ rb.x19 ⊢ _; rw [hregs.2.1]
  mt_apply (entails_cut ha8Rew); mt_splitl [ha8]; · mt_exact ha8
  mt_intro ha8
  -- 0x1010718 (insn 51): mov w25, #1
  let rb2 : MachineRegs := { rb1 with x25 := 1#64 }
  mt_apply (wpStop_pure_step (pc := 0x1010718#64) (pc' := 0x101071c#64)
    (word := 0x52800039#32) (rb := rb1) (rb' := rb2) (by decide)
    (by rw [evalWord_movz32 (rd := .x25) (imm := 1#16) (hw := 0) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cmWord 51 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x101071c (insn 52): str x20, [x22, #0x10]
  mt_apply (wpStop_str64_off (pc := 0x101071c#64) (ea := gArgsAddr + 16#64) (off := 16#64)
    (word := 0xf9000ad4#32) (old := a10) (rn := .x22) (rt := .x20)
    (rb := rb2) (r := none) (by decide) (by decide) (by decide)
    (by change gArgsAddr + 16#64 = gArgsAddr + 16#64; rfl))
  mt_splitl []; · mt_apply (cmWord 52 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [ha10]; · mt_exact ha10
  mt_intro hR hM ha10
  have ha10Rew : ptsTo64 (Extra := Extra) (gArgsAddr + 16#64) (.own 1) (rb2.readReg64 .x20) ⊢
      ptsTo64 (gArgsAddr + 16#64) (.own 1) (BitVec.ofNat 64 nchunks) := by
    change ptsTo64 _ _ rb.x20 ⊢ _; rw [hregs.2.2.1]
  mt_apply (entails_cut ha10Rew); mt_splitl [ha10]; · mt_exact ha10
  mt_intro ha10
  -- 0x1010720 (insn 53): bl mt_wg_add (k = 0)
  let rb3 : MachineRegs := { rb2 with x30 := 0x1010724#64 }
  mt_apply (wpStop_pure_step (pc := 0x1010720#64) (pc' := wgAddPc)
    (word := 0x97fffecb#32) (rb := rb2) (rb' := rb3) (by decide)
    (by rw [evalWord_bl (off := wgAddPc - 0x1010720#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cmWord 53 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (rt.wg_add_one_spec (N := nWg) (E := ⊤) (pc := wgAddPc) (wg := gWgAddr)
    (γ := γWg) (M := 4) (k := 0) (Q := WorkerPost g) (rb := rb3) (r := none)
    rfl (Namespace.sub_top nWg) rfl rfl (by omega))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hWg
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hWgAdd]; · mt_exact hWgAdd
  mt_intro %rb4 %hpr4 hR hM hWgAdd hTok0
  have hregs4 : MainRegsOk spF dataBytes.length nchunks rb4 :=
    mainRegsOk_of_callee (a := rb3) hregs hpr4
  have hx22_4 : rb4.x22 = gArgsAddr := hpr4.2.2.2.1
  have hx25_4 : rb4.x25 = 1#64 := hpr4.2.2.2.2.2.2.1
  -- 0x1010724..0x1010740 (insns 54..61): spawn producer 0!
  let rb5 : MachineRegs :=
    { rb4 with
      x23 := producerWorkerPc
      x24 := 0x1032970#64
      x0 := producerWorkerPc
      x1 := gArgsAddr
      x2 := 0x1032970#64
      x30 := 0x1010744#64 }
  have hseq2 : evalPureSeq cMainPc cMainWords 54 8 rb4 = some (spawnPc, rb5) := by
    let r2a : MachineRegs := { rb4 with x23 := producerWorkerPc }
    let r2b : MachineRegs := { r2a with x24 := 0x1032000#64 }
    let r2c : MachineRegs := { r2b with x24 := 0x1032970#64 }
    let r2d : MachineRegs := { r2c with x0 := producerWorkerPc }
    let r2e : MachineRegs := { r2d with x1 := gArgsAddr }
    let r2f : MachineRegs := { r2e with x2 := 0x1032970#64 }
    refine evalPureSeq_cons (rb1 := rb4) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r2a) rfl
      (by rw [evalWord_adr (rd := .x23) (off := producerWorkerPc - 0x1010728#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r2b) rfl
      (by rw [evalWord_adrp (rd := .x24) (off := 0x22000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r2c) rfl
      (by rw [evalWord_addImm64 (rd := .x24) (rn := .x24) (imm := 0x970#12) (sh := false) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r2d) rfl
      (by rw [evalWord_mov64 (rd := .x0) (rm := .x23) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r2e) rfl
      (by rw [evalWord_mov64 (rd := .x1) (rm := .x22) (by decide)]
          have : r2d.readReg64 .x22 = gArgsAddr := hx22_4
          rw [this]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r2f) rfl
      (by rw [evalWord_mov64 (rd := .x2) (rm := .x24) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bl (off := spawnPc - 0x1010740#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 54 8 (by decide) hseq2)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Spawn worker 0 (producer 0)
  let P_p0 : MtIPropFor Extra :=
    iprop(rt.RuntimeCode ∗ codeWords producerWorkerPc producerWorkerWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length nchunks) ∗
          rt.Cond nNotFull gNotFullAddr ∗ rt.Cond nNotEmpty gNotEmptyAddr ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          ptsTo64 gArgsAddr (.own 1) (BitVec.ofNat 64 0) ∗
          ptsTo64 (gArgsAddr + 8#64) (.own 1) (BitVec.ofNat 64 dataBytes.length) ∗
          ptsTo64 (gArgsAddr + 16#64) (.own 1) (BitVec.ofNat 64 nchunks) ∗
          rt.WgWorkerTok γWg 0 ∗
          ghostHalf g.γPush0 0 ∗ exclTok g.γPDone0 ∗
          sepBigMt ((prodIndicesFrom nchunks 0).map (fun idx => setElem g.γRem idx)))
  let F_afterP0 : MtIPropFor Extra :=
    iprop(rt.RuntimeCode ∗ codeWords summarizeBytesPc summarizeBytesWords ∗
          codeWords producerWorkerPc producerWorkerWords ∗
          codeWords consumerWorkerPc consumerWorkerWords ∗
          codeWords cMainPc cMainWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length nchunks) ∗
          rt.Cond nNotFull gNotFullAddr ∗ rt.Cond nNotEmpty gNotEmptyAddr ∗
          rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          inv nFin.mask (FinalInv g dataBytes) ∗
          ptsToBytes gDataAddr .discard dataBytes ∗
          ptsTo64 spF (.own 1) l0 ∗ ptsTo64 (spF + 8#64) (.own 1) l8 ∗
          MainFrame spF x29s retPc ∗
          rt.WgAdder γWg 1 ∗ rt.WgWaiter γWg ∗
          ptsTo64 (gArgsAddr + 24#64) (.own 1) a18 ∗
          ptsTo64 (gArgsAddr + 32#64) (.own 1) a20 ∗
          ptsTo64 (gArgsAddr + 40#64) (.own 1) a28 ∗
          ptsToBytes (0x1034970#64 - 8192#64) (.own 1) s1Bs ∗
          ptsToBytes (0x1036970#64 - 8192#64) (.own 1) s2Bs ∗
          ptsToBytes (0x1038970#64 - 8192#64) (.own 1) s3Bs ∗
          (ghostHalf g.γPush1 0 ∗ exclTok g.γPDone1 ∗
            sepBigMt ((prodIndicesFrom nchunks 1).map (fun idx => setElem g.γRem idx))) ∗
          (ghostHalf g.γPop0 0 ∗ ghostHalf g.γAcc0 0) ∗
          (ghostHalf g.γPop1 0 ∗ ghostHalf g.γAcc1 0) ∗
          (∀ rbEnd : MachineRegs, regsOwnAt (Extra := Extra) mainTid rbEnd -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc))
  have hChildP0 : ∀ (childTid : Tid) (childRb : MachineRegs) (stackBytes' : List (BitVec 8)),
      2 ≤ childTid → childRb.x0 = gArgsAddr → childRb.sp = 0x1032970#64 →
      childRb.x30 = spawnPc + 60#64 → stackBytes'.length = 8192 →
      iprop((□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗
                wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
            P_p0 ∗ multiThreaded ∗ ptsToBytes (0x1032970#64 - BitVec.ofNat 64 8192) (.own 1) stackBytes' ∗
            regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗ tpidrOwnAt childTid .discard tp ∗
            ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗
            erasedTrace) ⊢ wpStop Program.pureMem stop childTid ⊤ producerWorkerPc := by
    intro childTid childRb stackBytes' _ hx0c hspc _ hstkc
    dsimp only [P_p0]
    mt_start as ⟨#hExitC, ⟨⟨#hRTc, ⟨#hPCc, ⟨#hQMuc, ⟨#hNFc, ⟨#hNEc, ⟨#hWgc,
      ⟨hA0c, ⟨hA8c, ⟨hA16c, ⟨hTokc, ⟨hPushc, ⟨hDonec, hToksc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨_, ⟨hStkc, ⟨hRc, ⟨hMc, ⟨_, ⟨_, ⟨_, #hTrc⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (producer_worker_spec rt (g := g) (γWg := γWg) ⟨0, by omega⟩ dataBytes.length nchunks
      hlen rfl (argAddr := gArgsAddr) (stackTop := 0x1032970#64) (stackBytes := stackBytes')
      (dqArg := .own 1) (rb := childRb) (by decide) hstkc hx0c hspc)
    mt_splitl []; · mt_exact hRTc
    mt_splitl []; · mt_exact hPCc
    mt_splitl []; · mt_exact hQMuc
    mt_splitl []; · mt_exact hNFc
    mt_splitl []; · mt_exact hNEc
    mt_splitl []; · mt_exact hWgc
    mt_splitl []; · mt_exact hTrc
    mt_splitl []; · mt_modintro; mt_exact hExitC
    mt_frame
  have hParentAfterP0 : ∀ rb6 : MachineRegs, PreservesCalleeRegs rb5 rb6 →
      iprop(multiThreaded ∗ regsOwnAt mainTid rb6 ∗ exclMonAt mainTid none ∗
            tpidrOwnAt mainTid dqTp tp ∗ ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid mainTid (fragSigMask sm)) ∗ erasedTrace ∗ F_afterP0) ⊢
        wpStop Program.pureMem stop mainTid ⊤ 0x1010744#64 := by
    intro rb6 hpr6
    have hregs6 : MainRegsOk spF dataBytes.length nchunks rb6 :=
      mainRegsOk_of_callee (a := rb5) hregs4 hpr6
    have hx22_6 : rb6.x22 = gArgsAddr := hpr6.2.2.2.1.trans hx22_4
    have hx23_6 : rb6.x23 = producerWorkerPc := hpr6.2.2.2.2.1
    have hx24_6 : rb6.x24 = 0x1032970#64 := hpr6.2.2.2.2.2.1
    have hx25_6 : rb6.x25 = 1#64 := hpr6.2.2.2.2.2.2.1.trans hx25_4
    dsimp only [F_afterP0]
    mt_start as ⟨#hMT, ⟨hR, ⟨hM, ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hTr,
      ⟨#hRT, ⟨#hSumCode, ⟨#hProdCode, ⟨#hConsCode, ⟨#hCode,
      ⟨#hQMu, ⟨#hNF, ⟨#hNE, ⟨#hResMu, ⟨#hWg, ⟨#hFin, ⟨#hData,
      ⟨hLocX, ⟨hLocS, ⟨hFrame, ⟨hWgAdd, ⟨hWgWait,
      ⟨ha18, ⟨ha20, ⟨ha28, ⟨hS1, ⟨hS2, ⟨hS3,
      ⟨⟨hP1Push, ⟨hP1Done, hP1Toks⟩⟩, ⟨⟨hC0Pop, hC0Acc⟩, ⟨⟨hC1Pop, hC1Acc⟩, hRetK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- 0x1010744..0x1010748 (insns 62..63): mov x0, x21; mov w1, #1
    let rb7 : MachineRegs := { rb6 with x0 := gWgAddr, x1 := 1#64 }
    have hseq3 : evalPureSeq cMainPc cMainWords 62 2 rb6 = some (0x101074c#64, rb7) := by
      let r3a : MachineRegs := { rb6 with x0 := gWgAddr }
      refine evalPureSeq_cons (rb1 := r3a) rfl
        (by rw [evalWord_mov64 (rd := .x0) (rm := .x21) (by decide)]
            have : rb6.readReg64 .x21 = gWgAddr := hregs6.2.2.2.1
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_one rfl ?_
      rw [evalWord_movz32 (rd := .x1) (imm := 1#16) (hw := 0) (by decide)]; rfl
    mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 62 2 (by decide) hseq3)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- 0x101074c (insn 64): stp x25, x19, [x22, #0x18]!
    mt_apply (wpStop_stp64_preIdx (pc := 0x101074c#64) (ea := gArgsAddr + 24#64) (off := 24#64)
      (word := 0xa981ced9#32) (old1 := a18) (old2 := a20) (rn := .x22) (rt1 := .x25) (rt2 := .x19)
      (rb := rb7) (r := none) (by decide) (by decide) (fun h => by cases h)
      (by change rb6.x22 + 24#64 = gArgsAddr + 24#64; rw [hx22_6]))
    mt_splitl []; · mt_apply (cmWord 64 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [ha18]; · mt_exact ha18
    mt_splitl [ha20]; · rw [show gArgsAddr + 24#64 + 8#64 = gArgsAddr + 32#64 by decide]; mt_exact ha20
    mt_intro hR hM ha18 ha20
    have ha18Rew : ptsTo64 (Extra := Extra) (gArgsAddr + 24#64) (.own 1) (rb7.readReg64 .x25) ⊢
        ptsTo64 (gArgsAddr + 24#64) (.own 1) (BitVec.ofNat 64 1) := by
      change ptsTo64 _ _ rb6.x25 ⊢ _; rw [hx25_6]
    have ha20Rew : ptsTo64 (Extra := Extra) (gArgsAddr + 24#64 + 8#64) (.own 1) (rb7.readReg64 .x19) ⊢
        ptsTo64 (gArgsAddr + 24#64 + 8#64) (.own 1) (BitVec.ofNat 64 dataBytes.length) := by
      change ptsTo64 _ _ rb6.x19 ⊢ _; rw [hregs6.2.1]
    mt_apply (entails_cut ha18Rew); mt_splitl [ha18]; · mt_exact ha18
    mt_intro ha18
    mt_apply (entails_cut ha20Rew); mt_splitl [ha20]; · mt_exact ha20
    mt_intro ha20
    let rb8 : MachineRegs := { rb7 with x22 := gArgsAddr + 24#64 }
    -- 0x1010750 (insn 65): str x20, [x22, #0x10]
    mt_apply (wpStop_str64_off (pc := 0x1010750#64) (ea := gArgsAddr + 40#64) (off := 16#64)
      (word := 0xf9000ad4#32) (old := a28) (rn := .x22) (rt := .x20)
      (rb := rb8) (r := none) (by decide) (by decide) (by decide)
      (by change gArgsAddr + 24#64 + 16#64 = gArgsAddr + 40#64; decide))
    mt_splitl []; · mt_apply (cmWord 65 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [ha28]; · mt_exact ha28
    mt_intro hR hM ha28
    have ha28Rew : ptsTo64 (Extra := Extra) (gArgsAddr + 40#64) (.own 1) (rb8.readReg64 .x20) ⊢
        ptsTo64 (gArgsAddr + 24#64 + 16#64) (.own 1) (BitVec.ofNat 64 nchunks) := by
      change ptsTo64 (gArgsAddr + 40#64) _ rb6.x20 ⊢ _
      rw [hregs6.2.2.1, show gArgsAddr + 24#64 + 16#64 = gArgsAddr + 40#64 by decide]
    mt_apply (entails_cut ha28Rew); mt_splitl [ha28]; · mt_exact ha28
    mt_intro ha28
    -- 0x1010754 (insn 66): bl mt_wg_add (k = 1)
    let rb9 : MachineRegs := { rb8 with x30 := 0x1010758#64 }
    mt_apply (wpStop_pure_step (pc := 0x1010754#64) (pc' := wgAddPc)
      (word := 0x97fffebe#32) (rb := rb8) (rb' := rb9) (by decide)
      (by rw [evalWord_bl (off := wgAddPc - 0x1010754#64) (by decide)]; rfl))
    mt_splitl []; · mt_apply (cmWord 66 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (rt.wg_add_one_spec (N := nWg) (E := ⊤) (pc := wgAddPc) (wg := gWgAddr)
      (γ := γWg) (M := 4) (k := 1) (Q := WorkerPost g) (rb := rb9) (r := none)
      rfl (Namespace.sub_top nWg) rfl rfl (by omega))
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hWg
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hWgAdd]; · mt_exact hWgAdd
    mt_intro %rb10 %hpr10 hR hM hWgAdd hTok1
    have hregs10 : MainRegsOk spF dataBytes.length nchunks rb10 :=
      mainRegsOk_of_callee (a := rb9) hregs6 hpr10
    have hx22_10 : rb10.x22 = gArgsAddr + 24#64 := hpr10.2.2.2.1
    have hx23_10 : rb10.x23 = producerWorkerPc := hpr10.2.2.2.2.1.trans hx23_6
    have hx24_10 : rb10.x24 = 0x1032970#64 := hpr10.2.2.2.2.2.1.trans hx24_6
    -- 0x1010758..0x1010764 (insns 67..70): add x2, x24, #2 lsl 12; mov x0, x23; mov x1, x22; bl mt_spawn
    let rb11 : MachineRegs :=
      { rb10 with
        x2 := 0x1034970#64
        x0 := producerWorkerPc
        x1 := gArgsAddr + 24#64
        x30 := 0x1010768#64 }
    have hseq4 : evalPureSeq cMainPc cMainWords 67 4 rb10 = some (spawnPc, rb11) := by
      let r4a : MachineRegs := { rb10 with x2 := 0x1034970#64 }
      let r4b : MachineRegs := { r4a with x0 := producerWorkerPc }
      let r4c : MachineRegs := { r4b with x1 := gArgsAddr + 24#64 }
      refine evalPureSeq_cons (rb1 := r4a) rfl
        (by rw [evalWord_addImm64 (rd := .x2) (rn := .x24) (imm := 2#12) (sh := true) (by decide)]
            change some (0x101075c#64, rb10.writeReg64 .x2 (rb10.x24 + (2#64 <<< 12))) = _
            rw [hx24_10]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r4b) rfl
        (by rw [evalWord_mov64 (rd := .x0) (rm := .x23) (by decide)]
            have : r4a.readReg64 .x23 = producerWorkerPc := hx23_10
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r4c) rfl
        (by rw [evalWord_mov64 (rd := .x1) (rm := .x22) (by decide)]
            have : r4b.readReg64 .x22 = gArgsAddr + 24#64 := hx22_10
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_one rfl ?_
      rw [evalWord_bl (off := spawnPc - 0x1010764#64) (by decide)]; rfl
    mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 67 4 (by decide) hseq4)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- Spawn worker 1 (producer 1)
    let P_p1 : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗ codeWords producerWorkerPc producerWorkerWords ∗
            rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length nchunks) ∗
            rt.Cond nNotFull gNotFullAddr ∗ rt.Cond nNotEmpty gNotEmptyAddr ∗
            rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
            ptsTo64 (gArgsAddr + 24#64) (.own 1) (BitVec.ofNat 64 1) ∗
            ptsTo64 (gArgsAddr + 24#64 + 8#64) (.own 1) (BitVec.ofNat 64 dataBytes.length) ∗
            ptsTo64 (gArgsAddr + 24#64 + 16#64) (.own 1) (BitVec.ofNat 64 nchunks) ∗
            rt.WgWorkerTok γWg 1 ∗
            ghostHalf g.γPush1 0 ∗ exclTok g.γPDone1 ∗
            sepBigMt ((prodIndicesFrom nchunks 1).map (fun idx => setElem g.γRem idx)))
    let F_afterP1 : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗ codeWords summarizeBytesPc summarizeBytesWords ∗
            codeWords consumerWorkerPc consumerWorkerWords ∗
            codeWords cMainPc cMainWords ∗
            rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length nchunks) ∗
            rt.Cond nNotFull gNotFullAddr ∗ rt.Cond nNotEmpty gNotEmptyAddr ∗
            rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) ∗
            rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
            inv nFin.mask (FinalInv g dataBytes) ∗
            ptsToBytes gDataAddr .discard dataBytes ∗
            ptsTo64 spF (.own 1) l0 ∗ ptsTo64 (spF + 8#64) (.own 1) l8 ∗
            MainFrame spF x29s retPc ∗
            rt.WgAdder γWg 2 ∗ rt.WgWaiter γWg ∗
            ptsToBytes (0x1036970#64 - 8192#64) (.own 1) s2Bs ∗
            ptsToBytes (0x1038970#64 - 8192#64) (.own 1) s3Bs ∗
            (ghostHalf g.γPop0 0 ∗ ghostHalf g.γAcc0 0) ∗
            (ghostHalf g.γPop1 0 ∗ ghostHalf g.γAcc1 0) ∗
            (∀ rbEnd : MachineRegs, regsOwnAt (Extra := Extra) mainTid rbEnd -∗
              wpStop Program.pureMem stop mainTid ⊤ retPc))
    have hChildP1 : ∀ (childTid : Tid) (childRb : MachineRegs) (stackBytes' : List (BitVec 8)),
        2 ≤ childTid → childRb.x0 = gArgsAddr + 24#64 → childRb.sp = 0x1034970#64 →
        childRb.x30 = spawnPc + 60#64 → stackBytes'.length = 8192 →
        iprop((□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗
                  wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
              P_p1 ∗ multiThreaded ∗ ptsToBytes (0x1034970#64 - BitVec.ofNat 64 8192) (.own 1) stackBytes' ∗
              regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗ tpidrOwnAt childTid .discard tp ∗
              ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗
              erasedTrace) ⊢ wpStop Program.pureMem stop childTid ⊤ producerWorkerPc := by
      intro childTid childRb stackBytes' _ hx0c hspc _ hstkc
      dsimp only [P_p1]
      mt_start as ⟨#hExitC, ⟨⟨#hRTc, ⟨#hPCc, ⟨#hQMuc, ⟨#hNFc, ⟨#hNEc, ⟨#hWgc,
        ⟨hA0c, ⟨hA8c, ⟨hA16c, ⟨hTokc, ⟨hPushc, ⟨hDonec, hToksc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
        ⟨_, ⟨hStkc, ⟨hRc, ⟨hMc, ⟨_, ⟨_, ⟨_, #hTrc⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (producer_worker_spec rt (g := g) (γWg := γWg) ⟨1, by omega⟩ dataBytes.length nchunks
        hlen rfl (argAddr := gArgsAddr + 24#64) (stackTop := 0x1034970#64) (stackBytes := stackBytes')
        (dqArg := .own 1) (rb := childRb) (by decide) hstkc hx0c hspc)
      mt_splitl []; · mt_exact hRTc
      mt_splitl []; · mt_exact hPCc
      mt_splitl []; · mt_exact hQMuc
      mt_splitl []; · mt_exact hNFc
      mt_splitl []; · mt_exact hNEc
      mt_splitl []; · mt_exact hWgc
      mt_splitl []; · mt_exact hTrc
      mt_splitl []; · mt_modintro; mt_exact hExitC
      mt_frame
    have hParentAfterP1 : ∀ rb12 : MachineRegs, PreservesCalleeRegs rb11 rb12 →
        iprop(multiThreaded ∗ regsOwnAt mainTid rb12 ∗ exclMonAt mainTid none ∗
              tpidrOwnAt mainTid dqTp tp ∗ ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid mainTid (fragSigMask sm)) ∗ erasedTrace ∗ F_afterP1) ⊢
          wpStop Program.pureMem stop mainTid ⊤ 0x1010768#64 := by
      intro rb12 hpr12
      have hregs12 : MainRegsOk spF dataBytes.length nchunks rb12 :=
        mainRegsOk_of_callee (a := rb11) hregs10 hpr12
      have hx24_12 : rb12.x24 = 0x1032970#64 := hpr12.2.2.2.2.2.1.trans hx24_10
      dsimp only [F_afterP1]
      mt_start as ⟨#hMT, ⟨hR, ⟨hM, ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hTr,
        ⟨#hRT, ⟨#hSumCode, ⟨#hConsCode, ⟨#hCode,
        ⟨#hQMu, ⟨#hNF, ⟨#hNE, ⟨#hResMu, ⟨#hWg, ⟨#hFin, ⟨#hData,
        ⟨hLocX, ⟨hLocS, ⟨hFrame, ⟨hWgAdd, ⟨hWgWait,
        ⟨hS2, ⟨hS3, ⟨⟨hC0Pop, hC0Acc⟩, ⟨⟨hC1Pop, hC1Acc⟩, hRetK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      -- 0x1010768..0x1010770 (insns 71..73): mov x0, x21; mov w1, #1; bl mt_wg_add (k = 2)
      let rb13 : MachineRegs := { rb12 with x0 := gWgAddr, x1 := 1#64, x30 := 0x1010774#64 }
      have hseq5 : evalPureSeq cMainPc cMainWords 71 3 rb12 = some (wgAddPc, rb13) := by
        let r5a : MachineRegs := { rb12 with x0 := gWgAddr }
        let r5b : MachineRegs := { r5a with x1 := 1#64 }
        refine evalPureSeq_cons (rb1 := r5a) rfl
          (by rw [evalWord_mov64 (rd := .x0) (rm := .x21) (by decide)]
              have : rb12.readReg64 .x21 = gWgAddr := hregs12.2.2.2.1
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r5b) rfl
          (by rw [evalWord_movz32 (rd := .x1) (imm := 1#16) (hw := 0) (by decide)]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_bl (off := wgAddPc - 0x1010770#64) (by decide)]; rfl
      mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 71 3 (by decide) hseq5)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (rt.wg_add_one_spec (N := nWg) (E := ⊤) (pc := wgAddPc) (wg := gWgAddr)
        (γ := γWg) (M := 4) (k := 2) (Q := WorkerPost g) (rb := rb13) (r := none)
        rfl (Namespace.sub_top nWg) rfl rfl (by omega))
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hWg
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hWgAdd]; · mt_exact hWgAdd
      mt_intro %rb14 %hpr14 hR hM hWgAdd hTok2
      have hregs14 : MainRegsOk spF dataBytes.length nchunks rb14 :=
        mainRegsOk_of_callee (a := rb13) hregs12 hpr14
      have hx24_14 : rb14.x24 = 0x1032970#64 := hpr14.2.2.2.2.2.1.trans hx24_12
      -- 0x1010774..0x1010788 (insns 74..79): nop; adr x22, consumer_worker; add x2, x24, #4 lsl 12; mov x0, x22; mov x1, xzr; bl mt_spawn
      let rb15 : MachineRegs :=
        { rb14 with
          x22 := consumerWorkerPc
          x2 := 0x1036970#64
          x0 := consumerWorkerPc
          x1 := 0#64
          x30 := 0x101078c#64 }
      have hseq6 : evalPureSeq cMainPc cMainWords 74 6 rb14 = some (spawnPc, rb15) := by
        let r6a : MachineRegs := { rb14 with x22 := consumerWorkerPc }
        let r6b : MachineRegs := { r6a with x2 := 0x1036970#64 }
        let r6c : MachineRegs := { r6b with x0 := consumerWorkerPc }
        let r6d : MachineRegs := { r6c with x1 := 0#64 }
        refine evalPureSeq_cons (rb1 := rb14) rfl (evalWord_nop (by decide)) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r6a) rfl
          (by rw [evalWord_adr (rd := .x22) (off := consumerWorkerPc - 0x1010778#64) (by decide)]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r6b) rfl
          (by rw [evalWord_addImm64 (rd := .x2) (rn := .x24) (imm := 4#12) (sh := true) (by decide)]
              change some (0x1010780#64, r6a.writeReg64 .x2 (rb14.x24 + (4#64 <<< 12))) = _
              rw [hx24_14]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r6c) rfl
          (by rw [evalWord_mov64 (rd := .x0) (rm := .x22) (by decide)]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := r6d) rfl
          (by rw [evalWord_mov64 (rd := .x1) (rm := .xzr) (by decide)]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_bl (off := spawnPc - 0x1010788#64) (by decide)]; rfl
      mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 74 6 (by decide) hseq6)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- Spawn worker 2 (consumer 0)
      let P_c0 : MtIPropFor Extra :=
        iprop(rt.RuntimeCode ∗ codeWords summarizeBytesPc summarizeBytesWords ∗
              codeWords consumerWorkerPc consumerWorkerWords ∗
              rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length nchunks) ∗
              rt.Cond nNotFull gNotFullAddr ∗ rt.Cond nNotEmpty gNotEmptyAddr ∗
              rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) ∗
              rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
              inv nFin.mask (FinalInv g dataBytes) ∗
              ptsToBytes gDataAddr .discard dataBytes ∗
              rt.WgWorkerTok γWg 2 ∗
              ghostHalf g.γPop0 0 ∗ ghostHalf g.γAcc0 0)
      let F_afterC0 : MtIPropFor Extra :=
        iprop(rt.RuntimeCode ∗ codeWords summarizeBytesPc summarizeBytesWords ∗
              codeWords consumerWorkerPc consumerWorkerWords ∗
              codeWords cMainPc cMainWords ∗
              rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length nchunks) ∗
              rt.Cond nNotFull gNotFullAddr ∗ rt.Cond nNotEmpty gNotEmptyAddr ∗
              rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) ∗
              rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
              inv nFin.mask (FinalInv g dataBytes) ∗
              ptsToBytes gDataAddr .discard dataBytes ∗
              ptsTo64 spF (.own 1) l0 ∗ ptsTo64 (spF + 8#64) (.own 1) l8 ∗
              MainFrame spF x29s retPc ∗
              rt.WgAdder γWg 3 ∗ rt.WgWaiter γWg ∗
              ptsToBytes (0x1038970#64 - 8192#64) (.own 1) s3Bs ∗
              (ghostHalf g.γPop1 0 ∗ ghostHalf g.γAcc1 0) ∗
              (∀ rbEnd : MachineRegs, regsOwnAt (Extra := Extra) mainTid rbEnd -∗
                wpStop Program.pureMem stop mainTid ⊤ retPc))
      have hChildC0 : ∀ (childTid : Tid) (childRb : MachineRegs) (stackBytes' : List (BitVec 8)),
          2 ≤ childTid → childRb.x0 = 0#64 → childRb.sp = 0x1036970#64 →
          childRb.x30 = spawnPc + 60#64 → stackBytes'.length = 8192 →
          iprop((□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗
                    wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
                P_c0 ∗ multiThreaded ∗ ptsToBytes (0x1036970#64 - BitVec.ofNat 64 8192) (.own 1) stackBytes' ∗
                regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗ tpidrOwnAt childTid .discard tp ∗
                ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                erasedTrace) ⊢ wpStop Program.pureMem stop childTid ⊤ consumerWorkerPc := by
        intro childTid childRb stackBytes' _ _ hspc _ hstkc
        dsimp only [P_c0]
        mt_start as ⟨#hExitC, ⟨⟨#hRTc, ⟨#hSCc, ⟨#hCCc, ⟨#hQMuc, ⟨#hNFc, ⟨#hNEc, ⟨#hRMuc, ⟨#hWgc,
          ⟨#hFinc, ⟨#hDatac, ⟨hTokc, ⟨hPopc, hAccc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
          ⟨_, ⟨hStkc, ⟨hRc, ⟨hMc, ⟨_, ⟨_, ⟨_, #hTrc⟩⟩⟩⟩⟩⟩⟩⟩⟩
        mt_apply (consumer_worker_spec rt (g := g) (γWg := γWg) ⟨0, by omega⟩ dataBytes hlen
          (stackTop := 0x1036970#64) (stackBytes := stackBytes') (rb := childRb) (by decide) hstkc hspc)
        mt_splitl []; · mt_exact hRTc
        mt_splitl []; · mt_exact hSCc
        mt_splitl []; · mt_exact hCCc
        mt_splitl []; · mt_exact hQMuc
        mt_splitl []; · mt_exact hNFc
        mt_splitl []; · mt_exact hNEc
        mt_splitl []; · mt_exact hRMuc
        mt_splitl []; · mt_exact hWgc
        mt_splitl []; · mt_exact hFinc
        mt_splitl []; · mt_exact hDatac
        mt_splitl []; · mt_exact hTrc
        mt_splitl []; · mt_modintro; mt_exact hExitC
        mt_frame
      have hParentAfterC0 : ∀ rb16 : MachineRegs, PreservesCalleeRegs rb15 rb16 →
          iprop(multiThreaded ∗ regsOwnAt mainTid rb16 ∗ exclMonAt mainTid none ∗
                tpidrOwnAt mainTid dqTp tp ∗ ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
                ownMtFrag (atTid mainTid (fragSigMask sm)) ∗ erasedTrace ∗ F_afterC0) ⊢
            wpStop Program.pureMem stop mainTid ⊤ 0x101078c#64 := by
        intro rb16 hpr16
        have hregs16 : MainRegsOk spF dataBytes.length nchunks rb16 :=
          mainRegsOk_of_callee (a := rb15) hregs14 hpr16
        have hx22_16 : rb16.x22 = consumerWorkerPc := hpr16.2.2.2.1
        have hx24_16 : rb16.x24 = 0x1032970#64 := hpr16.2.2.2.2.2.1.trans hx24_14
        dsimp only [F_afterC0]
        mt_start as ⟨#hMT, ⟨hR, ⟨hM, ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hTr,
          ⟨#hRT, ⟨#hSumCode, ⟨#hConsCode, ⟨#hCode,
          ⟨#hQMu, ⟨#hNF, ⟨#hNE, ⟨#hResMu, ⟨#hWg, ⟨#hFin, ⟨#hData,
          ⟨hLocX, ⟨hLocS, ⟨hFrame, ⟨hWgAdd, ⟨hWgWait,
          ⟨hS3, ⟨⟨hC1Pop, hC1Acc⟩, hRetK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        -- 0x101078c..0x1010794 (insns 80..82): mov x0, x21; mov w1, #1; bl mt_wg_add (k = 3)
        let rb17 : MachineRegs := { rb16 with x0 := gWgAddr, x1 := 1#64, x30 := 0x1010798#64 }
        have hseq7 : evalPureSeq cMainPc cMainWords 80 3 rb16 = some (wgAddPc, rb17) := by
          let r7a : MachineRegs := { rb16 with x0 := gWgAddr }
          let r7b : MachineRegs := { r7a with x1 := 1#64 }
          refine evalPureSeq_cons (rb1 := r7a) rfl
            (by rw [evalWord_mov64 (rd := .x0) (rm := .x21) (by decide)]
                have : rb16.readReg64 .x21 = gWgAddr := hregs16.2.2.2.1
                rw [this]; rfl) (by decide) ?_
          refine evalPureSeq_cons (rb1 := r7b) rfl
            (by rw [evalWord_movz32 (rd := .x1) (imm := 1#16) (hw := 0) (by decide)]; rfl) (by decide) ?_
          refine evalPureSeq_one rfl ?_
          rw [evalWord_bl (off := wgAddPc - 0x1010794#64) (by decide)]; rfl
        mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 80 3 (by decide) hseq7)
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_intro hR
        mt_apply (rt.wg_add_one_spec (N := nWg) (E := ⊤) (pc := wgAddPc) (wg := gWgAddr)
          (γ := γWg) (M := 4) (k := 3) (Q := WorkerPost g) (rb := rb17) (r := none)
          rfl (Namespace.sub_top nWg) rfl rfl (by omega))
        mt_splitl []; · mt_exact hRT
        mt_splitl []; · mt_exact hWg
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hM]; · mt_exact hM
        mt_splitl [hWgAdd]; · mt_exact hWgAdd
        mt_intro %rb18 %hpr18 hR hM hWgAdd hTok3
        have hregs18 : MainRegsOk spF dataBytes.length nchunks rb18 :=
          mainRegsOk_of_callee (a := rb17) hregs16 hpr18
        have hx22_18 : rb18.x22 = consumerWorkerPc := hpr18.2.2.2.1.trans hx22_16
        have hx24_18 : rb18.x24 = 0x1032970#64 := hpr18.2.2.2.2.2.1.trans hx24_16
        -- 0x1010798..0x10107a4 (insns 83..86): add x2, x24, #6 lsl 12; mov x0, x22; mov x1, xzr; bl mt_spawn
        let rb19 : MachineRegs :=
          { rb18 with
            x2 := 0x1038970#64
            x0 := consumerWorkerPc
            x1 := 0#64
            x30 := 0x10107a8#64 }
        have hseq8 : evalPureSeq cMainPc cMainWords 83 4 rb18 = some (spawnPc, rb19) := by
          let r8a : MachineRegs := { rb18 with x2 := 0x1038970#64 }
          let r8b : MachineRegs := { r8a with x0 := consumerWorkerPc }
          let r8c : MachineRegs := { r8b with x1 := 0#64 }
          refine evalPureSeq_cons (rb1 := r8a) rfl
            (by rw [evalWord_addImm64 (rd := .x2) (rn := .x24) (imm := 6#12) (sh := true) (by decide)]
                change some (0x101079c#64, rb18.writeReg64 .x2 (rb18.x24 + (6#64 <<< 12))) = _
                rw [hx24_18]; rfl) (by decide) ?_
          refine evalPureSeq_cons (rb1 := r8b) rfl
            (by rw [evalWord_mov64 (rd := .x0) (rm := .x22) (by decide)]
                have : r8a.readReg64 .x22 = consumerWorkerPc := hx22_18
                rw [this]; rfl) (by decide) ?_
          refine evalPureSeq_cons (rb1 := r8c) rfl
            (by rw [evalWord_mov64 (rd := .x1) (rm := .xzr) (by decide)]; rfl) (by decide) ?_
          refine evalPureSeq_one rfl ?_
          rw [evalWord_bl (off := spawnPc - 0x10107a4#64) (by decide)]; rfl
        mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 83 4 (by decide) hseq8)
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hR]; · mt_exact hR
        mt_intro hR
        -- Spawn worker 3 (consumer 1)
        let P_c1 : MtIPropFor Extra :=
          iprop(rt.RuntimeCode ∗ codeWords summarizeBytesPc summarizeBytesWords ∗
                codeWords consumerWorkerPc consumerWorkerWords ∗
                rt.Mutex nQMu gQMuAddr (QInv g dataBytes.length nchunks) ∗
                rt.Cond nNotFull gNotFullAddr ∗ rt.Cond nNotEmpty gNotEmptyAddr ∗
                rt.Mutex nResMu gResMuAddr (ResInv g dataBytes) ∗
                rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
                inv nFin.mask (FinalInv g dataBytes) ∗
                ptsToBytes gDataAddr .discard dataBytes ∗
                rt.WgWorkerTok γWg 3 ∗
                ghostHalf g.γPop1 0 ∗ ghostHalf g.γAcc1 0)
        let F_afterC1 : MtIPropFor Extra :=
          iprop(rt.RuntimeCode ∗ codeWords summarizeBytesPc summarizeBytesWords ∗
                codeWords cMainPc cMainWords ∗
                rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
                inv nFin.mask (FinalInv g dataBytes) ∗
                ptsToBytes gDataAddr .discard dataBytes ∗
                ptsTo64 spF (.own 1) l0 ∗ ptsTo64 (spF + 8#64) (.own 1) l8 ∗
                MainFrame spF x29s retPc ∗
                rt.WgAdder γWg 4 ∗ rt.WgWaiter γWg ∗
                (∀ rbEnd : MachineRegs, regsOwnAt (Extra := Extra) mainTid rbEnd -∗
                  wpStop Program.pureMem stop mainTid ⊤ retPc))
        have hChildC1 : ∀ (childTid : Tid) (childRb : MachineRegs) (stackBytes' : List (BitVec 8)),
            2 ≤ childTid → childRb.x0 = 0#64 → childRb.sp = 0x1038970#64 →
            childRb.x30 = spawnPc + 60#64 → stackBytes'.length = 8192 →
            iprop((□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗
                      wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
                  P_c1 ∗ multiThreaded ∗ ptsToBytes (0x1038970#64 - BitVec.ofNat 64 8192) (.own 1) stackBytes' ∗
                  regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗ tpidrOwnAt childTid .discard tp ∗
                  ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                  erasedTrace) ⊢ wpStop Program.pureMem stop childTid ⊤ consumerWorkerPc := by
          intro childTid childRb stackBytes' _ _ hspc _ hstkc
          dsimp only [P_c1]
          mt_start as ⟨#hExitC, ⟨⟨#hRTc, ⟨#hSCc, ⟨#hCCc, ⟨#hQMuc, ⟨#hNFc, ⟨#hNEc, ⟨#hRMuc, ⟨#hWgc,
            ⟨#hFinc, ⟨#hDatac, ⟨hTokc, ⟨hPopc, hAccc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
            ⟨_, ⟨hStkc, ⟨hRc, ⟨hMc, ⟨_, ⟨_, ⟨_, #hTrc⟩⟩⟩⟩⟩⟩⟩⟩⟩
          mt_apply (consumer_worker_spec rt (g := g) (γWg := γWg) ⟨1, by omega⟩ dataBytes hlen
            (stackTop := 0x1038970#64) (stackBytes := stackBytes') (rb := childRb) (by decide) hstkc hspc)
          mt_splitl []; · mt_exact hRTc
          mt_splitl []; · mt_exact hSCc
          mt_splitl []; · mt_exact hCCc
          mt_splitl []; · mt_exact hQMuc
          mt_splitl []; · mt_exact hNFc
          mt_splitl []; · mt_exact hNEc
          mt_splitl []; · mt_exact hRMuc
          mt_splitl []; · mt_exact hWgc
          mt_splitl []; · mt_exact hFinc
          mt_splitl []; · mt_exact hDatac
          mt_splitl []; · mt_exact hTrc
          mt_splitl []; · mt_modintro; mt_exact hExitC
          mt_frame
        have hParentAfterC1 : ∀ rb20 : MachineRegs, PreservesCalleeRegs rb19 rb20 →
            iprop(multiThreaded ∗ regsOwnAt mainTid rb20 ∗ exclMonAt mainTid none ∗
                  tpidrOwnAt mainTid dqTp tp ∗ ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
                  ownMtFrag (atTid mainTid (fragSigMask sm)) ∗ erasedTrace ∗ F_afterC1) ⊢
              wpStop Program.pureMem stop mainTid ⊤ 0x10107a8#64 := by
          intro rb20 hpr20
          have hregs20 : MainRegsOk spF dataBytes.length nchunks rb20 :=
            mainRegsOk_of_callee (a := rb19) hregs18 hpr20
          dsimp only [F_afterC1]
          mt_start as ⟨_, ⟨hR, ⟨hM, ⟨_, ⟨_, ⟨_, ⟨#hTr,
            ⟨#hRT, ⟨#hSumCode, ⟨#hCode, ⟨#hWg, ⟨#hFin, ⟨#hData,
            ⟨hLocX, ⟨hLocS, ⟨hFrame, ⟨hWgAdd, ⟨hWgWait, hRetK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
          mt_apply (c_main_wait_and_verify rt (g := g) (γWg := γWg) dataBytes hlen
            (spF := spF) (x29s := x29s) (retPc := retPc) (l0 := l0) (l8 := l8) (rb := rb20) hsp16 hregs20)
          mt_frame
        mt_apply (rt.spawn_spec_ret (E := ⊤) (fn := consumerWorkerPc) (arg := 0#64)
          (stackTop := 0x1038970#64) (stackSize := 8192) (stackBytes := s3Bs)
          (rb := rb19) (r := none) (dq := dqTp) (tp := tp) (sas := sas) (sm := sm)
          (P_child := P_c1) (F := F_afterC1)
          (by decide) (by omega) (by omega) hs3L rfl rfl rfl (by decide)
          hParentAfterC1 hChildC1)
        mt_splitl []; · mt_exact hRT
        mt_splitl []; · mt_apply mtOrR; mt_exact hMT
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hM]; · mt_exact hM
        mt_splitl [hTp]; · mt_exact hTp
        mt_splitl [hSas]; · mt_exact hSas
        mt_splitl [hSm]; · mt_exact hSm
        mt_splitl []; · mt_exact hTr
        mt_splitl [hS3]; · mt_exact hS3
        mt_splitl [hTok3, hC1Pop, hC1Acc]; · dsimp only [P_c1]; mt_frame
        dsimp only [F_afterC1]; mt_frame
      mt_apply (rt.spawn_spec_ret (E := ⊤) (fn := consumerWorkerPc) (arg := 0#64)
        (stackTop := 0x1036970#64) (stackSize := 8192) (stackBytes := s2Bs)
        (rb := rb15) (r := none) (dq := dqTp) (tp := tp) (sas := sas) (sm := sm)
        (P_child := P_c0) (F := F_afterC0)
        (by decide) (by omega) (by omega) hs2L rfl rfl rfl (by decide)
        hParentAfterC0 hChildC0)
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_apply mtOrR; mt_exact hMT
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hTp]; · mt_exact hTp
      mt_splitl [hSas]; · mt_exact hSas
      mt_splitl [hSm]; · mt_exact hSm
      mt_splitl []; · mt_exact hTr
      mt_splitl [hS2]; · mt_exact hS2
      mt_splitl [hTok2, hC0Pop, hC0Acc]; · dsimp only [P_c0]; mt_frame
      dsimp only [F_afterC0]; mt_frame
    mt_apply (rt.spawn_spec_ret (E := ⊤) (fn := producerWorkerPc) (arg := gArgsAddr + 24#64)
      (stackTop := 0x1034970#64) (stackSize := 8192) (stackBytes := s1Bs)
      (rb := rb11) (r := none) (dq := dqTp) (tp := tp) (sas := sas) (sm := sm)
      (P_child := P_p1) (F := F_afterP1)
      (by decide) (by omega) (by omega) hs1L rfl rfl rfl (by decide)
      hParentAfterP1 hChildP1)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_apply mtOrR; mt_exact hMT
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hTp]; · mt_exact hTp
    mt_splitl [hSas]; · mt_exact hSas
    mt_splitl [hSm]; · mt_exact hSm
    mt_splitl []; · mt_exact hTr
    mt_splitl [hS1]; · mt_exact hS1
    mt_splitl [ha18, ha20, ha28, hTok1, hP1Push, hP1Done, hP1Toks]; · dsimp only [P_p1]; mt_frame
    dsimp only [F_afterP1]; mt_frame
  mt_apply (rt.spawn_spec_ret (E := ⊤) (fn := producerWorkerPc) (arg := gArgsAddr)
    (stackTop := 0x1032970#64) (stackSize := 8192) (stackBytes := s0Bs)
    (rb := rb5) (r := none) (dq := dqTp) (tp := tp) (sas := sas) (sm := sm)
    (P_child := P_p0) (F := F_afterP0)
    (by decide) (by omega) (by omega) hs0L rfl rfl rfl (by decide)
    hParentAfterP0 hChildP0)
  mt_splitl []; · mt_exact hRT
  mt_splitl [hSingle]; · mt_apply mtOrL; mt_exact hSingle
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl []; · mt_exact hTr
  mt_splitl [hS0]; · mt_exact hS0
  mt_splitl [ha0, ha8, ha10, hTok0, hP0Push, hP0Done, hP0Toks]; · dsimp only [P_p0]; mt_frame
  dsimp only [F_afterP0]; mt_frame

/-! ## 3. Full Parametric `c_main` Entry Specification (`0x101064c`) -/

/-- Parametric specification of `c_main` (`0x101064c`, 122 insns) over an abstract `rt`. -/
public theorem c_main_spec
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {rb : MachineRegs} {stdinBs : List (BitVec 8)}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {mainStkBs dataInitBs qInitBs argsInitBs stacksInitBs : List (BitVec 8)}
    {oldQMu oldQCount oldNF oldQTail oldNE oldPD oldWg oldQHead oldResMu : BitVec 32}
    {oldTC oldTB oldTS oldTX : BitVec 64}
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hmainStk : mainStkBs.length = 112)
    (hdataLen : dataInitBs.length = 65536)
    (hqLen : qInitBs.length = 128)
    (hargsLen : argsInitBs.length = 96)
    (hstacksLen : stacksInitBs.length = 32768) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) summarizeBytesPc summarizeBytesWords ∗
          codeWords (Extra := Extra) producerWorkerPc producerWorkerWords ∗
          codeWords (Extra := Extra) consumerWorkerPc consumerWorkerWords ∗
          codeWords (Extra := Extra) cMainPc cMainWords ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid dqTp tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ownMtFrag (atTid mainTid (fragStdin stdinBs)) ∗
          ptsToBytes (rb.sp - 112#64) (.own 1) mainStkBs ∗
          ptsTo32 gQMuAddr (.own 1) oldQMu ∗
          ptsTo32 gQCountAddr (.own 1) oldQCount ∗
          ptsTo32 gNotFullAddr (.own 1) oldNF ∗
          ptsTo32 gQTailAddr (.own 1) oldQTail ∗
          ptsToBytes gDataAddr (.own 1) dataInitBs ∗
          ptsToBytes gQAddr (.own 1) qInitBs ∗
          ptsTo32 gNotEmptyAddr (.own 1) oldNE ∗
          ptsTo32 gProdDoneAddr (.own 1) oldPD ∗
          ptsTo32 gWgAddr (.own 1) oldWg ∗
          ptsTo32 gQHeadAddr (.own 1) oldQHead ∗
          ptsTo32 gResMuAddr (.own 1) oldResMu ∗
          ptsTo64 gTotChunksAddr (.own 1) oldTC ∗
          ptsTo64 gTotBytesAddr (.own 1) oldTB ∗
          ptsTo64 gTotSumAddr (.own 1) oldTS ∗
          ptsTo64 gTotXorAddr (.own 1) oldTX ∗
          ptsToBytes gArgsAddr (.own 1) argsInitBs ∗
          ptsToBytes gStacksAddr (.own 1) stacksInitBs ∗
          (∀ rbEnd : MachineRegs, regsOwnAt (Extra := Extra) mainTid rbEnd -∗
            wpStop Program.pureMem stop mainTid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ cMainPc := by
  let spF : BitVec 64 := rb.sp - 112#64
  have hspF16 : spF.toNat % 16 = 0 := mod16_sub hsp16 (by decide)
  have hFrameSplit : ptsToBytes (Extra := Extra) spF (.own 1) mainStkBs ⊢
      iprop(∃ (l0 l8 o10 o18 o20 o28 o30 o38 o40 o48 o50 o58 o60 o68 : BitVec 64),
        ptsTo64 spF (.own 1) l0 ∗ ptsTo64 (spF + 8#64) (.own 1) l8 ∗
        ptsTo64 (spF + 16#64) (.own 1) o10 ∗ ptsTo64 (spF + 24#64) (.own 1) o18 ∗
        ptsTo64 (spF + 32#64) (.own 1) o20 ∗ ptsTo64 (spF + 40#64) (.own 1) o28 ∗
        ptsTo64 (spF + 48#64) (.own 1) o30 ∗ ptsTo64 (spF + 56#64) (.own 1) o38 ∗
        ptsTo64 (spF + 64#64) (.own 1) o40 ∗ ptsTo64 (spF + 72#64) (.own 1) o48 ∗
        ptsTo64 (spF + 80#64) (.own 1) o50 ∗ ptsTo64 (spF + 88#64) (.own 1) o58 ∗
        ptsTo64 (spF + 96#64) (.own 1) o60 ∗ ptsTo64 (spF + 104#64) (.own 1) o68) := by
    have h112 := ptsToBytes_split_frame112 (Extra := Extra) (sp := rb.sp) (bs := mainStkBs) hmainStk
    rw [show rb.sp - 112#64 = spF from rfl,
        show rb.sp - 104#64 = spF + 8#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 96#64 = spF + 16#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 88#64 = spF + 24#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 80#64 = spF + 32#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 72#64 = spF + 40#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 64#64 = spF + 48#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 56#64 = spF + 56#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 48#64 = spF + 64#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 40#64 = spF + 72#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 32#64 = spF + 80#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 24#64 = spF + 88#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 16#64 = spF + 96#64 by dsimp only [spF]; bv_omega,
        show rb.sp - 8#64 = spF + 104#64 by dsimp only [spF]; bv_omega] at h112
    exact h112
  mt_start as ⟨#hRT, ⟨#hSumCode, ⟨#hProdCode, ⟨#hConsCode, ⟨#hCode, ⟨#hTr,
    ⟨hSingle, ⟨hR, ⟨hM, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hStdin, ⟨hMainStk,
    ⟨hqMu, ⟨hqc, ⟨hNF, ⟨hqt, ⟨hDataAll, ⟨hQAll, ⟨hNE, ⟨hpd, ⟨hWg, ⟨hqh, ⟨hResMu,
    ⟨htc, ⟨htb, ⟨hts, ⟨htx, ⟨hArgsAll, ⟨hStacksAll, hRetK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hFrameSplit); mt_splitl [hMainStk]; · mt_exact hMainStk
  mt_intro hF
  mt_cases hF as ⟨%l0, hF⟩; mt_cases hF as ⟨%l8, hF⟩
  mt_cases hF as ⟨%o10, hF⟩; mt_cases hF as ⟨%o18, hF⟩
  mt_cases hF as ⟨%o20, hF⟩; mt_cases hF as ⟨%o28, hF⟩
  mt_cases hF as ⟨%o30, hF⟩; mt_cases hF as ⟨%o38, hF⟩
  mt_cases hF as ⟨%o40, hF⟩; mt_cases hF as ⟨%o48, hF⟩
  mt_cases hF as ⟨%o50, hF⟩; mt_cases hF as ⟨%o58, hF⟩
  mt_cases hF as ⟨%o60, hF⟩
  mt_cases hF as ⟨%o68, ⟨hLocX, ⟨hLocS, ⟨hf10, ⟨hf18, ⟨hf20, ⟨hf28, ⟨hf30, ⟨hf38, ⟨hf40, ⟨hf48, ⟨hf50, ⟨hf58, ⟨hf60, hf68⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x101064c..0x1010658 (insns 0..3): sub sp, sp, #0x70; nop; adr x0, g_data; mov w1, #0x10000
  let rb1 : MachineRegs := { rb with sp := spF, x0 := gDataAddr, x1 := 0x10000#64 }
  have hseq0 : evalPureSeq cMainPc cMainWords 0 4 rb = some (0x101065c#64, rb1) := by
    let r0a : MachineRegs := { rb with sp := spF }
    let r0b : MachineRegs := { r0a with x0 := gDataAddr }
    refine evalPureSeq_cons (rb1 := r0a) rfl
      (by rw [evalWord_subImm64 (rd := .sp) (rn := .sp) (imm := 0x70#12) (sh := false) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r0a) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r0b) rfl
      (by rw [evalWord_adr (rd := .x0) (off := gDataAddr - 0x1010654#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_movz32 (rd := .x1) (imm := 1#16) (hw := 16) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 0 4 (by decide) hseq0)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x101065c..0x1010670 (insns 4..9): 6 stp saves
  mt_apply (wpStop_stp64_off (pc := 0x101065c#64) (ea := spF + 16#64) (off := 16#64)
    (word := 0xa9017bfd#32) (old1 := o10) (old2 := o18) (rn := .sp) (rt1 := .x29) (rt2 := .x30)
    (rb := rb1) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cmWord 4 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf10]; · mt_exact hf10
  mt_splitl [hf18]; · rw [show spF + 16#64 + 8#64 = spF + 24#64 by bv_omega]; mt_exact hf18
  mt_intro hR hM hf10 hf18
  mt_apply (wpStop_stp64_off (pc := 0x1010660#64) (ea := spF + 32#64) (off := 32#64)
    (word := 0xa9026ffc#32) (old1 := o20) (old2 := o28) (rn := .sp) (rt1 := .x28) (rt2 := .x27)
    (rb := rb1) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cmWord 5 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf20]; · mt_exact hf20
  mt_splitl [hf28]; · rw [show spF + 32#64 + 8#64 = spF + 40#64 by bv_omega]; mt_exact hf28
  mt_intro hR hM hf20 hf28
  mt_apply (wpStop_stp64_off (pc := 0x1010664#64) (ea := spF + 48#64) (off := 48#64)
    (word := 0xa90367fa#32) (old1 := o30) (old2 := o38) (rn := .sp) (rt1 := .x26) (rt2 := .x25)
    (rb := rb1) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cmWord 6 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf30]; · mt_exact hf30
  mt_splitl [hf38]; · rw [show spF + 48#64 + 8#64 = spF + 56#64 by bv_omega]; mt_exact hf38
  mt_intro hR hM hf30 hf38
  mt_apply (wpStop_stp64_off (pc := 0x1010668#64) (ea := spF + 64#64) (off := 64#64)
    (word := 0xa9045ff8#32) (old1 := o40) (old2 := o48) (rn := .sp) (rt1 := .x24) (rt2 := .x23)
    (rb := rb1) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cmWord 7 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf40]; · mt_exact hf40
  mt_splitl [hf48]; · rw [show spF + 64#64 + 8#64 = spF + 72#64 by bv_omega]; mt_exact hf48
  mt_intro hR hM hf40 hf48
  mt_apply (wpStop_stp64_off (pc := 0x101066c#64) (ea := spF + 80#64) (off := 80#64)
    (word := 0xa90557f6#32) (old1 := o50) (old2 := o58) (rn := .sp) (rt1 := .x22) (rt2 := .x21)
    (rb := rb1) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cmWord 8 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf50]; · mt_exact hf50
  mt_splitl [hf58]; · rw [show spF + 80#64 + 8#64 = spF + 88#64 by bv_omega]; mt_exact hf58
  mt_intro hR hM hf50 hf58
  mt_apply (wpStop_stp64_off (pc := 0x1010670#64) (ea := spF + 96#64) (off := 96#64)
    (word := 0xa9064ff4#32) (old1 := o60) (old2 := o68) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
    (rb := rb1) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (cmWord 9 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf60]; · mt_exact hf60
  mt_splitl [hf68]; · rw [show spF + 96#64 + 8#64 = spF + 104#64 by bv_omega]; mt_exact hf68
  mt_intro hR hM hf60 hf68
  have hPackF :
      iprop(ptsTo64 (Extra := Extra) (spF + 16#64) (.own 1) (rb1.readReg64 .x29) ∗
            ptsTo64 (spF + 16#64 + 8#64) (.own 1) (rb1.readReg64 .x30) ∗
            ptsTo64 (spF + 32#64) (.own 1) (rb1.readReg64 .x28) ∗
            ptsTo64 (spF + 32#64 + 8#64) (.own 1) (rb1.readReg64 .x27) ∗
            ptsTo64 (spF + 48#64) (.own 1) (rb1.readReg64 .x26) ∗
            ptsTo64 (spF + 48#64 + 8#64) (.own 1) (rb1.readReg64 .x25) ∗
            ptsTo64 (spF + 64#64) (.own 1) (rb1.readReg64 .x24) ∗
            ptsTo64 (spF + 64#64 + 8#64) (.own 1) (rb1.readReg64 .x23) ∗
            ptsTo64 (spF + 80#64) (.own 1) (rb1.readReg64 .x22) ∗
            ptsTo64 (spF + 80#64 + 8#64) (.own 1) (rb1.readReg64 .x21) ∗
            ptsTo64 (spF + 96#64) (.own 1) (rb1.readReg64 .x20) ∗
            ptsTo64 (spF + 96#64 + 8#64) (.own 1) (rb1.readReg64 .x19)) ⊢
        MainFrame spF rb.x29 rb.x30 := by
    rw [show spF + 16#64 + 8#64 = spF + 24#64 by bv_omega,
        show spF + 32#64 + 8#64 = spF + 40#64 by bv_omega,
        show spF + 48#64 + 8#64 = spF + 56#64 by bv_omega,
        show spF + 64#64 + 8#64 = spF + 72#64 by bv_omega,
        show spF + 80#64 + 8#64 = spF + 88#64 by bv_omega,
        show spF + 96#64 + 8#64 = spF + 104#64 by bv_omega]
    mt_start as ⟨a10, ⟨a18, ⟨a20, ⟨a28, ⟨a30, ⟨a38, ⟨a40, ⟨a48, ⟨a50, ⟨a58, ⟨a60, a68⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    unfold MainFrame
    mt_splitl [a10]; · mt_exact a10
    mt_splitl [a18]; · mt_exact a18
    mt_exists rb1.readReg64 .x28, rb1.readReg64 .x27, rb1.readReg64 .x26, rb1.readReg64 .x25,
      rb1.readReg64 .x24, rb1.readReg64 .x23, rb1.readReg64 .x22, rb1.readReg64 .x21,
      rb1.readReg64 .x20, rb1.readReg64 .x19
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
  -- 0x1010674 (insn 10): bl mt_read_stdin_limit
  let rb2 : MachineRegs := { rb1 with x30 := 0x1010678#64 }
  mt_apply (wpStop_pure_step (pc := 0x1010674#64) (pc' := readStdinPc)
    (word := 0x97fffed9#32) (rb := rb1) (rb' := rb2) (by decide)
    (by rw [evalWord_bl (off := readStdinPc - 0x1010674#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cmWord 10 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let dataBytes : List (BitVec 8) := stdinBs.take 65536
  have hlen : dataBytes.length ≤ 65536 := List.length_take_le 65536 stdinBs
  let nchunks : Nat := (dataBytes.length + 255) / 256
  have hRead := rt.read_stdin_limit_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (buf := gDataAddr) (rb := rb2) (rem := stdinBs) (oldBuf := dataInitBs) (limit := 65536) (r := none)
    rfl rfl (by omega) (by decide) (by omega)
  dsimp only at hRead
  mt_apply hRead
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hStdin]; · mt_exact hStdin
  mt_splitl [hDataAll]; · mt_exact hDataAll
  mt_splitl [hM]; · mt_exact hM
  mt_intro %rb3 %hpr3 hR _ hDataBuf hM
  rcases hpr3 with ⟨hpr3c, hx0_3⟩
  have hsp3 : rb3.sp = spF := hpr3c.sp_eq
  -- Split dataBytes prefix and persist to .discard!
  have hDataPrefix : ptsToBytes (Extra := Extra) gDataAddr (.own 1) (dataBytes ++ dataInitBs.drop dataBytes.length) ⊢
      ptsToBytes gDataAddr (.own 1) dataBytes := by
    rw [ptsToBytes_append gDataAddr (.own 1) dataBytes (dataInitBs.drop dataBytes.length)
      (by simp [hdataLen]; omega)]
    exact sep_elim_left
  mt_apply (entails_cut hDataPrefix); mt_splitl [hDataBuf]; · mt_exact hDataBuf
  mt_intro hDataOwn
  mt_apply (wpStop_bupd_cut (ptsToBytes_persist gDataAddr (.own 1) dataBytes (by omega)))
  mt_splitl [hDataOwn]; · mt_exact hDataOwn
  mt_intro #hData
  -- 0x1010678..0x101068c (insns 11..16): mov x19, x0; add x8, x0, #0xff; nop; adr x0, g_q_mu; lsr x20, x8, #8; bl mt_mutex_init
  let rb4 : MachineRegs :=
    { rb3 with
      x19 := BitVec.ofNat 64 dataBytes.length
      x8 := BitVec.ofNat 64 dataBytes.length + 255#64
      x0 := gQMuAddr
      x20 := BitVec.ofNat 64 nchunks
      x30 := 0x1010690#64 }
  have hseq1 : evalPureSeq cMainPc cMainWords 11 6 rb3 = some (mutexInitPc, rb4) := by
    let r1a : MachineRegs := { rb3 with x19 := BitVec.ofNat 64 dataBytes.length }
    let r1b : MachineRegs := { r1a with x8 := BitVec.ofNat 64 dataBytes.length + 255#64 }
    let r1c : MachineRegs := { r1b with x0 := gQMuAddr }
    let r1d : MachineRegs := { r1c with x20 := BitVec.ofNat 64 nchunks }
    refine evalPureSeq_cons (rb1 := r1a) rfl
      (by rw [evalWord_mov64 (rd := .x19) (rm := .x0) (by decide)]
          have : rb3.readReg64 .x0 = BitVec.ofNat 64 dataBytes.length := hx0_3
          rw [this]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1b) rfl
      (by rw [evalWord_addImm64 (rd := .x8) (rn := .x0) (imm := 0xff#12) (sh := false) (by decide)]
          change some (0x1010680#64, r1a.writeReg64 .x8 (rb3.x0 + 255#64)) = _
          rw [hx0_3]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1b) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1c) rfl
      (by rw [evalWord_adr (rd := .x0) (off := gQMuAddr - 0x1010684#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r1d) rfl
      (by rw [evalWord_lsr8_64 (rd := .x20) (rn := .x8) (by decide)]
          change some (0x101068c#64, r1c.writeReg64 .x20 ((BitVec.ofNat 64 dataBytes.length + 255#64) >>> 8)) = _
          rw [nchunks_bitvec_eq hlen]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bl (off := mutexInitPc - 0x101068c#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 11 6 (by decide) hseq1)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (rt.mutex_init_spec (E := ⊤) (pc := mutexInitPc) (m := gQMuAddr) (old := oldQMu)
    (rb := rb4) (r := none) rfl rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hqMu]; · mt_exact hqMu
  mt_intro hR hM hqMu
  -- 0x1010690..0x1010698 (insns 17..19): nop; adr x0, g_not_full; bl mt_cond_init
  let rb5 : MachineRegs := { rb4 with x0 := gNotFullAddr, x30 := 0x101069c#64 }
  have hseq2 : evalPureSeq cMainPc cMainWords 17 3 rb4 = some (condInitPc, rb5) := by
    let r2a : MachineRegs := { rb4 with x0 := gNotFullAddr }
    refine evalPureSeq_cons (rb1 := rb4) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r2a) rfl
      (by rw [evalWord_adr (rd := .x0) (off := gNotFullAddr - 0x1010694#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bl (off := condInitPc - 0x1010698#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 17 3 (by decide) hseq2)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (rt.cond_init_spec (E := ⊤) (pc := condInitPc) (c := gNotFullAddr) (old := oldNF)
    (rb := rb5) (r := none) rfl rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hNF]; · mt_exact hNF
  mt_intro hR hM hNF
  -- 0x101069c..0x10106a4 (insns 20..22): nop; adr x0, g_not_empty; bl mt_cond_init
  let rb6 : MachineRegs := { rb5 with x0 := gNotEmptyAddr, x30 := 0x10106a8#64 }
  have hseq3 : evalPureSeq cMainPc cMainWords 20 3 rb5 = some (condInitPc, rb6) := by
    let r3a : MachineRegs := { rb5 with x0 := gNotEmptyAddr }
    refine evalPureSeq_cons (rb1 := rb5) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r3a) rfl
      (by rw [evalWord_adr (rd := .x0) (off := gNotEmptyAddr - 0x10106a0#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bl (off := condInitPc - 0x10106a4#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 20 3 (by decide) hseq3)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (rt.cond_init_spec (E := ⊤) (pc := condInitPc) (c := gNotEmptyAddr) (old := oldNE)
    (rb := rb6) (r := none) rfl rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hNE]; · mt_exact hNE
  mt_intro hR hM hNE
  -- 0x10106a8..0x10106b4 (insns 23..26): adrp x8, 0x1030000; adrp x9, 0x1020000; nop; adr x0, g_res_mu
  let rb7 : MachineRegs := { rb6 with x8 := 0x1030000#64, x9 := 0x1020000#64, x0 := gResMuAddr }
  have hseq4 : evalPureSeq cMainPc cMainWords 23 4 rb6 = some (0x10106b8#64, rb7) := by
    let r4a : MachineRegs := { rb6 with x8 := 0x1030000#64 }
    let r4b : MachineRegs := { r4a with x9 := 0x1020000#64 }
    refine evalPureSeq_cons (rb1 := r4a) rfl
      (by rw [evalWord_adrp (rd := .x8) (off := 0x20000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r4b) rfl
      (by rw [evalWord_adrp (rd := .x9) (off := 0x10000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r4b) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_adr (rd := .x0) (off := gResMuAddr - 0x10106b4#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 23 4 (by decide) hseq4)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10106b8 (insn 27): str wzr, [x8, #0x8dc] (g_q_head := 0)
  mt_apply (wpStop_str32_off (pc := 0x10106b8#64) (ea := gQHeadAddr) (off := 0x8dc#64)
    (word := 0xb908dd1f#32) (old := oldQHead) (rn := .x8) (rt := .xzr)
    (rb := rb7) (r := none) (by decide) (by decide) (by decide)
    (by change 0x1030000#64 + 0x8dc#64 = gQHeadAddr; decide))
  mt_splitl []; · mt_apply (cmWord 27 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hqh]; · mt_exact hqh
  mt_intro hR hM hqh
  -- 0x10106bc (insn 28): adrp x8, 0x1020000
  let rb8 : MachineRegs := { rb7 with x8 := 0x1020000#64 }
  mt_apply (wpStop_pure_step (pc := 0x10106bc#64) (pc' := 0x10106c0#64)
    (word := 0x90000088#32) (rb := rb7) (rb' := rb8) (by decide)
    (by rw [evalWord_adrp (rd := .x8) (off := 0x10000#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cmWord 28 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10106c0 (insn 29): str wzr, [x8, #0x844] (g_q_count := 0)
  mt_apply (wpStop_str32_off (pc := 0x10106c0#64) (ea := gQCountAddr) (off := 0x844#64)
    (word := 0xb908451f#32) (old := oldQCount) (rn := .x8) (rt := .xzr)
    (rb := rb8) (r := none) (by decide) (by decide) (by decide)
    (by change 0x1020000#64 + 0x844#64 = gQCountAddr; decide))
  mt_splitl []; · mt_apply (cmWord 29 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hqc]; · mt_exact hqc
  mt_intro hR hM hqc
  -- 0x10106c4 (insn 30): adrp x8, 0x1030000
  let rb9 : MachineRegs := { rb8 with x8 := 0x1030000#64 }
  mt_apply (wpStop_pure_step (pc := 0x10106c4#64) (pc' := 0x10106c8#64)
    (word := 0x90000108#32) (rb := rb8) (rb' := rb9) (by decide)
    (by rw [evalWord_adrp (rd := .x8) (off := 0x20000#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cmWord 30 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10106c8 (insn 31): str wzr, [x9, #0x84c] (g_q_tail := 0)
  mt_apply (wpStop_str32_off (pc := 0x10106c8#64) (ea := gQTailAddr) (off := 0x84c#64)
    (word := 0xb9084d3f#32) (old := oldQTail) (rn := .x9) (rt := .xzr)
    (rb := rb9) (r := none) (by decide) (by decide) (by decide)
    (by change 0x1020000#64 + 0x84c#64 = gQTailAddr; decide))
  mt_splitl []; · mt_apply (cmWord 31 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hqt]; · mt_exact hqt
  mt_intro hR hM hqt
  -- 0x10106cc (insn 32): str wzr, [x8, #0x8d4] (g_prod_done := 0)
  mt_apply (wpStop_str32_off (pc := 0x10106cc#64) (ea := gProdDoneAddr) (off := 0x8d4#64)
    (word := 0xb908d51f#32) (old := oldPD) (rn := .x8) (rt := .xzr)
    (rb := rb9) (r := none) (by decide) (by decide) (by decide)
    (by change 0x1030000#64 + 0x8d4#64 = gProdDoneAddr; decide))
  mt_splitl []; · mt_apply (cmWord 32 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hpd]; · mt_exact hpd
  mt_intro hR hM hpd
  -- 0x10106d0 (insn 33): bl mt_mutex_init(&g_res_mu)
  let rb10 : MachineRegs := { rb9 with x30 := 0x10106d4#64 }
  mt_apply (wpStop_pure_step (pc := 0x10106d0#64) (pc' := mutexInitPc)
    (word := 0x97fffed5#32) (rb := rb9) (rb' := rb10) (by decide)
    (by rw [evalWord_bl (off := mutexInitPc - 0x10106d0#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cmWord 33 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (rt.mutex_init_spec (E := ⊤) (pc := mutexInitPc) (m := gResMuAddr) (old := oldResMu)
    (rb := rb10) (r := none) rfl rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hResMu]; · mt_exact hResMu
  mt_intro hR hM hResMu
  -- 0x10106d4..0x10106ec (insns 34..40): setup x21=g_wg, x29..x26=0x1030000, x0=x21
  let rb11 : MachineRegs :=
    { rb10 with
      x21 := gWgAddr
      x29 := 0x1030000#64
      x28 := 0x1030000#64
      x27 := 0x1030000#64
      x26 := 0x1030000#64
      x0 := gWgAddr }
  have hseq5 : evalPureSeq cMainPc cMainWords 34 7 rb10 = some (0x10106f0#64, rb11) := by
    let r5a : MachineRegs := { rb10 with x21 := gWgAddr }
    let r5b : MachineRegs := { r5a with x29 := 0x1030000#64 }
    let r5c : MachineRegs := { r5b with x28 := 0x1030000#64 }
    let r5d : MachineRegs := { r5c with x27 := 0x1030000#64 }
    let r5e : MachineRegs := { r5d with x26 := 0x1030000#64 }
    refine evalPureSeq_cons (rb1 := rb10) rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r5a) rfl
      (by rw [evalWord_adr (rd := .x21) (off := gWgAddr - 0x10106d8#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r5b) rfl
      (by rw [evalWord_adrp (rd := .x29) (off := 0x20000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r5c) rfl
      (by rw [evalWord_adrp (rd := .x28) (off := 0x20000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r5d) rfl
      (by rw [evalWord_adrp (rd := .x27) (off := 0x20000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_cons (rb1 := r5e) rfl
      (by rw [evalWord_adrp (rd := .x26) (off := 0x20000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_mov64 (rd := .x0) (rm := .x21) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := cMainPc) (ws := cMainWords) 34 7 (by decide) hseq5)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10106f0..0x10106fc (insns 41..44): zero g_tot_chunks, g_tot_bytes, g_tot_sum, g_tot_xor
  mt_apply (wpStop_str64_off (pc := 0x10106f0#64) (ea := gTotChunksAddr) (off := 0x8e8#64)
    (word := 0xf90477bf#32) (old := oldTC) (rn := .x29) (rt := .xzr)
    (rb := rb11) (r := none) (by decide) (by decide) (by decide)
    (by change 0x1030000#64 + 0x8e8#64 = gTotChunksAddr; decide))
  mt_splitl []; · mt_apply (cmWord 41 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [htc]; · mt_exact htc
  mt_intro hR hM htc
  mt_apply (wpStop_str64_off (pc := 0x10106f4#64) (ea := gTotBytesAddr) (off := 0x8f0#64)
    (word := 0xf9047b9f#32) (old := oldTB) (rn := .x28) (rt := .xzr)
    (rb := rb11) (r := none) (by decide) (by decide) (by decide)
    (by change 0x1030000#64 + 0x8f0#64 = gTotBytesAddr; decide))
  mt_splitl []; · mt_apply (cmWord 42 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [htb]; · mt_exact htb
  mt_intro hR hM htb
  mt_apply (wpStop_str64_off (pc := 0x10106f8#64) (ea := gTotSumAddr) (off := 0x8f8#64)
    (word := 0xf9047f7f#32) (old := oldTS) (rn := .x27) (rt := .xzr)
    (rb := rb11) (r := none) (by decide) (by decide) (by decide)
    (by change 0x1030000#64 + 0x8f8#64 = gTotSumAddr; decide))
  mt_splitl []; · mt_apply (cmWord 43 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hts]; · mt_exact hts
  mt_intro hR hM hts
  mt_apply (wpStop_str64_off (pc := 0x10106fc#64) (ea := gTotXorAddr) (off := 0x900#64)
    (word := 0xf904835f#32) (old := oldTX) (rn := .x26) (rt := .xzr)
    (rb := rb11) (r := none) (by decide) (by decide) (by decide)
    (by change 0x1030000#64 + 0x900#64 = gTotXorAddr; decide))
  mt_splitl []; · mt_apply (cmWord 44 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [htx]; · mt_exact htx
  mt_intro hR hM htx
  -- 0x1010700 (insn 45): bl mt_wg_init(&g_wg)
  let rb12 : MachineRegs := { rb11 with x30 := 0x1010704#64 }
  mt_apply (wpStop_pure_step (pc := 0x1010700#64) (pc' := wgInitPc)
    (word := 0x97fffed1#32) (rb := rb11) (rb' := rb12) (by decide)
    (by rw [evalWord_bl (off := wgInitPc - 0x1010700#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (cmWord 45 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (rt.wg_init_spec (E := ⊤) (pc := wgInitPc) (wg := gWgAddr) (old := oldWg)
    (rb := rb12) (r := none) rfl rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hWg]; · mt_exact hWg
  mt_intro hR hM hWg
  -- Allocate ring buffer, ghost state, FinalInv, mutexes, conds, and waitgroup!
  mt_apply (entails_cut (ptsToRing_of_ptsToBytes128 (bs := qInitBs) hqLen))
  mt_splitl [hQAll]; · mt_exact hQAll
  mt_intro hRingEx; mt_cases hRingEx as ⟨%arr0, hRing0⟩
  mt_apply (wpStop_fupd_cut (prodcons_alloc_ghosts dataBytes (arr := arr0)))
  mt_splitl [hqh, hqt, hqc, hpd, hRing0, htc, htb, hts, htx]
  · mt_splitl [hqh]; · mt_exact hqh
    mt_splitl [hqt]; · mt_exact hqt
    mt_splitl [hqc]; · mt_exact hqc
    mt_splitl [hpd]; · mt_exact hpd
    mt_splitl [hRing0]; · mt_exact hRing0
    mt_splitl [htc]; · mt_exact htc
    mt_splitl [htb]; · mt_exact htb
    mt_splitl [hts]; · mt_exact hts
    mt_exact htx
  mt_intro hGAll
  mt_cases hGAll as ⟨%g, ⟨#hFin, ⟨hQInv, ⟨hResInv, ⟨hP0Res, ⟨hP1Res, ⟨hC0Res, hC1Res⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_fupd_cut (rt.mutex_alloc nQMu ⊤ (m := gQMuAddr) (QInv g dataBytes.length nchunks) (by decide)))
  mt_splitl [hqMu, hQInv]; · mt_frame
  mt_intro #hQMu
  mt_apply (wpStop_fupd_cut (rt.mutex_alloc nResMu ⊤ (m := gResMuAddr) (ResInv g dataBytes) (by decide)))
  mt_splitl [hResMu, hResInv]; · mt_frame
  mt_intro #hResMu
  mt_apply (wpStop_fupd_cut (rt.cond_alloc nNotFull ⊤ (c := gNotFullAddr) (by decide) (by decide)))
  mt_splitl [hNF]; · mt_exact hNF
  mt_intro #hNFInv
  mt_apply (wpStop_fupd_cut (rt.cond_alloc nNotEmpty ⊤ (c := gNotEmptyAddr) (by decide) (by decide)))
  mt_splitl [hNE]; · mt_exact hNE
  mt_intro #hNEInv
  mt_apply (wpStop_fupd_cut (rt.wg_alloc nWg ⊤ (wg := gWgAddr) 4 (WorkerPost g) (by decide) (by decide) (by omega)))
  mt_splitl [hWg]; · mt_exact hWg
  mt_intro hWgAll
  mt_cases hWgAll as ⟨%γWg, ⟨#hWgInv, ⟨hWgAdd, hWgWait⟩⟩⟩
  -- Enter spawn phase at 0x1010704!
  mt_apply (c_main_spawn_phase rt (g := g) (γWg := γWg) dataBytes hlen
    (spF := spF) (x29s := rb.x29) (retPc := rb.x30) (l0 := l0) (l8 := l8) (rb := rb12)
    (dqTp := dqTp) (tp := tp) (sas := sas) (sm := sm)
    (argsInitBs := argsInitBs) (stacksInitBs := stacksInitBs)
    hspF16 hargsLen hstacksLen ⟨hsp3, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  mt_frame

end Main

end CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
