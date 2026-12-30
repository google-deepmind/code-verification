/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Concurrent.Lib.Ipm
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcHelpers
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcCrc

import Iris.BI.DerivedLaws

/-!
# Program-Level Specification for `crc_worker`

Proved completely parametrically over an abstract `rt : MiniThreadRTIface Extra lazyOnceCrcAddrs`
without importing any concrete runtime implementation or generated atom files.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime

local macro "mt_fetch " h:ident ", " base:term ", " ws:term ", " idx:num ", " addr:term ", " w:ident : tactic =>
  `(tactic| (
    mt_apply (entails_cut (codeWords_lookup (pc := $base) (ws := $ws) (addr := $addr) $idx (by rfl) (by decide)))
    mt_splitl []; (focus mt_exact $h); mt_intro #$w))

/-- WaitGroup per-worker postcondition: exclusive ownership of `g_part_crc[w]` holding the exact
    CRC32 of worker `w`'s chunk. -/
@[expose] public def lazyWgPost {Extra : Nat → Iris.GFunctor}
    (bs : List (BitVec 8)) (workers : Nat) (w : Fin workers) : MtIPropFor Extra :=
  ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * w.val)) (.own 1)
    (crc32Update 0#32 (workerChunk bs workers w.val))

/-- Persistent read-only `once_arg_t` descriptor at `g_args[w]`. -/
@[expose] public def workerArgRO {Extra : Nat → Iris.GFunctor}
    (len workers w : Nat) : MtIPropFor Extra :=
  iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w)) .discard (BitVec.ofNat 64 w) ∗
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64) .discard
          (gDataAddr + BitVec.ofNat 64 (chunkStart len workers w)) ∗
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64) .discard
          (BitVec.ofNat 64 (chunkLen len workers w)))

public instance instPersistentWorkerArgRO {Extra : Nat → Iris.GFunctor} (len workers w : Nat) :
    Persistent (workerArgRO (Extra := Extra) len workers w) := by
  unfold workerArgRO; infer_instance

private theorem split_worker_stack32 {Extra : Nat → Iris.GFunctor}
    (stackTop : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 8192) :
    ptsToBytes (Extra := Extra) (stackTop - 8192#64) (.own 1) bs ⊢
      iprop((∃ lo : List (BitVec 8), ⌜lo.length = 8160⌝ ∗ ptsToBytes (stackTop - 8192#64) (.own 1) lo) ∗
            (∃ stk16 : List (BitVec 8), ⌜stk16.length = 16⌝ ∗ ptsToBytes (stackTop - 32#64) (.own 1) stk16) ∗
            (∃ v0 v1 : BitVec 64, ptsTo64 (stackTop - 16#64) (.own 1) v0 ∗
              ptsTo64 (stackTop - 8#64) (.own 1) v1)) := by
  have h1 : bs = bs.take 8160 ++ bs.drop 8160 := (List.take_append_drop 8160 bs).symm
  have h2 : bs.drop 8160 = (bs.drop 8160).take 16 ++ (bs.drop 8160).drop 16 :=
    (List.take_append_drop 16 (bs.drop 8160)).symm
  have h3 : (bs.drop 8160).drop 16 =
      ((bs.drop 8160).drop 16).take 8 ++ ((bs.drop 8160).drop 16).drop 8 :=
    (List.take_append_drop 8 ((bs.drop 8160).drop 16)).symm
  have ha1 : (stackTop - 8192#64) + BitVec.ofNat 64 8160 = stackTop - 32#64 := by bv_omega
  have ha2 : (stackTop - 32#64) + BitVec.ofNat 64 16 = stackTop - 16#64 := by bv_omega
  have ha3 : (stackTop - 16#64) + BitVec.ofNat 64 8 = stackTop - 8#64 := by bv_omega
  have hl1 : (bs.take 8160).length = 8160 := by simp [hlen]
  have hl2 : ((bs.drop 8160).take 16).length = 16 := by simp [hlen]
  have hl3 : (((bs.drop 8160).drop 16).take 8).length = 8 := by simp [hlen]
  have hl4 : (((bs.drop 8160).drop 16).drop 8).length = 8 := by simp [hlen]
  have hsplit_all : ptsToBytes (Extra := Extra) (stackTop - 8192#64) (.own 1) bs =
      iprop(ptsToBytes (stackTop - 8192#64) (.own 1) (bs.take 8160) ∗
            ptsToBytes (stackTop - 32#64) (.own 1) ((bs.drop 8160).take 16) ∗
            ptsToBytes (stackTop - 16#64) (.own 1) (((bs.drop 8160).drop 16).take 8) ∗
            ptsToBytes (stackTop - 8#64) (.own 1) (((bs.drop 8160).drop 16).drop 8)) := by
    calc ptsToBytes (Extra := Extra) (stackTop - 8192#64) (.own 1) bs
        = ptsToBytes (stackTop - 8192#64) (.own 1) (bs.take 8160 ++ bs.drop 8160) := by rw [← h1]
      _ = iprop(ptsToBytes (stackTop - 8192#64) (.own 1) (bs.take 8160) ∗
                ptsToBytes (stackTop - 32#64) (.own 1) (bs.drop 8160)) := by
            rw [ptsToBytes_append _ _ _ _ (by simp [hlen]), hl1, ha1]
      _ = iprop(ptsToBytes (stackTop - 8192#64) (.own 1) (bs.take 8160) ∗
                ptsToBytes (stackTop - 32#64) (.own 1) ((bs.drop 8160).take 16) ∗
                ptsToBytes (stackTop - 16#64) (.own 1) ((bs.drop 8160).drop 16)) := by
            congr 1
            calc ptsToBytes (Extra := Extra) (stackTop - 32#64) (.own 1) (bs.drop 8160)
                = ptsToBytes (stackTop - 32#64) (.own 1) ((bs.drop 8160).take 16 ++ (bs.drop 8160).drop 16) := by
                    rw [← h2]
              _ = _ := by rw [ptsToBytes_append _ _ _ _ (by simp [hlen]), hl2, ha2]
      _ = _ := by
            congr 1; congr 1
            calc ptsToBytes (Extra := Extra) (stackTop - 16#64) (.own 1) ((bs.drop 8160).drop 16)
                = ptsToBytes (stackTop - 16#64) (.own 1)
                    (((bs.drop 8160).drop 16).take 8 ++ ((bs.drop 8160).drop 16).drop 8) := by
                    rw [← h3]
              _ = _ := by rw [ptsToBytes_append _ _ _ _ (by simp [hlen]), hl3, ha3]
  have hP0 := ptsToBytes_split_ptsTo64 (Extra := Extra) (stackTop - 16#64) (.own 1)
    (((bs.drop 8160).drop 16).take 8) (by omega) (by omega)
  have hP1 := ptsToBytes_split_ptsTo64 (Extra := Extra) (stackTop - 8#64) (.own 1)
    (((bs.drop 8160).drop 16).drop 8) (by omega) (by omega)
  rw [hsplit_all, hP0, hP1]
  mt_start as ⟨hLo, ⟨hStk16, ⟨⟨hV0, _⟩, ⟨hV1, _⟩⟩⟩⟩
  mt_splitl [hLo]
  · mt_exists (bs.take 8160)
    mt_splitl []
    · mt_pure; exact hl1
    · mt_exact hLo
  · mt_splitl [hStk16]
    · mt_exists ((bs.drop 8160).take 16)
      mt_splitl []
      · mt_pure; exact hl2
      · mt_exact hStk16
    · mt_exists (word64OfBytesLE (((bs.drop 8160).drop 16).take 8) 0),
                (word64OfBytesLE (((bs.drop 8160).drop 16).drop 8) 0)
      mt_frame

/-- Parametric specification of `crc_worker` over abstract `rt : MiniThreadRTIface Extra lazyOnceCrcAddrs`. -/
public theorem crc_worker_spec {Extra : Nat → Iris.GFunctor}
    (rt : MiniThreadRTIface Extra lazyOnceCrcAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} {bs : List (BitVec 8)} {workers : Nat} (w : Fin workers)
    {γWg : rt.WgHandle} {stackTop : BitVec 64} {stackBytes : List (BitVec 8)}
    {childRb : MachineRegs}
    (hbs_len : bs.length ≤ 65536)
    (hworkers : workers ≤ 4)
    (hsp16 : stackTop.toNat % 16 = 0)
    (hstk_len : stackBytes.length = 8192)
    (hx0 : childRb.x0 = gArgsAddr + BitVec.ofNat 64 (24 * w.val))
    (hsp : childRb.sp = stackTop) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) initCrcTablePc initCrcTableWords ∗
          codeWords crc32TableUpdatePc crc32TableUpdateWords ∗
          codeWords crcWorkerPc crcWorkerWords ∗
          rt.OnceCell N_once gOnceAddr (ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024)) crcTableRO ∗
          rt.WaitGroup N_wg gWgAddr γWg workers (lazyWgPost bs workers) ∗
          workerArgRO bs.length workers w.val ∗
          ptsToBytes gDataAddr .discard bs ∗
          erasedTrace ∗
          (□ (∀ childRb' : MachineRegs,
              (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗
              wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
          ptsToBytes (stackTop - 8192#64) (.own 1) stackBytes ∗
          regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗
          ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * w.val)) (.own 1) 0#32 ∗
          rt.WgWorkerTok γWg w.val) ⊢
      wpStop Program.pureMem stop childTid ⊤ crcWorkerPc := by
  unfold workerArgRO
  mt_start as ⟨#hRT, ⟨#hInitCode, ⟨#hUpdCode, ⟨#hWCode, ⟨#hOnce, ⟨#hWg, ⟨⟨#hArgIdx, ⟨#hArgPtr, #hArgLen⟩⟩, ⟨#hData, ⟨#hEr,
    ⟨#hExitK, ⟨hStk, ⟨hR, ⟨hEx, ⟨hPart, hTok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (split_worker_stack32 stackTop stackBytes hstk_len))
  mt_splitl [hStk]; (focus mt_exact hStk)
  mt_intro ⟨_, ⟨⟨%stk16, ⟨%hstk16_len, hStk16⟩⟩, ⟨%v0, ⟨%v1, ⟨hS0, hS1⟩⟩⟩⟩⟩
  -- 0x00: stp x30, x19, [sp, #-0x10]!
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 0, 0x101040c#64, cw0
  have hea0 : childRb.sp + (-16#64) = stackTop - 16#64 := by rw [hsp]; bv_omega
  have hS1eq : stackTop - 16#64 + 8#64 = stackTop - 8#64 := by bv_omega
  have hS1Cast : ptsTo64 (Extra := Extra) (stackTop - 8#64) (.own 1) v1 ⊢
      ptsTo64 (stackTop - 16#64 + 8#64) (.own 1) v1 := by rw [hS1eq]
  mt_apply (entails_cut hS1Cast); mt_splitl [hS1]; (focus mt_exact hS1); mt_intro hS1
  have hStp0 := wpOneStep_stp64_preIdx (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := childTid) (E := ⊤)
    (pc := 0x101040c#64) (ea := stackTop - 16#64) (off := -16#64)
    (word := 0xa9bf4ffe#32) (old1 := v0) (old2 := v1)
    (rn := .sp) (rt1 := .x30) (rt2 := .x19) (rb := childRb) (r := none)
    (by decide) (by decide) (fun _ => by rwa [hsp]) (by simpa [MachineRegs.readReg64] using hea0)
  mt_apply (wpStop_step_run_ipm hStp0)
  mt_splitl [hR, hEx, hS0, hS1]; (focus mt_frame)
  mt_intro ⟨hR, ⟨hEx, ⟨hS0, hS1⟩⟩⟩
  rw [show (0x101040c#64 : BitVec 64) + 4#64 = 0x1010410#64 by decide]
  -- 0x04..0x18: mov x19, x0; nop; adr x0, g_once; nop; adr x1, init_crc_table; bl mt_once_call
  let rbS0 : MachineRegs := childRb.writeReg64 .sp (stackTop - 16#64)
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 1, 0x1010410#64, cw1
  have he1 : evalPureWord? 0x1010410#64 0xaa0003f3#32 rbS0 =
      some (0x1010414#64, { rbS0 with x19 := gArgsAddr + BitVec.ofNat 64 (24 * w.val) }) := by
    have hdec : Arm64.decode 0xaa0003f3#32 = some (.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0) := by decide
    have hrz : rbS0.readReg .W64 .xzr = 0#64 := rfl
    have hr0 : rbS0.readReg .W64 .x0 = gArgsAddr + BitVec.ofNat 64 (24 * w.val) := hx0
    simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalLogicalShiftPure, hrz, hr0, Arm64.shiftVal, Arm64.shift64,
      AtomSep.evalLogicalPure, Bool.false_eq_true, ↓reduceIte,
      AtomSep.applyOptPState, MachineRegs.writeReg]
    have hs : (0#64 ||| (gArgsAddr + BitVec.ofNat 64 (24 * w.val)) <<< (0 % 64)) =
        gArgsAddr + BitVec.ofNat 64 (24 * w.val) := by simp
    rw [hs]; rfl
  mt_step using he1
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 2, 0x1010414#64, cw2
  let rb1 : MachineRegs := { rbS0 with x19 := gArgsAddr + BitVec.ofNat 64 (24 * w.val) }
  mt_step using (eval_nop 0x1010414#64 rb1)
  rw [show (0x1010414#64 : BitVec 64) + 4#64 = 0x1010418#64 by decide]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 3, 0x1010418#64, cw3
  mt_step using (eval_adr 0x1010418#64 0x10082b40#32 .x0 0x10568#64 gOnceAddr rb1 (by decide) (by decide))
  rw [show (0x1010418#64 : BitVec 64) + 4#64 = 0x101041c#64 by decide]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 4, 0x101041c#64, cw4
  let rb3 : MachineRegs := rb1.writeReg64 .x0 gOnceAddr
  mt_step using (eval_nop 0x101041c#64 rb3)
  rw [show (0x101041c#64 : BitVec 64) + 4#64 = 0x1010420#64 by decide]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 5, 0x1010420#64, cw5
  mt_step using (eval_adr 0x1010420#64 0x10fffba1#32 .x1 (-140#64) initCrcTablePc rb3 (by decide) (by decide))
  rw [show (0x1010420#64 : BitVec 64) + 4#64 = 0x1010424#64 by decide]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 6, 0x1010424#64, cw6
  let rb5 : MachineRegs := rb3.writeReg64 .x1 initCrcTablePc
  mt_step using (eval_bl 0x1010424#64 0x97ffffac#32 (-336#64) mtOnceCallPc rb5 (by decide) (by decide))
  -- Call `rt.once_call_spec` with `F_init := codeWords initCrcTablePc initCrcTableWords`
  have hsp1_16 : (stackTop - 16#64).toNat % 16 = 0 := by
    have hsp_lt := stackTop.isLt
    by_cases h16 : 16 ≤ stackTop.toNat
    · have : (stackTop - 16#64).toNat = stackTop.toNat - 16 := by bv_omega
      omega
    · have h0 : stackTop.toNat = 0 := by omega
      have : (stackTop - 16#64).toNat = 2 ^ 64 - 16 := by bv_omega
      omega
  have hStk16Addr : (stackTop - 16#64) - 16#64 = stackTop - 32#64 := by bv_omega
  have hStk16Cast : ptsToBytes (Extra := Extra) (stackTop - 32#64) (.own 1) stk16 ⊢
      ptsToBytes ((stackTop - 16#64) - 16#64) (.own 1) stk16 := by rw [hStk16Addr]
  mt_apply (entails_cut hStk16Cast); mt_splitl [hStk16]; (focus mt_exact hStk16); mt_intro hStk16
  let rbCallOnce : MachineRegs := rb5.writeReg64 .x30 (0x1010424#64 + 4#64)
  mt_apply (rt.once_call_spec (stop := stop) (tid := childTid) (N := N_once) (E := ⊤)
    (pc := mtOnceCallPc) (o := gOnceAddr) (initFn := initCrcTablePc)
    (Pre := ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024))
    (Post := crcTableRO)
    (F_init := codeWords initCrcTablePc initCrcTableWords)
    (stkBs := stk16) (rb := rbCallOnce) (r := none)
    rfl (Namespace.sub_top N_once) hsp1_16 rfl rfl hstk16_len
    (fun rb0 r0 _ => by
      mt_start as ⟨#hEr0, ⟨hR0, ⟨hEx0, ⟨hPre0, ⟨#hIC0, hK0⟩⟩⟩⟩⟩
      mt_apply (init_crc_table_spec (rb := rb0) (r := r0))
      mt_frame
      mt_intro %rb1 %hcal1 hR1 hEx1 #hPost1
      mt_apply (entails_cut (pure_emp (Extra := Extra) hcal1)); mt_splitl []; (focus mt_frame); mt_intro hCal1
      mt_specialize hK0 with %rb1 hCal1 hR1 hEx1 hPost1 hIC0
      mt_exact hK0))
  mt_frame
  mt_intro %rb1 %hcal1 %stk16' %hstk16'_len hR hEx _ #hTblRO _
  rw [show rbCallOnce.x30 = 0x1010428#64 by rfl]
  have hsp1 : rb1.sp = stackTop - 16#64 := cal_sp_eq hcal1
  have hx19_1 : rb1.x19 = gArgsAddr + BitVec.ofNat 64 (24 * w.val) := cal_x19_eq hcal1
  -- 0x1c: ldp x1, x2, [x19, #8]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 7, 0x1010428#64, cw7
  have hArgA : (gArgsAddr + BitVec.ofNat 64 (24 * w.val) + 8#64) + 8#64 =
      gArgsAddr + BitVec.ofNat 64 (24 * w.val) + 16#64 := by bv_omega
  have hArgLenCast : ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * w.val) + 16#64) .discard
        (BitVec.ofNat 64 (chunkLen bs.length workers w.val)) ⊢
      ptsTo64 ((gArgsAddr + BitVec.ofNat 64 (24 * w.val) + 8#64) + 8#64) .discard
        (BitVec.ofNat 64 (chunkLen bs.length workers w.val)) := by rw [hArgA]
  mt_apply (entails_cut hArgLenCast); mt_splitl []; (focus mt_exact hArgLen); mt_intro #hArgLen'
  have hLdp1 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := childTid) (E := ⊤)
    (pc := 0x1010428#64) (ea := gArgsAddr + BitVec.ofNat 64 (24 * w.val) + 8#64) (off := 8#64)
    (word := 0xa9408a61#32)
    (v1 := gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w.val))
    (v2 := BitVec.ofNat 64 (chunkLen bs.length workers w.val))
    (rn := .x19) (rt1 := .x1) (rt2 := .x2) (dq1 := .discard) (dq2 := .discard) (rb := rb1)
    (by decide) (by decide) (fun h => absurd h (by decide))
    (by change rb1.x19 + 8#64 = _; rw [hx19_1])
  mt_apply (wpStop_step_run_ipm hLdp1)
  mt_splitl [hR]; (focus mt_frame)
  mt_intro ⟨hR, ⟨_, _⟩⟩
  rw [show (0x1010428#64 : BitVec 64) + 4#64 = 0x101042c#64 by decide]
  -- 0x20: mov w0, wzr; 0x24: bl crc32_table_update
  let rbL1 : MachineRegs :=
    (rb1.writeReg64 .x1 (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w.val))).writeReg64
      .x2 (BitVec.ofNat 64 (chunkLen bs.length workers w.val))
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 8, 0x101042c#64, cw8
  have he8 : evalPureWord? 0x101042c#64 0x2a1f03e0#32 rbL1 =
      some (0x1010430#64, { rbL1 with x0 := 0#64 }) := by
    have hdec : Arm64.decode 0x2a1f03e0#32 = some (.logicalShift .W32 .ORR .x0 .xzr .xzr .LSL 0) := by decide
    have hrz : rbL1.readReg .W32 .xzr = 0#64 := rfl
    simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalLogicalShiftPure, hrz, Arm64.shiftVal, Arm64.shift32,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, MachineRegs.writeReg]
    rfl
  mt_step using he8
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 9, 0x1010430#64, cw9
  mt_step using (eval_bl 0x1010430#64 0x97ffffea#32 (-88#64) crc32TableUpdatePc { rbL1 with x0 := 0#64 } (by decide) (by decide))
  -- Slice `ptsToBytes gDataAddr .discard bs` to worker `w`'s chunk
  have hSlice := ptsToBytes_slice_ro (Extra := Extra) gDataAddr bs
    (chunkStart bs.length workers w.val) (chunkEnd bs.length workers w.val)
    (chunkStart_le_chunkEnd bs.length workers w.val)
    (chunkEnd_le_len bs.length workers w.val w.isLt) (by omega)
  mt_apply (entails_cut hSlice); mt_splitl []; (focus mt_exact hData); mt_intro #hChunkPts
  have hChLen : (workerChunk bs workers w.val).length = chunkLen bs.length workers w.val :=
    workerChunk_length bs workers w.val w.isLt
  -- Call `crc32_table_update_spec`
  let rbCallUpd : MachineRegs := ({ rbL1 with x0 := 0#64 }).writeReg64 .x30 (0x1010430#64 + 4#64)
  mt_apply (crc32_table_update_spec (stop := stop) (tid := childTid) (E := ⊤)
    (buf := gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w.val))
    (dq := .discard) (crc := 0#32) (bs := workerChunk bs workers w.val) (rb := rbCallUpd)
    (by rw [hChLen]; unfold chunkLen; have := chunkEnd_le_len bs.length workers w.val w.isLt; omega)
    rfl rfl (by rw [hChLen]; rfl))
  mt_frame
  mt_intro %rb2 %hpair2 hR _
  rw [show rbCallUpd.x30 = 0x1010434#64 by rfl]
  rcases hpair2 with ⟨hx0_2, hcal2⟩
  have hsp2 : rb2.sp = stackTop - 16#64 := (cal_sp_eq hcal2).trans hsp1
  have hx19_2 : rb2.x19 = gArgsAddr + BitVec.ofNat 64 (24 * w.val) := (cal_x19_eq hcal2).trans hx19_1
  -- 0x28: ldr x9, [x19]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 10, 0x1010434#64, cw10
  have hLdrIdx := wpOneStep_ldr64 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := childTid) (E := ⊤)
    (pc := 0x1010434#64) (ea := gArgsAddr + BitVec.ofNat 64 (24 * w.val)) (off := 0#64)
    (word := 0xf9400269#32) (v := BitVec.ofNat 64 w.val)
    (rn := .x19) (rt := .x9) (dq := .discard) (rb := rb2)
    (by decide) (by decide) (by decide)
    (by change rb2.x19 + 0#64 = _; rw [hx19_2, BitVec.add_zero])
  mt_apply (wpStop_step_run_ipm hLdrIdx)
  mt_splitl [hR]; (focus mt_frame)
  mt_intro ⟨hR, _⟩
  rw [show (0x1010434#64 : BitVec 64) + 4#64 = 0x1010438#64 by decide]
  -- 0x2c..0x3c: nop; adr x10, g_part_crc; mov w8, w0; nop; adr x0, g_wg
  let rb10 : MachineRegs := rb2.writeReg64 .x9 (BitVec.ofNat 64 w.val)
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 11, 0x1010438#64, cw11
  mt_step using (eval_nop 0x1010438#64 rb10)
  rw [show (0x1010438#64 : BitVec 64) + 4#64 = 0x101043c#64 by decide]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 12, 0x101043c#64, cw12
  mt_step using (eval_adr 0x101043c#64 0x10082a4a#32 .x10 0x10548#64 gPartCrcAddr rb10 (by decide) (by decide))
  rw [show (0x101043c#64 : BitVec 64) + 4#64 = 0x1010440#64 by decide]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 13, 0x1010440#64, cw13
  let rb12 : MachineRegs := rb10.writeReg64 .x10 gPartCrcAddr
  have he13 : evalPureWord? 0x1010440#64 0x2a0003e8#32 rb12 =
      some (0x1010444#64,
        { rb12 with x8 := (crc32Update 0#32 (workerChunk bs workers w.val)).zeroExtend 64 }) := by
    have hdec : Arm64.decode 0x2a0003e8#32 = some (.logicalShift .W32 .ORR .x8 .xzr .x0 .LSL 0) := by decide
    have hrz : rb12.readReg .W32 .xzr = 0#64 := rfl
    have hr0 : rb12.readReg .W32 .x0 = (crc32Update 0#32 (workerChunk bs workers w.val)).zeroExtend 64 := by
      change ((rb2.x0).truncate 32).zeroExtend 64 = _; rw [hx0_2, trunc32_zext64]
    have hval : (0#64 ||| Arm64.shiftVal .W32 ((crc32Update 0#32 (workerChunk bs workers w.val)).zeroExtend 64) ShiftType.LSL 0).truncate 32 =
        crc32Update 0#32 (workerChunk bs workers w.val) := by
      simp [Arm64.shiftVal, Arm64.shift32]
    simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalLogicalShiftPure, hrz, hr0, AtomSep.evalLogicalPure, hval, AtomSep.applyOptPState,
      MachineRegs.writeReg, trunc32_zext64]
    rfl
  mt_step using he13
  let rb13 : MachineRegs := { rb12 with x8 := (crc32Update 0#32 (workerChunk bs workers w.val)).zeroExtend 64 }
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 14, 0x1010444#64, cw14
  mt_step using (eval_nop 0x1010444#64 rb13)
  rw [show (0x1010444#64 : BitVec 64) + 4#64 = 0x1010448#64 by decide]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 15, 0x1010448#64, cw15
  mt_step using (eval_adr 0x1010448#64 0x10082a60#32 .x0 0x1054c#64 gWgAddr rb13 (by decide) (by decide))
  rw [show (0x1010448#64 : BitVec 64) + 4#64 = 0x101044c#64 by decide]
  -- 0x40: str w8, [x10, x9, lsl #2]
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 16, 0x101044c#64, cw16
  let rb15 : MachineRegs := rb13.writeReg64 .x0 gWgAddr
  have heaPart : gPartCrcAddr + (BitVec.ofNat 64 w.val <<< 2) =
      gPartCrcAddr + BitVec.ofNat 64 (4 * w.val) := by
    have hw4 : w.val < 4 := Nat.lt_of_lt_of_le w.isLt hworkers
    have hcases : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 ∨ w.val = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h] <;> decide
  have hStrPart := wpOneStep_str32_regOff2 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := childTid) (E := ⊤)
    (pc := 0x101044c#64) (ea := gPartCrcAddr + BitVec.ofNat 64 (4 * w.val))
    (word := 0xb8297948#32) (old := 0#32) (rn := .x10) (rm := .x9) (rt := .x8)
    (rb := rb15) (r := none) (by decide) (by decide) (by decide) heaPart
  mt_apply (wpStop_step_run_ipm hStrPart)
  mt_splitl [hR, hEx, hPart]; (focus mt_frame)
  mt_intro ⟨hR, ⟨hEx, hPart⟩⟩
  have hPartCast : ptsTo32 (Extra := Extra) (gPartCrcAddr + BitVec.ofNat 64 (4 * w.val)) (.own 1)
        ((rb15.readReg64 .x8).truncate 32) ⊢
      lazyWgPost bs workers w := by
    unfold lazyWgPost
    have h8 : (rb15.readReg64 .x8).truncate 32 = crc32Update 0#32 (workerChunk bs workers w.val) :=
      trunc32_zext64 _
    rw [h8]
  mt_apply (entails_cut hPartCast); mt_splitl [hPart]; (focus mt_exact hPart); mt_intro hPart
  rw [show (0x101044c#64 : BitVec 64) + 4#64 = 0x1010450#64 by decide]
  -- 0x44: ldp x30, x19, [sp], #0x10
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 17, 0x1010450#64, cw17
  have hLdpEnd := wpOneStep_ldp64_postIdx (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := childTid) (E := ⊤)
    (pc := 0x1010450#64) (ea := stackTop - 16#64) (off := 16#64)
    (word := 0xa8c14ffe#32) (v1 := childRb.x30) (v2 := childRb.x19)
    (rn := .sp) (rt1 := .x30) (rt2 := .x19) (dq1 := .own 1) (dq2 := .own 1) (rb := rb15)
    (by decide) (by decide) (fun _ => by change rb2.sp.toNat % 16 = 0; rw [hsp2]; exact hsp1_16)
    (by change rb2.sp = _; exact hsp2)
  mt_apply (wpStop_step_run_ipm hLdpEnd)
  mt_splitl [hR, hS0, hS1]; (focus mt_frame)
  mt_intro ⟨hR, ⟨_, _⟩⟩
  rw [show (0x1010450#64 : BitVec 64) + 4#64 = 0x1010454#64 by decide]
  -- 0x48: b mt_wg_done
  mt_fetch hWCode, crcWorkerPc, crcWorkerWords, 18, 0x1010454#64, cw18
  let rb17 : MachineRegs :=
    ((rb15.writeReg64 .sp (stackTop - 16#64 + 16#64)).writeReg64 .x30 childRb.x30).writeReg64 .x19 childRb.x19
  mt_step using (eval_b 0x1010454#64 0x17ffff8a#32 (-472#64) mtWgDonePc rb17 (by decide) (by decide))
  -- Tail-call `rt.wg_done_spec`
  mt_apply (rt.wg_done_spec (stop := stop) (tid := childTid) (N := N_wg) (E := ⊤)
    (pc := mtWgDonePc) (wg := gWgAddr) (γ := γWg) (M := workers) (i := w)
    (Q := lazyWgPost bs workers) (rb := rb17) (r := none)
    rfl (Namespace.sub_top N_wg) rfl)
  mt_frame
  mt_intro %rb3 %hcal3 hR3 _
  mt_specialize hExitK with %rb3
  mt_apply hExitK; mt_frame

end CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc
