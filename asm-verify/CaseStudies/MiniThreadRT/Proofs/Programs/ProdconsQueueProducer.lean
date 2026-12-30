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
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueMemSteps
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueDefs
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueGhost
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueSummarize
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueStepHelpers
import ProofLib.Arm64.Concurrent.Lib.Ipm

/-!
# Verified Parametric Specification of `producer_worker` (`0x10103a8`, 76 insns)

Proved parametrically over an abstract `rt : MiniThreadRTIface Extra prodconsQueueAddrs`,
with zero imports of `Runtime.Impl` or internal runtime modules.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Runtime

section Producer

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR Nat)]
variable [InConstG Extra (AuthSetUR Nat)]
variable [InConstG Extra ExclTokUR]

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
private theorem pwWord (i : Nat) {w : BitVec 32} {pc : BitVec 64}
    (hget : producerWorkerWords[i]? = some w)
    (haddr : pc = producerWorkerPc + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) producerWorkerPc producerWorkerWords ⊢ codeWord pc w :=
  codeWords_lookup (pc := producerWorkerPc) (ws := producerWorkerWords) i hget haddr

/-- Saved 96B callee-saved register frame at `spF` (`[spF, spF + 96)`). -/
private def ProducerFrame (spF x29s x30s : BitVec 64) : MtIPropFor Extra :=
  iprop(ptsTo64 spF (.own 1) x29s ∗ ptsTo64 (spF + 8#64) (.own 1) x30s ∗
        ∃ (v10 v18 v20 v28 v30 v38 v40 v48 v50 v58 : BitVec 64),
          ptsTo64 (spF + 16#64) (.own 1) v10 ∗ ptsTo64 (spF + 24#64) (.own 1) v18 ∗
          ptsTo64 (spF + 32#64) (.own 1) v20 ∗ ptsTo64 (spF + 40#64) (.own 1) v28 ∗
          ptsTo64 (spF + 48#64) (.own 1) v30 ∗ ptsTo64 (spF + 56#64) (.own 1) v38 ∗
          ptsTo64 (spF + 64#64) (.own 1) v40 ∗ ptsTo64 (spF + 72#64) (.own 1) v48 ∗
          ptsTo64 (spF + 80#64) (.own 1) v50 ∗ ptsTo64 (spF + 88#64) (.own 1) v58)

/-! ## 1. Epilogue (`0x1010480` .. `0x10104d4`, 22 insns) -/

private theorem producer_epilogue
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : ProdconsGhosts} {γWg : rt.WgHandle}
    (pid : Fin 2) (len nchunks : Nat)
    {spF x29s retPc : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (hsp : rb.sp = spF) (hsp16 : spF.toNat % 16 = 0) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) producerWorkerPc producerWorkerWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g len nchunks) ∗
          rt.Cond nNotEmpty gNotEmptyAddr ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          erasedTrace ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) tid rb' ∗ erasedTrace) -∗
              wpStop Program.pureMem stop tid ⊤ retPc)) ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ProducerFrame spF x29s retPc ∗
          rt.WgWorkerTok γWg pid.val ∗
          ghostHalf (γPushOf g pid) (prodCount pid nchunks) ∗
          exclTok (γPDoneOf g pid)) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x1010480#64 := by
  mt_start as ⟨#hRT, ⟨#hCode, ⟨#hQMu, ⟨#hNE, ⟨#hWg, ⟨#hTr, ⟨#hExit,
    ⟨hR, ⟨hM, ⟨hFrame, ⟨hWgTok, ⟨hPush, hPDone⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x1010480..0x101048c (insns 54..57): nop; adr x19, g_q_mu; mov x0, x19; bl mt_mutex_lock
  let rb1 : MachineRegs := { rb with x19 := gQMuAddr, x0 := gQMuAddr, x30 := 0x1010490#64 }
  have hseq1 : evalPureSeq producerWorkerPc producerWorkerWords 54 4 rb = some (mutexLockPc, rb1) := by
    refine evalPureSeq_cons rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons rfl (evalWord_adr (rd := .x19) (off := gQMuAddr - 0x1010484#64) (by decide)) (by decide) ?_
    refine evalPureSeq_cons rfl (evalWord_mov64 (rd := .x0) (rm := .x19) (by decide)) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bl (off := mutexLockPc - 0x101048c#64) (by decide)]
    rfl
  mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 54 4 (by decide) hseq1)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Call mt_mutex_lock(&g_q_mu)
  mt_apply (rt.mutex_lock_spec (N := nQMu) (E := ⊤) (pc := mutexLockPc) (m := gQMuAddr)
    (R := QInv g len nchunks) (rb := rb1) (r := r) rfl (Namespace.sub_top nQMu) rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hQMu
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_intro %rb2 %hpr2 hR hM hQ
  -- Unpack QInv
  mt_apply (entails_cut (qInv_open g len nchunks)); mt_splitl [hQ]; · mt_exact hQ
  mt_intro hQ
  mt_cases hQ as ⟨%head, hQ⟩; mt_cases hQ as ⟨%tail, hQ⟩
  mt_cases hQ as ⟨%arr, hQ⟩; mt_cases hQ as ⟨%q, hQ⟩
  mt_cases hQ as ⟨%done0, hQ⟩; mt_cases hQ as ⟨%done1, hQ⟩
  mt_cases hQ as ⟨%p0, hQ⟩; mt_cases hQ as ⟨%p1, hQ⟩
  mt_cases hQ as ⟨%c0, hQ⟩; mt_cases hQ as ⟨%c1, hQ⟩
  mt_cases hQ as ⟨%hQp, ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hp0, ⟨hp1,
    ⟨hc0, ⟨hc1, ⟨hd0, ⟨hd1, hall⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x1010490..0x1010494 (insns 58..59): adrp x8, 0x1030000; mov x0, x19
  let rb3 : MachineRegs := { rb2 with x8 := 0x1030000#64, x0 := gQMuAddr }
  have hseq2 : evalPureSeq producerWorkerPc producerWorkerWords 58 2 rb2 = some (0x1010498#64, rb3) := by
    refine evalPureSeq_cons (rb1 := { rb2 with x8 := 0x1030000#64 }) rfl
      (by rw [evalWord_adrp (rd := .x8) (off := 0x20000#64) (by decide)]; rfl) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_mov64 (rd := .x0) (rm := .x19) (by decide)]
    have hx19 : ({ rb2 with x8 := 0x1030000#64 } : MachineRegs).readReg64 .x19 = gQMuAddr := hpr2.x19_eq
    rw [hx19]; rfl
  mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 58 2 (by decide) hseq2)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x1010498 (insn 60): ldr w9, [x8, #0x8d4]
  let oldPd : BitVec 32 := BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))
  mt_apply (wpStop_ldr32_off (pc := 0x1010498#64) (ea := gProdDoneAddr) (off := 0x8d4#64)
    (word := 0xb948d509#32) (v := oldPd) (rn := .x8) (rt := .x9) (dq := .own 1) (rb := rb3)
    (by decide) (by decide) (by decide) (by change 0x1030000#64 + 0x8d4#64 = gProdDoneAddr; decide))
  mt_splitl []; · mt_apply (pwWord 60 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hpd]; · mt_exact hpd
  mt_intro hR hpd
  let rb4 : MachineRegs := { rb3 with x9 := oldPd.zeroExtend 64 }
  -- 0x101049c (insn 61): add w9, w9, #1
  let rb5 : MachineRegs := { rb4 with x9 := (oldPd + 1#32).zeroExtend 64 }
  have hev61 : evalPureWord? 0x101049c#64 0x11000529#32 rb4 = some (0x10104a0#64, rb5) := by
    rw [evalWord_addImm32 (rd := .x9) (rn := .x9) (imm := 1#12) (by decide)]
    have htr : (rb4.readReg64 .x9).truncate 32 = oldPd := by
      change (oldPd.zeroExtend 64).truncate 32 = oldPd; bv_omega
    rw [htr]; rfl
  mt_apply (wpStop_pure_step (pc := 0x101049c#64) (pc' := 0x10104a0#64)
    (word := 0x11000529#32) (rb := rb4) (rb' := rb5) (by decide) hev61)
  mt_splitl []; · mt_apply (pwWord 61 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10104a0 (insn 62): str w9, [x8, #0x8d4]
  mt_apply (wpStop_str32_off (pc := 0x10104a0#64) (ea := gProdDoneAddr) (off := 0x8d4#64)
    (word := 0xb908d509#32) (old := oldPd) (rn := .x8) (rt := .x9) (rb := rb5) (r := none)
    (by decide) (by decide) (by decide) (by change 0x1030000#64 + 0x8d4#64 = gProdDoneAddr; decide))
  mt_splitl []; · mt_apply (pwWord 62 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hpd]; · mt_exact hpd
  mt_intro hR hM hpd
  have hpdRew : ptsTo32 (Extra := Extra) gProdDoneAddr (.own 1) ((rb5.readReg64 .x9).truncate 32) ⊢
      ptsTo32 gProdDoneAddr (.own 1) (oldPd + 1#32) := by
    have : (rb5.readReg64 .x9).truncate 32 = oldPd + 1#32 := by
      change ((oldPd + 1#32).zeroExtend 64).truncate 32 = oldPd + 1#32; bv_omega
    rw [this]
  mt_apply (entails_cut hpdRew); mt_splitl [hpd]; · mt_exact hpd
  mt_intro hpd
  -- Repack QInv via prod_finish_ghost!
  mt_apply (entails_cut (prod_finish_ghost g pid len nchunks (done0 := done0) (done1 := done1)
    hQp.1 hQp.2.1 hQp.2.2.1 hQp.2.2.2.1 hQp.2.2.2.2.1 hQp.2.2.2.2.2))
  mt_splitl [hqh, hqt, hqc, hpd, harr, hqs, hp0, hp1, hc0, hc1, hd0, hd1, hall, hPush, hPDone]
  · mt_frame
  mt_intro hQnew
  -- 0x10104a4 (insn 63): bl mt_mutex_unlock
  let rb6 : MachineRegs := { rb5 with x30 := 0x10104a8#64 }
  mt_apply (wpStop_pure_step (pc := 0x10104a4#64) (pc' := mutexUnlockPc)
    (word := 0x97ffff66#32) (rb := rb5) (rb' := rb6) (by decide)
    (by rw [evalWord_bl (off := mutexUnlockPc - 0x10104a4#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (pwWord 63 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (rt.mutex_unlock_spec (N := nQMu) (E := ⊤) (pc := mutexUnlockPc) (m := gQMuAddr)
    (R := QInv g len nchunks) (rb := rb6) (r := none) rfl (Namespace.sub_top nQMu) rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hQMu
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hQnew]; · mt_exact hQnew
  mt_intro hR hM
  -- 0x10104a8..0x10104b0 (insns 64..66): nop; adr x0, g_not_empty; bl mt_cond_broadcast
  let rb7 : MachineRegs := { rb6 with x0 := gNotEmptyAddr, x30 := 0x10104b4#64 }
  have hseq3 : evalPureSeq producerWorkerPc producerWorkerWords 64 3 rb6 = some (condBroadcastPc, rb7) := by
    refine evalPureSeq_cons rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_cons rfl (evalWord_adr (rd := .x0) (off := gNotEmptyAddr - 0x10104ac#64) (by decide)) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_bl (off := condBroadcastPc - 0x10104b0#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 64 3 (by decide) hseq3)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (rt.cond_broadcast_spec (N_c := nNotEmpty) (E := ⊤) (pc := condBroadcastPc)
    (c := gNotEmptyAddr) (rb := rb7) (r := none) rfl (Namespace.sub_top nNotEmpty) rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hNE
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_intro %rb8 %hpr8 hR hM
  have hsp8 : rb8.sp = spF := by
    have h1 : rb8.sp = rb7.sp := hpr8.sp_eq
    have h2 : rb7.sp = rb2.sp := rfl
    have h3 : rb2.sp = rb1.sp := hpr2.sp_eq
    rw [h1, h2, h3]; exact hsp
  -- Unpack ProducerFrame and restore registers (0x10104b4..0x10104d4)
  have hFopen : ProducerFrame (Extra := Extra) spF x29s retPc ⊢
      iprop(ptsTo64 spF (.own 1) x29s ∗ ptsTo64 (spF + 8#64) (.own 1) retPc ∗
            ∃ (v10 v18 v20 v28 v30 v38 v40 v48 v50 v58 : BitVec 64),
              ptsTo64 (spF + 16#64) (.own 1) v10 ∗ ptsTo64 (spF + 24#64) (.own 1) v18 ∗
              ptsTo64 (spF + 32#64) (.own 1) v20 ∗ ptsTo64 (spF + 40#64) (.own 1) v28 ∗
              ptsTo64 (spF + 48#64) (.own 1) v30 ∗ ptsTo64 (spF + 56#64) (.own 1) v38 ∗
              ptsTo64 (spF + 64#64) (.own 1) v40 ∗ ptsTo64 (spF + 72#64) (.own 1) v48 ∗
              ptsTo64 (spF + 80#64) (.own 1) v50 ∗ ptsTo64 (spF + 88#64) (.own 1) v58) := by
    unfold ProducerFrame; exact .rfl
  mt_apply (entails_cut hFopen); mt_splitl [hFrame]; · mt_exact hFrame
  mt_intro ⟨hf0, ⟨hf8, hrest⟩⟩
  mt_cases hrest as ⟨%v10, hrest⟩; mt_cases hrest as ⟨%v18, hrest⟩
  mt_cases hrest as ⟨%v20, hrest⟩; mt_cases hrest as ⟨%v28, hrest⟩
  mt_cases hrest as ⟨%v30, hrest⟩; mt_cases hrest as ⟨%v38, hrest⟩
  mt_cases hrest as ⟨%v40, hrest⟩; mt_cases hrest as ⟨%v48, hrest⟩
  mt_cases hrest as ⟨%v50, hrest⟩; mt_cases hrest as ⟨%v58,
    ⟨hf10, ⟨hf18, ⟨hf20, ⟨hf28, ⟨hf30, ⟨hf38, ⟨hf40, ⟨hf48, ⟨hf50, hf58⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x10104b4 (insn 67): ldp x20, x19, [sp, #0x50]
  mt_apply (wpStop_ldp64_off (pc := 0x10104b4#64) (ea := spF + 80#64) (off := 80#64)
    (word := 0xa9454ff4#32) (v1 := v50) (v2 := v58) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
    (dq := .own 1) (rb := rb8) (by decide) (by decide) (fun _ => by rw [hsp8]; exact hsp16)
    (by change rb8.sp + 80#64 = _; rw [hsp8]))
  mt_splitl []; · mt_apply (pwWord 67 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf50]; · mt_exact hf50
  mt_splitl [hf58]; · rw [show spF + 80#64 + 8#64 = spF + 88#64 by bv_omega]; mt_exact hf58
  mt_intro hR _ _
  -- 0x10104b8..0x10104bc (insns 68..69): nop; adr x0, g_wg
  let rb9 : MachineRegs := { rb8 with x20 := v50, x19 := v58 }
  let rb10 : MachineRegs := { rb9 with x0 := gWgAddr }
  have hseq4 : evalPureSeq producerWorkerPc producerWorkerWords 68 2 rb9 = some (0x10104c0#64, rb10) := by
    refine evalPureSeq_cons rfl (evalWord_nop (by decide)) (by decide) ?_
    refine evalPureSeq_one rfl ?_
    rw [evalWord_adr (rd := .x0) (off := gWgAddr - 0x10104bc#64) (by decide)]; rfl
  mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 68 2 (by decide) hseq4)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10104c0..0x10104d0 (insns 70..74): 5 ldp restores
  mt_apply (wpStop_ldp64_off (pc := 0x10104c0#64) (ea := spF + 64#64) (off := 64#64)
    (word := 0xa94457f6#32) (v1 := v40) (v2 := v48) (rn := .sp) (rt1 := .x22) (rt2 := .x21)
    (dq := .own 1) (rb := rb10) (by decide) (by decide) (fun _ => by change rb8.sp.toNat % 16 = 0; rw [hsp8]; exact hsp16)
    (by change rb8.sp + 64#64 = _; rw [hsp8]))
  mt_splitl []; · mt_apply (pwWord 70 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf40]; · mt_exact hf40
  mt_splitl [hf48]; · rw [show spF + 64#64 + 8#64 = spF + 72#64 by bv_omega]; mt_exact hf48
  mt_intro hR _ _
  let rb11 : MachineRegs := { rb10 with x22 := v40, x21 := v48 }
  mt_apply (wpStop_ldp64_off (pc := 0x10104c4#64) (ea := spF + 48#64) (off := 48#64)
    (word := 0xa9435ff8#32) (v1 := v30) (v2 := v38) (rn := .sp) (rt1 := .x24) (rt2 := .x23)
    (dq := .own 1) (rb := rb11) (by decide) (by decide) (fun _ => by change rb8.sp.toNat % 16 = 0; rw [hsp8]; exact hsp16)
    (by change rb8.sp + 48#64 = _; rw [hsp8]))
  mt_splitl []; · mt_apply (pwWord 71 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf30]; · mt_exact hf30
  mt_splitl [hf38]; · rw [show spF + 48#64 + 8#64 = spF + 56#64 by bv_omega]; mt_exact hf38
  mt_intro hR _ _
  let rb12 : MachineRegs := { rb11 with x24 := v30, x23 := v38 }
  mt_apply (wpStop_ldp64_off (pc := 0x10104c8#64) (ea := spF + 32#64) (off := 32#64)
    (word := 0xa94267fa#32) (v1 := v20) (v2 := v28) (rn := .sp) (rt1 := .x26) (rt2 := .x25)
    (dq := .own 1) (rb := rb12) (by decide) (by decide) (fun _ => by change rb8.sp.toNat % 16 = 0; rw [hsp8]; exact hsp16)
    (by change rb8.sp + 32#64 = _; rw [hsp8]))
  mt_splitl []; · mt_apply (pwWord 72 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf20]; · mt_exact hf20
  mt_splitl [hf28]; · rw [show spF + 32#64 + 8#64 = spF + 40#64 by bv_omega]; mt_exact hf28
  mt_intro hR _ _
  let rb13 : MachineRegs := { rb12 with x26 := v20, x25 := v28 }
  mt_apply (wpStop_ldp64_off (pc := 0x10104cc#64) (ea := spF + 16#64) (off := 16#64)
    (word := 0xa9416ffc#32) (v1 := v10) (v2 := v18) (rn := .sp) (rt1 := .x28) (rt2 := .x27)
    (dq := .own 1) (rb := rb13) (by decide) (by decide) (fun _ => by change rb8.sp.toNat % 16 = 0; rw [hsp8]; exact hsp16)
    (by change rb8.sp + 16#64 = _; rw [hsp8]))
  mt_splitl []; · mt_apply (pwWord 73 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf10]; · mt_exact hf10
  mt_splitl [hf18]; · rw [show spF + 16#64 + 8#64 = spF + 24#64 by bv_omega]; mt_exact hf18
  mt_intro hR _ _
  let rb14 : MachineRegs := { rb13 with x28 := v10, x27 := v18 }
  mt_apply (wpStop_ldp64_postIdx (pc := 0x10104d0#64) (ea := spF) (off := 96#64)
    (word := 0xa8c67bfd#32) (v1 := x29s) (v2 := retPc) (rn := .sp) (rt1 := .x29) (rt2 := .x30)
    (dq := .own 1) (rb := rb14) (by decide) (by decide) (fun _ => by change rb8.sp.toNat % 16 = 0; rw [hsp8]; exact hsp16)
    (by change rb8.sp = spF; exact hsp8))
  mt_splitl []; · mt_apply (pwWord 74 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hf0]; · mt_exact hf0
  mt_splitl [hf8]; · mt_exact hf8
  mt_intro hR _ _
  let rb15 : MachineRegs := { rb14 with x29 := x29s, x30 := retPc, sp := spF + 96#64 }
  -- 0x10104d4 (insn 75): b mt_wg_done
  mt_apply (wpStop_pure_step (pc := 0x10104d4#64) (pc' := wgDonePc)
    (word := 0x17ffff60#32) (rb := rb15) (rb' := rb15) (by decide)
    (by rw [evalWord_b (off := wgDonePc - 0x10104d4#64) (by decide)]; rfl))
  mt_splitl []; · mt_apply (pwWord 75 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Tail-call mt_wg_done(&g_wg) with WorkerPost g ⟨pid.val, _⟩ = emp
  mt_apply (rt.wg_done_spec (N := nWg) (E := ⊤) (pc := wgDonePc) (wg := gWgAddr)
    (γ := γWg) (M := 4) (i := ⟨pid.val, by omega⟩) (Q := WorkerPost g)
    (rb := rb15) (r := none) rfl (Namespace.sub_top nWg) rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hWg
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hWgTok]; · mt_exact hWgTok
  mt_splitl []; · mt_apply (workerPost_prod g pid); mt_frame
  mt_intro %rbEnd _ hRend _
  mt_specialize hExit with %rbEnd
  mt_apply hExit
  mt_splitl [hRend]; · mt_exact hRend
  mt_exact hTr

/-! ## 2. Inner Wait Loop (`0x1010414` .. `0x101042c`, 7 insns, via `mt_loeb`) -/

/-- Callee-saved registers excluding `x30` (clobbered by `bl mt_cond_wait`). -/
private def PreservesSavedNoLr (a b : MachineRegs) : Prop :=
  b.sp = a.sp ∧ b.x19 = a.x19 ∧ b.x20 = a.x20 ∧ b.x21 = a.x21 ∧ b.x22 = a.x22 ∧
  b.x23 = a.x23 ∧ b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧ b.x27 = a.x27 ∧
  b.x28 = a.x28 ∧ b.x29 = a.x29

private theorem preservesSavedNoLr_refl (a : MachineRegs) : PreservesSavedNoLr a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem preservesSavedNoLr_trans {a b c : MachineRegs}
    (h1 : PreservesSavedNoLr a b) (h2 : PreservesSavedNoLr b c) : PreservesSavedNoLr a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem preservesSavedNoLr_of_callee {a b : MachineRegs}
    (h : PreservesCalleeRegs a b) : PreservesSavedNoLr a b := by
  rcases h with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, hsp⟩
  exact ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩

private theorem producer_wait_not_full
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : ProdconsGhosts} (len nchunks : Nat)
    {spF : BitVec 64} {stkBs : List (BitVec 8)} {rb : MachineRegs}
    (hsp : rb.sp = spF) (hsp16 : spF.toNat % 16 = 0) (hstk : stkBs.length = 32)
    (hx19 : rb.x19 = gQMuAddr) (hx20 : rb.x20 = gNotFullAddr) (hx26 : rb.x26 = 0x1020000#64) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) producerWorkerPc producerWorkerWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g len nchunks) ∗
          rt.Cond nNotFull gNotFullAddr ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ptsToBytes (spF - 32#64) (.own 1) stkBs ∗
          QInv g len nchunks ∗
          (∀ (rb' : MachineRegs) (stkBs' : List (BitVec 8))
             (head tail : Nat) (arr : Fin 8 → BitVec 64 × BitVec 64) (q : List Nat)
             (done0 done1 : Bool) (p0 p1 c0 c1 : Nat),
            ⌜PreservesSavedNoLr rb rb' ∧ stkBs'.length = 32 ∧
              rb'.x8 = (BitVec.ofNat 32 q.length).zeroExtend 64 ∧
              head < 8 ∧ tail < 8 ∧ q.length < 8 ∧ tail = (head + q.length) % 8 ∧
              RingQueueMatches len nchunks head arr q ∧
              p0 + p1 = c0 + c1 + q.length⌝ -∗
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
            wpStop Program.pureMem stop tid ⊤ 0x1010430#64)) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x1010414#64 := by
  have hgen :
      (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(∀ (rb0 : MachineRegs) (stk0 : List (BitVec 8)),
        ⌜rb0.sp = spF ∧ stk0.length = 32 ∧ rb0.x19 = gQMuAddr ∧
          rb0.x20 = gNotFullAddr ∧ rb0.x26 = 0x1020000#64⌝ -∗
        rt.RuntimeCode -∗
        codeWords (Extra := Extra) producerWorkerPc producerWorkerWords -∗
        rt.Mutex nQMu gQMuAddr (QInv g len nchunks) -∗
        rt.Cond nNotFull gNotFullAddr -∗
        erasedTrace -∗
        regsOwnAt tid rb0 -∗ exclMonAt tid none -∗
        ptsToBytes (spF - 32#64) (.own 1) stk0 -∗
        QInv g len nchunks -∗
        (∀ (rb' : MachineRegs) (stkBs' : List (BitVec 8))
           (head tail : Nat) (arr : Fin 8 → BitVec 64 × BitVec 64) (q : List Nat)
           (done0 done1 : Bool) (p0 p1 c0 c1 : Nat),
          ⌜PreservesSavedNoLr rb0 rb' ∧ stkBs'.length = 32 ∧
            rb'.x8 = (BitVec.ofNat 32 q.length).zeroExtend 64 ∧
            head < 8 ∧ tail < 8 ∧ q.length < 8 ∧ tail = (head + q.length) % 8 ∧
            RingQueueMatches len nchunks head arr q ∧
            p0 + p1 = c0 + c1 + q.length⌝ -∗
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
          wpStop Program.pureMem stop tid ⊤ 0x1010430#64) -∗
        wpStop Program.pureMem stop tid ⊤ 0x1010414#64) := by
    mt_start
    mt_loeb as hIH
    mt_intro %rb0 %stk0 %h0 #hRT #hCode #hQMu #hNF #hTr hR hM hStk hQ hk
    rcases h0 with ⟨hsp0, hstk0, hx19_0, hx20_0, hx26_0⟩
    mt_apply (entails_cut (qInv_open g len nchunks)); mt_splitl [hQ]; · mt_exact hQ
    mt_intro hQ
    mt_cases hQ as ⟨%head, hQ⟩; mt_cases hQ as ⟨%tail, hQ⟩
    mt_cases hQ as ⟨%arr, hQ⟩; mt_cases hQ as ⟨%q, hQ⟩
    mt_cases hQ as ⟨%done0, hQ⟩; mt_cases hQ as ⟨%done1, hQ⟩
    mt_cases hQ as ⟨%p0, hQ⟩; mt_cases hQ as ⟨%p1, hQ⟩
    mt_cases hQ as ⟨%c0, hQ⟩; mt_cases hQ as ⟨%c1, hQ⟩
    mt_cases hQ as ⟨%hQp, ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hp0, ⟨hp1,
      ⟨hc0, ⟨hc1, ⟨hd0, ⟨hd1, hall⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- 0x1010414 (insn 27): ldr w8, [x26, #0x844]
    mt_apply (wpStop_ldr32_off (pc := 0x1010414#64) (ea := gQCountAddr) (off := 0x844#64)
      (word := 0xb9484748#32) (v := BitVec.ofNat 32 q.length) (rn := .x26) (rt := .x8)
      (dq := .own 1) (rb := rb0) (by decide) (by decide) (by decide)
      (by change rb0.x26 + 0x844#64 = _; rw [hx26_0]; decide))
    mt_splitl []; · mt_apply (pwWord 27 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hqc]; · mt_exact hqc
    mt_intro hR hqc
    let rb1 : MachineRegs := { rb0 with x8 := (BitVec.ofNat 32 q.length).zeroExtend 64 }
    -- 0x1010418 (insn 28): cmp w8, #8
    let rb2 : MachineRegs := { rb1 with pstate := subPState (BitVec.ofNat 32 q.length) 8#32 }
    have hev28 : evalPureWord? 0x1010418#64 0x7100211f#32 rb1 = some (0x101041c#64, rb2) := by
      rw [evalWord_cmpImm32 (rn := .x8) (imm := 8#12) (by decide)]
      have htr : ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 = BitVec.ofNat 32 q.length := by bv_omega
      change some (0x101041c#64, { rb1 with pstate := subPState ((BitVec.ofNat 32 q.length).zeroExtend 64 |>.truncate 32) 8#32 }) = _
      rw [htr]
    mt_apply (wpStop_pure_step (pc := 0x1010418#64) (pc' := 0x101041c#64)
      (word := 0x7100211f#32) (rb := rb1) (rb' := rb2) (by decide) hev28)
    mt_splitl []; · mt_apply (pwWord 28 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    by_cases hfull : q.length = 8
    · -- Full (q.length = 8): b.ne falls through to 0x1010420, then mov x0, x20; mov x1, x19; bl mt_cond_wait
      let rb3 : MachineRegs := { rb2 with x0 := gNotFullAddr, x1 := gQMuAddr, x30 := 0x101042c#64 }
      have hseqW : evalPureSeq producerWorkerPc producerWorkerWords 29 4 rb2 = some (condWaitPc, rb3) := by
        have hcond : ConditionHolds .NE rb2.pstate = false := by
          change ConditionHolds .NE (subPState (BitVec.ofNat 32 q.length) 8#32) = false
          rw [hfull]; decide
        refine evalPureSeq_cons (rb1 := rb2) rfl
          (by rw [evalWord_bCond (cc := .NE) (off := 0x14#64) (rb := rb2) (by decide), hcond]) (by decide) ?_
        refine evalPureSeq_cons (rb1 := { rb2 with x0 := gNotFullAddr }) rfl
          (by rw [evalWord_mov64 (rd := .x0) (rm := .x20) (by decide)]
              have : rb2.readReg64 .x20 = gNotFullAddr := hx20_0
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := { rb2 with x0 := gNotFullAddr, x1 := gQMuAddr }) rfl
          (by rw [evalWord_mov64 (rd := .x1) (rm := .x19) (by decide)]
              have : ({ rb2 with x0 := gNotFullAddr } : MachineRegs).readReg64 .x19 = gQMuAddr := hx19_0
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_bl (off := condWaitPc - 0x1010428#64) (by decide)]; rfl
      mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 29 4 (by decide) hseqW)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      -- Repack QInv unchanged
      mt_apply (entails_cut (qInv_close g len nchunks (done0 := done0) (done1 := done1) hQp))
      mt_splitl [hqh, hqt, hqc, hpd, harr, hqs, hp0, hp1, hc0, hc1, hd0, hd1, hall]; · mt_frame
      mt_intro hQback
      -- Call mt_cond_wait(&g_not_full, &g_q_mu)
      mt_apply (rt.cond_wait_spec (N_c := nNotFull) (N_m := nQMu) (E := ⊤) (pc := condWaitPc)
        (c := gNotFullAddr) (m := gQMuAddr) (R := QInv g len nchunks) (stkBs := stk0)
        (rb := rb3) (r := none) rfl (Namespace.sub_top nNotFull) (Namespace.sub_top nQMu)
        (by change rb0.sp.toNat % 16 = 0; rw [hsp0]; exact hsp16) rfl rfl hstk0)
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hNF
      mt_splitl []; · mt_exact hQMu
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hM]; · mt_exact hM
      mt_splitl [hStk]; · rw [show rb3.sp = spF from hsp0]; mt_exact hStk
      mt_splitl [hQback]; · mt_exact hQback
      mt_intro %rb4 %hpr4 %stk4 %hstk4 hR hM hStk hQ4
      -- 0x101042c (insn 33): b 0x1010414 (strips ▷ from hIH!)
      mt_apply (wpStop_pure_step_later (pc := 0x101042c#64) (pc' := 0x1010414#64)
        (word := 0x17fffffa#32) (rb := rb4) (rb' := rb4) (by decide)
        (by rw [evalWord_b (off := 0x1010414#64 - 0x101042c#64) (by decide)]; rfl))
      mt_splitl []; · mt_apply (pwWord 33 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_next
      mt_intro hR
      have hpr03 : PreservesSavedNoLr rb0 rb3 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hpr04 : PreservesSavedNoLr rb0 rb4 :=
        preservesSavedNoLr_trans hpr03 (preservesSavedNoLr_of_callee hpr4)
      mt_specialize hIH with %rb4 %stk4
      mt_apply (pure_cut (show rb4.sp = spF ∧ stk4.length = 32 ∧ rb4.x19 = gQMuAddr ∧
          rb4.x20 = gNotFullAddr ∧ rb4.x26 = 0x1020000#64 from
        ⟨hpr04.1.trans hsp0, hstk4, hpr04.2.1.trans hx19_0,
         hpr04.2.2.1.trans hx20_0, hpr04.2.2.2.2.2.2.2.2.1.trans hx26_0⟩))
      mt_intro h0'
      mt_specialize hIH with h0' hRT hCode hQMu hNF hTr hR hM
      have hStkRew : ptsToBytes (Extra := Extra) (rb3.sp - 32#64) (.own 1) stk4 ⊢
          ptsToBytes (spF - 32#64) (.own 1) stk4 := by
        have : rb3.sp = spF := hsp0; rw [this]
      mt_apply (entails_cut hStkRew); mt_splitl [hStk]; · mt_exact hStk
      mt_intro hStk
      mt_specialize hIH with hStk hQ4
      mt_apply hIH
      mt_intro %rb' %stkBs' %hd' %tl' %arr' %q' %d0' %d1' %p0' %p1' %c0' %c1' %hcond'
      mt_specialize hk with %rb' %stkBs' %hd' %tl' %arr' %q' %d0' %d1' %p0' %p1' %c0' %c1'
      mt_apply (pure_cut (show PreservesSavedNoLr rb0 rb' ∧
          stkBs'.length = 32 ∧
          rb'.x8 = (BitVec.ofNat 32 q'.length).zeroExtend 64 ∧
          hd' < 8 ∧ tl' < 8 ∧ q'.length < 8 ∧
          tl' = (hd' + q'.length) % 8 ∧
          RingQueueMatches len nchunks hd' arr' q' ∧
          p0' + p1' = c0' + c1' + q'.length from
        ⟨preservesSavedNoLr_trans hpr04 hcond'.1, hcond'.2⟩))
      mt_intro hcond''
      mt_specialize hk with hcond''
      mt_exact hk
    · -- Not full (q.length < 8): b.ne jumps to 0x1010430!
      have hqlt : q.length < 8 := by omega
      have hne32 : BitVec.ofNat 32 q.length ≠ 8#32 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      have hcond : ConditionHolds .NE rb2.pstate = true := by
        change ConditionHolds .NE (subPState (BitVec.ofNat 32 q.length) 8#32) = true
        rw [AtomSep.conditionHolds_NE_subPState]
        exact bne_iff_ne.mpr hne32
      mt_apply (wpStop_pure_step (pc := 0x101041c#64) (pc' := 0x1010430#64)
        (word := 0x540000a1#32) (rb := rb2) (rb' := rb2) (by decide)
        (by rw [evalWord_bCond (cc := .NE) (off := 0x14#64) (rb := rb2) (by decide), hcond]; rfl))
      mt_splitl []; · mt_apply (pwWord 29 rfl (by decide)); mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_specialize hk with %rb2 %stk0 %head %tail %arr %q %done0 %done1 %p0 %p1 %c0 %c1
      mt_apply (pure_cut (show PreservesSavedNoLr rb0 rb2 ∧
          stk0.length = 32 ∧
          rb2.x8 = (BitVec.ofNat 32 q.length).zeroExtend 64 ∧
          head < 8 ∧ tail < 8 ∧ q.length < 8 ∧
          tail = (head + q.length) % 8 ∧
          RingQueueMatches len nchunks head arr q ∧
          p0 + p1 = c0 + c1 + q.length from
        ⟨preservesSavedNoLr_refl rb0,
         hstk0, rfl, hQp.1, hQp.2.1, hqlt, hQp.2.2.2.1, hQp.2.2.2.2.1, hQp.2.2.2.2.2⟩))
      mt_intro hcond'
      mt_specialize hk with hcond' hR hM hStk hqh hqt hqc hpd harr hqs hp0 hp1 hc0 hc1 hd0 hd1 hall
      mt_exact hk
  mt_start as ⟨#hRT, ⟨#hCode, ⟨#hQMu, ⟨#hNF, ⟨#hTr, ⟨hR, ⟨hM, ⟨hStk, ⟨hQ, hk⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (A := iprop(emp)) hgen)
  mt_splitl []; · mt_frame
  mt_intro hG
  mt_specialize hG with %rb %stkBs
  mt_apply (pure_cut (show rb.sp = spF ∧ stkBs.length = 32 ∧ rb.x19 = gQMuAddr ∧
      rb.x20 = gNotFullAddr ∧ rb.x26 = 0x1020000#64 from ⟨hsp, hstk, hx19, hx20, hx26⟩))
  mt_intro h0
  mt_specialize hG with h0 hRT hCode hQMu hNF hTr hR hM hStk hQ hk
  mt_exact hG

/-! ## 3. Outer Producer Loop (`0x10103fc` .. `0x101047c`) -/

private theorem producer_loop
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : ProdconsGhosts} {γWg : rt.WgHandle}
    (pid : Fin 2) (len nchunks : Nat) (hlen : len ≤ 65536) (hnc : nchunks = (len + 255) / 256)
    {spF x29s retPc : BitVec 64} (hsp16 : spF.toNat % 16 = 0) :
    ∀ (rem : List Nat) (idx k : Nat) (stkBs : List (BitVec 8)) (rb : MachineRegs) (r : ExclRes),
      rem = prodIndicesFrom nchunks idx →
      idx < nchunks → idx % 2 = pid.val → k = idx / 2 →
      stkBs.length = 32 →
      rb.sp = spF →
      rb.x19 = gQMuAddr → rb.x20 = gNotFullAddr → rb.x21 = gNotEmptyAddr →
      rb.x22 = BitVec.ofNat 64 idx → rb.x23 = BitVec.ofNat 64 nchunks →
      rb.x24 = BitVec.ofNat 64 len → rb.x26 = 0x1020000#64 →
      rb.x27 = gQAddr → rb.x28 = 0x1020000#64 →
      iprop(rt.RuntimeCode ∗
            codeWords (Extra := Extra) producerWorkerPc producerWorkerWords ∗
            rt.Mutex nQMu gQMuAddr (QInv g len nchunks) ∗
            rt.Cond nNotFull gNotFullAddr ∗
            rt.Cond nNotEmpty gNotEmptyAddr ∗
            rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
            erasedTrace ∗
            (□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) tid rb' ∗ erasedTrace) -∗
                wpStop Program.pureMem stop tid ⊤ retPc)) ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ProducerFrame spF x29s retPc ∗
            ptsToBytes (spF - 32#64) (.own 1) stkBs ∗
            rt.WgWorkerTok γWg pid.val ∗
            ghostHalf (γPushOf g pid) k ∗
            exclTok (γPDoneOf g pid) ∗
            sepBigMt (rem.map (fun i => setElem g.γRem i))) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x10103fc#64 := by
  intro rem
  induction rem with
  | nil =>
    intro idx _ _ _ _ hrem hidx
    rw [prodIndicesFrom_eq_cons hidx] at hrem; cases hrem
  | cons idx rest ih =>
    intro idx0 k stkBs rb r hrem hidx hmod hk hstk hsp hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx28
    rw [prodIndicesFrom_eq_cons hidx] at hrem
    injection hrem with hidxEq hrestEq
    subst hidxEq
    simp only [List.map_cons, sepBigMt_cons]
    mt_start as ⟨#hRT, ⟨#hCode, ⟨#hQMu, ⟨#hNF, ⟨#hNE, ⟨#hWg, ⟨#hTr, ⟨#hExit,
      ⟨hR, ⟨hM, ⟨hFrame, ⟨hStk, ⟨hWgTok, ⟨hPush, ⟨hPDone, ⟨hEl, hRest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- 0x10103fc..0x1010410 (insns 21..26): lsl x29, x22, #8; mov x0, x19; add x8, x29, #0x100; cmp x8, x24; csel x25, x8, x24, lo; bl mt_mutex_lock
    have hidxLt : idx < 257 := by omega
    have hchunkOff64 : (BitVec.ofNat 64 idx) <<< 8 = BitVec.ofNat 64 (chunkOff idx) := by
      unfold chunkOff; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have : idx % 2 ^ 64 = idx := Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.shiftLeft_eq]
    have hadd256 : BitVec.ofNat 64 (chunkOff idx) + 0x100#64 = BitVec.ofNat 64 (idx * 256 + 256) := by
      unfold chunkOff; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hmin64 :
        (if ConditionHolds .CC (subPState (BitVec.ofNat 64 (idx * 256 + 256)) (BitVec.ofNat 64 len)) = true
         then BitVec.ofNat 64 (idx * 256 + 256) else BitVec.ofNat 64 len) =
        BitVec.ofNat 64 (min (idx * 256 + 256) len) := by
      rw [AtomSep.conditionHolds_CC_subPState]
      have hltIff : (BitVec.ofNat 64 (idx * 256 + 256) < BitVec.ofNat 64 len) ↔
          (idx * 256 + 256 < len) := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show idx * 256 + 256 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
      by_cases hlt : idx * 256 + 256 < len
      · have h1 : BitVec.ofNat 64 (idx * 256 + 256) < BitVec.ofNat 64 len := hltIff.mpr hlt
        simp only [decide_eq_true h1, ↓reduceIte]; rw [Nat.min_eq_left (by omega)]
      · have h1 : ¬ (BitVec.ofNat 64 (idx * 256 + 256) < BitVec.ofNat 64 len) := fun hc => hlt (hltIff.mp hc)
        simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]; rw [Nat.min_eq_right (by omega)]
    let rb1 : MachineRegs :=
      { rb with
        x29 := BitVec.ofNat 64 (chunkOff idx)
        x0 := gQMuAddr
        x8 := BitVec.ofNat 64 (idx * 256 + 256)
        pstate := subPState (BitVec.ofNat 64 (idx * 256 + 256)) (BitVec.ofNat 64 len)
        x25 := BitVec.ofNat 64 (min (idx * 256 + 256) len)
        x30 := 0x1010414#64 }
    have hseq1 : evalPureSeq producerWorkerPc producerWorkerWords 21 6 rb = some (mutexLockPc, rb1) := by
      let r1a : MachineRegs := { rb with x29 := BitVec.ofNat 64 (chunkOff idx) }
      let r1b : MachineRegs := { r1a with x0 := gQMuAddr }
      let r1c : MachineRegs := { r1b with x8 := BitVec.ofNat 64 (idx * 256 + 256) }
      let r1d : MachineRegs := { r1c with pstate := subPState (BitVec.ofNat 64 (idx * 256 + 256)) (BitVec.ofNat 64 len) }
      let r1e : MachineRegs := { r1d with x25 := BitVec.ofNat 64 (min (idx * 256 + 256) len) }
      refine evalPureSeq_cons (rb1 := r1a) rfl
        (by rw [evalWord_lsl8_64 (rd := .x29) (rn := .x22) (by decide)]
            have : rb.readReg64 .x22 <<< 8 = BitVec.ofNat 64 (chunkOff idx) := by
              change rb.x22 <<< 8 = _; rw [hx22, hchunkOff64]
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r1b) rfl
        (by rw [evalWord_mov64 (rd := .x0) (rm := .x19) (by decide)]
            have : r1a.readReg64 .x19 = gQMuAddr := hx19
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r1c) rfl
        (by rw [evalWord_addImm64 (rd := .x8) (rn := .x29) (imm := 0x100#12) (sh := false) (by decide)]
            change some (0x1010408#64, r1b.writeReg64 .x8 (BitVec.ofNat 64 (chunkOff idx) + 0x100#64)) = _
            rw [hadd256]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r1d) rfl
        (by rw [evalWord_cmpReg64 (rn := .x8) (rm := .x24) (by decide)]
            have : r1c.readReg64 .x24 = BitVec.ofNat 64 len := hx24
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r1e) rfl
        (by rw [evalWord_csel64 (rd := .x25) (rn := .x8) (rm := .x24) (cc := .CC) (by decide)]
            have h24 : r1d.readReg64 .x24 = BitVec.ofNat 64 len := hx24
            rw [h24]
            have hsel : (if ConditionHolds .CC r1d.pstate = true then r1d.readReg64 .x8 else BitVec.ofNat 64 len) =
                BitVec.ofNat 64 (min (idx * 256 + 256) len) := hmin64
            rw [hsel]; rfl) (by decide) ?_
      refine evalPureSeq_one rfl ?_
      rw [evalWord_bl (off := mutexLockPc - 0x1010410#64) (by decide)]; rfl
    mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 21 6 (by decide) hseq1)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- Call mt_mutex_lock(&g_q_mu)
    mt_apply (rt.mutex_lock_spec (N := nQMu) (E := ⊤) (pc := mutexLockPc) (m := gQMuAddr)
      (R := QInv g len nchunks) (rb := rb1) (r := r) rfl (Namespace.sub_top nQMu) rfl)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hQMu
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_intro %rb2 %hpr2 hR hM hQ
    -- Inner wait loop 0x1010414..0x101042c
    have hpr2s : PreservesSavedNoLr rb1 rb2 := preservesSavedNoLr_of_callee hpr2
    mt_apply (producer_wait_not_full rt (g := g) len nchunks (spF := spF) (stkBs := stkBs) (rb := rb2)
      (hpr2s.1.trans hsp) hsp16 hstk (hpr2s.2.1.trans hx19) (hpr2s.2.2.1.trans hx20)
      (hpr2s.2.2.2.2.2.2.2.2.1.trans hx26))
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hQMu
    mt_splitl []; · mt_exact hNF
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hStk]; · mt_exact hStk
    mt_splitl [hQ]; · mt_exact hQ
    mt_intro %rb3 %stk3 %head %tail %arr %q %done0 %done1 %p0 %p1 %c0 %c1 %hW
      hR hM hStk hqh hqt hqc hpd harr hqs hp0 hp1 hc0 hc1 hd0 hd1 hall
    rcases hW with ⟨hpr3, hstk3, hx8_3, hhead, htail, hqlt, hteq, hm, hbal⟩
    have hpr13 : PreservesSavedNoLr rb1 rb3 :=
      preservesSavedNoLr_trans (preservesSavedNoLr_of_callee hpr2) hpr3
    -- 0x1010430 (insn 34): ldr w9, [x28, #0x84c]
    mt_apply (wpStop_ldr32_off (pc := 0x1010430#64) (ea := gQTailAddr) (off := 0x84c#64)
      (word := 0xb9484f89#32) (v := BitVec.ofNat 32 tail) (rn := .x28) (rt := .x9)
      (dq := .own 1) (rb := rb3) (by decide) (by decide) (by decide)
      (by change rb3.x28 + 0x84c#64 = _; rw [hpr13.2.2.2.2.2.2.2.2.2.2.1, show rb1.x28 = 0x1020000#64 from hx28]; decide))
    mt_splitl []; · mt_apply (pwWord 34 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hqt]; · mt_exact hqt
    mt_intro hR hqt
    let rb4 : MachineRegs := { rb3 with x9 := (BitVec.ofNat 32 tail).zeroExtend 64 }
    -- 0x1010434..0x1010454 (insns 35..43): 9 pure insns before str w8, [x26, #0x844]
    have hsubLen : BitVec.ofNat 64 (min (idx * 256 + 256) len) - BitVec.ofNat 64 (chunkOff idx) =
        BitVec.ofNat 64 (chunkLen len idx) := by
      unfold chunkOff chunkLen
      have hle : idx * 256 ≤ min (idx * 256 + 256) len := by omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show min (idx * 256 + 256) len < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show idx * 256 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show min (idx * 256 + 256) len - idx * 256 < 2 ^ 64 by omega)]
      omega
    have hqAdd1 : (BitVec.ofNat 32 q.length) + 1#32 = BitVec.ofNat 32 (q.length + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have htailAdd1 : (BitVec.ofNat 32 tail) + 1#32 = BitVec.ofNat 32 (tail + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hslotOff : ((BitVec.ofNat 32 tail).zeroExtend 64) <<< 4 = BitVec.ofNat 64 (16 * tail) := by
      rcases (show tail = 0 ∨ tail = 1 ∨ tail = 2 ∨ tail = 3 ∨ tail = 4 ∨ tail = 5 ∨ tail = 6 ∨ tail = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let rb5 : MachineRegs :=
      { rb4 with
        x11 := gDataAddr + BitVec.ofNat 64 (chunkOff idx)
        x13 := BitVec.ofNat 64 (chunkLen len idx)
        x8 := (BitVec.ofNat 32 (q.length + 1)).zeroExtend 64
        x12 := (BitVec.ofNat 32 (tail + 1)).zeroExtend 64
        x10 := gQAddr + BitVec.ofNat 64 (16 * tail)
        x0 := gQMuAddr
        pstate := subPState (BitVec.ofNat 32 (tail + 1)) 8#32 }
    have hseq2 : evalPureSeq producerWorkerPc producerWorkerWords 35 9 rb4 = some (0x1010458#64, rb5) := by
      have hx29_3 : rb3.x29 = BitVec.ofNat 64 (chunkOff idx) := hpr13.2.2.2.2.2.2.2.2.2.2.2
      have hx25_3 : rb3.x25 = BitVec.ofNat 64 (min (idx * 256 + 256) len) := hpr13.2.2.2.2.2.2.2.1
      have hx27_3 : rb3.x27 = gQAddr := hpr13.2.2.2.2.2.2.2.2.2.1.trans hx27
      have hx19_3 : rb3.x19 = gQMuAddr := hpr13.2.1.trans hx19
      let r2a : MachineRegs := { rb4 with x11 := gDataAddr }
      let r2b : MachineRegs := { r2a with x11 := gDataAddr + BitVec.ofNat 64 (chunkOff idx) }
      let r2c : MachineRegs := { r2b with x13 := BitVec.ofNat 64 (chunkLen len idx) }
      let r2d : MachineRegs := { r2c with x8 := (BitVec.ofNat 32 (q.length + 1)).zeroExtend 64 }
      let r2e : MachineRegs := { r2d with x12 := (BitVec.ofNat 32 (tail + 1)).zeroExtend 64 }
      let r2f : MachineRegs := { r2e with x10 := gQAddr + BitVec.ofNat 64 (16 * tail) }
      let r2g : MachineRegs := { r2f with x0 := gQMuAddr }
      refine evalPureSeq_cons (rb1 := rb4) rfl (evalWord_nop (by decide)) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r2a) rfl
        (by rw [evalWord_adr (rd := .x11) (off := gDataAddr - 0x1010438#64) (by decide)]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r2b) rfl
        (by rw [evalWord_addShift64 (rd := .x11) (rn := .x11) (rm := .x29) (amt := 0) (by decide) (by omega)]
            have : r2a.readReg64 .x29 <<< 0 = BitVec.ofNat 64 (chunkOff idx) := by
              change rb3.x29 <<< 0 = _; rw [BitVec.shiftLeft_zero, hx29_3]
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r2c) rfl
        (by rw [evalWord_subShift64 (rd := .x13) (rn := .x25) (rm := .x29) (amt := 0) (by decide) (by omega)]
            have : r2b.readReg64 .x25 - (r2b.readReg64 .x29 <<< 0) = BitVec.ofNat 64 (chunkLen len idx) := by
              change rb3.x25 - (rb3.x29 <<< 0) = _; rw [BitVec.shiftLeft_zero, hx25_3, hx29_3, hsubLen]
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r2d) rfl
        (by rw [evalWord_addImm32 (rd := .x8) (rn := .x8) (imm := 1#12) (by decide)]
            have : (r2c.readReg64 .x8).truncate 32 + (1#12).zeroExtend 32 = BitVec.ofNat 32 (q.length + 1) := by
              change rb3.x8.truncate 32 + 1#32 = _
              rw [hx8_3, show ((BitVec.ofNat 32 q.length).zeroExtend 64).truncate 32 = BitVec.ofNat 32 q.length by bv_omega, hqAdd1]
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r2e) rfl
        (by rw [evalWord_addImm32 (rd := .x12) (rn := .x9) (imm := 1#12) (by decide)]
            have : (r2d.readReg64 .x9).truncate 32 + (1#12).zeroExtend 32 = BitVec.ofNat 32 (tail + 1) := by
              change ((BitVec.ofNat 32 tail).zeroExtend 64).truncate 32 + 1#32 = _
              rw [show ((BitVec.ofNat 32 tail).zeroExtend 64).truncate 32 = BitVec.ofNat 32 tail by bv_omega, htailAdd1]
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r2f) rfl
        (by rw [evalWord_addShift64 (rd := .x10) (rn := .x27) (rm := .x9) (amt := 4) (by decide) (by omega)]
            have : r2e.readReg64 .x27 + (r2e.readReg64 .x9 <<< 4) = gQAddr + BitVec.ofNat 64 (16 * tail) := by
              change rb3.x27 + (((BitVec.ofNat 32 tail).zeroExtend 64) <<< 4) = _
              rw [hx27_3, hslotOff]
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_cons (rb1 := r2g) rfl
        (by rw [evalWord_mov64 (rd := .x0) (rm := .x19) (by decide)]
            have : r2f.readReg64 .x19 = gQMuAddr := hx19_3
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_one rfl ?_
      rw [evalWord_cmpImm32 (rn := .x12) (imm := 8#12) (by decide)]
      have : (r2g.readReg64 .x12).truncate 32 = BitVec.ofNat 32 (tail + 1) := by
        change ((BitVec.ofNat 32 (tail + 1)).zeroExtend 64).truncate 32 = _; bv_omega
      rw [this]; rfl
    mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 35 9 (by decide) hseq2)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- 0x1010458 (insn 44): str w8, [x26, #0x844]
    mt_apply (wpStop_str32_off (pc := 0x1010458#64) (ea := gQCountAddr) (off := 0x844#64)
      (word := 0xb9084748#32) (old := BitVec.ofNat 32 q.length) (rn := .x26) (rt := .x8)
      (rb := rb5) (r := none) (by decide) (by decide) (by decide)
      (by change rb3.x26 + 0x844#64 = _; rw [hpr13.2.2.2.2.2.2.2.2.1.trans hx26]; decide))
    mt_splitl []; · mt_apply (pwWord 44 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hqc]; · mt_exact hqc
    mt_intro hR hM hqc
    have hqcRew : ptsTo32 (Extra := Extra) gQCountAddr (.own 1) ((rb5.readReg64 .x8).truncate 32) ⊢
        ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 (q.length + 1)) := by
      have : (rb5.readReg64 .x8).truncate 32 = BitVec.ofNat 32 (q.length + 1) := by
        change ((BitVec.ofNat 32 (q.length + 1)).zeroExtend 64).truncate 32 = _; bv_omega
      rw [this]
    mt_apply (entails_cut hqcRew); mt_splitl [hqc]; · mt_exact hqc
    mt_intro hqc
    -- 0x101045c (insn 45): csinc w9, wzr, w9, eq -> (tail + 1) % 8
    have hcsinc :
        (if ConditionHolds .EQ (subPState (BitVec.ofNat 32 (tail + 1)) 8#32)
         then 0#32 else BitVec.ofNat 32 tail + 1#32) = BitVec.ofNat 32 ((tail + 1) % 8) := by
      rw [AtomSep.conditionHolds_EQ_subPState]
      by_cases h7 : tail = 7
      · subst h7; decide
      · have hne : BitVec.ofNat 32 (tail + 1) ≠ 8#32 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this; omega
        simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, htailAdd1]
        rw [Nat.mod_eq_of_lt (by omega)]
    let rb6 : MachineRegs := { rb5 with x9 := (BitVec.ofNat 32 ((tail + 1) % 8)).zeroExtend 64 }
    have hev45 : evalPureWord? 0x101045c#64 0x1a8907e9#32 rb5 = some (0x1010460#64, rb6) := by
      rw [evalWord_csinc32 (rd := .x9) (rn := .xzr) (rm := .x9) (cc := .EQ) (by decide)]
      have htrT : ((BitVec.ofNat 32 tail).zeroExtend 64).truncate 32 = BitVec.ofNat 32 tail := by bv_omega
      change some (0x1010460#64,
        { rb5 with x9 := (if ConditionHolds .EQ (subPState (BitVec.ofNat 32 (tail + 1)) 8#32) = true
                          then 0#32 else ((BitVec.ofNat 32 tail).zeroExtend 64).truncate 32 + 1#32).zeroExtend 64 }) = _
      rw [htrT, hcsinc]
    mt_apply (wpStop_pure_step (pc := 0x101045c#64) (pc' := 0x1010460#64)
      (word := 0x1a8907e9#32) (rb := rb5) (rb' := rb6) (by decide) hev45)
    mt_splitl []; · mt_apply (pwWord 45 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- Focus ptsToRing at tail, store (x11, x13) via stp x11, x13, [x10] (0x1010460, insn 46), unfocus!
    mt_apply (entails_cut (ptsToRing_focus arr ⟨tail, htail⟩))
    mt_splitl [harr]; · mt_exact harr
    mt_intro ⟨hSlot, hRingBack⟩
    have hSlotOpen : ptsToSlot (Extra := Extra) tail (arr ⟨tail, htail⟩).1 (arr ⟨tail, htail⟩).2 ⊢
        iprop(ptsTo64 (gQAddr + BitVec.ofNat 64 (16 * tail)) (.own 1) (arr ⟨tail, htail⟩).1 ∗
              ptsTo64 (gQAddr + BitVec.ofNat 64 (16 * tail) + 8#64) (.own 1) (arr ⟨tail, htail⟩).2) := by
      unfold ptsToSlot
      have ha8 : gQAddr + BitVec.ofNat 64 (16 * tail + 8) = gQAddr + BitVec.ofNat 64 (16 * tail) + 8#64 := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [ha8]
    mt_apply (entails_cut hSlotOpen); mt_splitl [hSlot]; · mt_exact hSlot
    mt_intro ⟨hSl0, hSl8⟩
    mt_apply (wpStop_stp64_off (pc := 0x1010460#64) (ea := gQAddr + BitVec.ofNat 64 (16 * tail)) (off := 0#64)
      (word := 0xa900354b#32) (old1 := (arr ⟨tail, htail⟩).1) (old2 := (arr ⟨tail, htail⟩).2)
      (rn := .x10) (rt1 := .x11) (rt2 := .x13) (rb := rb6) (r := none)
      (by decide) (by decide) (fun h => by cases h)
      (by change gQAddr + BitVec.ofNat 64 (16 * tail) + 0#64 = _; exact BitVec.add_zero _))
    mt_splitl []; · mt_apply (pwWord 46 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hSl0]; · mt_exact hSl0
    mt_splitl [hSl8]; · mt_exact hSl8
    mt_intro hR hM hSl0 hSl8
    have hSlotClose :
        iprop(ptsTo64 (Extra := Extra) (gQAddr + BitVec.ofNat 64 (16 * tail)) (.own 1) (rb6.readReg64 .x11) ∗
              ptsTo64 (gQAddr + BitVec.ofNat 64 (16 * tail) + 8#64) (.own 1) (rb6.readReg64 .x13)) ⊢
          ptsToSlot tail (gDataAddr + BitVec.ofNat 64 (chunkOff idx)) (BitVec.ofNat 64 (chunkLen len idx)) := by
      unfold ptsToSlot
      have ha8 : gQAddr + BitVec.ofNat 64 (16 * tail) + 8#64 = gQAddr + BitVec.ofNat 64 (16 * tail + 8) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [ha8]; exact .rfl
    mt_apply (entails_cut hSlotClose); mt_splitl [hSl0, hSl8]; · mt_frame
    mt_intro hSlotNew
    mt_specialize hRingBack with %(gDataAddr + BitVec.ofNat 64 (chunkOff idx)) %(BitVec.ofNat 64 (chunkLen len idx)) hSlotNew
    -- 0x1010464 (insn 47): str w9, [x28, #0x84c]
    mt_apply (wpStop_str32_off (pc := 0x1010464#64) (ea := gQTailAddr) (off := 0x84c#64)
      (word := 0xb9084f89#32) (old := BitVec.ofNat 32 tail) (rn := .x28) (rt := .x9)
      (rb := rb6) (r := none) (by decide) (by decide) (by decide)
      (by change rb3.x28 + 0x84c#64 = _; rw [hpr13.2.2.2.2.2.2.2.2.2.2.1.trans hx28]; decide))
    mt_splitl []; · mt_apply (pwWord 47 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hqt]; · mt_exact hqt
    mt_intro hR hM hqt
    have hqtRew : ptsTo32 (Extra := Extra) gQTailAddr (.own 1) ((rb6.readReg64 .x9).truncate 32) ⊢
        ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 ((tail + 1) % 8)) := by
      have : (rb6.readReg64 .x9).truncate 32 = BitVec.ofNat 32 ((tail + 1) % 8) := by
        change ((BitVec.ofNat 32 ((tail + 1) % 8)).zeroExtend 64).truncate 32 = _; bv_omega
      rw [this]
    mt_apply (entails_cut hqtRew); mt_splitl [hqt]; · mt_exact hqt
    mt_intro hqt
    -- Ghost update: prod_push_ghost!
    mt_apply (wpStop_bupd_cut (prod_push_ghost g pid len nchunks idx k (done0 := done0) (done1 := done1)
      hhead htail hqlt hteq hm hbal hidx))
    mt_splitl [hqh, hqt, hqc, hpd, hRingBack, hqs, hEl, hp0, hp1, hc0, hc1, hd0, hd1, hall, hPush, hPDone]
    · mt_frame
    mt_intro ⟨hQnew, ⟨hPush', hPDone'⟩⟩
    -- 0x1010468 (insn 48): bl mt_mutex_unlock
    let rb7 : MachineRegs := { rb6 with x30 := 0x101046c#64 }
    mt_apply (wpStop_pure_step (pc := 0x1010468#64) (pc' := mutexUnlockPc)
      (word := 0x97ffff75#32) (rb := rb6) (rb' := rb7) (by decide)
      (by rw [evalWord_bl (off := mutexUnlockPc - 0x1010468#64) (by decide)]; rfl))
    mt_splitl []; · mt_apply (pwWord 48 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (rt.mutex_unlock_spec (N := nQMu) (E := ⊤) (pc := mutexUnlockPc) (m := gQMuAddr)
      (R := QInv g len nchunks) (rb := rb7) (r := none) rfl (Namespace.sub_top nQMu) rfl)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hQMu
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_splitl [hQnew]; · mt_exact hQnew
    mt_intro hR hM
    -- 0x101046c..0x1010470 (insns 49..50): mov x0, x21; bl mt_cond_signal
    let rb8 : MachineRegs := { rb7 with x0 := gNotEmptyAddr, x30 := 0x1010474#64 }
    have hseq3 : evalPureSeq producerWorkerPc producerWorkerWords 49 2 rb7 = some (condSignalPc, rb8) := by
      refine evalPureSeq_cons (rb1 := { rb7 with x0 := gNotEmptyAddr }) rfl
        (by rw [evalWord_mov64 (rd := .x0) (rm := .x21) (by decide)]
            have : rb7.readReg64 .x21 = gNotEmptyAddr := hpr13.2.2.2.1.trans hx21
            rw [this]; rfl) (by decide) ?_
      refine evalPureSeq_one rfl ?_
      rw [evalWord_bl (off := condSignalPc - 0x1010470#64) (by decide)]; rfl
    mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 49 2 (by decide) hseq3)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (rt.cond_signal_spec (N_c := nNotEmpty) (E := ⊤) (pc := condSignalPc)
      (c := gNotEmptyAddr) (rb := rb8) (r := none) rfl (Namespace.sub_top nNotEmpty) rfl)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hNE
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM]; · mt_exact hM
    mt_intro %rb9 %hpr9 hR hM
    have hpr38 : PreservesSavedNoLr rb3 rb8 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hpr19 : PreservesSavedNoLr rb1 rb9 :=
      preservesSavedNoLr_trans (preservesSavedNoLr_trans hpr13 hpr38) (preservesSavedNoLr_of_callee hpr9)
    -- 0x1010474..0x101047c (insns 51..53): add x22, x22, #2; cmp x22, x23; b.lo 0x10103fc
    have hidx2 : BitVec.ofNat 64 idx + 2#64 = BitVec.ofNat 64 (idx + 2) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    let rb10 : MachineRegs :=
      { rb9 with
        x22 := BitVec.ofNat 64 (idx + 2)
        pstate := subPState (BitVec.ofNat 64 (idx + 2)) (BitVec.ofNat 64 nchunks) }
    by_cases hmore : idx + 2 < nchunks
    · have hcond : ConditionHolds .CC rb10.pstate = true := by
        change ConditionHolds .CC (subPState (BitVec.ofNat 64 (idx + 2)) (BitVec.ofNat 64 nchunks)) = true
        rw [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq, BitVec.lt_def]
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show idx + 2 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show nchunks < 2 ^ 64 by omega)]
        exact hmore
      have hseq4 : evalPureSeq producerWorkerPc producerWorkerWords 51 3 rb9 = some (0x10103fc#64, rb10) := by
        let r4a : MachineRegs := { rb9 with x22 := BitVec.ofNat 64 (idx + 2) }
        refine evalPureSeq_cons (rb1 := r4a) rfl
          (by rw [evalWord_addImm64 (rd := .x22) (rn := .x22) (imm := 2#12) (sh := false) (by decide)]
              change some (0x1010478#64, rb9.writeReg64 .x22 (rb9.readReg64 .x22 + 2#64)) = _
              have : rb9.readReg64 .x22 + 2#64 = BitVec.ofNat 64 (idx + 2) := by
                change rb9.x22 + 2#64 = _; rw [hpr19.2.2.2.2.1.trans hx22, hidx2]
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := rb10) rfl
          (by rw [evalWord_cmpReg64 (rn := .x22) (rm := .x23) (by decide)]
              have : r4a.readReg64 .x23 = BitVec.ofNat 64 nchunks := hpr19.2.2.2.2.2.1.trans hx23
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_bCond (cc := .CC) (off := 0x10103fc#64 - 0x101047c#64) (rb := rb10) (by decide), hcond]; rfl
      mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 51 3 (by decide) hseq4)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (ih (idx + 2) (k + 1) stk3 rb10 none hrestEq hmore (by omega) (by omega) hstk3
        (hpr19.1.trans hsp) (hpr19.2.1.trans hx19) (hpr19.2.2.1.trans hx20)
        (hpr19.2.2.2.1.trans hx21) rfl (hpr19.2.2.2.2.2.1.trans hx23) (hpr19.2.2.2.2.2.2.1.trans hx24)
        (hpr19.2.2.2.2.2.2.2.2.1.trans hx26) (hpr19.2.2.2.2.2.2.2.2.2.1.trans hx27)
        (hpr19.2.2.2.2.2.2.2.2.2.2.1.trans hx28))
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hQMu
      mt_splitl []; · mt_exact hNF
      mt_splitl []; · mt_exact hNE
      mt_splitl []; · mt_exact hWg
      mt_splitl []; · mt_exact hTr
      mt_splitl []; · mt_modintro; mt_exact hExit
      mt_frame
    · -- Done pushing! k + 1 = prodCount pid nchunks
      have hcond : ConditionHolds .CC rb10.pstate = false := by
        change ConditionHolds .CC (subPState (BitVec.ofNat 64 (idx + 2)) (BitVec.ofNat 64 nchunks)) = false
        rw [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not, BitVec.lt_def]
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show idx + 2 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show nchunks < 2 ^ 64 by omega)]
        exact hmore
      have hseq4 : evalPureSeq producerWorkerPc producerWorkerWords 51 3 rb9 = some (0x1010480#64, rb10) := by
        let r4a : MachineRegs := { rb9 with x22 := BitVec.ofNat 64 (idx + 2) }
        refine evalPureSeq_cons (rb1 := r4a) rfl
          (by rw [evalWord_addImm64 (rd := .x22) (rn := .x22) (imm := 2#12) (sh := false) (by decide)]
              change some (0x1010478#64, rb9.writeReg64 .x22 (rb9.readReg64 .x22 + 2#64)) = _
              have : rb9.readReg64 .x22 + 2#64 = BitVec.ofNat 64 (idx + 2) := by
                change rb9.x22 + 2#64 = _; rw [hpr19.2.2.2.2.1.trans hx22, hidx2]
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_cons (rb1 := rb10) rfl
          (by rw [evalWord_cmpReg64 (rn := .x22) (rm := .x23) (by decide)]
              have : r4a.readReg64 .x23 = BitVec.ofNat 64 nchunks := hpr19.2.2.2.2.2.1.trans hx23
              rw [this]; rfl) (by decide) ?_
        refine evalPureSeq_one rfl ?_
        rw [evalWord_bCond (cc := .CC) (off := 0x10103fc#64 - 0x101047c#64) (rb := rb10) (by decide), hcond]; rfl
      mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 51 3 (by decide) hseq4)
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hTr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      have hkDone : k + 1 = prodCount pid nchunks := by
        rcases pid with ⟨p, hp⟩
        have h01 : p = 0 ∨ p = 1 := by omega
        rcases h01 with rfl | rfl <;> (simp only [prodCount, Nat.one_ne_zero, ↓reduceIte] at *; omega)
      have hPushDone : ghostHalf (Extra := Extra) (γPushOf g pid) (k + 1) ⊢
          ghostHalf (γPushOf g pid) (prodCount pid nchunks) := by rw [hkDone]
      mt_apply (entails_cut hPushDone); mt_splitl [hPush']; · mt_exact hPush'
      mt_intro hPush''
      mt_apply (producer_epilogue rt (g := g) (γWg := γWg) pid len nchunks
        (spF := spF) (x29s := x29s) (retPc := retPc)
        (rb := rb10) (r := none) (hpr19.1.trans hsp) hsp16)
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hQMu
      mt_splitl []; · mt_exact hNE
      mt_splitl []; · mt_exact hWg
      mt_splitl []; · mt_exact hTr
      mt_splitl []; · mt_modintro; mt_exact hExit
      mt_frame

/-! ## 4. Top-Level `producer_worker_spec` (`0x10103a8`, 76 insns) -/

public theorem producer_worker_spec
    (rt : MiniThreadRTIface Extra prodconsQueueAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : ProdconsGhosts} {γWg : rt.WgHandle}
    (pid : Fin 2) (len nchunks : Nat) (hlen : len ≤ 65536) (hnc : nchunks = (len + 255) / 256)
    {argAddr stackTop : BitVec 64} {stackBytes : List (BitVec 8)} {dqArg : DFrac}
    {rb : MachineRegs}
    (hsp16 : stackTop.toNat % 16 = 0) (hstkLen : stackBytes.length = 8192)
    (hx0 : rb.x0 = argAddr) (hsp : rb.sp = stackTop) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) producerWorkerPc producerWorkerWords ∗
          rt.Mutex nQMu gQMuAddr (QInv g len nchunks) ∗
          rt.Cond nNotFull gNotFullAddr ∗
          rt.Cond nNotEmpty gNotEmptyAddr ∗
          rt.WaitGroup nWg gWgAddr γWg 4 (WorkerPost g) ∗
          erasedTrace ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) tid rb' ∗ erasedTrace) -∗
              wpStop Program.pureMem stop tid ⊤ rb.x30)) ∗
          ptsTo64 argAddr dqArg (BitVec.ofNat 64 pid.val) ∗
          ptsTo64 (argAddr + 8#64) dqArg (BitVec.ofNat 64 len) ∗
          ptsTo64 (argAddr + 16#64) dqArg (BitVec.ofNat 64 nchunks) ∗
          ptsToBytes (stackTop - 8192#64) (.own 1) stackBytes ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          rt.WgWorkerTok γWg pid.val ∗
          ghostHalf (γPushOf g pid) 0 ∗
          exclTok (γPDoneOf g pid) ∗
          sepBigMt ((prodIndicesFrom nchunks pid.val).map (fun i => setElem g.γRem i))) ⊢
      wpStop Program.pureMem stop tid ⊤ producerWorkerPc := by
  let spF : BitVec 64 := stackTop - 96#64
  have hspF16 : spF.toNat % 16 = 0 := mod16_sub hsp16 (by decide)
  -- Split 8192B stack into [sp - 8192, spF - 32), 32B scratch [spF - 32, spF), 96B frame [spF, stackTop)
  have hstkSplit : ptsToBytes (Extra := Extra) (stackTop - 8192#64) (.own 1) stackBytes ⊢
      iprop(ptsToBytes (spF - 32#64) (.own 1) ((stackBytes.drop 8064).take 32) ∗
            ptsToBytes spF (.own 1) (stackBytes.drop 8096)) := by
    rw [ptsToBytes_split_at (stackTop - 8192#64) (.own 1) stackBytes 8064 (by omega) (by omega)]
    have ha1 : stackTop - 8192#64 + BitVec.ofNat 64 8064 = spF - 32#64 := by
      dsimp only [spF]; bv_omega
    rw [ha1, ptsToBytes_split_at (spF - 32#64) (.own 1) (stackBytes.drop 8064) 32
      (by simp [hstkLen]) (by simp [hstkLen])]
    have ha2 : spF - 32#64 + BitVec.ofNat 64 32 = spF := by bv_omega
    rw [ha2, List.drop_drop]
    mt_start as ⟨_, hrest⟩; mt_exact hrest
  mt_start as ⟨#hRT, ⟨#hCode, ⟨#hQMu, ⟨#hNF, ⟨#hNE, ⟨#hWg, ⟨#hTr, ⟨#hExit,
    ⟨hArg0, ⟨hArg8, ⟨hArg16, ⟨hStkAll, ⟨hR, ⟨hM, ⟨hWgTok, ⟨hPush, ⟨hPDone, hToks⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hstkSplit); mt_splitl [hStkAll]; · mt_exact hStkAll
  mt_intro ⟨hStk32, hFrameBytes⟩
  have hFrameSplit : ptsToBytes (Extra := Extra) spF (.own 1) (stackBytes.drop 8096) ⊢
      iprop(∃ (o0 o8 o10 o18 o20 o28 o30 o38 o40 o48 o50 o58 : BitVec 64),
        ptsTo64 spF (.own 1) o0 ∗ ptsTo64 (spF + 8#64) (.own 1) o8 ∗
        ptsTo64 (spF + 16#64) (.own 1) o10 ∗ ptsTo64 (spF + 24#64) (.own 1) o18 ∗
        ptsTo64 (spF + 32#64) (.own 1) o20 ∗ ptsTo64 (spF + 40#64) (.own 1) o28 ∗
        ptsTo64 (spF + 48#64) (.own 1) o30 ∗ ptsTo64 (spF + 56#64) (.own 1) o38 ∗
        ptsTo64 (spF + 64#64) (.own 1) o40 ∗ ptsTo64 (spF + 72#64) (.own 1) o48 ∗
        ptsTo64 (spF + 80#64) (.own 1) o50 ∗ ptsTo64 (spF + 88#64) (.own 1) o58) := by
    have h96 := ptsToBytes_split_frame96 (Extra := Extra) (sp := stackTop) (bs := stackBytes.drop 8096)
      (by simp [hstkLen])
    rw [show stackTop - 96#64 = spF from rfl,
        show stackTop - 88#64 = spF + 8#64 by dsimp only [spF]; bv_omega,
        show stackTop - 80#64 = spF + 16#64 by dsimp only [spF]; bv_omega,
        show stackTop - 72#64 = spF + 24#64 by dsimp only [spF]; bv_omega,
        show stackTop - 64#64 = spF + 32#64 by dsimp only [spF]; bv_omega,
        show stackTop - 56#64 = spF + 40#64 by dsimp only [spF]; bv_omega,
        show stackTop - 48#64 = spF + 48#64 by dsimp only [spF]; bv_omega,
        show stackTop - 40#64 = spF + 56#64 by dsimp only [spF]; bv_omega,
        show stackTop - 32#64 = spF + 64#64 by dsimp only [spF]; bv_omega,
        show stackTop - 24#64 = spF + 72#64 by dsimp only [spF]; bv_omega,
        show stackTop - 16#64 = spF + 80#64 by dsimp only [spF]; bv_omega,
        show stackTop - 8#64 = spF + 88#64 by dsimp only [spF]; bv_omega] at h96
    exact h96
  mt_apply (entails_cut hFrameSplit)
  mt_splitl [hFrameBytes]; · mt_exact hFrameBytes
  mt_intro hF
  mt_cases hF as ⟨%o0, hF⟩; mt_cases hF as ⟨%o8, hF⟩
  mt_cases hF as ⟨%o10, hF⟩; mt_cases hF as ⟨%o18, hF⟩
  mt_cases hF as ⟨%o20, hF⟩; mt_cases hF as ⟨%o28, hF⟩
  mt_cases hF as ⟨%o30, hF⟩; mt_cases hF as ⟨%o38, hF⟩
  mt_cases hF as ⟨%o40, hF⟩; mt_cases hF as ⟨%o48, hF⟩
  mt_cases hF as ⟨%o50, hF⟩; mt_cases hF as ⟨%o58,
    ⟨hf0, ⟨hf8, ⟨hf10, ⟨hf18, ⟨hf20, ⟨hf28, ⟨hf30, ⟨hf38, ⟨hf40, ⟨hf48, ⟨hf50, hf58⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x10103a8 (insn 0): stp x29, x30, [sp, #-0x60]!
  mt_apply (wpStop_stp64_preIdx (pc := 0x10103a8#64) (ea := spF) (off := -96#64)
    (word := 0xa9ba7bfd#32) (old1 := o0) (old2 := o8) (rn := .sp) (rt1 := .x29) (rt2 := .x30)
    (rb := rb) (r := none) (by decide) (by decide) (fun _ => by rw [hsp]; exact hsp16)
    (by change rb.sp + (-96#64) = spF; rw [hsp]; dsimp only [spF]; bv_omega))
  mt_splitl []; · mt_apply (pwWord 0 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf0]; · mt_exact hf0
  mt_splitl [hf8]; · mt_exact hf8
  mt_intro hR hM hf0 hf8
  let rb1 : MachineRegs := { rb with sp := spF }
  -- 0x10103ac (insn 1): stp x24, x23, [sp, #0x30]
  mt_apply (wpStop_stp64_off (pc := 0x10103ac#64) (ea := spF + 48#64) (off := 48#64)
    (word := 0xa9035ff8#32) (old1 := o30) (old2 := o38) (rn := .sp) (rt1 := .x24) (rt2 := .x23)
    (rb := rb1) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (pwWord 1 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf30]; · mt_exact hf30
  mt_splitl [hf38]; · rw [show spF + 48#64 + 8#64 = spF + 56#64 by bv_omega]; mt_exact hf38
  mt_intro hR hM hf30 hf38
  -- 0x10103b0 (insn 2): ldr x23, [x0, #0x10]
  mt_apply (wpStop_ldr64_any (pc := 0x10103b0#64) (ea := argAddr + 16#64) (off := 16#64)
    (word := 0xf9400817#32) (v := BitVec.ofNat 64 nchunks) (rn := .x0) (rt := .x23)
    (dq := dqArg) (rb := rb1) (by decide) (by decide) (fun h => by cases h)
    (by change rb.x0 + 16#64 = _; rw [hx0]))
  mt_splitl []; · mt_apply (pwWord 2 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hArg16]; · mt_exact hArg16
  mt_intro hR _
  let rb2 : MachineRegs := { rb1 with x23 := BitVec.ofNat 64 nchunks }
  -- 0x10103b4 (insn 3): stp x22, x21, [sp, #0x40]
  mt_apply (wpStop_stp64_off (pc := 0x10103b4#64) (ea := spF + 64#64) (off := 64#64)
    (word := 0xa90457f6#32) (old1 := o40) (old2 := o48) (rn := .sp) (rt1 := .x22) (rt2 := .x21)
    (rb := rb2) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (pwWord 3 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf40]; · mt_exact hf40
  mt_splitl [hf48]; · rw [show spF + 64#64 + 8#64 = spF + 72#64 by bv_omega]; mt_exact hf48
  mt_intro hR hM hf40 hf48
  -- 0x10103b8 (insn 4): ldr x22, [x0]
  mt_apply (wpStop_ldr64_any (pc := 0x10103b8#64) (ea := argAddr) (off := 0#64)
    (word := 0xf9400016#32) (v := BitVec.ofNat 64 pid.val) (rn := .x0) (rt := .x22)
    (dq := dqArg) (rb := rb2) (by decide) (by decide) (fun h => by cases h)
    (by change rb.x0 + 0#64 = _; rw [hx0, BitVec.add_zero]))
  mt_splitl []; · mt_apply (pwWord 4 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hArg0]; · mt_exact hArg0
  mt_intro hR _
  let rb3 : MachineRegs := { rb2 with x22 := BitVec.ofNat 64 pid.val }
  -- 0x10103bc (insn 5): stp x28, x27, [sp, #0x10]
  mt_apply (wpStop_stp64_off (pc := 0x10103bc#64) (ea := spF + 16#64) (off := 16#64)
    (word := 0xa9016ffc#32) (old1 := o10) (old2 := o18) (rn := .sp) (rt1 := .x28) (rt2 := .x27)
    (rb := rb3) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (pwWord 5 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf10]; · mt_exact hf10
  mt_splitl [hf18]; · rw [show spF + 16#64 + 8#64 = spF + 24#64 by bv_omega]; mt_exact hf18
  mt_intro hR hM hf10 hf18
  -- 0x10103c0 (insn 6): cmp x22, x23
  let rb4 : MachineRegs := { rb3 with pstate := subPState (BitVec.ofNat 64 pid.val) (BitVec.ofNat 64 nchunks) }
  mt_apply (wpStop_pure_step (pc := 0x10103c0#64) (pc' := 0x10103c4#64)
    (word := 0xeb1702df#32) (rb := rb3) (rb' := rb4) (by decide)
    (by rw [evalWord_cmpReg64 (rn := .x22) (rm := .x23) (by decide)]; rfl))
  mt_splitl []; · mt_apply (pwWord 6 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- 0x10103c4 (insn 7): stp x26, x25, [sp, #0x20]
  mt_apply (wpStop_stp64_off (pc := 0x10103c4#64) (ea := spF + 32#64) (off := 32#64)
    (word := 0xa90267fa#32) (old1 := o20) (old2 := o28) (rn := .sp) (rt1 := .x26) (rt2 := .x25)
    (rb := rb4) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (pwWord 7 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf20]; · mt_exact hf20
  mt_splitl [hf28]; · rw [show spF + 32#64 + 8#64 = spF + 40#64 by bv_omega]; mt_exact hf28
  mt_intro hR hM hf20 hf28
  -- 0x10103c8 (insn 8): stp x20, x19, [sp, #0x50]
  mt_apply (wpStop_stp64_off (pc := 0x10103c8#64) (ea := spF + 80#64) (off := 80#64)
    (word := 0xa9054ff4#32) (old1 := o50) (old2 := o58) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
    (rb := rb4) (r := none) (by decide) (by decide) (fun _ => hspF16) rfl)
  mt_splitl []; · mt_apply (pwWord 8 rfl (by decide)); mt_exact hCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hf50]; · mt_exact hf50
  mt_splitl [hf58]; · rw [show spF + 80#64 + 8#64 = spF + 88#64 by bv_omega]; mt_exact hf58
  mt_intro hR hM hf50 hf58
  -- Pack ProducerFrame spF rb.x29 rb.x30
  have hPackF :
      iprop(ptsTo64 (Extra := Extra) spF (.own 1) (rb.readReg64 .x29) ∗
            ptsTo64 (spF + 8#64) (.own 1) (rb.readReg64 .x30) ∗
            ptsTo64 (spF + 16#64) (.own 1) (rb3.readReg64 .x28) ∗
            ptsTo64 (spF + 16#64 + 8#64) (.own 1) (rb3.readReg64 .x27) ∗
            ptsTo64 (spF + 32#64) (.own 1) (rb4.readReg64 .x26) ∗
            ptsTo64 (spF + 32#64 + 8#64) (.own 1) (rb4.readReg64 .x25) ∗
            ptsTo64 (spF + 48#64) (.own 1) (rb1.readReg64 .x24) ∗
            ptsTo64 (spF + 48#64 + 8#64) (.own 1) (rb1.readReg64 .x23) ∗
            ptsTo64 (spF + 64#64) (.own 1) (rb2.readReg64 .x22) ∗
            ptsTo64 (spF + 64#64 + 8#64) (.own 1) (rb2.readReg64 .x21) ∗
            ptsTo64 (spF + 80#64) (.own 1) (rb4.readReg64 .x20) ∗
            ptsTo64 (spF + 80#64 + 8#64) (.own 1) (rb4.readReg64 .x19)) ⊢
        ProducerFrame spF rb.x29 rb.x30 := by
    mt_start as ⟨a0, ⟨a8, ⟨a10, ⟨a18, ⟨a20, ⟨a28, ⟨a30, ⟨a38, ⟨a40, ⟨a48, ⟨a50, a58⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    unfold ProducerFrame
    mt_splitl [a0]; · mt_exact a0
    mt_splitl [a8]; · mt_exact a8
    mt_exists rb3.readReg64 .x28, rb3.readReg64 .x27, rb4.readReg64 .x26, rb4.readReg64 .x25,
      rb1.readReg64 .x24, rb1.readReg64 .x23, rb2.readReg64 .x22, rb2.readReg64 .x21,
      rb4.readReg64 .x20, rb4.readReg64 .x19
    rw [show spF + 16#64 + 8#64 = spF + 24#64 by bv_omega,
        show spF + 32#64 + 8#64 = spF + 40#64 by bv_omega,
        show spF + 48#64 + 8#64 = spF + 56#64 by bv_omega,
        show spF + 64#64 + 8#64 = spF + 72#64 by bv_omega,
        show spF + 80#64 + 8#64 = spF + 88#64 by bv_omega] at *
    mt_frame
  mt_apply (entails_cut hPackF)
  mt_splitl [hf0, hf8, hf10, hf18, hf20, hf28, hf30, hf38, hf40, hf48, hf50, hf58]; · mt_frame
  mt_intro hFrame
  -- 0x10103cc (insn 9): b.hs 0x1010480
  by_cases hskip : nchunks ≤ pid.val
  · have hcond : ConditionHolds .CS rb4.pstate = true := by
      change ConditionHolds .CS (subPState (BitVec.ofNat 64 pid.val) (BitVec.ofNat 64 nchunks)) = true
      rw [AtomSep.conditionHolds_CS_subPState, decide_eq_true_eq, BitVec.le_def]
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show pid.val < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show nchunks < 2 ^ 64 by omega)]
      exact hskip
    mt_apply (wpStop_pure_step (pc := 0x10103cc#64) (pc' := 0x1010480#64)
      (word := 0x540005a2#32) (rb := rb4) (rb' := rb4) (by decide)
      (by rw [evalWord_bCond (cc := .CS) (off := 0x1010480#64 - 0x10103cc#64) (by decide), hcond]; rfl))
    mt_splitl []; · mt_apply (pwWord 9 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    have hpc0 : prodCount pid nchunks = 0 := by
      rcases pid with ⟨p, hp⟩
      have h01 : p = 0 ∨ p = 1 := by omega
      rcases h01 with rfl | rfl <;> (simp only [prodCount, Nat.one_ne_zero, ↓reduceIte] at *; omega)
    have hPush0 : ghostHalf (Extra := Extra) (γPushOf g pid) 0 ⊢
        ghostHalf (γPushOf g pid) (prodCount pid nchunks) := by rw [hpc0]
    mt_apply (entails_cut hPush0); mt_splitl [hPush]; · mt_exact hPush
    mt_intro hPush'
    mt_apply (producer_epilogue rt (g := g) (γWg := γWg) pid len nchunks
      (spF := spF) (x29s := rb.x29) (retPc := rb.x30) (rb := rb4) (r := none) rfl hspF16)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hQMu
    mt_splitl []; · mt_exact hNE
    mt_splitl []; · mt_exact hWg
    mt_splitl []; · mt_exact hTr
    mt_splitl []; · mt_modintro; mt_exact hExit
    mt_frame
  · have hlt : pid.val < nchunks := by omega
    have hcond : ConditionHolds .CS rb4.pstate = false := by
      change ConditionHolds .CS (subPState (BitVec.ofNat 64 pid.val) (BitVec.ofNat 64 nchunks)) = false
      rw [AtomSep.conditionHolds_CS_subPState, decide_eq_false_iff_not, BitVec.le_def]
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show pid.val < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show nchunks < 2 ^ 64 by omega)]
      exact hskip
    mt_apply (wpStop_pure_step (pc := 0x10103cc#64) (pc' := 0x10103d0#64)
      (word := 0x540005a2#32) (rb := rb4) (rb' := rb4) (by decide)
      (by rw [evalWord_bCond (cc := .CS) (off := 0x1010480#64 - 0x10103cc#64) (by decide), hcond]; rfl))
    mt_splitl []; · mt_apply (pwWord 9 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- 0x10103d0 (insn 10): ldr x24, [x0, #0x8]
    mt_apply (wpStop_ldr64_any (pc := 0x10103d0#64) (ea := argAddr + 8#64) (off := 8#64)
      (word := 0xf9400418#32) (v := BitVec.ofNat 64 len) (rn := .x0) (rt := .x24)
      (dq := dqArg) (rb := rb4) (by decide) (by decide) (fun h => by cases h)
      (by change rb.x0 + 8#64 = _; rw [hx0]))
    mt_splitl []; · mt_apply (pwWord 10 rfl (by decide)); mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hArg8]; · mt_exact hArg8
    mt_intro hR _
    let rb5 : MachineRegs := { rb4 with x24 := BitVec.ofNat 64 len }
    -- 0x10103d4..0x10103f8 (insns 11..20): 10 pure address-setup insns
    let rb6 : MachineRegs :=
      { rb5 with
        x19 := gQMuAddr
        x20 := gNotFullAddr
        x26 := 0x1020000#64
        x27 := gQAddr
        x28 := 0x1020000#64
        x21 := gNotEmptyAddr }
    have hseqSetup : evalPureSeq producerWorkerPc producerWorkerWords 11 10 rb5 = some (0x10103fc#64, rb6) := by
      refine evalPureSeq_cons rfl (evalWord_nop (by decide)) (by decide) ?_
      refine evalPureSeq_cons rfl (evalWord_adr (rd := .x19) (off := gQMuAddr - 0x10103d8#64) (by decide)) (by decide) ?_
      refine evalPureSeq_cons rfl (evalWord_nop (by decide)) (by decide) ?_
      refine evalPureSeq_cons rfl (evalWord_adr (rd := .x20) (off := gNotFullAddr - 0x10103e0#64) (by decide)) (by decide) ?_
      refine evalPureSeq_cons rfl (evalWord_adrp (rd := .x26) (off := 0x10000#64) (by decide)) (by decide) ?_
      refine evalPureSeq_cons rfl (evalWord_nop (by decide)) (by decide) ?_
      refine evalPureSeq_cons rfl (evalWord_adr (rd := .x27) (off := gQAddr - 0x10103ec#64) (by decide)) (by decide) ?_
      refine evalPureSeq_cons rfl (evalWord_adrp (rd := .x28) (off := 0x10000#64) (by decide)) (by decide) ?_
      refine evalPureSeq_cons rfl (evalWord_nop (by decide)) (by decide) ?_
      refine evalPureSeq_one rfl ?_
      rw [evalWord_adr (rd := .x21) (off := gNotEmptyAddr - 0x10103f8#64) (by decide)]; rfl
    mt_apply (wpStop_pure_seq (base := producerWorkerPc) (ws := producerWorkerWords) 11 10 (by decide) hseqSetup)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (producer_loop rt (g := g) (γWg := γWg) pid len nchunks hlen hnc
      (spF := spF) (x29s := rb.x29) (retPc := rb.x30)
      hspF16 (prodIndicesFrom nchunks pid.val) pid.val 0 ((stackBytes.drop 8064).take 32) rb6 none
      rfl hlt (by omega) (by omega) (by simp [hstkLen]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hQMu
    mt_splitl []; · mt_exact hNF
    mt_splitl []; · mt_exact hNE
    mt_splitl []; · mt_exact hWg
    mt_splitl []; · mt_exact hTr
    mt_splitl []; · mt_modintro; mt_exact hExit
    mt_frame

end Producer

end CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
