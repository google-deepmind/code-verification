/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32Ghost

import CaseStudies.MiniThreadRT.Proofs.Pure.Models
import CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32Steps
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
import CaseStudies.MiniThreadRT.Generated.FanoutCrc32Placement
import ProofLib.Arm64.BV.Decode
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Core.Process.FastElfCore
import Iris.BI.DerivedLaws
import Iris.BI.Instances

/-!
# Parametric Worker Thread Proof for `fanout_crc32` (`worker_fn`, 31 insns)

Proves `worker_fn_spec` parametrically over an abstract `rt : MiniThreadRTIface FanoutExtra fanoutAddrs`
without importing `Proofs.Runtime.Impl` or any runtime implementation module.
-/

set_option autoImplicit false

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32

open Arm64 Arm64.Process
open AtomSep (MachineRegs evalPureInstr? fragCodeAt)
open AtomSep.ObjLink
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.FanoutCrc32
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
open Iris Iris.BI

/-! ## 1. Runtime Address Table, Namespaces, & Sealed Code Fragments -/

/-- Linked runtime symbol address table for `fanout_crc32_c.elf`. -/
@[expose] public def fanoutAddrs : MtRuntimeAddrs where
  startAddr          := 0x1010258#64
  cMainAddr          := 0x10105f4#64
  readStdinLimitAddr := 0x101021c#64
  spawnAddr          := 0x1010530#64
  crc32UpdateAddr    := some 0x1010268#64
  wgInitAddr         := some 0x10102c8#64
  wgAddAddr          := some 0x10102d0#64
  wgDoneAddr         := some 0x10102d8#64
  wgWaitAddr         := some 0x10102fc#64
  chanInitAddr       := some 0x1010328#64
  chanSendAddr       := some 0x101033c#64
  chanRecvAddr       := some 0x1010410#64
  chanCloseAddr      := some 0x10104e8#64

@[expose] public def N_jobs_mu  : AtomSep.MtIris.Namespace := nsChild nsRoot 0
@[expose] public def N_jobs_seq : AtomSep.MtIris.Namespace := nsChild nsRoot 1
@[expose] public def N_res_mu   : AtomSep.MtIris.Namespace := nsChild nsRoot 2
@[expose] public def N_res_seq  : AtomSep.MtIris.Namespace := nsChild nsRoot 3
@[expose] public def N_wg       : AtomSep.MtIris.Namespace := nsChild nsRoot 4
@[expose] public def N_acct     : AtomSep.MtIris.Namespace := nsChild nsRoot 5

public theorem ns_jobs_disj : N_jobs_mu.mask ## N_jobs_seq.mask :=
  nsChild_disjoint nsRoot (by decide)

public theorem ns_res_disj : N_res_mu.mask ## N_res_seq.mask :=
  nsChild_disjoint nsRoot (by decide)

private def workerWords : List (BitVec 32) :=
  [ 0xd10103ff#32, 0xd503201f#32, 0x10081500#32, 0x910023e1#32,
    0xf90013fe#32, 0xa9034ff4#32, 0x97ffffa0#32, 0x34000220#32,
    0xd503201f#32, 0x10081573#32, 0xd503201f#32, 0x100813f4#32,
    0xa9410be1#32, 0x2a1f03e0#32, 0x97ffff2e#32, 0xf94007e1#32,
    0x2a0003e2#32, 0xaa1303e0#32, 0xaa1f03e3#32, 0x97ffff5e#32,
    0x910023e1#32, 0xaa1403e0#32, 0x97ffff90#32, 0x35fffea0#32,
    0xd503201f#32, 0x100814a0#32, 0x97ffff3e#32, 0xa9434ff4#32,
    0xf94013fe#32, 0x910103ff#32, 0xd65f03c0#32 ]

private theorem worker_slice_eq_words :
    fanoutCrc32WorkerFnSlice = wordsToBytes workerWords := by
  have h : (fanoutCrc32WorkerFnSlice == wordsToBytes workerWords) = true := by exact_refl_true
  exact eq_of_beq h

private theorem worker_slice_check :
    FastElfCore.checkSortedSubslices fanoutCrc32Bytes [(0x578, fanoutCrc32WorkerFnSlice)] = true := by
  exact_refl_true

/-- Sealed persistent fragment for `worker_fn`'s linked machine code at `0x1010578`. -/
public noncomputable def workerCode : MtIPropFor FanoutExtra :=
  ownMtFrag (Extra := FanoutExtra) (atTid mainTid (fragCodeAt 0x1010578#64 fanoutCrc32WorkerFnSlice))

public instance instPersistentWorkerCode : Persistent workerCode := by
  unfold workerCode; infer_instance

public theorem workerCode_of_slice {sl : List (BitVec 8)}
    (hsl : sl = (fanoutCrc32Bytes.drop 0x578).take 124) :
    ownMtFrag (Extra := FanoutExtra) (atTid mainTid (fragCodeAt 0x1010578#64 sl)) ⊢ workerCode := by
  have hmem : (0x578, fanoutCrc32WorkerFnSlice) ∈ [(0x578, fanoutCrc32WorkerFnSlice)] := by simp
  have hwf := (FastElfCore.checkSortedSubslices_mem_sound worker_slice_check hmem).2
  have hlen : fanoutCrc32WorkerFnSlice.length = 124 := by
    rw [worker_slice_eq_words, wordsToBytes_length]; rfl
  rw [hlen] at hwf
  rw [hsl, hwf]
  unfold workerCode; exact .rfl

private theorem workerCode_to_codeWords :
    workerCode ⊢ codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords := by
  unfold workerCode
  rw [worker_slice_eq_words]
  exact codeWords_of_frag 0x1010578#64 workerWords (by decide)

/-! ## 2. Parametric Shared Context Bundle (`FanoutCtx`) -/

/-- All persistent resources (abstract `rt.RuntimeCode`, `workerCode`, `rt.Chan` ×2,
    `rt.WaitGroup`, `AcctInv`, `erasedTrace`) shared across `c_main` and all 4 worker threads. -/
public noncomputable def FanoutCtx (rt : MiniThreadRTIface FanoutExtra fanoutAddrs)
    (γ : FanoutHandle) (γWg : rt.WgHandle)
    (dataBytes : List (BitVec 8)) (len nchunks : Nat) : MtIPropFor FanoutExtra :=
  iprop(workerCode ∗
        rt.RuntimeCode ∗
        rt.Chan N_jobs_mu N_jobs_seq 0x1020820#64 0x1030878#64 64 (jobsGhost γ 0x1020874#64 len nchunks) ∗
        rt.Chan N_res_mu N_res_seq 0x1020848#64 0x1030e78#64 64 (resGhost γ dataBytes len nchunks) ∗
        rt.WaitGroup N_wg 0x1020870#64 γWg 4 (workerPost γ nchunks) ∗
        AcctInv N_acct γ nchunks ∗
        erasedTrace)

public instance instPersistentFanoutCtx (rt : MiniThreadRTIface FanoutExtra fanoutAddrs)
    (γ : FanoutHandle) (γWg : rt.WgHandle)
    (dataBytes : List (BitVec 8)) (len nchunks : Nat) :
    Persistent (FanoutCtx rt γ γWg dataBytes len nchunks) := by
  unfold FanoutCtx; infer_instance

public theorem fanoutCtx_eq (rt : MiniThreadRTIface FanoutExtra fanoutAddrs)
    (γ : FanoutHandle) (γWg : rt.WgHandle)
    (dataBytes : List (BitVec 8)) (len nchunks : Nat) :
    FanoutCtx rt γ γWg dataBytes len nchunks =
      iprop(workerCode ∗
            rt.RuntimeCode ∗
            rt.Chan N_jobs_mu N_jobs_seq 0x1020820#64 0x1030878#64 64 (jobsGhost γ 0x1020874#64 len nchunks) ∗
            rt.Chan N_res_mu N_res_seq 0x1020848#64 0x1030e78#64 64 (resGhost γ dataBytes len nchunks) ∗
            rt.WaitGroup N_wg 0x1020870#64 γWg 4 (workerPost γ nchunks) ∗
            AcctInv N_acct γ nchunks ∗
            erasedTrace) := by
  unfold FanoutCtx; rfl

/-! ## 3. Direct O(1) `codeWords` Stepping Lemmas -/

private theorem workerBase_add_mul4_mod4 (i : Nat) :
    (0x1010578#64 + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (0x1010578 + 4 * i % 2 ^ 64) % 2 ^ 64 % 4 = 0
  omega

private theorem wpStop_w_pure {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' : BitVec 64} {rb rb' : MachineRegs}
    (hget : workerWords[i]? = some w)
    (hpc : pc = 0x1010578#64 + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) :
    iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ (regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x1010578#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact workerBase_add_mul4_mod4 i
  refine (BI.sep_mono hcw .rfl).trans ?_
  exact wpStop_pure_step hal heval

private theorem wpStop_w_pure_later {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' : BitVec 64} {rb rb' : MachineRegs}
    (hget : workerWords[i]? = some w)
    (hpc : pc = 0x1010578#64 + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) :
    iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          BIBase.later iprop((£ 1 : MtIPropFor FanoutExtra) -∗ regsOwnAt tid rb' -∗
              wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x1010578#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact workerBase_add_mul4_mod4 i
  have hstep := wpOneStep_evalPureWord (Extra := FanoutExtra) (prog := Program.pureMem)
    (stop := stop) (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤) hal heval
  have h1 : iprop((codeWord (Extra := FanoutExtra) pc w ∗ regsOwnAt tid rb ∗ erasedTrace) ∗
      BIBase.later iprop((£ 1 : MtIPropFor FanoutExtra) -∗ regsOwnAt tid rb' -∗
        wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
    refine wpStop_step_run_later hstep (L := iprop((£ 1 : MtIPropFor FanoutExtra) -∗ regsOwnAt tid rb' -∗
        wpStop Program.pureMem stop tid ⊤ pc')) (R := iprop(emp))
      (by mt_start as ⟨hA, hL⟩; mt_splitl [hA]; · mt_exact hA
          mt_splitl [hL]; · mt_exact hL
          mt_frame)
      (by mt_start as ⟨hLc, ⟨hR', ⟨hCont, _⟩⟩⟩
          mt_specialize hCont with hLc hR'; mt_exact hCont)
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hCont⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply h1
  mt_splitl [hR]
  · mt_splitl []; · mt_exact hW
    mt_splitl [hR]; · mt_exact hR
    mt_exact hEr
  mt_exact hCont

private theorem evalPure_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) := by
  have hd : Arm64.decode 0xd503201f#32 = some .nop := by decide
  exact evalPureWord?_of_dec hd rfl (AtomSep.evalPureInstr?_nop pc rb)

private theorem wpStop_w_nop_adr {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc1 pc' target imm : BitVec 64} {rd : Reg} {rb : MachineRegs}
    (hget0 : workerWords[i]? = some 0xd503201f#32)
    (hget1 : workerWords[i + 1]? = some w)
    (hpc : pc = 0x1010578#64 + BitVec.ofNat 64 (4 * i))
    (hpc1 : pc1 = 0x1010578#64 + BitVec.ofNat 64 (4 * (i + 1)))
    (hstep0 : pc + 4#64 = pc1)
    (hdec : Arm64.decode w = some (.adr false rd imm))
    (htarg : imm = target - pc1)
    (hpc' : pc1 + 4#64 = pc') :
    iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 rd target) -∗ wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hCont⟩⟩⟩
  mt_apply (wpStop_w_pure hget0 hpc (by rw [evalPure_nop pc rb, hstep0]))
  mt_splitl []; · mt_exact hC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  have hev1 : evalPureWord? pc1 w rb = some (pc', rb.writeReg64 rd target) := by
    rw [htarg] at hdec
    exact evalPureWord?_of_dec hdec rfl (by rw [AtomSep.evalPureInstr?_adr, hpc'])
  mt_apply (wpStop_w_pure hget1 hpc1 hev1)
  mt_splitl []; · mt_exact hC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_exact hCont

private theorem wpStop_w_bl {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc dest retAddr imm : BitVec 64} {rb : MachineRegs}
    (hget : workerWords[i]? = some w)
    (hpc : pc = 0x1010578#64 + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.bl imm))
    (hdest : imm = dest - pc)
    (hret : pc + 4#64 = retAddr) :
    iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 .x30 retAddr) -∗ wpStop Program.pureMem stop tid ⊤ dest)) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  rw [hdest] at hdec
  have hev : evalPureWord? pc w rb = some (dest, rb.writeReg64 .x30 retAddr) :=
    evalPureWord?_of_dec hdec rfl (by rw [AtomSep.evalPureInstr?_branch_bl, hret]; rfl)
  exact wpStop_w_pure hget hpc hev

private theorem wpStop_w_ldr64_sp {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' sp1 off v : BitVec 64} {rt : Reg} {rb : MachineRegs}
    (hget : workerWords[i]? = some w)
    (hpc : pc = 0x1010578#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.ldr .W64 .W64 false rt (.Offset .sp off)))
    (hsp16 : sp1.toNat % 16 = 0) (hsp : rb.sp = sp1) :
    iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ ptsTo64 (sp1 + off) (.own 1) v ∗
          ((regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 (sp1 + off) (.own 1) v) -∗
            wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x1010578#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact workerBase_add_mul4_mod4 i
  have hstep := wpStop_ldr64_offset (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := tid) (E := ⊤) (pc := pc) (ea := sp1 + off) (off := off) (word := w) (v := v)
    (rn := .sp) (rt := rt) (dq := .own 1) (rb := rb)
    hal hdec (fun _ => by rw [hsp]; exact hsp16) (by change rb.sp + off = _; rw [hsp])
  rw [hpc'] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hM, hCont⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_intro hR hM
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_exact hM

private theorem wpStop_w_str64_sp {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' sp1 off old val : BitVec 64} {rt : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (hget : workerWords[i]? = some w)
    (hpc : pc = 0x1010578#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.str .W64 rt (.Offset .sp off)))
    (hsp16 : sp1.toNat % 16 = 0) (hsp : rb.sp = sp1) (hrt : rb.readReg64 rt = val) :
    iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 (sp1 + off) (.own 1) old ∗
          ((regsOwnAt tid rb ∗ exclMonAt tid none ∗ ptsTo64 (sp1 + off) (.own 1) val) -∗
            wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x1010578#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact workerBase_add_mul4_mod4 i
  have hstep := wpStop_str64_offset (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := tid) (E := ⊤) (pc := pc) (ea := sp1 + off) (off := off) (word := w) (old := old)
    (rn := .sp) (rt := rt) (rb := rb) (r := r)
    hal hdec (fun _ => by rw [hsp]; exact hsp16) (by change rb.sp + off = _; rw [hsp])
  rw [hpc', hrt] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hM, hCont⟩⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hM]; · mt_exact hM
  mt_intro hR hEx hM
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_exact hM

private theorem wpStop_w_ldp64_sp {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' sp1 off off2 v1 v2 : BitVec 64} {rt1 rt2 : Reg} {rb : MachineRegs}
    (hget : workerWords[i]? = some w)
    (hpc : pc = 0x1010578#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.ldp .W64 false rt1 rt2 (.Offset .sp off)))
    (hsp16 : sp1.toNat % 16 = 0) (hsp : rb.sp = sp1) (hoff2 : sp1 + off + 8#64 = sp1 + off2) :
    iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ ptsTo64 (sp1 + off) (.own 1) v1 ∗ ptsTo64 (sp1 + off2) (.own 1) v2 ∗
          ((regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
            ptsTo64 (sp1 + off) (.own 1) v1 ∗ ptsTo64 (sp1 + off2) (.own 1) v2) -∗
            wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x1010578#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact workerBase_add_mul4_mod4 i
  have hstep := wpStop_ldp64_offset (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := tid) (E := ⊤) (pc := pc) (ea := sp1 + off) (off := off) (word := w) (v1 := v1) (v2 := v2)
    (rn := .sp) (rt1 := rt1) (rt2 := rt2) (dq := .own 1) (rb := rb)
    hal hdec (fun _ => by rw [hsp]; exact hsp16) (by change rb.sp + off = _; rw [hsp])
  rw [hpc', hoff2] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM1]; · mt_exact hM1
  mt_splitl [hM2]; · mt_exact hM2
  mt_intro hR hM1 hM2
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM1]; · mt_exact hM1
  mt_exact hM2

private theorem wpStop_w_stp64_sp {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' sp1 off off2 old1 old2 val1 val2 : BitVec 64}
    {rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (hget : workerWords[i]? = some w)
    (hpc : pc = 0x1010578#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.stp .W64 rt1 rt2 (.Offset .sp off)))
    (hsp16 : sp1.toNat % 16 = 0) (hsp : rb.sp = sp1)
    (hoff2 : sp1 + off + 8#64 = sp1 + off2)
    (h1 : rb.readReg64 rt1 = val1) (h2 : rb.readReg64 rt2 = val2) :
    iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 (sp1 + off) (.own 1) old1 ∗ ptsTo64 (sp1 + off2) (.own 1) old2 ∗
          ((regsOwnAt tid rb ∗ exclMonAt tid none ∗
            ptsTo64 (sp1 + off) (.own 1) val1 ∗ ptsTo64 (sp1 + off2) (.own 1) val2) -∗
            wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x1010578#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact workerBase_add_mul4_mod4 i
  have hstep := wpStop_stp64_offset (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := tid) (E := ⊤) (pc := pc) (ea := sp1 + off) (off := off) (word := w)
    (old1 := old1) (old2 := old2) (rn := .sp) (rt1 := rt1) (rt2 := rt2) (rb := rb) (r := r)
    hal hdec (fun _ => by rw [hsp]; exact hsp16) (by change rb.sp + off = _; rw [hsp])
  rw [hpc', hoff2, h1, h2] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hM1]; · mt_exact hM1
  mt_splitl [hM2]; · mt_exact hM2
  mt_intro hR hEx hM1 hM2
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hM1]; · mt_exact hM1
  mt_exact hM2

-- Clean RegProj-based `evalPureWord?` lemmas (zero `writeGpr` unfolding)
private theorem evalPure_addImm64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn : Reg) (imm : BitVec 12) {rb : MachineRegs} {a v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .ADD rd rn imm false))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hv : a + imm.zeroExtend 64 = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, readReg_W64, hrn,
      Bool.false_eq_true, ↓reduceIte, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
      writeReg_W64, hv, hpc])

private theorem evalPure_subImm64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn : Reg) (imm : BitVec 12) {rb : MachineRegs} {a v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUB rd rn imm false))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hv : a - imm.zeroExtend 64 = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, readReg_W64, hrn,
      Bool.false_eq_true, ↓reduceIte, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
      writeReg_W64, hv, hpc])

private theorem evalPure_mov64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rm : Reg) {rb : MachineRegs} {v : BitVec 64}
    (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrm : rb.readReg64 rm = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  have hsh : Arm64.shiftVal .W64 v .LSL 0 = v := by
    simp only [Arm64.shiftVal, Arm64.shift64, Nat.zero_mod, BitVec.shiftLeft_zero]
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      readReg_W64, readReg64_xzr, hrm, hsh, BitVec.zero_or, Bool.false_eq_true, ↓reduceIte,
      AtomSep.applyOptPState, writeReg_W64, hpc])

private theorem evalPure_mov32 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rm : Reg) {rb : MachineRegs} (v32 : BitVec 32)
    (hdec : Arm64.decode w = some (.logicalShift .W32 .ORR rd .xzr rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrm : rb.readReg64 rm = v32.zeroExtend 64) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd (v32.zeroExtend 64)) := by
  have htr : (v32.zeroExtend 64).truncate 32 = v32 := by bv_omega
  have hsh : Arm64.shiftVal .W32 (v32.zeroExtend 64) .LSL 0 = v32.zeroExtend 64 := by
    simp only [Arm64.shiftVal, Arm64.shift32, Nat.zero_mod, BitVec.shiftLeft_zero, htr]
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      readReg_W32, readReg64_xzr, hrm, htr, hsh,
      show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl,
      show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl,
      BitVec.zero_or, Bool.false_eq_true, ↓reduceIte, AtomSep.applyOptPState,
      writeReg_W32, hpc])

private theorem evalPure_cbz32 {pc pc' : BitVec 64} (off : BitVec 64) {w : BitVec 32}
    (isNz : Bool) (rt : Reg) {rb : MachineRegs} (v64 : BitVec 64)
    (hdec : Arm64.decode w = some (.cbz .W32 isNz rt off))
    (hrt : rb.readReg64 rt = v64)
    (hpc : (if (if isNz then ((v64.truncate 32).zeroExtend 64 == 0#64) != true
                else (v64.truncate 32).zeroExtend 64 == 0#64) = true
            then pc + off else pc + 4#64) = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, readReg_W32, hrt]
    exact congrArg some (Prod.ext hpc rfl))

private theorem evalPure_ret {pc retPc : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.ret .x30)) (hx30 : rb.x30 = retPc) :
    evalPureWord? pc w rb = some (retPc, rb) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, readReg64_x30, hx30])

private theorem add_off_eq (sp1 a b c : BitVec 64) (h : a + b = c) : sp1 + a + b = sp1 + c := by
  rw [BitVec.add_assoc, h]

/-! ## 4. Parametric Worker Thread Verification (`worker_fn`, 31 insns at `0x1010578`) -/

section ParametricWorker

variable (rt : MiniThreadRTIface FanoutExtra fanoutAddrs)

private theorem worker_fn_epilogue
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {w : Fin 4} {sp1 retPc old20 old19 : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (hsp16 : sp1.toNat % 16 = 0) (hsp : rb.sp = sp1) :
    iprop(FanoutCtx rt γ γWg dataBytes len nchunks ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 (sp1 + 0x20#64) (.own 1) retPc ∗
          ptsTo64 (sp1 + 0x30#64) (.own 1) old20 ∗
          ptsTo64 (sp1 + 0x38#64) (.own 1) old19 ∗
          rt.WgWorkerTok γWg w.val ∗ workerPost γ nchunks w ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗
            wpStop Program.pureMem stop tid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop tid ⊤ (0x1010578#64 + 0x60#64) := by
  unfold FanoutCtx
  mt_start as ⟨⟨#hWCode, ⟨#hRT, ⟨#hJobs, ⟨#hRes, ⟨#hWg, ⟨#hAcct, #hEr⟩⟩⟩⟩⟩⟩,
               ⟨hR, ⟨hEx, ⟨hS30, ⟨hS20, ⟨hS19, ⟨hWTok, ⟨hWPost, hRet⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut workerCode_to_codeWords); mt_splitl []; · mt_exact hWCode
  mt_intro #hCode
  -- +0x60..+0x64: nop; adr x0, g_wg
  mt_apply (wpStop_w_nop_adr (i := 24) (rd := .x0) (target := 0x1020870#64)
    (pc' := 0x1010578#64 + 0x68#64) (rb := rb) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x68: bl mt_wg_done
  mt_apply (wpStop_w_bl (i := 26) (dest := 0x10102d8#64) (retAddr := 0x1010578#64 + 0x6c#64)
    (rb := rb.writeReg64 .x0 0x1020870#64) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- call mt_wg_done(&g_wg)
  mt_apply (rt.wg_done_spec (N := N_wg) (E := ⊤) (pc := 0x10102d8#64) (wg := 0x1020870#64)
    (γ := γWg) (M := 4) (i := w) (Q := workerPost γ nchunks)
    (rb := (rb.writeReg64 .x0 0x1020870#64).writeReg64 .x30 (0x1010578#64 + 0x6c#64))
    (r := r) rfl (Namespace.sub_top _) rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hWg
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hWTok]; · mt_exact hWTok
  mt_splitl [hWPost]; · mt_exact hWPost
  mt_intro %rb1 %hpcr1 hR hEx
  have hsp1 : rb1.sp = sp1 := by rw [hpcr1.2.2.2.2.2.2.2.2.2.2.2.2]; exact hsp
  -- +0x6c: ldp x20, x19, [sp, #0x30]
  mt_apply (wpStop_w_ldp64_sp (i := 27) (pc' := 0x1010578#64 + 0x70#64)
    (sp1 := sp1) (off := 0x30#64) (off2 := 0x38#64) (rt1 := .x20) (rt2 := .x19)
    (v1 := old20) (v2 := old19) rfl rfl rfl (by decide) hsp16 hsp1 (add_off_eq sp1 _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS20]; · mt_exact hS20
  mt_splitl [hS19]; · mt_exact hS19
  mt_intro ⟨hR, ⟨_, _⟩⟩
  -- +0x70: ldr x30, [sp, #0x20]
  let rb2a : MachineRegs := (rb1.writeReg64 .x20 old20).writeReg64 .x19 old19
  have hsp2a : rb2a.sp = sp1 := by reg_proj [rb2a, hsp1]
  mt_apply (wpStop_w_ldr64_sp (i := 28) (pc' := 0x1010578#64 + 0x74#64)
    (sp1 := sp1) (off := 0x20#64) (rt := .x30) (v := retPc)
    rfl rfl rfl (by decide) hsp16 hsp2a)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS30]; · mt_exact hS30
  mt_intro ⟨hR, _⟩
  -- +0x74: add sp, sp, #0x40
  let rb2 : MachineRegs := rb2a.writeReg64 .x30 retPc
  let rb3 : MachineRegs := rb2.writeReg64 .sp (sp1 + 0x40#64)
  mt_apply (wpStop_w_pure (i := 29) (pc' := 0x1010578#64 + 0x78#64) (rb := rb2) (rb' := rb3)
    rfl rfl (evalPure_addImm64 .sp 0x40#12 (by decide) rfl (by reg_proj [rb2, hsp2a]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x78: ret
  mt_apply (wpStop_w_pure (i := 30) (pc' := retPc) (rb := rb3) (rb' := rb3)
    rfl rfl (evalPure_ret (by decide) (by reg_proj [rb3, rb2])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_specialize hRet with %rb3
  mt_apply hRet
  mt_splitl [hR]; · mt_exact hR
  mt_exact hEr

private theorem worker_fn_loop
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {dqW : DFrac} {w : Fin 4} {sp1 retPc old20 old19 : BitVec 64}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (_hnchunks : nchunks ≤ 64) (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hsp16 : sp1.toNat % 16 = 0) :
    iprop(FanoutCtx rt γ γWg dataBytes len nchunks ∗
          □ (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗
            wpStop Program.pureMem stop tid ⊤ retPc)) ⊢
      iprop(∀ (rb : MachineRegs) (r : ExclRes) (m : MtMsg) (stk64 : List (BitVec 8)),
        ⌜rb.sp = sp1 ∧ rb.x19 = 0x1020848#64 ∧ rb.x20 = 0x1020820#64 ∧
         stk64.length = 64 ∧ ValidJob 0x1020874#64 len nchunks m⌝ -∗
        regsOwnAt tid rb -∗ exclMonAt tid r -∗
        ptsToBytes (sp1 - 64#64) (.own 1) stk64 -∗
        ptsToMsg (sp1 + 8#64) (.own 1) m -∗
        ptsTo64 (sp1 + 0x20#64) (.own 1) retPc -∗
        ptsTo64 (sp1 + 0x30#64) (.own 1) old20 -∗
        ptsTo64 (sp1 + 0x38#64) (.own 1) old19 -∗
        ptsToBytes 0x1020874#64 dqW dataBytes -∗
        rt.WgWorkerTok γWg w.val -∗
        ghostHalf (γ.workerGName w) 1 -∗
        setElem γ.tok m.1.toNat -∗
        wpStop Program.pureMem stop tid ⊤ (0x1010578#64 + 0x30#64)) := by
  have hCtxUnfold : FanoutCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗
            rt.RuntimeCode ∗
            rt.Chan N_jobs_mu N_jobs_seq 0x1020820#64 0x1030878#64 64 (jobsGhost γ 0x1020874#64 len nchunks) ∗
            rt.Chan N_res_mu N_res_seq 0x1020848#64 0x1030e78#64 64 (resGhost γ dataBytes len nchunks) ∗
            AcctInv N_acct γ nchunks ∗
            erasedTrace) := by
    unfold FanoutCtx
    mt_start as ⟨#a, ⟨#b, ⟨#c, ⟨#d, ⟨#u, ⟨#e, #f⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut workerCode_to_codeWords); mt_splitl []; · mt_exact a
    mt_intro #hCw
    mt_splitl []; · mt_exact hCw
    mt_splitl []; · mt_exact b
    mt_splitl []; · mt_exact c
    mt_splitl []; · mt_exact d
    mt_splitl []; · mt_exact e
    mt_exact f
  mt_start as ⟨#hCtx, #hRet⟩
  mt_apply (entails_cut hCtxUnfold); mt_splitl []; · mt_exact hCtx
  mt_intro ⟨#hCode, ⟨#hRT, ⟨#hJobs, ⟨#hRes, ⟨#hAcct, #hEr⟩⟩⟩⟩⟩
  mt_loeb as hIH
  mt_intro %rb %r %m %stk64 %hinv hR hEx hStk hMsg hS30 hS20 hS19 hData hWTok hWG hTok
  obtain ⟨hsp, hx19, hx20, hstk64, hVal⟩ := hinv
  obtain ⟨idx, hidx, hm_eq⟩ := hVal
  -- Unpack ptsToMsg (sp1 + 8) m into 3 × ptsTo64
  have hMsgEq : ptsToMsg (Extra := FanoutExtra) (sp1 + 8#64) (.own 1) m =
      iprop(ptsTo64 (sp1 + 8#64) (.own 1) m.1 ∗ ptsTo64 (sp1 + 16#64) (.own 1) m.2.1 ∗
            ptsTo64 (sp1 + 24#64) (.own 1) m.2.2) := by
    rw [ptsToMsg_def, add_off_eq sp1 8#64 8#64 16#64 rfl, add_off_eq sp1 8#64 16#64 24#64 rfl]
  mt_apply (entails_cut (A := ptsToMsg (Extra := FanoutExtra) (sp1 + 8#64) (.own 1) m)
    (B := iprop(ptsTo64 (sp1 + 8#64) (.own 1) m.1 ∗ ptsTo64 (sp1 + 16#64) (.own 1) m.2.1 ∗
                ptsTo64 (sp1 + 24#64) (.own 1) m.2.2)) (by rw [hMsgEq]))
  mt_splitl [hMsg]; · mt_exact hMsg
  mt_intro ⟨hM0, ⟨hM1, hM2⟩⟩
  -- +0x30: ldp x1, x2, [sp, #0x10]
  mt_apply (wpStop_w_ldp64_sp (i := 12) (pc' := 0x1010578#64 + 0x34#64)
    (sp1 := sp1) (off := 0x10#64) (off2 := 24#64) (rt1 := .x1) (rt2 := .x2)
    (v1 := m.2.1) (v2 := m.2.2) rfl rfl rfl (by decide) hsp16 hsp (add_off_eq sp1 _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM1]; · mt_exact hM1
  mt_splitl [hM2]; · mt_exact hM2
  mt_intro ⟨hR, ⟨hM1, hM2⟩⟩
  -- +0x34: mov w0, wzr
  let rb0 : MachineRegs := (rb.writeReg64 .x1 m.2.1).writeReg64 .x2 m.2.2
  let rb1 : MachineRegs := rb0.writeReg64 .x0 0#64
  mt_apply (wpStop_w_pure (i := 13) (pc' := 0x1010578#64 + 0x38#64) (rb := rb0) (rb' := rb1)
    rfl rfl (evalPure_mov32 .xzr 0#32 (by decide) rfl rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x38: bl mt_crc32_update
  mt_apply (wpStop_w_bl (i := 14) (dest := 0x1010268#64) (retAddr := 0x1010578#64 + 0x3c#64)
    (rb := rb1) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Focus chunk `idx` from worker's fractional `ptsToBytes 0x1020874#64 dqW dataBytes`
  have hidx_len : idx * 1024 < len := hnchunks_len idx hidx
  have hcl_eq : (chunkSlice dataBytes len idx).length = chunkLen len idx :=
    chunkSlice_length (dataBytes := dataBytes) (len := len) (i := idx) (by omega)
  have hm1_eq : m.2.1 = 0x1020874#64 + BitVec.ofNat 64 (idx * 1024) := by rw [hm_eq]
  have hm2_eq : m.2.2 = BitVec.ofNat 64 (chunkSlice dataBytes len idx).length := by
    rw [hm_eq, hcl_eq]
  mt_apply (entails_cut (ptsToBytes_focus_chunk (Extra := FanoutExtra) 0x1020874#64 dqW
    dataBytes len idx hdlen hlen_le (by omega)))
  mt_splitl [hData]; · mt_exact hData
  mt_intro ⟨hChunk, hRestoreChunk⟩
  -- Call mt_crc32_update(0, data + idx*1024, chunkLen len idx)
  mt_apply (rt.crc32_update_spec (pc := 0x1010268#64) (dq := dqW) (crc := 0#32)
    (bs := chunkSlice dataBytes len idx) (buf := 0x1020874#64 + BitVec.ofNat 64 (idx * 1024))
    (rb := rb1.writeReg64 .x30 (0x1010578#64 + 0x3c#64))
    rfl (by rw [hcl_eq]; unfold chunkLen; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)))
    rfl (by reg_proj [rb1, rb0, hm1_eq]) (by reg_proj [rb1, rb0, hm2_eq]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hChunk]; · mt_exact hChunk
  mt_intro %rb2 %hpost2 hR hChunk
  obtain ⟨hx0_2, hpcr2⟩ := hpost2
  mt_specialize hRestoreChunk with hChunk
  have hsp2 : rb2.sp = sp1 := by rw [hpcr2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hsp
  have hx19_2 : rb2.x19 = 0x1020848#64 := by rw [hpcr2.1]; exact hx19
  have hx20_2 : rb2.x20 = 0x1020820#64 := by rw [hpcr2.2.1]; exact hx20
  -- +0x3c: ldr x1, [sp, #0x8]
  mt_apply (wpStop_w_ldr64_sp (i := 15) (pc' := 0x1010578#64 + 0x40#64)
    (sp1 := sp1) (off := 8#64) (rt := .x1) (v := m.1) rfl rfl rfl (by decide) hsp16 hsp2)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM0]; · mt_exact hM0
  mt_intro ⟨hR, hM0⟩
  -- Repack ptsToMsg (sp1 + 8) m
  mt_apply (entails_cut (A := iprop(ptsTo64 (Extra := FanoutExtra) (sp1 + 8#64) (.own 1) m.1 ∗
      ptsTo64 (sp1 + 16#64) (.own 1) m.2.1 ∗ ptsTo64 (sp1 + 24#64) (.own 1) m.2.2))
    (B := ptsToMsg (sp1 + 8#64) (.own 1) m) (by rw [hMsgEq]))
  mt_splitl [hM0, hM1, hM2]
  · mt_splitl [hM0]; · mt_exact hM0
    mt_splitl [hM1]; · mt_exact hM1
    mt_exact hM2
  mt_intro hMsg
  -- +0x40: mov w2, w0
  let crcVal : BitVec 32 := crc32Update 0#32 (chunkSlice dataBytes len idx)
  let rb2' : MachineRegs := rb2.writeReg64 .x1 m.1
  let rb3 : MachineRegs := rb2'.writeReg64 .x2 (crcVal.zeroExtend 64)
  mt_apply (wpStop_w_pure (i := 16) (pc' := 0x1010578#64 + 0x44#64) (rb := rb2') (rb' := rb3)
    rfl rfl (evalPure_mov32 .x0 crcVal (by decide) rfl (by reg_proj [rb2', hx0_2, crcVal])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x44: mov x0, x19
  let rb4 : MachineRegs := rb3.writeReg64 .x0 0x1020848#64
  mt_apply (wpStop_w_pure (i := 17) (pc' := 0x1010578#64 + 0x48#64) (rb := rb3) (rb' := rb4)
    rfl rfl (evalPure_mov64 .x19 (by decide) rfl (by reg_proj [rb3, rb2', hx19_2])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x48: mov x3, xzr
  let rb5 : MachineRegs := rb4.writeReg64 .x3 0#64
  mt_apply (wpStop_w_pure (i := 18) (pc' := 0x1010578#64 + 0x4c#64) (rb := rb4) (rb' := rb5)
    rfl rfl (evalPure_mov64 .xzr (by decide) rfl rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x4c: bl mt_chan_send
  mt_apply (wpStop_w_bl (i := 19) (dest := 0x101033c#64) (retAddr := 0x1010578#64 + 0x50#64)
    (rb := rb5) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Call mt_chan_send(&g_results, idx, crcVal, 0)
  let resMsg : MtMsg := (m.1, crcVal.zeroExtend 64, 0#64)
  have hvalRes : ValidRes dataBytes len nchunks resMsg :=
    ⟨idx, hidx, by simp [resMsg, hm_eq], rfl⟩
  let rb5ret : MachineRegs := rb5.writeReg64 .x30 (0x1010578#64 + 0x50#64)
  mt_apply (rt.chan_send_spec (N_mu := N_res_mu) (N_seq := N_res_seq) (E := ⊤)
    (pc := 0x101033c#64) (ch := 0x1020848#64) (buf := 0x1030e78#64) (cap := 64)
    (msg := resMsg) (UserGhost := resGhost γ dataBytes len nchunks)
    (P_in := iprop(AcctInv N_acct γ nchunks ∗ ghostHalf (γ.workerGName w) 1 ∗ setElem γ.tok resMsg.1.toNat))
    (P_out := ghostHalf (γ.workerGName w) 0)
    (F := iprop(ptsToMsg (sp1 + 8#64) (.own 1) m ∗ ptsTo64 (sp1 + 0x20#64) (.own 1) retPc ∗
                ptsTo64 (sp1 + 0x30#64) (.own 1) old20 ∗ ptsTo64 (sp1 + 0x38#64) (.own 1) old19 ∗
                ptsToBytes 0x1020874#64 dqW dataBytes ∗ rt.WgWorkerTok γWg w.val))
    (rb := rb5ret) (r := r) (stkBs := stk64)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by reg_proj [rb5ret, rb5, rb4, rb3, rb2', hsp2]; exact hsp16)
    (by reg_proj [rb5ret, rb5, rb4]) (by reg_proj [rb5ret, rb5, rb4, rb3, rb2', resMsg])
    (by reg_proj [rb5ret, rb5, rb4, rb3, resMsg]) (by reg_proj [rb5ret, rb5, resMsg]) hstk64
    (fun q cl _ => res_send_shift (Namespace.sub_top _) w resMsg hvalRes q cl))
  rw [show rb5ret.sp = sp1 by reg_proj [rb5ret, rb5, rb4, rb3, rb2', hsp2]]
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hRes
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk]; · mt_exact hStk
  mt_splitl [hWG, hTok]
  · mt_splitl []; · mt_exact hAcct
    mt_splitl [hWG]; · mt_exact hWG
    mt_exact hTok
  mt_splitl [hMsg, hS30, hS20, hS19, hRestoreChunk, hWTok]
  · mt_splitl [hMsg]; · mt_exact hMsg
    mt_splitl [hS30]; · mt_exact hS30
    mt_splitl [hS20]; · mt_exact hS20
    mt_splitl [hS19]; · mt_exact hS19
    mt_splitl [hRestoreChunk]; · mt_exact hRestoreChunk
    mt_exact hWTok
  mt_intro %rb6 %hpcr6 %stk64' %hstk64' hR hEx hStk hWG ⟨hMsg, ⟨hS30, ⟨hS20, ⟨hS19, ⟨hData, hWTok⟩⟩⟩⟩⟩
  rw [show rb5ret.x30 = 0x1010578#64 + 0x50#64 by reg_proj [rb5ret]]
  have hsp6 : rb6.sp = sp1 := by rw [hpcr6.2.2.2.2.2.2.2.2.2.2.2.2]; exact hsp2
  have hx19_6 : rb6.x19 = 0x1020848#64 := by rw [hpcr6.1]; exact hx19_2
  have hx20_6 : rb6.x20 = 0x1020820#64 := by rw [hpcr6.2.1]; exact hx20_2
  -- +0x50: add x1, sp, #0x8
  let rb7 : MachineRegs := rb6.writeReg64 .x1 (sp1 + 8#64)
  mt_apply (wpStop_w_pure (i := 20) (pc' := 0x1010578#64 + 0x54#64) (rb := rb6) (rb' := rb7)
    rfl rfl (evalPure_addImm64 .sp 8#12 (by decide) rfl (by reg_proj [hsp6]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x54: mov x0, x20
  let rb8 : MachineRegs := rb7.writeReg64 .x0 0x1020820#64
  mt_apply (wpStop_w_pure (i := 21) (pc' := 0x1010578#64 + 0x58#64) (rb := rb7) (rb' := rb8)
    rfl rfl (evalPure_mov64 .x20 (by decide) rfl (by reg_proj [rb7, hx20_6])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x58: bl mt_chan_recv
  mt_apply (wpStop_w_bl (i := 22) (dest := 0x1010410#64) (retAddr := 0x1010578#64 + 0x5c#64)
    (rb := rb8) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Split 64B stack into 32B lo + 32B hi for mt_chan_recv
  mt_apply (entails_cut (A := ptsToBytes (Extra := FanoutExtra) (sp1 - 64#64) (.own 1) stk64')
    (B := iprop(ptsToBytes (sp1 - 64#64) (.own 1) (stk64'.take 32) ∗
                ptsToBytes (sp1 - 32#64) (.own 1) (stk64'.drop 32)))
    (by rw [ptsToBytes_split64_32 sp1 stk64' hstk64']))
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro ⟨hStkLo, hStkHi⟩
  -- Call mt_chan_recv(&g_jobs, sp1 + 8)
  let rb8ret : MachineRegs := rb8.writeReg64 .x30 (0x1010578#64 + 0x5c#64)
  mt_apply (rt.chan_recv_spec (N_mu := N_jobs_mu) (N_seq := N_jobs_seq) (E := ⊤)
    (pc := 0x1010410#64) (ch := 0x1020820#64) (buf := 0x1030878#64) (out := sp1 + 8#64) (cap := 64)
    (oldOut := m) (UserGhost := jobsGhost γ 0x1020874#64 len nchunks)
    (P_in := iprop(AcctInv N_acct γ nchunks ∗ ghostHalf (γ.workerGName w) 0))
    (Q_some := fun m' => iprop(ghostHalf (γ.workerGName w) 1 ∗ setElem γ.tok m'.1.toNat ∗
                               ⌜ValidJob 0x1020874#64 len nchunks m'⌝))
    (Q_none := workerPost γ nchunks w)
    (F := iprop(ptsToBytes (sp1 - 64#64) (.own 1) (stk64'.take 32) ∗
                ptsTo64 (sp1 + 0x20#64) (.own 1) retPc ∗
                ptsTo64 (sp1 + 0x30#64) (.own 1) old20 ∗
                ptsTo64 (sp1 + 0x38#64) (.own 1) old19 ∗
                ptsToBytes 0x1020874#64 dqW dataBytes ∗ rt.WgWorkerTok γWg w.val))
    (rb := rb8ret) (r := none) (stkBs := stk64'.drop 32)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by reg_proj [rb8ret, rb8, rb7, hsp6]; exact hsp16)
    (by reg_proj [rb8ret, rb8]) (by reg_proj [rb8ret, rb8, rb7])
    (by simp [List.length_drop, hstk64'])
    (fun m' q' cl => jobs_recv_some_shift (Namespace.sub_top _) w m' q' cl)
    (jobs_recv_closed_shift w))
  rw [show rb8ret.sp = sp1 by reg_proj [rb8ret, rb8, rb7, hsp6]]
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hJobs
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStkHi]; · mt_exact hStkHi
  mt_splitl [hMsg]; · mt_exact hMsg
  mt_splitl [hWG]
  · mt_splitl []; · mt_exact hAcct
    mt_exact hWG
  mt_splitl [hStkLo, hS30, hS20, hS19, hData, hWTok]
  · mt_splitl [hStkLo]; · mt_exact hStkLo
    mt_splitl [hS30]; · mt_exact hS30
    mt_splitl [hS20]; · mt_exact hS20
    mt_splitl [hS19]; · mt_exact hS19
    mt_splitl [hData]; · mt_exact hData
    mt_exact hWTok
  mt_intro %rb9 %hpcr9 %stk32' %hstk32' hR hEx hStkHi hResBranch ⟨hStkLo, ⟨hS30, ⟨hS20, ⟨hS19, ⟨hData, hWTok⟩⟩⟩⟩⟩
  rw [show rb8ret.x30 = 0x1010578#64 + 0x5c#64 by reg_proj [rb8ret]]
  have hsp9 : rb9.sp = sp1 := by rw [hpcr9.2.2.2.2.2.2.2.2.2.2.2.2]; exact hsp6
  have hx19_9 : rb9.x19 = 0x1020848#64 := by rw [hpcr9.1]; exact hx19_6
  have hx20_9 : rb9.x20 = 0x1020820#64 := by rw [hpcr9.2.1]; exact hx20_6
  -- +0x5c: cbnz w0, +0x30
  mt_cases hResBranch as (hSome | hNone)
  · mt_cases hSome as ⟨%hx0_1, ⟨%m', ⟨hMsg', ⟨hWG', ⟨hTok', %hVal'⟩⟩⟩⟩⟩
    mt_apply (entails_cut (A := iprop(ptsToBytes (Extra := FanoutExtra) (sp1 - 64#64) (.own 1) (stk64'.take 32) ∗
        ptsToBytes (sp1 - 32#64) (.own 1) stk32'))
      (B := ptsToBytes (sp1 - 64#64) (.own 1) (stk64'.take 32 ++ stk32'))
      (by rw [ptsToBytes_join64_32 sp1 _ _ (by simp [List.length_take, hstk64']) hstk32']))
    mt_splitl [hStkLo, hStkHi]
    · mt_splitl [hStkLo]; · mt_exact hStkLo
      mt_exact hStkHi
    mt_intro hStk64''
    mt_apply (wpStop_w_pure_later (i := 23) (pc' := 0x1010578#64 + 0x30#64) (rb := rb9) (rb' := rb9)
      rfl rfl (evalPure_cbz32 (-0x2c#64) true .x0 1#64 (by decide) (by reg_proj [hx0_1]) rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_modintro; mt_intro _ hR
    mt_apply (intro_pure_hyp (Extra := FanoutExtra)
      (⟨hsp9, hx19_9, hx20_9, by simp [List.length_append, List.length_take, hstk64', hstk32'], hVal'⟩ :
        rb9.sp = sp1 ∧ rb9.x19 = 0x1020848#64 ∧ rb9.x20 = 0x1020820#64 ∧
        (stk64'.take 32 ++ stk32').length = 64 ∧ ValidJob 0x1020874#64 len nchunks m'))
    mt_intro hP'
    mt_specialize hIH with %rb9 %none %m' %(stk64'.take 32 ++ stk32') hP' hR hEx hStk64'' hMsg' hS30 hS20 hS19 hData hWTok hWG' hTok'
    mt_frame
  · mt_cases hNone as ⟨%hx0_0, ⟨_, hWPost⟩⟩
    mt_apply (wpStop_w_pure (i := 23) (pc' := 0x1010578#64 + 0x60#64) (rb := rb9) (rb' := rb9)
      rfl rfl (evalPure_cbz32 (-0x2c#64) true .x0 0#64 (by decide) (by reg_proj [hx0_0]) rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (worker_fn_epilogue rt (γ := γ) (γWg := γWg) (dataBytes := dataBytes) (len := len)
      (nchunks := nchunks) (w := w) (sp1 := sp1) (retPc := retPc) (old20 := old20) (old19 := old19)
      (r := none) hsp16 hsp9)
    mt_splitl []; · mt_exact hCtx
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hS30]; · mt_exact hS30
    mt_splitl [hS20]; · mt_exact hS20
    mt_splitl [hS19]; · mt_exact hS19
    mt_splitl [hWTok]; · mt_exact hWTok
    mt_splitl [hWPost]; · mt_exact hWPost
    mt_exact hRet

private theorem worker_carve_frame (sp1 : BitVec 64) (frm : List (BitVec 8)) (hfrm_len : frm.length = 64) :
    ptsToBytes (Extra := FanoutExtra) sp1 (.own 1) frm ⊢
      iprop(ptsToBytes sp1 (.own 1) (frm.take 8) ∗
            ptsToBytes (sp1 + 8#64) (.own 1) ((frm.drop 8).take 24) ∗
            ptsToBytes (sp1 + 0x20#64) (.own 1) ((frm.drop 32).take 8) ∗
            ptsToBytes (sp1 + 0x28#64) (.own 1) ((frm.drop 40).take 8) ∗
            ptsToBytes (sp1 + 0x30#64) (.own 1) ((frm.drop 48).take 8) ∗
            ptsToBytes (sp1 + 0x38#64) (.own 1) (frm.drop 56)) := by
  have hdd : ∀ a b, (frm.drop a).drop b = frm.drop (a + b) := fun a b => List.drop_drop
  rw [ptsToBytes_split_at sp1 (.own 1) frm 8 (by omega) (by omega),
      ptsToBytes_split_at (sp1 + 8#64) (.own 1) (frm.drop 8) 24 (by simp [List.length_drop, hfrm_len]) (by simp [List.length_drop, hfrm_len]),
      add_off_eq sp1 8#64 24#64 0x20#64 rfl, hdd 8 24,
      ptsToBytes_split_at (sp1 + 0x20#64) (.own 1) (frm.drop 32) 8 (by simp [List.length_drop, hfrm_len]) (by simp [List.length_drop, hfrm_len]),
      add_off_eq sp1 0x20#64 8#64 0x28#64 rfl, hdd 32 8,
      ptsToBytes_split_at (sp1 + 0x28#64) (.own 1) (frm.drop 40) 8 (by simp [List.length_drop, hfrm_len]) (by simp [List.length_drop, hfrm_len]),
      add_off_eq sp1 0x28#64 8#64 0x30#64 rfl, hdd 40 8,
      ptsToBytes_split_at (sp1 + 0x30#64) (.own 1) (frm.drop 48) 8 (by simp [List.length_drop, hfrm_len]) (by simp [List.length_drop, hfrm_len]),
      add_off_eq sp1 0x30#64 8#64 0x38#64 rfl, hdd 48 8]

public theorem worker_fn_spec
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {dqW : DFrac} {w : Fin 4} {stackTop retPc : BitVec 64}
    {rb : MachineRegs} {stkBs : List (BitVec 8)}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (hnchunks : nchunks ≤ 64) (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hsp16 : stackTop.toNat % 16 = 0) (hsp : rb.sp = stackTop)
    (hx30 : rb.x30 = retPc) (hstk : stkBs.length = 8192) :
    iprop(FanoutCtx rt γ γWg dataBytes len nchunks ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗
            wpStop Program.pureMem stop tid ⊤ retPc)) ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ptsToBytes (stackTop - 8192#64) (.own 1) stkBs ∗
          ptsToBytes 0x1020874#64 dqW dataBytes ∗
          rt.WgWorkerTok γWg w.val ∗
          ghostHalf (γ.workerGName w) 0) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x1010578#64 := by
  let sp1 : BitVec 64 := stackTop - 0x40#64
  have hsp1_16 : sp1.toNat % 16 = 0 := by
    change (stackTop - 0x40#64).toNat % 16 = 0
    have hsub := BitVec.toNat_sub stackTop 0x40#64
    have h40 : (0x40#64 : BitVec 64).toNat = 64 := rfl
    rw [h40] at hsub; omega
  have hCtxU : FanoutCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x1010578#64 workerWords ∗
            rt.RuntimeCode ∗
            rt.Chan N_jobs_mu N_jobs_seq 0x1020820#64 0x1030878#64 64 (jobsGhost γ 0x1020874#64 len nchunks) ∗
            AcctInv N_acct γ nchunks ∗
            erasedTrace) := by
    unfold FanoutCtx
    mt_start as ⟨#a, ⟨#b, ⟨#c, ⟨#u1, ⟨#u2, ⟨#d, #e⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut workerCode_to_codeWords); mt_splitl []; · mt_exact a
    mt_intro #hCw
    mt_splitl []; · mt_exact hCw
    mt_splitl []; · mt_exact b
    mt_splitl []; · mt_exact c
    mt_splitl []; · mt_exact d
    mt_exact e
  mt_start as ⟨#hCtx, ⟨#hRet, ⟨hR, ⟨hEx, ⟨hStkAll, ⟨hData, ⟨hWTok, hWG⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hCtxU); mt_splitl []; · mt_exact hCtx
  mt_intro ⟨#hCode, ⟨#hRT, ⟨#hJobs, ⟨#hAcct, #hEr⟩⟩⟩⟩
  -- Carve 8192B stack into: 8064B unused + 64B callee [sp1-64..sp1) + 64B frame [sp1..stackTop)
  mt_apply (entails_cut (A := ptsToBytes (Extra := FanoutExtra) (stackTop - 8192#64) (.own 1) stkBs)
    (B := iprop(ptsToBytes (stackTop - 8192#64) (.own 1) (stkBs.take 8064) ∗
                ptsToBytes (sp1 - 64#64) (.own 1) ((stkBs.drop 8064).take 64) ∗
                ptsToBytes sp1 (.own 1) (stkBs.drop 8128)))
    (by
      rw [ptsToBytes_split_at (stackTop - 8192#64) (.own 1) stkBs 8064 (by omega) (by omega),
          show stackTop - 8192#64 + BitVec.ofNat 64 8064 = sp1 - 64#64 by dsimp only [sp1]; bv_omega,
          ptsToBytes_split_at (sp1 - 64#64) (.own 1) (stkBs.drop 8064) 64
            (by simp [List.length_drop, hstk]) (by simp [List.length_drop, hstk]),
          show sp1 - 64#64 + 64#64 = sp1 by bv_omega,
          List.drop_drop]))
  mt_splitl [hStkAll]; · mt_exact hStkAll
  mt_intro ⟨_, ⟨hStk64, hFrame⟩⟩
  let stk64 := (stkBs.drop 8064).take 64
  let frm := stkBs.drop 8128
  have hstk64_len : stk64.length = 64 := by simp [stk64, List.length_take, List.length_drop, hstk]
  have hfrm_len : frm.length = 64 := by simp [frm, List.length_drop, hstk]
  mt_apply (entails_cut (worker_carve_frame sp1 frm hfrm_len))
  mt_splitl [hFrame]; · mt_exact hFrame
  mt_intro ⟨_, ⟨hJobRaw, ⟨hS30Raw, ⟨_, ⟨hS20Raw, hS19Raw⟩⟩⟩⟩⟩
  mt_apply (entails_cut (ptsToMsg_of_ptsToBytes24 (sp1 + 8#64) ((frm.drop 8).take 24)
    (by simp [List.length_take, List.length_drop, hfrm_len])))
  mt_splitl [hJobRaw]; · mt_exact hJobRaw
  mt_intro ⟨%oldJob, hMsg⟩
  mt_apply (entails_cut (ptsToBytes8_to_ptsTo64 (sp1 + 0x20#64) ((frm.drop 32).take 8)
    (by simp [List.length_take, List.length_drop, hfrm_len])))
  mt_splitl [hS30Raw]; · mt_exact hS30Raw
  mt_intro ⟨%v30, hS30⟩
  mt_apply (entails_cut (ptsToBytes8_to_ptsTo64 (sp1 + 0x30#64) ((frm.drop 48).take 8)
    (by simp [List.length_take, List.length_drop, hfrm_len])))
  mt_splitl [hS20Raw]; · mt_exact hS20Raw
  mt_intro ⟨%v20, hS20⟩
  mt_apply (entails_cut (ptsToBytes8_to_ptsTo64 (sp1 + 0x38#64) (frm.drop 56)
    (by simp [List.length_drop, hfrm_len])))
  mt_splitl [hS19Raw]; · mt_exact hS19Raw
  mt_intro ⟨%v19, hS19⟩
  -- +0x00: sub sp, sp, #0x40
  let rb1 : MachineRegs := rb.writeReg64 .sp sp1
  mt_apply (wpStop_w_pure (i := 0) (pc' := 0x1010578#64 + 4#64) (rb := rb) (rb' := rb1)
    rfl rfl (evalPure_subImm64 .sp 0x40#12 (by decide) rfl (by reg_proj [hsp]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x04..+0x08: nop; adr x0, g_jobs
  mt_apply (wpStop_w_nop_adr (i := 1) (rd := .x0) (target := 0x1020820#64)
    (pc' := 0x1010578#64 + 0xc#64) (rb := rb1) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x0c: add x1, sp, #0x8
  let rb1' : MachineRegs := rb1.writeReg64 .x0 0x1020820#64
  let rb2 : MachineRegs := rb1'.writeReg64 .x1 (sp1 + 8#64)
  mt_apply (wpStop_w_pure (i := 3) (pc' := 0x1010578#64 + 0x10#64) (rb := rb1') (rb' := rb2)
    rfl rfl (evalPure_addImm64 .sp 8#12 (by decide) rfl (by reg_proj [rb1', rb1]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x10: str x30, [sp, #0x20]
  have hsp2 : rb2.sp = sp1 := by reg_proj [rb2, rb1', rb1]
  mt_apply (wpStop_w_str64_sp (i := 4) (pc' := 0x1010578#64 + 0x14#64)
    (sp1 := sp1) (off := 0x20#64) (rt := .x30) (old := v30) (val := retPc) (r := none)
    rfl rfl rfl (by decide) hsp1_16 hsp2 (by reg_proj [rb2, rb1', rb1, hx30]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS30]; · mt_exact hS30
  mt_intro ⟨hR, ⟨hEx, hS30⟩⟩
  -- +0x14: stp x20, x19, [sp, #0x30]
  mt_apply (wpStop_w_stp64_sp (i := 5) (pc' := 0x1010578#64 + 0x18#64)
    (sp1 := sp1) (off := 0x30#64) (off2 := 0x38#64) (rt1 := .x20) (rt2 := .x19)
    (old1 := v20) (old2 := v19) (val1 := rb.x20) (val2 := rb.x19) (r := none)
    rfl rfl rfl (by decide) hsp1_16 hsp2 (add_off_eq sp1 _ _ _ rfl)
    (by reg_proj [rb2, rb1', rb1]) (by reg_proj [rb2, rb1', rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS20]; · mt_exact hS20
  mt_splitl [hS19]; · mt_exact hS19
  mt_intro ⟨hR, ⟨hEx, ⟨hS20, hS19⟩⟩⟩
  -- +0x18: bl mt_chan_recv
  mt_apply (wpStop_w_bl (i := 6) (dest := 0x1010410#64) (retAddr := 0x1010578#64 + 0x1c#64)
    (rb := rb2) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Split 64B stack into 32B lo + 32B hi for mt_chan_recv
  mt_apply (entails_cut (A := ptsToBytes (Extra := FanoutExtra) (sp1 - 64#64) (.own 1) stk64)
    (B := iprop(ptsToBytes (sp1 - 64#64) (.own 1) (stk64.take 32) ∗
                ptsToBytes (sp1 - 32#64) (.own 1) (stk64.drop 32)))
    (by rw [ptsToBytes_split64_32 sp1 stk64 hstk64_len]))
  mt_splitl [hStk64]; · mt_exact hStk64
  mt_intro ⟨hStkLo, hStkHi⟩
  let rb2ret : MachineRegs := rb2.writeReg64 .x30 (0x1010578#64 + 0x1c#64)
  mt_apply (rt.chan_recv_spec (N_mu := N_jobs_mu) (N_seq := N_jobs_seq) (E := ⊤)
    (pc := 0x1010410#64) (ch := 0x1020820#64) (buf := 0x1030878#64) (out := sp1 + 8#64) (cap := 64)
    (oldOut := oldJob) (UserGhost := jobsGhost γ 0x1020874#64 len nchunks)
    (P_in := iprop(AcctInv N_acct γ nchunks ∗ ghostHalf (γ.workerGName w) 0))
    (Q_some := fun m' => iprop(ghostHalf (γ.workerGName w) 1 ∗ setElem γ.tok m'.1.toNat ∗
                               ⌜ValidJob 0x1020874#64 len nchunks m'⌝))
    (Q_none := workerPost γ nchunks w)
    (F := iprop(ptsToBytes (sp1 - 64#64) (.own 1) (stk64.take 32) ∗
                ptsTo64 (sp1 + 0x20#64) (.own 1) retPc ∗
                ptsTo64 (sp1 + 0x30#64) (.own 1) rb.x20 ∗
                ptsTo64 (sp1 + 0x38#64) (.own 1) rb.x19 ∗
                ptsToBytes 0x1020874#64 dqW dataBytes ∗ rt.WgWorkerTok γWg w.val))
    (rb := rb2ret) (r := none) (stkBs := stk64.drop 32)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by reg_proj [rb2ret, hsp2]; exact hsp1_16)
    (by reg_proj [rb2ret, rb2, rb1']) (by reg_proj [rb2ret, rb2])
    (by simp [List.length_drop, hstk64_len])
    (fun m' q' cl => jobs_recv_some_shift (Namespace.sub_top _) w m' q' cl)
    (jobs_recv_closed_shift w))
  rw [show rb2ret.sp = sp1 by reg_proj [rb2ret, hsp2]]
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hJobs
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStkHi]; · mt_exact hStkHi
  mt_splitl [hMsg]; · mt_exact hMsg
  mt_splitl [hWG]
  · mt_splitl []; · mt_exact hAcct
    mt_exact hWG
  mt_splitl [hStkLo, hS30, hS20, hS19, hData, hWTok]
  · mt_splitl [hStkLo]; · mt_exact hStkLo
    mt_splitl [hS30]; · mt_exact hS30
    mt_splitl [hS20]; · mt_exact hS20
    mt_splitl [hS19]; · mt_exact hS19
    mt_splitl [hData]; · mt_exact hData
    mt_exact hWTok
  mt_intro %rb3 %hpcr3 %stk32' %hstk32' hR hEx hStkHi hResBranch ⟨hStkLo, ⟨hS30, ⟨hS20, ⟨hS19, ⟨hData, hWTok⟩⟩⟩⟩⟩
  rw [show rb2ret.x30 = 0x1010578#64 + 0x1c#64 by reg_proj [rb2ret]]
  have hsp3 : rb3.sp = sp1 := by rw [hpcr3.2.2.2.2.2.2.2.2.2.2.2.2]; exact hsp2
  -- +0x1c: cbz w0, +0x60
  mt_cases hResBranch as (hSome | hNone)
  · mt_cases hSome as ⟨%hx0_1, ⟨%m', ⟨hMsg', ⟨hWG', ⟨hTok', %hVal'⟩⟩⟩⟩⟩
    mt_apply (wpStop_w_pure (i := 7) (pc' := 0x1010578#64 + 0x20#64) (rb := rb3) (rb' := rb3)
      rfl rfl (evalPure_cbz32 0x44#64 false .x0 1#64 (by decide) (by reg_proj [hx0_1]) rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x20..+0x24: nop; adr x19, g_results
    mt_apply (wpStop_w_nop_adr (i := 8) (rd := .x19) (target := 0x1020848#64)
      (pc' := 0x1010578#64 + 0x28#64) (rb := rb3) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x28..+0x2c: nop; adr x20, g_jobs
    mt_apply (wpStop_w_nop_adr (i := 10) (rd := .x20) (target := 0x1020820#64)
      (pc' := 0x1010578#64 + 0x30#64) (rb := rb3.writeReg64 .x19 0x1020848#64) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- Rejoin 64B stack
    mt_apply (entails_cut (A := iprop(ptsToBytes (Extra := FanoutExtra) (sp1 - 64#64) (.own 1) (stk64.take 32) ∗
        ptsToBytes (sp1 - 32#64) (.own 1) stk32'))
      (B := ptsToBytes (sp1 - 64#64) (.own 1) (stk64.take 32 ++ stk32'))
      (by rw [ptsToBytes_join64_32 sp1 _ _ (by simp [List.length_take, hstk64_len]) hstk32']))
    mt_splitl [hStkLo, hStkHi]
    · mt_splitl [hStkLo]; · mt_exact hStkLo
      mt_exact hStkHi
    mt_intro hStk64'
    let rb4 := (rb3.writeReg64 .x19 0x1020848#64).writeReg64 .x20 0x1020820#64
    mt_apply (entails_cut (worker_fn_loop rt (stop := stop) (tid := tid) (γ := γ) (γWg := γWg)
      (dataBytes := dataBytes) (len := len) (nchunks := nchunks) (dqW := dqW) (w := w)
      (sp1 := sp1) (retPc := retPc) (old20 := rb.x20) (old19 := rb.x19)
      hlen_le hdlen hnchunks hnchunks_len hsp1_16))
    mt_splitl []
    · mt_splitl []; · mt_exact hCtx
      mt_modintro; mt_exact hRet
    mt_intro hLoop
    mt_apply (intro_pure_hyp (Extra := FanoutExtra)
      (⟨hsp3, rfl, rfl, by simp [List.length_append, List.length_take, hstk64_len, hstk32'], hVal'⟩ :
        rb4.sp = sp1 ∧ rb4.x19 = 0x1020848#64 ∧ rb4.x20 = 0x1020820#64 ∧
        (stk64.take 32 ++ stk32').length = 64 ∧ ValidJob 0x1020874#64 len nchunks m'))
    mt_intro hP4
    mt_specialize hLoop with %rb4 %none %m' %(stk64.take 32 ++ stk32') hP4 hR hEx hStk64' hMsg' hS30 hS20 hS19 hData hWTok hWG' hTok'
    mt_exact hLoop
  · mt_cases hNone as ⟨%hx0_0, ⟨_, hWPost⟩⟩
    mt_apply (wpStop_w_pure (i := 7) (pc' := 0x1010578#64 + 0x60#64) (rb := rb3) (rb' := rb3)
      rfl rfl (evalPure_cbz32 0x44#64 false .x0 0#64 (by decide) (by reg_proj [hx0_0]) rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (worker_fn_epilogue rt (γ := γ) (γWg := γWg) (dataBytes := dataBytes) (len := len)
      (nchunks := nchunks) (w := w) (sp1 := sp1) (retPc := retPc) (old20 := rb.x20) (old19 := rb.x19)
      (r := none) hsp1_16 hsp3)
    mt_splitl []; · mt_exact hCtx
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hS30]; · mt_exact hS30
    mt_splitl [hS20]; · mt_exact hS20
    mt_splitl [hS19]; · mt_exact hS19
    mt_splitl [hWTok]; · mt_exact hWTok
    mt_splitl [hWPost]; · mt_exact hWPost
    mt_exact hRet

end ParametricWorker

end CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32
