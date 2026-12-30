/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverseHelpers

import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.BV.Decode
import ProofLib.Core.BV.FlagsCore
import ProofLib.Arm64.Process.FastElf
import CaseStudies.MiniThreadRT.Generated.PipelineReverseAtoms
import CaseStudies.MiniThreadRT.Generated.PipelineReversePlacement

/-!
# Pipeline-Reverse Worker Stage 2 Proof (`stage2_fn`)

Proves the concurrent Iris-ARM64 specification for `stage2_fn` parametrically over an abstract
`rt : MiniThreadRTIface Extra pipeAddrs` (without unfolding any runtime predicates):
pops reversed chunks from `g_ch1`, reverses each chunk back in-place via `reverse_bytes`
(`chunk.reverse.reverse = chunk`), transfers exclusive ownership into `g_ch2` (`rev = false`),
and closes `g_ch2`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse

open Arm64 Arm64.Process AtomSep.MtIris AtomSep.ObjLink
open AtomSep (MachineRegs fragCodeAt)
open Iris Iris.BI
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Proofs.Runtime

private theorem pl_addr_stage2 : pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId = addrStage2 := by decide
private theorem pl_sym_rev     : pipelineReversePl.symAddr "reverse_bytes" = addrRevBytes := by decide
private theorem pl_sym_send    : pipelineReversePl.symAddr "mt_chan_send" = addrChanSend := by decide
private theorem pl_sym_recv    : pipelineReversePl.symAddr "mt_chan_recv" = addrChanRecv := by decide
private theorem pl_sym_close   : pipelineReversePl.symAddr "mt_chan_close" = addrChanClose := by decide

private theorem codeAtomRealizesSlice_of_check {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    codeAtomRealizesSlice atom pl slice = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

private theorem stage2_slice_check :
    FastElfCore.checkSortedSubslices pipelineReverseBytes
      [(0x5e8, pipelineReverseStage2FnSlice)] = true := by
  decide +kernel

private theorem stage2_slice_eq :
    (pipelineReverseBytes.drop 0x5e8).take 136 = pipelineReverseStage2FnSlice := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound stage2_slice_check
    (off := 0x5e8) (slice := pipelineReverseStage2FnSlice) (by simp)).2
  have hlen : pipelineReverseStage2FnSlice.length = 136 := by decide
  simpa [hlen] using h

private theorem stage2_real_ok :
    codeAtomRealizesSlice PipelineReverse.stage2_fnAtom pipelineReversePl
      ((pipelineReverseBytes.drop 0x5e8).take 136) = true := by
  rw [stage2_slice_eq]
  exact codeAtomRealizesSlice_of_check pipelineReverse_stage2_fn_slice_ok

private theorem stage2_atom_id : PipelineReverse.stage2_fnAtom.id = PipelineReverse.stage2_fnAtomId := rfl

section Stage2

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra (GhostVarUR Nat)]
variable (rt : MiniThreadRTIface Extra pipeAddrs)

omit [InConstG Extra (GhostVarUR Nat)] in
private theorem cw2 {slice : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hreal : codeAtomRealizesSlice PipelineReverse.stage2_fnAtom pipelineReversePl slice = true)
    (hoff4 : off % 4 = 0)
    (hfit : off + 4 ≤ PipelineReverse.stage2_fnAtom.bytes.length)
    (hnone : relocSiteAt PipelineReverse.stage2_fnAtom.relocs off = none)
    (hw : Arm64.word32OfBytesLE PipelineReverse.stage2_fnAtom.bytes off = w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId) slice)) ⊢
      codeWord (Extra := Extra) (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + BitVec.ofNat 64 off) w := by
  rw [← stage2_atom_id]
  exact codeWord_of_atom_noReloc hreal hoff4 hfit hnone hw

private theorem stage2_epilogue {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data : List (BitVec 8)} {γs2 γr2 : Iris.GName}
    {rb : MachineRegs} {r : ExclRes} {scratch64 : List (BitVec 8)}
    {s19 s20 s21 s22 s30 : BitVec 64}
    (hreal : codeAtomRealizesSlice PipelineReverse.stage2_fnAtom pipelineReversePl
      ((pipelineReverseBytes.drop 0x5e8).take 136) = true)
    (hsp : rb.sp = addrStack2Top - 80#64) (hscr : scratch64.length = 64) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage2 ((pipelineReverseBytes.drop 0x5e8).take 136))) ∗
          rt.RuntimeCode ∗
          codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
          rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ghostHalf (Extra := Extra) γs2 (numChunks data.length) ∗
          ptsToBytes (rb.sp - 64#64) (.own 1) scratch64 ∗
          ptsTo64 (rb.sp + 32#64) (.own 1) s30 ∗
          ptsTo64 (rb.sp + 48#64) (.own 1) s22 ∗ ptsTo64 (rb.sp + 56#64) (.own 1) s21 ∗
          ptsTo64 (rb.sp + 64#64) (.own 1) s20 ∗ ptsTo64 (rb.sp + 72#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ s30)) ⊢
      wpStop Program.pureMem stop tid ⊤ (addrStage2 + 0x68#64) := by
  have hal : (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId).toNat % 4 = 0 := by rw [pl_addr_stage2]; decide
  have hsp16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; decide
  rw [← pl_addr_stage2]
  mt_start as ⟨#hAtom, ⟨#hRt, ⟨#hRev, ⟨#hCh2, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hGn, ⟨hScr, ⟨hF20, ⟨hF30, ⟨hF38, ⟨hF40, ⟨hF48, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0068..+006c: adrp+add x0, g_ch2
  mt_apply (wpStop_atom_adrpAdd_check (off := 0x68) (rd := .x0) (target := addrCh2) (rb := rb) hreal hal (by decide))
  mt_frame; mt_intro hR
  -- +0070: bl mt_chan_close
  mt_apply (wpStop_atom_call26 (off := 0x70) (sym := "mt_chan_close") (rb := rb.writeReg64 .x0 addrCh2) hreal hal (by decide) (by decide) (by decide) (by decide) (by decide))
  mt_frame; mt_intro hR
  rw [pl_sym_close]
  -- Split scratch64 into [sp-64..sp-32) + [sp-32..sp) for mt_chan_close
  have hsp32 : ptsToBytes (Extra := Extra) (rb.sp - 64#64) (.own 1) scratch64 ⊢
      iprop(ptsToBytes (rb.sp - 64#64) (.own 1) (scratch64.take 32) ∗
            ptsToBytes (rb.sp - 32#64) (.own 1) (scratch64.drop 32)) := by
    rw [ptsToBytes_split_prefix _ _ scratch64 32 (by omega) (by omega),
        show rb.sp - 64#64 + 32#64 = rb.sp - 32#64 by bv_omega]
  mt_apply (entails_cut_pipe hsp32); mt_splitl [hScr]; · mt_exact hScr
  mt_intro ⟨hScrLo, hScrHi⟩
  let rbCl := { (rb.writeReg64 .x0 addrCh2) with x30 := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x74#64 }
  have hsp_cl : rbCl.sp = rb.sp := rfl
  mt_apply (rt.chan_close_spec (stop := stop) (tid := tid)
    (N_mu := nCh2Mu) (N_seq := nCh2Seq) (E := ⊤)
    (pc := addrChanClose) (ch := addrCh2) (buf := addrCh2Buf) (cap := 4)
    (UserGhost := pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2)
    (P_in := ghostHalf (Extra := Extra) γs2 (numChunks data.length))
    (P_out := iprop(emp))
    (F := iprop(ptsTo64 (rb.sp + 32#64) (.own 1) s30 ∗
                ptsTo64 (rb.sp + 48#64) (.own 1) s22 ∗ ptsTo64 (rb.sp + 56#64) (.own 1) s21 ∗
                ptsTo64 (rb.sp + 64#64) (.own 1) s20 ∗ ptsTo64 (rb.sp + 72#64) (.own 1) s19 ∗
                (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ s30)))
    (stkBs := scratch64.drop 32) (rb := rbCl) (r := r)
    rfl (Namespace.sub_top _) (Namespace.sub_top _) (by rw [hsp_cl]; exact hsp16)
    rfl (by simp; omega)
    (fun q closed => pipeUserGhost_close_upd ⊤ addrWork data false γs2 γr2 q closed))
  mt_frame
  · mt_intro %rb1 %hp1 %_scr %_hscr hR hEx _ _ ⟨hF20, ⟨hF30, ⟨hF38, ⟨hF40, ⟨hF48, hK⟩⟩⟩⟩⟩
    have hsp1 : rb1.sp = rb.sp := hp1.2.2.2.2.2.2.2.2.2.2.2.2.trans hsp_cl
    have hsp1_16 : rb1.sp.toNat % 16 = 0 := by rw [hsp1]; exact hsp16
    -- +0074: ldp x20, x19, [sp, #0x40]
    have hc74 := codeWord_of_atom_noReloc (Extra := Extra) hreal (off := 0x74) (by decide) (by decide) (by decide) (w := 0xa9444ff4#32) (by decide)
    mt_apply (entails_cut_pipe hc74); mt_splitl []; · mt_exact hAtom
    mt_intro #hW74
    have hld0 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
      (pc := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x74#64)
      (ea := rb.sp + 64#64) (off := 64#64) (word := 0xa9444ff4#32) (v1 := s20) (v2 := s19)
      (rn := .sp) (rt1 := .x20) (rt2 := .x19) (dq := .own 1) (rb := rb1)
      (by rw [pl_addr_stage2]; decide) (by decide) (fun _ => hsp1_16) (by simp [MachineRegs.readReg64, hsp1])
    rw [show rb.sp + 64#64 + 8#64 = rb.sp + 72#64 by bv_omega] at hld0
    mt_apply (wpStop_one_step_pipe hld0); mt_splitl [hR, hF40, hF48]; · mt_frame
    mt_intro ⟨hR, ⟨hF40, hF48⟩⟩
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x78#64))
    -- +0078: ldr x30, [sp, #0x20]
    have hc78 := codeWord_of_atom_noReloc (Extra := Extra) hreal (off := 0x78) (by decide) (by decide) (by decide) (w := 0xf94013fe#32) (by decide)
    mt_apply (entails_cut_pipe hc78); mt_splitl []; · mt_exact hAtom
    mt_intro #hW78
    have hld1 := wpOneStep_ldr64_off (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
      (pc := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x78#64)
      (ea := rb.sp + 32#64) (off := 32#64) (word := 0xf94013fe#32) (v := s30)
      (rn := .sp) (rt := .x30) (dq := .own 1) (rb := (rb1.writeReg64 .x20 s20).writeReg64 .x19 s19)
      (by rw [pl_addr_stage2]; decide) (by decide) (fun _ => hsp1_16) (by rw [show ((rb1.writeReg64 .x20 s20).writeReg64 .x19 s19).readReg64 .sp = rb1.sp from rfl, hsp1])
    mt_apply (wpStop_one_step_pipe hld1); mt_splitl [hR, hF20]; · mt_frame
    mt_intro ⟨hR, hF20⟩
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x7c#64))
    -- +007c: ldp x22, x21, [sp, #0x30]
    have hc7c := codeWord_of_atom_noReloc (Extra := Extra) hreal (off := 0x7c) (by decide) (by decide) (by decide) (w := 0xa94357f6#32) (by decide)
    mt_apply (entails_cut_pipe hc7c); mt_splitl []; · mt_exact hAtom
    mt_intro #hW7c
    have hld2 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
      (pc := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x7c#64)
      (ea := rb.sp + 48#64) (off := 48#64) (word := 0xa94357f6#32) (v1 := s22) (v2 := s21)
      (rn := .sp) (rt1 := .x22) (rt2 := .x21) (dq := .own 1) (rb := ((rb1.writeReg64 .x20 s20).writeReg64 .x19 s19).writeReg64 .x30 s30)
      (by rw [pl_addr_stage2]; decide) (by decide) (fun _ => hsp1_16) (by rw [show (((rb1.writeReg64 .x20 s20).writeReg64 .x19 s19).writeReg64 .x30 s30).readReg64 .sp = rb1.sp from rfl, hsp1])
    rw [show rb.sp + 48#64 + 8#64 = rb.sp + 56#64 by bv_omega] at hld2
    mt_apply (wpStop_one_step_pipe hld2); mt_splitl [hR, hF30, hF38]; · mt_frame
    mt_intro ⟨hR, ⟨hF30, hF38⟩⟩
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x80#64))
    -- +0080: add sp, sp, #0x50; +0084: ret
    have hcw80 := cw2 (Extra := Extra) hreal (off := 0x80) (by decide) (by decide) (by decide) (w := 0x910143ff#32) (by decide)
    mt_apply (entails_cut_pipe hcw80); mt_splitl []; · mt_exact hAtom
    mt_intro #hW80; mt_step using (evalPure_add_imm64 _ _ .sp .sp 0x50#12 _ (by decide))
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x84#64))
    have hcw84 := cw2 (Extra := Extra) hreal (off := 0x84) (by decide) (by decide) (by decide) (w := 0xd65f03c0#32) (by decide)
    mt_apply (entails_cut_pipe hcw84); mt_splitl []; · mt_exact hAtom
    mt_intro #hW84; mt_step using (evalPure_ret _ _ _ (by decide))
    let rbEndPre := ((((rb1.writeReg64 .x20 s20).writeReg64 .x19 s19).writeReg64 .x30 s30).writeReg64 .x22 s22).writeReg64 .x21 s21
    let rbEnd := rbEndPre.writeReg64 .sp (rbEndPre.readReg64 .sp + (0x50#12 : BitVec 12).zeroExtend 64)
    mt_apply (wpStop_pc_eq_pipe (rfl : rbEnd.x30 = s30))
    mt_specialize hK with %rbEnd
    mt_apply hK; mt_frame

private theorem stage2_loop {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data : List (BitVec 8)} {γs1 γr1 γs2 γr2 : Iris.GName}
    {s19 s20 s21 s22 s30 : BitVec 64}
    (hreal : codeAtomRealizesSlice PipelineReverse.stage2_fnAtom pipelineReversePl
      ((pipelineReverseBytes.drop 0x5e8).take 136) = true) :
    ∀ (rem : Nat) (k : Nat) (scratch64 : List (BitVec 8)) (rb : MachineRegs) (r : ExclRes),
      rem = numChunks data.length - k →
      k < numChunks data.length →
      scratch64.length = 64 →
      rb.sp = addrStack2Top - 80#64 →
      rb.x19 = addrCh2 →
      rb.x20 = addrCh1 →
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage2 ((pipelineReverseBytes.drop 0x5e8).take 136))) ∗
            rt.RuntimeCode ∗
            codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
            rt.Chan nCh1Mu nCh1Seq addrCh1 addrCh1Buf 4 (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1) ∗
            rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ghostHalf (Extra := Extra) γr1 (k + 1) ∗
            ghostHalf (Extra := Extra) γs2 k ∗
            ptsToMsg (rb.sp + 8#64) (.own 1) (chunkMsg addrWork data k) ∗
            ptsToBytes (addrWork + BitVec.ofNat 64 (k * 256)) (.own 1) (chunkAt data k).reverse ∗
            ptsToBytes (rb.sp - 64#64) (.own 1) scratch64 ∗
            ptsTo64 (rb.sp + 32#64) (.own 1) s30 ∗
            ptsTo64 (rb.sp + 48#64) (.own 1) s22 ∗ ptsTo64 (rb.sp + 56#64) (.own 1) s21 ∗
            ptsTo64 (rb.sp + 64#64) (.own 1) s20 ∗ ptsTo64 (rb.sp + 72#64) (.own 1) s19 ∗
            (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ s30)) ⊢
        wpStop Program.pureMem stop tid ⊤ (addrStage2 + 0x34#64) := by
  have hal : (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId).toNat % 4 = 0 := by rw [pl_addr_stage2]; decide
  intro rem
  induction rem with
  | zero => intro k _ _ _ hrem hk; omega
  | succ rem' ih =>
    intro k scratch64 rb r hrem hk hscr hsp hx19 hx20
    have hsp16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; decide
    have hclen_le : (chunkAt data k).length ≤ 256 := by rw [chunkAt_length]; omega
    rw [← pl_addr_stage2]
    mt_start as ⟨#hAtom, ⟨#hRt, ⟨#hCRev, ⟨#hCh1, ⟨#hCh2, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hGr1, ⟨hGs2, ⟨hMsg, ⟨hBuf, ⟨hScr, ⟨hF20, ⟨hF30, ⟨hF38, ⟨hF40, ⟨hF48, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- Unpack ptsToMsg at [sp+8..sp+32) into 3 ptsTo64s to read [sp+8] and [sp+16]
    have hmsg_unpack : ptsToMsg (Extra := Extra) (rb.sp + 8#64) (.own 1) (chunkMsg addrWork data k) ⊢
        iprop(ptsTo64 (rb.sp + 8#64) (.own 1) (addrWork + BitVec.ofNat 64 (k * 256)) ∗
              ptsTo64 (rb.sp + 16#64) (.own 1) (BitVec.ofNat 64 (chunkAt data k).length) ∗
              ptsTo64 (rb.sp + 24#64) (.own 1) 0#64) := by
      rw [ptsToMsg_def, chunkMsg,
          show rb.sp + 8#64 + 8#64 = rb.sp + 16#64 by bv_omega,
          show rb.sp + 8#64 + 16#64 = rb.sp + 24#64 by bv_omega]
    have hmsg_pack : iprop(ptsTo64 (Extra := Extra) (rb.sp + 8#64) (.own 1) (addrWork + BitVec.ofNat 64 (k * 256)) ∗
          ptsTo64 (rb.sp + 16#64) (.own 1) (BitVec.ofNat 64 (chunkAt data k).length) ∗
          ptsTo64 (rb.sp + 24#64) (.own 1) 0#64) ⊢
        ptsToMsg (rb.sp + 8#64) (.own 1) (chunkMsg addrWork data k) := by
      rw [ptsToMsg_def, chunkMsg,
          show rb.sp + 8#64 + 8#64 = rb.sp + 16#64 by bv_omega,
          show rb.sp + 8#64 + 16#64 = rb.sp + 24#64 by bv_omega]
    mt_apply (entails_cut_pipe hmsg_unpack); mt_splitl [hMsg]; · mt_exact hMsg
    mt_intro ⟨hM0, ⟨hM8, hM10⟩⟩
    -- +0034: ldp x21, x22, [sp, #0x8]
    have hc34 := codeWord_of_atom_noReloc (Extra := Extra) hreal (off := 0x34) (by decide) (by decide) (by decide) (w := 0xa940dbf5#32) (by decide)
    mt_apply (entails_cut_pipe hc34); mt_splitl []; · mt_exact hAtom
    mt_intro #hW34
    have hldm := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
      (pc := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x34#64)
      (ea := rb.sp + 8#64) (off := 8#64) (word := 0xa940dbf5#32)
      (v1 := addrWork + BitVec.ofNat 64 (k * 256)) (v2 := BitVec.ofNat 64 (chunkAt data k).length)
      (rn := .sp) (rt1 := .x21) (rt2 := .x22) (dq := .own 1) (rb := rb)
      (by rw [pl_addr_stage2]; decide) (by decide) (fun _ => hsp16) rfl
    rw [show rb.sp + 8#64 + 8#64 = rb.sp + 16#64 by bv_omega] at hldm
    mt_apply (wpStop_one_step_pipe hldm); mt_splitl [hR, hM0, hM8]; · mt_frame
    mt_intro ⟨hR, ⟨hM0, hM8⟩⟩
    mt_apply (entails_cut_pipe hmsg_pack); mt_splitl [hM0, hM8, hM10]; · mt_frame
    mt_intro hMsg
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x38#64))
    -- +0038: mov x0, x21; +003c: mov x1, x22; +0040: bl reverse_bytes
    have hcw38 := cw2 (Extra := Extra) hreal (off := 0x38) (by decide) (by decide) (by decide) (w := 0xaa1503e0#32) (by decide)
    mt_apply (entails_cut_pipe hcw38); mt_splitl []; · mt_exact hAtom
    mt_intro #hW38; mt_step using (evalPure_mov_gpr _ _ .x0 .x21 _ (by decide))
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x3c#64))
    have hcw3c := cw2 (Extra := Extra) hreal (off := 0x3c) (by decide) (by decide) (by decide) (w := 0xaa1603e1#32) (by decide)
    mt_apply (entails_cut_pipe hcw3c); mt_splitl []; · mt_exact hAtom
    mt_intro #hW3c; mt_step using (evalPure_mov_gpr _ _ .x1 .x22 _ (by decide))
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x40#64))
    let rbRevPre :=
      let r0 := (rb.writeReg64 .x21 (addrWork + BitVec.ofNat 64 (k * 256))).writeReg64 .x22 (BitVec.ofNat 64 (chunkAt data k).length)
      let r1 := r0.writeReg64 .x0 (r0.readReg64 .x21)
      r1.writeReg64 .x1 (r1.readReg64 .x22)
    mt_apply (wpStop_atom_call26 (off := 0x40) (sym := "reverse_bytes") (rb := rbRevPre) hreal hal (by decide) (by decide) (by decide) (by decide) (by decide))
    mt_frame; mt_intro hR
    rw [pl_sym_rev]
    mt_apply (reverse_bytes_spec (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (E := ⊤) (fnAddr := addrRevBytes) (p := addrWork + BitVec.ofNat 64 (k * 256))
      (bs := (chunkAt data k).reverse)
      (rb := { rbRevPre with x30 := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x44#64 })
      (r := r) (by decide) rfl
      (by rw [List.length_reverse]; rfl)
      (by simp; omega))
    mt_frame
    mt_intro %rbR %rR %hpR hR hEx hBuf
    rw [List.reverse_reverse]
    have hr_sp  : rbR.sp = addrStack2Top - 80#64 := hpR.2.2.2.2.2.2.2.2.2.2.2.2.trans hsp
    have hr_x19 : rbR.x19 = addrCh2 := hpR.1.trans hx19
    have hr_x20 : rbR.x20 = addrCh1 := hpR.2.1.trans hx20
    have hr_x21 : rbR.x21 = addrWork + BitVec.ofNat 64 (k * 256) := hpR.2.2.1
    have hr_x22 : rbR.x22 = BitVec.ofNat 64 (chunkAt data k).length := hpR.2.2.2.1
    -- +0044..+0054: mt_chan_send(&g_ch2, ptr, clen, 0)
    have hcw44 := cw2 (Extra := Extra) hreal (off := 0x44) (by decide) (by decide) (by decide) (w := 0xaa1303e0#32) (by decide)
    mt_apply (entails_cut_pipe hcw44); mt_splitl []; · mt_exact hAtom
    mt_intro #hW44; mt_step using (evalPure_mov_gpr _ _ .x0 .x19 _ (by decide))
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x48#64))
    have hcw48 := cw2 (Extra := Extra) hreal (off := 0x48) (by decide) (by decide) (by decide) (w := 0xaa1503e1#32) (by decide)
    mt_apply (entails_cut_pipe hcw48); mt_splitl []; · mt_exact hAtom
    mt_intro #hW48; mt_step using (evalPure_mov_gpr _ _ .x1 .x21 _ (by decide))
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x4c#64))
    have hcw4c := cw2 (Extra := Extra) hreal (off := 0x4c) (by decide) (by decide) (by decide) (w := 0xaa1603e2#32) (by decide)
    mt_apply (entails_cut_pipe hcw4c); mt_splitl []; · mt_exact hAtom
    mt_intro #hW4c; mt_step using (evalPure_mov_gpr _ _ .x2 .x22 _ (by decide))
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x50#64))
    have hcw50 := cw2 (Extra := Extra) hreal (off := 0x50) (by decide) (by decide) (by decide) (w := 0xaa1f03e3#32) (by decide)
    mt_apply (entails_cut_pipe hcw50); mt_splitl []; · mt_exact hAtom
    mt_intro #hW50; mt_step using (evalPure_mov_gpr _ _ .x3 .xzr _ (by decide))
    mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x54#64))
    let rbSendPre :=
      let r1 := rbR.writeReg64 .x0 (rbR.readReg64 .x19)
      let r2 := r1.writeReg64 .x1 (r1.readReg64 .x21)
      let r3 := r2.writeReg64 .x2 (r2.readReg64 .x22)
      r3.writeReg64 .x3 (r3.readReg64 .xzr)
    mt_apply (wpStop_atom_call26 (off := 0x54) (sym := "mt_chan_send") (rb := rbSendPre) hreal hal (by decide) (by decide) (by decide) (by decide) (by decide))
    mt_frame; mt_intro hR
    rw [pl_sym_send]
    let rbSend := { rbSendPre with x30 := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x58#64 }
    have hsp_send : rbSend.sp = rb.sp := by rw [show rbSend.sp = rbR.sp from rfl, hr_sp, hsp]
    have hscr_send : ptsToBytes (Extra := Extra) (rb.sp - 64#64) (.own 1) scratch64 ⊢
        ptsToBytes (rbSend.sp - 64#64) (.own 1) scratch64 := by rw [hsp_send]
    mt_apply (entails_cut_pipe hscr_send); mt_splitl [hScr]; · mt_exact hScr
    mt_intro hScr
    mt_apply (rt.chan_send_spec (stop := stop) (tid := tid)
      (N_mu := nCh2Mu) (N_seq := nCh2Seq) (E := ⊤)
      (pc := addrChanSend) (ch := addrCh2) (buf := addrCh2Buf) (cap := 4)
      (msg := chunkMsg addrWork data k)
      (UserGhost := pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2)
      (P_in := iprop(ghostHalf (Extra := Extra) γs2 k ∗
                     ptsToBytes (addrWork + BitVec.ofNat 64 (k * 256)) (.own 1) (chunkAt data k)))
      (P_out := ghostHalf (Extra := Extra) γs2 (k + 1))
      (F := iprop(ghostHalf (Extra := Extra) γr1 (k + 1) ∗
                  ptsToMsg (rb.sp + 8#64) (.own 1) (chunkMsg addrWork data k) ∗
                  ptsTo64 (rb.sp + 32#64) (.own 1) s30 ∗
                  ptsTo64 (rb.sp + 48#64) (.own 1) s22 ∗ ptsTo64 (rb.sp + 56#64) (.own 1) s21 ∗
                  ptsTo64 (rb.sp + 64#64) (.own 1) s20 ∗ ptsTo64 (rb.sp + 72#64) (.own 1) s19 ∗
                  (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ s30)))
      (stkBs := scratch64) (rb := rbSend) (r := rR)
      rfl (Namespace.sub_top _) (Namespace.sub_top _)
      (by rw [hsp_send]; exact hsp16)
      (by rw [show rbSend.x0 = rbR.x19 from rfl, hr_x19])
      (by rw [show rbSend.x1 = rbR.x21 from rfl, hr_x21]; rfl)
      (by rw [show rbSend.x2 = rbR.x22 from rfl, hr_x22]; rfl)
      (by rfl)
      hscr
      (fun q closed _ => pipeUserGhost_send_upd ⊤ addrWork data false γs2 γr2 k hk q closed))
    mt_frame
    · mt_intro %rbS %hpS %scr1 %hscr1 hR hEx hScr hGs2_next ⟨hGr1, ⟨hMsg, ⟨hF20, ⟨hF30, ⟨hF38, ⟨hF40, ⟨hF48, hK⟩⟩⟩⟩⟩⟩⟩
      rw [show rbSend.x30 = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x58#64 from rfl]
      have hs_sp  : rbS.sp = addrStack2Top - 80#64 := hpS.2.2.2.2.2.2.2.2.2.2.2.2.trans (by rw [hsp_send, hsp])
      have hs_x19 : rbS.x19 = addrCh2 := hpS.1.trans hr_x19
      have hs_x20 : rbS.x20 = addrCh1 := hpS.2.1.trans hr_x20
      -- +0058: add x1, sp, #8; +005c: mov x0, x20; +0060: bl mt_chan_recv
      have hcw58 := cw2 (Extra := Extra) hreal (off := 0x58) (by decide) (by decide) (by decide) (w := 0x910023e1#32) (by decide)
      mt_apply (entails_cut_pipe hcw58); mt_splitl []; · mt_exact hAtom
      mt_intro #hW58; mt_step using (evalPure_add_imm64 _ _ .x1 .sp 8#12 _ (by decide))
      mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x5c#64))
      have hcw5c := cw2 (Extra := Extra) hreal (off := 0x5c) (by decide) (by decide) (by decide) (w := 0xaa1403e0#32) (by decide)
      mt_apply (entails_cut_pipe hcw5c); mt_splitl []; · mt_exact hAtom
      mt_intro #hW5c; mt_step using (evalPure_mov_gpr _ _ .x0 .x20 _ (by decide))
      mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x60#64))
      let rbRecvPre :=
        let r1 := rbS.writeReg64 .x1 (rbS.readReg64 .sp + (8#12 : BitVec 12).zeroExtend 64)
        r1.writeReg64 .x0 (r1.readReg64 .x20)
      mt_apply (wpStop_atom_call26 (off := 0x60) (sym := "mt_chan_recv") (rb := rbRecvPre) hreal hal (by decide) (by decide) (by decide) (by decide) (by decide))
      mt_frame; mt_intro hR
      rw [pl_sym_recv]
      -- Split scr1 (64B) into lo32 + hi32 for mt_chan_recv
      have hsp32 : ptsToBytes (Extra := Extra) (rbSend.sp - 64#64) (.own 1) scr1 ⊢
          iprop(ptsToBytes (rb.sp - 64#64) (.own 1) (scr1.take 32) ∗
                ptsToBytes (rb.sp - 32#64) (.own 1) (scr1.drop 32)) := by
        rw [hsp_send, ptsToBytes_split_prefix _ _ scr1 32 (by omega) (by omega),
            show rb.sp - 64#64 + 32#64 = rb.sp - 32#64 by bv_omega]
      mt_apply (entails_cut_pipe hsp32); mt_splitl [hScr]; · mt_exact hScr
      mt_intro ⟨hScrLo, hScrHi⟩
      let rbRecv := { rbRecvPre with x30 := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x64#64 }
      have hsp_recv : rbRecv.sp = rb.sp := by rw [show rbRecv.sp = rbS.sp from rfl, hs_sp, hsp]
      have hscr_recv : ptsToBytes (Extra := Extra) (rb.sp - 32#64) (.own 1) (scr1.drop 32) ⊢
          ptsToBytes (rbRecv.sp - 32#64) (.own 1) (scr1.drop 32) := by rw [hsp_recv]
      mt_apply (entails_cut_pipe hscr_recv); mt_splitl [hScrHi]; · mt_exact hScrHi
      mt_intro hScrHi
      mt_apply (rt.chan_recv_spec (stop := stop) (tid := tid)
        (N_mu := nCh1Mu) (N_seq := nCh1Seq) (E := ⊤)
        (pc := addrChanRecv) (ch := addrCh1) (buf := addrCh1Buf) (out := rb.sp + 8#64) (cap := 4)
        (oldOut := chunkMsg addrWork data k)
        (UserGhost := pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1)
        (P_in := ghostHalf (Extra := Extra) γr1 (k + 1))
        (Q_some := fun m => iprop(⌜k + 1 < numChunks data.length ∧ m = chunkMsg addrWork data (k + 1)⌝ ∗
          ghostHalf (Extra := Extra) γr1 (k + 2) ∗
          ptsToBytes (addrWork + BitVec.ofNat 64 ((k + 1) * 256)) (.own 1) (chunkAt data (k + 1)).reverse))
        (Q_none := iprop(⌜k + 1 = numChunks data.length⌝))
        (F := iprop(ghostHalf (Extra := Extra) γs2 (k + 1) ∗
                    ptsToBytes (rb.sp - 64#64) (.own 1) (scr1.take 32) ∗
                    ptsTo64 (rb.sp + 32#64) (.own 1) s30 ∗
                    ptsTo64 (rb.sp + 48#64) (.own 1) s22 ∗ ptsTo64 (rb.sp + 56#64) (.own 1) s21 ∗
                    ptsTo64 (rb.sp + 64#64) (.own 1) s20 ∗ ptsTo64 (rb.sp + 72#64) (.own 1) s19 ∗
                    (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ s30)))
        (stkBs := scr1.drop 32) (rb := rbRecv) (r := none)
        rfl (Namespace.sub_top _) (Namespace.sub_top _)
        (by rw [hsp_recv]; exact hsp16)
        (by rw [show rbRecv.x0 = rbS.x20 from rfl, hs_x20])
        (by rw [show rbRecv.x1 = rbS.sp + (8#12 : BitVec 12).zeroExtend 64 from rfl, hs_sp, hsp]; rfl)
        (by simp; omega)
        (fun m q' closed => pipeUserGhost_recv_some_upd ⊤ addrWork data true γs1 γr1 (k + 1) m q' closed)
        (pipeUserGhost_recv_closed_upd ⊤ addrWork data true γs1 γr1 (k + 1)))
      mt_frame
      · mt_intro %rb2 %hp2 %scrHi' %hscrHi' hR hEx hScrHi hRes ⟨hGs2_next, ⟨hScrLo, ⟨hF20, ⟨hF30, ⟨hF38, ⟨hF40, ⟨hF48, hK⟩⟩⟩⟩⟩⟩⟩
        have h2_sp  : rb2.sp = addrStack2Top - 80#64 := hp2.2.2.2.2.2.2.2.2.2.2.2.2.trans (by rw [hsp_recv, hsp])
        have h2_x19 : rb2.x19 = addrCh2 := hp2.1.trans hs_x19
        have h2_x20 : rb2.x20 = addrCh1 := hp2.2.1.trans hs_x20
        -- Recombine 64B scratch from hScrLo + hScrHi
        have hcomb64 : iprop(ptsToBytes (Extra := Extra) (rb.sp - 64#64) (.own 1) (scr1.take 32) ∗
              ptsToBytes (rbRecv.sp - 32#64) (.own 1) scrHi') ⊢
            ptsToBytes (rb2.sp - 64#64) (.own 1) (scr1.take 32 ++ scrHi') := by
          rw [h2_sp, ← hsp, hsp_recv, ptsToBytes_append _ _ (scr1.take 32) scrHi' (by simp; omega),
              show (scr1.take 32).length = 32 by simp; omega,
              show rb.sp - 64#64 + 32#64 = rb.sp - 32#64 by bv_omega]
        mt_apply (entails_cut_pipe hcomb64); mt_splitl [hScrLo, hScrHi]; · mt_frame
        mt_intro hScr64
        rw [show rbRecv.x30 = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x64#64 from rfl]
        -- +0064: cbnz w0, +0x34
        have hcw64 := cw2 (Extra := Extra) hreal (off := 0x64) (by decide) (by decide) (by decide) (w := 0x35fffe80#32) (by decide)
        mt_apply (entails_cut_pipe hcw64); mt_splitl []; · mt_exact hAtom
        mt_intro #hW64
        mt_cases hRes as (hSome | hNone)
        · mt_cases hSome as ⟨%hx0_1, ⟨%m', ⟨hMsg', ⟨%hk1_m, ⟨hGr1_2, hBuf'⟩⟩⟩⟩⟩
          rcases hk1_m with ⟨hk1, hm'⟩
          subst hm'
          have h64_t : evalPureWord? (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x64#64) 0x35fffe80#32 rb2 =
              some (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x64#64 + (-48#64), rb2) := by
            rw [evalPure_cbnz32 _ _ .x0 (-48#64) rb2 (by decide), show rb2.readReg64 .x0 = 1#64 from hx0_1]; rfl
          mt_step using h64_t
          mt_apply (wpStop_pc_eq_pipe (by rw [pl_addr_stage2]; decide : _ = addrStage2 + 0x34#64))
          rw [pl_addr_stage2, hsp, ← h2_sp]
          mt_apply (ih (k + 1) (scr1.take 32 ++ scrHi') rb2 none (by omega) hk1 (by simp; omega) h2_sp h2_x19 h2_x20)
          mt_frame
        · mt_cases hNone as ⟨%hx0_0, ⟨_, %hk1_eq⟩⟩
          have h64_f : evalPureWord? (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x64#64) 0x35fffe80#32 rb2 =
              some (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x64#64 + 4#64, rb2) := by
            rw [evalPure_cbnz32 _ _ .x0 (-48#64) rb2 (by decide), show rb2.readReg64 .x0 = 0#64 from hx0_0]; rfl
          mt_step using h64_f
          mt_apply (wpStop_pc_eq_pipe (by rw [pl_addr_stage2]; decide : _ = addrStage2 + 0x68#64))
          rw [hk1_eq, pl_addr_stage2, hsp, ← h2_sp]
          mt_apply (stage2_epilogue rt (stop := stop) (tid := tid) (data := data) (γs2 := γs2) (γr2 := γr2)
            (rb := rb2) (r := none) (scratch64 := scr1.take 32 ++ scrHi')
            (s19 := s19) (s20 := s20) (s21 := s21) (s22 := s22) (s30 := s30)
            hreal h2_sp (by simp; omega))
          mt_frame

/-- End-to-end `MtWpUnified` specification for worker thread 2 (`stage2_fn`), parametric over `rt`. -/
public theorem stage2_fn_spec {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data stkBs : List (BitVec 8)} {γs1 γr1 γs2 γr2 : Iris.GName} {rb : MachineRegs}
    (hstk_len : stkBs.length = 144)
    (hsp : rb.sp = addrStack2Top) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage2 ((pipelineReverseBytes.drop 0x5e8).take 136))) ∗
          rt.RuntimeCode ∗
          codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
          rt.Chan nCh1Mu nCh1Seq addrCh1 addrCh1Buf 4 (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1) ∗
          rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ghostHalf (Extra := Extra) γr1 0 ∗
          ghostHalf (Extra := Extra) γs2 0 ∗
          ptsToBytes (addrStack2Top - 144#64) (.own 1) stkBs ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ addrStage2 := by
  have hreal := stage2_real_ok
  have hal : (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId).toNat % 4 = 0 := by rw [pl_addr_stage2]; decide
  have hsp80_16 : (addrStack2Top - 80#64).toNat % 16 = 0 := by decide
  mt_start as ⟨#hAtom, ⟨#hRt, ⟨#hRev, ⟨#hCh1, ⟨#hCh2, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hGr1, ⟨hGs2, ⟨hStk, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Split 144B stack: [sp-144..sp-80) = 64B scratch, [sp-80..sp-72) = 8B pad, [sp-72..sp-48) = 24B msg,
  -- [sp-48..sp-40) = x30, [sp-40..sp-32) = 8B pad, [sp-32..sp-16) = x22/x21, [sp-16..sp) = x20/x19
  have hsplit144 : ptsToBytes (Extra := Extra) (addrStack2Top - 144#64) (.own 1) stkBs ⊢
      iprop(ptsToBytes (addrStack2Top - 144#64) (.own 1) (stkBs.take 32) ∗
            ptsToBytes (addrStack2Top - 112#64) (.own 1) ((stkBs.drop 32).take 32) ∗
            ∃ (m0 : MtMsg) (f20 f30 f38 f40 f48 : BitVec 64),
              ptsToMsg (addrStack2Top - 80#64 + 8#64) (.own 1) m0 ∗
              ptsTo64 (addrStack2Top - 80#64 + 32#64) (.own 1) f20 ∗
              ptsTo64 (addrStack2Top - 80#64 + 48#64) (.own 1) f30 ∗
              ptsTo64 (addrStack2Top - 80#64 + 56#64) (.own 1) f38 ∗
              ptsTo64 (addrStack2Top - 80#64 + 64#64) (.own 1) f40 ∗
              ptsTo64 (addrStack2Top - 80#64 + 72#64) (.own 1) f48) := by
    rw [ptsToBytes_split_prefix _ _ stkBs 32 (by omega) (by omega),
        ptsToBytes_split_prefix _ _ (stkBs.drop 32) 32 (by simp; omega) (by simp; omega),
        ptsToBytes_split_prefix _ _ ((stkBs.drop 32).drop 32) 8 (by simp; omega) (by simp; omega),
        ptsToBytes_split_prefix _ _ (((stkBs.drop 32).drop 32).drop 8) 24 (by simp; omega) (by simp; omega),
        ptsToBytes_split_prefix _ _ ((((stkBs.drop 32).drop 32).drop 8).drop 24) 8 (by simp; omega) (by simp; omega),
        ptsToBytes_split_prefix _ _ (((((stkBs.drop 32).drop 32).drop 8).drop 24).drop 8) 8 (by simp; omega) (by simp; omega),
        ptsToBytes_split_prefix _ _ ((((((stkBs.drop 32).drop 32).drop 8).drop 24).drop 8).drop 8) 16 (by simp; omega) (by simp; omega)]
    simp only [List.drop_drop,
      show addrStack2Top - 144#64 + 32#64 = addrStack2Top - 112#64 by decide,
      show addrStack2Top - 112#64 + 32#64 = addrStack2Top - 80#64 by decide,
      show addrStack2Top - 80#64 + 8#64 + 24#64 = addrStack2Top - 80#64 + 32#64 by decide,
      show addrStack2Top - 80#64 + 32#64 + 8#64 = addrStack2Top - 80#64 + 40#64 by decide,
      show addrStack2Top - 80#64 + 40#64 + 8#64 = addrStack2Top - 80#64 + 48#64 by decide,
      show addrStack2Top - 80#64 + 48#64 + 16#64 = addrStack2Top - 80#64 + 64#64 by decide]
    mt_start as ⟨hLo, ⟨hHi, ⟨_, ⟨hM, ⟨hF20, ⟨_, ⟨hF30, hF40⟩⟩⟩⟩⟩⟩⟩
    mt_splitl [hLo]; · mt_exact hLo
    mt_splitl [hHi]; · mt_exact hHi
    mt_apply (entails_cut_pipe (ptsToMsg_of_ptsToBytes24 (addrStack2Top - 80#64 + 8#64) (.own 1) ((stkBs.drop 72).take 24) (by simp; omega))); mt_splitl [hM]; · mt_exact hM
    mt_intro ⟨%m0, hm0⟩
    mt_apply (entails_cut_pipe (ptsToBytes_split_8 (addrStack2Top - 80#64 + 32#64) (.own 1) ((stkBs.drop 96).take 8) (by simp; omega))); mt_splitl [hF20]; · mt_exact hF20
    mt_intro ⟨%f20, hf20⟩
    mt_apply (entails_cut_pipe (ptsToBytes_split_16 (addrStack2Top - 80#64 + 48#64) (.own 1) ((stkBs.drop 112).take 16) (by simp; omega))); mt_splitl [hF30]; · mt_exact hF30
    mt_intro ⟨%f30, ⟨%f38, ⟨hf30, hf38⟩⟩⟩
    mt_apply (entails_cut_pipe (ptsToBytes_split_16 (addrStack2Top - 80#64 + 64#64) (.own 1) (stkBs.drop 128) (by simp; omega))); mt_splitl [hF40]; · mt_exact hF40
    mt_intro ⟨%f40, ⟨%f48, ⟨hf40, hf48⟩⟩⟩
    mt_exists m0, f20, f30, f38, f40, f48
    rw [show addrStack2Top - 80#64 + 48#64 + 8#64 = addrStack2Top - 80#64 + 56#64 by decide,
        show addrStack2Top - 80#64 + 64#64 + 8#64 = addrStack2Top - 80#64 + 72#64 by decide]
    mt_frame
  mt_apply (entails_cut_pipe hsplit144); mt_splitl [hStk]; · mt_exact hStk
  mt_intro ⟨hScrLo, ⟨hScrHi, ⟨%m0, ⟨%f20, ⟨%f30, ⟨%f38, ⟨%f40, ⟨%f48, ⟨hMsg, ⟨hF20, ⟨hF30, ⟨hF38, ⟨hF40, hF48⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [← pl_addr_stage2]
  mt_apply (wpStop_pc_eq_pipe (BitVec.add_zero _).symm)
  -- +0000: sub sp, sp, #0x50
  have hcw0 := cw2 (Extra := Extra) hreal (off := 0x0) (by decide) (by decide) (by decide) (w := 0xd10143ff#32) (by decide)
  mt_apply (entails_cut_pipe hcw0); mt_splitl []; · mt_exact hAtom
  mt_intro #hW0; mt_step using (evalPure_sub_imm64 _ _ .sp .sp 0x50#12 _ (by decide))
  mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 4#64))
  -- +0004..+0008: adrp+add x0, g_ch1
  let rb0 := rb.writeReg64 .sp (rb.readReg64 .sp - (0x50#12 : BitVec 12).zeroExtend 64)
  mt_apply (wpStop_atom_adrpAdd_check (off := 0x4) (rd := .x0) (target := addrCh1) (rb := rb0) hreal hal (by decide))
  mt_frame; mt_intro hR
  mt_apply (wpStop_pc_eq_pipe (by rw [stage2_atom_id] :
    pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtom.id + BitVec.ofNat 64 (0x4 + 8) =
      pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0xc#64))
  -- +000c: add x1, sp, #8
  have hcwc := cw2 (Extra := Extra) hreal (off := 0xc) (by decide) (by decide) (by decide) (w := 0x910023e1#32) (by decide)
  mt_apply (entails_cut_pipe hcwc); mt_splitl []; · mt_exact hAtom
  mt_intro #hWc; mt_step using (evalPure_add_imm64 _ _ .x1 .sp 8#12 _ (by decide))
  mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x10#64))
  -- +0010: str x30, [sp, #0x20]; +0014: stp x22, x21, [sp, #0x30]; +0018: stp x20, x19, [sp, #0x40]
  let rbP := (rb0.writeReg64 .x0 addrCh1).writeReg64 .x1 ((rb0.writeReg64 .x0 addrCh1).readReg64 .sp + (8#12 : BitVec 12).zeroExtend 64)
  have hspP : rbP.sp = addrStack2Top - 80#64 := by
    rw [show rbP.sp = rb.sp - (0x50#12 : BitVec 12).zeroExtend 64 from rfl, hsp]; decide
  have hc10 := codeWord_of_atom_noReloc (Extra := Extra) hreal (off := 0x10) (by decide) (by decide) (by decide) (w := 0xf90013fe#32) (by decide)
  mt_apply (entails_cut_pipe hc10); mt_splitl []; · mt_exact hAtom
  mt_intro #hW10
  have hst0 := wpOneStep_str64_off (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x10#64)
    (ea := addrStack2Top - 80#64 + 32#64) (off := 32#64) (word := 0xf90013fe#32) (old := f20)
    (rn := .sp) (rt := .x30) (rb := rbP) (r := none)
    (by rw [pl_addr_stage2]; decide) (by decide) (fun _ => by rw [hspP]; exact hsp80_16)
    (by simp [MachineRegs.readReg64, hspP])
  mt_apply (wpStop_one_step_pipe hst0); mt_splitl [hR, hEx, hF20]; · mt_frame
  mt_intro ⟨hR, ⟨hEx, hF20⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x14#64))
  have hc14 := codeWord_of_atom_noReloc (Extra := Extra) hreal (off := 0x14) (by decide) (by decide) (by decide) (w := 0xa90357f6#32) (by decide)
  mt_apply (entails_cut_pipe hc14); mt_splitl []; · mt_exact hAtom
  mt_intro #hW14
  have hst1 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x14#64)
    (ea := addrStack2Top - 80#64 + 48#64) (off := 48#64) (word := 0xa90357f6#32) (old1 := f30) (old2 := f38)
    (rn := .sp) (rt1 := .x22) (rt2 := .x21) (rb := rbP) (r := none)
    (by rw [pl_addr_stage2]; decide) (by decide) (fun _ => by rw [hspP]; exact hsp80_16)
    (by simp [MachineRegs.readReg64, hspP])
  rw [show addrStack2Top - 80#64 + 48#64 + 8#64 = addrStack2Top - 80#64 + 56#64 by decide] at hst1
  mt_apply (wpStop_one_step_pipe hst1); mt_splitl [hR, hEx, hF30, hF38]; · mt_frame
  mt_intro ⟨hR, ⟨hEx, ⟨hF30, hF38⟩⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x18#64))
  have hc18 := codeWord_of_atom_noReloc (Extra := Extra) hreal (off := 0x18) (by decide) (by decide) (by decide) (w := 0xa9044ff4#32) (by decide)
  mt_apply (entails_cut_pipe hc18); mt_splitl []; · mt_exact hAtom
  mt_intro #hW18
  have hst2 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x18#64)
    (ea := addrStack2Top - 80#64 + 64#64) (off := 64#64) (word := 0xa9044ff4#32) (old1 := f40) (old2 := f48)
    (rn := .sp) (rt1 := .x20) (rt2 := .x19) (rb := rbP) (r := none)
    (by rw [pl_addr_stage2]; decide) (by decide) (fun _ => by rw [hspP]; exact hsp80_16)
    (by simp [MachineRegs.readReg64, hspP])
  rw [show addrStack2Top - 80#64 + 64#64 + 8#64 = addrStack2Top - 80#64 + 72#64 by decide] at hst2
  mt_apply (wpStop_one_step_pipe hst2); mt_splitl [hR, hEx, hF40, hF48]; · mt_frame
  mt_intro ⟨hR, ⟨hEx, ⟨hF40, hF48⟩⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x1c#64))
  -- +001c: bl mt_chan_recv(&g_ch1, sp + 8)
  mt_apply (wpStop_atom_call26 (off := 0x1c) (sym := "mt_chan_recv") (rb := rbP) hreal hal (by decide) (by decide) (by decide) (by decide) (by decide))
  mt_frame; mt_intro hR
  rw [pl_sym_recv]
  let rbR0 := { rbP with x30 := pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x20#64 }
  have hsp_r0 : rbR0.sp = addrStack2Top - 80#64 := hspP
  rw [show addrStack2Top - 112#64 = rbR0.sp - 32#64 by rw [hsp_r0]; decide]
  mt_apply (rt.chan_recv_spec (stop := stop) (tid := tid)
    (N_mu := nCh1Mu) (N_seq := nCh1Seq) (E := ⊤)
    (pc := addrChanRecv) (ch := addrCh1) (buf := addrCh1Buf) (out := addrStack2Top - 80#64 + 8#64) (cap := 4)
    (oldOut := m0)
    (UserGhost := pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1)
    (P_in := ghostHalf (Extra := Extra) γr1 0)
    (Q_some := fun m => iprop(⌜0 < numChunks data.length ∧ m = chunkMsg addrWork data 0⌝ ∗
      ghostHalf (Extra := Extra) γr1 1 ∗
      ptsToBytes (addrWork + BitVec.ofNat 64 (0 * 256)) (.own 1) (chunkAt data 0).reverse))
    (Q_none := iprop(⌜0 = numChunks data.length⌝))
    (F := iprop(ghostHalf (Extra := Extra) γs2 0 ∗
                ptsToBytes (addrStack2Top - 144#64) (.own 1) (stkBs.take 32) ∗
                ptsTo64 (addrStack2Top - 80#64 + 32#64) (.own 1) (rbP.readReg64 .x30) ∗
                ptsTo64 (addrStack2Top - 80#64 + 48#64) (.own 1) (rbP.readReg64 .x22) ∗
                ptsTo64 (addrStack2Top - 80#64 + 56#64) (.own 1) (rbP.readReg64 .x21) ∗
                ptsTo64 (addrStack2Top - 80#64 + 64#64) (.own 1) (rbP.readReg64 .x20) ∗
                ptsTo64 (addrStack2Top - 80#64 + 72#64) (.own 1) (rbP.readReg64 .x19) ∗
                (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ rb.x30)))
    (stkBs := (stkBs.drop 32).take 32) (rb := rbR0) (r := none)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by rw [hsp_r0]; exact hsp80_16)
    (by rfl)
    (by rw [show rbR0.x1 = rb.sp - (0x50#12 : BitVec 12).zeroExtend 64 + (8#12 : BitVec 12).zeroExtend 64 from rfl, hsp]; decide)
    (by simp; omega)
    (fun m q' closed => pipeUserGhost_recv_some_upd ⊤ addrWork data true γs1 γr1 0 m q' closed)
    (pipeUserGhost_recv_closed_upd ⊤ addrWork data true γs1 γr1 0))
  mt_frame
  · mt_intro %rb1 %hp1 %scrHi' %hscrHi' hR hEx hScrHi hRes ⟨hGs2, ⟨hScrLo, ⟨hF20, ⟨hF30, ⟨hF38, ⟨hF40, ⟨hF48, hK⟩⟩⟩⟩⟩⟩⟩
    have hsp1 : rb1.sp = addrStack2Top - 80#64 := hp1.2.2.2.2.2.2.2.2.2.2.2.2.trans hsp_r0
    have hcomb64 : iprop(ptsToBytes (Extra := Extra) (addrStack2Top - 144#64) (.own 1) (stkBs.take 32) ∗
          ptsToBytes (rbR0.sp - 32#64) (.own 1) scrHi') ⊢
        ptsToBytes (addrStack2Top - 80#64 - 64#64) (.own 1) (stkBs.take 32 ++ scrHi') := by
      rw [hsp_r0, show addrStack2Top - 80#64 - 64#64 = addrStack2Top - 144#64 by decide,
          ptsToBytes_append _ _ (stkBs.take 32) scrHi' (by simp; omega),
          show (stkBs.take 32).length = 32 by simp; omega,
          show addrStack2Top - 144#64 + 32#64 = addrStack2Top - 80#64 - 32#64 by decide]
    mt_apply (entails_cut_pipe hcomb64); mt_splitl [hScrLo, hScrHi]; · mt_frame
    mt_intro hScr64
    rw [show rbR0.x30 = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x20#64 from rfl]
    -- +0020: cbz w0, +0x68
    have hcw20 := cw2 (Extra := Extra) hreal (off := 0x20) (by decide) (by decide) (by decide) (w := 0x34000240#32) (by decide)
    mt_apply (entails_cut_pipe hcw20); mt_splitl []; · mt_exact hAtom
    mt_intro #hW20
    mt_cases hRes as (hSome | hNone)
    · mt_cases hSome as ⟨%hx0_1, ⟨%m', ⟨hMsg', ⟨%h0_m, ⟨hGr1_1, hBuf0⟩⟩⟩⟩⟩
      rcases h0_m with ⟨h0_lt, hm'⟩
      subst hm'
      have h20_f : evalPureWord? (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x20#64) 0x34000240#32 rb1 =
          some (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x20#64 + 4#64, rb1) := by
        rw [evalPure_cbz32 _ _ .x0 0x48#64 rb1 (by decide), show rb1.readReg64 .x0 = 1#64 from hx0_1]; rfl
      mt_step using h20_f
      mt_apply (wpStop_pc_eq_pipe (by rw [BitVec.add_assoc]; rfl : _ = pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x24#64))
      -- +0024..+0028: adrp+add x19, g_ch2; +002c..+0030: adrp+add x20, g_ch1
      mt_apply (wpStop_atom_adrpAdd_check (off := 0x24) (rd := .x19) (target := addrCh2) (rb := rb1) hreal hal (by decide))
      mt_frame; mt_intro hR
      mt_apply (wpStop_pc_eq_pipe (by rw [stage2_atom_id] :
        pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtom.id + BitVec.ofNat 64 (0x24 + 8) =
          pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x2c#64))
      mt_apply (wpStop_atom_adrpAdd_check (off := 0x2c) (rd := .x20) (target := addrCh1) (rb := rb1.writeReg64 .x19 addrCh2) hreal hal (by decide))
      mt_frame; mt_intro hR
      mt_apply (wpStop_pc_eq_pipe (by rw [stage2_atom_id, pl_addr_stage2] :
        pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtom.id + BitVec.ofNat 64 (0x2c + 8) =
          addrStage2 + 0x34#64))
      let rbL := (rb1.writeReg64 .x19 addrCh2).writeReg64 .x20 addrCh1
      have hspL : rbL.sp = addrStack2Top - 80#64 := hsp1
      rw [← hspL]
      mt_apply (stage2_loop rt (stop := stop) (tid := tid) (data := data) (γs1 := γs1) (γr1 := γr1)
        (γs2 := γs2) (γr2 := γr2)
        (s19 := rbP.readReg64 .x19) (s20 := rbP.readReg64 .x20) (s21 := rbP.readReg64 .x21)
        (s22 := rbP.readReg64 .x22) (s30 := rbP.readReg64 .x30)
        hreal (numChunks data.length) 0 (stkBs.take 32 ++ scrHi') rbL none
        (by omega) h0_lt (by simp; omega) hspL rfl rfl)
      mt_frame
    · mt_cases hNone as ⟨%hx0_0, ⟨_, %h0_eq⟩⟩
      have h20_t : evalPureWord? (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x20#64) 0x34000240#32 rb1 =
          some (pipelineReversePl.atomAddr PipelineReverse.stage2_fnAtomId + 0x20#64 + 0x48#64, rb1) := by
        rw [evalPure_cbz32 _ _ .x0 0x48#64 rb1 (by decide), show rb1.readReg64 .x0 = 0#64 from hx0_0]; rfl
      mt_step using h20_t
      mt_apply (wpStop_pc_eq_pipe (by rw [pl_addr_stage2]; decide : _ = addrStage2 + 0x68#64))
      rw [pl_addr_stage2, h0_eq, ← hsp1]
      mt_apply (stage2_epilogue rt (stop := stop) (tid := tid) (data := data) (γs2 := γs2) (γr2 := γr2)
        (rb := rb1) (r := none) (scratch64 := stkBs.take 32 ++ scrHi')
        (s19 := rbP.readReg64 .x19) (s20 := rbP.readReg64 .x20) (s21 := rbP.readReg64 .x21)
        (s22 := rbP.readReg64 .x22) (s30 := rbP.readReg64 .x30)
        hreal hsp1 (by simp; omega))
      mt_frame

end Stage2

end CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse
