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
import CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverseStage1
import CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverseStage2

/-!
# Parametric `c_main` Proof for `pipeline_reverse` (`PipelineReverseMain`)

Proves `c_main_spec` for `pipeline_reverse_c.elf` parametrically over an abstract
`rt : MiniThreadRTIface Extra pipeAddrs` (without importing `Runtime.Impl` or unfolding any
runtime predicates):
- Reads up to 64 KiB from `stdin` into `g_data`, initializes `g_ch1` and `g_ch2`, populates
  `g_ctx = { g_data, g_work, len }`, and spawns `stage1_fn` and `stage2_fn`.
- Receives every double-reversed chunk from `g_ch2`, copies it into `g_out`, verifies
  `out_len == len` and `mt_memeq(g_out, g_data, len) == 1`, and returns cleanly to `_start`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse

open Arm64 Arm64.Process
open AtomSep (MachineRegs fragCodeAt fragStdin fragSigAltStack fragSigMask)
open AtomSep.MtIris AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.PipelineReverse
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. Placement Facts & Register-Preservation Helpers -/

private abbrev pl : LinkPlacement := pipelineReversePl

private theorem pl_addr_cmain : pl.atomAddr c_mainAtomId = addrCMain := by decide
private theorem cmain_atom_id : c_mainAtom.id = c_mainAtomId := rfl
private theorem pl_addr_cmain_align : (pl.atomAddr c_mainAtom.id).toNat % 4 = 0 := by
  rw [cmain_atom_id, pl_addr_cmain]; decide

private theorem pl_sym_readStdin : pl.symAddr "mt_read_stdin_limit" = addrReadStdin := by decide
private theorem pl_sym_chanInit  : pl.symAddr "mt_chan_init" = addrChanInit := by decide
private theorem pl_sym_chanRecv  : pl.symAddr "mt_chan_recv" = addrChanRecv := by decide
private theorem pl_sym_spawn     : pl.symAddr "mt_spawn" = addrSpawn := by decide
private theorem pl_sym_memeq     : pl.symAddr "mt_memeq" = addrMemeq := by decide

private theorem codeAtomRealizesSlice_of_check {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    codeAtomRealizesSlice atom pl slice = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

private theorem cmain_slice_check :
    FastElfCore.checkSortedSubslices pipelineReverseBytes
      [(0x670, pipelineReverseCMainSlice)] = true := by
  decide +kernel

private theorem cmain_slice_eq :
    (pipelineReverseBytes.drop 0x670).take 348 = pipelineReverseCMainSlice := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound cmain_slice_check
    (off := 0x670) (slice := pipelineReverseCMainSlice) (by simp)).2
  have hlen : pipelineReverseCMainSlice.length = 348 := by decide
  simpa [hlen] using h

private theorem cmain_real_ok :
    codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true := by
  rw [cmain_slice_eq]
  exact codeAtomRealizesSlice_of_check pipelineReverse_c_main_slice_ok

private theorem mod16_sub {x c : BitVec 64} (hx : x.toNat % 16 = 0) (hc : c.toNat % 16 = 0) :
    (x - c).toNat % 16 = 0 := by bv_omega

private theorem sp_writeReg64_gpr (r : MachineRegs) {i : BitVec 5} (v : BitVec 64) :
    (r.writeReg64 (.gpr i) v).sp = r.sp := by
  rcases i with ⟨⟨n, hn⟩⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ => rfl
  | _ + 32, hn => omega

private theorem x30_writeReg64_sp (r : MachineRegs) (v : BitVec 64) :
    (r.writeReg64 .sp v).x30 = r.x30 := rfl

private theorem x30_writeReg64_x23 (r : MachineRegs) (v : BitVec 64) :
    (r.writeReg64 .x23 v).x30 = r.x30 := rfl

private theorem x30_writeReg64_x30 (r : MachineRegs) (v : BitVec 64) :
    (r.writeReg64 .x30 v).x30 = v := rfl

private theorem x19_writeReg64_ne (r : MachineRegs) {i : BitVec 5} (hi : i ≠ 19#5) (v : BitVec 64) :
    (r.writeReg64 (.gpr i) v).x19 = r.x19 := by
  rcases i with ⟨⟨n, hn⟩⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ => rfl
  | 19, _ => exact absurd rfl hi
  | _ + 32, hn => omega

private theorem x20_writeReg64_ne (r : MachineRegs) {i : BitVec 5} (hi : i ≠ 20#5) (v : BitVec 64) :
    (r.writeReg64 (.gpr i) v).x20 = r.x20 := by
  rcases i with ⟨⟨n, hn⟩⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ => rfl
  | 20, _ => exact absurd rfl hi
  | _ + 32, hn => omega

private theorem x21_writeReg64_ne (r : MachineRegs) {i : BitVec 5} (hi : i ≠ 21#5) (v : BitVec 64) :
    (r.writeReg64 (.gpr i) v).x21 = r.x21 := by
  rcases i with ⟨⟨n, hn⟩⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ => rfl
  | 21, _ => exact absurd rfl hi
  | _ + 32, hn => omega

private theorem x22_writeReg64_ne (r : MachineRegs) {i : BitVec 5} (hi : i ≠ 22#5) (v : BitVec 64) :
    (r.writeReg64 (.gpr i) v).x22 = r.x22 := by
  rcases i with ⟨⟨n, hn⟩⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ => rfl
  | 22, _ => exact absurd rfl hi
  | _ + 32, hn => omega

private theorem x23_writeReg64_ne (r : MachineRegs) {i : BitVec 5} (hi : i ≠ 23#5) (v : BitVec 64) :
    (r.writeReg64 (.gpr i) v).x23 = r.x23 := by
  rcases i with ⟨⟨n, hn⟩⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ => rfl
  | 23, _ => exact absurd rfl hi
  | _ + 32, hn => omega

private theorem x8_writeReg64_ne (r : MachineRegs) {i : BitVec 5} (hi : i ≠ 8#5) (v : BitVec 64) :
    (r.writeReg64 (.gpr i) v).x8 = r.x8 := by
  rcases i with ⟨⟨n, hn⟩⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ => rfl
  | 8, _ => exact absurd rfl hi
  | _ + 32, hn => omega

private theorem writeReg64_xzr (r : MachineRegs) (v : BitVec 64) :
    r.writeReg64 .xzr v = r := rfl

private theorem evalPure_subs_imm64 (pc : BitVec 64) (w : BitVec 32) (rd rn : Reg) (imm : BitVec 12)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.addSubImm .W64 .SUBS rd rn imm false)) :
    evalPureWord? pc w rb = some (pc + 4#64,
      { rb.writeReg64 rd (rb.readReg64 rn - imm.zeroExtend 64) with
        pstate := AtomSep.subPState (rb.readReg64 rn) (imm.zeroExtend 64) }) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry,
    MachineRegs.readReg, MachineRegs.writeReg, MachineRegs.setPState, Bool.false_eq_true]

private theorem copy_step_preserves (rb : MachineRegs) (a b c d : BitVec 64) (ps : Arm64.PState) :
    let rb1 := (rb.writeReg64 .x9 a).writeReg .W32 .x12 b
    let rb2 : MachineRegs := { rb1.writeReg64 .x11 c with pstate := ps }
    let rb3 := rb2.writeReg64 .x10 d
    PreservesCalleeRegs rb rb3 ∧ rb3.x8 = rb.x8 := by
  have h1 : PreservesCalleeRegs rb (rb.writeReg64 .x9 a) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h2 : PreservesCalleeRegs (rb.writeReg64 .x9 a) ((rb.writeReg64 .x9 a).writeReg .W32 .x12 b) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let rb1 := (rb.writeReg64 .x9 a).writeReg .W32 .x12 b
  have h3 : PreservesCalleeRegs rb1 { rb1.writeReg64 .x11 c with pstate := ps } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let rb2 : MachineRegs := { rb1.writeReg64 .x11 c with pstate := ps }
  have h4 : PreservesCalleeRegs rb2 (rb2.writeReg64 .x10 d) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx1 : (rb.writeReg64 .x9 a).x8 = rb.x8 := rfl
  have hx2 : rb1.x8 = (rb.writeReg64 .x9 a).x8 := rfl
  have hx3 : rb2.x8 = rb1.x8 := rfl
  have hx4 : (rb2.writeReg64 .x10 d).x8 = rb2.x8 := rfl
  exact ⟨((h1.trans h2).trans h3).trans h4, hx4.trans (hx3.trans (hx2.trans hx1))⟩

/-! ## 2. Parametric Stepping, Copy-Loop, & Stack-Frame Helpers -/

section MainHelpers

variable {Extra : Nat → Iris.GFunctor}

private theorem intro_pure_hyp {φ : Prop} {Q : MtIPropFor Extra} (h : φ) :
    iprop(⌜φ⌝ -∗ Q) ⊢ Q := by
  mt_start as hK
  mt_apply hK
  exact BI.pure_intro h

private theorem cmain_cw {off : Nat} {w : BitVec 32}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hoff4 : off % 4 = 0) (hfit : off + 4 ≤ c_mainAtom.bytes.length)
    (hnone : relocSiteAt c_mainAtom.relocs off = none)
    (hw : Arm64.word32OfBytesLE c_mainAtom.bytes off = w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ⊢
      codeWord (Extra := Extra) (addrCMain + BitVec.ofNat 64 off) w :=
  codeWord_of_atom_at hreal (by rw [cmain_atom_id]; exact pl_addr_cmain) hoff4 hfit hnone hw

private theorem cmain_pure {stop : MtState → List Arm64.Effect → Prop}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hoff4 : off % 4 = 0) (hfit : off + 4 ≤ c_mainAtom.bytes.length)
    (hnone : relocSiteAt c_mainAtom.relocs off = none)
    (hw : Arm64.word32OfBytesLE c_mainAtom.bytes off = w)
    (heval : evalPureWord? (addrCMain + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗
          (regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (addrCMain + BitVec.ofNat 64 off) := by
  have h := wpStop_atom_pure_word (Extra := Extra) (stop := stop) (tid := mainTid) (E := ⊤)
    (atom := c_mainAtom) (pl := pl) (slice := (pipelineReverseBytes.drop 0x670).take 348)
    (off := off) (w := w) (pc' := pc') (rb := rb) (rb' := rb')
    hreal pl_addr_cmain_align hoff4 hfit hnone hw
    (by rw [cmain_atom_id, pl_addr_cmain]; exact heval)
  rw [cmain_atom_id, pl_addr_cmain] at h
  exact h

private theorem cmain_adrp {stop : MtState → List Arm64.Effect → Prop}
    {off : Nat} {rd : Reg} {target : BitVec 64} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hcheck : (match relaxableAdrpAddAt c_mainAtom off with
      | some (rd_bv, r1) =>
        decide (Arm64.word32OfBytesLE c_mainAtom.bytes off &&& 0x9f000000#32 = 0x90000000#32) &&
        decide (Arm64.word32OfBytesLE c_mainAtom.bytes (off + 4) &&& 0xffc00000#32 = 0x91000000#32) &&
        decide (Reg.fromZRBits ((Arm64.word32OfBytesLE c_mainAtom.bytes off).extractLsb' 0 5) = rd) &&
        decide (Reg.fromSPBits ((Arm64.word32OfBytesLE c_mainAtom.bytes (off + 4)).extractLsb' 0 5) = rd) &&
        decide (Reg.fromSPBits ((Arm64.word32OfBytesLE c_mainAtom.bytes (off + 4)).extractLsb' 5 5) = rd) &&
        decide (Reg.fromZRBits ((adrTemplate rd_bv).extractLsb' 0 5) = rd) &&
        decide (adrTemplate rd_bv &&& 0x9f000000#32 = 0x10000000#32) &&
        decide (rd ≠ .xzr) && decide (rd ≠ .sp) && decide (rd ≠ .gpr 31#5) &&
        decide (pl.resolveTarget r1.target r1.addend = target)
      | none => false) = true) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗
          (regsOwnAt mainTid (rb.writeReg64 rd target) -∗
            wpStop Program.pureMem stop mainTid ⊤ (addrCMain + BitVec.ofNat 64 (off + 8)))) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (addrCMain + BitVec.ofNat 64 off) := by
  have h := wpStop_atom_adrpAdd_check (Extra := Extra) (stop := stop) (tid := mainTid) (E := ⊤)
    (atom := c_mainAtom) (pl := pl) (slice := (pipelineReverseBytes.drop 0x670).take 348)
    (off := off) (rd := rd) (target := target) (rb := rb) hreal pl_addr_cmain_align hcheck
  rw [cmain_atom_id, pl_addr_cmain] at h
  exact h

private theorem cmain_call {stop : MtState → List Arm64.Effect → Prop}
    {off : Nat} {sym : String} {targetPc : BitVec 64} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hrel : relocSiteAt c_mainAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym sym false, addend := 0 })
    (hnp : isInRelaxablePair c_mainAtom off = false)
    (hdef : pl.isUndefWeakTarget (.sym sym false) = false)
    (hven : pl.veneerAt c_mainAtom.id off = none)
    (hw : Arm64.word32OfBytesLE c_mainAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32)
    (hsym : pl.symAddr sym = targetPc) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗
          (regsOwnAt mainTid { rb with x30 := addrCMain + BitVec.ofNat 64 (off + 4) } -∗
            wpStop Program.pureMem stop mainTid ⊤ targetPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (addrCMain + BitVec.ofNat 64 off) := by
  have h := wpStop_atom_call26 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (atom := c_mainAtom) (pl := pl)
    (slice := (pipelineReverseBytes.drop 0x670).take 348)
    (off := off) (sym := sym) (rb := rb) hreal pl_addr_cmain_align hrel hnp hdef hven hw
  rw [cmain_atom_id, pl_addr_cmain, hsym] at h
  exact h

/-- Specialized 4-instruction copy loop for `c_main` (`+0xe8..+0xf4`, regs `x9/x10/x11/x12`)
    that additionally preserves `x8` (needed by `+0x100: add x21, x8, x21`). -/
private theorem cmain_copy_bytes_loop_spec {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {loopPc : BitVec 64}
    (halign : loopPc.toNat % 4 = 0)
    {src dst : BitVec 64} {dq : DFrac} {srcBs dstBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (hpos : 0 < srcBs.length) (hlen_eq : srcBs.length = dstBs.length) (hbound : srcBs.length < 2 ^ 64)
    (hsrc : rb.x9 = src) (hdst : rb.x10 = dst)
    (hcnt : rb.x11 = BitVec.ofNat 64 srcBs.length) :
    iprop(codeWord (Extra := Extra) loopPc 0x3840152c#32 ∗
          codeWord (loopPc + 4#64) 0xf100056b#32 ∗
          codeWord (loopPc + 8#64) 0x3800154c#32 ∗
          codeWord (loopPc + 12#64) 0x54ffffa1#32 ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes src dq srcBs ∗ ptsToBytes dst (.own 1) dstBs ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x8 = rb.x8⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes src dq srcBs -∗ ptsToBytes dst (.own 1) srcBs -∗
            wpStop prog stop tid E (loopPc + 16#64))) ⊢
      wpStop prog stop tid E loopPc := by
  have hal4  : (loopPc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hal8  : (loopPc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hal12 : (loopPc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc4  : loopPc + 4#64 + 4#64 = loopPc + 8#64 := by bv_omega
  have hpc8  : loopPc + 8#64 + 4#64 = loopPc + 12#64 := by bv_omega
  have hpc12 : loopPc + 12#64 + 4#64 = loopPc + 16#64 := by bv_omega
  have hback : loopPc + 12#64 + (-12#64) = loopPc := by bv_omega
  induction srcBs generalizing src dst dstBs rb r with
  | nil => simp at hpos
  | cons b bs ih =>
    cases dstBs with
    | nil => simp at hlen_eq
    | cons db dbs =>
      have hlen_tl : bs.length = dbs.length := by simpa using hlen_eq
      rw [ptsToBytes_cons src dq b bs (by simp at hbound; omega),
          ptsToBytes_cons dst (.own 1) db dbs (by rw [← hlen_tl]; simp at hbound; omega)]
      mt_start as ⟨#hW0, ⟨#hW1, ⟨#hW2, ⟨#hW3, ⟨#hEr, ⟨hR, ⟨hEx, ⟨⟨hS0, hStl⟩, ⟨⟨hD0, hDtl⟩, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
      -- 1. ldrb w12, [x9], #1
      have hld := wpOneStep_ldrb_postIdx (Extra := Extra) (prog := prog) (stop := stop)
        (W := wpStop prog stop) (tid := tid) (E := E) (pc := loopPc) (ea := src) (off := 1#64)
        (word := 0x3840152c#32) (b := b) (rn := .x9) (rt := .x12) (dq := dq) (rb := rb)
        halign (by decide) (by decide) hsrc
      mt_apply (wpStop_one_step_pipe hld)
      mt_splitl [hR, hS0]; · mt_frame
      mt_intro ⟨hR, hS0⟩
      let rb1 := (rb.writeReg64 .x9 (src + 1#64)).writeReg .W32 .x12 (b.zeroExtend 64)
      -- 2. subs x11, x11, #1
      let vCnt : BitVec 64 := BitVec.ofNat 64 (bs.length + 1)
      let vCnt' : BitVec 64 := BitVec.ofNat 64 bs.length
      have hsub_val : vCnt - (1#12 : BitVec 12).zeroExtend 64 = vCnt' := by
        dsimp only [vCnt, vCnt']; bv_omega
      let rb2 : MachineRegs := { rb1.writeReg64 .x11 vCnt' with pstate := AtomSep.subPState vCnt 1#64 }
      have heval_sub : evalPureWord? (loopPc + 4#64) 0xf100056b#32 rb1 = some (loopPc + 8#64, rb2) := by
        rw [evalPure_subs_imm64 _ _ .x11 .x11 1#12 rb1 (by decide), hpc4]
        have hr11 : rb1.readReg64 .x11 = vCnt := hcnt
        rw [hr11, hsub_val]; rfl
      mt_apply (wpStop_pure_step_pipe hal4 heval_sub)
      mt_frame
      mt_intro hR
      -- 3. strb w12, [x10], #1
      have hst := wpOneStep_strb_postIdx (Extra := Extra) (prog := prog) (stop := stop)
        (W := wpStop prog stop) (tid := tid) (E := E) (pc := loopPc + 8#64) (ea := dst) (off := 1#64)
        (word := 0x3800154c#32) (old := db) (rn := .x10) (rt := .x12) (rb := rb2) (r := r)
        hal8 (by decide) (by decide) hdst
      mt_apply (wpStop_one_step_pipe hst)
      mt_splitl [hR, hEx, hD0]; · mt_frame
      mt_intro ⟨hR, ⟨hEx, hD0⟩⟩
      rw [show (rb2.readReg64 .x12).truncate 8 = b by
        change (((b.zeroExtend 64).truncate 32).zeroExtend 64).truncate 8 = b; bv_omega]
      mt_apply (wpStop_pc_eq_pipe hpc8)
      let rb3 := rb2.writeReg64 .x10 (dst + 1#64)
      have ⟨hpcr_step, hx8_step⟩ :=
        copy_step_preserves rb (src + 1#64) (b.zeroExtend 64) vCnt' (dst + 1#64) (AtomSep.subPState vCnt 1#64)
      -- 4. b.ne -12
      cases bs with
      | nil =>
        have hne_f : Arm64.ConditionHolds .NE rb3.pstate = false := by
          change Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 1) 1#64) = false
          rw [AtomSep.conditionHolds_NE_subPState]; decide
        have heval_bne : evalPureWord? (loopPc + 12#64) 0x54ffffa1#32 rb3 = some (loopPc + 16#64, rb3) := by
          rw [evalPure_bcond _ _ .NE (-12#64) rb3 (by decide), hne_f]; simp [hpc12]
        mt_apply (wpStop_pure_step_pipe hal12 heval_bne)
        mt_frame
        mt_intro hR
        cases dbs with
        | nil =>
          have hpackD : iprop(ptsTo8 (Extra := Extra) dst (.own 1) b ∗ ptsToBytes (dst + 1#64) (.own 1) []) ⊢
              ptsToBytes dst (.own 1) [b] := by
            rw [ptsToBytes_cons dst (.own 1) b [] (by decide)]
          mt_apply (entails_cut_pipe hpackD); mt_splitl [hD0, hDtl]; · mt_frame
          mt_intro hD
          mt_apply (intro_pure_hyp (Extra := Extra) (⟨hpcr_step, hx8_step⟩ : PreservesCalleeRegs rb rb3 ∧ rb3.x8 = rb.x8))
          mt_intro hP
          mt_apply (entails_cut_pipe (BIBase.Entails.rfl (P := iprop(ptsTo8 (Extra := Extra) src dq b ∗ ptsToBytes (src + 1#64) dq []))))
          mt_splitl [hS0, hStl]; · mt_frame
          mt_intro hS
          mt_specialize hK with %rb3 hP hR hEx hS hD; mt_exact hK
        | cons _ _ => simp at hlen_tl
      | cons b2 bs2 =>
        have hb2 : (b2 :: bs2).length + 1 ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hbound ⊢; omega
        have hb2_lt : (b2 :: bs2).length < 2 ^ 64 := by
          simp only [List.length_cons] at hbound ⊢; omega
        have hne_t : Arm64.ConditionHolds .NE rb3.pstate = true := by
          change Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (bs2.length + 2)) 1#64) = true
          rw [AtomSep.conditionHolds_NE_subPState]
          simp only [bne_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbound; omega)] at this
          simp at this
        have heval_bne : evalPureWord? (loopPc + 12#64) 0x54ffffa1#32 rb3 = some (loopPc, rb3) := by
          rw [evalPure_bcond _ _ .NE (-12#64) rb3 (by decide), hne_t]
          simp only [↓reduceIte, hback]
        mt_apply (wpStop_pure_step_pipe hal12 heval_bne)
        mt_frame
        mt_intro hR
        mt_apply (ih (dstBs := dbs) (src := src + 1#64) (dst := dst + 1#64) (rb := rb3) (r := none)
          (by simp) hlen_tl hb2_lt rfl rfl rfl)
        mt_splitl []; · mt_exact hW0
        mt_splitl []; · mt_exact hW1
        mt_splitl []; · mt_exact hW2
        mt_splitl []; · mt_exact hW3
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hStl]; · mt_exact hStl
        mt_splitl [hDtl]; · mt_exact hDtl
        mt_intro %rb' %hp' hR' hEx' hStl' hDtl'
        have hpackD : iprop(ptsTo8 (Extra := Extra) dst (.own 1) b ∗ ptsToBytes (dst + 1#64) (.own 1) (b2 :: bs2)) ⊢
            ptsToBytes dst (.own 1) (b :: b2 :: bs2) := by
          rw [ptsToBytes_cons dst (.own 1) b (b2 :: bs2) hb2]
        mt_apply (entails_cut_pipe hpackD); mt_splitl [hD0, hDtl']; · mt_frame
        mt_intro hD
        mt_apply (intro_pure_hyp (Extra := Extra)
          (⟨hpcr_step.trans hp'.1, hp'.2.trans hx8_step⟩ : PreservesCalleeRegs rb rb' ∧ rb'.x8 = rb.x8))
        mt_intro hP
        mt_apply (entails_cut_pipe (BIBase.Entails.rfl (P := iprop(ptsTo8 (Extra := Extra) src dq b ∗ ptsToBytes (src + 1#64) dq (b2 :: bs2)))))
        mt_splitl [hS0, hStl']; · mt_frame
        mt_intro hS
        mt_specialize hK with %rb' hP hR' hEx' hS hD; mt_exact hK

private theorem ptsToBytes_split_frame80 {sp : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length = 80) :
    ptsToBytes (Extra := Extra) sp (.own 1) bs ⊢
      iprop(∃ (m0 : MtMsg) (v4 v5 v6 v7 v8 v9 : BitVec 64),
        ptsToMsg (sp + 8#64) (.own 1) m0 ∗
        ptsTo64 (sp + 0x20#64) (.own 1) v4 ∗ ptsTo64 (sp + 0x28#64) (.own 1) v5 ∗
        ptsTo64 (sp + 0x30#64) (.own 1) v6 ∗ ptsTo64 (sp + 0x38#64) (.own 1) v7 ∗
        ptsTo64 (sp + 0x40#64) (.own 1) v8 ∗ ptsTo64 (sp + 0x48#64) (.own 1) v9) := by
  rw [ptsToBytes_split_prefix sp (.own 1) bs 8 (by omega) (by omega),
      ptsToBytes_split_prefix (sp + 8#64) (.own 1) (bs.drop 8) 24 (by simp [hlen]) (by simp [hlen]),
      ptsToBytes_split_prefix (sp + 8#64 + 24#64) (.own 1) ((bs.drop 8).drop 24) 16 (by simp [hlen]) (by simp [hlen]),
      ptsToBytes_split_prefix (sp + 8#64 + 24#64 + 16#64) (.own 1) (((bs.drop 8).drop 24).drop 16) 16 (by simp [hlen]) (by simp [hlen])]
  simp only [List.drop_drop,
    show sp + 8#64 + 24#64 = sp + 0x20#64 by bv_omega,
    show sp + 0x20#64 + 16#64 = sp + 0x30#64 by bv_omega,
    show sp + 0x30#64 + 16#64 = sp + 0x40#64 by bv_omega]
  mt_start as ⟨_, ⟨hM, ⟨hA, ⟨hB, hC⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_24 (Extra := Extra) (sp + 8#64) (.own 1) ((bs.drop 8).take 24) (by simp [hlen])))
  mt_splitl [hM]; · mt_exact hM
  mt_intro ⟨%m0, ⟨%m1, ⟨%m2, ⟨hm0, ⟨hm1, hm2⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 (Extra := Extra) (sp + 0x20#64) (.own 1) ((bs.drop 32).take 16) (by simp [hlen])))
  mt_splitl [hA]; · mt_exact hA
  mt_intro ⟨%v4, ⟨%v5, ⟨hv4, hv5⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 (Extra := Extra) (sp + 0x30#64) (.own 1) ((bs.drop 48).take 16) (by simp [hlen])))
  mt_splitl [hB]; · mt_exact hB
  mt_intro ⟨%v6, ⟨%v7, ⟨hv6, hv7⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 (Extra := Extra) (sp + 0x40#64) (.own 1) (bs.drop 64) (by simp [hlen])))
  mt_splitl [hC]; · mt_exact hC
  mt_intro ⟨%v8, ⟨%v9, ⟨hv8, hv9⟩⟩⟩
  mt_exists (m0, m1, m2), v4, v5, v6, v7, v8, v9
  rw [ptsToMsg_def,
      show sp + 0x20#64 + 8#64 = sp + 0x28#64 by bv_omega,
      show sp + 0x30#64 + 8#64 = sp + 0x38#64 by bv_omega,
      show sp + 0x40#64 + 8#64 = sp + 0x48#64 by bv_omega]
  mt_frame

private theorem pipeUserGhost_alloc_fupd [InConstG Extra (GhostVarUR Nat)]
    (E : CoPset) (workAddr : BitVec 64) (data : List (BitVec 8)) (rev : Bool) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      Iris.fupd E E iprop(∃ γs γr : Iris.GName,
        pipeUserGhost (Extra := Extra) workAddr data rev γs γr [] false ∗
        ghostHalf (Extra := Extra) γs 0 ∗ ghostHalf (Extra := Extra) γr 0) := by
  mt_start as _
  mt_apply (entails_cut_pipe (ghostHalf_alloc_fupd (Extra := Extra) E (0 : Nat)))
  mt_splitl []; · mt_frame
  mt_intro hS; mt_mod hS as hS'; mt_cases hS' as ⟨%γs, ⟨hS1, hS2⟩⟩
  mt_apply (entails_cut_pipe (ghostHalf_alloc_fupd (Extra := Extra) E (0 : Nat)))
  mt_splitl []; · mt_frame
  mt_intro hR; mt_mod hR as hR'; mt_cases hR' as ⟨%γr, ⟨hR1, hR2⟩⟩
  mt_modintro
  mt_exists γs, γr
  mt_splitl [hS1, hR1]
  · mt_apply (pipeUserGhost_init (Extra := Extra) workAddr data rev γs γr); mt_frame
  · mt_frame

private theorem ptsToBytes_split_mid {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    {off n : Nat} (hle : off + n ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs =
      iprop(ptsToBytes addr dq (bs.take off) ∗
            ptsToBytes (addr + BitVec.ofNat 64 off) dq ((bs.drop off).take n) ∗
            ptsToBytes (addr + BitVec.ofNat 64 (off + n)) dq (bs.drop (off + n))) := by
  have h1 := ptsToBytes_split_prefix (Extra := Extra) addr dq bs off (by omega) h64
  have h2 := ptsToBytes_split_prefix (Extra := Extra) (addr + BitVec.ofNat 64 off) dq (bs.drop off) n (by simp; omega) (by simp; omega)
  rw [h1, h2, List.drop_drop,
      show addr + BitVec.ofNat 64 off + BitVec.ofNat 64 n = addr + BitVec.ofNat 64 (off + n) by bv_omega]

end MainHelpers

section MainProof

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra (GhostVarUR Nat)]
variable (rt : MiniThreadRTIface Extra pipeAddrs)

/-! ## 3. `c_main` Epilogue (`+0x10c..+0x140`) -/

omit [InConstG Extra (GhostVarUR Nat)] in
private theorem c_main_epilogue {stop : MtState → List Arm64.Effect → Prop}
    {sp0 retAddr s20 s19 s22 s21 s23 : BitVec 64}
    {data outTail : List (BitVec 8)} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hsp0_16 : sp0.toNat % 16 = 0) (hlen_le : data.length ≤ 65536)
    (hout_len : outTail.length = 65536 - data.length)
    (hsp : rb.sp = sp0 - 0x50#64)
    (hx19 : rb.x19 = BitVec.ofNat 64 data.length)
    (hx21 : rb.x21 = BitVec.ofNat 64 data.length) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
          rt.RuntimeCode ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗
          ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
          ptsToBytes addrOut (.own 1) (data ++ outTail) ∗
          ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr ∗
          ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0x10c#64) := by
  let sp1 := sp0 - 0x50#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp0_16 (by decide)
  mt_start as ⟨#hMain, ⟨#hRt, ⟨#hEr, ⟨hR, ⟨hData, ⟨hOut, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0x10c: cmp x21, x19; +0x110: b.ne +0x150 (not taken)
  let rb1 : MachineRegs := { rb.writeReg64 .xzr (rb.readReg64 .x21 - rb.readReg64 .x19) with
    pstate := AtomSep.subPState (rb.readReg64 .x21) (rb.readReg64 .x19) }
  mt_apply (cmain_pure (Extra := Extra) (off := 0x10c) (w := 0xeb1302bf#32) (pc' := addrCMain + 0x110#64) (rb := rb) (rb' := rb1)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_subs_reg64 _ _ .xzr .x21 .x19 rb (by decide), show addrCMain + 0x10c#64 + 4#64 = addrCMain + 0x110#64 by decide]))
  mt_frame; mt_intro hR
  have hne_false : Arm64.ConditionHolds .NE rb1.pstate = false := by
    change Arm64.ConditionHolds .NE (AtomSep.subPState rb.x21 rb.x19) = false
    rw [hx21, hx19, AtomSep.conditionHolds_NE_subPState]; simp
  mt_apply (cmain_pure (Extra := Extra) (off := 0x110) (w := 0x54000201#32) (pc' := addrCMain + 0x114#64) (rb := rb1) (rb' := rb1)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_bcond _ _ .NE 0x40#64 rb1 (by decide), hne_false]; simp; decide))
  mt_frame; mt_intro hR
  -- +0x114..+0x128: mt_memeq(g_out, g_data, len)
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x114) (rd := .x0) (target := addrOut) (rb := rb1) hreal (by decide))
  mt_frame; mt_intro hR
  let rb2 := rb1.writeReg64 .x0 addrOut
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x11c) (rd := .x1) (target := addrData) (rb := rb2) hreal (by decide))
  mt_frame; mt_intro hR
  let rb3 := rb2.writeReg64 .x1 addrData
  let rb4 := rb3.writeReg64 .x2 (rb3.readReg64 .x19)
  mt_apply (cmain_pure (Extra := Extra) (off := 0x124) (w := 0xaa1303e2#32) (pc' := addrCMain + 0x128#64) (rb := rb3) (rb' := rb4)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_mov_gpr _ _ .x2 .x19 rb3 (by decide), show addrCMain + 0x124#64 + 4#64 = addrCMain + 0x128#64 by decide]))
  mt_frame; mt_intro hR
  mt_apply (cmain_call (Extra := Extra) (off := 0x128) (sym := "mt_memeq") (targetPc := addrMemeq) (rb := rb4)
    hreal (by decide) (by decide) (by decide) (by decide) (by decide) pl_sym_memeq)
  mt_frame; mt_intro hR
  let rbCall : MachineRegs := { rb4 with x30 := addrCMain + 0x12c#64 }
  rw [ptsToBytes_append addrOut (.own 1) data outTail (by omega)]
  mt_cases hOut as ⟨hOutD, _⟩
  have hx2_call : rbCall.x2 = BitVec.ofNat 64 data.length := by
    change rb.x19 = _; exact hx19
  mt_apply (rt.memeq_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (pc := addrMemeq) (a := addrOut) (b := addrData)
    (rb := rbCall) (dq1 := .own 1) (dq2 := .own (Iris.Qp.half 1))
    (bs1 := data) (bs2 := data) (n := data.length)
    rfl rfl rfl hx2_call rfl rfl (by omega))
  mt_frame
  mt_intro %rb5 %hp5 hR _ _
  obtain ⟨hpcr5, h5_x0⟩ := hp5
  simp only [beq_self_eq_true, ↓reduceIte] at h5_x0
  have h5_sp : rb5.sp = sp1 := by rw [hpcr5.sp_eq]; exact hsp
  rw [show rbCall.x30 = addrCMain + 0x12c#64 from rfl]
  -- +0x12c: cbz w0, +0x150 (not taken since x0 = 1)
  mt_apply (cmain_pure (Extra := Extra) (off := 0x12c) (w := 0x34000120#32) (pc' := addrCMain + 0x130#64) (rb := rb5) (rb' := rb5)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_cbz32 _ _ .x0 0x24#64 rb5 (by decide), show rb5.readReg64 .x0 = 1#64 from h5_x0,
            show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) == 0#64) = false by decide]
        simp only [Bool.false_eq_true, ↓reduceIte, show addrCMain + 0x12c#64 + 4#64 = addrCMain + 0x130#64 by decide]))
  mt_frame; mt_intro hR
  -- +0x130, +0x134, +0x138: restore callee-saved registers
  have hcw130 := cmain_cw (Extra := Extra) hreal (off := 0x130) (by decide) (by decide) (by decide) (w := 0xa9444ff4#32) (by decide)
  mt_apply (entails_cut_pipe hcw130); mt_splitl []; · mt_exact hMain
  mt_intro #hW130
  have hld0 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
    (pc := addrCMain + 0x130#64) (ea := sp1 + 0x40#64) (off := 0x40#64) (word := 0xa9444ff4#32)
    (v1 := s20) (v2 := s19) (rn := .sp) (rt1 := .x20) (rt2 := .x19) (dq := .own 1) (rb := rb5)
    (by decide) (by decide) (fun _ => by rw [h5_sp]; exact hsp1_16) (by simp [MachineRegs.readReg64, h5_sp])
  rw [show sp1 + 0x40#64 + 8#64 = sp1 + 0x48#64 by bv_omega] at hld0
  mt_apply (wpStop_one_step_pipe hld0); mt_splitl [hR, hS40, hS48]; · mt_frame
  mt_intro ⟨hR, ⟨_, _⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0x130#64 + 4#64 = addrCMain + 0x134#64))
  let rb6 := (rb5.writeReg64 .x20 s20).writeReg64 .x19 s19
  have h6_sp : rb6.sp = sp1 := by dsimp only [rb6]; rw [sp_writeReg64_gpr, sp_writeReg64_gpr, h5_sp]
  have hcw134 := cmain_cw (Extra := Extra) hreal (off := 0x134) (by decide) (by decide) (by decide) (w := 0xa94357f6#32) (by decide)
  mt_apply (entails_cut_pipe hcw134); mt_splitl []; · mt_exact hMain
  mt_intro #hW134
  have hld1 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
    (pc := addrCMain + 0x134#64) (ea := sp1 + 0x30#64) (off := 0x30#64) (word := 0xa94357f6#32)
    (v1 := s22) (v2 := s21) (rn := .sp) (rt1 := .x22) (rt2 := .x21) (dq := .own 1) (rb := rb6)
    (by decide) (by decide) (fun _ => by rw [h6_sp]; exact hsp1_16) (by simp [MachineRegs.readReg64, h6_sp])
  rw [show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega] at hld1
  mt_apply (wpStop_one_step_pipe hld1); mt_splitl [hR, hS30, hS38]; · mt_frame
  mt_intro ⟨hR, ⟨_, _⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0x134#64 + 4#64 = addrCMain + 0x138#64))
  let rb7 := (rb6.writeReg64 .x22 s22).writeReg64 .x21 s21
  have h7_sp : rb7.sp = sp1 := by dsimp only [rb7]; rw [sp_writeReg64_gpr, sp_writeReg64_gpr, h6_sp]
  have hcw138 := cmain_cw (Extra := Extra) hreal (off := 0x138) (by decide) (by decide) (by decide) (w := 0xa9425ffe#32) (by decide)
  mt_apply (entails_cut_pipe hcw138); mt_splitl []; · mt_exact hMain
  mt_intro #hW138
  have hld2 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
    (pc := addrCMain + 0x138#64) (ea := sp1 + 0x20#64) (off := 0x20#64) (word := 0xa9425ffe#32)
    (v1 := retAddr) (v2 := s23) (rn := .sp) (rt1 := .x30) (rt2 := .x23) (dq := .own 1) (rb := rb7)
    (by decide) (by decide) (fun _ => by rw [h7_sp]; exact hsp1_16) (by simp [MachineRegs.readReg64, h7_sp])
  rw [show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega] at hld2
  mt_apply (wpStop_one_step_pipe hld2); mt_splitl [hR, hS20, hS28]; · mt_frame
  mt_intro ⟨hR, ⟨_, _⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0x138#64 + 4#64 = addrCMain + 0x13c#64))
  -- +0x13c: add sp, sp, #0x50; +0x140: ret
  let rb8 := (rb7.writeReg64 .x30 retAddr).writeReg64 .x23 s23
  let rb9 := rb8.writeReg64 .sp (rb8.readReg64 .sp + (0x50#12 : BitVec 12).zeroExtend 64)
  have h9_x30 : rb9.x30 = retAddr := by
    dsimp only [rb9, rb8]
    rw [x30_writeReg64_sp, x30_writeReg64_x23, x30_writeReg64_x30]
  mt_apply (cmain_pure (Extra := Extra) (off := 0x13c) (w := 0x910143ff#32) (pc' := addrCMain + 0x140#64) (rb := rb8) (rb' := rb9)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_add_imm64 _ _ .sp .sp 0x50#12 rb8 (by decide), show addrCMain + 0x13c#64 + 4#64 = addrCMain + 0x140#64 by decide]))
  mt_frame; mt_intro hR
  mt_apply (cmain_pure (Extra := Extra) (off := 0x140) (w := 0xd65f03c0#32) (pc' := retAddr) (rb := rb9) (rb' := rb9)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_ret _ _ rb9 (by decide), h9_x30]))
  mt_frame; mt_intro hR
  mt_specialize hRet with %rb9 hR; mt_exact hRet

/-! ## 4. `c_main` Receive Loop (`+0xc8..+0x108`) -/

private theorem c_main_recv_tail {stop : MtState → List Arm64.Effect → Prop}
    {γs2 γr2 : Iris.GName} {sp0 retAddr s20 s19 s22 s21 s23 : BitVec 64}
    {data outTail : List (BitVec 8)} {k : Nat}
    {rb : MachineRegs} {r : ExclRes} {stk32 : List (BitVec 8)} {msg : MtMsg}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hsp0_16 : sp0.toNat % 16 = 0) (hlen_le : data.length ≤ 65536)
    (hk : k < numChunks data.length)
    (htail_len : outTail.length = 65536 - chunkOff data.length (k + 1))
    (hstk_len : stk32.length = 32)
    (hsp : rb.sp = sp0 - 0x50#64)
    (hx8 : rb.x8 = BitVec.ofNat 64 (chunkAt data k).length)
    (hx19 : rb.x19 = BitVec.ofNat 64 data.length)
    (hx20 : rb.x20 = addrCh2)
    (hx21 : rb.x21 = BitVec.ofNat 64 (chunkOff data.length k))
    (hx22 : rb.x22 = 65536#64) (hx23 : rb.x23 = addrOut) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
          rt.RuntimeCode ∗
          rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
          ptsToBytes (sp0 - 0x50#64 - 32#64) (.own 1) stk32 ∗
          ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) msg ∗
          ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
          ptsToBytes addrOut (.own 1) (data.take (chunkOff data.length (k + 1)) ++ outTail) ∗
          ghostHalf (Extra := Extra) γr2 (k + 1) ∗
          ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr ∗
          ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr) ∗
          (∀ (rb' : MachineRegs) (stk32' : List (BitVec 8)),
            ⌜k + 1 < numChunks data.length ∧ stk32'.length = 32 ∧
              rb'.sp = sp0 - 0x50#64 ∧ rb'.x19 = BitVec.ofNat 64 data.length ∧
              rb'.x20 = addrCh2 ∧ rb'.x21 = BitVec.ofNat 64 (chunkOff data.length (k + 1)) ∧
              rb'.x22 = 65536#64 ∧ rb'.x23 = addrOut⌝ -∗
            regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗
            ptsToBytes (sp0 - 0x50#64 - 32#64) (.own 1) stk32' -∗
            ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) (chunkMsg addrWork data (k + 1)) -∗
            ptsToBytes (addrWork + BitVec.ofNat 64 ((k + 1) * 256)) (.own 1) (chunkAt data (k + 1)) -∗
            ptsToBytes addrData (.own (Iris.Qp.half 1)) data -∗
            ptsToBytes addrOut (.own 1) (data.take (chunkOff data.length (k + 1)) ++ outTail) -∗
            ghostHalf (Extra := Extra) γr2 (k + 2) -∗
            ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr -∗
            ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 -∗
            ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 -∗
            ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 -∗
            ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 -∗
            ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 -∗
            (∀ rb'' : MachineRegs, regsOwnAt mainTid rb'' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr) -∗
            wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0xc8#64))) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0xf8#64) := by
  let sp1 := sp0 - 0x50#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp0_16 (by decide)
  mt_start as ⟨#hMain, ⟨#hRt, ⟨#hCh2, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk32, ⟨hMsg, ⟨hData, ⟨hOut, ⟨hGr2, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, ⟨hRet, hNext⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0xf8: add x1, sp, #8; +0xfc: mov x0, x20; +0x100: add x21, x8, x21
  let rb1 := rb.writeReg64 .x1 (rb.readReg64 .sp + (8#12 : BitVec 12).zeroExtend 64)
  mt_apply (cmain_pure (Extra := Extra) (off := 0xf8) (w := 0x910023e1#32) (pc' := addrCMain + 0xfc#64) (rb := rb) (rb' := rb1)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_add_imm64 _ _ .x1 .sp 8#12 rb (by decide), show addrCMain + 0xf8#64 + 4#64 = addrCMain + 0xfc#64 by decide]))
  mt_frame; mt_intro hR
  let rb2 := rb1.writeReg64 .x0 (rb1.readReg64 .x20)
  mt_apply (cmain_pure (Extra := Extra) (off := 0xfc) (w := 0xaa1403e0#32) (pc' := addrCMain + 0x100#64) (rb := rb1) (rb' := rb2)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_mov_gpr _ _ .x0 .x20 rb1 (by decide), show addrCMain + 0xfc#64 + 4#64 = addrCMain + 0x100#64 by decide]))
  mt_frame; mt_intro hR
  let rb3 := rb2.writeReg64 .x21 (rb2.readReg64 .x8 + rb2.readReg64 .x21)
  mt_apply (cmain_pure (Extra := Extra) (off := 0x100) (w := 0x8b150115#32) (pc' := addrCMain + 0x104#64) (rb := rb2) (rb' := rb3)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_add_reg64 _ _ .x21 .x8 .x21 rb2 (by decide), show addrCMain + 0x100#64 + 4#64 = addrCMain + 0x104#64 by decide]))
  mt_frame; mt_intro hR
  -- +0x104: bl mt_chan_recv
  mt_apply (cmain_call (Extra := Extra) (off := 0x104) (sym := "mt_chan_recv") (targetPc := addrChanRecv) (rb := rb3)
    hreal (by decide) (by decide) (by decide) (by decide) (by decide) pl_sym_chanRecv)
  mt_frame; mt_intro hR
  let rbCall : MachineRegs := { rb3 with x30 := addrCMain + 0x108#64 }
  have hcall_sp : rbCall.sp = sp1 := hsp
  have hcall_x0 : rbCall.x0 = addrCh2 := hx20
  have hcall_x1 : rbCall.x1 = sp1 + 8#64 := by
    change rb.sp + (8#12 : BitVec 12).zeroExtend 64 = sp1 + 8#64; rw [hsp]; rfl
  have hcall_x21 : rbCall.x21 = BitVec.ofNat 64 (chunkOff data.length (k + 1)) := by
    change rb.x8 + rb.x21 = _; rw [hx8, hx21, chunkOff_succ hk]; bv_omega
  rw [show sp0 - 0x50#64 - 32#64 = rbCall.sp - 32#64 by rw [hcall_sp]]
  mt_apply (rt.chan_recv_spec (stop := stop) (tid := mainTid)
    (N_mu := nCh2Mu) (N_seq := nCh2Seq) (E := ⊤)
    (pc := addrChanRecv) (ch := addrCh2) (buf := addrCh2Buf) (out := sp1 + 8#64) (cap := 4) (oldOut := msg)
    (UserGhost := pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2)
    (P_in := ghostHalf (Extra := Extra) γr2 (k + 1))
    (Q_some := fun m => iprop(⌜k + 1 < numChunks data.length ∧ m = chunkMsg addrWork data (k + 1)⌝ ∗
      ghostHalf (Extra := Extra) γr2 (k + 2) ∗
      ptsToBytes (addrWork + BitVec.ofNat 64 ((k + 1) * 256)) (.own 1) (chunkAt data (k + 1))))
    (Q_none := iprop(⌜k + 1 = numChunks data.length⌝))
    (F := iprop(ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
                ptsToBytes addrOut (.own 1) (data.take (chunkOff data.length (k + 1)) ++ outTail) ∗
                ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr ∗ ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 ∗
                ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 ∗ ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 ∗
                ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 ∗ ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 ∗
                (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr) ∗
                (∀ (rb' : MachineRegs) (stk32' : List (BitVec 8)),
                  ⌜k + 1 < numChunks data.length ∧ stk32'.length = 32 ∧
                    rb'.sp = sp0 - 0x50#64 ∧ rb'.x19 = BitVec.ofNat 64 data.length ∧
                    rb'.x20 = addrCh2 ∧ rb'.x21 = BitVec.ofNat 64 (chunkOff data.length (k + 1)) ∧
                    rb'.x22 = 65536#64 ∧ rb'.x23 = addrOut⌝ -∗
                  regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗
                  ptsToBytes (rbCall.sp - 32#64) (.own 1) stk32' -∗
                  ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) (chunkMsg addrWork data (k + 1)) -∗
                  ptsToBytes (addrWork + BitVec.ofNat 64 ((k + 1) * 256)) (.own 1) (chunkAt data (k + 1)) -∗
                  ptsToBytes addrData (.own (Iris.Qp.half 1)) data -∗
                  ptsToBytes addrOut (.own 1) (data.take (chunkOff data.length (k + 1)) ++ outTail) -∗
                  ghostHalf (Extra := Extra) γr2 (k + 2) -∗
                  ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr -∗ ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 -∗
                  ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 -∗ ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 -∗
                  ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 -∗ ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 -∗
                  (∀ rb'' : MachineRegs, regsOwnAt mainTid rb'' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr) -∗
                  wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0xc8#64))))
    (stkBs := stk32) (rb := rbCall) (r := r)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by rw [hcall_sp]; exact hsp1_16) hcall_x0 hcall_x1 hstk_len
    (fun m q' closed => pipeUserGhost_recv_some_upd (Extra := Extra) ⊤ addrWork data false γs2 γr2 (k + 1) m q' closed)
    (pipeUserGhost_recv_closed_upd (Extra := Extra) ⊤ addrWork data false γs2 γr2 (k + 1)))
  mt_frame
  mt_intro %rb4 %hpcr4 %stk32' %hstk32' hR hEx hStk32 hRes hF
  rw [hcall_sp, show rbCall.x30 = addrCMain + 0x108#64 from rfl]
  mt_cases hF as ⟨hData, ⟨hOut, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, ⟨hRet, hNext⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have h4_sp  : rb4.sp = sp1 := by rw [hpcr4.sp_eq]; exact hcall_sp
  have h4_x19 : rb4.x19 = BitVec.ofNat 64 data.length := by rw [hpcr4.x19_eq]; exact hx19
  have h4_x20 : rb4.x20 = addrCh2 := by rw [hpcr4.x20_eq]; exact hx20
  have h4_x21 : rb4.x21 = BitVec.ofNat 64 (chunkOff data.length (k + 1)) := by rw [hpcr4.x21_eq]; exact hcall_x21
  have h4_x22 : rb4.x22 = 65536#64 := by rw [hpcr4.x22_eq]; exact hx22
  have h4_x23 : rb4.x23 = addrOut := by rw [hpcr4.2.2.2.2.1]; exact hx23
  -- +0x108: cbnz w0, +0xc8
  mt_cases hRes as (hSome | hNone)
  · mt_cases hSome as ⟨%hx0_1, ⟨%m', ⟨hMsg', ⟨%hm', ⟨hGr2', hChunk'⟩⟩⟩⟩⟩
    obtain ⟨hk1, hm'_eq⟩ := hm'
    rw [hm'_eq]
    mt_apply (cmain_pure (Extra := Extra) (off := 0x108) (w := 0x35fffe00#32) (pc' := addrCMain + 0xc8#64) (rb := rb4) (rb' := rb4)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_cbnz32 _ _ .x0 (-0x40#64) rb4 (by decide), show rb4.readReg64 .x0 = 1#64 from hx0_1,
              show ((BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) == 0#64) != true) = true by decide]
          simp only [↓reduceIte, show addrCMain + 0x108#64 + (-0x40#64) = addrCMain + 0xc8#64 by decide]))
    mt_frame; mt_intro hR
    mt_apply (intro_pure_hyp (Extra := Extra)
      (⟨hk1, hstk32', h4_sp, h4_x19, h4_x20, h4_x21, h4_x22, h4_x23⟩ :
        k + 1 < numChunks data.length ∧ stk32'.length = 32 ∧
        rb4.sp = sp1 ∧ rb4.x19 = BitVec.ofNat 64 data.length ∧
        rb4.x20 = addrCh2 ∧ rb4.x21 = BitVec.ofNat 64 (chunkOff data.length (k + 1)) ∧
        rb4.x22 = 65536#64 ∧ rb4.x23 = addrOut))
    mt_intro hP
    mt_specialize hNext with %rb4 %stk32' hP hR hEx hStk32 hMsg' hChunk' hData hOut hGr2' hS20 hS28 hS30 hS38 hS40 hS48 hRet
    mt_exact hNext
  · mt_cases hNone as ⟨%hx0_0, ⟨_, %hk1_eq⟩⟩
    have hoff_end : chunkOff data.length (k + 1) = data.length := by rw [hk1_eq]; exact chunkOff_numChunks data.length
    mt_apply (cmain_pure (Extra := Extra) (off := 0x108) (w := 0x35fffe00#32) (pc' := addrCMain + 0x10c#64) (rb := rb4) (rb' := rb4)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_cbnz32 _ _ .x0 (-0x40#64) rb4 (by decide), show rb4.readReg64 .x0 = 0#64 from hx0_0,
              show ((BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) == 0#64) != true) = false by decide]
          simp only [Bool.false_eq_true, ↓reduceIte, show addrCMain + 0x108#64 + 4#64 = addrCMain + 0x10c#64 by decide]))
    mt_frame; mt_intro hR
    rw [hoff_end, List.take_length]
    mt_apply (c_main_epilogue rt (sp0 := sp0) (retAddr := retAddr) (s20 := s20) (s19 := s19)
      (s22 := s22) (s21 := s21) (s23 := s23) (data := data) (outTail := outTail) (rb := rb4)
      hreal hsp0_16 hlen_le (by rw [← hoff_end]; exact htail_len)
      h4_sp h4_x19 (by rw [h4_x21, hoff_end]))
    mt_frame

private theorem c_main_recv_loop {stop : MtState → List Arm64.Effect → Prop}
    {γs2 γr2 : Iris.GName} {sp0 retAddr s20 s19 s22 s21 s23 : BitVec 64}
    {data : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hsp0_16 : sp0.toNat % 16 = 0) (hlen_le : data.length ≤ 65536) :
    ∀ (rem k : Nat) (rb : MachineRegs) (stk32 outTail : List (BitVec 8)),
      rem = numChunks data.length - k →
      k < numChunks data.length →
      stk32.length = 32 →
      outTail.length = 65536 - chunkOff data.length k →
      rb.sp = sp0 - 0x50#64 →
      rb.x19 = BitVec.ofNat 64 data.length →
      rb.x20 = addrCh2 →
      rb.x21 = BitVec.ofNat 64 (chunkOff data.length k) →
      rb.x22 = 65536#64 →
      rb.x23 = addrOut →
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
            rt.RuntimeCode ∗
            rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
            erasedTrace ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
            ptsToBytes (sp0 - 0x50#64 - 32#64) (.own 1) stk32 ∗
            ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) (chunkMsg addrWork data k) ∗
            ptsToBytes (addrWork + BitVec.ofNat 64 (k * 256)) (.own 1) (chunkAt data k) ∗
            ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
            ptsToBytes addrOut (.own 1) (data.take (chunkOff data.length k) ++ outTail) ∗
            ghostHalf (Extra := Extra) γr2 (k + 1) ∗
            ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr ∗
            ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 ∗
            ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 ∗
            ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 ∗
            ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 ∗
            ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 ∗
            (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr)) ⊢
        wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0xc8#64) := by
  let sp1 := sp0 - 0x50#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp0_16 (by decide)
  intro rem
  induction rem with
  | zero => intro k _ _ _ hrem hk; omega
  | succ rem' ih =>
    intro k rb stk32 outTail hrem hk hstk_len htail_len hsp hx19 hx20 hx21 hx22 hx23
    let outLen := chunkOff data.length k
    let clen := (chunkAt data k).length
    have hclen_pos : 0 < clen := chunkAt_pos hk
    have hoff_k : outLen = k * 256 := chunkOff_lt hk
    have hoff_succ : chunkOff data.length (k + 1) = outLen + clen := chunkOff_succ hk
    have hout_le_data : outLen + clen ≤ data.length := by
      rw [← hoff_succ]; unfold chunkOff; exact Nat.min_le_right _ _
    have hclen_ne0 : BitVec.ofNat 64 clen ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : clen < 2 ^ 64)] at this; omega
    mt_start as ⟨#hMain, ⟨#hRt, ⟨#hCh2, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk32, ⟨hMsg, ⟨hChunk, ⟨hData, ⟨hOut, ⟨hGr2, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rw [ptsToMsg_def]
    mt_cases hMsg as ⟨hM0, ⟨hM1, hM2⟩⟩
    rw [show sp1 + 8#64 + 8#64 = sp1 + 0x10#64 by bv_omega]
    -- +0xc8: ldr x8, [sp, #0x10]
    have hcwc8 := cmain_cw (Extra := Extra) hreal (off := 0xc8) (by decide) (by decide) (by decide) (w := 0xf9400be8#32) (by decide)
    mt_apply (entails_cut_pipe hcwc8); mt_splitl []; · mt_exact hMain
    mt_intro #hWc8
    have hld8 := wpOneStep_ldr64_off (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
      (pc := addrCMain + 0xc8#64) (ea := sp1 + 0x10#64) (off := 0x10#64) (word := 0xf9400be8#32)
      (v := BitVec.ofNat 64 clen) (rn := .sp) (rt := .x8) (dq := .own 1) (rb := rb)
      (by decide) (by decide) (fun _ => by rw [hsp]; exact hsp1_16) (by simp [MachineRegs.readReg64, hsp, sp1])
    mt_apply (wpStop_one_step_pipe hld8); mt_splitl [hR, hM1]; · mt_frame
    mt_intro ⟨hR, hM1⟩
    mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0xc8#64 + 4#64 = addrCMain + 0xcc#64))
    -- +0xcc: sub x9, x22, x21; +0xd0: cmp x8, x9; +0xd4: b.hi +0x144 (not taken); +0xd8: cbz x8, +0xf8 (not taken)
    let rb1 := rb.writeReg64 .x8 (BitVec.ofNat 64 clen)
    let rb2 := rb1.writeReg64 .x9 (rb1.readReg64 .x22 - rb1.readReg64 .x21)
    mt_apply (cmain_pure (Extra := Extra) (off := 0xcc) (w := 0xcb1502c9#32) (pc' := addrCMain + 0xd0#64) (rb := rb1) (rb' := rb2)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_sub_reg64 _ _ .x9 .x22 .x21 rb1 (by decide), show addrCMain + 0xcc#64 + 4#64 = addrCMain + 0xd0#64 by decide]))
    mt_frame; mt_intro hR
    let rb3 : MachineRegs := { rb2.writeReg64 .xzr (rb2.readReg64 .x8 - rb2.readReg64 .x9) with
      pstate := AtomSep.subPState (rb2.readReg64 .x8) (rb2.readReg64 .x9) }
    mt_apply (cmain_pure (Extra := Extra) (off := 0xd0) (w := 0xeb09011f#32) (pc' := addrCMain + 0xd4#64) (rb := rb2) (rb' := rb3)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_subs_reg64 _ _ .xzr .x8 .x9 rb2 (by decide), show addrCMain + 0xd0#64 + 4#64 = addrCMain + 0xd4#64 by decide]))
    mt_frame; mt_intro hR
    have hhi_false : Arm64.ConditionHolds .HI rb3.pstate = false := by
      change Arm64.ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 clen) (rb.x22 - rb.x21)) = false
      rw [hx22, hx21, show (65536#64 : BitVec 64) - BitVec.ofNat 64 outLen = BitVec.ofNat 64 (65536 - outLen) by bv_omega,
          AtomSep.conditionHolds_HI_subPState]
      simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    mt_apply (cmain_pure (Extra := Extra) (off := 0xd4) (w := 0x54000388#32) (pc' := addrCMain + 0xd8#64) (rb := rb3) (rb' := rb3)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_bcond _ _ .HI 0x70#64 rb3 (by decide), hhi_false]; simp; decide))
    mt_frame; mt_intro hR
    mt_apply (cmain_pure (Extra := Extra) (off := 0xd8) (w := 0xb4000108#32) (pc' := addrCMain + 0xdc#64) (rb := rb3) (rb' := rb3)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_cbz64 _ _ .x8 0x20#64 rb3 (by decide), show rb3.readReg64 .x8 = BitVec.ofNat 64 clen from rfl, beq_false_of_ne hclen_ne0]; simp; decide))
    mt_frame; mt_intro hR
    -- +0xdc: ldr x9, [sp, #0x8]
    have hcwdo := cmain_cw (Extra := Extra) hreal (off := 0xdc) (by decide) (by decide) (by decide) (w := 0xf94007e9#32) (by decide)
    mt_apply (entails_cut_pipe hcwdo); mt_splitl []; · mt_exact hMain
    mt_intro #hWdc
    have hld9 := wpOneStep_ldr64_off (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
      (pc := addrCMain + 0xdc#64) (ea := sp1 + 8#64) (off := 8#64) (word := 0xf94007e9#32)
      (v := addrWork + BitVec.ofNat 64 (k * 256)) (rn := .sp) (rt := .x9) (dq := .own 1) (rb := rb3)
      (by decide) (by decide) (fun _ => by change rb.sp.toNat % 16 = 0; rw [hsp]; exact hsp1_16)
      (by change rb.sp + 8#64 = sp1 + 8#64; rw [hsp])
    mt_apply (wpStop_one_step_pipe hld9); mt_splitl [hR, hM0]; · mt_frame
    mt_intro ⟨hR, hM0⟩
    mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0xdc#64 + 4#64 = addrCMain + 0xe0#64))
    have hpack : iprop(ptsTo64 (Extra := Extra) (sp1 + 8#64) (.own 1) (addrWork + BitVec.ofNat 64 (k * 256)) ∗
        ptsTo64 (sp1 + 0x10#64) (.own 1) (BitVec.ofNat 64 clen) ∗
        ptsTo64 (sp1 + 8#64 + 16#64) (.own 1) 0#64) ⊢
        ptsToMsg (sp1 + 8#64) (.own 1) (chunkMsg addrWork data k) := by
      rw [ptsToMsg_def, chunkMsg, show sp1 + 8#64 + 8#64 = sp1 + 0x10#64 by bv_omega]
    mt_apply (entails_cut_pipe hpack); mt_splitl [hM0, hM1, hM2]; · mt_frame
    mt_intro hMsg
    -- +0xe0: add x10, x23, x21; +0xe4: mov x11, x8
    let rb4 := rb3.writeReg64 .x9 (addrWork + BitVec.ofNat 64 (k * 256))
    let rb5 := rb4.writeReg64 .x10 (rb4.readReg64 .x23 + rb4.readReg64 .x21)
    mt_apply (cmain_pure (Extra := Extra) (off := 0xe0) (w := 0x8b1502ea#32) (pc' := addrCMain + 0xe4#64) (rb := rb4) (rb' := rb5)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_add_reg64 _ _ .x10 .x23 .x21 rb4 (by decide), show addrCMain + 0xe0#64 + 4#64 = addrCMain + 0xe4#64 by decide]))
    mt_frame; mt_intro hR
    let rb6 := rb5.writeReg64 .x11 (rb5.readReg64 .x8)
    mt_apply (cmain_pure (Extra := Extra) (off := 0xe4) (w := 0xaa0803eb#32) (pc' := addrCMain + 0xe8#64) (rb := rb5) (rb' := rb6)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_mov_gpr _ _ .x11 .x8 rb5 (by decide), show addrCMain + 0xe4#64 + 4#64 = addrCMain + 0xe8#64 by decide]))
    mt_frame; mt_intro hR
    -- +0xe8..+0xf4: cmain_copy_bytes_loop_spec
    have hcp0 := cmain_cw (Extra := Extra) hreal (off := 0xe8) (by decide) (by decide) (by decide) (w := 0x3840152c#32) (by decide)
    have hcp1 := cmain_cw (Extra := Extra) hreal (off := 0xec) (by decide) (by decide) (by decide) (w := 0xf100056b#32) (by decide)
    have hcp2 := cmain_cw (Extra := Extra) hreal (off := 0xf0) (by decide) (by decide) (by decide) (w := 0x3800154c#32) (by decide)
    have hcp3 := cmain_cw (Extra := Extra) hreal (off := 0xf4) (by decide) (by decide) (by decide) (w := 0x54ffffa1#32) (by decide)
    rw [show addrCMain + BitVec.ofNat 64 0xec = addrCMain + 0xe8#64 + 4#64 by decide] at hcp1
    rw [show addrCMain + BitVec.ofNat 64 0xf0 = addrCMain + 0xe8#64 + 8#64 by decide] at hcp2
    rw [show addrCMain + BitVec.ofNat 64 0xf4 = addrCMain + 0xe8#64 + 12#64 by decide] at hcp3
    mt_apply (entails_cut_pipe hcp0); mt_splitl []; · mt_exact hMain
    mt_intro #hCp0
    mt_apply (entails_cut_pipe hcp1); mt_splitl []; · mt_exact hMain
    mt_intro #hCp1
    mt_apply (entails_cut_pipe hcp2); mt_splitl []; · mt_exact hMain
    mt_intro #hCp2
    mt_apply (entails_cut_pipe hcp3); mt_splitl []; · mt_exact hMain
    mt_intro #hCp3
    -- Split g_out around [outLen, outLen + clen)
    have hout_split := ptsToBytes_split_mid (Extra := Extra) (addr := addrOut) (dq := .own 1)
      (bs := data.take outLen ++ outTail) (off := outLen) (n := clen)
      (by simp [htail_len, outLen]; omega) (by simp [htail_len, outLen]; omega)
    have htake_out : (data.take outLen ++ outTail).take outLen = data.take outLen := by
      rw [List.take_append_of_le_length (by simp [outLen]; omega), List.take_take, Nat.min_self]
    have hdrop_out : (data.take outLen ++ outTail).drop outLen = outTail := by
      rw [List.drop_append_of_le_length (by simp [outLen]; omega)]; simp [outLen]
    have hdrop_out2 : (data.take outLen ++ outTail).drop (outLen + clen) = outTail.drop clen := by
      rw [← List.drop_drop, hdrop_out]
    rw [htake_out, hdrop_out, hdrop_out2] at hout_split
    have hout_join := ptsToBytes_split_mid (Extra := Extra) (addr := addrOut) (dq := .own 1)
      (bs := data.take (chunkOff data.length (k + 1)) ++ outTail.drop clen) (off := outLen) (n := clen)
      (by simp [htail_len, hoff_succ, outLen]; omega) (by simp [htail_len, hoff_succ, outLen]; omega)
    have hj_take : (data.take (chunkOff data.length (k + 1)) ++ outTail.drop clen).take outLen = data.take outLen := by
      rw [List.take_append_of_le_length (by simp [hoff_succ, outLen]; omega), List.take_take, Nat.min_eq_left (by omega)]
    have hj_mid : ((data.take (chunkOff data.length (k + 1)) ++ outTail.drop clen).drop outLen).take clen = chunkAt data k := by
      have htake_len : (data.take outLen).length = outLen := by simp [outLen]; omega
      rw [data_take_chunkOff_succ hk, List.append_assoc]
      rw [← htake_len, List.drop_left' rfl]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hj_rest : (data.take (chunkOff data.length (k + 1)) ++ outTail.drop clen).drop (outLen + clen) = outTail.drop clen := by
      rw [← hoff_succ, List.drop_append_of_le_length (by simp [hoff_succ]; omega)]
      simp
    rw [hj_take, hj_mid, hj_rest] at hout_join
    mt_apply (entails_cut_pipe (show ptsToBytes (Extra := Extra) addrOut (.own 1) (data.take outLen ++ outTail) ⊢ _ by rw [hout_split]))
    mt_splitl [hOut]; · mt_exact hOut
    mt_intro ⟨hOpre, ⟨hOmid, hOpost⟩⟩
    mt_apply (cmain_copy_bytes_loop_spec (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tid := mainTid) (E := ⊤) (loopPc := addrCMain + 0xe8#64) (by decide)
      (src := addrWork + BitVec.ofNat 64 (k * 256)) (dst := addrOut + BitVec.ofNat 64 outLen)
      (dq := .own 1) (srcBs := chunkAt data k) (dstBs := outTail.take clen) (rb := rb6) (r := none)
      hclen_pos (by simp [List.length_take, htail_len]; omega) (by omega)
      rfl (by change rb.x23 + rb.x21 = _; rw [hx23, hx21]) rfl)
    mt_frame
    mt_intro %rb7 %hp7 hR hEx _ hOmid
    obtain ⟨hpcr7, h7_x8⟩ := hp7
    mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0xe8#64 + 16#64 = addrCMain + 0xf8#64))
    mt_apply (entails_cut_pipe (show iprop(ptsToBytes (Extra := Extra) addrOut (.own 1) (data.take outLen) ∗
        ptsToBytes (addrOut + BitVec.ofNat 64 outLen) (.own 1) (chunkAt data k) ∗
        ptsToBytes (addrOut + BitVec.ofNat 64 (outLen + clen)) (.own 1) (outTail.drop clen)) ⊢
        ptsToBytes addrOut (.own 1) (data.take (chunkOff data.length (k + 1)) ++ outTail.drop clen) by rw [← hout_join]))
    mt_splitl [hOpre, hOmid, hOpost]; · mt_frame
    mt_intro hOut
    have h6_sp : rb6.sp = sp0 - 0x50#64 := by
      dsimp only [rb6, rb5, rb4, rb3, rb2, rb1]
      rw [sp_writeReg64_gpr, sp_writeReg64_gpr, sp_writeReg64_gpr, writeReg64_xzr,
          sp_writeReg64_gpr, sp_writeReg64_gpr, hsp]
    have h6_x8 : rb6.x8 = BitVec.ofNat 64 clen := by
      dsimp only [rb6, rb5, rb4, rb3, rb2, rb1]
      rw [x8_writeReg64_ne _ (by decide), x8_writeReg64_ne _ (by decide), x8_writeReg64_ne _ (by decide),
          writeReg64_xzr, x8_writeReg64_ne _ (by decide)]; rfl
    have h6_x19 : rb6.x19 = BitVec.ofNat 64 data.length := by
      dsimp only [rb6, rb5, rb4, rb3, rb2, rb1]
      rw [x19_writeReg64_ne _ (by decide), x19_writeReg64_ne _ (by decide), x19_writeReg64_ne _ (by decide),
          writeReg64_xzr, x19_writeReg64_ne _ (by decide), x19_writeReg64_ne _ (by decide), hx19]
    have h6_x20 : rb6.x20 = addrCh2 := by
      dsimp only [rb6, rb5, rb4, rb3, rb2, rb1]
      rw [x20_writeReg64_ne _ (by decide), x20_writeReg64_ne _ (by decide), x20_writeReg64_ne _ (by decide),
          writeReg64_xzr, x20_writeReg64_ne _ (by decide), x20_writeReg64_ne _ (by decide), hx20]
    have h6_x21 : rb6.x21 = BitVec.ofNat 64 (chunkOff data.length k) := by
      dsimp only [rb6, rb5, rb4, rb3, rb2, rb1]
      rw [x21_writeReg64_ne _ (by decide), x21_writeReg64_ne _ (by decide), x21_writeReg64_ne _ (by decide),
          writeReg64_xzr, x21_writeReg64_ne _ (by decide), x21_writeReg64_ne _ (by decide), hx21]
    have h6_x22 : rb6.x22 = 65536#64 := by
      dsimp only [rb6, rb5, rb4, rb3, rb2, rb1]
      rw [x22_writeReg64_ne _ (by decide), x22_writeReg64_ne _ (by decide), x22_writeReg64_ne _ (by decide),
          writeReg64_xzr, x22_writeReg64_ne _ (by decide), x22_writeReg64_ne _ (by decide), hx22]
    have h6_x23 : rb6.x23 = addrOut := by
      dsimp only [rb6, rb5, rb4, rb3, rb2, rb1]
      rw [x23_writeReg64_ne _ (by decide), x23_writeReg64_ne _ (by decide), x23_writeReg64_ne _ (by decide),
          writeReg64_xzr, x23_writeReg64_ne _ (by decide), x23_writeReg64_ne _ (by decide), hx23]
    mt_apply (c_main_recv_tail rt (γs2 := γs2) (γr2 := γr2) (sp0 := sp0) (retAddr := retAddr)
      (s20 := s20) (s19 := s19) (s22 := s22) (s21 := s21) (s23 := s23)
      (data := data) (outTail := outTail.drop clen) (k := k)
      (rb := rb7) (r := none) (stk32 := stk32) (msg := chunkMsg addrWork data k)
      hreal hsp0_16 hlen_le hk (by simp [htail_len, hoff_succ, outLen]; omega) hstk_len
      (hpcr7.sp_eq.trans h6_sp) (h7_x8.trans h6_x8)
      (hpcr7.x19_eq.trans h6_x19) (hpcr7.x20_eq.trans h6_x20) (hpcr7.x21_eq.trans h6_x21)
      (hpcr7.x22_eq.trans h6_x22) (hpcr7.2.2.2.2.1.trans h6_x23))
    mt_splitl []; · mt_exact hMain
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hCh2
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hStk32]; · mt_exact hStk32
    mt_splitl [hMsg]; · mt_exact hMsg
    mt_splitl [hData]; · mt_exact hData
    mt_splitl [hOut]; · mt_exact hOut
    mt_splitl [hGr2]; · mt_exact hGr2
    mt_splitl [hS20]; · mt_exact hS20
    mt_splitl [hS28]; · mt_exact hS28
    mt_splitl [hS30]; · mt_exact hS30
    mt_splitl [hS38]; · mt_exact hS38
    mt_splitl [hS40]; · mt_exact hS40
    mt_splitl [hS48]; · mt_exact hS48
    mt_splitl [hRet]; · mt_exact hRet
    mt_intro %rb' %stk32' %hp' hR' hEx' hStk32' hMsg' hChunk' hData' hOut' hGr2' hS20' hS28' hS30' hS38' hS40' hS48' hRet'
    obtain ⟨hk1, hstk', hsp', hx19', hx20', hx21', hx22', hx23'⟩ := hp'
    mt_apply (ih (k + 1) rb' stk32' (outTail.drop clen) (by omega) hk1 hstk'
      (by simp [htail_len, hoff_succ, outLen]; omega) hsp' hx19' hx20' hx21' hx22' hx23')
    mt_frame

/-! ## 5. `c_main` Post-Spawns (`+0xa0..+0xc4`), Spawns (`+0x5c..+0x9c`), & Channel Init (`+0x24..+0x58`) -/

private theorem c_main_after_spawns {stop : MtState → List Arm64.Effect → Prop}
    {γs2 γr2 : Iris.GName} {sp0 retAddr s20 s19 s22 s21 s23 : BitVec 64}
    {data stk32 : List (BitVec 8)} {m0 : MtMsg} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hsp0_16 : sp0.toNat % 16 = 0) (hlen_le : data.length ≤ 65536) (hstk_len : stk32.length = 32)
    (hsp : rb.sp = sp0 - 0x50#64)
    (hx19 : rb.x19 = BitVec.ofNat 64 data.length)
    (hx21 : rb.x21 = addrCh2) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
          rt.RuntimeCode ∗
          rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          ptsToBytes (sp0 - 0x50#64 - 32#64) (.own 1) stk32 ∗
          ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) m0 ∗
          ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
          ptsToBytes addrOut (.own 1) (List.replicate 65536 0#8) ∗
          ghostHalf (Extra := Extra) γr2 0 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr ∗
          ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0xa0#64) := by
  let sp1 := sp0 - 0x50#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp0_16 (by decide)
  mt_start as ⟨#hMain, ⟨#hRt, ⟨#hCh2, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk32, ⟨hMsg, ⟨hData, ⟨hOut, ⟨hGr2, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0xa0: add x1, sp, #8; +0xa4: mov x0, x21; +0xa8: bl mt_chan_recv
  let rb1 := rb.writeReg64 .x1 (rb.readReg64 .sp + (8#12 : BitVec 12).zeroExtend 64)
  mt_apply (cmain_pure (Extra := Extra) (off := 0xa0) (w := 0x910023e1#32) (pc' := addrCMain + 0xa4#64) (rb := rb) (rb' := rb1)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_add_imm64 _ _ .x1 .sp 8#12 rb (by decide), show addrCMain + 0xa0#64 + 4#64 = addrCMain + 0xa4#64 by decide]))
  mt_frame; mt_intro hR
  let rb2 := rb1.writeReg64 .x0 (rb1.readReg64 .x21)
  mt_apply (cmain_pure (Extra := Extra) (off := 0xa4) (w := 0xaa1503e0#32) (pc' := addrCMain + 0xa8#64) (rb := rb1) (rb' := rb2)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_mov_gpr _ _ .x0 .x21 rb1 (by decide), show addrCMain + 0xa4#64 + 4#64 = addrCMain + 0xa8#64 by decide]))
  mt_frame; mt_intro hR
  mt_apply (cmain_call (Extra := Extra) (off := 0xa8) (sym := "mt_chan_recv") (targetPc := addrChanRecv) (rb := rb2)
    hreal (by decide) (by decide) (by decide) (by decide) (by decide) pl_sym_chanRecv)
  mt_frame; mt_intro hR
  let rbCall : MachineRegs := { rb2 with x30 := addrCMain + 0xac#64 }
  have hcall_sp : rbCall.sp = sp1 := hsp
  have hcall_x0 : rbCall.x0 = addrCh2 := hx21
  have hcall_x1 : rbCall.x1 = sp1 + 8#64 := by
    change rb.sp + (8#12 : BitVec 12).zeroExtend 64 = sp1 + 8#64; rw [hsp]; rfl
  rw [show sp0 - 0x50#64 - 32#64 = rbCall.sp - 32#64 by rw [hcall_sp]]
  mt_apply (rt.chan_recv_spec (stop := stop) (tid := mainTid)
    (N_mu := nCh2Mu) (N_seq := nCh2Seq) (E := ⊤)
    (pc := addrChanRecv) (ch := addrCh2) (buf := addrCh2Buf) (out := sp1 + 8#64) (cap := 4) (oldOut := m0)
    (UserGhost := pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2)
    (P_in := ghostHalf (Extra := Extra) γr2 0)
    (Q_some := fun m => iprop(⌜0 < numChunks data.length ∧ m = chunkMsg addrWork data 0⌝ ∗
      ghostHalf (Extra := Extra) γr2 1 ∗
      ptsToBytes (addrWork + BitVec.ofNat 64 (0 * 256)) (.own 1) (chunkAt data 0)))
    (Q_none := iprop(⌜0 = numChunks data.length⌝))
    (F := iprop(ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
                ptsToBytes addrOut (.own 1) (List.replicate 65536 0#8) ∗
                ptsTo64 (sp1 + 0x20#64) (.own 1) retAddr ∗ ptsTo64 (sp1 + 0x28#64) (.own 1) s23 ∗
                ptsTo64 (sp1 + 0x30#64) (.own 1) s22 ∗ ptsTo64 (sp1 + 0x38#64) (.own 1) s21 ∗
                ptsTo64 (sp1 + 0x40#64) (.own 1) s20 ∗ ptsTo64 (sp1 + 0x48#64) (.own 1) s19 ∗
                (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr)))
    (stkBs := stk32) (rb := rbCall) (r := none)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by rw [hcall_sp]; exact hsp1_16) hcall_x0 hcall_x1 hstk_len
    (fun m q' closed => pipeUserGhost_recv_some_upd (Extra := Extra) ⊤ addrWork data false γs2 γr2 0 m q' closed)
    (pipeUserGhost_recv_closed_upd (Extra := Extra) ⊤ addrWork data false γs2 γr2 0))
  mt_frame
  mt_intro %rb3 %hpcr3 %stk32' %hstk32' hR hEx hStk32 hRes hF
  rw [hcall_sp, show rbCall.x30 = addrCMain + 0xac#64 from rfl]
  mt_cases hF as ⟨hData, ⟨hOut, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩
  have h3_sp  : rb3.sp = sp1 := by rw [hpcr3.sp_eq]; exact hcall_sp
  have h3_x19 : rb3.x19 = BitVec.ofNat 64 data.length := by rw [hpcr3.x19_eq]; exact hx19
  -- +0xac: mov x21, xzr
  let rb4 := rb3.writeReg64 .x21 (rb3.readReg64 .xzr)
  mt_apply (cmain_pure (Extra := Extra) (off := 0xac) (w := 0xaa1f03f5#32) (pc' := addrCMain + 0xb0#64) (rb := rb3) (rb' := rb4)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_mov_gpr _ _ .x21 .xzr rb3 (by decide), show addrCMain + 0xac#64 + 4#64 = addrCMain + 0xb0#64 by decide]))
  mt_frame; mt_intro hR
  -- +0xb0: cbz w0, +0x10c
  mt_cases hRes as (hSome | hNone)
  · mt_cases hSome as ⟨%hx0_1, ⟨%m1, ⟨hMsg1, ⟨%hm1, ⟨hGr2_1, hChunk0⟩⟩⟩⟩⟩
    obtain ⟨h0_lt, hm1_eq⟩ := hm1
    rw [hm1_eq]
    mt_apply (cmain_pure (Extra := Extra) (off := 0xb0) (w := 0x340002e0#32) (pc' := addrCMain + 0xb4#64) (rb := rb4) (rb' := rb4)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_cbz32 _ _ .x0 0x5c#64 rb4 (by decide), show rb4.readReg64 .x0 = 1#64 from hx0_1,
              show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) == 0#64) = false by decide]
          simp only [Bool.false_eq_true, ↓reduceIte, show addrCMain + 0xb0#64 + 4#64 = addrCMain + 0xb4#64 by decide]))
    mt_frame; mt_intro hR
    -- +0xb4..+0xc4: adrp+add x20, g_ch2; mov w22, #0x10000; adrp+add x23, g_out
    mt_apply (cmain_adrp (Extra := Extra) (off := 0xb4) (rd := .x20) (target := addrCh2) (rb := rb4) hreal (by decide))
    mt_frame; mt_intro hR
    let rb5 := rb4.writeReg64 .x20 addrCh2
    let rb6 := rb5.writeReg64 .x22 ((((1#16 : BitVec 16).zeroExtend 64 <<< 16).truncate 32).zeroExtend 64)
    mt_apply (cmain_pure (Extra := Extra) (off := 0xbc) (w := 0x52a00036#32) (pc' := addrCMain + 0xc0#64) (rb := rb5) (rb' := rb6)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_movz32 _ _ .x22 1#16 16 rb5 (by decide), show addrCMain + 0xbc#64 + 4#64 = addrCMain + 0xc0#64 by decide]))
    mt_frame; mt_intro hR
    mt_apply (cmain_adrp (Extra := Extra) (off := 0xc0) (rd := .x23) (target := addrOut) (rb := rb6) hreal (by decide))
    mt_frame; mt_intro hR
    let rb7 := rb6.writeReg64 .x23 addrOut
    have h7_sp  : rb7.sp = sp1 := by
      dsimp only [rb7, rb6, rb5, rb4]
      rw [sp_writeReg64_gpr, sp_writeReg64_gpr, sp_writeReg64_gpr, sp_writeReg64_gpr, h3_sp]
    have h7_x19 : rb7.x19 = BitVec.ofNat 64 data.length := by
      dsimp only [rb7, rb6, rb5, rb4]
      rw [x19_writeReg64_ne _ (by decide), x19_writeReg64_ne _ (by decide),
          x19_writeReg64_ne _ (by decide), x19_writeReg64_ne _ (by decide), h3_x19]
    have h7_x20 : rb7.x20 = addrCh2 := by
      dsimp only [rb7, rb6, rb5]
      rw [x20_writeReg64_ne _ (by decide), x20_writeReg64_ne _ (by decide)]; rfl
    have h7_x21 : rb7.x21 = BitVec.ofNat 64 (chunkOff data.length 0) := by
      dsimp only [rb7, rb6, rb5, rb4]
      rw [x21_writeReg64_ne _ (by decide), x21_writeReg64_ne _ (by decide),
          x21_writeReg64_ne _ (by decide), chunkOff_zero]; rfl
    have h7_x22 : rb7.x22 = 65536#64 := by
      dsimp only [rb7, rb6]
      rw [x22_writeReg64_ne _ (by decide)]
      exact show ((((1#16 : BitVec 16).zeroExtend 64 <<< 16).truncate 32).zeroExtend 64) = 65536#64 by decide
    have h7_x23 : rb7.x23 = addrOut := rfl
    have hloop := c_main_recv_loop rt (stop := stop) (γs2 := γs2) (γr2 := γr2)
      (sp0 := sp0) (retAddr := retAddr) (s20 := s20) (s19 := s19) (s22 := s22) (s21 := s21) (s23 := s23)
      (data := data) hreal hsp0_16 hlen_le (numChunks data.length) 0 rb7 stk32' (List.replicate 65536 0#8)
      (by omega) h0_lt hstk32' (by rw [chunkOff_zero, List.length_replicate])
      h7_sp h7_x19 h7_x20 h7_x21 h7_x22 h7_x23
    rw [chunkOff_zero, List.take_zero, List.nil_append] at hloop
    mt_apply hloop; mt_frame
  · mt_cases hNone as ⟨%hx0_0, ⟨_, %h0_eq⟩⟩
    have hdata_nil : data = [] := by
      have hlen0 : data.length = 0 := by
        match h : data.length with
        | 0 => rfl
        | _ + 1 =>
          have : 0 < numChunks data.length := (lt_numChunks_iff data.length 0).mpr (by omega)
          omega
      exact List.eq_nil_of_length_eq_zero hlen0
    mt_apply (cmain_pure (Extra := Extra) (off := 0xb0) (w := 0x340002e0#32) (pc' := addrCMain + 0x10c#64) (rb := rb4) (rb' := rb4)
      hreal (by decide) (by decide) (by decide) (by decide)
      (by rw [evalPure_cbz32 _ _ .x0 0x5c#64 rb4 (by decide), show rb4.readReg64 .x0 = 0#64 from hx0_0,
              show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) == 0#64) = true by decide]
          simp only [↓reduceIte, show addrCMain + 0xb0#64 + 0x5c#64 = addrCMain + 0x10c#64 by decide]))
    mt_frame; mt_intro hR
    rw [show List.replicate 65536 (0#8) = data ++ List.replicate 65536 0#8 by rw [hdata_nil]; rfl]
    mt_apply (c_main_epilogue rt (sp0 := sp0) (retAddr := retAddr) (s20 := s20) (s19 := s19)
      (s22 := s22) (s21 := s21) (s23 := s23) (data := data) (outTail := List.replicate 65536 0#8) (rb := rb4)
      hreal hsp0_16 hlen_le (by rw [List.length_replicate, hdata_nil]; rfl)
      h3_sp h3_x19 (by rw [hdata_nil]; rfl))
    mt_frame

private theorem c_main_spawn_both {stop : MtState → List Arm64.Effect → Prop}
    {γs1 γr1 γs2 γr2 : Iris.GName} {sp0 retAddr s20 s19 s22 s21 s23 : BitVec 64}
    {data stk32 : List (BitVec 8)} {m0 : MtMsg} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hsp0_16 : sp0.toNat % 16 = 0) (hlen_le : data.length ≤ 65536) (hstk_len : stk32.length = 32)
    (hsp : rb.sp = sp0 - 0x50#64)
    (hx19 : rb.x19 = BitVec.ofNat 64 data.length)
    (hx20 : rb.x20 = addrData)
    (hx21 : rb.x21 = addrCh2) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage1 ((pipelineReverseBytes.drop 0x50c).take 220))) ∗
          ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage2 ((pipelineReverseBytes.drop 0x5e8).take 136))) ∗
          ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
          rt.RuntimeCode ∗
          codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
          rt.Chan nCh1Mu nCh1Seq addrCh1 addrCh1Buf 4 (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1) ∗
          rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
          singleThread (.own 1) ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          ghostHalf (Extra := Extra) γs1 0 ∗
          ghostHalf (Extra := Extra) γr1 0 ∗
          ghostHalf (Extra := Extra) γs2 0 ∗
          ghostHalf (Extra := Extra) γr2 0 ∗
          ptsToBytes (sp0 - 0x50#64 - 32#64) (.own 1) stk32 ∗
          ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) m0 ∗
          ptsToBytes addrData (.own 1) data ∗
          ptsToBytes addrCtx (.own 1) (List.replicate 24 0#8) ∗
          ptsToBytes addrWork (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes addrStack1 (.own 1) (List.replicate 8192 0#8) ∗
          ptsToBytes addrStack2 (.own 1) (List.replicate 8192 0#8) ∗
          ptsToBytes addrOut (.own 1) (List.replicate 65536 0#8) ∗
          ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr ∗
          ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0x5c#64) := by
  let sp1 := sp0 - 0x50#64
  mt_start as ⟨#hSt1, ⟨#hSt2, ⟨#hMain, ⟨#hRt, ⟨#hRev, ⟨#hCh1, ⟨#hCh2,
    ⟨hSingle, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hGs1, ⟨hGr1, ⟨hGs2, ⟨hGr2,
    ⟨hStk32, ⟨hMsg, ⟨hData, ⟨hCtx, ⟨hWork, ⟨hWStk1, ⟨hWStk2, ⟨hOut,
    ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0x5c..+0x78: adrp+add x1=g_ctx, x8=g_work, x0=stage1_fn, x2=g_stack1+8192
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x5c) (rd := .x1) (target := addrCtx) (rb := rb) hreal (by decide))
  mt_frame; mt_intro hR
  let rb1 := rb.writeReg64 .x1 addrCtx
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x64) (rd := .x8) (target := addrWork) (rb := rb1) hreal (by decide))
  mt_frame; mt_intro hR
  let rb2 := rb1.writeReg64 .x8 addrWork
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x6c) (rd := .x0) (target := addrStage1) (rb := rb2) hreal (by decide))
  mt_frame; mt_intro hR
  let rb3 := rb2.writeReg64 .x0 addrStage1
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x74) (rd := .x2) (target := addrStack1Top) (rb := rb3) hreal (by decide))
  mt_frame; mt_intro hR
  let rb4 := rb3.writeReg64 .x2 addrStack1Top
  -- +0x7c: stp x20, x8, [x1]; +0x80: str x19, [x1, #0x10]
  mt_apply (entails_cut_pipe (ptsToBytes_split_24 (Extra := Extra) addrCtx (.own 1) (List.replicate 24 0#8) (by simp)))
  mt_splitl [hCtx]; · mt_exact hCtx
  mt_intro ⟨%c0, ⟨%c1, ⟨%c2, ⟨hCtx0, ⟨hCtx8, hCtx10⟩⟩⟩⟩⟩
  have hcw7c := cmain_cw (Extra := Extra) hreal (off := 0x7c) (by decide) (by decide) (by decide) (w := 0xa9002034#32) (by decide)
  mt_apply (entails_cut_pipe hcw7c); mt_splitl []; · mt_exact hMain
  mt_intro #hW7c
  have hst_ctx0 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
    (pc := addrCMain + 0x7c#64) (ea := addrCtx) (off := 0#64) (word := 0xa9002034#32)
    (old1 := c0) (old2 := c1) (rn := .x1) (rt1 := .x20) (rt2 := .x8) (rb := rb4) (r := none)
    (by decide) (by decide) (fun h => by cases h) rfl
  mt_apply (wpStop_one_step_pipe hst_ctx0); mt_splitl [hR, hEx, hCtx0, hCtx8]; · mt_frame
  mt_intro ⟨hR, ⟨hEx, ⟨hCtx0, hCtx8⟩⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0x7c#64 + 4#64 = addrCMain + 0x80#64))
  have hcw80 := cmain_cw (Extra := Extra) hreal (off := 0x80) (by decide) (by decide) (by decide) (w := 0xf9000833#32) (by decide)
  mt_apply (entails_cut_pipe hcw80); mt_splitl []; · mt_exact hMain
  mt_intro #hW80
  have hst_ctx2 := wpOneStep_str64_off (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
    (pc := addrCMain + 0x80#64) (ea := addrCtx + 16#64) (off := 16#64) (word := 0xf9000833#32)
    (old := c2) (rn := .x1) (rt := .x19) (rb := rb4) (r := none)
    (by decide) (by decide) (fun h => by cases h) rfl
  mt_apply (wpStop_one_step_pipe hst_ctx2); mt_splitl [hR, hEx, hCtx10]; · mt_frame
  mt_intro ⟨hR, ⟨hEx, hCtx10⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0x80#64 + 4#64 = addrCMain + 0x84#64))
  rw [show rb4.readReg64 .x20 = addrData from hx20,
      show rb4.readReg64 .x8 = addrWork from rfl,
      show rb4.readReg64 .x19 = BitVec.ofNat 64 data.length from hx19]
  -- Split g_data in half (.own (1/2) each) and g_work into data.length prefix
  rw [ptsToBytes_split_half addrData data]
  mt_cases hData as ⟨hData1, hData2⟩
  rw [ptsToBytes_split_prefix addrWork (.own 1) (List.replicate 65536 0#8) data.length
      (by rw [List.length_replicate]; exact hlen_le) (by rw [List.length_replicate]; decide)]
  mt_cases hWork as ⟨hWork1, _⟩
  -- +0x84: bl mt_spawn (stage1_fn)
  mt_apply (cmain_call (Extra := Extra) (off := 0x84) (sym := "mt_spawn") (targetPc := addrSpawn) (rb := rb4)
    hreal (by decide) (by decide) (by decide) (by decide) (by decide) pl_sym_spawn)
  mt_frame; mt_intro hR
  let rbCall1 : MachineRegs := { rb4 with x30 := addrCMain + 0x88#64 }
  have hst1_sub : addrStack1Top - BitVec.ofNat 64 8192 = addrStack1 := by decide
  mt_apply (rt.spawn_spec_ret (stop := stop) (tid := mainTid) (E := ⊤)
    (fn := addrStage1) (arg := addrCtx) (stackTop := addrStack1Top)
    (stackSize := 8192) (stackBytes := List.replicate 8192 0#8)
    (rb := rbCall1) (r := none) (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    (P_child := iprop(ownMtFrag (atTid mainTid (fragCodeAt addrStage1 ((pipelineReverseBytes.drop 0x50c).take 220))) ∗
                      rt.RuntimeCode ∗
                      codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
                      rt.Chan nCh1Mu nCh1Seq addrCh1 addrCh1Buf 4 (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1) ∗
                      ghostHalf (Extra := Extra) γs1 0 ∗
                      ptsTo64 addrCtx (.own 1) addrData ∗
                      ptsTo64 (addrCtx + 8#64) (.own 1) addrWork ∗
                      ptsTo64 (addrCtx + 16#64) (.own 1) (BitVec.ofNat 64 data.length) ∗
                      ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
                      ptsToBytes addrWork (.own 1) ((List.replicate 65536 0#8).take data.length)))
    (F := iprop(ownMtFrag (atTid mainTid (fragCodeAt addrStage2 ((pipelineReverseBytes.drop 0x5e8).take 136))) ∗
                ownMtFrag (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
                rt.RuntimeCode ∗
                codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
                rt.Chan nCh1Mu nCh1Seq addrCh1 addrCh1Buf 4 (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1) ∗
                rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
                ghostHalf (Extra := Extra) γr1 0 ∗
                ghostHalf (Extra := Extra) γs2 0 ∗
                ghostHalf (Extra := Extra) γr2 0 ∗
                ptsToBytes (sp1 - 32#64) (.own 1) stk32 ∗
                ptsToMsg (sp1 + 8#64) (.own 1) m0 ∗
                ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
                ptsToBytes addrStack2 (.own 1) (List.replicate 8192 0#8) ∗
                ptsToBytes addrOut (.own 1) (List.replicate 65536 0#8) ∗
                ptsTo64 (sp1 + 0x20#64) (.own 1) retAddr ∗ ptsTo64 (sp1 + 0x28#64) (.own 1) s23 ∗
                ptsTo64 (sp1 + 0x30#64) (.own 1) s22 ∗ ptsTo64 (sp1 + 0x38#64) (.own 1) s21 ∗
                ptsTo64 (sp1 + 0x40#64) (.own 1) s20 ∗ ptsTo64 (sp1 + 0x48#64) (.own 1) s19 ∗
                (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr)))
    (by decide) (by decide) (by decide) (by rw [List.length_replicate])
    rfl rfl rfl (by decide)
    (fun rb5 hpcr5 => by
      change iprop(_ ∗ _) ⊢ wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0x88#64)
      mt_start as ⟨#hMulti, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hEr, hF⟩⟩⟩⟩⟩⟩⟩
      mt_cases hF as ⟨#hSt2, ⟨#hMain, ⟨#hRt, ⟨#hRev, ⟨#hCh1, ⟨#hCh2,
        ⟨hGr1, ⟨hGs2, ⟨hGr2, ⟨hStk32, ⟨hMsg, ⟨hData2, ⟨hWStk2, ⟨hOut,
        ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      have h5_sp  : rb5.sp = sp1 := by rw [hpcr5.sp_eq]; exact hsp
      have h5_x19 : rb5.x19 = BitVec.ofNat 64 data.length := by rw [hpcr5.x19_eq]; exact hx19
      have h5_x21 : rb5.x21 = addrCh2 := by rw [hpcr5.x21_eq]; exact hx21
      -- +0x88..+0x98: adrp+add x0=stage2_fn, x2=g_stack2+8192; mov x1, xzr
      mt_apply (cmain_adrp (Extra := Extra) (off := 0x88) (rd := .x0) (target := addrStage2) (rb := rb5) hreal (by decide))
      mt_frame; mt_intro hR
      let rb6 := rb5.writeReg64 .x0 addrStage2
      mt_apply (cmain_adrp (Extra := Extra) (off := 0x90) (rd := .x2) (target := addrStack2Top) (rb := rb6) hreal (by decide))
      mt_frame; mt_intro hR
      let rb7 := rb6.writeReg64 .x2 addrStack2Top
      let rb8 := rb7.writeReg64 .x1 (rb7.readReg64 .xzr)
      mt_apply (cmain_pure (Extra := Extra) (off := 0x98) (w := 0xaa1f03e1#32) (pc' := addrCMain + 0x9c#64) (rb := rb7) (rb' := rb8)
        hreal (by decide) (by decide) (by decide) (by decide)
        (by rw [evalPure_mov_gpr _ _ .x1 .xzr rb7 (by decide), show addrCMain + 0x98#64 + 4#64 = addrCMain + 0x9c#64 by decide]))
      mt_frame; mt_intro hR
      -- +0x9c: bl mt_spawn (stage2_fn)
      mt_apply (cmain_call (Extra := Extra) (off := 0x9c) (sym := "mt_spawn") (targetPc := addrSpawn) (rb := rb8)
        hreal (by decide) (by decide) (by decide) (by decide) (by decide) pl_sym_spawn)
      mt_frame; mt_intro hR
      let rbCall2 : MachineRegs := { rb8 with x30 := addrCMain + 0xa0#64 }
      have hst2_sub : addrStack2Top - BitVec.ofNat 64 8192 = addrStack2 := by decide
      mt_apply (rt.spawn_spec_ret (stop := stop) (tid := mainTid) (E := ⊤)
        (fn := addrStage2) (arg := 0#64) (stackTop := addrStack2Top)
        (stackSize := 8192) (stackBytes := List.replicate 8192 0#8)
        (rb := rbCall2) (r := none) (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
        (P_child := iprop(ownMtFrag (atTid mainTid (fragCodeAt addrStage2 ((pipelineReverseBytes.drop 0x5e8).take 136))) ∗
                          rt.RuntimeCode ∗
                          codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
                          rt.Chan nCh1Mu nCh1Seq addrCh1 addrCh1Buf 4 (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1) ∗
                          rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
                          ghostHalf (Extra := Extra) γr1 0 ∗
                          ghostHalf (Extra := Extra) γs2 0))
        (F := iprop(ownMtFrag (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
                    rt.RuntimeCode ∗
                    rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2) ∗
                    ptsToBytes (sp1 - 32#64) (.own 1) stk32 ∗
                    ptsToMsg (sp1 + 8#64) (.own 1) m0 ∗
                    ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
                    ptsToBytes addrOut (.own 1) (List.replicate 65536 0#8) ∗
                    ghostHalf (Extra := Extra) γr2 0 ∗
                    ptsTo64 (sp1 + 0x20#64) (.own 1) retAddr ∗ ptsTo64 (sp1 + 0x28#64) (.own 1) s23 ∗
                    ptsTo64 (sp1 + 0x30#64) (.own 1) s22 ∗ ptsTo64 (sp1 + 0x38#64) (.own 1) s21 ∗
                    ptsTo64 (sp1 + 0x40#64) (.own 1) s20 ∗ ptsTo64 (sp1 + 0x48#64) (.own 1) s19 ∗
                    (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr)))
        (by decide) (by decide) (by decide) (by rw [List.length_replicate])
        rfl rfl rfl (by decide)
        (fun rb9 hpcr9 => by
          change iprop(_ ∗ _) ⊢ wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0xa0#64)
          mt_start as ⟨_, ⟨hR, ⟨hEx, ⟨_, ⟨_, ⟨_, ⟨#hEr, hF⟩⟩⟩⟩⟩⟩⟩
          mt_cases hF as ⟨#hMain, ⟨#hRt, ⟨#hCh2, ⟨hStk32, ⟨hMsg, ⟨hData2, ⟨hOut, ⟨hGr2,
            ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
          mt_apply (c_main_after_spawns rt (γs2 := γs2) (γr2 := γr2) (sp0 := sp0) (retAddr := retAddr)
            (s20 := s20) (s19 := s19) (s22 := s22) (s21 := s21) (s23 := s23)
            (data := data) (stk32 := stk32) (m0 := m0) (rb := rb9)
            hreal hsp0_16 hlen_le hstk_len
            (by rw [hpcr9.sp_eq]; exact h5_sp)
            (by rw [hpcr9.x19_eq]; exact h5_x19)
            (by rw [hpcr9.x21_eq]; exact h5_x21))
          mt_frame)
        (fun childTid childRb stackBytes' _ _ hsp' _ hlen' => by
          mt_start as ⟨#hRetChild, ⟨⟨#hSt2', ⟨#hRt', ⟨#hRev', ⟨#hCh1', ⟨#hCh2', ⟨hGr1', hGs2'⟩⟩⟩⟩⟩⟩,
            ⟨_, ⟨hStk', ⟨hCR', ⟨hCEx', ⟨_, ⟨_, ⟨_, #hEr'⟩⟩⟩⟩⟩⟩⟩⟩⟩
          rw [ptsToBytes_split_prefix _ _ stackBytes' 8048 (by omega) (by omega),
              show addrStack2Top - BitVec.ofNat 64 8192 + BitVec.ofNat 64 8048 = addrStack2Top - 144#64 by decide]
          mt_cases hStk' as ⟨_, hStkTop⟩
          mt_apply (stage2_fn_spec rt (stop := stop) (tid := childTid) (data := data)
            (stkBs := stackBytes'.drop 8048) (γs1 := γs1) (γr1 := γr1) (γs2 := γs2) (γr2 := γr2)
            (rb := childRb) (by simp [hlen']) hsp')
          mt_frame))
      mt_splitl []; · mt_exact hRt
      mt_splitl []; · mt_apply (BI.or_intro_r (P := singleThread (Extra := Extra) (.own 1)) (Q := multiThreaded)); mt_exact hMulti
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hTp]; · mt_exact hTp
      mt_splitl [hSas]; · mt_exact hSas
      mt_splitl [hSm]; · mt_exact hSm
      mt_splitl []; · mt_exact hEr
      mt_splitl [hWStk2]; · rw [hst2_sub]; mt_exact hWStk2
      mt_splitl [hGr1, hGs2]; · mt_frame
      mt_frame)
    (fun childTid childRb stackBytes' _ hx0' hsp' _ hlen' => by
      mt_start as ⟨#hRetChild, ⟨⟨#hSt1', ⟨#hRt', ⟨#hRev', ⟨#hCh1', ⟨hGs1', ⟨hCtx0', ⟨hCtx8', ⟨hCtx10', ⟨hData1', hWork1'⟩⟩⟩⟩⟩⟩⟩⟩⟩,
        ⟨_, ⟨hStk', ⟨hCR', ⟨hCEx', ⟨_, ⟨_, ⟨_, #hEr'⟩⟩⟩⟩⟩⟩⟩⟩⟩
      rw [ptsToBytes_split_prefix _ _ stackBytes' 8032 (by omega) (by omega),
          show addrStack1Top - BitVec.ofNat 64 8192 + BitVec.ofNat 64 8032 = addrStack1Top - 160#64 by decide]
      mt_cases hStk' as ⟨_, hStkTop⟩
      mt_apply (stage1_fn_spec rt (stop := stop) (tid := childTid) (data := data)
        (workBs := (List.replicate 65536 0#8).take data.length) (stkBs := stackBytes'.drop 8032)
        (γs1 := γs1) (γr1 := γr1) (rb := childRb) hlen_le
        (by rw [List.length_take, List.length_replicate]; exact Nat.min_eq_left hlen_le)
        (by rw [List.length_drop, hlen']) hx0' hsp')
      mt_frame))
  mt_splitl []; · mt_exact hRt
  mt_splitl [hSingle]; · mt_apply (BI.or_intro_l (P := singleThread (Extra := Extra) (.own 1)) (Q := multiThreaded)); mt_exact hSingle
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl []; · mt_exact hEr
  mt_splitl [hWStk1]; · rw [hst1_sub]; mt_exact hWStk1
  mt_splitl [hGs1, hCtx0, hCtx8, hCtx10, hData1, hWork1]; · mt_frame
  mt_frame

private theorem c_main_init_chans {stop : MtState → List Arm64.Effect → Prop}
    {sp0 retAddr s20 s19 s22 s21 s23 : BitVec 64}
    {data stk32 : List (BitVec 8)} {m0 : MtMsg} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice c_mainAtom pl ((pipelineReverseBytes.drop 0x670).take 348) = true)
    (hsp0_16 : sp0.toNat % 16 = 0) (hlen_le : data.length ≤ 65536) (hstk_len : stk32.length = 32)
    (hsp : rb.sp = sp0 - 0x50#64)
    (hx0 : rb.x0 = BitVec.ofNat 64 data.length)
    (hx20 : rb.x20 = addrData) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage1 ((pipelineReverseBytes.drop 0x50c).take 220))) ∗
          ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage2 ((pipelineReverseBytes.drop 0x5e8).take 136))) ∗
          ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
          rt.RuntimeCode ∗
          codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
          singleThread (.own 1) ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          ptsToBytes (sp0 - 0x50#64 - 32#64) (.own 1) stk32 ∗
          ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) m0 ∗
          ptsToBytes addrCh1 (.own 1) (List.replicate 40 0#8) ∗
          ptsToBytes addrCh2 (.own 1) (List.replicate 40 0#8) ∗
          ptsToBytes addrData (.own 1) data ∗
          ptsToBytes addrCh1Buf (.own 1) (List.replicate 96 0#8) ∗
          ptsToBytes addrCh2Buf (.own 1) (List.replicate 96 0#8) ∗
          ptsToBytes addrCtx (.own 1) (List.replicate 24 0#8) ∗
          ptsToBytes addrWork (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes addrStack1 (.own 1) (List.replicate 8192 0#8) ∗
          ptsToBytes addrStack2 (.own 1) (List.replicate 8192 0#8) ∗
          ptsToBytes addrOut (.own 1) (List.replicate 65536 0#8) ∗
          ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr ∗
          ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (addrCMain + 0x24#64) := by
  mt_start as ⟨#hSt1, ⟨#hSt2, ⟨#hMain, ⟨#hRt, ⟨#hRev,
    ⟨hSingle, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hStk32, ⟨hMsg,
    ⟨hCh1, ⟨hCh2, ⟨hData, ⟨hCh1Buf, ⟨hCh2Buf, ⟨hCtx, ⟨hWork, ⟨hWStk1, ⟨hWStk2, ⟨hOut,
    ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0x24: mov x19, x0; +0x28..+0x3c: mt_chan_init(&g_ch1, g_ch1_buf, 4)
  let rb1 := rb.writeReg64 .x19 (rb.readReg64 .x0)
  mt_apply (cmain_pure (Extra := Extra) (off := 0x24) (w := 0xaa0003f3#32) (pc' := addrCMain + 0x28#64) (rb := rb) (rb' := rb1)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_mov_gpr _ _ .x19 .x0 rb (by decide), show addrCMain + 0x24#64 + 4#64 = addrCMain + 0x28#64 by decide]))
  mt_frame; mt_intro hR
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x28) (rd := .x0) (target := addrCh1) (rb := rb1) hreal (by decide))
  mt_frame; mt_intro hR
  let rb2 := rb1.writeReg64 .x0 addrCh1
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x30) (rd := .x1) (target := addrCh1Buf) (rb := rb2) hreal (by decide))
  mt_frame; mt_intro hR
  let rb3 := rb2.writeReg64 .x1 addrCh1Buf
  let rb4 := rb3.writeReg64 .x2 ((((4#16 : BitVec 16).zeroExtend 64 <<< 0).truncate 32).zeroExtend 64)
  mt_apply (cmain_pure (Extra := Extra) (off := 0x38) (w := 0x52800082#32) (pc' := addrCMain + 0x3c#64) (rb := rb3) (rb' := rb4)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_movz32 _ _ .x2 4#16 0 rb3 (by decide), show addrCMain + 0x38#64 + 4#64 = addrCMain + 0x3c#64 by decide]))
  mt_frame; mt_intro hR
  mt_apply (cmain_call (Extra := Extra) (off := 0x3c) (sym := "mt_chan_init") (targetPc := addrChanInit) (rb := rb4)
    hreal (by decide) (by decide) (by decide) (by decide) (by decide) pl_sym_chanInit)
  mt_frame; mt_intro hR
  let rbCall1 : MachineRegs := { rb4 with x30 := addrCMain + 0x40#64 }
  mt_apply (rt.chan_init_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (pc := addrChanInit) (ch := addrCh1) (buf := addrCh1Buf) (cap := 4)
    (bs := List.replicate 40 0#8) (rb := rbCall1) (r := none) (F := iprop(emp))
    rfl rfl rfl (show ((((4#16 : BitVec 16).zeroExtend 64 <<< 0).truncate 32).zeroExtend 64).truncate 32 = 4#32 by decide) (by simp))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hCh1]; · mt_exact hCh1
  mt_splitl []; · mt_frame
  mt_intro hR hEx hCh1Init _
  rw [show rbCall1.x30 = addrCMain + 0x40#64 from rfl]
  -- Allocate g_ch1 invariant (γs1, γr1) via sealed rt.chan_alloc
  mt_apply (entails_cut_pipe (pipeUserGhost_alloc_fupd (Extra := Extra) ⊤ addrWork data true)); mt_splitl []; · mt_frame
  mt_intro hUG1a; mt_mod hUG1a as hUG1; mt_cases hUG1 as ⟨%γs1, ⟨%γr1, ⟨hUG1_0, ⟨hGs1, hGr1⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (rt.chan_alloc nCh1Mu nCh1Seq ⊤ (ch := addrCh1) (buf := addrCh1Buf) (cap := 4)
    (bufBs := List.replicate 96 0#8) (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1)
    nCh1_disj (by decide) (by decide) (by decide) (by decide) (by simp)))
  mt_splitl [hCh1Init, hCh1Buf, hUG1_0]; · mt_frame
  mt_intro hCh1A; mt_mod hCh1A as hCh1S
  mt_apply (entails_cut_pipe (BIBase.Entails.rfl (P := rt.Chan nCh1Mu nCh1Seq addrCh1 addrCh1Buf 4 (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1))))
  mt_splitl [hCh1S]; · mt_exact hCh1S
  mt_intro #hCh1Inv
  -- +0x40..+0x58: mt_chan_init(&g_ch2, g_ch2_buf, 4)
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x40) (rd := .x21) (target := addrCh2) (rb := rbCall1) hreal (by decide))
  mt_frame; mt_intro hR
  let rb5 := rbCall1.writeReg64 .x21 addrCh2
  mt_apply (cmain_adrp (Extra := Extra) (off := 0x48) (rd := .x1) (target := addrCh2Buf) (rb := rb5) hreal (by decide))
  mt_frame; mt_intro hR
  let rb6 := rb5.writeReg64 .x1 addrCh2Buf
  let rb7 := rb6.writeReg64 .x0 (rb6.readReg64 .x21)
  mt_apply (cmain_pure (Extra := Extra) (off := 0x50) (w := 0xaa1503e0#32) (pc' := addrCMain + 0x54#64) (rb := rb6) (rb' := rb7)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_mov_gpr _ _ .x0 .x21 rb6 (by decide), show addrCMain + 0x50#64 + 4#64 = addrCMain + 0x54#64 by decide]))
  mt_frame; mt_intro hR
  let rb8 := rb7.writeReg64 .x2 ((((4#16 : BitVec 16).zeroExtend 64 <<< 0).truncate 32).zeroExtend 64)
  mt_apply (cmain_pure (Extra := Extra) (off := 0x54) (w := 0x52800082#32) (pc' := addrCMain + 0x58#64) (rb := rb7) (rb' := rb8)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_movz32 _ _ .x2 4#16 0 rb7 (by decide), show addrCMain + 0x54#64 + 4#64 = addrCMain + 0x58#64 by decide]))
  mt_frame; mt_intro hR
  mt_apply (cmain_call (Extra := Extra) (off := 0x58) (sym := "mt_chan_init") (targetPc := addrChanInit) (rb := rb8)
    hreal (by decide) (by decide) (by decide) (by decide) (by decide) pl_sym_chanInit)
  mt_frame; mt_intro hR
  let rbCall2 : MachineRegs := { rb8 with x30 := addrCMain + 0x5c#64 }
  mt_apply (rt.chan_init_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (pc := addrChanInit) (ch := addrCh2) (buf := addrCh2Buf) (cap := 4)
    (bs := List.replicate 40 0#8) (rb := rbCall2) (r := none) (F := iprop(emp))
    rfl rfl rfl (show ((((4#16 : BitVec 16).zeroExtend 64 <<< 0).truncate 32).zeroExtend 64).truncate 32 = 4#32 by decide) (by simp))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hCh2]; · mt_exact hCh2
  mt_splitl []; · mt_frame
  mt_intro hR hEx hCh2Init _
  rw [show rbCall2.x30 = addrCMain + 0x5c#64 from rfl]
  -- Allocate g_ch2 invariant (γs2, γr2) via sealed rt.chan_alloc
  mt_apply (entails_cut_pipe (pipeUserGhost_alloc_fupd (Extra := Extra) ⊤ addrWork data false)); mt_splitl []; · mt_frame
  mt_intro hUG2a; mt_mod hUG2a as hUG2; mt_cases hUG2 as ⟨%γs2, ⟨%γr2, ⟨hUG2_0, ⟨hGs2, hGr2⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (rt.chan_alloc nCh2Mu nCh2Seq ⊤ (ch := addrCh2) (buf := addrCh2Buf) (cap := 4)
    (bufBs := List.replicate 96 0#8) (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2)
    nCh2_disj (by decide) (by decide) (by decide) (by decide) (by simp)))
  mt_splitl [hCh2Init, hCh2Buf, hUG2_0]; · mt_frame
  mt_intro hCh2A; mt_mod hCh2A as hCh2S
  mt_apply (entails_cut_pipe (BIBase.Entails.rfl (P := rt.Chan nCh2Mu nCh2Seq addrCh2 addrCh2Buf 4 (pipeUserGhost (Extra := Extra) addrWork data false γs2 γr2))))
  mt_splitl [hCh2S]; · mt_exact hCh2S
  mt_intro #hCh2Inv
  mt_apply (c_main_spawn_both rt (γs1 := γs1) (γr1 := γr1) (γs2 := γs2) (γr2 := γr2)
    (sp0 := sp0) (retAddr := retAddr) (s20 := s20) (s19 := s19) (s22 := s22) (s21 := s21) (s23 := s23)
    (data := data) (stk32 := stk32) (m0 := m0) (rb := rbCall2)
    hreal hsp0_16 hlen_le hstk_len hsp hx0 hx20 rfl)
  mt_frame

/-! ## 6. `c_main` Prologue (`+0x00..+0x20`) & Public Parametric `c_main_spec` -/

/-- End-to-end `MtWpUnified` specification for `c_main` in `pipeline_reverse_c.elf`, proved
    parametrically over any abstract `rt : MiniThreadRTIface Extra pipeAddrs`. -/
public theorem c_main_spec {stop : MtState → List Arm64.Effect → Prop}
    {rb : MachineRegs} {stdin stkBs : List (BitVec 8)}
    (hsp_16 : rb.sp.toNat % 16 = 0) (hstk_len : stkBs.length = 112) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage1 ((pipelineReverseBytes.drop 0x50c).take 220))) ∗
          ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage2 ((pipelineReverseBytes.drop 0x5e8).take 136))) ∗
          ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrCMain ((pipelineReverseBytes.drop 0x670).take 348))) ∗
          rt.RuntimeCode ∗
          codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
          singleThread (.own 1) ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          ownMtFrag (atTid mainTid (fragStdin stdin)) ∗
          ptsToBytes (rb.sp - 112#64) (.own 1) stkBs ∗
          ptsToBytes addrCh1 (.own 1) (List.replicate 40 0#8) ∗
          ptsToBytes addrCh2 (.own 1) (List.replicate 40 0#8) ∗
          ptsToBytes addrData (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes addrCh1Buf (.own 1) (List.replicate 96 0#8) ∗
          ptsToBytes addrCh2Buf (.own 1) (List.replicate 96 0#8) ∗
          ptsToBytes addrCtx (.own 1) (List.replicate 24 0#8) ∗
          ptsToBytes addrWork (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes addrStack1 (.own 1) (List.replicate 8192 0#8) ∗
          ptsToBytes addrStack2 (.own 1) (List.replicate 8192 0#8) ∗
          ptsToBytes addrOut (.own 1) (List.replicate 65536 0#8) ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ addrCMain := by
  have hreal := cmain_real_ok
  let sp0 := rb.sp
  let sp1 := sp0 - 0x50#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp_16 (by decide)
  have hstk_split := ptsToBytes_split_prefix (Extra := Extra) (sp0 - 112#64) (.own 1) stkBs 32 (by omega) (by omega)
  rw [show rb.sp - 112#64 = sp0 - 112#64 from rfl, hstk_split,
      show sp0 - 112#64 = sp1 - 32#64 by dsimp only [sp1]; bv_omega,
      show (sp1 - 32#64) + 32#64 = sp1 by bv_omega]
  mt_start as ⟨#hSt1, ⟨#hSt2, ⟨#hMain, ⟨#hRt, ⟨#hRev,
    ⟨hSingle, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hIn, ⟨⟨hStk32, hFrame⟩,
    ⟨hCh1, ⟨hCh2, ⟨hData, ⟨hCh1Buf, ⟨hCh2Buf, ⟨hCtx, ⟨hWork, ⟨hWStk1, ⟨hWStk2, ⟨hOut, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_frame80 (Extra := Extra) (sp := sp1) (bs := stkBs.drop 32) (by simp [hstk_len])))
  mt_splitl [hFrame]; · mt_exact hFrame
  mt_intro ⟨%m0, ⟨%v4, ⟨%v5, ⟨%v6, ⟨%v7, ⟨%v8, ⟨%v9, ⟨hMsg, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, hS48⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0x00: sub sp, sp, #0x50
  mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain = addrCMain + BitVec.ofNat 64 0))
  let rb1 := rb.writeReg64 .sp (rb.readReg64 .sp - (0x50#12 : BitVec 12).zeroExtend 64)
  mt_apply (cmain_pure (Extra := Extra) (off := 0) (w := 0xd10143ff#32) (pc' := addrCMain + 4#64) (rb := rb) (rb' := rb1)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_sub_imm64 _ _ .sp .sp 0x50#12 rb (by decide), show addrCMain + BitVec.ofNat 64 0 + 4#64 = addrCMain + 4#64 by decide]))
  mt_frame; mt_intro hR
  -- +0x04: stp x20, x19, [sp, #0x40]
  have hcw04 := cmain_cw (Extra := Extra) hreal (off := 4) (by decide) (by decide) (by decide) (w := 0xa9044ff4#32) (by decide)
  mt_apply (entails_cut_pipe hcw04); mt_splitl []; · mt_exact hMain
  mt_intro #hW04
  have hst04 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
    (pc := addrCMain + 4#64) (ea := sp1 + 0x40#64) (off := 0x40#64) (word := 0xa9044ff4#32)
    (old1 := v8) (old2 := v9) (rn := .sp) (rt1 := .x20) (rt2 := .x19) (rb := rb1) (r := none)
    (by decide) (by decide) (fun _ => hsp1_16) rfl
  rw [show sp1 + 0x40#64 + 8#64 = sp1 + 0x48#64 by bv_omega] at hst04
  mt_apply (wpStop_one_step_pipe hst04); mt_splitl [hR, hEx, hS40, hS48]; · mt_frame
  mt_intro ⟨hR, ⟨hEx, ⟨hS40, hS48⟩⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 4#64 + 4#64 = addrCMain + 8#64))
  -- +0x08..+0x14: adrp+add x20=g_data; mov x0, x20; mov w1, #0x10000
  mt_apply (cmain_adrp (Extra := Extra) (off := 8) (rd := .x20) (target := addrData) (rb := rb1) hreal (by decide))
  mt_frame; mt_intro hR
  let rb2 := rb1.writeReg64 .x20 addrData
  let rb3 := rb2.writeReg64 .x0 (rb2.readReg64 .x20)
  mt_apply (cmain_pure (Extra := Extra) (off := 0x10) (w := 0xaa1403e0#32) (pc' := addrCMain + 0x14#64) (rb := rb2) (rb' := rb3)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_mov_gpr _ _ .x0 .x20 rb2 (by decide), show addrCMain + 0x10#64 + 4#64 = addrCMain + 0x14#64 by decide]))
  mt_frame; mt_intro hR
  let rb4 := rb3.writeReg64 .x1 ((((1#16 : BitVec 16).zeroExtend 64 <<< 16).truncate 32).zeroExtend 64)
  mt_apply (cmain_pure (Extra := Extra) (off := 0x14) (w := 0x52a00021#32) (pc' := addrCMain + 0x18#64) (rb := rb3) (rb' := rb4)
    hreal (by decide) (by decide) (by decide) (by decide)
    (by rw [evalPure_movz32 _ _ .x1 1#16 16 rb3 (by decide), show addrCMain + 0x14#64 + 4#64 = addrCMain + 0x18#64 by decide]))
  mt_frame; mt_intro hR
  -- +0x18: stp x30, x23, [sp, #0x20]; +0x1c: stp x22, x21, [sp, #0x30]
  have hcw18 := cmain_cw (Extra := Extra) hreal (off := 0x18) (by decide) (by decide) (by decide) (w := 0xa9025ffe#32) (by decide)
  mt_apply (entails_cut_pipe hcw18); mt_splitl []; · mt_exact hMain
  mt_intro #hW18
  have hst18 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
    (pc := addrCMain + 0x18#64) (ea := sp1 + 0x20#64) (off := 0x20#64) (word := 0xa9025ffe#32)
    (old1 := v4) (old2 := v5) (rn := .sp) (rt1 := .x30) (rt2 := .x23) (rb := rb4) (r := none)
    (by decide) (by decide) (fun _ => hsp1_16) rfl
  rw [show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega] at hst18
  mt_apply (wpStop_one_step_pipe hst18); mt_splitl [hR, hEx, hS20, hS28]; · mt_frame
  mt_intro ⟨hR, ⟨hEx, ⟨hS20, hS28⟩⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0x18#64 + 4#64 = addrCMain + 0x1c#64))
  have hcw1c := cmain_cw (Extra := Extra) hreal (off := 0x1c) (by decide) (by decide) (by decide) (w := 0xa90357f6#32) (by decide)
  mt_apply (entails_cut_pipe hcw1c); mt_splitl []; · mt_exact hMain
  mt_intro #hW1c
  have hst1c := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
    (pc := addrCMain + 0x1c#64) (ea := sp1 + 0x30#64) (off := 0x30#64) (word := 0xa90357f6#32)
    (old1 := v6) (old2 := v7) (rn := .sp) (rt1 := .x22) (rt2 := .x21) (rb := rb4) (r := none)
    (by decide) (by decide) (fun _ => hsp1_16) rfl
  rw [show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega] at hst1c
  mt_apply (wpStop_one_step_pipe hst1c); mt_splitl [hR, hEx, hS30, hS38]; · mt_frame
  mt_intro ⟨hR, ⟨hEx, ⟨hS30, hS38⟩⟩⟩
  mt_apply (wpStop_pc_eq_pipe (by decide : addrCMain + 0x1c#64 + 4#64 = addrCMain + 0x20#64))
  -- +0x20: bl mt_read_stdin_limit
  mt_apply (cmain_call (Extra := Extra) (off := 0x20) (sym := "mt_read_stdin_limit") (targetPc := addrReadStdin) (rb := rb4)
    hreal (by decide) (by decide) (by decide) (by decide) (by decide) pl_sym_readStdin)
  mt_frame; mt_intro hR
  let rbCall1 : MachineRegs := { rb4 with x30 := addrCMain + 0x24#64 }
  let data : List (BitVec 8) := stdin.take 65536
  have hdata_le : data.length ≤ 65536 := by dsimp only [data]; rw [List.length_take]; exact Nat.min_le_left _ _
  have hx1_read : rbCall1.x1 = 65536#64 :=
    show ((((1#16 : BitVec 16).zeroExtend 64 <<< 16).truncate 32).zeroExtend 64) = 65536#64 by decide
  have hread := rt.read_stdin_limit_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (buf := addrData) (rb := rbCall1)
    (rem := stdin) (oldBuf := List.replicate 65536 0#8) (limit := 65536) (r := none)
    rfl hx1_read (by rw [List.length_replicate]) (by decide) (by rw [List.length_replicate]; decide)
  dsimp only at hread
  mt_apply hread
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %rb5 %hp5 hR _ hData hEx
  rw [show rbCall1.x30 = addrCMain + 0x24#64 from rfl]
  rw [ptsToBytes_append addrData (.own 1) data _ (by rw [List.length_drop, List.length_replicate]; omega)]
  mt_cases hData as ⟨hData, _⟩
  mt_apply (c_main_init_chans rt (sp0 := sp0) (retAddr := rb.x30)
    (s20 := rb1.readReg64 .x20) (s19 := rb1.readReg64 .x19)
    (s22 := rb4.readReg64 .x22) (s21 := rb4.readReg64 .x21) (s23 := rb4.readReg64 .x23)
    (data := data) (stk32 := stkBs.take 32) (m0 := m0) (rb := rb5)
    hreal hsp_16 hdata_le (by simp [hstk_len])
    (by rw [hp5.1.sp_eq]; rfl) hp5.2 (by rw [hp5.1.x20_eq]; rfl))
  mt_frame

end MainProof

end CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse
