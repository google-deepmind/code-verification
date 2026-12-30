/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverseMemSteps

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.BV.FlagsCore
import ProofLib.Core.Pure.Bytes
import CaseStudies.MiniThreadRT.Proofs.Pure.Models

/-!
# Pipeline-Reverse Leaf Specs & Channel Protocol (`PipelineReverseHelpers`)

Untrusted proof helpers for `CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse`:
1. Generic post-index byte-copy loop (`copy_bytes_loop_spec`) and `reverse_bytes` (14 insns).
2. Higher-order Iris FIFO ownership-transfer protocol (`pipeUserGhost`, polymorphic in `Extra`)
   transferring exclusive 256-byte slices of `g_work` through `g_ch1` (`chunk.reverse`) and
   `g_ch2` (`chunk`).
-/

set_option autoImplicit false

namespace CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse

open Arm64 Arm64.Process AtomSep AtomSep.MtIris AtomSep.ObjLink
open Iris Iris.BI
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Runtime

/-! ## 1. Byte-Copy Loop & `reverse_bytes` Specifications -/

section LeafLoops

variable {Extra : Nat → Iris.GFunctor}

/-- Scratch register predicate for copy-loop registers (`x8..x12`). -/
@[expose] public def isScratchGpr : Reg → Bool
  | .x8 | .x9 | .x10 | .x11 | .x12 => true
  | _ => false

private theorem scratch_cases {r : Reg} (h : isScratchGpr r = true) :
    r = .x8 ∨ r = .x9 ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 := by
  cases r with
  | sp | xzr => cases h
  | gpr idx =>
    rcases idx with ⟨n, hn⟩
    match n, hn with
    | 8, _ => exact Or.inl rfl
    | 9, _ => exact Or.inr (Or.inl rfl)
    | 10, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 11, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 12, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _
    | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ => cases h

private theorem scratch_preserves_wr64 {rb : MachineRegs} {r : Reg} (v : BitVec 64)
    (h : isScratchGpr r = true) : PreservesCalleeRegs rb (rb.writeReg64 r v) := by
  rcases scratch_cases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem scratch_preserves_wr32 {rb : MachineRegs} {r : Reg} (v : BitVec 64)
    (h : isScratchGpr r = true) : PreservesCalleeRegs rb (rb.writeReg .W32 r v) := by
  rcases scratch_cases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem scratch_ne_sp {r : Reg} (h : isScratchGpr r = true) : r ≠ .sp := by
  cases r <;> simp [isScratchGpr] at h ⊢

private theorem scratch_ne_xzr {r : Reg} (h : isScratchGpr r = true) : r ≠ .xzr := by
  cases r <;> simp [isScratchGpr] at h ⊢

/-- Generic 4-instruction post-index byte-copy loop:
    `ldrb wt, [rSrc], #1; subs rCnt, rCnt, #1; strb wt, [rDst], #1; b.ne -12`.
    Used by both `stage1_fn` (`+006c..+0078`) and `c_main` (`+00e8..+00f4`). -/
public theorem copy_bytes_loop_spec {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {loopPc : BitVec 64}
    {wLdr wSub wStr wBne : BitVec 32} {rSrc rDst rCnt rTmp : Reg}
    (halign : loopPc.toNat % 4 = 0)
    (hdecLdr : Arm64.decode wLdr = some (.ldr .W32 .W8 false rTmp (.PostIndex rSrc 1#64)))
    (hdecSub : Arm64.decode wSub = some (.addSubImm .W64 .SUBS rCnt rCnt 1#12 false))
    (hdecStr : Arm64.decode wStr = some (.str .W8 rTmp (.PostIndex rDst 1#64)))
    (hdecBne : Arm64.decode wBne = some (.bCond .NE (-12#64)))
    (hs_scr : isScratchGpr rSrc = true) (hd_scr : isScratchGpr rDst = true)
    (hc_scr : isScratchGpr rCnt = true) (ht_scr : isScratchGpr rTmp = true)
    (h_ne_st : rSrc ≠ rTmp) (h_ne_sc : rSrc ≠ rCnt) (h_ne_sd : rSrc ≠ rDst)
    (h_ne_ct : rCnt ≠ rTmp) (h_ne_cd : rCnt ≠ rDst) (h_ne_dt : rDst ≠ rTmp)
    {src dst : BitVec 64} {dq : DFrac} {srcBs dstBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (hpos : 0 < srcBs.length) (hlen_eq : srcBs.length = dstBs.length) (hbound : srcBs.length < 2 ^ 64)
    (hsrc : rb.readReg64 rSrc = src) (hdst : rb.readReg64 rDst = dst)
    (hcnt : rb.readReg64 rCnt = BitVec.ofNat 64 srcBs.length) :
    iprop(codeWord (Extra := Extra) loopPc wLdr ∗
          codeWord (loopPc + 4#64) wSub ∗
          codeWord (loopPc + 8#64) wStr ∗
          codeWord (loopPc + 12#64) wBne ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes src dq srcBs ∗ ptsToBytes dst (.own 1) dstBs ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes src dq srcBs -∗ ptsToBytes dst (.own 1) srcBs -∗
            wpStop prog stop tid E (loopPc + 16#64))) ⊢
      wpStop prog stop tid E loopPc := by
  have hrSrc_nsp := scratch_ne_sp hs_scr
  have hrDst_nsp := scratch_ne_sp hd_scr
  have hrCnt_nsp := scratch_ne_sp hc_scr
  have hrTmp_nsp := scratch_ne_sp ht_scr
  have hrSrc_nz := scratch_ne_xzr hs_scr
  have hrDst_nz := scratch_ne_xzr hd_scr
  have hrCnt_nz := scratch_ne_xzr hc_scr
  have hrTmp_nz := scratch_ne_xzr ht_scr
  have hread_wr64_ne : ∀ (m : MachineRegs) (r1 r2 : Reg) (v : BitVec 64),
      isScratchGpr r1 = true → isScratchGpr r2 = true → r1 ≠ r2 →
      (m.writeReg64 r1 v).readReg64 r2 = m.readReg64 r2 := by
    intro m r1 r2 v h1 h2 hne
    rcases scratch_cases h1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases scratch_cases h2 with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | rfl
  have hread_wr32_ne : ∀ (m : MachineRegs) (r1 r2 : Reg) (v : BitVec 64),
      isScratchGpr r1 = true → isScratchGpr r2 = true → r1 ≠ r2 →
      (m.writeReg .W32 r1 v).readReg64 r2 = m.readReg64 r2 := by
    intro m r1 r2 v h1 h2 hne
    rcases scratch_cases h1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases scratch_cases h2 with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | rfl
  have hread_wr32_self : ∀ (m : MachineRegs) (r1 : Reg) (v : BitVec 64),
      isScratchGpr r1 = true →
      (m.writeReg .W32 r1 v).readReg64 r1 = (v.truncate 32).zeroExtend 64 := by
    intro m r1 v h1
    rcases scratch_cases h1 with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hread_wr64_self : ∀ (m : MachineRegs) (r1 : Reg) (v : BitVec 64),
      isScratchGpr r1 = true → (m.writeReg64 r1 v).readReg64 r1 = v := by
    intro m r1 v h1
    rcases scratch_cases h1 with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hwr64_pstate : ∀ (m : MachineRegs) (r1 : Reg) (v : BitVec 64),
      isScratchGpr r1 = true → (m.writeReg64 r1 v).pstate = m.pstate := by
    intro m r1 v h1
    rcases scratch_cases h1 with rfl | rfl | rfl | rfl | rfl <;> rfl
  have haux : ∀ (sBs dBs : List (BitVec 8)) (sAddr dAddr : BitVec 64) (rb0 : MachineRegs) (r0 : ExclRes),
      0 < sBs.length → sBs.length = dBs.length → sBs.length < 2 ^ 64 →
      rb0.readReg64 rSrc = sAddr → rb0.readReg64 rDst = dAddr →
      rb0.readReg64 rCnt = BitVec.ofNat 64 sBs.length →
      iprop(codeWord (Extra := Extra) loopPc wLdr ∗
            codeWord (loopPc + 4#64) wSub ∗
            codeWord (loopPc + 8#64) wStr ∗
            codeWord (loopPc + 12#64) wBne ∗
            erasedTrace ∗ regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗
            ptsToBytes sAddr dq sBs ∗ ptsToBytes dAddr (.own 1) dBs ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb0 rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes sAddr dq sBs -∗ ptsToBytes dAddr (.own 1) sBs -∗
              wpStop prog stop tid E (loopPc + 16#64))) ⊢
        wpStop prog stop tid E loopPc := by
    intro sBs
    induction sBs with
    | nil => intro _ _ _ _ _ h0; simp at h0
    | cons b sb ih =>
      intro dBs sAddr dAddr rb0 r0 _ hlen_sd hbd hsr hdr hcr
      cases dBs with
      | nil => simp at hlen_sd
      | cons d0 db =>
        simp only [List.length_cons] at hlen_sd hbd hcr
        have hlen_tail : sb.length = db.length := by omega
        have hal4 : (loopPc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
        have hal8 : (loopPc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
        have hal12 : (loopPc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
        rw [ptsToBytes_cons sAddr dq b sb (by omega), ptsToBytes_cons dAddr (.own 1) d0 db (by omega)]
        mt_start as ⟨#hC0, ⟨#hC1, ⟨#hC2, ⟨#hC3, ⟨#hEr, ⟨hR, ⟨hEx, ⟨⟨hS0, hSt⟩, ⟨⟨hD0, hDt⟩, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
        let rb1 := (rb0.writeReg64 rSrc (sAddr + 1#64)).writeReg .W32 rTmp (b.zeroExtend 64)
        have hstep0 := wpOneStep_ldrb_postIdx (Extra := Extra) (prog := prog) (stop := stop)
          (W := wpStop prog stop) (tid := tid) (E := E) (pc := loopPc) (ea := sAddr) (off := 1#64)
          (word := wLdr) (b := b) (rn := rSrc) (rt := rTmp) (dq := dq) (rb := rb0)
          halign hdecLdr hrSrc_nsp hsr
        mt_apply (wpStop_one_step_pipe hstep0)
        mt_splitl [hR, hS0]; · mt_frame
        mt_intro ⟨hR, hS0⟩
        have hrb1_cnt : rb1.readReg64 rCnt = BitVec.ofNat 64 (sb.length + 1) := by
          dsimp only [rb1]
          rw [hread_wr32_ne _ _ _ _ ht_scr hc_scr (Ne.symm h_ne_ct),
              hread_wr64_ne _ _ _ _ hs_scr hc_scr h_ne_sc, hcr]
        have hsub_val : BitVec.ofNat 64 (sb.length + 1) - 1#64 = BitVec.ofNat 64 sb.length := by bv_omega
        let fl2 := AtomSep.subPState (BitVec.ofNat 64 (sb.length + 1)) 1#64
        let rb2 : MachineRegs := { (rb1.writeReg64 rCnt (BitVec.ofNat 64 sb.length)) with pstate := fl2 }
        have hev1 : evalPureWord? (loopPc + 4#64) wSub rb1 = some (loopPc + 8#64, rb2) := by
          unfold evalPureWord?
          rw [hdecSub]
          simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
            AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, MachineRegs.readReg, MachineRegs.writeReg,
            MachineRegs.setPState, Bool.false_eq_true, hrb1_cnt,
            show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl, hsub_val,
            show loopPc + 4#64 + 4#64 = loopPc + 8#64 by bv_omega, rb2, fl2]
        have h2s : rb2.readReg64 rSrc = sAddr + 1#64 := by
          change (rb1.writeReg64 rCnt _).readReg64 rSrc = sAddr + 1#64
          rw [hread_wr64_ne _ _ _ _ hc_scr hs_scr (Ne.symm h_ne_sc)]
          dsimp only [rb1]
          rw [hread_wr32_ne _ _ _ _ ht_scr hs_scr (Ne.symm h_ne_st), hread_wr64_self _ _ _ hs_scr]
        have h2d : rb2.readReg64 rDst = dAddr := by
          change (rb1.writeReg64 rCnt _).readReg64 rDst = dAddr
          rw [hread_wr64_ne _ _ _ _ hc_scr hd_scr h_ne_cd]
          dsimp only [rb1]
          rw [hread_wr32_ne _ _ _ _ ht_scr hd_scr (Ne.symm h_ne_dt),
              hread_wr64_ne _ _ _ _ hs_scr hd_scr h_ne_sd, hdr]
        have h2c : rb2.readReg64 rCnt = BitVec.ofNat 64 sb.length := by
          change (rb1.writeReg64 rCnt _).readReg64 rCnt = BitVec.ofNat 64 sb.length
          exact hread_wr64_self _ _ _ hc_scr
        have h2t : (rb2.readReg64 rTmp).truncate 8 = b := by
          change ((rb1.writeReg64 rCnt _).readReg64 rTmp).truncate 8 = b
          rw [hread_wr64_ne _ _ _ _ hc_scr ht_scr h_ne_ct]
          dsimp only [rb1]
          rw [hread_wr32_self _ _ _ ht_scr]
          bv_omega
        have h2ne : Arm64.ConditionHolds .NE rb2.pstate = (sb.length != 0) := by
          change Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (sb.length + 1)) 1#64) = _
          rw [AtomSep.conditionHolds_NE_subPState]
          cases sb with
          | nil => decide
          | cons _ _ =>
            simp only [List.length_cons] at hbd
            have hne : BitVec.ofNat 64 (List.length _ + 1 + 1) ≠ 1#64 := fun h => by
              have := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64),
                  show (1#64 : BitVec 64).toNat = 1 from rfl] at this
              omega
            simp [bne_iff_ne, hne]
        have hp02 : PreservesCalleeRegs rb0 rb2 :=
          PreservesCalleeRegs.trans (PreservesCalleeRegs.trans (scratch_preserves_wr64 _ hs_scr)
            (scratch_preserves_wr32 _ ht_scr))
            (PreservesCalleeRegs.trans (scratch_preserves_wr64 _ hc_scr)
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        mt_apply (wpStop_pure_step_pipe hal4 hev1)
        mt_frame; mt_intro hR
        have hstep2 := wpOneStep_strb_postIdx (Extra := Extra) (prog := prog) (stop := stop)
          (W := wpStop prog stop) (tid := tid) (E := E) (pc := loopPc + 8#64) (ea := dAddr) (off := 1#64)
          (word := wStr) (old := d0) (rn := rDst) (rt := rTmp) (rb := rb2) (r := r0)
          hal8 hdecStr hrDst_nsp h2d
        rw [h2t, show loopPc + 8#64 + 4#64 = loopPc + 12#64 by bv_omega] at hstep2
        mt_apply (wpStop_one_step_pipe hstep2)
        mt_splitl [hR, hEx, hD0]; · mt_frame
        mt_intro ⟨hR, ⟨hEx, hD0⟩⟩
        let rb3 := rb2.writeReg64 rDst (dAddr + 1#64)
        have hp03 : PreservesCalleeRegs rb0 rb3 :=
          PreservesCalleeRegs.trans hp02 (scratch_preserves_wr64 _ hd_scr)
        have h3ne : Arm64.ConditionHolds .NE rb3.pstate = (sb.length != 0) := by
          rw [hwr64_pstate rb2 rDst (dAddr + 1#64) hd_scr, h2ne]
        cases sb with
        | nil =>
          cases db with
          | cons _ _ => simp at hlen_tail
          | nil =>
            have hev3 : evalPureWord? (loopPc + 12#64) wBne rb3 = some (loopPc + 16#64, rb3) := by
              unfold evalPureWord?; rw [hdecBne]
              simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, h3ne,
                show loopPc + 12#64 + 4#64 = loopPc + 16#64 by bv_omega]
              rfl
            mt_apply (wpStop_pure_step_pipe hal12 hev3)
            mt_frame; mt_intro hR
            mt_apply (entails_cut_pipe (pure_intro_pipe hp03))
            mt_splitl []; · mt_frame
            mt_intro hP
            have hpackS : iprop(ptsTo8 (Extra := Extra) sAddr dq b ∗ ptsToBytes (sAddr + 1#64) dq []) ⊢
                iprop(ptsTo8 (Extra := Extra) sAddr dq b ∗ ptsToBytes (sAddr + 1#64) dq []) := .rfl
            have hpackD : iprop(ptsTo8 (Extra := Extra) dAddr (.own 1) b ∗ ptsToBytes (dAddr + 1#64) (.own 1) []) ⊢
                ptsToBytes dAddr (.own 1) [b] := by
              rw [ptsToBytes_cons dAddr (.own 1) b [] (by decide)]
            mt_apply (entails_cut_pipe hpackS)
            mt_splitl [hS0, hSt]; · mt_frame
            mt_intro hS
            mt_apply (entails_cut_pipe hpackD)
            mt_splitl [hD0, hDt]; · mt_frame
            mt_intro hD
            mt_specialize hK with %rb3 hP hR hEx hS hD
            mt_exact hK
        | cons b2 sb2 =>
          have hev3 : evalPureWord? (loopPc + 12#64) wBne rb3 = some (loopPc, rb3) := by
            unfold evalPureWord?; rw [hdecBne]
            simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, h3ne,
              show loopPc + 12#64 + (-12#64) = loopPc by bv_omega]
            rfl
          mt_apply (wpStop_pure_step_pipe hal12 hev3)
          mt_frame; mt_intro hR
          have h3s : rb3.readReg64 rSrc = sAddr + 1#64 := by
            dsimp only [rb3]; rw [hread_wr64_ne _ _ _ _ hd_scr hs_scr (Ne.symm h_ne_sd), h2s]
          have h3d : rb3.readReg64 rDst = dAddr + 1#64 := by
            dsimp only [rb3]; exact hread_wr64_self _ _ _ hd_scr
          have h3c : rb3.readReg64 rCnt = BitVec.ofNat 64 (b2 :: sb2).length := by
            dsimp only [rb3]; rw [hread_wr64_ne _ _ _ _ hd_scr hc_scr (Ne.symm h_ne_cd), h2c]
          mt_apply (ih db (sAddr + 1#64) (dAddr + 1#64) rb3 none (by simp) hlen_tail (by omega) h3s h3d h3c)
          mt_frame
          mt_intro %rb' %hp3' hR' hEx' hSt' hDt'
          have hp0' : PreservesCalleeRegs rb0 rb' := PreservesCalleeRegs.trans hp03 hp3'
          mt_apply (entails_cut_pipe (pure_intro_pipe hp0'))
          mt_splitl []; · mt_frame
          mt_intro hP
          have hpackS : iprop(ptsTo8 (Extra := Extra) sAddr dq b ∗ ptsToBytes (sAddr + 1#64) dq (b2 :: sb2)) ⊢
              iprop(ptsTo8 (Extra := Extra) sAddr dq b ∗ ptsToBytes (sAddr + 1#64) dq (b2 :: sb2)) := .rfl
          have hpackD : iprop(ptsTo8 (Extra := Extra) dAddr (.own 1) b ∗ ptsToBytes (dAddr + 1#64) (.own 1) (b2 :: sb2)) ⊢
              ptsToBytes dAddr (.own 1) (b :: b2 :: sb2) := by
            rw [ptsToBytes_cons dAddr (.own 1) b (b2 :: sb2) (by omega)]
          mt_apply (entails_cut_pipe hpackS)
          mt_splitl [hS0, hSt']; · mt_frame
          mt_intro hS
          mt_apply (entails_cut_pipe hpackD)
          mt_splitl [hD0, hDt']; · mt_frame
          mt_intro hD
          mt_specialize hK with %rb' hP hR' hEx' hS hD
          mt_exact hK
  exact haux srcBs dstBs src dst rb r hpos hlen_eq hbound hsrc hdst hcnt

/-- The 14 instruction words of `reverse_bytes(uint8_t *p, uint64_t n)`. -/
@[expose] public def reverseBytesWords : List (BitVec 32) :=
  [ 0xf100083f#32, 0x54000183#32, 0xaa1f03e8#32, 0xd1000429#32,
    0x3869680a#32, 0x9100090b#32, 0x3868680c#32, 0x3828680a#32,
    0xeb09017f#32, 0x91000508#32, 0x3829680c#32, 0xd1000529#32,
    0x54ffff03#32, 0xd65f03c0#32 ]

private theorem rev_eval_w5 (pc : BitVec 64) (rb : MachineRegs) (lo : Nat) (hx8 : rb.x8 = BitVec.ofNat 64 lo) :
    evalPureWord? pc 0x9100090b#32 rb = some (pc + 4#64, { rb with x11 := BitVec.ofNat 64 (lo + 2) }) := by
  have hd : Arm64.decode 0x9100090b#32 = some (.addSubImm .W64 .ADD .x11 .x8 2#12 false) := by decide
  have hx8' : rb.readReg .W64 .x8 = BitVec.ofNat 64 lo := hx8
  have hadd : BitVec.ofNat 64 lo + (2#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (lo + 2) := by bv_omega
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, MachineRegs.writeReg, MachineRegs.writeReg64,
    Bool.false_eq_true, hx8', hadd]; rfl

private theorem rev_eval_w8 (pc : BitVec 64) (rb : MachineRegs) (a b : BitVec 64)
    (h11 : rb.x11 = a) (h9 : rb.x9 = b) :
    evalPureWord? pc 0xeb09017f#32 rb = some (pc + 4#64, { rb with pstate := AtomSep.subPState a b }) := by
  have hd : Arm64.decode 0xeb09017f#32 = some (.addSubShift .W64 .SUBS .xzr .x11 .x9 .LSL 0) := by decide
  have h11' : rb.readReg .W64 .x11 = a := h11
  have h9' : rb.readReg .W64 .x9 = b := h9
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, Arm64.shiftVal, Arm64.shift64, MachineRegs.writeReg,
    MachineRegs.writeReg64, MachineRegs.setPState, h11', h9', Nat.zero_mod, BitVec.shiftLeft_zero]

private theorem rev_eval_w9 (pc : BitVec 64) (rb : MachineRegs) (lo : Nat) (hx8 : rb.x8 = BitVec.ofNat 64 lo) :
    evalPureWord? pc 0x91000508#32 rb = some (pc + 4#64, { rb with x8 := BitVec.ofNat 64 (lo + 1) }) := by
  have hd : Arm64.decode 0x91000508#32 = some (.addSubImm .W64 .ADD .x8 .x8 1#12 false) := by decide
  have hx8' : rb.readReg .W64 .x8 = BitVec.ofNat 64 lo := hx8
  have hadd : BitVec.ofNat 64 lo + (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (lo + 1) := by bv_omega
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, MachineRegs.writeReg, MachineRegs.writeReg64,
    Bool.false_eq_true, hx8', hadd]; rfl

private theorem rev_eval_w11 (pc : BitVec 64) (rb : MachineRegs) (hi : Nat) (hhi : 1 ≤ hi)
    (hx9 : rb.x9 = BitVec.ofNat 64 hi) :
    evalPureWord? pc 0xd1000529#32 rb = some (pc + 4#64, { rb with x9 := BitVec.ofNat 64 (hi - 1) }) := by
  have hd : Arm64.decode 0xd1000529#32 = some (.addSubImm .W64 .SUB .x9 .x9 1#12 false) := by decide
  have hx9' : rb.readReg .W64 .x9 = BitVec.ofNat 64 hi := hx9
  have hsub : BitVec.ofNat 64 hi - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (hi - 1) := by
    have : hi = (hi - 1) + 1 := by omega
    rw [this]; bv_omega
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, MachineRegs.writeReg, MachineRegs.writeReg64,
    Bool.false_eq_true, hx9', hsub]; rfl

private theorem rev_eval_w12 (pc : BitVec 64) (rb : MachineRegs) (c : Bool)
    (hc : Arm64.ConditionHolds .CC rb.pstate = c) :
    evalPureWord? pc 0x54ffff03#32 rb = some (if c then pc + (-32#64) else pc + 4#64, rb) := by
  have hd : Arm64.decode 0x54ffff03#32 = some (.bCond .CC (-32#64)) := by decide
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hc]

private theorem rev_eval_w13 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  have hd : Arm64.decode 0xd65f03c0#32 = some (.ret .x30) := by decide
  unfold evalPureWord?; rw [hd]; rfl

private theorem bv8_zeroExtend_trunc (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32 |>.zeroExtend 64).truncate 8 = b := by bv_omega

private theorem reverse_bytes_loop {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnAddr p : BitVec 64}
    (halign : fnAddr.toNat % 4 = 0) :
    ∀ (mid : List (BitVec 8)) (lo : Nat) (rb : MachineRegs) (r : ExclRes),
      2 ≤ mid.length → lo + mid.length < 2 ^ 64 →
      rb.x0 = p → rb.x8 = BitVec.ofNat 64 lo → rb.x9 = BitVec.ofNat 64 (lo + mid.length - 1) →
      iprop(codeWords (Extra := Extra) fnAddr reverseBytesWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToBytes (p + BitVec.ofNat 64 lo) (.own 1) mid ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (p + BitVec.ofNat 64 lo) (.own 1) mid.reverse -∗
              wpStop prog stop tid E rb.x30)) ⊢
        wpStop prog stop tid E (fnAddr + 0x10#64) := by
  intro mid
  induction hlen : mid.length using Nat.strongRecOn generalizing mid with
  | ind k ih =>
    intro lo rb r hge2 hbound hx0 hx8 hx9
    subst hlen
    cases mid with
    | nil => simp at hge2
    | cons a rest =>
      have hrest_ne : rest ≠ [] := by intro h; subst h; simp at hge2
      have hdrop_last : rest.dropLast ++ [rest.getLast hrest_ne] = rest := by
        clear hge2 hbound hx0 hx8 hx9 ih
        induction rest with
        | nil => exact absurd rfl hrest_ne
        | cons x xs ihx =>
          cases xs with
          | nil => rfl
          | cons y ys =>
            simp only [List.dropLast, List.getLast_cons (List.cons_ne_nil y ys), List.cons_append]
            exact congrArg (x :: ·) (ihx (List.cons_ne_nil y ys))
      let inner := rest.dropLast
      let b := rest.getLast hrest_ne
      have hmid_eq : a :: rest = a :: (inner ++ [b]) := by rw [hdrop_last]
      have hlen_inner : inner.length + 2 = (a :: rest).length := by
        have := congrArg List.length hmid_eq
        simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
        omega
      have hlen_a : (inner ++ [b]).length + 1 ≤ 2 ^ 64 := by simp; omega
      have hlen_i : inner.length + 1 ≤ 2 ^ 64 := by omega
      have haddr_hi : (p + BitVec.ofNat 64 lo + 1#64) + BitVec.ofNat 64 inner.length = p + rb.x9 := by
        rw [hx9]
        have : lo + 1 + inner.length = lo + (a :: rest).length - 1 := by omega
        bv_omega
      have hal10 : (fnAddr + 0x10#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have hal14 : (fnAddr + 0x14#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have hal18 : (fnAddr + 0x18#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have hal1c : (fnAddr + 0x1c#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have hal20 : (fnAddr + 0x20#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have hal24 : (fnAddr + 0x24#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have hal28 : (fnAddr + 0x28#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have hal2c : (fnAddr + 0x2c#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have hal30 : (fnAddr + 0x30#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have hal34 : (fnAddr + 0x34#64).toNat % 4 = 0 := mod4_add halign (by decide)
      have haddr_in : p + BitVec.ofNat 64 lo + 1#64 = p + BitVec.ofNat 64 (lo + 1) := by bv_omega
      rw [hmid_eq, ptsToBytes_cons (p + BitVec.ofNat 64 lo) (.own 1) a (inner ++ [b]) hlen_a,
          ptsToBytes_snoc (p + BitVec.ofNat 64 lo + 1#64) (.own 1) inner b hlen_i, haddr_in]
      mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨⟨hA, ⟨hInner, hB⟩⟩, hK⟩⟩⟩⟩⟩
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x10#64) (ws := reverseBytesWords) 4 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC4
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x14#64) (ws := reverseBytesWords) 5 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC5
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x18#64) (ws := reverseBytesWords) 6 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC6
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x1c#64) (ws := reverseBytesWords) 7 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC7
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x20#64) (ws := reverseBytesWords) 8 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC8
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x24#64) (ws := reverseBytesWords) 9 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC9
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x28#64) (ws := reverseBytesWords) 10 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC10
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x2c#64) (ws := reverseBytesWords) 11 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC11
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x30#64) (ws := reverseBytesWords) 12 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC12
      mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x34#64) (ws := reverseBytesWords) 13 rfl (by bv_omega)))
      mt_splitl []; · mt_exact hCode
      mt_intro #hC13
      have haddr_hi' : p + BitVec.ofNat 64 (lo + 1) + BitVec.ofNat 64 inner.length = p + rb.x9 := by
        rw [← haddr_in]; exact haddr_hi
      have hld1_ea : rb.readReg64 .x0 + rb.readReg64 .x9 = p + BitVec.ofNat 64 (lo + 1) + BitVec.ofNat 64 inner.length := by
        rw [show rb.readReg64 .x0 = p from hx0, show rb.readReg64 .x9 = rb.x9 from rfl]; exact haddr_hi'.symm
      have hld1 := wpOneStep_ldrb_regOff (Extra := Extra) (prog := prog) (stop := stop)
        (W := wpStop prog stop) (tid := tid) (E := E) (pc := fnAddr + 0x10#64)
        (ea := p + BitVec.ofNat 64 (lo + 1) + BitVec.ofNat 64 inner.length)
        (word := 0x3869680a#32) (b := b) (rn := .x0) (rm := .x9) (rt := .x10) (dq := .own 1) (rb := rb)
        hal10 (by decide) (by decide) hld1_ea
      mt_apply (wpStop_one_step_pipe hld1)
      mt_splitl [hR, hB]; · mt_frame
      mt_intro ⟨hR, hB⟩
      mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x10#64 + 4#64 = fnAddr + 0x14#64 by rw [BitVec.add_assoc]; rfl))
      let rb1 := rb.writeReg .W32 .x10 (b.zeroExtend 64)
      let rb2 : MachineRegs := { rb1 with x11 := BitVec.ofNat 64 (lo + 2) }
      mt_apply (wpStop_pure_step_pipe hal14 (rev_eval_w5 (fnAddr + 0x14#64) rb1 lo hx8))
      mt_frame; mt_intro hR
      mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x14#64 + 4#64 = fnAddr + 0x18#64 by rw [BitVec.add_assoc]; rfl))
      have hld2 := wpOneStep_ldrb_regOff (Extra := Extra) (prog := prog) (stop := stop)
        (W := wpStop prog stop) (tid := tid) (E := E) (pc := fnAddr + 0x18#64)
        (ea := p + BitVec.ofNat 64 lo)
        (word := 0x3868680c#32) (b := a) (rn := .x0) (rm := .x8) (rt := .x12) (dq := .own 1) (rb := rb2)
        hal18 (by decide) (by decide) (by change rb.x0 + rb.x8 = _; rw [hx0, hx8])
      mt_apply (wpStop_one_step_pipe hld2)
      mt_splitl [hR, hA]; · mt_frame
      mt_intro ⟨hR, hA⟩
      mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x18#64 + 4#64 = fnAddr + 0x1c#64 by rw [BitVec.add_assoc]; rfl))
      let rb3 := rb2.writeReg .W32 .x12 (a.zeroExtend 64)
      have hst1 := wpOneStep_strb_regOff (Extra := Extra) (prog := prog) (stop := stop)
        (W := wpStop prog stop) (tid := tid) (E := E) (pc := fnAddr + 0x1c#64)
        (ea := p + BitVec.ofNat 64 lo) (word := 0x3828680a#32) (old := a)
        (rn := .x0) (rm := .x8) (rt := .x10) (rb := rb3) (r := r)
        hal1c (by decide) (by decide) (by change rb.x0 + rb.x8 = _; rw [hx0, hx8])
      have hrb3_x10 : (rb3.readReg64 .x10).truncate 8 = b := bv8_zeroExtend_trunc b
      rw [hrb3_x10] at hst1
      mt_apply (wpStop_one_step_pipe hst1)
      mt_splitl [hR, hEx, hA]; · mt_frame
      mt_intro ⟨hR, ⟨hEx, hA⟩⟩
      mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x1c#64 + 4#64 = fnAddr + 0x20#64 by rw [BitVec.add_assoc]; rfl))
      let flags := AtomSep.subPState (BitVec.ofNat 64 (lo + 2)) (BitVec.ofNat 64 (lo + (a :: rest).length - 1))
      let rb4 : MachineRegs := { rb3 with pstate := flags }
      mt_apply (wpStop_pure_step_pipe hal20 (rev_eval_w8 (fnAddr + 0x20#64) rb3 _ _ rfl hx9))
      mt_frame; mt_intro hR
      mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x20#64 + 4#64 = fnAddr + 0x24#64 by rw [BitVec.add_assoc]; rfl))
      let rb5 : MachineRegs := { rb4 with x8 := BitVec.ofNat 64 (lo + 1) }
      mt_apply (wpStop_pure_step_pipe hal24 (rev_eval_w9 (fnAddr + 0x24#64) rb4 lo hx8))
      mt_frame; mt_intro hR
      mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x24#64 + 4#64 = fnAddr + 0x28#64 by rw [BitVec.add_assoc]; rfl))
      have hst2 := wpOneStep_strb_regOff (Extra := Extra) (prog := prog) (stop := stop)
        (W := wpStop prog stop) (tid := tid) (E := E) (pc := fnAddr + 0x28#64)
        (ea := p + BitVec.ofNat 64 (lo + 1) + BitVec.ofNat 64 inner.length)
        (word := 0x3829680c#32) (old := b)
        (rn := .x0) (rm := .x9) (rt := .x12) (rb := rb5) (r := none)
        hal28 (by decide) (by decide) hld1_ea
      have hrb5_x12 : (rb5.readReg64 .x12).truncate 8 = a := bv8_zeroExtend_trunc a
      rw [hrb5_x12] at hst2
      mt_apply (wpStop_one_step_pipe hst2)
      mt_splitl [hR, hEx, hB]; · mt_frame
      mt_intro ⟨hR, ⟨hEx, hB⟩⟩
      mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x28#64 + 4#64 = fnAddr + 0x2c#64 by rw [BitVec.add_assoc]; rfl))
      have hhi_eq : lo + (a :: rest).length - 1 - 1 = lo + 1 + inner.length - 1 := by omega
      let rb6 : MachineRegs := { rb5 with x9 := BitVec.ofNat 64 (lo + (a :: rest).length - 1 - 1) }
      mt_apply (wpStop_pure_step_pipe hal2c (rev_eval_w11 (fnAddr + 0x2c#64) rb5 (lo + (a :: rest).length - 1) (by omega) hx9))
      mt_frame; mt_intro hR
      mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x2c#64 + 4#64 = fnAddr + 0x30#64 by rw [BitVec.add_assoc]; rfl))
      have hp06 : PreservesCalleeRegs rb rb6 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hcond_lo : Arm64.ConditionHolds .CC rb6.pstate = decide (2 ≤ inner.length) := by
        change Arm64.ConditionHolds .CC flags = decide (2 ≤ inner.length)
        simp only [flags, AtomSep.conditionHolds_CC_subPState]
        have h1 : (BitVec.ofNat 64 (lo + 2)).toNat = lo + 2 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h2 : (BitVec.ofNat 64 (lo + (a :: rest).length - 1)).toNat = lo + (a :: rest).length - 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have : (BitVec.ofNat 64 (lo + 2) < BitVec.ofNat 64 (lo + (a :: rest).length - 1)) ↔ 2 ≤ inner.length := by
          rw [BitVec.lt_def, h1, h2]; omega
        exact decide_eq_decide.mpr this
      have hrev_eq : (a :: (inner ++ [b])).reverse = b :: (inner.reverse ++ [a]) := by
        simp [List.reverse_append]
      by_cases hge2_in : 2 ≤ inner.length
      · have hev12 := rev_eval_w12 (fnAddr + 0x30#64) rb6 true (by rw [hcond_lo, decide_eq_true hge2_in])
        mt_apply (wpStop_pure_step_pipe hal30 hev12)
        mt_frame; mt_intro hR
        mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x30#64 + (-32#64) = fnAddr + 0x10#64 by rw [BitVec.add_assoc]; rfl))
        mt_apply (ih inner.length (by omega) inner rfl (lo + 1) rb6 none hge2_in (by omega)
          hx0 rfl (by change BitVec.ofNat 64 (lo + (a :: rest).length - 1 - 1) = _; rw [hhi_eq]))
        mt_frame
        mt_intro %rb' %hp6' hR' hEx' hInRev
        have hp0' : PreservesCalleeRegs rb rb' := PreservesCalleeRegs.trans hp06 hp6'
        have hx30_eq : rb6.x30 = rb.x30 := rfl
        rw [hx30_eq]
        mt_apply (entails_cut_pipe (pure_intro_pipe hp0'))
        mt_splitl []; · mt_frame
        mt_intro hP
        mt_specialize hK with %rb' hP hR' hEx'
        mt_apply hK
        rw [hrev_eq, ptsToBytes_cons (p + BitVec.ofNat 64 lo) (.own 1) b (inner.reverse ++ [a]) (by simp; omega),
            ptsToBytes_snoc (p + BitVec.ofNat 64 lo + 1#64) (.own 1) inner.reverse a (by simp; omega),
            List.length_reverse, haddr_in]
        mt_frame
      · have hev12 := rev_eval_w12 (fnAddr + 0x30#64) rb6 false (by rw [hcond_lo, decide_eq_false hge2_in])
        mt_apply (wpStop_pure_step_pipe hal30 hev12)
        mt_frame; mt_intro hR
        mt_apply (wpStop_pc_eq_pipe (show fnAddr + 0x30#64 + 4#64 = fnAddr + 0x34#64 by rw [BitVec.add_assoc]; rfl))
        mt_apply (wpStop_pure_step_pipe hal34 (rev_eval_w13 (fnAddr + 0x34#64) rb6))
        mt_frame; mt_intro hR
        have hinner_rev : inner.reverse = inner := by
          cases h : inner with
          | nil => rfl
          | cons x xs =>
            cases xs with
            | nil => rfl
            | cons _ _ => rw [h] at hge2_in; simp only [List.length_cons] at hge2_in; omega
        mt_apply (entails_cut_pipe (pure_intro_pipe hp06))
        mt_splitl []; · mt_frame
        mt_intro hP
        mt_specialize hK with %rb6 hP hR hEx
        mt_apply hK
        rw [hrev_eq, hinner_rev,
            ptsToBytes_cons (p + BitVec.ofNat 64 lo) (.own 1) b (inner ++ [a]) (by simp; omega),
            ptsToBytes_snoc (p + BitVec.ofNat 64 lo + 1#64) (.own 1) inner a (by omega),
            haddr_in]
        mt_frame

/-- Placement-generic `MtWpUnified` specification for `reverse_bytes(p, n)`. -/
public theorem reverse_bytes_spec {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnAddr p : BitVec 64} {bs : List (BitVec 8)}
    {rb : MachineRegs} {r : ExclRes}
    (halign : fnAddr.toNat % 4 = 0)
    (hx0 : rb.x0 = p) (hx1 : rb.x1 = BitVec.ofNat 64 bs.length) (hbound : bs.length < 2 ^ 64) :
    iprop(codeWords (Extra := Extra) fnAddr reverseBytesWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes p (.own 1) bs ∗
          (∀ (rb' : MachineRegs) (r' : ExclRes), ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ptsToBytes p (.own 1) bs.reverse -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnAddr := by
  have hal4 : (fnAddr + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hal8 : (fnAddr + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have halc : (fnAddr + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hal34 : (fnAddr + 0x34#64).toNat % 4 = 0 := mod4_add halign (by decide)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hBuf, hK⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr) (ws := reverseBytesWords) 0 rfl (by bv_omega)))
  mt_splitl []; · mt_exact hCode
  mt_intro #hC0
  mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 4#64) (ws := reverseBytesWords) 1 rfl (by bv_omega)))
  mt_splitl []; · mt_exact hCode
  mt_intro #hC1
  mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 8#64) (ws := reverseBytesWords) 2 rfl (by bv_omega)))
  mt_splitl []; · mt_exact hCode
  mt_intro #hC2
  mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 12#64) (ws := reverseBytesWords) 3 rfl (by bv_omega)))
  mt_splitl []; · mt_exact hCode
  mt_intro #hC3
  mt_apply (entails_cut_pipe (codeWords_lookup (pc := fnAddr) (addr := fnAddr + 0x34#64) (ws := reverseBytesWords) 13 rfl (by bv_omega)))
  mt_splitl []; · mt_exact hCode
  mt_intro #hC13
  let flags0 := AtomSep.subPState (BitVec.ofNat 64 bs.length) 2#64
  let rb1 : MachineRegs := { rb with pstate := flags0 }
  have hev0 : evalPureWord? fnAddr 0xf100083f#32 rb = some (fnAddr + 4#64, rb1) := by
    have hd : Arm64.decode 0xf100083f#32 = some (.addSubImm .W64 .SUBS .xzr .x1 2#12 false) := by decide
    have hx1' : rb.readReg .W64 .x1 = BitVec.ofNat 64 bs.length := hx1
    unfold evalPureWord?; rw [hd]
    simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
      AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.setPState, Bool.false_eq_true, hx1',
      show (2#12 : BitVec 12).zeroExtend 64 = 2#64 from rfl]
    rfl
  mt_apply (wpStop_pure_step_pipe halign hev0)
  mt_frame; mt_intro hR
  have hlo : Arm64.ConditionHolds .CC rb1.pstate = decide (bs.length < 2) := by
    change Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 bs.length) 2#64) = _
    rw [AtomSep.conditionHolds_CC_subPState]
    have : (BitVec.ofNat 64 bs.length < 2#64) ↔ bs.length < 2 := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
    exact decide_eq_decide.mpr this
  by_cases hlt2 : bs.length < 2
  · have hev1 : evalPureWord? (fnAddr + 4#64) 0x54000183#32 rb1 = some (fnAddr + 0x34#64, rb1) := by
      have hd : Arm64.decode 0x54000183#32 = some (.bCond .CC 0x30#64) := by decide
      unfold evalPureWord?; rw [hd]
      simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hlo, decide_eq_true hlt2,
        show fnAddr + 4#64 + 0x30#64 = fnAddr + 0x34#64 by bv_omega]
    mt_apply (wpStop_pure_step_pipe hal4 hev1)
    mt_frame; mt_intro hR
    have hev13 : evalPureWord? (fnAddr + 0x34#64) 0xd65f03c0#32 rb1 = some (rb.x30, rb1) := by
      have hd : Arm64.decode 0xd65f03c0#32 = some (.ret .x30) := by decide
      unfold evalPureWord?; rw [hd]; rfl
    mt_apply (wpStop_pure_step_pipe hal34 hev13)
    mt_frame; mt_intro hR
    have hrev : bs.reverse = bs := by
      cases bs with
      | nil => rfl
      | cons _ tl => cases tl with | nil => rfl | cons _ _ => simp only [List.length_cons] at hlt2; omega
    have hp01 : PreservesCalleeRegs rb rb1 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hrev]
    mt_apply (entails_cut_pipe (pure_intro_pipe hp01))
    mt_splitl []; · mt_frame
    mt_intro hP
    mt_specialize hK with %rb1 %r hP hR hEx hBuf
    mt_exact hK
  · have hev1 : evalPureWord? (fnAddr + 4#64) 0x54000183#32 rb1 = some (fnAddr + 8#64, rb1) := by
      have hd : Arm64.decode 0x54000183#32 = some (.bCond .CC 0x30#64) := by decide
      unfold evalPureWord?; rw [hd]
      simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hlo, decide_eq_false hlt2,
        Bool.false_eq_true, show fnAddr + 4#64 + 4#64 = fnAddr + 8#64 by bv_omega]
    mt_apply (wpStop_pure_step_pipe hal4 hev1)
    mt_frame; mt_intro hR
    let rb2 : MachineRegs := { rb1 with x8 := 0#64 }
    have hev2 : evalPureWord? (fnAddr + 8#64) 0xaa1f03e8#32 rb1 = some (fnAddr + 12#64, rb2) := by
      have hd : Arm64.decode 0xaa1f03e8#32 = some (.logicalShift .W64 .ORR .x8 .xzr .xzr .LSL 0) := by decide
      unfold evalPureWord?; rw [hd]
      simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
        AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
        MachineRegs.writeReg64, show fnAddr + 8#64 + 4#64 = fnAddr + 12#64 by bv_omega]; rfl
    mt_apply (wpStop_pure_step_pipe hal8 hev2)
    mt_frame; mt_intro hR
    let rb3 : MachineRegs := { rb2 with x9 := BitVec.ofNat 64 (0 + bs.length - 1) }
    have hev3 : evalPureWord? (fnAddr + 12#64) 0xd1000429#32 rb2 = some (fnAddr + 0x10#64, rb3) := by
      have hd : Arm64.decode 0xd1000429#32 = some (.addSubImm .W64 .SUB .x9 .x1 1#12 false) := by decide
      have hx1_2 : rb2.readReg .W64 .x1 = BitVec.ofNat 64 bs.length := hx1
      have hsub : BitVec.ofNat 64 bs.length - (1#12 : BitVec 12).zeroExtend 64 =
          BitVec.ofNat 64 (0 + bs.length - 1) := by
        have : bs.length = (0 + bs.length - 1) + 1 := by omega
        rw [this]; bv_omega
      unfold evalPureWord?; rw [hd]
      simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
        AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, MachineRegs.writeReg,
        Bool.false_eq_true, hx1_2, hsub, show fnAddr + 12#64 + 4#64 = fnAddr + 0x10#64 by bv_omega]; rfl
    mt_apply (wpStop_pure_step_pipe halc hev3)
    mt_frame; mt_intro hR
    have hp03 : PreservesCalleeRegs rb rb3 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hloop := reverse_bytes_loop (Extra := Extra) (prog := prog) (stop := stop)
      (tid := tid) (E := E) (fnAddr := fnAddr) (p := p) halign bs 0 rb3 r (by omega) (by omega)
      (by simp [rb3, rb2, rb1, hx0]) rfl rfl
    rw [show p + BitVec.ofNat 64 0 = p by bv_omega] at hloop
    mt_apply hloop
    mt_frame
    mt_intro %rb' %hp3' hR' hEx' hRev
    have hp0' : PreservesCalleeRegs rb rb' := PreservesCalleeRegs.trans hp03 hp3'
    have hx30_eq : rb3.x30 = rb.x30 := rfl
    rw [hx30_eq]
    mt_apply (entails_cut_pipe (pure_intro_pipe hp0'))
    mt_splitl []; · mt_frame
    mt_intro hP
    mt_specialize hK with %rb' %none hP hR' hEx' hRev
    mt_exact hK

end LeafLoops

/-! ## 2. Pipeline Channel Ghost Protocol (`pipeUserGhost`, polymorphic in `Extra`) -/

section PipeGhost

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra (GhostVarUR Nat)]

/-- The `k`-th 256-byte chunk of `data`. -/
@[expose] public def chunkAt (data : List (BitVec 8)) (k : Nat) : List (BitVec 8) :=
  (data.drop (k * 256)).take 256

/-- Total number of non-empty 256-byte chunks covering `len` bytes. -/
@[expose] public def numChunks (len : Nat) : Nat :=
  (len + 255) / 256

/-- Cumulative byte offset after `k` chunks of a `len`-byte buffer. -/
@[expose] public def chunkOff (len k : Nat) : Nat :=
  min (k * 256) len

public theorem lt_numChunks_iff (len k : Nat) : k < numChunks len ↔ k * 256 < len := by
  unfold numChunks; omega

public theorem chunkAt_length (data : List (BitVec 8)) (k : Nat) :
    (chunkAt data k).length = min 256 (data.length - k * 256) := by
  simp [chunkAt, List.length_take, List.length_drop]

public theorem chunkAt_pos {data : List (BitVec 8)} {k : Nat} (hk : k < numChunks data.length) :
    0 < (chunkAt data k).length := by
  rw [chunkAt_length]; rw [lt_numChunks_iff] at hk; omega

public theorem chunkOff_zero (len : Nat) : chunkOff len 0 = 0 := by
  simp [chunkOff]

public theorem chunkOff_numChunks (len : Nat) : chunkOff len (numChunks len) = len := by
  unfold chunkOff numChunks; omega

public theorem chunkOff_lt {len k : Nat} (hk : k < numChunks len) :
    chunkOff len k = k * 256 := by
  rw [lt_numChunks_iff] at hk; unfold chunkOff; omega

public theorem chunkOff_succ {data : List (BitVec 8)} {k : Nat} (hk : k < numChunks data.length) :
    chunkOff data.length (k + 1) = chunkOff data.length k + (chunkAt data k).length := by
  rw [chunkAt_length, chunkOff_lt hk]; rw [lt_numChunks_iff] at hk; unfold chunkOff; omega

public theorem data_take_chunkOff_succ {data : List (BitVec 8)} {k : Nat}
    (hk : k < numChunks data.length) :
    data.take (chunkOff data.length (k + 1)) =
      data.take (chunkOff data.length k) ++ chunkAt data k := by
  rw [chunkOff_succ hk, chunkOff_lt hk]
  have h1 : data.take (k * 256 + (chunkAt data k).length) =
      data.take (k * 256) ++ (data.drop (k * 256)).take (chunkAt data k).length := by
    rw [List.take_add]
  rw [h1]
  congr 1
  unfold chunkAt
  rw [List.length_take, Nat.min_def]
  split
  · rfl
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- Message payload expected for chunk index `k`: `(work + k*256, clen, 0)`. -/
@[expose] public def chunkMsg (workAddr : BitVec 64) (data : List (BitVec 8)) (k : Nat) : MtMsg :=
  (workAddr + BitVec.ofNat 64 (k * 256), BitVec.ofNat 64 (chunkAt data k).length, 0#64)

/-- Ownership of all in-flight chunks currently queued in `g_ch1` (`rev = true`) or
    `g_ch2` (`rev = false`), starting at logical consumer index `r`. -/
public def pipeChanPayload (workAddr : BitVec 64) (data : List (BitVec 8)) (rev : Bool) :
    Nat → List MtMsg → MtIPropFor Extra
  | _, [] => iprop(emp)
  | r, m :: ms =>
      iprop(⌜r < numChunks data.length ∧ m = chunkMsg workAddr data r⌝ ∗
            ptsToBytes (workAddr + BitVec.ofNat 64 (r * 256)) (.own 1)
              (if rev then (chunkAt data r).reverse else chunkAt data r) ∗
            pipeChanPayload workAddr data rev (r + 1) ms)

omit [InConstG Extra (GhostVarUR Nat)] in
private theorem pipeChanPayload_snoc (workAddr : BitVec 64) (data : List (BitVec 8)) (rev : Bool)
    (r : Nat) (q : List MtMsg) (hr : r + q.length < numChunks data.length) :
    iprop(pipeChanPayload (Extra := Extra) workAddr data rev r q ∗
          ptsToBytes (workAddr + BitVec.ofNat 64 ((r + q.length) * 256)) (.own 1)
            (if rev then (chunkAt data (r + q.length)).reverse else chunkAt data (r + q.length))) ⊢
      pipeChanPayload (Extra := Extra) workAddr data rev r (q ++ [chunkMsg workAddr data (r + q.length)]) := by
  induction q generalizing r with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.nil_append] at hr ⊢
    change iprop(emp ∗ _) ⊢ iprop(⌜r < numChunks data.length ∧ chunkMsg workAddr data r = chunkMsg workAddr data r⌝ ∗ _ ∗ emp)
    mt_start as ⟨_, hBuf⟩
    mt_splitl []
    · mt_pure; exact ⟨hr, rfl⟩
    · mt_frame
  | cons m ms ih =>
    simp only [List.length_cons, List.cons_append, pipeChanPayload] at hr ⊢
    have hidx : r + (ms.length + 1) = (r + 1) + ms.length := by omega
    rw [hidx] at hr ⊢
    mt_start as ⟨⟨%hm, ⟨hHead, hTail⟩⟩, hNew⟩
    mt_splitl []
    · mt_pure; exact hm
    · mt_splitl [hHead]; · mt_exact hHead
      mt_apply (ih (r + 1) hr)
      mt_frame

/-- Higher-order `UserGhost` invariant for a pipeline channel (`g_ch1` with `rev = true`,
    `g_ch2` with `rev = false`). -/
public def pipeUserGhost (workAddr : BitVec 64) (data : List (BitVec 8)) (rev : Bool)
    (γs γr : Iris.GName) (q : List MtMsg) (closed : Bool) : MtIPropFor Extra :=
  iprop(∃ s r : Nat,
    ghostHalf (Extra := Extra) γs s ∗ ghostHalf (Extra := Extra) γr r ∗
    ⌜r + q.length = s ∧ s ≤ numChunks data.length ∧ (closed = true → s = numChunks data.length)⌝ ∗
    pipeChanPayload (Extra := Extra) workAddr data rev r q)

/-- Initial channel ghost state (`q = []`, `closed = false`, `s = 0`, `r = 0`). -/
public theorem pipeUserGhost_init (workAddr : BitVec 64) (data : List (BitVec 8)) (rev : Bool)
    (γs γr : Iris.GName) :
    iprop(ghostHalf (Extra := Extra) γs 0 ∗ ghostHalf (Extra := Extra) γr 0) ⊢
      pipeUserGhost (Extra := Extra) workAddr data rev γs γr [] false := by
  unfold pipeUserGhost pipeChanPayload
  mt_start as ⟨hs, hr⟩
  mt_exists 0, 0
  mt_splitl [hs]; · mt_exact hs
  mt_splitl [hr]; · mt_exact hr
  mt_splitl []
  · mt_pure; exact ⟨rfl, Nat.zero_le _, by intro h; cases h⟩
  · mt_frame

private theorem ghostHalf_agree_keep (γ : Iris.GName) (a1 a2 : Nat) :
    iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostHalf γ a2) ⊢
      iprop(⌜a1 = a2⌝ ∗ ghostHalf γ a1 ∗ ghostHalf γ a2) :=
  (and_intro (ghostHalf_agree γ a1 a2) .rfl).trans
    (pure_elim_left fun h => by
      mt_start as ⟨h1, h2⟩
      mt_splitl []
      · mt_pure; exact h
      · mt_frame)

/-- Producer send view-shift: sending chunk `k < N` transfers its exclusive `g_work` slice
    into the channel and advances `γs` from `k` to `k + 1`. -/
public theorem pipeUserGhost_send_upd (E : CoPset) (workAddr : BitVec 64) (data : List (BitVec 8))
    (rev : Bool) (γs γr : Iris.GName) (k : Nat) (hk : k < numChunks data.length)
    (q : List MtMsg) (closed : Bool) :
    iprop((ghostHalf (Extra := Extra) γs k ∗
           ptsToBytes (workAddr + BitVec.ofNat 64 (k * 256)) (.own 1)
             (if rev then (chunkAt data k).reverse else chunkAt data k)) ∗
          pipeUserGhost (Extra := Extra) workAddr data rev γs γr q closed) ⊢
      Iris.fupd E E iprop(pipeUserGhost (Extra := Extra) workAddr data rev γs γr (q ++ [chunkMsg workAddr data k]) closed ∗
                          ghostHalf (Extra := Extra) γs (k + 1)) := by
  unfold pipeUserGhost
  mt_start as ⟨⟨hSk, hBuf⟩, ⟨%s, ⟨%r, ⟨hSs, ⟨hRr, ⟨%hinv, hPay⟩⟩⟩⟩⟩⟩
  obtain ⟨hrq, hsle, hcl⟩ := hinv
  mt_apply (entails_cut_pipe (ghostHalf_agree_keep γs k s))
  mt_splitl [hSk, hSs]; · mt_frame
  mt_intro ⟨%heq, ⟨hSk, hSs⟩⟩
  subst heq
  mt_apply (entails_cut_pipe (ghostHalf_update_fupd E γs k k (k + 1)))
  mt_splitl [hSk, hSs]; · mt_frame
  mt_intro hUpd
  mt_mod hUpd as hUpd
  mt_cases hUpd as ⟨hS1, hS2⟩
  mt_modintro
  mt_splitr [hS2]
  · mt_exists (k + 1), r
    mt_splitl [hS1]; · mt_exact hS1
    mt_splitl [hRr]; · mt_exact hRr
    mt_splitl []
    · mt_pure
      refine ⟨by simp; omega, by omega, fun hc => ?_⟩
      have := hcl hc; omega
    · rw [← hrq]
      mt_apply (pipeChanPayload_snoc workAddr data rev r q (by omega))
      rw [hrq]
      mt_frame
  · mt_exact hS2

/-- Producer close view-shift: after sending all `N` chunks (`γs = N`), closing sets `closed = true`. -/
public theorem pipeUserGhost_close_upd (E : CoPset) (workAddr : BitVec 64) (data : List (BitVec 8))
    (rev : Bool) (γs γr : Iris.GName) (q : List MtMsg) (closed : Bool) :
    iprop(ghostHalf (Extra := Extra) γs (numChunks data.length) ∗
          pipeUserGhost (Extra := Extra) workAddr data rev γs γr q closed) ⊢
      Iris.fupd E E iprop(pipeUserGhost (Extra := Extra) workAddr data rev γs γr q true ∗ emp) := by
  unfold pipeUserGhost
  mt_start as ⟨hSn, ⟨%s, ⟨%r, ⟨hSs, ⟨hRr, ⟨%hinv, hPay⟩⟩⟩⟩⟩⟩
  obtain ⟨hrq, hsle, _⟩ := hinv
  mt_apply (entails_cut_pipe (ghostHalf_agree_keep γs (numChunks data.length) s))
  mt_splitl [hSn, hSs]; · mt_frame
  mt_intro ⟨%heq, ⟨_, hSs⟩⟩
  mt_modintro
  mt_splitl [hSs, hRr, hPay]
  · mt_exists s, r
    mt_splitl [hSs]; · mt_exact hSs
    mt_splitl [hRr]; · mt_exact hRr
    mt_splitl []
    · mt_pure; exact ⟨hrq, hsle, fun _ => heq.symm⟩
    · mt_exact hPay
  · mt_frame

/-- Consumer receive-some view-shift: popping the head message at logical index `r0` yields
    `r0 < N`, exact message `chunkMsg workAddr data r0`, exclusive chunk bytes, and advances `γr`. -/
public theorem pipeUserGhost_recv_some_upd (E : CoPset) (workAddr : BitVec 64) (data : List (BitVec 8))
    (rev : Bool) (γs γr : Iris.GName) (r0 : Nat) (m : MtMsg) (q' : List MtMsg) (closed : Bool) :
    iprop(ghostHalf (Extra := Extra) γr r0 ∗
          pipeUserGhost (Extra := Extra) workAddr data rev γs γr (m :: q') closed) ⊢
      Iris.fupd E E iprop(pipeUserGhost (Extra := Extra) workAddr data rev γs γr q' closed ∗
                          (⌜r0 < numChunks data.length ∧ m = chunkMsg workAddr data r0⌝ ∗
                           ghostHalf (Extra := Extra) γr (r0 + 1) ∗
                           ptsToBytes (workAddr + BitVec.ofNat 64 (r0 * 256)) (.own 1)
                             (if rev then (chunkAt data r0).reverse else chunkAt data r0))) := by
  unfold pipeUserGhost
  have hcons : ∀ r, pipeChanPayload (Extra := Extra) workAddr data rev r (m :: q') =
      iprop(⌜r < numChunks data.length ∧ m = chunkMsg workAddr data r⌝ ∗
            ptsToBytes (workAddr + BitVec.ofNat 64 (r * 256)) (.own 1)
              (if rev then (chunkAt data r).reverse else chunkAt data r) ∗
            pipeChanPayload (Extra := Extra) workAddr data rev (r + 1) q') := fun _ => rfl
  simp only [hcons]
  mt_start as ⟨hR0, ⟨%s, ⟨%r, ⟨hSs, ⟨hRr, ⟨%hinv, ⟨%hm, ⟨hBuf, hTail⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨hrq, hsle, hcl⟩ := hinv
  mt_apply (entails_cut_pipe (ghostHalf_agree_keep γr r0 r))
  mt_splitl [hR0, hRr]; · mt_frame
  mt_intro ⟨%heq, ⟨hR0, hRr⟩⟩
  cases heq
  mt_apply (entails_cut_pipe (ghostHalf_update_fupd E γr r0 r0 (r0 + 1)))
  mt_splitl [hR0, hRr]; · mt_frame
  mt_intro hUpd
  mt_mod hUpd as hUpd
  mt_cases hUpd as ⟨hR1, hR2⟩
  mt_modintro
  mt_splitl [hSs, hR1, hTail]
  · mt_exists s, (r0 + 1)
    mt_splitl [hSs]; · mt_exact hSs
    mt_splitl [hR1]; · mt_exact hR1
    mt_splitl []
    · mt_pure; exact ⟨by simp at hrq; omega, hsle, hcl⟩
    · mt_exact hTail
  · mt_splitl []
    · mt_pure; exact hm
    · mt_frame

/-- Consumer receive-closed view-shift: observing `q = [] ∧ closed = true` proves `r0 = N`. -/
public theorem pipeUserGhost_recv_closed_upd (E : CoPset) (workAddr : BitVec 64) (data : List (BitVec 8))
    (rev : Bool) (γs γr : Iris.GName) (r0 : Nat) :
    iprop(ghostHalf (Extra := Extra) γr r0 ∗
          pipeUserGhost (Extra := Extra) workAddr data rev γs γr [] true) ⊢
      Iris.fupd E E iprop(pipeUserGhost (Extra := Extra) workAddr data rev γs γr [] true ∗
                          ⌜r0 = numChunks data.length⌝) := by
  unfold pipeUserGhost
  mt_start as ⟨hR0, ⟨%s, ⟨%r, ⟨hSs, ⟨hRr, ⟨%hinv, hPay⟩⟩⟩⟩⟩⟩
  obtain ⟨hrq, hsle, hcl⟩ := hinv
  mt_apply (entails_cut_pipe (ghostHalf_agree_keep γr r0 r))
  mt_splitl [hR0, hRr]; · mt_frame
  mt_intro ⟨%heq, ⟨_, hRr⟩⟩
  have hr_eq : r0 = numChunks data.length := by
    have hs := hcl rfl
    simp at hrq; omega
  mt_modintro
  mt_splitl [hSs, hRr, hPay]
  · mt_exists s, r
    mt_splitl [hSs]; · mt_exact hSs
    mt_splitl [hRr]; · mt_exact hRr
    mt_splitl []
    · mt_pure; exact ⟨hrq, hsle, hcl⟩
    · mt_exact hPay
  · mt_pure; exact hr_eq

end PipeGhost

/-! ## 3. Shared Pure-Instruction Evaluators, Byte Splits, & Concrete Static Addresses -/

section SharedHelpers

variable {Extra : Nat → Iris.GFunctor}

public theorem codeWord_of_atom_at {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {base : BitVec 64} {off : Nat} {w : BitVec 32}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hbase : pl.atomAddr atom.id = base)
    (hoff4 : off % 4 = 0) (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt base slice)) ⊢
      codeWord (Extra := Extra) (base + BitVec.ofNat 64 off) w := by
  rw [← hbase]
  exact codeWord_of_atom_noReloc hreal hoff4 hfit hnone hw

public theorem wpStop_atom_pure_word {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hoff4 : off % 4 = 0) (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pc')) ⊢
      wpStop Program.pureMem stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) :=
  wpStop_atom_pure hreal halign4 hoff4 hfit hnone hw heval

public theorem wpStop_atom_adrpAdd_check {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {rd : Reg} {target : BitVec 64} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hcheck : (match relaxableAdrpAddAt atom off with
      | some (rd_bv, r1) =>
        decide (Arm64.word32OfBytesLE atom.bytes off &&& 0x9f000000#32 = 0x90000000#32) &&
        decide (Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0xffc00000#32 = 0x91000000#32) &&
        decide (Reg.fromZRBits ((Arm64.word32OfBytesLE atom.bytes off).extractLsb' 0 5) = rd) &&
        decide (Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 0 5) = rd) &&
        decide (Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 5 5) = rd) &&
        decide (Reg.fromZRBits ((adrTemplate rd_bv).extractLsb' 0 5) = rd) &&
        decide (adrTemplate rd_bv &&& 0x9f000000#32 = 0x10000000#32) &&
        decide (rd ≠ .xzr) && decide (rd ≠ .sp) && decide (rd ≠ .gpr 31#5) &&
        decide (pl.resolveTarget r1.target r1.addend = target)
      | none => false) = true) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 rd target) -∗
            wpStop Program.pureMem stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8)))) ⊢
      wpStop Program.pureMem stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  cases hpair : relaxableAdrpAddAt atom off with
  | none => rw [hpair] at hcheck; cases hcheck
  | some p =>
    rcases p with ⟨rd_bv, r1⟩
    rw [hpair] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact wpStop_atom_adrpAdd hreal halign4 hpair
      hcheck.1.1.1.1.1.1.1.1.1.1 hcheck.1.1.1.1.1.1.1.1.1.2
      hcheck.1.1.1.1.1.1.1.1.2 hcheck.1.1.1.1.1.1.1.2
      hcheck.1.1.1.1.1.1.2 hcheck.1.1.1.1.1.2 hcheck.1.1.1.1.2
      hcheck.1.1.1.2 hcheck.1.1.2 hcheck.1.2 hcheck.2

public theorem evalPure_mov_gpr (pc : BitVec 64) (w : BitVec 32) (rd rm : Reg) (rb : MachineRegs)
    (hd : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg,
    MachineRegs.writeReg, Nat.zero_mod, BitVec.shiftLeft_zero]
  change some (pc + 4#64, rb.writeReg64 rd (0#64 ||| rb.readReg64 rm)) = _
  rw [BitVec.zero_or]

public theorem evalPure_movz32 (pc : BitVec 64) (w : BitVec 32) (rd : Reg) (imm : BitVec 16)
    (shift : Nat) (rb : MachineRegs)
    (hd : Arm64.decode w = some (.moveWide .W32 .MOVZ rd imm shift)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (((imm.zeroExtend 64 <<< shift).truncate 32).zeroExtend 64)) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
    MachineRegs.writeReg]

public theorem evalPure_add_imm64 (pc : BitVec 64) (w : BitVec 32) (rd rn : Reg) (imm : BitVec 12)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.addSubImm .W64 .ADD rd rn imm false)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + imm.zeroExtend 64)) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, MachineRegs.readReg, MachineRegs.writeReg,
    Bool.false_eq_true]

public theorem evalPure_sub_imm64 (pc : BitVec 64) (w : BitVec 32) (rd rn : Reg) (imm : BitVec 12)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.addSubImm .W64 .SUB rd rn imm false)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn - imm.zeroExtend 64)) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, MachineRegs.readReg, MachineRegs.writeReg,
    Bool.false_eq_true]

public theorem evalPure_add_reg64 (pc : BitVec 64) (w : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hd : Arm64.decode w = some (.addSubShift .W64 .ADD rd rn rm .LSL 0)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + rb.readReg64 rm)) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, Arm64.shiftVal, Arm64.shift64,
    MachineRegs.readReg, MachineRegs.writeReg, Nat.zero_mod, BitVec.shiftLeft_zero]

public theorem evalPure_sub_reg64 (pc : BitVec 64) (w : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hd : Arm64.decode w = some (.addSubShift .W64 .SUB rd rn rm .LSL 0)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn - rb.readReg64 rm)) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, Arm64.shiftVal, Arm64.shift64,
    MachineRegs.readReg, MachineRegs.writeReg, Nat.zero_mod, BitVec.shiftLeft_zero]

public theorem evalPure_subs_reg64 (pc : BitVec 64) (w : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hd : Arm64.decode w = some (.addSubShift .W64 .SUBS rd rn rm .LSL 0)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, { (rb.writeReg64 rd (rb.readReg64 rn - rb.readReg64 rm)) with
        pstate := AtomSep.subPState (rb.readReg64 rn) (rb.readReg64 rm) }) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, Arm64.shiftVal, Arm64.shift64,
    MachineRegs.readReg, MachineRegs.writeReg, MachineRegs.setPState, Nat.zero_mod, BitVec.shiftLeft_zero]

public theorem evalPure_cmp_imm64 (pc : BitVec 64) (w : BitVec 32) (rn : Reg) (imm : BitVec 12)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.addSubImm .W64 .SUBS .xzr rn imm false)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, { rb with pstate := AtomSep.subPState (rb.readReg64 rn) (imm.zeroExtend 64) }) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry, MachineRegs.readReg, MachineRegs.writeReg,
    MachineRegs.writeReg64, MachineRegs.setPState, Bool.false_eq_true]

public theorem evalPure_csel64 (pc : BitVec 64) (w : BitVec 32) (rd rn rm : Reg) (cc : CondCode)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.condSelect .W64 .CSEL rd rn rm cc)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (if Arm64.ConditionHolds cc rb.pstate then rb.readReg64 rn else rb.readReg64 rm)) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure,
    MachineRegs.readReg, MachineRegs.writeReg]

public theorem evalPure_csinc64 (pc : BitVec 64) (w : BitVec 32) (rd rn rm : Reg) (cc : CondCode)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.condSelect .W64 .CSINC rd rn rm cc)) :
    evalPureWord? pc w rb =
      some (pc + 4#64, rb.writeReg64 rd (if Arm64.ConditionHolds cc rb.pstate then rb.readReg64 rn else rb.readReg64 rm + 1#64)) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure,
    MachineRegs.readReg, MachineRegs.writeReg]

public theorem evalPure_cbz64 (pc : BitVec 64) (w : BitVec 32) (rt : Reg) (off : BitVec 64)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.cbz .W64 false rt off)) :
    evalPureWord? pc w rb = some (if rb.readReg64 rt == 0#64 then pc + off else pc + 4#64, rb) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, MachineRegs.readReg, Bool.false_eq_true]

public theorem evalPure_cbz32 (pc : BitVec 64) (w : BitVec 32) (rt : Reg) (off : BitVec 64)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.cbz .W32 false rt off)) :
    evalPureWord? pc w rb =
      some (if ((rb.readReg64 rt).truncate 32).zeroExtend 64 == 0#64 then pc + off else pc + 4#64, rb) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, MachineRegs.readReg, Bool.false_eq_true]
  rfl

public theorem evalPure_cbnz32 (pc : BitVec 64) (w : BitVec 32) (rt : Reg) (off : BitVec 64)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.cbz .W32 true rt off)) :
    evalPureWord? pc w rb =
      some (if (((rb.readReg64 rt).truncate 32).zeroExtend 64 == 0#64) != true then pc + off else pc + 4#64, rb) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, MachineRegs.readReg, ↓reduceIte]
  rfl

public theorem evalPure_bcond (pc : BitVec 64) (w : BitVec 32) (cc : CondCode) (off : BitVec 64)
    (rb : MachineRegs) (hd : Arm64.decode w = some (.bCond cc off)) :
    evalPureWord? pc w rb = some (if Arm64.ConditionHolds cc rb.pstate then pc + off else pc + 4#64, rb) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?]

public theorem evalPure_ret (pc : BitVec 64) (w : BitVec 32) (rb : MachineRegs)
    (hd : Arm64.decode w = some (.ret .x30)) :
    evalPureWord? pc w rb = some (rb.x30, rb) := by
  unfold evalPureWord?; rw [hd]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?]
  rfl

public theorem ptsToBytes_split_prefix (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbd : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs =
      iprop(ptsToBytes addr dq (bs.take n) ∗ ptsToBytes (addr + BitVec.ofNat 64 n) dq (bs.drop n)) :=
  ptsToBytes_split_at addr dq bs n hn hbd

public theorem ptsToBytes_split_8 (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    (hlen : bs.length = 8) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢ ∃ v : BitVec 64, ptsTo64 addr dq v := by
  let v : BitVec 64 := AsmCore.word64OfBytesLE bs 0
  have heq : leBytes64 v = bs := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (bs := bs) (off := 0) (by omega)
    simp only [AtomSep.Pure.readSlice, List.drop_zero] at h
    rw [List.take_of_length_le (by omega)] at h
    exact h
  rw [← heq, ptsToBytes_leBytes64_eq]
  exact exists_intro v

public theorem ptsToBytes_split_16 (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    (hlen : bs.length = 16) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢
      ∃ v1 v2 : BitVec 64, ptsTo64 addr dq v1 ∗ ptsTo64 (addr + 8#64) dq v2 := by
  rw [ptsToBytes_split_prefix addr dq bs 8 (by omega) (by omega)]
  mt_start as ⟨h1, h2⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_8 addr dq (bs.take 8) (by simp; omega)))
  mt_splitl [h1]; · mt_exact h1
  mt_intro ⟨%v1, hv1⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_8 (addr + 8#64) dq (bs.drop 8) (by simp; omega)))
  mt_splitl [h2]; · mt_exact h2
  mt_intro ⟨%v2, hv2⟩
  mt_exists v1, v2; mt_frame

public theorem ptsToBytes_split_24 (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    (hlen : bs.length = 24) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢
      iprop(∃ v0 v1 v2 : BitVec 64,
        ptsTo64 addr dq v0 ∗ ptsTo64 (addr + 8#64) dq v1 ∗ ptsTo64 (addr + 16#64) dq v2) := by
  rw [ptsToBytes_split_prefix addr dq bs 16 (by omega) (by omega)]
  mt_start as ⟨h16, h8⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 addr dq (bs.take 16) (by simp [hlen])))
  mt_splitl [h16]; · mt_exact h16
  mt_intro ⟨%v0, ⟨%v1, ⟨h0, h1⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_8 (addr + 16#64) dq (bs.drop 16) (by simp [hlen])))
  mt_splitl [h8]; · mt_exact h8
  mt_intro ⟨%v2, h2⟩
  mt_exists v0, v1, v2; mt_frame

public theorem ptsToMsg_of_ptsToBytes24 (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    (hlen : bs.length = 24) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢ ∃ m : MtMsg, ptsToMsg addr dq m := by
  mt_start as hB
  mt_apply (entails_cut_pipe (ptsToBytes_split_24 addr dq bs hlen))
  mt_splitl [hB]; · mt_exact hB
  mt_intro ⟨%v0, ⟨%v1, ⟨%v2, ⟨h0, ⟨h1, h2⟩⟩⟩⟩⟩
  mt_exists (v0, v1, v2)
  rw [ptsToMsg_def]
  mt_frame

end SharedHelpers

/-! ## 4. Concrete Static Addresses, `pipeAddrs`, & Channel Namespaces -/

@[expose] public def addrExitGroup : BitVec 64 := 0x1010198#64
@[expose] public def addrReadStdin : BitVec 64 := 0x10101f4#64
@[expose] public def addrStart     : BitVec 64 := 0x1010230#64
@[expose] public def addrMemeq     : BitVec 64 := 0x1010240#64
@[expose] public def addrLock      : BitVec 64 := 0x101026c#64
@[expose] public def addrUnlock    : BitVec 64 := 0x101027c#64
@[expose] public def addrChanInit  : BitVec 64 := 0x1010284#64
@[expose] public def addrChanSend  : BitVec 64 := 0x1010298#64
@[expose] public def addrChanRecv  : BitVec 64 := 0x101036c#64
@[expose] public def addrChanClose : BitVec 64 := 0x1010444#64
@[expose] public def addrSpawn     : BitVec 64 := 0x101048c#64
@[expose] public def addrRevBytes  : BitVec 64 := 0x10104d4#64
@[expose] public def addrStage1    : BitVec 64 := 0x101050c#64
@[expose] public def addrStage2    : BitVec 64 := 0x10105e8#64
@[expose] public def addrCMain     : BitVec 64 := 0x1010670#64

@[expose] public def addrCh1       : BitVec 64 := 0x10207d0#64
@[expose] public def addrCh2       : BitVec 64 := 0x10207f8#64
@[expose] public def addrData      : BitVec 64 := 0x1020820#64
@[expose] public def addrCh1Buf    : BitVec 64 := 0x1030820#64
@[expose] public def addrCh2Buf    : BitVec 64 := 0x1030880#64
@[expose] public def addrCtx       : BitVec 64 := 0x10308e0#64
@[expose] public def addrWork      : BitVec 64 := 0x10308f8#64
@[expose] public def addrStack1    : BitVec 64 := 0x1040900#64
@[expose] public def addrStack1Top : BitVec 64 := 0x1042900#64
@[expose] public def addrStack2    : BitVec 64 := 0x1042900#64
@[expose] public def addrStack2Top : BitVec 64 := 0x1044900#64
@[expose] public def addrOut       : BitVec 64 := 0x1044900#64

/-- Sparse `MtRuntimeAddrs` for `pipeline_reverse_c.elf`. -/
@[expose] public def pipeAddrs : MtRuntimeAddrs :=
  { startAddr := addrStart
  , cMainAddr := addrCMain
  , readStdinLimitAddr := addrReadStdin
  , spawnAddr := addrSpawn
  , memeqAddr := some addrMemeq
  , chanInitAddr := some addrChanInit
  , chanSendAddr := some addrChanSend
  , chanRecvAddr := some addrChanRecv
  , chanCloseAddr := some addrChanClose }

/-- Channel namespaces (`N_mu1, N_seq1` for `g_ch1`; `N_mu2, N_seq2` for `g_ch2`). -/
@[expose] public def nCh1Mu  : AtomSep.MtIris.Namespace := nsLeft (nsLeft nsRoot)
@[expose] public def nCh1Seq : AtomSep.MtIris.Namespace := nsRight (nsLeft nsRoot)
@[expose] public def nCh2Mu  : AtomSep.MtIris.Namespace := nsLeft (nsRight nsRoot)
@[expose] public def nCh2Seq : AtomSep.MtIris.Namespace := nsRight (nsRight nsRoot)

public theorem nCh1_disj : nCh1Mu.mask ## nCh1Seq.mask := nsDisjoint (nsLeft nsRoot)
public theorem nCh2_disj : nCh2Mu.mask ## nCh2Seq.mask := nsDisjoint (nsRight nsRoot)

end CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse
