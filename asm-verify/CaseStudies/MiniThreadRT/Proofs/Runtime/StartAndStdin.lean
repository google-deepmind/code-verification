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
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Object.Types
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.BV.Decode
import ProofLib.Arm64.BV.Flags
import ProofLib.Arm64.Core.World
import ProofLib.Arm64.Object.ElfSlice
import Iris.BI.DerivedLaws

/-!
# Placement-Generic Concurrency Specs for `MiniThreadRT` Entry, `stdin`, & `mt_memeq`

Placement-generic, `{Extra}`-polymorphic `MtWpUnified` (`wpStop`) specifications for
`mt_read_stdin_limit`, `mt_memeq`, `mt_exit_group`, and `_start`, plus `CodeAtom` → `codeWords`
bridges keeping `Generated/*` imports strictly private.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs MachineFrag MachineRelProp UserVaMapped SigStateInvCore
  fragStdin fragStdout fragStderr fragFsEntries fragPtsTo fragCodeAt)
open AtomSep.MtIris AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

namespace CaseStudies.MiniThreadRT.Proofs.Runtime

/-! ## 1. Public Code-Word Tables & Exit Postcondition -/

/-- Machine instruction words of `mt_read_stdin_limit` (`15` insns, `0` relocations). -/
@[expose] public def mtReadStdinLimitWords : List (BitVec 32) :=
  [ 0xaa0103e9#32, 0xaa0003ea#32, 0xaa1f03e8#32, 0xaa0803eb#32, 0xeb080122#32,
    0x54000109#32, 0xaa1f03e0#32, 0x528007e8#32, 0x8b0b0141#32, 0xd4000001#32,
    0xf100001f#32, 0x8b0b0008#32, 0x54fffeec#32, 0xaa0b03e0#32, 0xd65f03c0#32 ]
/-- Machine instruction words of `mt_memeq` (`11` insns, `0` relocations). -/
@[expose] public def mtMemeqWords : List (BitVec 32) :=
  [ 0xb40000e2#32, 0x38401408#32, 0x38401429#32, 0x6b09011f#32, 0x540000a1#32,
    0xf1000442#32, 0x54ffff61#32, 0x52800020#32, 0xd65f03c0#32, 0x2a1f03e0#32, 0xd65f03c0#32 ]
/-- Machine instruction words of `mt_exit_group` (`2` insns, `0` relocations). -/
@[expose] public def mtExitGroupWords : List (BitVec 32) := [ 0x52800bc8#32, 0xd4000001#32 ]
/-- Fixed 3-instruction exit tail of `_start` (`mov x0, #0; mov x8, #94; svc #0`). -/
@[expose] public def startTailWords : List (BitVec 32) := [ 0xd2800000#32, 0xd2800bc8#32, 0xd4000001#32 ]
/-- Full 4-instruction word list of `_start` given its relocated `bl c_main` word. -/
@[expose] public def startWords (blWord : BitVec 32) : List (BitVec 32) := blWord :: startTailWords
private theorem mt_words_check :
    bytesToWords32 CaseStudies.MiniThreadRT.Mt.mt_read_stdin_limitAtom.bytes = mtReadStdinLimitWords ∧
    CaseStudies.MiniThreadRT.Mt.mt_read_stdin_limitAtom.relocs = [] ∧
    bytesToWords32 CaseStudies.MiniThreadRT.Mt.mt_memeqAtom.bytes = mtMemeqWords ∧
    CaseStudies.MiniThreadRT.Mt.mt_memeqAtom.relocs = [] ∧
    bytesToWords32 CaseStudies.MiniThreadRT.Mt.mt_exit_groupAtom.bytes = mtExitGroupWords ∧
    CaseStudies.MiniThreadRT.Mt.mt_exit_groupAtom.relocs = [] ∧
    CaseStudies.MiniThreadRT.Mt.startAtom.bytes.length = 16 ∧
    CaseStudies.MiniThreadRT.Mt.startAtom.relocs = [{ offset := 0, kind := .call26, target := .sym "c_main" false, addend := 0 }] ∧
    Arm64.word32OfBytesLE CaseStudies.MiniThreadRT.Mt.startAtom.bytes 0 = 0x94000000#32 ∧
    bytesToWords32 (CaseStudies.MiniThreadRT.Mt.startAtom.bytes.drop 4) = startTailWords := by decide

/-! ## 2. Placement-Generic `CodeAtom` → `codeWords` Bridges -/

private theorem bytesToWords32_eq_of_word32 {xs ys : List (BitVec 8)}
    (hlen : xs.length = ys.length) (h4 : xs.length % 4 = 0)
    (hw : ∀ off, off % 4 = 0 → off + 4 ≤ xs.length → Arm64.word32OfBytesLE xs off = Arm64.word32OfBytesLE ys off) :
    bytesToWords32 xs = bytesToWords32 ys := by
  match xs, ys with
  | [], [] => rfl
  | _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: _ :: _ =>
    simp only [bytesToWords32, List.cons.injEq]
    refine ⟨hw 0 (by omega) (by simp), bytesToWords32_eq_of_word32 (by simp at hlen; omega) (by simp at h4; omega) fun off ho hfit => ?_⟩
    simpa [Arm64.word32OfBytesLE, Nat.add_comm, Nat.add_left_comm] using hw (off + 4) (by omega) (by simp; omega)
  | [_], _ | [_, _], _ | [_, _, _], _ => simp at h4
  | [], _ :: _ | _ :: _ :: _ :: _ :: _, [] | _ :: _ :: _ :: _ :: _, [_]
  | _ :: _ :: _ :: _ :: _, [_, _] | _ :: _ :: _ :: _ :: _, [_, _, _] => simp at hlen

/-- Extract `codeWords (pl.atomAddr atom.id) ws` for any zero-relocation `CodeAtom` realized at `slice`. -/
public theorem codeWords_of_noReloc_codeAtom {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)} {ws : List (BitVec 32)}
    (hreal : codeAtomRealizesSlice atom pl slice = true) (hrel : atom.relocs = []) (hws : bytesToWords32 atom.bytes = ws) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢ codeWords (pl.atomAddr atom.id) ws := by
  obtain ⟨h4, hlen_eq, _, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  have heq : bytesToWords32 slice = ws := by
    rw [← hws]; exact bytesToWords32_eq_of_word32 hlen_eq (by omega) fun off ho hfit =>
      codeAtomRealizesSlice_noReloc hreal ho (by omega) (by simp [hrel, relocSiteAt])
  rw [← heq]; exact mtOwnCodeWords_of_codeAtom hreal

/-- Extract the relocated `bl` word and `codeWords (pl.atomAddr atom.id) (startWords blWord)` for
    any 16-byte `_start`-shaped `CodeAtom` with a `.call26` relocation to `.sym sym false` at `+0`. -/
public theorem start_codeWords_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)} {sym : String}
    (hreal : codeAtomRealizesSlice atom pl slice = true) (hbytes : atom.bytes.length = 16)
    (hrel : atom.relocs = [{ offset := 0, kind := .call26, target := .sym sym false, addend := 0 }])
    (hw0 : Arm64.word32OfBytesLE atom.bytes 0 = 0x94000000#32) (htail : bytesToWords32 (atom.bytes.drop 4) = startTailWords)
    (hdef : pl.isUndefWeakTarget (.sym sym false) = false) (hnoven : pl.veneerAt atom.id 0 = none) :
    ∃ blWord : BitVec 32, Arm64.decode blWord = some (.bl (pl.symAddr sym - pl.atomAddr atom.id)) ∧
      (ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
        codeWords (pl.atomAddr atom.id) (startWords blWord)) := by
  obtain ⟨_, hlen_eq, _, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hrel0 : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .call26, target := .sym sym false, addend := 0 } := by simp [hrel, relocSiteAt]
  have hnp : isInRelaxablePair atom 0 = false := by
    simp [isInRelaxablePair, isRelaxableSecondWord, relaxableAdrpAddAt, relaxableGotPairAt, relaxableTlsIePairAt, hrel, relocSiteAt]
  obtain ⟨_, _, hsingle, _⟩ := codeAtomRealizesSlice_singleReloc hreal hrel0 hnp
  simp only [singleRelocRealizesWord, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hdef, Bool.false_eq_true, ↓reduceIte,
    hnoven, Option.getD_none, hw0, Bool.and_eq_true, beq_iff_eq] at hsingle
  let blWord := Arm64.word32OfBytesLE slice 0
  refine ⟨blWord, ?_, ?_⟩
  · dsimp only [blWord]; rw [hsingle.2]
    exact AtomSep.decode_branchWord_bl (w := 0x94000000#32) (by decide) ((branchInRangeBV_iff _ _).mp hsingle.1)
  · have hwords : bytesToWords32 slice = startWords blWord := by
      match hs : slice with
      | b0 :: b1 :: b2 :: b3 :: rest =>
        have hrest_eq : bytesToWords32 rest = startTailWords := by
          rw [← htail]; refine bytesToWords32_eq_of_word32 (by simp [hbytes] at hlen_eq ⊢; omega) (by simp [hbytes] at hlen_eq; omega) fun off ho hfit => ?_
          have hnr := codeAtomRealizesSlice_noReloc hreal (off := off + 4) (by omega) (by simp [hbytes] at hlen_eq hfit ⊢; omega) (by simp [hrel, relocSiteAt])
          have h1 : Arm64.word32OfBytesLE rest off = Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) (off + 4) := by simp [Arm64.word32OfBytesLE, Nat.add_comm, Nat.add_left_comm]
          rw [h1, hnr, word32OfBytesLE_drop, Nat.add_comm]
        simp only [bytesToWords32, startWords, blWord, hs, hrest_eq, List.cons.injEq, _root_.and_true]; rfl
      | [] | [_] | [_, _] | [_, _, _] => simp [hbytes] at hlen_eq
    rw [← hwords]; exact mtOwnCodeWords_of_codeAtom hreal

/-! ## 3. Shared Pure-Step Rules, Helpers, & Post-Index `LDRB` -/

section Specs
variable {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
  {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}

private theorem wpStop_pc_eq {pc1 pc2 : BitVec 64} (h : pc1 = pc2) :
    wpStop (Extra := Extra) prog stop tid E pc2 ⊢ wpStop prog stop tid E pc1 := by rw [h]
private theorem intro_pure_hyp {φ : Prop} {Q : MtIPropFor Extra} (h : φ) : iprop(⌜φ⌝ -∗ Q) ⊢ Q :=
  (emp_sep.mpr.trans (sep_mono (pure_intro h) .rfl)).trans wand_elim_right
private theorem intro_entails {A B Q : MtIPropFor Extra} (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans wand_elim_right
private theorem pack_ptsTo_cons (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) (t : List (BitVec 8)) {Q : MtIPropFor Extra} :
    iprop(ptsToBytes (Extra := Extra) addr dq [b] ∗ ptsToBytes (addr + 1#64) dq t ∗
      ((ptsToBytes addr dq [b] ∗ ptsToBytes (addr + 1#64) dq t) -∗ Q)) ⊢ Q := sep_assoc.mpr.trans wand_elim_right
private theorem wpStop_forget_exclMon {pc : BitVec 64} {r : ExclRes} :
    iprop(exclMonAt (Extra := Extra) tid r ∗ (exclMonAt tid none -∗ wpStop prog stop tid E pc)) ⊢ wpStop prog stop tid E pc :=
  ((sep_mono exclMonAt_forget .rfl).trans (bupd_frame_right.trans (bupd_mono wand_elim_right))).trans bupd_wpStop
private theorem pcr_rfl {rb : MachineRegs} : PreservesCalleeRegs rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem pc_add_4i_4 (fnAddr : BitVec 64) (i : Nat) :
    (fnAddr + BitVec.ofNat 64 (4 * i)) + 4#64 = fnAddr + BitVec.ofNat 64 (4 * (i + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem mod4_add_4i {fnAddr : BitVec 64} (halign : fnAddr.toNat % 4 = 0) (i : Nat) :
    (fnAddr + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 :=
  mod4_add halign (by
    rw [BitVec.toNat_ofNat]; have h4 : 4 ∣ 2 ^ 64 := by decide
    rw [Nat.mod_mod_of_dvd _ h4]; omega)

private theorem wpStop_pure_step {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc (wpOneStep_evalPureWord halign heval) (R := iprop(regsOwnAt tid rb' -∗ wpStop prog stop tid E pc'))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) (by mt_start as ⟨_, ⟨hR, hK⟩⟩; mt_specialize hK with hR; mt_exact hK)
private theorem step_dec {fnAddr : BitVec 64} (ws : List (BitVec 32)) (i : Nat)
    (inst : Instr) (pc' : BitVec 64) (rb rb' : MachineRegs) {word : BitVec 32}
    (halign : fnAddr.toNat % 4 = 0) (hget : ws[i]? = some word) (hdec : Arm64.decode word = some inst)
    (hev : (if isPureRegInstr inst then AtomSep.evalPureInstr? (fnAddr + BitVec.ofNat 64 (4 * i)) inst rb else none) = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) fnAddr ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢ wpStop prog stop tid E (fnAddr + BitVec.ofNat 64 (4 * i)) :=
  (sep_mono (codeWords_lookup i hget rfl) .rfl).trans (wpStop_pure_step (mod4_add_4i halign i) (by dsimp only [evalPureWord?]; rw [hdec]; exact hev))
local macro "pure_step" hR:mtPat "," ws:term "," i:term "," inst:term "," pc':term "," rb:term "," rb':term ","
    halign:term "," extras:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (
    mt_apply (step_dec $ws $i $inst $pc' $rb $rb' $halign rfl (by decide) (by
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
        AtomSep.evalMoveWidePure, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubImmPure,
        AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift32, shift64, pc_add_4i_4,
        MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.setPState, $extras,*]; try bv_omega))
    mt_frame; mt_intro $hR))

private theorem ptsTo8_read_of_mtRel {ms : GhostMtState} {ts : ThreadState} {addr : BitVec 64} {dq : DFrac} {b : BitVec 8}
    (hts : ms.threads tid = some ts) (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq [b]))) :
    ms.shared.mem.canRead addr 1 = true ∧ ms.shared.mem.read8 addr = b := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1; rw [projectTid_atTid] at hs
  have hs' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr dq [b] • {}) := by rwa [show fragPtsTo addr dq [b] • ({} : MachineFrag) = fragPtsTo addr dq [b] from ORA.unit_right_id]
  obtain ⟨_, hcan, _, hr8⟩ := AtomSep.canRead_and_readBytes_of_fragPtsToCore AtomSep.arm64LinuxCpuView hs'
  have h0 : ms.shared.mem.read8 (addr + 0#64) = b := hr8 0 (by simp); exact ⟨hcan, by simpa using h0⟩
private theorem writeReg_fields_local (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).status = s.status ∧ (s.writeReg w r v).pc = s.pc ∧ (s.writeReg w r v).mem = s.mem ∧
    (s.writeReg w r v).tpidrEl0 = s.tpidrEl0 ∧ (s.writeReg w r v).dit = s.dit ∧
    (s.writeReg w r v).os = s.os ∧ (s.writeReg w r v).exclFails = s.exclFails := by cases w <;> cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem writeReg_icache_local (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).icache = s.icache := by cases w <;> cases r <;> rfl
private theorem writeReg_fpcr_local (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).fpcr = s.fpcr := by cases w <;> cases r <;> rfl
private theorem writeReg_cpu_local (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).cpu = s.cpu := by cases w <;> cases r <;> rfl
private theorem writeReg_hw_local (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).sve = s.sve ∧ (s.writeReg w r v).zvaGranule = s.zvaGranule ∧
    (s.writeReg w r v).cacheLine = s.cacheLine ∧ (s.writeReg w r v).exclMon = s.exclMon := by
  cases w <;> cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Single-step rule for post-indexed `LDRB Wt, [Xn], #1` (`rn ≠ .sp`, arbitrary `dq`), no `exclMonAt`. -/
private theorem wpOneStep_ldrb_postIdx1 {W : WpCarrier Extra} {pc ea : BitVec 64}
    {word : BitVec 32} {b : BitVec 8} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.PostIndex rn 1#64)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq [b] ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid ((rb.writeReg64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)) ∗ ptsToBytes ea dq [b])) := by
  let rb' : MachineRegs := (rb.writeReg64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  let WPre : MtIPropFor Extra := iprop((codeWord pc word ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq [b] ∗ erasedTrace) ∗
    ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
    (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)
  have hObs (P : Prop) (h : WPre ⊢ ⌜P⌝) {Q : MtIPropFor Extra} (hk : P → WPre ⊢ Q) : WPre ⊢ Q :=
    (and_intro h .rfl).trans (imp_elim (pure_elim' fun hp => imp_intro (and_elim_r.trans (hk hp))))
  refine hObs _ (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_valid ms))) fun ⟨hva, hsig⟩ => ?_
  refine hObs _ (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  refine hObs _ ((sep_mono sep_elim_left sep_elim_left).trans (sep_comm.mp.trans (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hpc halign hdec))) fun hfetch => ?_
  refine hObs _ ((sep_mono (sep_elim_right.trans sep_elim_left) sep_elim_left).trans (sep_comm.mp.trans (ownMtStateAuth_regs_eq (rb := rb) hts))) fun hrb => ?_
  have hpt_read : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea dq [b]) ⊢ ⌜ms.shared.mem.canRead ea 1 = true ∧ ms.shared.mem.read8 ea = b⌝ := by
    rw [ptsToBytes_eq_atTid tid]; exact (ownMtStateAuth_frag_agree ms _).trans (pure_mono fun ⟨_, _, hr⟩ => ptsTo8_read_of_mtRel hts hr)
  refine hObs _ ((sep_mono (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)) sep_elim_left).trans (sep_comm.mp.trans hpt_read)) fun ⟨hcr, hr8⟩ => ?_
  have hfetch' : prog.fetchState (ms.toThreadSingle ts) = some (.ldr .W32 .W8 false rt (.PostIndex rn 1#64)) := hfetch
  have hnot_svc : Instr.ldr .W32 .W8 false rt (.PostIndex rn 1#64) ≠ .system false 0#16 := fun h => by cases h
  have hex_det : (execInst (.ldr .W32 .W8 false rt (.PostIndex rn 1#64)) (ms.toThreadSingle ts)).Rel
      (execInstPure (.ldr .W32 .W8 false rt (.PostIndex rn 1#64)) (ms.toThreadSingle ts)) := by
    unfold execInst; rw [show (ms.toThreadSingle ts).sve.pendingMovprfx = none from hmov]; rfl
  refine emp_sep.mpr.trans (sep_mono (pure_intro ⟨_, MtStep.exec hge hos_ms hrun haw hfetch' hnot_svc hex_det⟩)
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans ((and_intro sep_elim_left sep_elim_right).trans
      (imp_elim (pure_elim' fun hmt => imp_intro (and_elim_r.trans ?_)))))))
  rw [mtStep_exec_inv hos_ms haw hfetch' hnot_svc hmt hmov (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (hdep := mtStateWfU_sigTrampolineDepth hwf hts)]
  have hbase : (ms.toThreadSingle ts).readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hcr' : (ms.toThreadSingle ts).mem.canRead ea 1 = true := hcr; have hr8' : (ms.toThreadSingle ts).mem.read8 ea = b := hr8
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hcr'
  let s' := execInstPure (.ldr .W32 .W8 false rt (.PostIndex rn 1#64)) (ms.toThreadSingle ts)
  have hs' : s' = (((ms.toThreadSingle ts).writeReg64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)).advancePC := by
    simp [s', execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned_of_ne_sp hrn, evalAddrMode, hbase, huntag, MemWidth.bytes, hcr', Mem.readSized, hr8']
  have hf1 := writeReg_fields_local (ms.toThreadSingle ts) .W64 rn (ea + 1#64); have hf2 := writeReg_fields_local ((ms.toThreadSingle ts).writeReg64 rn (ea + 1#64)) .W32 rt (b.zeroExtend 64)
  have hrun' : s'.status = .Running := hs' ▸ hf2.1.trans (hf1.1.trans hrun); have hmem' : s'.mem = ms.shared.mem := hs' ▸ hf2.2.2.1.trans hf1.2.2.1
  have hrb' : MachineRegs.ofState s' = rb' := by
    rw [hs']; change MachineRegs.ofState (((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)) = rb'
    rw [MachineRegs.ofState_writeReg, MachineRegs.ofState_writeReg, hrb]; rfl
  let ms1 := ms.applyThreadSingle tid ts s' s'.exclMon false
  have hexclMon : s'.exclMon = ts.exclMon := by
    have hw1 := writeReg_hw_local (ms.toThreadSingle ts) .W64 rn (ea + 1#64)
    have hw2 := writeReg_hw_local ((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)) .W32 rt (b.zeroExtend 64)
    rw [hs']; change (((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)).exclMon = ts.exclMon
    rw [hw2.2.2.2, hw1.2.2.2]; rfl
  have hms1_eq : ms1.ms = ms.ms.applyThreadSingle os ts s' s'.exclMon false :=
    ms_applyThreadSingle_of_lthreads hl
  have hupd_regs := mtStateAuth_update_regs_apply (Extra := Extra) (newMon := s'.exclMon) (invOthers := false) (rb := rb)
    hts hva hsig hrb' hmem' (hs' ▸ hf2.2.2.2.1.trans hf1.2.2.2.1) (hs' ▸ hf2.2.2.2.2.1.trans hf1.2.2.2.2.1)
    (hs' ▸ hf2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.1) (hs' ▸ Nat.le_of_eq (congrArg List.length (hf2.2.2.2.2.2.2.trans hf1.2.2.2.2.2.2)))
    (hicache := fun a => by rw [hs']; change (ms.shared.icache a).rank ≤ ((((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)).icache a).rank; rw [writeReg_icache_local, writeReg_icache_local]; exact Nat.le_refl _)
    (hfpcr := by rw [hs']; change (((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)).fpcr = ts.fpcr; rw [writeReg_fpcr_local, writeReg_fpcr_local]; rfl)
    (hmov := fun h => by
      have hw1 := writeReg_hw_local (ms.toThreadSingle ts) .W64 rn (ea + 1#64)
      have hw2 := writeReg_hw_local ((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)) .W32 rt (b.zeroExtend 64)
      rw [hs']; change (((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)).sve.pendingMovprfx = none
      rw [hw2.1, hw1.1]; exact h)
    (hzva := by
      have hw1 := writeReg_hw_local (ms.toThreadSingle ts) .W64 rn (ea + 1#64)
      have hw2 := writeReg_hw_local ((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)) .W32 rt (b.zeroExtend 64)
      rw [hs']; change (((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)).zvaGranule = ms.shared.zvaGranule
      rw [hw2.2.1, hw1.2.1]; rfl)
    (hcache := by
      have hw1 := writeReg_hw_local (ms.toThreadSingle ts) .W64 rn (ea + 1#64)
      have hw2 := writeReg_hw_local ((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)) .W32 rt (b.zeroExtend 64)
      rw [hs']; change (((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)).cacheLine = ms.shared.cacheLine
      rw [hw2.2.2.1, hw1.2.2.1]; rfl)
    (hcpu := by
      rw [hs']; change (((ms.toThreadSingle ts).writeReg .W64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)).cpu = ms.shared.cpu
      rw [writeReg_cpu_local, writeReg_cpu_local]; rfl)
  have hupd_mon := exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms1) hmem' (Nat.le_refl _) (exclMonPreserved_applyThreadSingle hts (Or.inr hexclMon))
  refine (show WPre ⊢ iprop(∃ rem : Nat, ((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗ (ownTraceChanAuth tr rem ∗ erasedTrace) ∗ ownExclMonAuth ms) ∗
      (ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ptsToBytes ea dq [b])) by
    dsimp only [WPre]; mt_start as ⟨⟨_, ⟨hR, ⟨hPt, #hEr⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hMon⟩⟩⟩⟩⟩; mt_cases hTr as ⟨%rem, hTr⟩; mt_exists rem; mt_frame).trans
    (exists_elim fun rem => ?_)
  refine ((sep_mono ((sep_mono hupd_regs (sep_mono (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem) hupd_mon)).trans
    (bupd_frame_right.trans ((bupd_mono (sep_mono .rfl (bupd_frame_right.trans ((bupd_mono bupd_frame_left).trans bupd_trans)))).trans
      ((bupd_mono bupd_frame_left).trans bupd_trans)))) .rfl).trans bupd_frame_right).trans (bupd_mono ?_)
  refine Entails.trans ?_ (exists_intro ms1)
  have htn1 : threadNextU ms1 tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun',
      (hs' ▸ congrArg (· + 4#64) (hf2.2.1.trans (hf1.2.1.trans hpc)) : s'.pc = pc + 4#64)]
  have hnot_gt : ¬ ms1.nextTid > ms.nextTid := Nat.lt_irrefl _
  simp only [hnot_gt, ↓reduceIte]
  rw [htn1]
  dsimp only [ms1]; mt_start as ⟨⟨⟨hA', hR'⟩, ⟨⟨hT', _⟩, hM'⟩⟩, ⟨hSp, ⟨hBlk, hPt⟩⟩⟩; mt_cases hT' as ⟨%rem', hT'⟩
  mt_splitl []; · mt_pure; exact ⟨hms1_eq, ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon false⟩
  mt_splitl [hA', hSp, hT', hBlk, hM']; · mt_apply (mtStateInterpStop_applyThreadSingle_running (rem' := rem') hwf hge hts hrun haw hrun'); mt_frame
  mt_splitl [hR', hPt]; · mt_splitl []; · mt_pure; rfl
                          mt_frame
  mt_splitl []; · mt_apply (wokenRegsPoolU_applyThreadSingle (Extra := Extra)); mt_frame
  mt_frame

private theorem step_ldrb_postIdx1 {fnAddr ea : BitVec 64} (ws : List (BitVec 32))
    (i : Nat) (rn rt : Reg) (dq : DFrac) (b : BitVec 8) (rb rb' : MachineRegs) {word : BitVec 32}
    (halign : fnAddr.toNat % 4 = 0) (hget : ws[i]? = some word) (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.PostIndex rn 1#64)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) (hrb' : (rb.writeReg64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64) = rb') :
    iprop(codeWords (Extra := Extra) fnAddr ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq [b] ∗
      (regsOwnAt tid rb' -∗ ptsToBytes ea dq [b] -∗ wpStop prog stop tid E (fnAddr + BitVec.ofNat 64 (4 * (i + 1))))) ⊢
      wpStop prog stop tid E (fnAddr + BitVec.ofNat 64 (4 * i)) := by
  refine (sep_mono (codeWords_lookup i hget rfl) .rfl).trans ?_; rw [← pc_add_4i_4, ← hrb']
  exact wpStop_step_run_lc (wpOneStep_ldrb_postIdx1 (Extra := Extra) (dq := dq) (b := b) (mod4_add_4i halign i) hdec hrn hea)
    (R := iprop(regsOwnAt tid ((rb.writeReg64 rn (ea + 1#64)).writeReg .W32 rt (b.zeroExtend 64)) -∗
      ptsToBytes ea dq [b] -∗ wpStop prog stop tid E ((fnAddr + BitVec.ofNat 64 (4 * i)) + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) (by mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK)

/-! ## 4. `mt_read_stdin_limit` Specification -/

private theorem mt_read_stdin_limit_ret {fnAddr : BitVec 64} {rb : MachineRegs} {total : Nat}
    (halign : fnAddr.toNat % 4 = 0) (hx11 : rb.x11 = BitVec.ofNat 64 total) :
    iprop(codeWords (Extra := Extra) fnAddr mtReadStdinLimitWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 total⌝ -∗
            regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E (fnAddr + 0x34#64) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, hK⟩⟩⟩; let rb1 : MachineRegs := { rb with x0 := BitVec.ofNat 64 total }
  pure_step hRegs, mtReadStdinLimitWords, 13, (.logicalShift .W64 .ORR .x0 .xzr .x11 .LSL 0), (fnAddr + 0x38#64), rb, rb1, halign, rb1, hx11
  pure_step hRegs, mtReadStdinLimitWords, 14, (.ret .x30), rb1.x30, rb1, rb1, halign, rb1
  mt_apply (intro_pure_hyp (Extra := Extra) (⟨pcr_rfl, rfl⟩ : PreservesCalleeRegs rb rb1 ∧ rb1.x0 = BitVec.ofNat 64 total))
  mt_intro hP; mt_specialize hK with %rb1 hP hRegs; mt_exact hK

private theorem mt_read_stdin_limit_loop {fnAddr buf : BitVec 64} {oldBuf : List (BitVec 8)} {limit : Nat}
    (halign : fnAddr.toNat % 4 = 0) (hlimit_le : limit ≤ oldBuf.length) (hlimit_max : limit ≤ MAX_RW_COUNT) (hlen : oldBuf.length ≤ 2 ^ 64) :
    ∀ (k total : Nat) (rb : MachineRegs) (pref rem : List (BitVec 8)) (r : ExclRes),
      limit - total = k → total ≤ limit → pref.length = total →
      rb.x8 = BitVec.ofNat 64 total → rb.x9 = BitVec.ofNat 64 limit → rb.x10 = buf →
      iprop(codeWords (Extra := Extra) fnAddr mtReadStdinLimitWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownMtFrag (atTid tid (fragStdin rem)) ∗ ptsToBytes buf (.own 1) (pref ++ oldBuf.drop total) ∗ exclMonAt tid r ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 (total + (rem.take (limit - total)).length)⌝ -∗
              regsOwnAt tid rb' -∗ ownMtFrag (atTid tid (fragStdin (rem.drop (rem.take (limit - total)).length))) -∗
              ptsToBytes buf (.own 1) (pref ++ rem.take (limit - total) ++ oldBuf.drop (total + (rem.take (limit - total)).length)) -∗
              exclMonAt tid none -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E (fnAddr + 0x0c#64) := by
  have hmax63 : MAX_RW_COUNT < 2 ^ 63 := (by decide); have hmax64 : MAX_RW_COUNT < 2 ^ 64 := (by decide)
  intro k; induction k using Nat.strongRecOn with | ind k ih =>
  intro total rb pref rem r hk hle hpref hx8 hx9 hx10
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hIn, ⟨hBuf, ⟨hEx, hK⟩⟩⟩⟩⟩⟩
  let rb1 : MachineRegs := { rb with x11 := BitVec.ofNat 64 total }
  let fl := AtomSep.subPState (BitVec.ofNat 64 limit) (BitVec.ofNat 64 total)
  let rb2 : MachineRegs := { rb with x11 := BitVec.ofNat 64 total, x2 := BitVec.ofNat 64 limit - BitVec.ofNat 64 total, pstate := fl }
  pure_step hRegs, mtReadStdinLimitWords, 3, (.logicalShift .W64 .ORR .x11 .xzr .x8 .LSL 0), (fnAddr + 0x10#64), rb, rb1, halign, rb1, hx8
  pure_step hRegs, mtReadStdinLimitWords, 4, (.addSubShift .W64 .SUBS .x2 .x9 .x8 .LSL 0), (fnAddr + 0x14#64), rb1, rb2, halign, rb2, rb1, fl, hx8, hx9
  by_cases hdone : total = limit
  · subst hdone
    pure_step hRegs, mtReadStdinLimitWords, 5, (.bCond .LS 0x20#64), (fnAddr + 0x34#64), rb2, rb2, halign, rb2, fl
    mt_apply (mt_read_stdin_limit_ret halign (rb := rb2) (total := total) rfl); mt_frame
    mt_intro %rb' %hp hRegs'; obtain ⟨hcs', hx0'⟩ := hp
    mt_apply (wpStop_forget_exclMon (Extra := Extra)); mt_frame; mt_intro hExNone
    simp only [Nat.sub_self, List.take_zero, List.length_nil, Nat.add_zero, List.drop_zero, List.append_nil]
    mt_apply (intro_pure_hyp (Extra := Extra) (⟨PreservesCalleeRegs.trans pcr_rfl hcs', hx0'⟩ : PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 total))
    mt_intro hP; mt_specialize hK with %rb' hP hRegs' hIn hBuf hExNone; mt_exact hK
  · have hlt : total < limit := by omega
    have hnotle : ¬ (BitVec.ofNat 64 limit ≤ BitVec.ofNat 64 total) := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    let rb3 : MachineRegs := { rb with x11 := BitVec.ofNat 64 total, x2 := BitVec.ofNat 64 limit - BitVec.ofNat 64 total, pstate := fl, x0 := 0#64 }
    let rb4 : MachineRegs := { rb with x11 := BitVec.ofNat 64 total, x2 := BitVec.ofNat 64 limit - BitVec.ofNat 64 total, pstate := fl, x0 := 0#64, x8 := SYS_READ }
    let rb5 : MachineRegs := { rb with x11 := BitVec.ofNat 64 total, x2 := BitVec.ofNat 64 limit - BitVec.ofNat 64 total, pstate := fl, x0 := 0#64, x8 := SYS_READ, x1 := buf + BitVec.ofNat 64 total }
    pure_step hRegs, mtReadStdinLimitWords, 5, (.bCond .LS 0x20#64), (fnAddr + 0x18#64), rb2, rb2, halign, rb2, fl, hnotle
    pure_step hRegs, mtReadStdinLimitWords, 6, (.logicalShift .W64 .ORR .x0 .xzr .xzr .LSL 0), (fnAddr + 0x1c#64), rb2, rb3, halign, rb3, rb2
    pure_step hRegs, mtReadStdinLimitWords, 7, (.moveWide .W32 .MOVZ .x8 0x3f#16 0), (fnAddr + 0x20#64), rb3, rb4, halign, rb4, rb3, SYS_READ
    pure_step hRegs, mtReadStdinLimitWords, 8, (.addSubShift .W64 .ADD .x1 .x10 .x11 .LSL 0), (fnAddr + 0x24#64), rb4, rb5, halign, rb5, rb4, hx10
    rw [ptsToBytes_append buf (.own 1) pref (oldBuf.drop total) (by simp only [List.length_drop, hpref]; omega), hpref]; mt_cases hBuf as ⟨hPref, hSuf⟩
    have hx2_nat : rb5.x2.toNat = limit - total := by
      change (BitVec.ofNat 64 limit - BitVec.ofNat 64 total).toNat = limit - total
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hzero : oldBuf.drop total = [] → (buf + BitVec.ofNat 64 total).toNat ≤ USER_VA_LIMIT := fun hnil => by
      have := congrArg List.length hnil; simp only [List.length_drop, List.length_nil] at this; omega
    let Kpost : MtIPropFor Extra := iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 (total + (rem.take (limit - total)).length)⌝ -∗
      regsOwnAt tid rb' -∗ ownMtFrag (atTid tid (fragStdin (rem.drop (rem.take (limit - total)).length))) -∗
      ptsToBytes buf (.own 1) (pref ++ rem.take (limit - total) ++ oldBuf.drop (total + (rem.take (limit - total)).length)) -∗
      exclMonAt tid none -∗ wpStop Program.pureMem stop tid E rb.x30)
    mt_apply (wpStop_read_stdin_ptsToBytes (Extra := Extra) (prog := Program.pureMem) (stop := stop) (tid := tid) (E := E)
      (pc := fnAddr + 0x24#64) (buf := buf + BitVec.ofNat 64 total) (rb := rb5) (rem := rem) (oldBuf := oldBuf.drop total) (r := r)
      (P := iprop(codeWord (fnAddr + 0x24#64) svc0WordU ∗ regsOwnAt tid rb5 ∗ ownMtFrag (atTid tid (fragStdin rem)) ∗
        ptsToBytes (buf + BitVec.ofNat 64 total) (.own 1) (oldBuf.drop total) ∗ exclMonAt tid r ∗ erasedTrace ∗
        (codeWords fnAddr mtReadStdinLimitWords ∗ erasedTrace ∗ ptsToBytes buf (.own 1) pref ∗ Kpost)))
      rfl (mod4_add halign (by decide)) rfl rfl rfl (by rw [hx2_nat, List.length_drop]; omega) (by rw [hx2_nat]; omega) hzero .rfl ?_)
    · mt_splitl []; · mt_apply (codeWords_lookup (pc := fnAddr) (ws := mtReadStdinLimitWords) 9 rfl (by bv_omega)); mt_exact hCode
      mt_frame
    · dsimp only [Kpost]; rw [hx2_nat, show (fnAddr + 0x24#64) + 4#64 = fnAddr + 0x28#64 by bv_omega]
      let chunk := rem.take (limit - total); have hchunk_le : chunk.length ≤ limit - total := List.length_take_le _ _
      rw [show (oldBuf.drop total).drop chunk.length = oldBuf.drop (total + chunk.length) by rw [List.drop_drop, Nat.add_comm]]
      mt_start as ⟨hRegs, ⟨hIn, ⟨hSuf, ⟨hEx, ⟨#hCode, ⟨#hEr, ⟨hPref, hK⟩⟩⟩⟩⟩⟩⟩
      let rb6 : MachineRegs := { rb with x11 := BitVec.ofNat 64 total, x2 := BitVec.ofNat 64 limit - BitVec.ofNat 64 total, pstate := fl, x8 := SYS_READ, x1 := buf + BitVec.ofNat 64 total, x0 := BitVec.ofNat 64 chunk.length }
      let fl2 := AtomSep.subPState (BitVec.ofNat 64 chunk.length) 0#64
      let rb7 : MachineRegs := { rb with x11 := BitVec.ofNat 64 total, x2 := BitVec.ofNat 64 limit - BitVec.ofNat 64 total, x8 := SYS_READ, x1 := buf + BitVec.ofNat 64 total, x0 := BitVec.ofNat 64 chunk.length, pstate := fl2 }
      let rb8 : MachineRegs := { rb with x11 := BitVec.ofNat 64 total, x2 := BitVec.ofNat 64 limit - BitVec.ofNat 64 total, x1 := buf + BitVec.ofNat 64 total, x0 := BitVec.ofNat 64 chunk.length, pstate := fl2, x8 := BitVec.ofNat 64 (total + chunk.length) }
      pure_step hRegs, mtReadStdinLimitWords, 10, (.addSubImm .W64 .SUBS .xzr .x0 0#12 false), (fnAddr + 0x2c#64), rb6, rb7, halign, rb7, rb6, fl2
      have hadd_bv : BitVec.ofNat 64 chunk.length + BitVec.ofNat 64 total = BitVec.ofNat 64 (total + chunk.length) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
      pure_step hRegs, mtReadStdinLimitWords, 11, (.addSubShift .W64 .ADD .x8 .x0 .x11 .LSL 0), (fnAddr + 0x30#64), rb7, rb8, halign, rb8, rb7, hadd_bv
      have hcomb_buf : iprop(ptsToBytes (Extra := Extra) buf (.own 1) pref ∗
            ptsToBytes (buf + BitVec.ofNat 64 total) (.own 1) (chunk ++ oldBuf.drop (total + chunk.length))) ⊢
          ptsToBytes buf (.own 1) ((pref ++ chunk) ++ oldBuf.drop (total + chunk.length)) := by
        rw [List.append_assoc, ptsToBytes_append buf (.own 1) pref _ (by simp only [List.length_append, List.length_drop, hpref]; omega), hpref]
      by_cases hcz : chunk.length = 0
      · pure_step hRegs, mtReadStdinLimitWords, 12, (.bCond .GT (-0x24#64)), (fnAddr + 0x34#64), rb8, rb8, halign, rb8, rb7, fl2, hcz
        mt_apply (mt_read_stdin_limit_ret halign (rb := rb8) (total := total) rfl); mt_frame
        mt_intro %rb' %hp hRegs'; obtain ⟨hcs', hx0'⟩ := hp
        mt_apply (intro_entails (Extra := Extra) hcomb_buf); mt_splitl [hPref, hSuf]; · mt_frame
        mt_intro hBuf; mt_apply (intro_pure_hyp (Extra := Extra) (⟨PreservesCalleeRegs.trans pcr_rfl hcs', by simp [hx0', hcz]⟩ :
          PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 (total + chunk.length)))
        mt_intro hP; mt_specialize hK with %rb' hP hRegs' hIn hBuf hEx; mt_exact hK
      · have hslt : BitVec.slt 0#64 (BitVec.ofNat 64 chunk.length) = true := by
          rw [BitVec.slt_eq_decide, BitVec.toInt_zero, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true (by omega)
        pure_step hRegs, mtReadStdinLimitWords, 12, (.bCond .GT (-0x24#64)), (fnAddr + 0x0c#64), rb8, rb8, halign, rb8, rb7, fl2, hslt
        have hrem_more : (rem.drop chunk.length).take (limit - (total + chunk.length)) = [] := by
          by_cases hge : limit - total ≤ rem.length
          · rw [show chunk.length = limit - total by simp [chunk, List.length_take, Nat.min_eq_left hge], show limit - (total + (limit - total)) = 0 by omega, List.take_zero]
          · rw [show chunk.length = rem.length by simp only [chunk, List.length_take]; exact Nat.min_eq_right (by omega), List.drop_length, List.take_nil]
        mt_apply (ih (limit - (total + chunk.length)) (by omega) (total + chunk.length) rb8 (pref ++ chunk) (rem.drop chunk.length) none rfl (by omega) (by simp [hpref]) rfl hx9 hx10)
        mt_frame; mt_splitl [hPref, hSuf]; · mt_apply hcomb_buf; mt_frame
        mt_intro %rb' %hp hRegs' hIn' hBuf' hEx'; obtain ⟨hcs', hx0'⟩ := hp
        simp only [hrem_more, List.length_nil, Nat.add_zero] at hx0'; simp only [hrem_more, List.length_nil, Nat.add_zero, List.drop_zero, List.append_nil]
        mt_apply (intro_pure_hyp (Extra := Extra) (⟨PreservesCalleeRegs.trans pcr_rfl hcs', hx0'⟩ :
          PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 (total + chunk.length)))
        mt_intro hP; mt_specialize hK with %rb' hP hRegs' hIn' hBuf' hEx'; mt_exact hK

/-- Placement-generic `MtWpUnified` specification for `mt_read_stdin_limit(buf, limit)`. -/
public theorem mt_read_stdin_limit_spec {fnAddr buf : BitVec 64} {rb : MachineRegs}
    {rem oldBuf : List (BitVec 8)} {limit : Nat} {r : ExclRes}
    (halign : fnAddr.toNat % 4 = 0) (hx0 : rb.x0 = buf) (hx1 : rb.x1 = BitVec.ofNat 64 limit)
    (hlimit_le : limit ≤ oldBuf.length) (hlimit_max : limit ≤ MAX_RW_COUNT) (hlen : oldBuf.length ≤ 2 ^ 64) :
    let got := rem.take limit
    iprop(codeWords (Extra := Extra) fnAddr mtReadStdinLimitWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragStdin rem)) ∗ ptsToBytes buf (.own 1) oldBuf ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 got.length⌝ -∗
            regsOwnAt tid rb' -∗ ownMtFrag (atTid tid (fragStdin (rem.drop got.length))) -∗
            ptsToBytes buf (.own 1) (got ++ oldBuf.drop got.length) -∗
            exclMonAt tid none -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E fnAddr := by
  dsimp only; mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hIn, ⟨hBuf, ⟨hEx, hK⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_pc_eq (by bv_omega : fnAddr = fnAddr + BitVec.ofNat 64 (4 * 0)))
  let rb1 : MachineRegs := { rb with x9 := BitVec.ofNat 64 limit }; let rb2 : MachineRegs := { rb1 with x10 := buf }
  let rb3 : MachineRegs := { rb2 with x8 := 0#64 }
  pure_step hRegs, mtReadStdinLimitWords, 0, (.logicalShift .W64 .ORR .x9 .xzr .x1 .LSL 0), (fnAddr + 4#64), rb, rb1, halign, rb1, hx1
  pure_step hRegs, mtReadStdinLimitWords, 1, (.logicalShift .W64 .ORR .x10 .xzr .x0 .LSL 0), (fnAddr + 8#64), rb1, rb2, halign, rb2, rb1, hx0
  pure_step hRegs, mtReadStdinLimitWords, 2, (.logicalShift .W64 .ORR .x8 .xzr .xzr .LSL 0), (fnAddr + 0x0c#64), rb2, rb3, halign, rb3
  mt_apply (mt_read_stdin_limit_loop halign hlimit_le hlimit_max hlen limit 0 rb3 [] rem r (by omega) (Nat.zero_le _) rfl rfl rfl rfl)
  mt_frame; mt_intro %rb' %hp hRegs' hIn' hBuf' hEx'; obtain ⟨hcs', hx0'⟩ := hp
  simp only [Nat.sub_zero, Nat.zero_add] at hx0'; simp only [Nat.sub_zero, Nat.zero_add, List.nil_append]
  mt_apply (intro_pure_hyp (Extra := Extra) (⟨PreservesCalleeRegs.trans pcr_rfl hcs', hx0'⟩ : PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 (rem.take limit).length))
  mt_intro hP; mt_specialize hK with %rb' hP hRegs' hIn' hBuf' hEx'; mt_exact hK

/-! ## 5. `mt_memeq` Specification (Arbitrary `DFrac`) -/

private theorem mt_memeq_ret1 {fnAddr : BitVec 64} {rb : MachineRegs} (halign : fnAddr.toNat % 4 = 0) :
    iprop(codeWords (Extra := Extra) fnAddr mtMemeqWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E (fnAddr + 0x1c#64) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, hK⟩⟩⟩; let rb1 : MachineRegs := { rb with x0 := 1#64 }
  pure_step hRegs, mtMemeqWords, 7, (.moveWide .W32 .MOVZ .x0 1#16 0), (fnAddr + 0x20#64), rb, rb1, halign, rb1
  pure_step hRegs, mtMemeqWords, 8, (.ret .x30), rb1.x30, rb1, rb1, halign, rb1
  mt_apply (intro_pure_hyp (Extra := Extra) (⟨pcr_rfl, rfl⟩ : PreservesCalleeRegs rb rb1 ∧ rb1.x0 = 1#64)); mt_intro hP; mt_specialize hK with %rb1 hP hRegs; mt_exact hK

private theorem mt_memeq_ret0 {fnAddr : BitVec 64} {rb : MachineRegs} (halign : fnAddr.toNat % 4 = 0) :
    iprop(codeWords (Extra := Extra) fnAddr mtMemeqWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 0#64⌝ -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E (fnAddr + 0x24#64) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, hK⟩⟩⟩; let rb1 : MachineRegs := { rb with x0 := 0#64 }
  pure_step hRegs, mtMemeqWords, 9, (.logicalShift .W32 .ORR .x0 .xzr .xzr .LSL 0), (fnAddr + 0x28#64), rb, rb1, halign, rb1
  pure_step hRegs, mtMemeqWords, 10, (.ret .x30), rb1.x30, rb1, rb1, halign, rb1
  mt_apply (intro_pure_hyp (Extra := Extra) (⟨pcr_rfl, rfl⟩ : PreservesCalleeRegs rb rb1 ∧ rb1.x0 = 0#64)); mt_intro hP; mt_specialize hK with %rb1 hP hRegs; mt_exact hK

local macro "memeq_finish" hK:ident "," hR':mtSpecArg "," rb':term "," a:term "," dq1:term "," b1:term "," t1:term ","
    b:term "," dq2:term "," b2:term "," t2:term "," rb:term "," hcs':term "," hval:term : tactic =>
  `(tactic| (
    mt_apply (pack_ptsTo_cons $a $dq1 $b1 $t1); mt_frame; mt_intro hA; mt_apply (pack_ptsTo_cons $b $dq2 $b2 $t2); mt_frame; mt_intro hB
    mt_apply (intro_pure_hyp (Extra := Extra) (⟨PreservesCalleeRegs.trans pcr_rfl $hcs', $hval⟩ :
      PreservesCalleeRegs $rb $rb' ∧ ($rb').x0 = (if ($b1 :: $t1 == $b2 :: $t2) then 1#64 else 0#64)))
    mt_intro hP; mt_specialize $hK with %$rb' hP $hR' hA hB; mt_exact $hK))

private theorem mt_memeq_loop {fnAddr : BitVec 64} {dq1 dq2 : DFrac} (halign : fnAddr.toNat % 4 = 0) :
    ∀ (xs1 xs2 : List (BitVec 8)) (a b : BitVec 64) (rb : MachineRegs),
      xs1 ≠ [] → xs1.length = xs2.length → xs1.length < 2 ^ 64 → rb.x0 = a → rb.x1 = b → rb.x2 = BitVec.ofNat 64 xs1.length →
      iprop(codeWords (Extra := Extra) fnAddr mtMemeqWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes a dq1 xs1 ∗ ptsToBytes b dq2 xs2 ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = (if xs1 == xs2 then 1#64 else 0#64)⌝ -∗
              regsOwnAt tid rb' -∗ ptsToBytes a dq1 xs1 -∗ ptsToBytes b dq2 xs2 -∗ wpStop prog stop tid E rb.x30)) ⊢
        wpStop prog stop tid E (fnAddr + 4#64) := by
  intro xs1; induction xs1 with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | cons b1 t1 ih =>
    intro xs2 a b rb _ hlen hlt hx0 hx1 hx2; cases xs2 with | nil => simp at hlen | cons b2 t2 =>
      have htlen : t1.length = t2.length := by simp at hlen; exact hlen
      rw [show ptsToBytes (Extra := Extra) a dq1 (b1 :: t1) = iprop(ptsToBytes a dq1 [b1] ∗ ptsToBytes (a + 1#64) dq1 t1) from ptsToBytes_append a dq1 [b1] t1 (by simp at hlt ⊢; omega),
        show ptsToBytes (Extra := Extra) b dq2 (b2 :: t2) = iprop(ptsToBytes b dq2 [b2] ∗ ptsToBytes (b + 1#64) dq2 t2) from ptsToBytes_append b dq2 [b2] t2 (by simp at hlt ⊢; omega)]
      mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨⟨hA0, hAT⟩, ⟨⟨hB0, hBT⟩, hK⟩⟩⟩⟩⟩
      let rb1 : MachineRegs := { rb with x0 := a + 1#64, x8 := b1.zeroExtend 64 }
      mt_apply (step_ldrb_postIdx1 mtMemeqWords 1 .x0 .x8 dq1 b1 rb rb1 halign rfl (by decide) (by decide) hx0
        (by simp [rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])); mt_frame; mt_intro hRegs hA0
      let rb2 : MachineRegs := { rb1 with x1 := b + 1#64, x9 := b2.zeroExtend 64 }
      mt_apply (step_ldrb_postIdx1 mtMemeqWords 2 .x1 .x9 dq2 b2 rb1 rb2 halign rfl (by decide) (by decide) hx1
        (by simp [rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])); mt_frame; mt_intro hRegs hB0
      let fl1 := AtomSep.subPState (b1.zeroExtend 32) (b2.zeroExtend 32); let rb3 : MachineRegs := { rb2 with pstate := fl1 }
      have htr1 : (b1.zeroExtend 64).truncate 32 = b1.zeroExtend 32 := (by bv_omega); have htr2 : (b2.zeroExtend 64).truncate 32 = b2.zeroExtend 32 := (by bv_omega)
      pure_step hRegs, mtMemeqWords, 3, (.addSubShift .W32 .SUBS .xzr .x8 .x9 .LSL 0), (fnAddr + 0x10#64), rb2, rb3, halign, rb3, rb2, rb1, fl1, htr1, htr2
      by_cases hbeq : b1 = b2
      · subst hbeq; pure_step hRegs, mtMemeqWords, 4, (.bCond .NE 0x14#64), (fnAddr + 0x14#64), rb3, rb3, halign, rb3, fl1
        let fl2 := AtomSep.subPState (BitVec.ofNat 64 (t1.length + 1)) 1#64; let rb4 : MachineRegs := { rb3 with x2 := BitVec.ofNat 64 t1.length, pstate := fl2 }
        have hsub1 : BitVec.ofNat 64 (t1.length + 1) - 1#64 = BitVec.ofNat 64 t1.length := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          have hlt1 : t1.length + 1 < 2 ^ 64 := by simpa using hlt
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : t1.length < 2 ^ 64)]; omega
        pure_step hRegs, mtMemeqWords, 5, (.addSubImm .W64 .SUBS .x2 .x2 1#12 false), (fnAddr + 0x18#64), rb3, rb4, halign, rb4, rb3, rb2, rb1, fl2, hx2, hsub1
        cases t1 with
        | nil => cases t2 with | cons _ _ => simp at htlen | nil =>
            pure_step hRegs, mtMemeqWords, 6, (.bCond .NE (-0x14#64)), (fnAddr + 0x1c#64), rb4, rb4, halign, rb4, fl2
            mt_apply (mt_memeq_ret1 (rb := rb4) halign); mt_frame; mt_intro %rb' %hp hRegs'; obtain ⟨hcs', hx0'⟩ := hp
            memeq_finish hK, hRegs', rb', a, dq1, b1, [], b, dq2, b1, [], rb, hcs', (by simp [hx0'])
        | cons c1 rest1 =>
          have hne1 : BitVec.ofNat 64 (rest1.length + 1 + 1) ≠ 1#64 := fun heq => by
            have h1 := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt)] at h1; change rest1.length + 1 + 1 = 1 at h1; omega
          pure_step hRegs, mtMemeqWords, 6, (.bCond .NE (-0x14#64)), (fnAddr + 4#64), rb4, rb4, halign, rb4, fl2, hne1
          mt_apply (ih t2 (a + 1#64) (b + 1#64) rb4 (List.cons_ne_nil _ _) htlen (by simp at hlt ⊢; omega) rfl rfl rfl)
          mt_frame; mt_intro %rb' %hp hRegs' hAT' hBT'; obtain ⟨hcs', hx0'⟩ := hp
          memeq_finish hK, hRegs', rb', a, dq1, b1, (c1 :: rest1), b, dq2, b1, t2, rb, hcs', (by simpa using hx0')
      · have hne32 : b1.zeroExtend 32 ≠ b2.zeroExtend 32 := fun heq => hbeq (by simpa using congrArg (BitVec.truncate 8) heq)
        pure_step hRegs, mtMemeqWords, 4, (.bCond .NE 0x14#64), (fnAddr + 0x24#64), rb3, rb3, halign, rb3, fl1, hne32
        mt_apply (mt_memeq_ret0 (rb := rb3) halign); mt_frame; mt_intro %rb' %hp hRegs'; obtain ⟨hcs', hx0'⟩ := hp
        memeq_finish hK, hRegs', rb', a, dq1, b1, t1, b, dq2, b2, t2, rb, hcs', (by simp [beq_false_of_ne hbeq, hx0'])

/-- Placement-generic `MtWpUnified` specification for `mt_memeq(a, b, n)` at arbitrary `dq1 dq2`. -/
public theorem mt_memeq_spec {fnAddr a b : BitVec 64} {rb : MachineRegs} {dq1 dq2 : DFrac} {bs1 bs2 : List (BitVec 8)} {n : Nat}
    (halign : fnAddr.toNat % 4 = 0) (hx0 : rb.x0 = a) (hx1 : rb.x1 = b) (hx2 : rb.x2 = BitVec.ofNat 64 n)
    (hlen1 : bs1.length = n) (hlen2 : bs2.length = n) (hn : n < 2 ^ 64) :
    iprop(codeWords (Extra := Extra) fnAddr mtMemeqWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes a dq1 bs1 ∗ ptsToBytes b dq2 bs2 ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = (if bs1 == bs2 then 1#64 else 0#64)⌝ -∗
            regsOwnAt tid rb' -∗ ptsToBytes a dq1 bs1 -∗ ptsToBytes b dq2 bs2 -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnAddr := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hA, ⟨hB, hK⟩⟩⟩⟩⟩; mt_apply (wpStop_pc_eq (by bv_omega : fnAddr = fnAddr + BitVec.ofNat 64 (4 * 0)))
  cases n with
  | zero => cases bs1 with | cons _ _ => simp at hlen1 | nil => cases bs2 with | cons _ _ => simp at hlen2 | nil =>
      pure_step hRegs, mtMemeqWords, 0, (.cbz .W64 false .x2 0x1c#64), (fnAddr + 0x1c#64), rb, rb, halign, hx2
      mt_apply (mt_memeq_ret1 (rb := rb) halign); mt_frame; mt_intro %rb' %hp hRegs'; obtain ⟨hcs, hx0'⟩ := hp
      mt_apply (intro_pure_hyp (Extra := Extra) (⟨hcs, by simp [hx0']⟩ : PreservesCalleeRegs rb rb' ∧ rb'.x0 = (if (([] : List (BitVec 8)) == []) then 1#64 else 0#64)))
      mt_intro hP; mt_specialize hK with %rb' hP hRegs' hA hB; mt_exact hK
  | succ k =>
    have hnz : BitVec.ofNat 64 (k + 1) ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this; omega
    pure_step hRegs, mtMemeqWords, 0, (.cbz .W64 false .x2 0x1c#64), (fnAddr + 4#64), rb, rb, halign, hx2, beq_false_of_ne hnz
    mt_apply (mt_memeq_loop (dq1 := dq1) (dq2 := dq2) halign bs1 bs2 a b rb (fun h => by simp [h] at hlen1) (by omega) (by omega) hx0 hx1 (by rw [hlen1, hx2])); mt_frame

/-! ## 6. `_start` & `mt_exit_group` Specifications -/

/-- Specification for `mt_exit_group(code)` (`mov w8, #94; svc #0`). -/
public theorem mt_exit_group_spec {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {fnAddr : BitVec 64} {rb : MachineRegs} {outBs errBs : List (BitVec 8)} {dq : DFrac} {entries : FsPath → Option FsEntry}
    (halign : fnAddr.toNat % 4 = 0)
    (hpost : ∀ (ms' : MtState) (tr' : List Arm64.Effect), ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited ⟨rb.x0 &&& 0xff#64, none, outBs, errBs, ms'.shared.fs⟩) tr') :
    iprop(codeWords (Extra := Extra) fnAddr mtExitGroupWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragStdout outBs)) ∗ ownMtFrag (atTid tid (fragStderr errBs)) ∗ ownMtFrag (atTid tid (fragFsEntries dq entries))) ⊢
      wpStop Program.pureMem (termStop Φ_exit) tid E fnAddr := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hOut, ⟨hErr, hFs⟩⟩⟩⟩⟩; mt_apply (wpStop_pc_eq (by bv_omega : fnAddr = fnAddr + BitVec.ofNat 64 (4 * 0)))
  let rb1 : MachineRegs := { rb with x8 := SYS_EXIT_GROUP }
  pure_step hRegs, mtExitGroupWords, 0, (.moveWide .W32 .MOVZ .x8 0x5e#16 0), (fnAddr + 4#64), rb, rb1, halign, rb1, SYS_EXIT_GROUP
  have hexit := wpModeStop_exit_group (Extra := Extra) (m := .div) (prog := Program.pureMem) (Φ_exit := Φ_exit)
    (tid := tid) (E := E) (pc := fnAddr + 4#64) (rb := rb1) (outBytes := outBs) (errBytes := errBs) (dq := dq) (entries := entries)
    rfl (mod4_add halign (by decide)) rfl hpost
  rw [wpModeStop_div] at hexit; mt_apply hexit; mt_splitl []
  · mt_apply (codeWords_lookup (pc := fnAddr) (ws := mtExitGroupWords) 1 rfl (by bv_omega)); mt_exact hCode
  · mt_frame

/-- Specification for the 3-instruction exit tail of `_start` at `startAddr + 4#64`. -/
public theorem start_tail_exit_spec {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {startAddr : BitVec 64} {rb' : MachineRegs} {outBs : List (BitVec 8)} {dq : DFrac} {entries : FsPath → Option FsEntry}
    (halign : startAddr.toNat % 4 = 0)
    (hpost : ∀ (ms' : MtState) (out : ProcessOutcome) (tr' : List Arm64.Effect),
      out.exitCode = 0#64 → out.signal = none → out.stderr = [] → Φ_exit ms' (.exited out) tr') :
    iprop(codeWords (Extra := Extra) (startAddr + 4#64) startTailWords ∗ erasedTrace ∗ regsOwnAt mainTid rb' ∗
          ownMtFrag (atTid mainTid (fragStdout outBs)) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗ ownMtFrag (atTid mainTid (fragFsEntries dq entries))) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid E (startAddr + 4#64) := by
  have hal4 : (startAddr + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  mt_start as ⟨#hTail, ⟨#hEr, ⟨hRegs, ⟨hOut, ⟨hErr, hFs⟩⟩⟩⟩⟩
  mt_apply (wpStop_pc_eq (by bv_omega : startAddr + 4#64 = (startAddr + 4#64) + BitVec.ofNat 64 (4 * 0)))
  let rb1 : MachineRegs := { rb' with x0 := 0#64 }; let rb2 : MachineRegs := { rb1 with x8 := SYS_EXIT_GROUP }
  pure_step hRegs, startTailWords, 0, (.moveWide .W64 .MOVZ .x0 0#16 0), ((startAddr + 4#64) + 4#64), rb', rb1, hal4, rb1
  pure_step hRegs, startTailWords, 1, (.moveWide .W64 .MOVZ .x8 0x5e#16 0), ((startAddr + 4#64) + 8#64), rb1, rb2, hal4, rb2, SYS_EXIT_GROUP
  have hexit := wpModeStop_exit_group (Extra := Extra) (m := .div) (prog := Program.pureMem) (Φ_exit := Φ_exit)
    (tid := mainTid) (E := E) (pc := (startAddr + 4#64) + 8#64) (rb := rb2) (outBytes := outBs) (errBytes := []) (dq := dq) (entries := entries)
    rfl (mod4_add hal4 (by decide)) rfl (fun ms' tr' _ => hpost ms' _ tr' (by simp [rb2, rb1]) rfl rfl)
  rw [wpModeStop_div] at hexit; mt_apply hexit; mt_splitl []
  · mt_apply (codeWords_lookup (pc := startAddr + 4#64) (ws := startTailWords) 2 rfl (by bv_omega)); mt_exact hTail
  · mt_frame

/-- Placement-generic `MtWpUnified` specification for `_start` (`bl c_main; mov x0,#0; mov x8,#94; svc #0`). -/
public theorem start_spec {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {startAddr cMainAddr : BitVec 64} {blWord : BitVec 32} {rb : MachineRegs}
    (halign : startAddr.toNat % 4 = 0) (hbl : Arm64.decode blWord = some (.bl (cMainAddr - startAddr)))
    (hpost : ∀ (ms' : MtState) (out : ProcessOutcome) (tr' : List Arm64.Effect),
      out.exitCode = 0#64 → out.signal = none → out.stderr = [] → Φ_exit ms' (.exited out) tr') :
    iprop(codeWords (Extra := Extra) startAddr (startWords blWord) ∗ erasedTrace ∗ regsOwnAt mainTid rb ∗
          (regsOwnAt mainTid { rb with x30 := startAddr + 4#64 } -∗
            (∀ (rb' : MachineRegs) (outBs : List (BitVec 8)) (dq : DFrac) (entries : FsPath → Option FsEntry),
              regsOwnAt mainTid rb' -∗ ownMtFrag (atTid mainTid (fragStdout outBs)) -∗ ownMtFrag (atTid mainTid (fragStderr [])) -∗
              ownMtFrag (atTid mainTid (fragFsEntries dq entries)) -∗ wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ (startAddr + 4#64)) -∗
            wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ cMainAddr)) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ startAddr := by
  rw [startWords, codeWords_cons]; mt_start as ⟨⟨#hBlCode, #hTailCode⟩, ⟨#hEr, ⟨hRegs, hMain⟩⟩⟩
  have hev0 : evalPureWord? startAddr blWord rb = some (cMainAddr, { rb with x30 := startAddr + 4#64 }) := by
    dsimp only [evalPureWord?]; rw [hbl]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.writeReg64, MachineRegs.writeGpr, show startAddr + (cMainAddr - startAddr) = cMainAddr by bv_omega]
  mt_apply (wpStop_pure_step halign hev0); mt_frame; mt_intro hRegs
  mt_specialize hMain with hRegs; mt_apply hMain; mt_intro %rb' %outBs %dq %entries hR' hOut hErr hFs
  mt_apply (start_tail_exit_spec (rb' := rb') (outBs := outBs) (dq := dq) (entries := entries) halign hpost); mt_frame

/-- Specialization of `start_spec` to `MtPanicFreeExitPhi`. -/
public theorem start_spec_panicFree {startAddr cMainAddr : BitVec 64} {blWord : BitVec 32} {rb : MachineRegs}
    (halign : startAddr.toNat % 4 = 0) (hbl : Arm64.decode blWord = some (.bl (cMainAddr - startAddr))) :
    iprop(codeWords (Extra := Extra) startAddr (startWords blWord) ∗ erasedTrace ∗ regsOwnAt mainTid rb ∗
          (regsOwnAt mainTid { rb with x30 := startAddr + 4#64 } -∗
            (∀ (rb' : MachineRegs) (outBs : List (BitVec 8)) (dq : DFrac) (entries : FsPath → Option FsEntry),
              regsOwnAt mainTid rb' -∗ ownMtFrag (atTid mainTid (fragStdout outBs)) -∗ ownMtFrag (atTid mainTid (fragStderr [])) -∗
              ownMtFrag (atTid mainTid (fragFsEntries dq entries)) -∗ wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ (startAddr + 4#64)) -∗
            wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ cMainAddr)) ⊢
      wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ startAddr :=
  start_spec halign hbl (fun _ _ _ h0 hs he => ⟨h0, hs, he⟩)

end Specs

end CaseStudies.MiniThreadRT.Proofs.Runtime
