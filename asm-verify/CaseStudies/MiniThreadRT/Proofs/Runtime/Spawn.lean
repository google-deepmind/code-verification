/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Object.Types

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.SpscRing
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Core.LinuxMemHelpers
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified `mt_spawn` Specification (`CaseStudies.MiniThreadRT.Proofs.Runtime.Spawn`)

Placement-generic, `{Extra}`-polymorphic `MtWpUnified` (`wpStop Program.pureMem`) specification for
`MiniThreadRT`'s freestanding AArch64 thread spawner `mt_spawn(fn, arg, stack_top)` (18 insns, 72 bytes,
0 relocations): handles 1st..Nth spawns uniformly (`singleThread (.own 1) ∨ multiThreaded`), retries
`-EAGAIN`/`-ENOMEM` via `mt_loeb` preserving `P_child` and the worker stack, and exports `codeWords`
and `codeAtomRealizesSlice` specs plus `mt_spawn_exit_epilogue`.
-/

set_option autoImplicit false
local stepindex Nat
namespace CaseStudies.MiniThreadRT.Proofs.Runtime
open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep (MachineRegs UserVaMapped ExclOptRel DfracAgreeOptRel fragRegs fragRegsCore fragTpidr fragTpidrCore
  fragPtsTo fragPtsToUninit fragCodeAt fragSigAltStack fragSigMask fragSigPending arm64LinuxCpuView MachineRelProp
  machineRelPropCore_setMem_writeBytes_uninit canRead_and_readBytes_of_fragPtsToCore canWrite_of_fragPtsToUninitCore
  write64_eq_writeBytes_core writeBytes_append_core exclOptRel_op_some_frame_none)
open AtomSep.MtIris ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm Iris Iris.BI Iris.OFE Iris.ORA Iris.UORA

private theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra} (h : A ⊢ B) :
    iprop(A ∗ (B -∗ Q)) ⊢ Q := (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))
private theorem pure_observe {Extra : Nat → Iris.GFunctor} {A Q : MtIPropFor Extra} {φ : Prop} (h : A ⊢ iprop(⌜φ⌝)) :
    iprop(A ∗ (∀ (_ : φ), A -∗ Q)) ⊢ Q :=
  wand_elim ((and_intro h .rfl).trans (imp_elim (pure_elim' fun hφ => imp_intro (and_elim_r.trans (wand_intro ((sep_mono .rfl (forall_elim hφ)).trans (sep_comm.mp.trans (wand_elim .rfl))))))))
private theorem bupd_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra} (h : A ⊢ iprop(|==> B)) :
    iprop(A ∗ (B -∗ |==> Q)) ⊢ iprop(|==> Q) :=
  (sep_mono h .rfl).trans (BIUpdate.frame_right.trans ((BIUpdate.mono (sep_comm.mp.trans (wand_elim .rfl))).trans Iris.bupd_trans))
private theorem traceChan_exists_bupd {Extra : Nat → Iris.GFunctor} (tr delta : List Arm64.Effect) :
    iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ erasedTrace) ⊢ iprop(|==> (∃ rem' : Nat, ownTraceChanAuth (tr ++ delta) rem')) :=
  sep_exists_right.mp.trans (exists_elim fun rem => (traceChan_erased_bupd tr delta rem).trans (BIUpdate.mono sep_elim_left))
private theorem wpStop_step_one {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {A B : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B))) :
    Iris.BI.BIBase.sep A (Iris.BI.BIBase.later (Iris.BI.BIBase.wand (£ 1) (Iris.BI.BIBase.wand B (wpStop prog stop tid E pc')))) ⊢ wpStop prog stop tid E pc :=
  (emp_sep.mpr.trans (sep_mono (wpStop_step_later_ipm hstep) .rfl)).trans (sep_assoc.mpr.trans ((sep_mono (wand_elim .rfl) .rfl).trans (wand_elim .rfl)))
private theorem ownMtStateAuth_codeWord_obs {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {pc : BitVec 64} {word : BitVec 32} {inst : Instr} (hts : ms.threads tid = some ts) (hpc : ts.pc = pc) (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ⊢ iprop(⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ prog.fetchState (ms.toThreadSingle ts) = some inst⌝) := by
  rw [codeWord_eq_atTid tid]; exact (ownMtStateAuth_frag_agree ms _).trans (pure_mono fun h => ⟨h.1, h.2.1, fetchState_of_mtRel hts hpc halign hdec h.2.2⟩)

private theorem finish_applyThreadSingle {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {ms : GhostMtState} {tid os : Tid} {ts : ThreadState} {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool} {tr : List Arm64.Effect} {Post : GhostMtState → MtIPropFor Extra}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none) (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running) (haw : ts.futexWait = none) (hrun' : s'.status = .Running) :
    iprop(erasedTrace ∗ ownMtStateAuth (Extra := Extra) (ms.applyThreadSingle tid ts s' newMon invOthers) ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
          (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗ Post (ms.applyThreadSingle tid ts s' newMon invOthers)) ⊢
      iprop(|==> (∃ ms' : GhostMtState,
        ⌜ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers ∧ GhostMtStepRel ms ms' tid⌝ ∗
        MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) ∗ Post ms' ∗
        wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
        (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else emp))) := by
  let ms1 := ms.applyThreadSingle tid ts s' newMon invOthers
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hnot_gt : ¬ ms1.nextTid > ms.nextTid := Nat.lt_irrefl _
  mt_start as ⟨#hEr, ⟨hAuth', ⟨hSp, ⟨hTr, ⟨hBlk, ⟨hEm', hPost⟩⟩⟩⟩⟩⟩
  mt_apply (bupd_cut (traceChan_exists_bupd tr (mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)))); mt_splitl [hTr]; · mt_frame
  mt_intro hTr'; mt_modintro; mt_exists ms1; simp only [hnot_gt, ↓reduceIte]
  mt_splitl []; · mt_pure; exact ⟨ms_applyThreadSingle_of_lthreads hl, ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers⟩
  mt_splitl [hAuth', hSp, hTr', hBlk, hEm']
  · mt_cases hTr' as ⟨%rem', hTr'⟩; mt_apply (mtStateInterpStop_applyThreadSingle_running (rem' := rem') hwf hge hts hrun haw hrun'); mt_frame
  · mt_splitl [hPost]; · mt_exact hPost
    mt_splitl []; · mt_apply wokenRegsPoolU_applyThreadSingle; mt_frame
    mt_frame

private theorem ite2_eq_some {α β : Type} [BEq α] [LawfulBEq α] {a b c : α} {x y : β} {f : α → Option β} {z : β}
    (h : (if a == b then some x else if a == c then some y else f a) = some z) : (a = b ∧ z = x) ∨ (a ≠ b ∧ a = c ∧ z = y) ∨ (a ≠ b ∧ a ≠ c ∧ f a = some z) := by
  by_cases h1 : a = b; · subst h1; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨rfl, h.symm⟩
  simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : a = c; · subst h2; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; exact Or.inr (Or.inl ⟨h1, rfl, h.symm⟩)
  simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr (Or.inr ⟨h1, h2, h⟩)

/-! ## 1. `mt_spawn` Machine Words & Code-Atom Bridge -/
/-- Exact 18 AArch64 machine words of `MiniThreadRT`'s `mt_spawn` (`72` bytes, zero relocations). -/
@[expose] public def mtSpawnWords : List (BitVec 32) :=
  [ 0xd1004049#32, 0xa9000520#32, 0xaa0903e1#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2801b88#32, 0xd281e000#32, 0xf2a000a0#32,
    0xd4000001#32, 0xb4000060#32, 0xb7ffff80#32, 0xd65f03c0#32, 0xa8c103e9#32, 0xd63f0120#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32 ]

private theorem mt_spawnAtom_matches_words :
    CaseStudies.MiniThreadRT.Mt.mt_spawnAtom.relocs = [] ∧ CaseStudies.MiniThreadRT.Mt.mt_spawnAtom.bytes = wordsToBytes mtSpawnWords ∧ 4 ∣ Nat.max CaseStudies.MiniThreadRT.Mt.mt_spawnAtom.align 4 := ⟨rfl, rfl, by decide⟩

private theorem atom_align4 {atom : AtomSep.ObjLink.CodeAtom} {pl : AtomSep.ObjLink.LinkPlacement} {slice : List (BitVec 8)}
    (halignAtom : 4 ∣ Nat.max atom.align 4) (hreal : AtomSep.ObjLink.codeAtomRealizesSlice atom pl slice = true) : (pl.atomAddr atom.id).toNat % 4 = 0 := by
  unfold AtomSep.ObjLink.codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true, beq_iff_eq] at hreal
  exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans halignAtom (Nat.dvd_of_mod_eq_zero hreal.1.1.1.2))

/-- Extract `codeWords (pl.atomAddr atom.id) mtSpawnWords` from a realized `mt_spawn` code atom. -/
public theorem codeWords_mtSpawn_of_codeAtom {Extra : Nat → Iris.GFunctor} {atom : AtomSep.ObjLink.CodeAtom} {pl : AtomSep.ObjLink.LinkPlacement} {slice : List (BitVec 8)}
    (hnoRelocs : atom.relocs = []) (hbytes : atom.bytes = wordsToBytes mtSpawnWords) (hreal : AtomSep.ObjLink.codeAtomRealizesSlice atom pl slice = true) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢ codeWords (pl.atomAddr atom.id) mtSpawnWords := by
  rw [(codeAtomRealizesSlice_eq_bytes_of_noRelocs hnoRelocs hreal).trans hbytes]; exact codeWords_of_frag (pl.atomAddr atom.id) mtSpawnWords (by decide)

/-! ## 2. Single-Step Rules for `stp x0, x1, [x9]` and `ldp x9, x0, [sp], #0x10` -/

private theorem extractLsb'_append_eq {n m k k' : Nat} (hk : k' = k + m) (v : BitVec 64) :
    v.extractLsb' k' n ++ v.extractLsb' k m = v.extractLsb' k (n + m) := by
  subst hk; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < m
  · simp [h, show i < n + m by omega]
  · simp [h, show i - m < n by omega, show k + m + (i - m) = k + i by omega, show i < n + m by omega]

private theorem read64_of_read8_leBytes64 {m : Memory} {addr v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) : m.read64 addr = v := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64; rw [h0, h1, h2, h3, h4, h5, h6, h7]; dsimp only
  rw [extractLsb'_append_eq (k' := 56) (k := 48) rfl, extractLsb'_append_eq (k' := 48) (k := 40) rfl, extractLsb'_append_eq (k' := 40) (k := 32) rfl, extractLsb'_append_eq (k' := 32) (k := 24) rfl, extractLsb'_append_eq (k' := 24) (k := 16) rfl, extractLsb'_append_eq (k' := 16) (k := 8) rfl, extractLsb'_append_eq (k' := 8) (k := 0) rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem ptsTo64_obs {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {addr v : BitVec 64} (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr (.own 1) v) ⊢ iprop(⌜ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v ∧ ms.shared.mem.canWrite addr 8 = true⌝) := by
  rw [ptsTo64_eq_atTid tid]; refine (ownMtStateAuth_frag_agree ms _).trans (pure_mono fun h => ?_)
  have hm := ((mtMachineRelProp_threadSingle_iff hts _).mp h.2.2).2.1; rw [projectTid_atTid] at hm
  have hm1 : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr (.own 1) (leBytes64 v) • UORA.unit) := by rwa [ORA.unit_right_id_L]
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hm1; have hcw := canWrite_of_fragPtsToUninitCore arm64LinuxCpuView (ptsTo_to_uninit_rel (by simp [leBytes64]) hm1)
  exact ⟨by simpa [leBytes64, arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcr.2.1, read64_of_read8_leBytes64 fun i hi => hcr.2.2.2 i hi, by simpa [leBytes64, arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcw.2⟩

private theorem obs_code_regs_pair {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {pc ea v0 v1 : BitVec 64} {word : BitVec 32} {inst : Instr} {rb : MachineRegs} (hts : ms.threads tid = some ts) (hpc : ts.pc = pc) (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) v0 ∗ ptsTo64 (ea + 8#64) (.own 1) v1) ⊢
      iprop(⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ prog.fetchState (ms.toThreadSingle ts) = some inst ∧ MachineRegs.ofState (ms.toThreadSingle ts) = rb ∧
             (ms.shared.mem.canRead ea 8 = true ∧ ms.shared.mem.read64 ea = v0 ∧ ms.shared.mem.canWrite ea 8 = true) ∧
             (ms.shared.mem.canRead (ea + 8#64) 8 = true ∧ ms.shared.mem.read64 (ea + 8#64) = v1 ∧ ms.shared.mem.canWrite (ea + 8#64) 8 = true)⌝) := by
  mt_start as ⟨hAuth, ⟨#hCW, ⟨hR, ⟨hP0, hP1⟩⟩⟩⟩
  mt_apply (pure_observe (ownMtStateAuth_codeWord_obs (prog := prog) hts hpc halign hdec)); mt_splitl [hAuth]; (focus mt_frame); mt_intro %h1 ⟨hAuth, _⟩
  mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts)); mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %h2 ⟨hAuth, hR⟩
  mt_apply (pure_observe (ptsTo64_obs (addr := ea) (v := v0) hts)); mt_splitl [hAuth, hP0]; (focus mt_frame); mt_intro %h3 ⟨hAuth, hP0⟩
  mt_apply (pure_observe (ptsTo64_obs (addr := ea + 8#64) (v := v1) hts)); mt_splitl [hAuth, hP1]; (focus mt_frame); mt_intro %h4 _; mt_pure; exact ⟨h1.1, h1.2.1, h1.2.2, h2, h3, h4⟩

private theorem wpOneStep_stp64_x0_x1_x9 {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea old0 old1 : BitVec 64} {rb : MachineRegs} {r : ExclRes} (halign : pc.toNat % 4 = 0) (hea : rb.x9 = ea) :
    iprop(codeWord (Extra := Extra) pc 0xa9000520#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 ea (.own 1) old0 ∗ ptsTo64 (ea + 8#64) (.own 1) old1) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗ ptsTo64 ea (.own 1) rb.x0 ∗ ptsTo64 (ea + 8#64) (.own 1) rb.x1)) := by
  have hdec : Arm64.decode 0xa9000520#32 = some (.stp .W64 .x0 .x1 (.Offset .x9 0#64)) := by decide
  have hnot_svc : (.stp .W64 .x0 .x1 (.Offset .x9 0#64) : Instr) ≠ .system false 0#16 := fun h => by cases h
  apply wpOneStepModeStop_tot_intro_running; intro ms os ts tr hwf hge hl htrun hpc haw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  mt_start as ⟨⟨#hCW, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hP0, hP1⟩⟩⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hEm⟩⟩⟩⟩⟩
  mt_apply (pure_observe (obs_code_regs_pair (prog := prog) (ea := ea) (v0 := old0) (v1 := old1) (rb := rb) hts hpc halign hdec)); mt_splitl [hAuth, hR, hP0, hP1]; · mt_frame
  mt_intro %hobs ⟨hAuth, ⟨_, ⟨hR, ⟨hP0, hP1⟩⟩⟩⟩; obtain ⟨hva, hsig, hfetch, hrb, ⟨_, _, hcw0⟩, ⟨_, _, hcw1⟩⟩ := hobs
  mt_apply (pure_observe (ownMtStateAuth_movprfxInv (Extra := Extra) ms)); mt_splitl [hAuth]; · mt_exact hAuth
  mt_intro %hmov_ms hAuth; have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts; let s' := execInstPure (.stp .W64 .x0 .x1 (.Offset .x9 0#64)) s
  have hs_x9 : s.readReg64 .x9 = ea := (by rw [← MachineRegs.readReg64_ofState, hrb]; exact hea)
  have hs_x0 : s.readReg64 .x0 = rb.x0 := (by rw [← MachineRegs.readReg64_ofState, hrb]; rfl); have hs_x1 : s.readReg64 .x1 = rb.x1 := (by rw [← MachineRegs.readReg64_ofState, hrb]; rfl)
  have huntag0 : s.untagDataAddr ea = ea := AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw0
  have huntag1 : s.untagDataAddr (ea + 8#64) = ea + 8#64 := AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  have hs'_eq : s' = (s.storeMem ((s.mem.write64 ea rb.x0).write64 (ea + 8#64) rb.x1)).advancePC := by
    simp only [s', execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, hs_x9, BitVec.add_zero, huntag0, huntag1, MemWidth.bytes, show s.mem = ms.shared.mem from rfl, hcw0, hcw1, Bool.and_self, Mem.writeSized, hs_x0, hs_x1]
  have hmem_wb : s'.mem = s.mem.writeBytes ea (leBytes64 rb.x0 ++ leBytes64 rb.x1) := by
    rw [hs'_eq]; change (s.mem.write64 ea rb.x0).write64 (ea + 8#64) rb.x1 = _; rw [write64_eq_writeBytes_core, write64_eq_writeBytes_core, ← writeBytes_append_core]; rfl
  have hex_det : (Arm64.execInst (.stp .W64 .x0 .x1 (.Offset .x9 0#64)) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  mt_splitl []; · mt_pure; exact ⟨_, MtStep.exec hge hos_ms htrun haw hfetch hnot_svc hex_det⟩
  mt_intro %ms'_raw %hmt; rw [mtStep_exec_inv hos_ms haw hfetch hnot_svc hmt hmov (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (hdep := mtStateWfU_sigTrampolineDepth hwf hts)]
  rw [show execThreadPure ms.ms os ts (.stp .W64 .x0 .x1 (.Offset .x9 0#64)) = ms.ms.applyThreadSingle os ts s' s'.exclMon true from rfl]
  let ms1 := ms.applyThreadSingle tid ts s' s'.exclMon true
  have hpc' : s'.pc = pc + 4#64 := by rw [hs'_eq]; change s.pc + 4#64 = pc + 4#64; rw [show s.pc = ts.pc from rfl, hpc]
  have hrun' : s'.status = .Running := (by rw [hs'_eq]; exact htrun); have hrb' : MachineRegs.ofState s' = rb := (by rw [hs'_eq]; exact hrb)
  have hva' : UserVaMapped ms1.shared.mem := by simp only [ms1, GhostMtState.shared, GhostMtState.applyThreadSingle, MtState.applyThreadSingle, hmem_wb]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hva ea _
  have hsig' : MtSigStateInv ms1 := mtSigStateInv_applyThreadSingle hts hsig (by rw [hs'_eq]; rfl)
  have hmon_pres : ExclMonPreservedOrCleared ms ms1 :=
    exclMonPreservedOrCleared_applyThreadSingle hts (Or.inl (by rw [hs'_eq]; rfl))
  have hupd_mem : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old0 ∗ ptsTo64 (ea + 8#64) (.own 1) old1) ⊢ iprop(|==> (ownMtStateAuth ms1 ∗ ptsTo64 ea (.own 1) rb.x0 ∗ ptsTo64 (ea + 8#64) (.own 1) rb.x1)) := by
    simp only [ptsTo64_eq_atTid tid, ← ownMtFrag_op, ← atTid_op]
    rw [show fragPtsTo ea (.own 1) (leBytes64 old0) • fragPtsTo (ea + 8#64) (.own 1) (leBytes64 old1) = fragPtsTo ea (.own 1) (leBytes64 old0 ++ leBytes64 old1) from (AtomSep.fragPtsTo_append (by simp [leBytes64])).symm,
        show fragPtsTo ea (.own 1) (leBytes64 rb.x0) • fragPtsTo (ea + 8#64) (.own 1) (leBytes64 rb.x1) = fragPtsTo ea (.own 1) (leBytes64 rb.x0 ++ leBytes64 rb.x1) from (AtomSep.fragPtsTo_append (by simp [leBytes64])).symm]
    refine ownMtStateAuth_frag_update hva' hsig' (fun ff _ _ hprev => ?_) (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr (by unfold fragPtsTo; trivial))
      (fun ff hdit => mtDitRel_applyThreadSingle hts (by rw [hs'_eq]; rfl) (mtDitRel_mono_right hdit)) (fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr (by unfold fragPtsTo; trivial))
      (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h (by rw [hs'_eq]; rfl))
      (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (by rw [hs'_eq]; exact mtMovprfxInv_toThreadSingle h hts))
      (hhw' := fun ff _ hhw => mtHwMonRel_conc_preserved_swap
        (fun _ => rfl) (fun _ => rfl)
        rfl rfl (by change s'.zvaGranule = ms.shared.zvaGranule; rw [hs'_eq]; rfl)
        (by change s'.cacheLine = ms.shared.cacheLine; rw [hs'_eq]; rfl) hmon_pres hhw
        (hcpu := by change s'.cpu = ms.shared.cpu; rw [hs'_eq]; rfl))
    have hframe := mtMachineRelProp_mono_right hprev; have hm_prev := ((mtMachineRelProp_threadSingle_iff hts _).mp hprev).2.1; rw [projectTid_op, projectTid_atTid] at hm_prev
    have hm_u : MachineRelProp s (fragPtsToUninit ea (leBytes64 rb.x0 ++ leBytes64 rb.x1).length • projectTid tid ff) := by
      rw [show (leBytes64 rb.x0 ++ leBytes64 rb.x1).length = (leBytes64 old0 ++ leBytes64 old1).length from rfl]; exact ptsTo_to_uninit_rel (by simp [leBytes64]) hm_prev
    have hm_next : MachineRelProp s' (fragPtsTo ea (.own 1) (leBytes64 rb.x0 ++ leBytes64 rb.x1) • projectTid tid ff) :=
      machineRelPropCore_setMem_writeBytes_uninit arm64LinuxCpuView (s := s) (s' := s') (ea := ea) (newBs := leBytes64 rb.x0 ++ leBytes64 rb.x1) (bf := projectTid tid ff) hmem_wb
        (by simpa [arm64LinuxCpuView, MachineRegs.ofState] using hrb'.trans hrb.symm) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) hm_u (hicache := fun _ => by rw [hs'_eq]; exact Nat.le_refl _)
    have hfr_ts := (mtMachineRelProp_threadSingle_iff hts ff).mp hframe
    exact mtMachineRelProp_applyThreadSingle hts hframe hm_next hfr_ts.2.2.2.2.1 hfr_ts.2.2.2.2.2.1
  have htn : threadNextU (ms.applyThreadSingle tid ts s' s'.exclMon true) tid = .runnable (pc + 4#64) := hpc' ▸ threadNextU_applyThreadSingle_running hge hrun'
  mt_apply (bupd_cut hupd_mem); mt_splitl [hAuth, hP0, hP1]; · mt_frame
  mt_intro ⟨hAuth', ⟨hP0', hP1'⟩⟩; mt_apply (bupd_cut (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (r := r))); mt_splitl [hEm, hEx]; · mt_frame
  mt_intro ⟨hEm', hEx'⟩; mt_apply (finish_applyThreadSingle hwf hge hl htrun haw hrun'); mt_frame; rw [htn]; mt_pure; rfl
private theorem wpOneStep_ldp64_x9_x0_post16 {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea v0 v1 : BitVec 64} {rb : MachineRegs} (halign : pc.toNat % 4 = 0) (hsp16 : rb.sp.toNat % 16 = 0) (hea : rb.sp = ea) :
    iprop(codeWord (Extra := Extra) pc 0xa8c103e9#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) v0 ∗ ptsTo64 (ea + 8#64) (.own 1) v1) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid { rb with sp := ea + 16#64, x9 := v0, x0 := v1 } ∗ ptsTo64 ea (.own 1) v0 ∗ ptsTo64 (ea + 8#64) (.own 1) v1)) := by
  have hdec : Arm64.decode 0xa8c103e9#32 = some (.ldp .W64 false .x9 .x0 (.PostIndex .sp 16#64)) := by decide
  have hnot_svc : (.ldp .W64 false .x9 .x0 (.PostIndex .sp 16#64) : Instr) ≠ .system false 0#16 := fun h => by cases h
  apply wpOneStepModeStop_tot_intro_running; intro ms os ts tr hwf hge hl htrun hpc haw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  mt_start as ⟨⟨#hCW, ⟨#hEr, ⟨hR, ⟨hP0, hP1⟩⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hEm⟩⟩⟩⟩⟩
  mt_apply (pure_observe (obs_code_regs_pair (prog := prog) (ea := ea) (v0 := v0) (v1 := v1) (rb := rb) hts hpc halign hdec)); mt_splitl [hAuth, hR, hP0, hP1]; · mt_frame
  mt_intro %hobs ⟨hAuth, ⟨_, ⟨hR, ⟨hP0, hP1⟩⟩⟩⟩; obtain ⟨hva, hsig, hfetch, hrb, ⟨hcr0, hr0, _⟩, ⟨hcr1, hr1, _⟩⟩ := hobs
  mt_apply (pure_observe (ownMtStateAuth_movprfxInv (Extra := Extra) ms)); mt_splitl [hAuth]; · mt_exact hAuth
  mt_intro %hmov_ms hAuth; have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts; let s' := execInstPure (.ldp .W64 false .x9 .x0 (.PostIndex .sp 16#64)) s
  have hs_sp : s.sp = ea := by simpa [MachineRegs.ofState, hea] using congrArg MachineRegs.sp hrb
  have hchk : checkAddrSPAligned s (.PostIndex .sp 16#64) = true := by
    have h16 : (s.sp &&& 0b1111#64) = 0#64 := by rw [hs_sp, ← hea]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_and, BitVec.toNat_ofNat]; rw [show (15 % 2 ^ 64 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact hsp16
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, CpuState.spAligned, h16, beq_self_eq_true]
  have huntag0 : s.untagDataAddr ea = ea := AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr0
  have huntag1 : s.untagDataAddr (ea + 8#64) = ea + 8#64 := AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
  have hs'_eq : s' = (((s.writeReg64 .sp (ea + 16#64)).writeReg64 .x9 v0).writeReg64 .x0 v1).advancePC := by
    simp only [s', execInstPure, execLdp, hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, CpuState.readReg64, hs_sp, huntag0, huntag1, MemWidth.bytes, show s.mem = ms.shared.mem from rfl, hcr0, hcr1, Bool.and_self, Mem.readSized, hr0, hr1, CpuState.writeReg]
  have hex_det : (Arm64.execInst (.ldp .W64 false .x9 .x0 (.PostIndex .sp 16#64)) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  mt_splitl []; · mt_pure; exact ⟨_, MtStep.exec hge hos_ms htrun haw hfetch hnot_svc hex_det⟩
  mt_intro %ms'_raw %hmt; rw [mtStep_exec_inv hos_ms haw hfetch hnot_svc hmt hmov (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (hdep := mtStateWfU_sigTrampolineDepth hwf hts)]
  rw [show execThreadPure ms.ms os ts (.ldp .W64 false .x9 .x0 (.PostIndex .sp 16#64)) = ms.ms.applyThreadSingle os ts s' s'.exclMon false from rfl]
  have hpc' : s'.pc = pc + 4#64 := by rw [hs'_eq]; change s.pc + 4#64 = pc + 4#64; rw [show s.pc = ts.pc from rfl, hpc]
  have hrun' : s'.status = .Running := (by rw [hs'_eq]; exact htrun); have hmem' : s'.mem = ms.shared.mem := (by rw [hs'_eq]; rfl)
  have hrb' : MachineRegs.ofState s' = { rb with sp := ea + 16#64, x9 := v0, x0 := v1 } := by rw [hs'_eq]; change MachineRegs.ofState (((s.writeReg64 .sp (ea + 16#64)).writeReg64 .x9 v0).writeReg64 .x0 v1) = _; simp only [MachineRegs.ofState_writeReg64]; rw [hrb]; rfl
  have htn : threadNextU (ms.applyThreadSingle tid ts s' s'.exclMon false) tid = .runnable (pc + 4#64) := hpc' ▸ threadNextU_applyThreadSingle_running hge hrun'
  mt_apply (bupd_cut (mtStateAuth_update_regs_apply (Extra := Extra) (rb := rb) (newMon := s'.exclMon) (invOthers := false) hts hva hsig hrb' hmem' (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _) (hicache := fun _ => by rw [hs'_eq]; exact Nat.le_refl _) (hfpcr := by rw [hs'_eq]; rfl) (hmov := fun h => by rw [hs'_eq]; exact h) (hzva := by rw [hs'_eq]; rfl) (hcache := by rw [hs'_eq]; rfl) (hcpu := by rw [hs'_eq]; rfl))); mt_splitl [hAuth, hR]; · mt_frame
  mt_intro ⟨hAuth', hR'⟩; mt_apply (bupd_cut (exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms.applyThreadSingle tid ts s' s'.exclMon false) hmem' (Nat.le_refl _) (exclMonPreserved_applyThreadSingle hts (Or.inr (by rw [hs'_eq]; rfl))))); mt_splitl [hEm]; · mt_exact hEm
  mt_intro hEm'; mt_apply (finish_applyThreadSingle hwf hge hl htrun haw hrun'); mt_frame; rw [htn]; mt_pure; rfl

/-! ## 3. Retry-Preserving `SYS_clone(0x50f00)` Rule (`R_child` Returned on `-EAGAIN`/`-ENOMEM`) -/

private theorem clone_spawn_update {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) :
    iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded ms) ∗ (singleThread (.own 1) ∨ multiThreaded)) ⊢ iprop(|==> (ownSpawnAuth true ∗ multiThreaded ∗ multiThreaded)) := by
  mt_start as ⟨hA, hS⟩; mt_cases hS as (hSingle | #hMulti)
  · cases hmt : mtIsMultiThreaded ms with
    | false => mt_apply (bupd_cut (spawn_transition (Extra := Extra))); mt_splitl [hA, hSingle]; (focus mt_frame); mt_intro ⟨hA', #hM⟩; mt_modintro; mt_frame
    | true => mt_apply (pure_observe (spawnAuth_true_single_false (Extra := Extra) (.own 1))); mt_splitl [hA, hSingle]; (focus mt_frame); mt_intro %hF _; exact False.elim hF
  · cases hmt : mtIsMultiThreaded ms with
    | false => mt_apply (pure_observe (spawnAuth_false_multi_false (Extra := Extra))); mt_splitl [hA]; (focus mt_frame); mt_intro %hF _; exact False.elim hF
    | true => mt_modintro; mt_frame

private theorem wpStop_clone_any_sysvsem_retry {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64} {R_child : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_CLONE) (hflags : rb.x0 = 0x50f00#64) (hx1_nz : rb.x1 ≠ 0#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗ erasedTrace ∗ R_child ∗
          (∀ childTid : Tid, (⌜2 ≤ childTid⌝ ∗ R_child ∗ multiThreaded ∗ regsOwnAt childTid { rb with x0 := 0#64, sp := rb.x1 } ∗
             tpidrOwnAt childTid .discard tp ∗ ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗ ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗ exclMonAt childTid none) -∗ wpStop prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗ erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid { rb with x0 := err } ∗ R_child))) -∗ wpStop prog stop tid E (pc + 4#64))) ⊢ wpStop prog stop tid E pc := by
  have hdec_svc : Arm64.decode svc0WordU = some (.system false 0#16) := by decide
  have hf : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED ∧ (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64 ∧
      (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64 ∧ (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64 ∧ ((rb.x0 &&& CLONE_SETTLS) != 0#64) = false := by rw [hflags]; decide
  have hx1_beq : (rb.x1 == 0#64) = false := beq_eq_false_iff_ne.mpr hx1_nz
  refine (wpOneStepModeStop_div_of_tot (Post := fun tn => match tn with | .runnable pc' => wpStop prog stop tid E pc' | _ => (iprop(⌜False⌝) : MtIPropFor Extra)) ?_ sep_emp.mpr fun tn => ?_).trans wpStop_fold
  · apply wpOneStepModeStop_tot_intro_running; intro ms os ts tr hwf hge hl htrun hpc haw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
    have hos : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
    mt_start as ⟨⟨#hCW, ⟨hR, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hSpIn, ⟨#hEr, ⟨hRc, ⟨hCh, hPar⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨hAuth, ⟨hSpAuth, ⟨hTr, ⟨hBlk, hEm⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_obs (prog := prog) hts hpc halign hdec_svc)); mt_splitl [hAuth]; · mt_frame
    mt_intro %hobs ⟨hAuth, _⟩; obtain ⟨hva, hsig, hfetch⟩ := hobs
    mt_apply (pure_observe (ownMtStateAuth_movprfxInv (Extra := Extra) ms)); mt_splitl [hAuth]; · mt_exact hAuth
    mt_intro %hmov_ms hAuth; have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts)); mt_splitl [hAuth, hR]; · mt_frame
    mt_intro %hrb ⟨hAuth, hR⟩
    mt_apply (pure_observe (A := iprop(ownMtStateAuth ms ∗ tpidrOwnAt tid dq tp)) (φ := ts.tpidrEl0 = tp) (by
      rw [tpidrOwnAt_eq]; exact (ownMtStateAuth_frag_agree ms _).trans (pure_mono fun h => by
        obtain ⟨ts0, hts0, htr0⟩ := h.2.2.1 tid (fun h0 => by have := congrArg ThreadCpuFrag.tpidr h0; simp [atTid, toThreadCpu, fragTpidr] at this)
        rw [hts] at hts0; cases hts0; have ht0 : DfracAgreeOptRel ts.tpidrEl0 (some (dq, Iris.toAgree ⟨tp⟩)) := by simpa [atTid, toThreadCpu, fragTpidr, fragTpidrCore] using htr0.2.1
        cases Iris.toAgree.inj (OFE.Dist.of_eq (n := 0) ht0.2); rfl))); mt_splitl [hAuth, hTp]; · mt_frame
    mt_intro %htp_eq ⟨hAuth, hTp⟩
    mt_apply (pure_observe (A := iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragSigMask sm)))) (φ := ts.sigMask = sm) (by
      exact (ownMtStateAuth_frag_agree ms _).trans (pure_mono fun h => by
        obtain ⟨ts0, hts0, htr0⟩ := h.2.2.1 tid (fun h0 => by have := congrArg ThreadCpuFrag.sigMask h0; simp [atTid, toThreadCpu, fragSigMask] at this)
        rw [hts] at hts0; cases hts0; simpa [atTid, toThreadCpu, fragSigMask, ExclOptRel] using htr0.2.2.2.2.1))); mt_splitl [hAuth, hSm]; · mt_frame
    mt_intro %hsm_eq ⟨hAuth, hSm⟩
    let childTid : Tid := ms.nextTid; have hchild_ge2 : 2 ≤ childTid := hwf.1; have hchild_none : ms.threads childTid = none := hwf.2.2.1 childTid (Nat.le_refl _)
    have hchild_ne : childTid ≠ tid := fun heq => by rw [heq, hts] at hchild_none; cases hchild_none
    have hm_ne_c : mainTid ≠ childTid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hchild_ge2)
    have hx8 : (ms.toThreadSingle ts).readReg64 .x8 = SYS_CLONE := by rw [← MachineRegs.readReg64_ofState, hrb]; exact hnr
    have hx0 : (ms.toThreadSingle ts).readReg64 .x0 = rb.x0 := (by rw [← MachineRegs.readReg64_ofState, hrb]; rfl); have hx1 : (ms.toThreadSingle ts).readReg64 .x1 = rb.x1 := (by rw [← MachineRegs.readReg64_ofState, hrb]; rfl)
    let mkPF (err : BitVec 64) (sveP : SveState) : ThreadState := { ts with regs := ts.regs.write 0#5 err, pc := ts.pc + 4#64, exclMon := none, sve := sveP }
    let mkP (retTid : Tid) (sveP : SveState) : ThreadState := { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 retTid), pc := ts.pc + 4#64, exclMon := none, sve := sveP }
    let mkC (ef : List Bool) (sveC : SveState) : ThreadState := { ts with regs := ts.regs.write 0#5 0#64, sp := rb.x1, pc := ts.pc + 4#64, tpidrEl0 := ts.tpidrEl0, exclFails := ef, sve := sveC, exclMon := none, status := .Running, sigAltStack := {}, sigPending := 0#64, sigTrampolineDepth := 0, clearChildTid := none, futexWait := none }
    let mkMsRaw (retTid : Tid) (ef : List Bool) (sveP sveC : SveState) : MtState := { shared := ms.shared, threads := fun t => if t == retTid then some (mkC ef sveC) else if t == os then some (mkP retTid sveP) else ms.ms.threads t }
    have hsvc_iff : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔ ∃ sveP : SveState, sveP.vlLen = ts.sve.vlLen ∧ sveP.pendingMovprfx = none ∧
        ((∃ err : BitVec 64, (err = -Arm64.EAGAIN ∨ err = -ENOMEM) ∧ ms'_raw = ms.ms.setThread os (mkPF err sveP)) ∨
         (∃ retTid : Tid, retTid ≠ 0 ∧ retTid ≠ mainTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT ∧
           (∀ ts', ms.ms.threads retTid = some ts' → ts'.status ≠ .Running) ∧
           ∃ (ef : List Bool) (sveC : SveState), sveC.vlLen = ts.sve.vlLen ∧ sveC.pendingMovprfx = none ∧ ms'_raw = mkMsRaw retTid ef sveP sveC)) := fun ms'_raw => by
      unfold MtSvcStep MtCloneStep cloneFlagsUnsupported cloneAllocAndPtid
      simp only [hthreads, hx8, hx0, hx1, hx1_beq, beq_self_eq_true, ↓reduceIte, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, bne_self_eq_false, Bool.false_eq_true, Bool.false_and, Bool.or_self]
      rfl
    mt_splitl []; · mt_pure; exact ⟨_, MtStep.exec_svc hge hos_ms htrun haw hfetch hmov ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov, Or.inl ⟨-Arm64.EAGAIN, Or.inl rfl, rfl⟩⟩)⟩
    mt_intro %ms'_raw %hmt
    have hex : ∃ sveP : SveState, sveP.vlLen = ts.sve.vlLen ∧ sveP.pendingMovprfx = none ∧
        ((∃ err : BitVec 64, (err = -Arm64.EAGAIN ∨ err = -ENOMEM) ∧ ms'_raw = ms.ms.setThread os (mkPF err sveP)) ∨
         (∃ retTid : Tid, retTid ≠ 0 ∧ retTid ≠ mainTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT ∧
           (∀ ts', ms.ms.threads retTid = some ts' → ts'.status ≠ .Running) ∧
           ∃ (ef : List Bool) (sveC : SveState), sveC.vlLen = ts.sve.vlLen ∧ sveC.pendingMovprfx = none ∧ ms'_raw = mkMsRaw retTid ef sveP sveC)) := by
      cases hmt with
      | exec _ hts' _ _ hfet hnsvc _ => rw [hos_ms] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet; exact absurd rfl hnsvc
      | exec_svc _ hts' _ _ _ _ hsvc => rw [hos_ms] at hts'; cases hts'; exact (hsvc_iff ms'_raw).mp hsvc
      | exec_svc_movprfx _ hts' _ _ _ hmp => rw [hos_ms] at hts'; cases hts'; rw [hmov] at hmp; cases hmp
      | halt_unmapped _ hts' _ _ _ hfet => rw [hos_ms] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet
      | deliver_sig _ _ hts' _ _ _ hds _ => rw [hos_ms] at hts'; cases hts'; rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hds; cases hds
      | exec_rt_sigreturn_trampoline _ _ hts' _ _ hd _ _ => rw [hos_ms] at hts'; cases hts'; have := mtStateWfU_sigTrampolineDepth hwf hts; omega
      | futex_signal_wake _ _ hts' _ hw _ _ => rw [hos_ms] at hts'; cases hts'; rw [haw] at hw; cases hw
      | futex_spurious_wake _ hts' _ hw _ | futex_deadlock_stutter _ hts' _ hw _ _ => rw [hos_ms] at hts'; cases hts'; rw [haw] at hw; cases hw
    rcases hex with ⟨sveP, _, hmovP, ⟨err, herr, rfl⟩ | ⟨retTid, hret_ne0, hret_nemain, hret_lt, hret_dead, ef, sveC, _, hmovC, rfl⟩⟩
    · have hrb_f : machineRegsOfThread (mkPF err sveP) = { rb with x0 := err } := by
        rw [← hrb]; simp [mkPF, machineRegsOfThread, MachineRegs.ofState, GhostMtState.toThreadSingle, MtState.toThreadSingle, RegFile.write, RegFile.read]
      have htn1 : threadNextU (ms.setThread tid (mkPF err sveP)) tid = .runnable (pc + 4#64) := by
        have hrr : (ExecStatus.Running == ExecStatus.Running) = true := rfl
        rw [threadNextU_eq, GhostMtState.threads_setThread]
        simp [GhostMtState.setThread, GhostMtState.shared, MtState.setThread, hge, mkPF, htrun, hpc, haw, hrr]
      mt_apply (finish_setThread_running_regs (Extra := Extra) (prog := prog) (stop := stop) (W := wpStop prog stop)
        (ts' := mkPF err sveP) (rb := rb) (rb' := { rb with x0 := err })
        hwf hge hl htrun haw htrun haw rfl hrb_f rfl rfl (Nat.le_refl _) rfl rfl rfl hmovP)
      mt_frame; mt_intro hR'; rw [htn1]; mt_apply hPar; mt_frame; mt_apply BI.or_intro_r; mt_exists err; mt_splitl []; (focus (mt_pure; exact herr)); mt_frame
    · have hret_ge2 : 2 ≤ retTid := by
        cases retTid with
        | zero => exact absurd rfl hret_ne0
        | succ n =>
          cases n with
          | zero => exact absurd rfl hret_nemain
          | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      let childRb : MachineRegs := { rb with x0 := 0#64, sp := rb.x1 }; let parentTs := mkP retTid sveP
      let ms1 := ms.spawnChild tid parentTs retTid (mkC ef sveC) ms.shared.mem false
      have hms1_ms : ms1.ms = mkMsRaw retTid ef sveP sveC := by unfold ms1 mkMsRaw GhostMtState.spawnChild; simp [hos, parentTs]
      have hms1_threads : ∀ t, ms1.threads t = if t == childTid then some (mkC ef sveC) else if t == tid then some parentTs else ms.threads t := by
        intro t; unfold ms1 GhostMtState.threads GhostMtState.spawnChild
        change (if t == childTid then some (retTid, mkC ef sveC) else if t == tid then some ((ms.osTid tid).getD tid, parentTs) else ms.lthreads t).map Prod.snd = _
        by_cases h1 : (t == childTid) = true
        · simp [h1]
        · by_cases h2 : (t == tid) = true <;> simp [h1, h2]
      let childFrags : MtMachineFrag := atTid childTid (fragRegs childRb) • (atTid childTid (fragTpidr .discard tp) • (atTid childTid (fragSigAltStack {}) • (atTid childTid (fragSigMask sm) • atTid childTid (fragSigPending 0#64))))
      have hparent_rb : machineRegsOfThread parentTs = { rb with x0 := BitVec.ofNat 64 retTid } := by rw [← hrb]; simp [parentTs, mkP, machineRegsOfThread, MachineRegs.ofState, GhostMtState.toThreadSingle, MtState.toThreadSingle, RegFile.write, RegFile.read]
      have hchild_rb : machineRegsOfThread (mkC ef sveC) = childRb := by
        have h0 : machineRegsOfThread { ts with regs := ts.regs.write 0#5 0#64 } = { rb with x0 := 0#64 } := by rw [← hrb]; simp [machineRegsOfThread, MachineRegs.ofState, GhostMtState.toThreadSingle, MtState.toThreadSingle, RegFile.write, RegFile.read]
        show { machineRegsOfThread { ts with regs := ts.regs.write 0#5 0#64 } with sp := rb.x1 } = childRb; rw [h0]
      have hsig1 : MtSigStateInv ms1 := ⟨hsig.1, fun t ts0 ht0 => by
        rw [hms1_threads t] at ht0
        exact (ite2_eq_some ht0).elim (fun ⟨_, h⟩ => by subst h; simp [mkC]) fun h => h.elim (fun ⟨_, _, h⟩ => by subst h; exact hsig.2 tid ts hts) (fun ⟨_, _, h0⟩ => hsig.2 t ts0 h0)⟩
      have hupd_m : iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ⊢ iprop(|==> (ownMtStateAuth ms1 ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid } ∗ ownMtFrag childFrags)) := by
        simp only [regsOwnAt_eq]; rw [← ownMtFrag_op]
        refine ownMtStateAuth_frag_update_rel hva hsig1 (fun ff _ _ ⟨hT, hSh, hL, hIc⟩ => ?_)
          (fun _ => mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial) (mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr trivial) (mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr rfl) (mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr trivial) (mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr trivial) ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr trivial))))))
          (fun ff hdit t hne => by
            have hd_eq : (((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t).dit = ((atTid tid (fragRegs rb) • ff).threads t).dit := by
              by_cases h2 : t = childTid
              · subst h2; simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hchild_ne, Bool.false_eq_true, ThreadCpuFrag.op_dit, toThreadCpu, fragRegs, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; cases (ff.threads childTid).dit <;> rfl
              · by_cases ht : t = tid
                · subst ht; simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_dit, toThreadCpu, fragRegs]; cases (ff.threads t).dit <;> rfl
                · simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_false_of_ne h2, beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_dit]; cases (ff.threads t).dit <;> rfl
            rw [hd_eq] at hne ⊢; obtain ⟨ts0, hts0, hd⟩ := hdit t hne
            by_cases hc : t = childTid; · subst hc; rw [hchild_none] at hts0; cases hts0
            by_cases hp : t = tid; · subst hp; rw [hts] at hts0; cases hts0; exact ⟨parentTs, by rw [hms1_threads t]; simp [hc], hd⟩
            exact ⟨ts0, by rw [hms1_threads t]; simp [hc, hp, hts0], hd⟩)
          (fun _ t => by
            by_cases htc : t = childTid
            · subst htc; simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hchild_ne, Bool.false_eq_true, ThreadCpuFrag.op_exclMon, toThreadCpu, fragRegs, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; trivial
            · by_cases htp_t : t = tid
              · subst htp_t; simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_exclMon, toThreadCpu, fragRegs]; trivial
              · simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_false_of_ne htc, beq_false_of_ne htp_t, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_exclMon]; trivial)
          (hfpcr' := fun h t ts0 ht0 => by
            rw [hms1_threads t] at ht0
            exact (ite2_eq_some ht0).elim
              (fun ⟨_, heq⟩ => by subst heq; exact h tid ts hts)
              (fun h1 => h1.elim (fun ⟨_, _, heq⟩ => by subst heq; exact h tid ts hts)
                (fun ⟨_, _, h0⟩ => h t ts0 h0)))
          (hmov' := fun h t ts0 ht0 => by
            rw [hms1_threads t] at ht0
            exact (ite2_eq_some ht0).elim
              (fun ⟨_, heq⟩ => by subst heq; exact hmovC)
              (fun h1 => h1.elim (fun ⟨_, _, heq⟩ => by subst heq; exact hmovP)
                (fun ⟨_, _, h0⟩ => h t ts0 h0)))
          (hhw' := fun ff hmr _ hhw => by
            have hfc_e : ff.threads childTid = {} := by
              by_cases h0 : ff.threads childTid = {}; · exact h0
              exfalso
              have hceq : (atTid tid (fragRegs rb) • ff).threads childTid = ff.threads childTid := by
                simp only [MtMachineFrag.op_threads, atTid, beq_false_of_ne hchild_ne, Bool.false_eq_true, ↓reduceIte]; exact UORA.unit_left_id
              obtain ⟨_, hts_c, _⟩ := hmr.1 childTid (hceq.symm ▸ h0); rw [hchild_none] at hts_c; cases hts_c
            have heq_conc : ∀ t, (((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t).concExclMonAddr =
                ((atTid tid (fragRegs rb) • ff).threads t).concExclMonAddr := fun t => by
              by_cases htc : t = childTid
              · subst htc
                simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, beq_false_of_ne hchild_ne,
                  Bool.false_eq_true, ↓reduceIte, hfc_e, ThreadCpuFrag.op_concExclMonAddr, toThreadCpu,
                  fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl
              · by_cases htp_t : t = tid
                · subst htp_t
                  simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, beq_false_of_ne htc,
                    Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_concExclMonAddr, toThreadCpu, fragRegs, fragRegsCore]; rfl
                · simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_false_of_ne htc, beq_false_of_ne htp_t,
                    Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_concExclMonAddr]; rfl
            have heq_excl_ne : ∀ t, t ≠ childTid → (((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t).exclMonAddr =
                ((atTid tid (fragRegs rb) • ff).threads t).exclMonAddr := fun t htc => by
              by_cases htp_t : t = tid
              · subst htp_t
                simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, beq_false_of_ne htc,
                  Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_exclMonAddr, toThreadCpu, fragRegs, fragRegsCore]; rfl
              · simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_false_of_ne htc, beq_false_of_ne htp_t,
                  Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_exclMonAddr]; rfl
            have hchild_excl : (((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads childTid).exclMonAddr = some (.excl ⟨none⟩) := by
              simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, beq_false_of_ne hchild_ne,
                Bool.false_eq_true, ↓reduceIte, hfc_e, ThreadCpuFrag.op_exclMonAddr, toThreadCpu,
                fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl
            have hchild_conc : (((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads childTid).concExclMonAddr = none := by
              simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, beq_false_of_ne hchild_ne,
                Bool.false_eq_true, ↓reduceIte, hfc_e, ThreadCpuFrag.op_concExclMonAddr, toThreadCpu,
                fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl
            have hzva_eq : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).zvaGranule = (atTid tid (fragRegs rb) • ff).zvaGranule := by
              simp only [childFrags, MtMachineFrag.op_zvaGranule, atTid, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl
            have hcl_eq : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).cacheLine = (atTid tid (fragRegs rb) • ff).cacheLine := by
              simp only [childFrags, MtMachineFrag.op_cacheLine, atTid, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl
            have hcpu_eq : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).cpuBits = (atTid tid (fragRegs rb) • ff).cpuBits := by
              simp only [childFrags, MtMachineFrag.op_cpuBits, atTid, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl
            refine ⟨⟨fun t => by
                by_cases htc : t = childTid
                · subst htc; rw [hchild_excl]; trivial
                · rw [heq_excl_ne t htc]; exact hhw.1.1 t,
              fun t ts0 ht0 => by
                by_cases htc : t = childTid
                · subst htc; rw [hchild_conc]; trivial
                · rw [heq_conc t]
                  by_cases htp_t : t = tid
                  · subst htp_t
                    have hnone : ((atTid t (fragRegs rb) • ff).threads t).concExclMonAddr = none :=
                      mtExclMonAddrConcDisjoint_conc_none_of_excl_some hhw.1.2.2.2 (by
                        simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu,
                          ThreadCpuFrag.op_exclMonAddr, fragRegs, fragRegsCore]
                        cases (ff.threads t).exclMonAddr <;> rfl)
                    rw [hnone]; trivial
                  · rw [hms1_threads t] at ht0
                    simp only [beq_false_of_ne htc, beq_false_of_ne htp_t, Bool.false_eq_true, ↓reduceIte] at ht0
                    exact hhw.1.2.1 t ts0 ht0,
              fun t => by rw [heq_conc t]; exact hhw.1.2.2.1 t,
              fun t => by
                by_cases htc : t = childTid
                · subst htc; rw [hchild_conc]; intro ⟨_, hc⟩; cases hc
                · rw [heq_excl_ne t htc, heq_conc t]; exact hhw.1.2.2.2 t⟩,
              fun ag hag => hhw.2.1 ag (hzva_eq ▸ hag),
              fun ag hag => hhw.2.2.1 ag (hcl_eq ▸ hag),
              fun ag hag => hhw.2.2.2 ag (hcpu_eq ▸ hag)⟩)
        have htid_ne : (atTid tid (fragRegs rb) • ff).threads tid ≠ {} := fun h0 => by
          have hr := congrArg ThreadCpuFrag.regs h0; simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, ThreadCpuFrag.op_regs, toThreadCpu, fragRegs, fragRegsCore] at hr; cases hfr : (ff.threads tid).regs <;> simp [hfr, ORA.op, optionOp] at hr
        obtain ⟨ts0, hts0, htr0⟩ := hT tid htid_ne; rw [hts] at hts0; cases hts0
        have hfr_none : (ff.threads tid).regs = none := (exclOptRel_op_some_frame_none (by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.1)).1
        have hfc_empty : ff.threads childTid = {} := by
          by_cases h0 : ff.threads childTid = {}; · exact h0
          exfalso; have hceq : (atTid tid (fragRegs rb) • ff).threads childTid = ff.threads childTid := by simp only [MtMachineFrag.op_threads, atTid, beq_false_of_ne hchild_ne, Bool.false_eq_true, ↓reduceIte]; exact UORA.unit_left_id
          obtain ⟨_, hts_c, _⟩ := hT childTid (hceq.symm ▸ h0); rw [hchild_none] at hts_c; cases hts_c
        have hl_eq : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).linux = (atTid tid (fragRegs rb) • ff).linux := by
          simp only [childFrags, MtMachineFrag.op_linux]; change ORA.op (ORA.op (UORA.unit : AtomSep.LinuxMemFrag) (ORA.op UORA.unit (ORA.op UORA.unit (ORA.op UORA.unit (ORA.op UORA.unit UORA.unit))))) ff.linux = ORA.op UORA.unit ff.linux; repeat rw [UORA.unit_left_id]
        have hrx : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).rxStage = (atTid tid (fragRegs rb) • ff).rxStage := by
          simp only [childFrags]; change ORA.op (ORA.op UORA.unit (ORA.op UORA.unit (ORA.op UORA.unit (ORA.op UORA.unit (ORA.op UORA.unit UORA.unit))))) ff.rxStage = ORA.op UORA.unit ff.rxStage; repeat rw [UORA.unit_left_id]
        have hzva : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).zvaGranule = (atTid tid (fragRegs rb) • ff).zvaGranule := by
          simp only [childFrags, MtMachineFrag.op_zvaGranule, atTid, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl
        have hcl : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).cacheLine = (atTid tid (fragRegs rb) • ff).cacheLine := by
          simp only [childFrags, MtMachineFrag.op_cacheLine, atTid, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl
        refine ⟨fun t hne => ?_, by rw [hl_eq]; exact hSh, by rw [hl_eq]; exact (linuxMemRel_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := ms1.toLinuxOsState) rfl rfl rfl rfl rfl rfl hSh).mp hL, ⟨fun a ag h => hIc.1.1 a ag (hl_eq ▸ h), fun a r h => hIc.1.2 a r (hrx ▸ h)⟩, hzva ▸ hIc.2.1, hcl ▸ hIc.2.2⟩
        by_cases htc : t = childTid
        · rw [htc]; refine ⟨mkC ef sveC, by rw [hms1_threads childTid]; simp, ?_⟩
          have hth_c : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads childTid = childFrags.threads childTid := by
            simp only [MtMachineFrag.op_threads, hfc_empty, show (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })).threads childTid = {} by simp [atTid, hchild_ne]]
            change ORA.op (ORA.op (UORA.unit : ThreadCpuFrag) (childFrags.threads childTid)) UORA.unit = childFrags.threads childTid; rw [UORA.unit_left_id, ORA.comm, UORA.unit_left_id]
          have hth_val : childFrags.threads childTid = { regs := some (.excl ⟨childRb⟩), tpidr := some (.discard, Iris.toAgree ⟨tp⟩), exclBound := ⟨none⟩, sigAltStack := some (.excl ⟨{}⟩), sigMask := some (.excl ⟨sm⟩), sigPending := some (.excl ⟨0#64⟩), exclMon := some (.excl ⟨none⟩), exclMonAddr := some (.excl ⟨none⟩) } := by
            apply ThreadCpuFrag.ext <;> (simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, ThreadCpuFrag.op_regs, ThreadCpuFrag.op_tpidr, ThreadCpuFrag.op_exclBound, ThreadCpuFrag.op_sigAltStack, ThreadCpuFrag.op_sigMask, ThreadCpuFrag.op_sigPending, ThreadCpuFrag.op_dit, ThreadCpuFrag.op_exclMon, ThreadCpuFrag.op_exclMonAddr, ThreadCpuFrag.op_concExclMonAddr, toThreadCpu, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl)
          rw [hth_c, hth_val]; exact ⟨hchild_rb, ⟨DFrac.valid_discard, by simp [mkC, htp_eq]⟩, (fun _ hk => by cases hk), rfl, hsm_eq, rfl, trivial, trivial, trivial, trivial⟩
        · have hcf_t : childFrags.threads t = {} := by simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte]; change ORA.op (UORA.unit : ThreadCpuFrag) (ORA.op UORA.unit (ORA.op UORA.unit (ORA.op UORA.unit UORA.unit))) = {}; repeat rw [UORA.unit_left_id]; rfl
          by_cases htp_t : t = tid
          · subst htp_t; refine ⟨parentTs, by rw [hms1_threads t]; simp [htc], ?_⟩
            have hth_p : ((atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t = (atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })).threads t • ff.threads t := by
              simp only [MtMachineFrag.op_threads, hcf_t]; rw [show (atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })).threads t • ({} : ThreadCpuFrag) = (atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })).threads t from ORA.comm.trans UORA.unit_left_id]
            rw [hth_p]; have htr_rest := htr0.2; simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, fragRegs, fragRegsCore] at htr_rest
            exact ⟨by simp only [atTid, BEq.rfl, ↓reduceIte, ThreadCpuFrag.op_regs, toThreadCpu, fragRegs, fragRegsCore, hfr_none]; exact hparent_rb, by simpa [atTid, toThreadCpu, fragRegs, fragRegsCore] using htr_rest⟩
          · have heq1 : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t = ff.threads t := by
              simp only [MtMachineFrag.op_threads, atTid, beq_false_of_ne htp_t, Bool.false_eq_true, ↓reduceIte, hcf_t]; change ORA.op (ORA.op (UORA.unit : ThreadCpuFrag) UORA.unit) (ff.threads t) = ff.threads t; rw [UORA.unit_left_id, UORA.unit_left_id]
            have heq2 : (atTid tid (fragRegs rb) • ff).threads t = ff.threads t := by simp only [MtMachineFrag.op_threads, atTid, beq_false_of_ne htp_t, Bool.false_eq_true, ↓reduceIte]; exact UORA.unit_left_id
            rw [heq1] at hne ⊢; obtain ⟨ts1, hts1, hc1⟩ := hT t (heq2.symm ▸ hne); exact ⟨ts1, by rw [hms1_threads t]; simp [htc, htp_t, hts1], heq2 ▸ hc1⟩
      have hmt1 : mtIsMultiThreaded ms1 = true := decide_eq_true (Nat.lt_of_le_of_lt hchild_ge2 (Nat.lt_succ_self childTid))
      have hwf1 : MtStateWfU ms1 := by
        have hne0 : tid ≠ 0 := fun h0 => by subst h0; rw [hwf.2.1] at hts; cases hts
        have hcne0 : (0 : Tid) ≠ childTid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hchild_ge2)
        refine ⟨Nat.le_trans hchild_ge2 (Nat.le_succ _), by rw [hms1_threads 0]; simp [hcne0, hne0.symm, hwf.2.1],
          fun t ht => by
            have htsucc : childTid + 1 ≤ t := by simpa [ms1, GhostMtState.spawnChild] using ht
            have hnec : t ≠ childTid := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) htsucc); have hnet : t ≠ tid := fun heq => by subst heq; rw [hwf.2.2.1 t (Nat.le_trans (Nat.le_succ _) htsucc)] at hts; cases hts
            rw [hms1_threads t]; simp [hnec, hnet, hwf.2.2.1 t (Nat.le_trans (Nat.le_succ _) htsucc)],
          fun t ts0 ht0 hne_r => by
            rw [hms1_threads t] at ht0
            exact (ite2_eq_some ht0).elim (fun ⟨_, h⟩ => by subst h; rfl) fun h => h.elim (fun ⟨_, _, h⟩ => by subst h; exact haw) (fun ⟨_, _, h0⟩ => hwf.2.2.2.1 t ts0 h0 hne_r),
          fun t ts0 hnem ht0 => by
            rw [hms1_threads t] at ht0
            exact (ite2_eq_some ht0).elim (fun ⟨_, h⟩ => by subst h; rfl) fun h => h.elim (fun ⟨_, h1, h2⟩ => by subst h1; subst h2; exact hwf.2.2.2.2.1 t ts hnem hts) (fun ⟨_, _, h0⟩ => hwf.2.2.2.2.1 t ts0 hnem h0),
          hwf.2.2.2.2.2.1, fun hge1 => by
            obtain ⟨tsm, htsm, hrunm⟩ := hwf.2.2.2.2.2.2.1 hge1; by_cases htm : tid = mainTid
            · subst htm; refine ⟨parentTs, by rw [hms1_threads mainTid]; simp [hm_ne_c], ?_⟩; rw [hts] at htsm; cases htsm; exact hrunm
            · exact ⟨tsm, by rw [hms1_threads mainTid]; simp [beq_false_of_ne hm_ne_c, beq_false_of_ne (Ne.symm htm), htsm], hrunm⟩,
          GhostMtState.coupled_spawnChild (mtStateWfU_coupled hwf) hwf.1
            (fun t ht => (GhostMtState.threads_eq_none_iff ms t).mp (hwf.2.2.1 t ht))
            hl htrun hret_ne0 hret_nemain hret_lt hret_dead htrun rfl,
          fun t ts0 ht0 => by
            rw [hms1_threads t] at ht0
            exact (ite2_eq_some ht0).elim (fun ⟨_, h⟩ => by subst h; rfl) fun h =>
              h.elim (fun ⟨_, _, h⟩ => by subst h; exact show ts.sigTrampolineDepth = 0 from mtStateWfU_sigTrampolineDepth hwf hts) (fun ⟨_, _, h0⟩ => mtStateWfU_sigTrampolineDepth hwf h0),
          show ms.shared.sharedSigPending = 0#64 from mtStateWfU_sharedSigPending hwf,
          show ms.shared.monoNs = none from mtStateWfU_monoNs hwf⟩
      have hpool1 : blockedRegsPoolU (Extra := Extra) ms (ms.nextTid - 1) ⊢ blockedRegsPoolU ms1 (ms1.nextTid - 1) := by
        let k := ms.nextTid - 1; have hk1 : k + 1 = childTid := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hchild_ge2)
        have heq : blockedRegsPoolU (Extra := Extra) ms k = blockedRegsPoolU ms1 k := blockedRegsPoolU_congr fun t _ htle => by
          have ht_nec : t ≠ childTid := Nat.ne_of_lt (hk1 ▸ Nat.lt_succ_of_le htle); rw [blockedRegOfThreadU_eq, blockedRegOfThreadU_eq, hms1_threads t]; by_cases hp : t = tid
          · subst hp; simp [parentTs, mkP, ht_nec, hts, haw]
          · simp [ht_nec, hp]
        rw [show ms1.nextTid - 1 = k + 1 from (Nat.add_sub_cancel childTid 1).trans hk1.symm, blockedRegsPoolU_succ, show blockedRegOfThreadU (Extra := Extra) ms1 (k + 1) = iprop(emp) by rw [hk1, blockedRegOfThreadU_eq, hms1_threads childTid]; simp [mkC], ← heq]; exact sep_emp.mpr
      have hwoken1 : (iprop(emp) : MtIPropFor Extra) ⊢ wokenRegsPoolU ms ms1 tid (ms.nextTid - 1) :=
        wokenRegsPoolU_trivial fun t _ htle hne => by
          have ht_nec : t ≠ childTid := Nat.ne_of_lt (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hchild_ge2) ▸ Nat.lt_succ_of_le htle)
          rw [wokenRegOfThreadU_eq, hms1_threads t]; simp only [hne, beq_false_of_ne hne, beq_false_of_ne ht_nec, Bool.false_eq_true, ↓reduceIte]; cases ms.threads t with | none => rfl | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]
      have hupd_em : ownExclMonAuth (Extra := Extra) ms ⊢ iprop(|==> (ownExclMonAuth ms1 ∗ exclMonAt childTid none)) :=
        exclMon_step_clone rfl rfl fun t ts0 ht0 => by
          rw [hms1_threads t] at ht0
          exact (ite2_eq_some ht0).elim (fun ⟨_, h⟩ => by subst h; exact Or.inl rfl) fun h => h.elim (fun ⟨_, _, h⟩ => by subst h; exact Or.inl rfl) (fun ⟨_, _, h0⟩ => Or.inr ⟨ts0, h0, rfl⟩)
      have htn_p : threadNextU ms1 tid = .runnable (pc + 4#64) := by rw [threadNextU_eq, hms1_threads tid]; simp [ms1, GhostMtState.spawnChild, parentTs, mkP, beq_false_of_ne hchild_ne.symm, hge, htrun, hpc, haw]; decide
      have htn_c : threadNextU ms1 childTid = .runnable (pc + 4#64) := by rw [threadNextU_eq, hms1_threads childTid]; simp [ms1, GhostMtState.spawnChild, mkC, hge, hpc]; decide
      have hchild_if : (if ms1.nextTid > ms.nextTid then threadContU (Extra := Extra) .tot (wpStop prog stop) ms1 ms.nextTid ⊤ else (iprop(emp) : MtIPropFor Extra)) = wpStop prog stop childTid ⊤ (pc + 4#64) := by
        have hgt : ms1.nextTid > ms.nextTid := Nat.lt_succ_self ms.nextTid
        simp only [hgt, ↓reduceIte]; change threadContU .tot (wpStop prog stop) ms1 childTid ⊤ = _; rw [threadContU_eq, htn_c, threadContOf_runnable]
      mt_apply (bupd_cut hupd_m); mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro ⟨hAuth', ⟨hR', hCF⟩⟩
      mt_apply (bupd_cut (clone_spawn_update ms)); mt_splitl [hSpAuth, hSpIn]; (focus mt_frame); mt_intro ⟨hSpA', ⟨#hM1, #hM2⟩⟩
      mt_apply (bupd_cut hupd_em); mt_splitl [hEm]; (focus mt_exact hEm); mt_intro ⟨hEm', hEmC⟩
      mt_apply (bupd_cut (traceChan_exists_bupd tr (mtStepEffects prog ms.ms os (mkMsRaw retTid ef sveP sveC)))); mt_splitl [hTr]; (focus mt_frame); mt_intro hTr'; mt_modintro
      mt_exists ms1; rw [htn_p, hchild_if]
      mt_splitl []; · mt_pure; exact ⟨hms1_ms, ghostMtStepRel_spawnChild ms tid parentTs retTid (mkC ef sveC) ms.shared.mem false⟩
      mt_splitl [hAuth', hSpA', hTr', hBlk, hEm']
      · have hge1 : ms1.shared.groupExit = none := hge
        rw [← hmt1]; mt_apply (mtStateInterpStop_intro hwf1 (Or.inl (by simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, ms1, GhostMtState.spawnChild, hge])))
        simp only [hge1, Option.isNone_none, ↓reduceIte]; mt_frame; mt_apply hpool1; mt_exact hBlk
      · mt_splitl [hPar, hTp, hSas, hSm, hR']
        · mt_apply hPar; mt_frame; mt_apply BI.or_intro_l; mt_exists retTid; mt_splitl []; (focus (mt_pure; exact ⟨hret_ge2, hret_lt⟩)); mt_frame
        · mt_splitl []; (focus (mt_apply hwoken1; mt_frame))
          mt_specialize hCh with %childTid; mt_apply hCh; mt_splitl []; (focus (mt_pure; exact hchild_ge2))
          mt_apply (entails_cut (A := ownMtFrag childFrags) (B := iprop(regsOwnAt childTid childRb ∗ tpidrOwnAt childTid .discard tp ∗ ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗ ownMtFrag (atTid childTid (fragSigPending 0#64))))
            (by dsimp only [childFrags]; simp only [regsOwnAt_eq, tpidrOwnAt_eq, ownMtFrag_op]; exact .rfl))
          mt_splitl [hCF]; (focus mt_exact hCF); mt_intro ⟨hCR, ⟨hCTp, ⟨hCSas, ⟨hCSm, hCSp⟩⟩⟩⟩; mt_frame
  · cases tn with
    | runnable _ => rw [threadContOf_runnable]; exact sep_elim_right.trans sep_elim_left
    | blocked _ _ => exact sep_elim_right.trans (sep_elim_left.trans (pure_elim' False.elim))
    | done => rw [threadContOf_done]; exact sep_elim_right.trans sep_elim_right

/-! ## 4. Pure Step Lemmas & Public `mt_spawn` Specifications -/

private theorem eval_pure_mt_words (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd1004049#32 rb = some (pc + 4#64, { rb with x9 := rb.x2 - 16#64 }) ∧ evalPureWord? pc 0xaa0903e1#32 rb = some (pc + 4#64, { rb with x1 := rb.x9 }) ∧
    evalPureWord? pc 0xd2800002#32 rb = some (pc + 4#64, { rb with x2 := 0#64 }) ∧ evalPureWord? pc 0xd2800003#32 rb = some (pc + 4#64, { rb with x3 := 0#64 }) ∧
    evalPureWord? pc 0xd2800004#32 rb = some (pc + 4#64, { rb with x4 := 0#64 }) ∧ evalPureWord? pc 0xd2801b88#32 rb = some (pc + 4#64, { rb with x8 := 220#64 }) ∧
    evalPureWord? pc 0xd281e000#32 rb = some (pc + 4#64, { rb with x0 := 0xf00#64 }) ∧ evalPureWord? pc 0xf2a000a0#32 { rb with x0 := 0xf00#64 } = some (pc + 4#64, { rb with x0 := 0x50f00#64 }) ∧
    evalPureWord? pc 0xb4000060#32 rb = some (if rb.x0 == 0#64 then pc + 12#64 else pc + 4#64, rb) ∧ evalPureWord? pc 0xb7ffff80#32 rb = some (if rb.x0.getLsbD 63 then pc + (-16#64) else pc + 4#64, rb) ∧
    evalPureWord? pc 0xd63f0120#32 rb = some (rb.x9, { rb with x30 := pc + 4#64 }) ∧ evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  refine ⟨by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xd1004049#32 = some (.addSubImm .W64 .SUB .x9 .x2 16#12 false))]; rfl,
    by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xaa0903e1#32 = some (.logicalShift .W64 .ORR .x1 .xzr .x9 .LSL 0))]; change some (pc + 4#64, { rb with x1 := 0#64 ||| (rb.x9 <<< 0) }) = _; simp only [BitVec.shiftLeft_zero, BitVec.zero_or],
    by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xd2800002#32 = some (.moveWide .W64 .MOVZ .x2 0#16 0))]; rfl, by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xd2800003#32 = some (.moveWide .W64 .MOVZ .x3 0#16 0))]; rfl,
    by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xd2800004#32 = some (.moveWide .W64 .MOVZ .x4 0#16 0))]; rfl, by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xd2801b88#32 = some (.moveWide .W64 .MOVZ .x8 220#16 0))]; rfl,
    by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xd281e000#32 = some (.moveWide .W64 .MOVZ .x0 0xf00#16 0))]; rfl,
    by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xf2a000a0#32 = some (.moveWide .W64 .MOVK .x0 5#16 16))]; change some (pc + 4#64, { rb with x0 := (3840#64 &&& ~~~(65535#64 <<< 16) ||| BitVec.zeroExtend 64 5#16 <<< 16) }) = _; rw [show ((3840#64 : BitVec 64) &&& ~~~(65535#64 <<< 16) ||| BitVec.zeroExtend 64 5#16 <<< 16) = 0x50f00#64 by decide],
    by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xb4000060#32 = some (.cbz .W64 false .x0 12#64))]; dsimp only [isPureRegInstr, AtomSep.evalPureInstr?]; change some (if (rb.x0 == 0#64) = true then pc + 12#64 else pc + 4#64, rb) = _; cases rb.x0 == 0#64 <;> rfl,
    by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xb7ffff80#32 = some (.tbz .W64 true .x0 63 (-16#64)))]; dsimp only [isPureRegInstr, AtomSep.evalPureInstr?]; change some (if (rb.x0.getLsbD 63 == true) = true then pc + (-16#64) else pc + 4#64, rb) = _; cases rb.x0.getLsbD 63 <;> rfl,
    by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xd63f0120#32 = some (.blr .x9))]; rfl, by dsimp only [evalPureWord?]; rw [(by decide : Arm64.decode 0xd65f03c0#32 = some (.ret .x30))]; rfl⟩

private theorem childTid_nonzero_nonneg {c : Tid} (hge : 2 ≤ c) (hlt : c < Arm64.Process.PID_MAX_LIMIT) :
    (BitVec.ofNat 64 c == 0#64) = false ∧ (BitVec.ofNat 64 c).getLsbD 63 = false := by
  let n : Nat := c; have hge' : 2 ≤ n := hge; have hlt' : n < 4194304 := hlt; change (BitVec.ofNat 64 n == 0#64) = false ∧ (BitVec.ofNat 64 n).getLsbD 63 = false
  refine ⟨beq_eq_false_iff_ne.mpr fun h => by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this; omega,
    by rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : n < 2 ^ 63)]⟩

private theorem clone_err_nonzero_neg {err : BitVec 64} (herr : err = -Arm64.EAGAIN ∨ err = -ENOMEM) :
    (err == 0#64) = false ∧ err.getLsbD 63 = true := by rcases herr with rfl | rfl <;> decide

private theorem stackBase_add_sub16 (stackTop : BitVec 64) {stackSize : Nat} (h16 : 16 ≤ stackSize) (h64 : stackSize ≤ 2 ^ 64) :
    (stackTop - BitVec.ofNat 64 stackSize) + BitVec.ofNat 64 (stackSize - 16) = stackTop - 16#64 := by
  have h1 : BitVec.ofNat 64 (stackSize - 16) + 16#64 = BitVec.ofNat 64 stackSize := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    by_cases hfull : stackSize = 2 ^ 64; · subst hfull; decide
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [← h1]; bv_omega

/-- Child exit epilogue at `spawnAddr + 60#64` (`mov x0, #0; mov x8, #93; svc #0`) terminating any non-main worker thread (`2 ≤ childTid`) via `SYS_exit(0)`. -/
public theorem mt_spawn_exit_epilogue {Extra : Nat → Iris.GFunctor} {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} {E : CoPset} {spawnAddr : BitVec 64} {rb : MachineRegs} (halign : spawnAddr.toNat % 4 = 0) (hge2 : 2 ≤ childTid) :
    iprop(codeWords (Extra := Extra) spawnAddr mtSpawnWords ∗ regsOwnAt childTid rb ∗ erasedTrace) ⊢ wpStop Program.pureMem stop childTid E (spawnAddr + 60#64) := by
  mt_start as ⟨#hCode, ⟨hR, #hEr⟩⟩
  have hne_main : childTid ≠ mainTid := by intro h; let n : Nat := childTid; have h1 : n = 1 := h; have h2 : 2 ≤ n := hge2; omega
  have ha15 : (spawnAddr + 60#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha16 : (spawnAddr + 64#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha17 : (spawnAddr + 68#64).toNat % 4 = 0 := mod4_add halign (by decide)
  mt_step; rw [show spawnAddr + 60#64 + 4#64 = spawnAddr + 64#64 by bv_omega]; mt_step; rw [show spawnAddr + 64#64 + 4#64 = spawnAddr + 68#64 by bv_omega]
  mt_apply (entails_cut (codeWords_lookup (pc := spawnAddr) (addr := spawnAddr + 68#64) (ws := mtSpawnWords) 17 rfl (by bv_omega))); mt_splitl []; (focus mt_exact hCode); mt_intro #hC17
  mt_apply (wpStop_exit_thread (prog := Program.pureMem) (stop := stop) (tid := childTid) (E := E) (pc := spawnAddr + 68#64) (rb := { { rb with x0 := 0#64 } with x8 := 93#64 }) rfl ha17 hne_main rfl); mt_frame

section SpawnSpecs
variable {Extra : Nat → Iris.GFunctor} {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {spawnAddr fn arg stackTop : BitVec 64}
  {stackSize : Nat} {stackBytes : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes} {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64} {P_child F : MtIPropFor Extra}
  (hsp16 : stackTop.toNat % 16 = 0) (hsz16 : 16 ≤ stackSize) (hsz64 : stackSize ≤ 2 ^ 64) (hlen : stackBytes.length = stackSize)
  (hx0 : rb.x0 = fn) (hx1 : rb.x1 = arg) (hx2 : rb.x2 = stackTop) (hsp_nz : stackTop ≠ 16#64)
  (hCont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' → iprop(multiThreaded ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗ erasedTrace ∗ F) ⊢ wpStop Program.pureMem stop tid E rb.x30)

section Direct
variable (hChild : ∀ (childTid : Tid) (childRb : MachineRegs) (stackBytes' : List (BitVec 8)),
  2 ≤ childTid → childRb.x0 = arg → childRb.sp = stackTop → childRb.x30 = spawnAddr + 60#64 → stackBytes'.length = stackSize →
  iprop(P_child ∗ multiThreaded ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) stackBytes' ∗ regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗
        tpidrOwnAt childTid .discard tp ∗ ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗ erasedTrace) ⊢ wpStop Program.pureMem stop childTid ⊤ fn)
include hsp16 hsz16 hsz64 hlen hChild

private theorem mt_spawn_child_trampoline {childTid : Tid} {childRb0 : MachineRegs} (halign : spawnAddr.toNat % 4 = 0)
    (hge2 : 2 ≤ childTid) (hx0 : childRb0.x0 = 0#64) (hsp : childRb0.sp = stackTop - 16#64) :
    iprop(codeWords (Extra := Extra) spawnAddr mtSpawnWords ∗ erasedTrace ∗
          (P_child ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) (stackBytes.take (stackSize - 16)) ∗ ptsTo64 (stackTop - 16#64) (.own 1) fn ∗ ptsTo64 (stackTop - 8#64) (.own 1) arg) ∗
          multiThreaded ∗ regsOwnAt childTid childRb0 ∗ tpidrOwnAt childTid .discard tp ∗ ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗ exclMonAt childTid none) ⊢
      wpStop Program.pureMem stop childTid ⊤ (spawnAddr + 40#64) := by
  let stackBase := stackTop - BitVec.ofNat 64 stackSize; have hbase_top := stackBase_add_sub16 stackTop hsz16 hsz64; have hlo_len : (stackBytes.take (stackSize - 16)).length = stackSize - 16 := (by simp [List.length_take, hlen])
  have hadd8 : (stackTop - 16#64) + 8#64 = stackTop - 8#64 := (by bv_omega); have ha40 : (spawnAddr + 40#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha56 : (spawnAddr + 56#64).toNat % 4 = 0 := mod4_add halign (by decide)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨⟨hPch, ⟨hStkLo, ⟨hSl0, hSl1⟩⟩⟩, ⟨#hM, ⟨hCR, ⟨hCTp, ⟨hCSas, ⟨hCSm, hCEm⟩⟩⟩⟩⟩⟩⟩⟩
  mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.2.2.2.1, hx0]; simp only [beq_self_eq_true, ↓reduceIte]; rw [show spawnAddr + 40#64 + 12#64 = spawnAddr + 52#64 by bv_omega] : evalPureWord? (spawnAddr + 40#64) 0xb4000060#32 childRb0 = some (spawnAddr + 52#64, childRb0))
  mt_apply (entails_cut (codeWords_lookup (pc := spawnAddr) (addr := spawnAddr + 52#64) (ws := mtSpawnWords) 13 rfl (by bv_omega))); mt_splitl []; (focus mt_exact hCode); mt_intro #hC13
  have hldp := wpOneStep_ldp64_x9_x0_post16 (Extra := Extra) (prog := Program.pureMem) (stop := stop) (W := wpStop Program.pureMem stop) (tid := childTid) (E := ⊤) (pc := spawnAddr + 52#64) (ea := stackTop - 16#64) (v0 := fn) (v1 := arg) (rb := childRb0) (mod4_add halign (by decide)) (by rw [hsp]; bv_omega) hsp
  rw [hadd8] at hldp; mt_apply (wpStop_step_one hldp); mt_splitl [hCR, hSl0, hSl1]; (focus mt_frame); mt_modintro; mt_intro _ ⟨hCR, ⟨hSl0, hSl1⟩⟩; rw [show spawnAddr + 52#64 + 4#64 = spawnAddr + 56#64 by bv_omega]
  let childRb1 : MachineRegs := { childRb0 with sp := stackTop - 16#64 + 16#64, x9 := fn, x0 := arg }
  mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.2.2.2.2.2.1]; rw [show childRb1.x9 = fn from rfl, show spawnAddr + 56#64 + 4#64 = spawnAddr + 60#64 by bv_omega] : evalPureWord? (spawnAddr + 56#64) 0xd63f0120#32 childRb1 = some (fn, { childRb1 with x30 := spawnAddr + 60#64 }))
  let stackBytes' := stackBytes.take (stackSize - 16) ++ leBytes64 fn ++ leBytes64 arg; have hlen' : stackBytes'.length = stackSize := by simp [stackBytes', hlo_len, leBytes64]; omega
  have hreassem : iprop(ptsToBytes (Extra := Extra) stackBase (.own 1) (stackBytes.take (stackSize - 16)) ∗ ptsTo64 (stackTop - 16#64) (.own 1) fn ∗ ptsTo64 (stackTop - 8#64) (.own 1) arg) ⊢ ptsToBytes stackBase (.own 1) stackBytes' := by
    dsimp only [stackBytes']; rw [List.append_assoc, ptsToBytes_append stackBase (.own 1) _ _ (by simp [hlo_len, leBytes64]; omega), hlo_len, hbase_top, ptsToBytes_append (stackTop - 16#64) (.own 1) _ _ (by simp [leBytes64]), show (leBytes64 fn).length = 8 from rfl, hadd8, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq]
  mt_apply (entails_cut hreassem); mt_splitl [hStkLo, hSl0, hSl1]; (focus mt_frame); mt_intro hFullStk
  mt_apply (hChild childTid { childRb1 with x30 := spawnAddr + 60#64 } stackBytes' hge2 rfl (by change stackTop - 16#64 + 16#64 = stackTop; bv_omega) rfl hlen'); mt_frame

private theorem mt_spawn_retry_loop {retAddr : BitVec 64} {rb0 : MachineRegs} (halign : spawnAddr.toNat % 4 = 0) (hsp_nz : stackTop ≠ 16#64)
    (h0x1 : rb0.x1 = stackTop - 16#64) (h0x8 : rb0.x8 = 220#64) (h0x30 : rb0.x30 = retAddr)
    (hCont : ∀ childTid : Tid, iprop(multiThreaded ∗ regsOwnAt tid { rb0 with x0 := BitVec.ofNat 64 childTid } ∗ exclMonAt tid none ∗ tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗ erasedTrace ∗ F) ⊢ wpStop Program.pureMem stop tid E retAddr) :
    iprop(codeWords (Extra := Extra) spawnAddr mtSpawnWords ∗ erasedTrace) ⊢
      iprop(∀ x0v : BitVec 64, (regsOwnAt tid { rb0 with x0 := x0v } ∗ exclMonAt tid none ∗ tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗ (singleThread (.own 1) ∨ multiThreaded) ∗
        (P_child ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) (stackBytes.take (stackSize - 16)) ∗ ptsTo64 (stackTop - 16#64) (.own 1) fn ∗ ptsTo64 (stackTop - 8#64) (.own 1) arg) ∗ F) -∗ wpStop Program.pureMem stop tid E (spawnAddr + 28#64)) := by
  mt_start as ⟨#hCode', #hEr'⟩; mt_loeb as IH; mt_intro %x0v ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hSp, ⟨hRc, hF⟩⟩⟩⟩⟩⟩⟩
  have ha28 : (spawnAddr + 28#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha32 : (spawnAddr + 32#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha40 : (spawnAddr + 40#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha44 : (spawnAddr + 44#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha48 : (spawnAddr + 48#64).toNat % 4 = 0 := mod4_add halign (by decide)
  mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.2.1]; rw [show spawnAddr + 28#64 + 4#64 = spawnAddr + 32#64 by bv_omega] : evalPureWord? (spawnAddr + 28#64) 0xd281e000#32 { rb0 with x0 := x0v } = some (spawnAddr + 32#64, { rb0 with x0 := 0xf00#64 }))
  mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.2.2.1]; rw [show spawnAddr + 32#64 + 4#64 = spawnAddr + 36#64 by bv_omega] : evalPureWord? (spawnAddr + 32#64) 0xf2a000a0#32 { rb0 with x0 := 0xf00#64 } = some (spawnAddr + 36#64, { rb0 with x0 := 0x50f00#64 }))
  mt_apply (entails_cut (codeWords_lookup (pc := spawnAddr) (addr := spawnAddr + 36#64) (ws := mtSpawnWords) 9 rfl (by bv_omega))); mt_splitl []; (focus mt_exact hCode'); mt_intro #hC9
  let rbClone : MachineRegs := { rb0 with x0 := 0x50f00#64 }
  have hx1_nz : rbClone.x1 ≠ 0#64 := fun h => hsp_nz (by change rb0.x1 = 0#64 at h; rw [h0x1] at h; bv_omega)
  mt_apply (wpStop_clone_any_sysvsem_retry (Extra := Extra) (prog := Program.pureMem) (stop := stop) (tid := tid) (E := E) (pc := spawnAddr + 36#64) (rb := rbClone) (dq := dq) (tp := tp) (sas := sas) (sm := sm)
    (R_child := iprop(P_child ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) (stackBytes.take (stackSize - 16)) ∗ ptsTo64 (stackTop - 16#64) (.own 1) fn ∗ ptsTo64 (stackTop - 8#64) (.own 1) arg)) rfl (mod4_add halign (by decide)) h0x8 rfl hx1_nz); mt_frame
  mt_splitl []
  · mt_intro %childTid ⟨%hct, ⟨hRc', ⟨#hM, ⟨hCR, ⟨hCTp, ⟨hCSas, ⟨hCSm, ⟨_, hCEm⟩⟩⟩⟩⟩⟩⟩⟩; rw [show spawnAddr + 36#64 + 4#64 = spawnAddr + 40#64 by bv_omega]
    mt_apply (mt_spawn_child_trampoline (childRb0 := { rbClone with x0 := 0#64, sp := rbClone.x1 }) (tp := tp) (sm := sm) (P_child := P_child) hsp16 hsz16 hsz64 hlen hChild halign hct rfl h0x1); mt_frame
  · mt_intro ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hErP, hRes⟩⟩⟩⟩; rw [show spawnAddr + 36#64 + 4#64 = spawnAddr + 40#64 by bv_omega]; mt_cases hRes as (hSucc | hFail)
    · mt_cases hSucc as ⟨%childTid, ⟨%hct, ⟨#hM, hR⟩⟩⟩; obtain ⟨hnz, hnn⟩ := childTid_nonzero_nonneg hct.1 hct.2; let rbRet : MachineRegs := { rb0 with x0 := BitVec.ofNat 64 childTid }
      mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.2.2.2.1, show (rbRet.x0 == 0#64) = false from hnz]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [show spawnAddr + 40#64 + 4#64 = spawnAddr + 44#64 by bv_omega] : evalPureWord? (spawnAddr + 40#64) 0xb4000060#32 rbRet = some (spawnAddr + 44#64, rbRet))
      mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.2.2.2.2.1, show rbRet.x0.getLsbD 63 = false from hnn]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [show spawnAddr + 44#64 + 4#64 = spawnAddr + 48#64 by bv_omega] : evalPureWord? (spawnAddr + 44#64) 0xb7ffff80#32 rbRet = some (spawnAddr + 48#64, rbRet))
      mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.2.2.2.2.2.2]; exact congrArg some (congrArg (·, rbRet) h0x30) : evalPureWord? (spawnAddr + 48#64) 0xd65f03c0#32 rbRet = some (retAddr, rbRet))
      mt_apply (hCont childTid); mt_frame
    · mt_cases hFail as ⟨%err, ⟨%herr, ⟨hSp', ⟨hR, hRc'⟩⟩⟩⟩; obtain ⟨hnz, hneg⟩ := clone_err_nonzero_neg herr; let rbErr : MachineRegs := { rb0 with x0 := err }
      mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.2.2.2.1, show (rbErr.x0 == 0#64) = false from hnz]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [show spawnAddr + 40#64 + 4#64 = spawnAddr + 44#64 by bv_omega] : evalPureWord? (spawnAddr + 40#64) 0xb4000060#32 rbErr = some (spawnAddr + 44#64, rbErr))
      mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.2.2.2.2.1, show rbErr.x0.getLsbD 63 = true from hneg]; simp only [↓reduceIte]; rw [show spawnAddr + 44#64 + (-16#64) = spawnAddr + 28#64 by bv_omega] : evalPureWord? (spawnAddr + 44#64) 0xb7ffff80#32 rbErr = some (spawnAddr + 28#64, rbErr))
      mt_specialize IH with %err; mt_apply IH; mt_frame
section Entry
include hx0 hx1 hx2 hsp_nz hCont

/-- Placement-generic, `{Extra}`-polymorphic `MtWpUnified` specification for `mt_spawn`: handles 1st..Nth spawns uniformly, retries `-EAGAIN`/`-ENOMEM` via `mt_loeb`, transfers `P_child` and the worker stack to `fn`, and returns to `rb.x30` preserving `PreservesCalleeRegs`. -/
public theorem mt_spawn_spec (halign : spawnAddr.toNat % 4 = 0) :
    iprop(codeWords (Extra := Extra) spawnAddr mtSpawnWords ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗ erasedTrace ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) stackBytes ∗ P_child ∗ F) ⊢
      wpStop Program.pureMem stop tid E spawnAddr := by
  let stackBase := stackTop - BitVec.ofNat 64 stackSize; have hbase_top := stackBase_add_sub16 stackTop hsz16 hsz64; have hadd8 : (stackTop - 16#64) + 8#64 = stackTop - 8#64 := by bv_omega
  have hstk_split : ptsToBytes (Extra := Extra) stackBase (.own 1) stackBytes =
      iprop(ptsToBytes stackBase (.own 1) (stackBytes.take (stackSize - 16)) ∗ ptsTo64 (stackTop - 16#64) (.own 1) (Arm64.word64OfBytesLE (stackBytes.drop (stackSize - 16)) 0) ∗ ptsTo64 (stackTop - 8#64) (.own 1) (Arm64.word64OfBytesLE ((stackBytes.drop (stackSize - 16)).drop 8) 0)) := by
    rw [ptsToBytes_split_at stackBase (.own 1) stackBytes (stackSize - 16) (by omega) (by omega), hbase_top,
        ptsToBytes_split_ptsTo64 (stackTop - 16#64) (.own 1) _ (by simp [List.length_drop, hlen]; omega) (by simp [List.length_drop, hlen]; omega), hadd8,
        ptsToBytes_split_ptsTo64 (stackTop - 8#64) (.own 1) _ (by simp [List.length_drop, hlen]; omega) (by simp [List.length_drop, hlen]; omega),
        show ((stackBytes.drop (stackSize - 16)).drop 8).drop 8 = [] by rw [List.eq_nil_iff_length_eq_zero]; simp [List.length_drop, hlen]; omega, ptsToBytes_nil, mtIProp_eq_of_bientails sep_emp]
  rw [show stackTop - BitVec.ofNat 64 stackSize = stackBase from rfl, hstk_split]
  mt_start as ⟨#hCode, ⟨hSp, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hEr, ⟨⟨hStkLo, ⟨hSlot0, hSlot1⟩⟩, ⟨hPch, hF⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let rb1 : MachineRegs := { rb with x9 := stackTop - 16#64 }
  mt_step using (by rw [(eval_pure_mt_words _ _).1]; dsimp only [rb1]; rw [hx2] : evalPureWord? spawnAddr 0xd1004049#32 rb = some (spawnAddr + 4#64, rb1))
  mt_apply (entails_cut (codeWords_lookup (pc := spawnAddr) (addr := spawnAddr + 4#64) (ws := mtSpawnWords) 1 rfl (by bv_omega))); mt_splitl []; · mt_exact hCode
  mt_intro #hC1
  have hstp := wpOneStep_stp64_x0_x1_x9 (Extra := Extra) (prog := Program.pureMem) (stop := stop) (W := wpStop Program.pureMem stop) (tid := tid) (E := E) (pc := spawnAddr + 4#64) (ea := stackTop - 16#64)
    (old0 := Arm64.word64OfBytesLE (stackBytes.drop (stackSize - 16)) 0) (old1 := Arm64.word64OfBytesLE ((stackBytes.drop (stackSize - 16)).drop 8) 0) (rb := rb1) (r := r) (mod4_add halign (by decide)) rfl
  rw [hadd8, show rb1.x0 = fn from hx0, show rb1.x1 = arg from hx1] at hstp; mt_apply (wpStop_step_one hstp); mt_splitl [hR, hEx, hSlot0, hSlot1]; · mt_frame
  mt_modintro; mt_intro _ ⟨hR, ⟨hEx, ⟨hSlot0, hSlot1⟩⟩⟩; rw [show spawnAddr + 4#64 + 4#64 = spawnAddr + 8#64 by bv_omega]
  have ha8 : (spawnAddr + 8#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha12 : (spawnAddr + 12#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha16 : (spawnAddr + 16#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha20 : (spawnAddr + 20#64).toNat % 4 = 0 := mod4_add halign (by decide); have ha24 : (spawnAddr + 24#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let rb2 : MachineRegs := { rb1 with x1 := stackTop - 16#64 }; let rb3 : MachineRegs := { rb2 with x2 := 0#64 }; let rb4 : MachineRegs := { rb3 with x3 := 0#64 }; let rb5 : MachineRegs := { rb4 with x4 := 0#64 }; let rb6 : MachineRegs := { rb5 with x8 := 220#64 }
  mt_step using (by rw [(eval_pure_mt_words _ _).2.1]; rw [show spawnAddr + 8#64 + 4#64 = spawnAddr + 12#64 by bv_omega] : evalPureWord? (spawnAddr + 8#64) 0xaa0903e1#32 rb1 = some (spawnAddr + 12#64, rb2))
  mt_step using (by rw [(eval_pure_mt_words _ _).2.2.1]; rw [show spawnAddr + 12#64 + 4#64 = spawnAddr + 16#64 by bv_omega] : evalPureWord? (spawnAddr + 12#64) 0xd2800002#32 rb2 = some (spawnAddr + 16#64, rb3))
  mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.1]; rw [show spawnAddr + 16#64 + 4#64 = spawnAddr + 20#64 by bv_omega] : evalPureWord? (spawnAddr + 16#64) 0xd2800003#32 rb3 = some (spawnAddr + 20#64, rb4))
  mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.1]; rw [show spawnAddr + 20#64 + 4#64 = spawnAddr + 24#64 by bv_omega] : evalPureWord? (spawnAddr + 20#64) 0xd2800004#32 rb4 = some (spawnAddr + 24#64, rb5))
  mt_step using (by rw [(eval_pure_mt_words _ _).2.2.2.2.2.1]; rw [show spawnAddr + 24#64 + 4#64 = spawnAddr + 28#64 by bv_omega] : evalPureWord? (spawnAddr + 24#64) 0xd2801b88#32 rb5 = some (spawnAddr + 28#64, rb6))
  mt_apply (entails_cut (mt_spawn_retry_loop (rb0 := rb6) (retAddr := rb.x30) (dq := dq) (tp := tp) (sas := sas) (sm := sm) (P_child := P_child) (F := F) hsp16 hsz16 hsz64 hlen hChild halign hsp_nz rfl rfl rfl (fun childTid => hCont { rb6 with x0 := BitVec.ofNat 64 childTid } ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
  mt_splitl []; (focus mt_frame); mt_intro hL; mt_specialize hL with %rb6.x0; mt_apply hL; mt_frame

/-- `codeAtomRealizesSlice` wrapper over `mt_spawn_spec` (`hnoRelocs := rfl`, `hbytes := rfl`, `halignAtom := by decide`). -/
public theorem mt_spawn_atom_spec {atom : AtomSep.ObjLink.CodeAtom} {pl : AtomSep.ObjLink.LinkPlacement} {slice : List (BitVec 8)}
    (hAddr : spawnAddr = pl.atomAddr atom.id) (hnoRelocs : atom.relocs = []) (hbytes : atom.bytes = wordsToBytes mtSpawnWords) (halignAtom : 4 ∣ Nat.max atom.align 4) (hreal : AtomSep.ObjLink.codeAtomRealizesSlice atom pl slice = true) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt spawnAddr slice)) ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗ erasedTrace ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) stackBytes ∗ P_child ∗ F) ⊢ wpStop Program.pureMem stop tid E spawnAddr := by
  subst hAddr; exact (sep_mono (codeWords_mtSpawn_of_codeAtom hnoRelocs hbytes hreal) .rfl).trans (mt_spawn_spec hsp16 hsz16 hsz64 hlen hx0 hx1 hx2 hsp_nz hCont hChild (atom_align4 halignAtom hreal))

end Entry
end Direct

section Ret
variable (hChild : ∀ (childTid : Tid) (childRb : MachineRegs) (stackBytes' : List (BitVec 8)),
    2 ≤ childTid → childRb.x0 = arg → childRb.sp = stackTop → childRb.x30 = spawnAddr + 60#64 → stackBytes'.length = stackSize →
    iprop((□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
          P_child ∗ multiThreaded ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) stackBytes' ∗ regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗
          tpidrOwnAt childTid .discard tp ∗ ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗ erasedTrace) ⊢ wpStop Program.pureMem stop childTid ⊤ fn)
include hsp16 hsz16 hsz64 hlen hx0 hx1 hx2 hsp_nz hCont hChild

/-- Convenience wrapper over `mt_spawn_spec` where `fn` returns to `childRb.x30` (`= spawnAddr + 60#64`) with `regsOwnAt childTid childRb' ∗ erasedTrace`, automatically discharging `SYS_exit(0)`. -/
public theorem mt_spawn_spec_ret (halign : spawnAddr.toNat % 4 = 0) :
    iprop(codeWords (Extra := Extra) spawnAddr mtSpawnWords ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗ erasedTrace ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) stackBytes ∗ P_child ∗ F) ⊢ wpStop Program.pureMem stop tid E spawnAddr := by
  mt_start as ⟨#hCode, ⟨hSp, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hEr, ⟨hStk, ⟨hPch, hF⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (mt_spawn_spec (r := r) (dq := dq) (tp := tp) (sas := sas) (sm := sm) (P_child := iprop(codeWords spawnAddr mtSpawnWords ∗ P_child)) (F := F) hsp16 hsz16 hsz64 hlen hx0 hx1 hx2 hsp_nz hCont
    (fun childTid childRb stackBytes' hge2 hx0' hsp' hx30' hlen' => by
      mt_start as ⟨⟨#hCode', hPch'⟩, ⟨#hM', ⟨hStk', ⟨hCR', ⟨hCEx', ⟨hCTp', ⟨hCSas', ⟨hCSm', #hEr'⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (hChild childTid childRb stackBytes' hge2 hx0' hsp' hx30' hlen'); mt_splitl []
      · mt_modintro; mt_intro %childRb' ⟨hCR'', #hEr''⟩; rw [hx30']; mt_apply (mt_spawn_exit_epilogue (rb := childRb') halign hge2); mt_frame
      · mt_frame) halign); mt_frame

/-- `codeAtomRealizesSlice` wrapper over `mt_spawn_spec_ret`. -/
public theorem mt_spawn_atom_spec_ret {atom : AtomSep.ObjLink.CodeAtom} {pl : AtomSep.ObjLink.LinkPlacement} {slice : List (BitVec 8)}
    (hAddr : spawnAddr = pl.atomAddr atom.id) (hnoRelocs : atom.relocs = []) (hbytes : atom.bytes = wordsToBytes mtSpawnWords) (halignAtom : 4 ∣ Nat.max atom.align 4) (hreal : AtomSep.ObjLink.codeAtomRealizesSlice atom pl slice = true) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt spawnAddr slice)) ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗ erasedTrace ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) stackBytes ∗ P_child ∗ F) ⊢ wpStop Program.pureMem stop tid E spawnAddr := by
  subst hAddr; exact (sep_mono (codeWords_mtSpawn_of_codeAtom hnoRelocs hbytes hreal) .rfl).trans (mt_spawn_spec_ret hsp16 hsz16 hsz64 hlen hx0 hx1 hx2 hsp_nz hCont hChild (atom_align4 halignAtom hreal))

end Ret
end SpawnSpecs

end CaseStudies.MiniThreadRT.Proofs.Runtime
