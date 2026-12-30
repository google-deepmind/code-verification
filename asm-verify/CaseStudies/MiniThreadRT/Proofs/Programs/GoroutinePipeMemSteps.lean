/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Ipm
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
import ProofLib.Core.Pure.Bytes

/-!
# Generic `MT-IPM` Plumbing & Memory Single-Step Rules (`GoroutinePipeMemSteps`)

Generic separation-logic plumbing and `wpStop` continuation wrappers for `LDR`, `STR`, `STP`,
`LDP`, `LDRB`, and `STRB` instructions, parametric over any Iris camera stack `Extra`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe

open Arm64 Arm64.Process
open AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

/-! ## 1. Small IPM Plumbing Helpers -/

/-- Forward-chaining cut inside `MT-IPM`. -/
public theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

private theorem entails_of_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := h ▸ .rfl

private theorem persist_extract_pure {Extra : Nat → Iris.GFunctor}
    {A B Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) (hk : φ → iprop(A ∗ B) ⊢ Q) : iprop(A ∗ B) ⊢ Q :=
  (and_intro (sep_elim_left.trans h) .rfl).trans (pure_elim_left hk)

private theorem pure_intro_sep {Extra : Nat → Iris.GFunctor}
    {P Q : MtIPropFor Extra} {φ : Prop} (hφ : φ) (hQ : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  emp_sep.mpr.trans (sep_mono (pure_intro hφ) hQ)

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor}
    {P Q : MtIPropFor Extra} {φ : Prop} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  sep_and.trans (pure_elim_left h)

public theorem intro_pure_hyp {Extra : Nat → Iris.GFunctor} {φ : Prop} (hφ : φ) {Q : MtIPropFor Extra} :
    iprop(⌜φ⌝ -∗ Q) ⊢ Q :=
  (emp_sep.mpr.trans (sep_mono (pure_intro hφ) .rfl)).trans (sep_comm.mp.trans (wand_elim .rfl))

private theorem sep_assoc_eq {Extra : Nat → Iris.GFunctor} (P Q R : MtIPropFor Extra) :
    iprop((P ∗ Q) ∗ R) = iprop(P ∗ (Q ∗ R)) :=
  mtIProp_eq_of_bientails BI.sep_assoc

private theorem sep_comm_eq {Extra : Nat → Iris.GFunctor} (P Q : MtIPropFor Extra) :
    iprop(P ∗ Q) = iprop(Q ∗ P) :=
  mtIProp_eq_of_bientails BI.sep_comm

local instance instStdAssocMtSep {Extra : Nat → Iris.GFunctor} :
    Std.Associative (fun P Q : MtIPropFor Extra => iprop(P ∗ Q)) :=
  ⟨sep_assoc_eq⟩

local instance instStdCommMtSep {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (fun P Q : MtIPropFor Extra => iprop(P ∗ Q)) :=
  ⟨sep_comm_eq⟩

/-- Non-destructive pure observation inside `MT-IPM`. -/
public theorem pure_observe {Extra : Nat → Iris.GFunctor} {A Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) : iprop(A ∗ (∀ (_ : φ), A -∗ Q)) ⊢ Q :=
  wand_elim ((and_intro h .rfl).trans (imp_elim (pure_elim' fun hφ =>
    imp_intro (and_elim_r.trans (wand_intro ((sep_mono .rfl (forall_elim hφ)).trans
      (sep_comm.mp.trans (wand_elim .rfl))))))))

/-- `wpStop` continuation wrapper for pure register/control-flow steps (`evalPureWord?`). -/
public theorem wpStop_pure_step {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_evalPureWord (Extra := Extra) halign heval)
    (R := iprop(regsOwnAt tid rb' -∗ wpStop prog stop tid E pc'))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨hR, hK⟩⟩; mt_specialize hK with hR; mt_exact hK

/-- `fragCodeAt` at `mainTid` is `CoreId`, hence persistent in `MtIPropFor`. -/
public theorem coreId_atTid_fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (atTid mainTid (AtomSep.fragCodeAt addr bs)) := by
  refine ⟨congrArg some (MtMachineFrag.ext ?_ ?_ rfl rfl rfl rfl)⟩
  · funext t
    change Iris.ORA.core (if t == mainTid then toThreadCpu (AtomSep.fragCodeAt addr bs) else {}) =
      if t == mainTid then toThreadCpu (AtomSep.fragCodeAt addr bs) else {}
    split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine AtomSep.LinuxMemFrag.ext rfl (funext fun a => ?_) rfl
    change Iris.ORA.core ((AtomSep.fragCodeAt addr bs).codeMem a) =
      (AtomSep.fragCodeAt addr bs).codeMem a
    cases (AtomSep.fragCodeAt addr bs).codeMem a <;> rfl

public instance instPersistentFragCodeAt {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Persistent (ownMtFrag (Extra := Extra) (atTid mainTid (AtomSep.fragCodeAt addr bs))) := by
  haveI := coreId_atTid_fragCodeAt addr bs
  infer_instance

/-! ## 2. Generic Memory Read / Write Single-Step Rules -/

private theorem spAligned_of_mod16 {s : Arm64.State} (h : s.sp.toNat % 16 = 0) :
    s.spAligned = true := by
  simp only [Arm64.CpuState.spAligned, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0b1111#64).toNat = 15 from rfl, BitVec.toNat_ofNat]
  rw [show s.sp.toNat &&& 15 = s.sp.toNat % 16 from Nat.and_two_pow_sub_one_eq_mod _ 4]
  omega

private theorem userVaMapped_writeBytes {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hva : UserVaMapped m) : UserVaMapped (m.writeBytes addr bs) := by
  intro a hmp
  rw [AtomSep.perm_writeBytes_core] at hmp
  exact hva a hmp

private theorem mem_write8_eq_writeBytes (m : Memory) (ea : BitVec 64) (b : BitVec 8) :
    m.write8 ea b = m.writeBytes ea [b] := by
  simp [AsmCore.Mem.writeBytes]

private theorem mem_write64_eq_writeBytes (m : Memory) (ea : BitVec 64) (v : BitVec 64) :
    m.write64 ea v = m.writeBytes ea (leBytes64 v) := by
  simpa [leBytes64] using AtomSep.write64_eq_writeBytes_core m ea v

private theorem mem_writeBytes_append (m : Memory) (ea : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    m.writeBytes ea (bs1 ++ bs2) = (m.writeBytes ea bs1).writeBytes (ea + BitVec.ofNat 64 bs1.length) bs2 := by
  induction bs1 generalizing m ea with
  | nil => simp [AsmCore.Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.cons_append, List.length_cons, AsmCore.Mem.writeBytes]
    rw [ih (m.write8 ea b) (ea + 1#64)]
    congr 1; bv_omega

private theorem allPerm_split {m : Memory} {p : Option Perm → Bool} {ea : BitVec 64} {n1 n2 : Nat}
    (h : m.allPerm p ea (n1 + n2) = true) :
    m.allPerm p ea n1 = true ∧ m.allPerm p (ea + BitVec.ofNat 64 n1) n2 = true := by
  induction n1 generalizing ea with
  | zero => simpa [AsmCore.Mem.allPerm] using h
  | succ k ih =>
    rw [show k + 1 + n2 = (k + n2) + 1 by omega] at h
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true] at h ⊢
    obtain ⟨h0, hrest⟩ := ih h.2
    refine ⟨⟨h.1, h0⟩, ?_⟩
    simpa [show ea + 1#64 + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (k + 1) by bv_omega] using hrest

private theorem allMetaReadable_split {m : Memory} {ea : BitVec 64} {n1 n2 : Nat}
    (h : m.allMetaReadable ea (n1 + n2) = true) :
    m.allMetaReadable ea n1 = true ∧ m.allMetaReadable (ea + BitVec.ofNat 64 n1) n2 = true := by
  induction n1 generalizing ea with
  | zero => simpa [AsmCore.Mem.allMetaReadable] using h
  | succ k ih =>
    rw [show k + 1 + n2 = (k + n2) + 1 by omega] at h
    simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
    obtain ⟨h0, hrest⟩ := ih h.2
    refine ⟨⟨h.1, h0⟩, ?_⟩
    simpa [show ea + 1#64 + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (k + 1) by bv_omega] using hrest

private theorem canRead_split {m : Memory} {ea : BitVec 64} {n1 n2 : Nat}
    (h : m.canRead ea (n1 + n2) = true) :
    m.canRead ea n1 = true ∧ m.canRead (ea + BitVec.ofNat 64 n1) n2 = true := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at h ⊢
  obtain ⟨hp1, hp2⟩ := allPerm_split h.1
  obtain ⟨hm1, hm2⟩ := allMetaReadable_split h.2
  exact ⟨⟨hp1, hm1⟩, ⟨hp2, hm2⟩⟩

private theorem canWrite_split {m : Memory} {ea : BitVec 64} {n1 n2 : Nat}
    (h : m.canWrite ea (n1 + n2) = true) :
    m.canWrite ea n1 = true ∧ m.canWrite (ea + BitVec.ofNat 64 n1) n2 = true := by
  simp only [AsmCore.Mem.canWrite] at h ⊢
  exact allPerm_split h

private theorem ptsToBytes_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq bs))) :
    ms.shared.mem.canRead addr bs.length = true ∧
    ∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1
  rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr dq bs • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have hr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView (s := ms.toThreadSingle ts) hm'
  refine ⟨by simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hr.2.1, fun i hi => ?_⟩
  simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hr.2.2.2 i hi

private theorem ptsToBytes_canWrite_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts) (hlen : bs.length ≤ 2 ^ 64)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) bs))) :
    ms.shared.mem.canWrite addr bs.length = true := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1
  rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr (.own 1) bs • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have huninit := ptsTo_to_uninit_rel hlen hm'
  have hcw := canWrite_of_fragPtsToUninitCore arm64LinuxCpuView huninit
  simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcw.2

private theorem read64_of_read8_leBytes64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  by_cases c1 : i < 16
  · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases c2 : i < 24
  · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
      show 16 + (i - 8 - 8) = i by omega]
  by_cases c3 : i < 32
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
  by_cases c4 : i < 40
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
      show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
  by_cases c5 : i < 48
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
  by_cases c6 : i < 56
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

/-- Generic `.tot` single-step rule for pure memory-reading instructions (`LDR`, `LDP`, `LDRB`). -/
private theorem wpOneStep_memRead_bytes {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {dq : DFrac} {bs : List (BitVec 8)} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hno_excl : ∀ ms tid ts, execThreadPure ms tid ts inst =
      ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts))
        (execInstPure inst (ms.toThreadSingle ts)).exclMon false)
    (_hlen : bs.length ≤ 2 ^ 64)
    (hstep : ∀ s : Arm64.State, UserVaMapped s.mem → s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧ s'.os = s.os ∧
      s'.exclFails.length ≤ s.exclFails.length ∧ s'.icache = s.icache ∧ s'.fpcr = s.fpcr)
    (hsve : ∀ s : Arm64.State, (execInstPure inst s).sve = s.sve := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hzva : ∀ s : Arm64.State, (execInstPure inst s).zvaGranule = s.zvaGranule := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hcache : ∀ s : Arm64.State, (execInstPure inst s).cacheLine = s.cacheLine := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hcpu : ∀ s : Arm64.State, (execInstPure inst s).cpu = s.cpu := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hexclMon : ∀ s : Arm64.State, (execInstPure inst s).exclMon = s.exclMon := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by
      intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToBytes ea dq bs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ ptsToBytes ea dq bs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea dq bs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (by
      rw [ptsToBytes_eq_atTid tid]
      exact (ownMtStateAuth_frag_agree ms _).trans
        (BI.pure_mono fun h => ptsToBytes_read_of_mtRel hts h.2.2)) fun hread => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  obtain ⟨hcr, hr8⟩ := hread
  let s := ms.toThreadSingle ts
  let s' := execInstPure inst s
  obtain ⟨hrun', hpc', hrb', hmem', htp', hdit', hos', hexcl', hicache', hfpcr'⟩ :=
    hstep s hva htrun hts_pc hrb hcr hr8
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hmt => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hmt hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    rw [hno_excl, hexclMon s] at this; exact this
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' ts.exclMon false
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' ts.exclMon false :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' ts.exclMon false
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr rfl)
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htp' hdit' hos' hexcl'
      (hicache := fun a => by rw [hicache']; exact Nat.le_refl _) (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve s]; exact h) (hzva := hzva s) (hcache := hcache s) (hcpu := hcpu s))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
             ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_ro (by change s'.mem = ms.shared.mem; exact hmem')
      (by simp [ms', GhostMtState.applyThreadSingle]) hmon_pres)
    (entails_of_ac (show _ =
      iprop(ownExclMonAuth (Extra := Extra) ms ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ownTraceChanAuth tr rem ∗ erasedTrace ∗
             codeWord pc word ∗ ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨hms'_ms, hrel⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := ts.exclMon) (invOthers := false)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb' ∗ ptsToBytes ea dq bs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine Entails.trans (BI.sep_mono_left hsi) ?_
  refine Entails.trans (BI.sep_mono_right BI.sep_elim_left) ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans (pure_intro_sep htn .rfl) ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  exact BI.sep_mono_left wokenRegsPoolU_applyThreadSingle

private theorem mtHwMonRel_conc_regs_applyThreadSingle_gp
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {f f' : MachineFrag} {ff : MtMachineFrag}
    (hf_hw : f.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hf'_hw : f'.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hzva : s'.zvaGranule = ms.shared.zvaGranule)
    (hcache : s'.cacheLine = ms.shared.cacheLine)
    (hcpu : s'.cpu = ms.shared.cpu)
    (hhw : MtHwMonRel .conc ms (atTid tid f • ff)) :
    MtHwMonRel .conc (ms.applyThreadSingle tid ts s' newMon invOthers) (atTid tid f' • ff) := by
  have heq_excl : ∀ t, ((atTid tid f' • ff).threads t).exclMonAddr =
      ((atTid tid f • ff).threads t).exclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr]
    split <;> simp [hf_hw, hf'_hw]
  have heq_conc : ∀ t, ((atTid tid f' • ff).threads t).concExclMonAddr =
      ((atTid tid f • ff).threads t).concExclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
    split <;> rfl
  have hzf : (atTid tid f').zvaGranule = (atTid tid f).zvaGranule := by simp [atTid, hf_hw, hf'_hw]
  have hcf : (atTid tid f').cacheLine = (atTid tid f).cacheLine := by simp [atTid, hf_hw, hf'_hw]
  have hcpuf : (atTid tid f').cpuBits = (atTid tid f).cpuBits := by simp [atTid, hf_hw, hf'_hw]
  refine ⟨⟨fun t => by rw [heq_excl t]; exact hhw.1.1 t, fun t ts' hts' => ?_,
    fun t => by rw [heq_conc t]; exact hhw.1.2.2.1 t,
    fun t => by rw [heq_excl t, heq_conc t]; exact hhw.1.2.2.2 t⟩,
    fun ag hag => ?_, fun ag hag => ?_, fun ag hag => ?_⟩
  · rw [heq_conc t]
    by_cases ht : t = tid
    · subst t
      have hnone : ((atTid tid f • ff).threads tid).concExclMonAddr = none :=
        mtExclMonAddrConcDisjoint_conc_none_of_excl_some hhw.1.2.2.2 (by
          simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, hf_hw]
          cases (ff.threads tid).exclMonAddr <;> rfl)
      rw [hnone]; trivial
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hhw.1.2.1 t ts' hts'
      | true =>
        simp only [↓reduceIte] at hts'
        cases hprev : ms.threads t with
        | none => rw [hprev] at hts'; cases hts'
        | some ts0 =>
          rw [hprev] at hts'; simp only [Option.map_some, Option.some.injEq] at hts'; subst hts'
          have hrel0 := hhw.1.2.1 t ts0 hprev
          unfold ThreadState.invalidateExclMonIfChanged
          cases hm0 : ts0.exclMon with
          | none => exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
          | some mon0 =>
            dsimp only
            split
            · exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
            · rw [← hm0]; exact hrel0
  · have hag' : (atTid tid f • ff).zvaGranule = some ag := by
      simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
    have hsz : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.zvaGranule =
        ms.shared.zvaGranule := hzva
    rw [hsz]; exact hhw.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cacheLine = some ag := by
      simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cacheLine =
        ms.shared.cacheLine := hcache
    rw [hsc]; exact hhw.2.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cpuBits = some ag := by
      simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cpu =
        ms.shared.cpu := hcpu
    rw [hsc]; exact hhw.2.2.2 ag hag'

private theorem mtStateAuth_update_regs_writeBytes_apply {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hlen : oldBs.length = newBs.length)
    (hbound : oldBs.length ≤ 2 ^ 64)
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                  regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs) := by
  simp only [regsOwnAt_eq, ptsToBytes_eq_atTid tid]
  rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (hva' := by change UserVaMapped s'.mem; rw [hmem]; exact userVaMapped_writeBytes hva)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_gp rfl rfl hzva hcache hcpu hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1
    rw [projectTid_op, projectTid_atTid] at hs
    have hswap1 : (fragRegs rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid ff =
        fragPtsTo ea (.own 1) oldBs • (fragRegs rb • projectTid tid ff) := by
      rw [ORA.comm (x := fragRegs rb), ← ORA.assoc]
    have hswap2 : fragPtsToUninit ea newBs.length • (fragRegs rb • projectTid tid ff) =
        (fragRegs rb • fragPtsToUninit ea newBs.length) • projectTid tid ff := by
      rw [ORA.assoc, ORA.comm (x := fragPtsToUninit ea _)]
    rw [hswap1] at hs
    have hu := ptsTo_to_uninit_rel hbound hs
    rw [hlen, hswap2] at hu
    have hu_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hu
    exact AtomSep.machineRelPropCore_update_regs_writeBytes_uninit arm64LinuxCpuView
      (s := { ms.toThreadSingle ts with exclFails := s'.exclFails }) (s' := s')
      hrb' (by change s'.mem = ms.shared.mem.writeBytes ea newBs; exact hmem)
      htpidr ⟨congrArg (·.brkStart) hos, congrArg (·.brk) hos⟩
      (congrArg (·.physMemAvail) hos) (congrArg (·.fs) hos) (congrArg (·.trace) hos)
      (congrArg (·.sigActions) hos) (congrArg (·.sigAltStack) hos) rfl hu_ef
      (congrArg (·.sigMask) hos) (congrArg (·.sigPending) hos) hicache
      (hstk := congrArg (·.isStackByte) hos)
  · have hmon := hts_mr.2.2.2.2.1
    simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, fragPtsTo,
      AtomSep.fragPtsToCore] using hmon
  · have hhw := hts_mr.2.2.2.2.2.1; rw [projectTid_op, projectTid_atTid] at hhw; exact hhw

/-- Generic `.tot` single-step rule for pure memory-writing instructions (`STR`, `STP`, `STRB`). -/
private theorem wpOneStep_memWrite_bytes {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {oldBs newBs : List (BitVec 8)} {rb rb' : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hno_excl : ∀ ms tid ts, execThreadPure ms tid ts inst =
      ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts))
        (execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (hlen : oldBs.length = newBs.length) (hbound : oldBs.length ≤ 2 ^ 64)
    (hstep : ∀ s : Arm64.State, UserVaMapped s.mem → s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea oldBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧
      s'.os = s.os ∧ s'.exclFails.length ≤ s.exclFails.length ∧ s'.icache = s.icache ∧
      s'.fpcr = s.fpcr)
    (hsve : ∀ s : Arm64.State, (execInstPure inst s).sve = s.sve := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hzva : ∀ s : Arm64.State, (execInstPure inst s).zvaGranule = s.zvaGranule := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hcache : ∀ s : Arm64.State, (execInstPure inst s).cacheLine = s.cacheLine := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hcpu : ∀ s : Arm64.State, (execInstPure inst s).cpu = s.cpu := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by
      intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗
              exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea (.own 1) oldBs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (by
      rw [ptsToBytes_eq_atTid tid]
      exact (ownMtStateAuth_frag_agree ms _).trans
        (BI.pure_mono fun h => ptsToBytes_canWrite_of_mtRel hts hbound h.2.2)) fun hcw => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  let s' := execInstPure inst s
  obtain ⟨hrun', hpc', hrb', hmem', htp', hdit', hos', hexcl', hicache', hfpcr'⟩ :=
    hstep s hva htrun hts_pc hrb_eq hcw
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hmt => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hmt hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    rw [this, hno_excl]
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' s'.exclMon true :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs ∗
             ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_writeBytes_apply (newMon := s'.exclMon) (invOthers := true)
      hts hva hsig hlen hbound hrb' hmem' htp' hdit' hos' hexcl'
      (hicache := fun a => by rw [hicache']; exact Nat.le_refl _) (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve s]; exact h) (hzva := hzva s) (hcache := hcache s) (hcpu := hcpu s))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s')
      (newMon := s'.exclMon) (r := r))
    (entails_of_ac (show _ =
      iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             exclMonAt tid none ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             ownExclMonAuth ms' ∗
             exclMonAt tid none ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨hms'_ms, hrel⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := s'.exclMon) (invOthers := true)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine Entails.trans (BI.sep_mono_left hsi) ?_
  refine Entails.trans (BI.sep_mono_right BI.sep_elim_left) ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans (pure_intro_sep htn .rfl) ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  exact BI.sep_mono_left wokenRegsPoolU_applyThreadSingle

private theorem checkSP_of_cond {s : Arm64.State} {rb : MachineRegs} {rn : Reg}
    (hrb : MachineRegs.ofState s = rb) (hsp : rn = .sp → rb.sp.toNat % 16 = 0) :
    checkRegSPAligned s rn = true := by
  cases rn with
  | sp =>
    have hsp_eq : s.sp = rb.sp := by
      have := congrArg MachineRegs.sp hrb; simpa [MachineRegs.ofState] using this
    exact spAligned_of_mod16 (hsp_eq ▸ hsp rfl)
  | _ => rfl

private theorem ofState_advancePC (s : Arm64.State) :
    MachineRegs.ofState s.advancePC = MachineRegs.ofState s := rfl

private theorem ofState_storeMem (s : Arm64.State) (m : Memory) :
    MachineRegs.ofState (s.storeMem m) = MachineRegs.ofState s := rfl

private theorem writeReg_fpcr (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).fpcr = s.fpcr := by
  cases w <;> cases r <;> rfl

private theorem writeReg64_fpcr (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).fpcr = s.fpcr := by
  cases r <;> rfl

/-! ## 3. Concrete `wpStop` Continuation Wrappers for Memory Instructions -/

public theorem wpStop_ldr64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
      (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
    rw [← ptsToBytes_leBytes64_eq]
    refine wpOneStep_memRead_bytes halign hdec (by simp) (fun _ _ _ => rfl) (by simp [leBytes64]) ?_
    intro s hva hrun hpc hrb hcr hr8
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb
    have hcr8 : s.mem.canRead ea 8 = true := by simpa [leBytes64] using hcr
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr8
    have hr64 : s.mem.read64 ea = v := read64_of_read8_leBytes64 fun i hi => hr8 i (by simpa [leBytes64] using hi)
    have hs'_eq : execInstPure (.ldr .W64 .W64 false rt (.Offset rn off)) s = (s.writeReg .W64 rt v).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkSP_of_cond hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, hs_rn, hea, huntag, MemWidth.bytes, hcr8, AsmCore.Mem.readSized, hr64]
    dsimp only; rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc],
            by rw [ofState_advancePC, MachineRegs.ofState_writeReg, hrb]; rfl,
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64], rfl,
            writeReg_fpcr s .W64 rt v⟩
  refine wpStop_step_run_lc hone
    (R := iprop(regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem wpStop_ldr64_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
      (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
    rw [← ptsToBytes_leBytes64_eq]
    refine wpOneStep_memRead_bytes halign hdec (by simp) (fun _ _ _ => rfl) (by simp [leBytes64]) ?_
    intro s hva hrun hpc hrb hcr hr8
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb
    have hcr8 : s.mem.canRead ea 8 = true := by simpa [leBytes64] using hcr
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr8
    have hr64 : s.mem.read64 ea = v := read64_of_read8_leBytes64 fun i hi => hr8 i (by simpa [leBytes64] using hi)
    have hs'_eq : execInstPure (.ldr .W64 .W64 false rt (.PostIndex rn off)) s =
        ((s.writeReg64 rn (ea + off)).writeReg .W64 rt v).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkSP_of_cond hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, hs_rn, hea, huntag, MemWidth.bytes, hcr8, AsmCore.Mem.readSized, hr64]
    dsimp only; rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc],
            by rw [ofState_advancePC, MachineRegs.ofState_writeReg, MachineRegs.ofState_writeReg64, hrb]; rfl,
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64], rfl,
            (writeReg_fpcr _ .W64 rt v).trans (writeReg64_fpcr s rn (ea + off))⟩
  refine wpStop_step_run_lc hone
    (R := iprop(regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
      wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem wpStop_str64_preIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      ptsTo64 ea (.own 1) old ∗
      (regsOwnAt tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗
        ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
    rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
    refine wpOneStep_memWrite_bytes halign hdec (by simp) (fun _ _ _ => rfl)
      (by simp [leBytes64]) (by simp [leBytes64]) ?_
    intro s hva hrun hpc hrb hcw
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb
    have hs_rt : s.readReg64 rt = rb.readReg64 rt := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rt) hrb
    have hcw8 : s.mem.canWrite ea 8 = true := by simpa [leBytes64] using hcw
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw8
    have hs'_eq : execInstPure (.str .W64 rt (.PreIndex rn off)) s =
        ((s.storeMem (s.mem.write64 ea (rb.readReg64 rt))).writeReg64 rn ea).advancePC := by
      simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
        checkSP_of_cond hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, hs_rn, hea, huntag, MemWidth.bytes, hcw8, hs_rt, AsmCore.Mem.writeSized]
    dsimp only; rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, hrun],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, hpc],
            by rw [ofState_advancePC, MachineRegs.ofState_writeReg64, ofState_storeMem, hrb],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, mem_write64_eq_writeBytes],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem], rfl,
            writeReg64_fpcr _ rn ea⟩
  refine wpStop_step_run_lc hone
    (R := iprop(regsOwnAt tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗
      ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, hPt⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx hPt; mt_exact hK

public theorem wpStop_stp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗
        ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hjoin_old : ptsToBytes (Extra := Extra) ea (.own 1) (leBytes64 old1 ++ leBytes64 old2) =
      iprop(ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) := by
    rw [ptsToBytes_append ea (.own 1) (leBytes64 old1) (leBytes64 old2) (by simp [leBytes64]),
        ptsToBytes_leBytes64_eq, show (leBytes64 old1).length = 8 from rfl, ptsToBytes_leBytes64_eq]
  have hjoin_new : ptsToBytes (Extra := Extra) ea (.own 1)
      (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)) =
      iprop(ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2)) := by
    rw [ptsToBytes_append ea (.own 1) _ _ (by simp [leBytes64]),
        ptsToBytes_leBytes64_eq, show (leBytes64 (rb.readReg64 rt1)).length = 8 from rfl,
        ptsToBytes_leBytes64_eq]
  have hone : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ ptsToBytes ea (.own 1) (leBytes64 old1 ++ leBytes64 old2)) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsToBytes ea (.own 1) (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))) := by
    refine wpOneStep_memWrite_bytes halign hdec (by simp) (fun _ _ _ => rfl)
      (by simp [leBytes64]) (by simp [leBytes64]) ?_
    intro s hva hrun hpc hrb hcw
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb
    have hs_rt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rt1) hrb
    have hs_rt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rt2) hrb
    have hcw16 : s.mem.canWrite ea (8 + 8) = true := by simpa [leBytes64] using hcw
    obtain ⟨hcw1, hcw2⟩ := canWrite_split hcw16
    have huntag1 : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
    have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw2
    have hs'_eq : execInstPure (.stp .W64 rt1 rt2 (.Offset rn off)) s =
        (s.storeMem ((s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2))).advancePC := by
      simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
        checkSP_of_cond hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, hs_rn, hea, huntag1, huntag2, MemWidth.bytes, hcw1, hcw2, hs_rt1, hs_rt2,
        Bool.and_self, AsmCore.Mem.writeSized]
    dsimp only; rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.storeMem, hrun],
            by simp [CpuState.advancePC, CpuState.storeMem, hpc],
            by rw [ofState_advancePC, ofState_storeMem, hrb],
            ?_,
            by simp [CpuState.advancePC, CpuState.storeMem],
            by simp [CpuState.advancePC, CpuState.storeMem],
            by simp [CpuState.advancePC, CpuState.storeMem],
            by simp [CpuState.advancePC, CpuState.storeMem], rfl, rfl⟩
    simp only [CpuState.advancePC, CpuState.storeMem, mem_write64_eq_writeBytes, mem_writeBytes_append,
      show (leBytes64 (rb.readReg64 rt1)).length = 8 from rfl]
  rw [hjoin_old, hjoin_new] at hone
  refine wpStop_step_run_lc hone
    (R := iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗
      ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
      wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hP1, ⟨hP2, hK⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, ⟨hP1, hP2⟩⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx hP1 hP2; mt_exact hK

public theorem wpStop_ldp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
      (regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
        ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hjoin : ptsToBytes (Extra := Extra) ea dq (leBytes64 v1 ++ leBytes64 v2) =
      iprop(ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) := by
    rw [ptsToBytes_append ea dq (leBytes64 v1) (leBytes64 v2) (by simp [leBytes64]),
        ptsToBytes_leBytes64_eq, show (leBytes64 v1).length = 8 from rfl, ptsToBytes_leBytes64_eq]
  have hone : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2)) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2))) := by
    refine wpOneStep_memRead_bytes halign hdec (by simp) (fun _ _ _ => rfl) (by simp [leBytes64]) ?_
    intro s hva hrun hpc hrb hcr hr8
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb
    have hcr16 : s.mem.canRead ea (8 + 8) = true := by simpa [leBytes64] using hcr
    obtain ⟨hcr1, hcr2⟩ := canRead_split hcr16
    have huntag1 : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
    have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr2
    have hr1 : s.mem.read64 ea = v1 := read64_of_read8_leBytes64 fun i hi => by
      have h := hr8 i (by simp [leBytes64]; omega)
      rw [List.getElem_append_left (show i < (leBytes64 v1).length by simp [leBytes64]; exact hi)] at h
      exact h
    have hr2 : s.mem.read64 (ea + 8#64) = v2 := read64_of_read8_leBytes64 fun i hi => by
      have h := hr8 (8 + i) (by simp [leBytes64]; omega)
      rw [show ea + 8#64 + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (8 + i) by bv_omega, h]
      rw [List.getElem_append_right (show (leBytes64 v1).length ≤ 8 + i by simp [leBytes64])]
      congr 1; simp [leBytes64]
    have hs'_eq : execInstPure (.ldp .W64 false rt1 rt2 (.Offset rn off)) s =
        ((s.writeReg64 rt1 v1).writeReg64 rt2 v2).advancePC := by
      simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
        checkSP_of_cond hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, hs_rn, hea, huntag1, huntag2, MemWidth.bytes, hcr1, hcr2, Bool.and_self,
        AsmCore.Mem.readSized, hr1, hr2, CpuState.writeReg]
    dsimp only; rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg64, hrun],
            by simp [CpuState.advancePC, CpuState.writeReg64, hpc],
            by rw [ofState_advancePC, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb],
            by simp [CpuState.advancePC, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg64], rfl,
            (writeReg64_fpcr _ rt2 v2).trans (writeReg64_fpcr s rt1 v1)⟩
  rw [hjoin] at hone
  refine wpStop_step_run_lc hone
    (R := iprop(regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
      ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hP1, ⟨hP2, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hP1, hP2⟩⟩, hK⟩⟩; mt_specialize hK with hR hP1 hP2; mt_exact hK

public theorem wpStop_ldrb_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {b : BitVec 8}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ptsToBytes ea dq [b] ∗
      (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)) -∗
        ptsToBytes ea dq [b] -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ptsToBytes ea dq [b]) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)) ∗
              ptsToBytes ea dq [b])) := by
    refine wpOneStep_memRead_bytes halign hdec (by simp) (fun _ _ _ => rfl) (by simp) ?_
    intro s hva hrun hpc hrb hcr hr8
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb
    have hcr1 : s.mem.canRead ea 1 = true := by simpa using hcr
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
    have hr1 : s.mem.read8 ea = b := by simpa [BitVec.add_zero] using hr8 0 (by simp)
    have hs'_eq : execInstPure (.ldr .W32 .W8 false rt (.PostIndex rn off)) s =
        ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, hs_rn, hea, huntag, MemWidth.bytes, hcr1, AsmCore.Mem.readSized, hr1]
    dsimp only; rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc],
            by rw [ofState_advancePC, MachineRegs.ofState_writeReg, MachineRegs.ofState_writeReg64, hrb],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64], rfl,
            (writeReg_fpcr _ .W32 rt (b.zeroExtend 64)).trans (writeReg64_fpcr s rn (ea + off))⟩
  refine wpStop_step_run_lc hone
    (R := iprop(regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)) -∗
      ptsToBytes ea dq [b] -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem wpStop_strb_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 8}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W8 rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      ptsToBytes ea (.own 1) [old] ∗
      (regsOwnAt tid (rb.writeReg64 rn (ea + off)) -∗ exclMonAt tid none -∗
        ptsToBytes ea (.own 1) [(rb.readReg64 rt).truncate 8] -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ ptsToBytes ea (.own 1) [old]) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn (ea + off)) ∗
              exclMonAt tid none ∗ ptsToBytes ea (.own 1) [(rb.readReg64 rt).truncate 8])) := by
    refine wpOneStep_memWrite_bytes halign hdec (by simp) (fun _ _ _ => rfl)
      rfl (by simp) ?_
    intro s hva hrun hpc hrb hcw
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb
    have hs_rt : s.readReg64 rt = rb.readReg64 rt := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rt) hrb
    have hcw1 : s.mem.canWrite ea 1 = true := by simpa using hcw
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
    have hs'_eq : execInstPure (.str .W8 rt (.PostIndex rn off)) s =
        ((s.storeMem (s.mem.write8 ea ((rb.readReg64 rt).truncate 8))).writeReg64 rn (ea + off)).advancePC := by
      simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, hs_rn, hea, huntag, MemWidth.bytes, hcw1, hs_rt, AsmCore.Mem.writeSized]
    dsimp only; rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, hrun],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, hpc],
            by rw [ofState_advancePC, MachineRegs.ofState_writeReg64, ofState_storeMem, hrb],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, mem_write8_eq_writeBytes],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
            by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem], rfl,
            writeReg64_fpcr _ rn (ea + off)⟩
  refine wpStop_step_run_lc hone
    (R := iprop(regsOwnAt tid (rb.writeReg64 rn (ea + off)) -∗ exclMonAt tid none -∗
      ptsToBytes ea (.own 1) [(rb.readReg64 rt).truncate 8] -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, hPt⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx hPt; mt_exact hK

end CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe
