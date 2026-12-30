/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.SpscRing

import ProofLib.Arm64.Concurrent.Lib.TreiberStack
import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Core.ModelCore
import ProofLib.Core.Pure.Bytes
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified Lock-Free AArch64 Intrusive Vyukov MPSC Queue (`MpscQueue`)

A reusable, zero-TCB (`Role::Proof`), `{Extra}`-polymorphic Iris-ARM64 verification of an
intrusive Vyukov multi-producer single-consumer (MPSC) lock-free queue:

- **Layout (16-byte header at 8-byte-aligned `qAddr` + intrusive 8-byte-aligned nodes)**:
  - `[qAddr + 0]` holds `head : BitVec 64` (owned exclusively by the single consumer via
    `mpscConsumer γ qAddr head`).
  - `[qAddr + 8]` holds `tail : BitVec 64` (shared atomic word inside `mpscQueueInv`).
  - Every node `n` (`n ≠ 0#64`, `n.toNat % 8 = 0`) stores its intrusive `next` pointer at
    `[n + 0]`. Initially a sentinel stub node `stub` satisfies `head = tail = stub` and
    `[stub + 0] = 0#64`.
- **Wait-free multi-producer push (`mpscPushWords`, 5 instructions, zero loops/CAS)**:
  `STR xzr, [x1, #0]`; `ADD x3, x0, #8`; `SWPAL x1, x2, [x3]`; `STLR x1, [x2, #0]`; `RET`.
  Proved in arbitrary `m : WpMode` (both `.tot` and `.div`) for arbitrary (possibly
  non-timeless) payload predicates `P : BitVec 64 → MtIPropFor Extra` with zero later
  credits required.
- **Single-consumer `tryPop` and spinning `pop` (`mpscTryPopWords` / `mpscPopWords`, 6 insns)**:
  `LDR x1, [x0, #0]`; `LDAR x2, [x1, #0]`; `CBZ x2, ...`; `STR x2, [x0, #0]`; `MOV x0, x2`; `RET`.
  On a non-empty pop, advances `mpscConsumer γ qAddr next`, detaches and returns the old
  stub node (`x1 = headNode`, `ptsTo64 headNode (.own 1) next`) for leak-free recycling, and
  transfers payload ownership `P next` (`x0 = next`) to the consumer.
- **Ghost state (`GhostVarUR (BitVec 64)` + `AuthSetUR (BitVec 64 × BitVec 64)`)**:
  - `GhostVarUR (BitVec 64)` couples the consumer's exclusive `head` pointer with the
    front of the logical FIFO chain inside `mpscQueueInv`.
  - `AuthSetUR (BitVec 64 × BitVec 64)` tracks every unlinked `(prev, node)` edge created
    by `SWPAL` until the owning producer executes `STLR node, [prev + 0]`, guaranteeing
    that `prev` remains live inside the queue (cannot be popped past by the consumer while
    `prev.next = 0#64`) and cannot be written by any other producer.
-/

open Iris Iris.BI Iris.Std
open AtomSep.MtIris
open Arm64 Arm64.Process AsmCore

namespace ProofLib.Arm64.Concurrent.Lib

local stepindex Nat

/-! ## 1. Local Helpers & Bitvector Arithmetic -/

section LocalHelpers

variable {Extra : Nat → Iris.GFunctor}

private theorem mtSep_assoc (P Q R : MtIPropFor Extra) :
    iprop((P ∗ Q) ∗ R) = iprop(P ∗ Q ∗ R) :=
  Iris.BI.equiv_iff.2 (Iris.BI.sep_assoc (P := P) (Q := Q) (R := R))

private theorem mtSep_comm (P Q : MtIPropFor Extra) :
    iprop(P ∗ Q) = iprop(Q ∗ P) :=
  Iris.BI.equiv_iff.2 (Iris.BI.sep_comm (P := P) (Q := Q))

private instance : Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc := mtSep_assoc

private instance : Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm := mtSep_comm

private theorem entails_of_ac {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := by
  subst h; exact .rfl

private theorem dup_pers (P : MtIPropFor Extra) [Persistent P] :
    P ⊢ iprop(P ∗ P) :=
  persistent_sep_dup.mp

private theorem persist_extract_pure {P R Q : MtIPropFor Extra} {φ : Prop}
    (hpure : P ⊢ ⌜φ⌝) (h : φ → iprop(P ∗ R) ⊢ Q) :
    iprop(P ∗ R) ⊢ Q := by
  refine (and_intro (sep_elim_left.trans hpure) .rfl).trans ?_
  exact pure_elim_left h

private theorem pure_elim_sep_l {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (and_intro sep_elim_left sep_elim_right).trans (pure_elim_left h)

private theorem pure_intro_sep {φ : Prop} {P Q : MtIPropFor Extra}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  emp_sep.mpr.trans (sep_mono (pure_intro hφ) h)

private theorem lc_elim_later_fupd (E : CoPset) (A : MtIPropFor Extra) :
    iprop((£ 1 : MtIPropFor Extra) ∗ ▷ A) ⊢ |={E, E}=> A := by
  have h : (iprop(emp) : MtIPropFor Extra) ⊢
      iprop((£ 1 : MtIPropFor Extra) -∗ ▷ A -∗ |={E, E}=> A) :=
    Iris.BIFUpdLaterCredits.lc_fupd_elim_later (E := E) (P := A)
  refine (emp_sep.mpr.trans (sep_mono h .rfl)).trans ?_
  exact sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans wand_elim_left)

private theorem wpStop_loeb_at {α : Type}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : α → MtIPropFor Extra}
    (h : ∀ x : α, iprop(▷ (∀ y : α, P y -∗ wpStop prog stop tid E pc) ∗ P x) ⊢
      wpStop prog stop tid E pc) :
    ∀ x : α, P x ⊢ wpStop prog stop tid E pc := by
  have hall : (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(∀ x : α, P x -∗ wpStop prog stop tid E pc) := by
    apply mtU_loeb
    apply forall_intro; intro x
    apply wand_intro
    exact h x
  intro x
  exact emp_sep.mpr.trans ((sep_mono hall .rfl).trans
    ((sep_mono (forall_elim x) .rfl).trans wand_elim_left))

/-- Evaluation of 64-bit LSE atomic swap (`SWP`/`SWPA`/`SWPL`/`SWPAL`). -/
public theorem evalAtomicOp_swp64 (old rs : BitVec 64) :
    evalAtomicOp .SWP .W64 old rs = rs := by
  simp only [evalAtomicOp, MemWidth.bytes, Nat.reduceMul, ge_iff_le, Nat.le_refl, ↓reduceIte,
    BitVec.and_allOnes]

private theorem add8_mod8 {a : BitVec 64} (h : a.toNat % 8 = 0) :
    (a + 8#64).toNat % 8 = 0 := by
  bv_omega

private theorem add4_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    (a + 4#64).toNat % 4 = 0 := by
  bv_omega

private theorem add8_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    (a + 8#64).toNat % 4 = 0 := by
  bv_omega

private theorem add12_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    (a + 12#64).toNat % 4 = 0 := by
  bv_omega

private theorem add16_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    (a + 16#64).toNat % 4 = 0 := by
  bv_omega

private theorem add20_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    (a + 20#64).toNat % 4 = 0 := by
  bv_omega

private theorem preservesCalleeRegs_writeReg64_x0 (rb : AtomSep.MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg64 .x0 v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem preservesCalleeRegs_writeReg64_x1 (rb : AtomSep.MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg64 .x1 v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem preservesCalleeRegs_writeReg64_x2 (rb : AtomSep.MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg64 .x2 v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem preservesCalleeRegs_writeReg64_x3 (rb : AtomSep.MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg64 .x3 v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LocalHelpers

/-! ## 2. 64-Bit Store-Release Step Rule (`wpOneStep_stlr64`) -/

section Stlr64Step

variable {Extra : Nat → Iris.GFunctor}

private theorem leBytes64_len (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem userVaMapped_write64 {m : Memory} {addr v : BitVec 64}
    (hva : AtomSep.UserVaMapped m) : AtomSep.UserVaMapped (m.write64 addr v) := by
  intro a hlt
  exact hva a (by simpa [Mem.write64, Mem.writeBytes] using hlt)

private theorem ptsTo64_canWrite_of_mtRel
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {addr v : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (AtomSep.fragPtsTo addr (.own 1) (leBytes64 v)))) :
    ms.shared.mem.canWrite addr 8 = true := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1
  rw [projectTid_atTid] at hm
  have hm' : AtomSep.MachineRelProp (ms.toThreadSingle ts)
      (AtomSep.fragPtsTo addr (.own 1) (leBytes64 v) • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have huninit := ptsTo_to_uninit_rel (by simp [leBytes64]) hm'
  have hcw := AtomSep.canWrite_of_fragPtsToUninitCore AtomSep.arm64LinuxCpuView huninit
  simpa [leBytes64_len, AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle] using hcw.2

private theorem ownMtStateAuth_ptsTo64_canWrite {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr v : BitVec 64} (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr (.own 1) v) ⊢
      ⌜ms.shared.mem.canWrite addr 8 = true⌝ := by
  rw [ptsTo64_eq_atTid tid]
  refine Entails.trans (ownMtStateAuth_frag_agree ms _) ?_
  exact pure_mono (fun h => ptsTo64_canWrite_of_mtRel hts h.2.2)

private theorem mtStateAuth_update_write64_apply
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    {ea old new : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hva : AtomSep.UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hregs : AtomSep.MachineRegs.ofState s' = AtomSep.MachineRegs.ofState (ms.toThreadSingle ts))
    (hmem : s'.mem = ms.shared.mem.write64 ea new)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hfpcr_eq : s'.fpcr = ts.fpcr)
    (hos : s'.os = (ms.toThreadSingle ts).os)
    (hicache : s'.icache = ms.shared.icache)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl)
    (hmon : newMon = none ∨ newMon = ts.exclMon := by exact Or.inl rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                  ptsTo64 ea (.own 1) new) := by
  rw [ptsTo64_eq_atTid tid ea (.own 1) old, ptsTo64_eq_atTid tid ea (.own 1) new]
  have hva' : AtomSep.UserVaMapped (ms.applyThreadSingle tid ts s' newMon invOthers).shared.mem := by
    simp only [GhostMtState.shared, GhostMtState.applyThreadSingle, MtState.applyThreadSingle, hmem]
    exact userVaMapped_write64 hva
  have hsig' : MtSigStateInv (ms.applyThreadSingle tid ts s' newMon invOthers) :=
    mtSigStateInv_applyThreadSingle hts hsig hos
  let f : MtMachineFrag := atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 old))
  let f' : MtMachineFrag := atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 new))
  have hrel : ∀ f_frame : MtMachineFrag, AtomSep.UserVaMapped ms.shared.mem → MtSigStateInv ms →
      MtMachineRelProp ms (f • f_frame) →
      MtMachineRelProp (ms.applyThreadSingle tid ts s' newMon invOthers) (f' • f_frame) := by
    intro f_frame _ _ hprev
    have hframe : MtMachineRelProp ms f_frame := mtMachineRelProp_mono_right hprev
    have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hprev
    have hm_prev : AtomSep.MachineRelProp (ms.toThreadSingle ts)
        (AtomSep.fragPtsTo ea (.own 1) (leBytes64 old) • projectTid tid f_frame) := by
      have hm := hiff.2.1
      rwa [projectTid_op, projectTid_atTid] at hm
    have hm_uninit : AtomSep.MachineRelProp (ms.toThreadSingle ts)
        (AtomSep.fragPtsToUninit ea (leBytes64 new).length • projectTid tid f_frame) := by
      simpa [leBytes64_len] using ptsTo_to_uninit_rel (by simp [leBytes64]) hm_prev
    have hmem_wb : s'.mem = (ms.toThreadSingle ts).mem.writeBytes ea (leBytes64 new) := by
      simpa [GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle, AtomSep.write64_eq_writeBytes_core] using hmem
    have hm_next_ef : AtomSep.MachineRelProp { s' with exclFails := ts.exclFails }
        (AtomSep.fragPtsTo ea (.own 1) (leBytes64 new) • projectTid tid f_frame) :=
      AtomSep.machineRelPropCore_setMem_writeBytes_uninit AtomSep.arm64LinuxCpuView
        (s := ms.toThreadSingle ts) (s' := { s' with exclFails := ts.exclFails })
        (ea := ea) (newBs := leBytes64 new) (bf := projectTid tid f_frame)
        (by simpa [AtomSep.arm64LinuxCpuView] using hmem_wb)
        (by simpa [AtomSep.arm64LinuxCpuView, AtomSep.MachineRegs.ofState] using hregs)
        (by simpa [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using htpidr)
        (by simpa [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hos)
        (by simp [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle])
        hm_uninit
        (fun a => by simp [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle, hicache])
    have hm_next : AtomSep.MachineRelProp s'
        (AtomSep.fragPtsTo ea (.own 1) (leBytes64 new) • projectTid tid f_frame) := by
      simpa using machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hm_next_ef
    have hmf := (mtMachineRelProp_threadSingle_iff hts f_frame).mp hframe
    refine mtMachineRelProp_applyThreadSingle hts hframe hm_next ?_ ?_
    · change ✓ ((none : Option (Excl (AtomSep.DiscreteVal (Option Bool)))) •
        (f_frame.threads tid).exclMon)
      exact hmf.2.2.2.2.1
    · exact hmf.2.2.2.2.2.1
  exact ownMtStateAuth_frag_update (Extra := Extra) (f := f) (f' := f')
    hva' hsig' hrel
    (by intro _; rw [mtTpidrDiscardOnly_atTid_iff]; simp [TpidrDiscardOnly, AtomSep.fragPtsTo])
    (by intro f_frame hdit_prev
        exact mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hdit_prev))
    (by intro _; rw [mtExclMonUnknownOnly_atTid_iff]
        simp [ExclMonUnknownOnly, AtomSep.fragPtsTo])
    (fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr hfpcr_eq)
    (fun hmov_inv => mtMovprfxInv_applyThreadSingle hts hmov_inv (hmov (mtMovprfxInv_toThreadSingle hmov_inv hts)))
    (fun f_frame _ hhw =>
      mtHwMonRel_conc_preserved_swap (ms := ms)
        (ms' := ms.applyThreadSingle tid ts s' newMon invOthers) (f := f) (f' := f')
        (fun _ => by simp only [f, f', atTid, toThreadCpu]; split <;> rfl)
        (fun _ => by simp only [f, f', atTid, toThreadCpu]; split <;> rfl)
        rfl rfl hzva hcache (exclMonPreservedOrCleared_applyThreadSingle hts hmon) hhw (hcpu := hcpu))

/-- Single-step `.tot` rule for 64-bit store-release (`STLR Xt, [Xn]`). -/
public theorem wpOneStep_stlr64 {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W64 false rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 8 = 0) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
          ptsTo64 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗ exclMonAt tid none)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hts_os : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _)
    fun hagree => ?_
  have hva : AtomSep.UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) =
      some (.ldarStlr .W64 false rn rt) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine persist_extract_pure (sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsTo64_canWrite hts) fun hcw => ?_
  have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
    have := congrArg (fun x => x.readReg64 rn) hrb_eq
    simpa [AtomSep.MachineRegs.readReg64_ofState] using this
  have hs_rt : (ms.toThreadSingle ts).readReg64 rt = rb.readReg64 rt := by
    have := congrArg (fun x => x.readReg64 rt) hrb_eq
    simpa [AtomSep.MachineRegs.readReg64_ofState] using this
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure (.ldarStlr .W64 false rn rt) s
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by omega) (by omega) hcw
  have hs'_eq : s' = (s.storeMem (s.mem.write64 ea (rb.readReg64 rt))).advancePC := by
    simp only [s', Arm64.execInstPure, checkRegSPAligned_of_ne_sp hrn, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, show s.readReg64 rn = rb.readReg64 rn from hs_rn, hea,
      huntag, isAligned_w64_of_mod8 hea_align, MemWidth.bytes, show s.mem = ms.shared.mem from rfl,
      hcw, show s.readReg64 rt = rb.readReg64 rt from hs_rt, AsmCore.Mem.writeSized]
  have hpc' : s'.pc = pc + 4#64 := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle, hts_pc]
  have hrun' : s'.status = .Running := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle, htrun]
  have hregs' : AtomSep.MachineRegs.ofState s' = AtomSep.MachineRegs.ofState (ms.toThreadSingle ts) := by
    rw [hs'_eq]; rfl
  have hmem' : s'.mem = ms.shared.mem.write64 ea (rb.readReg64 rt) := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, GhostMtState.shared, MtState.toThreadSingle]
  have htpidr' : s'.tpidrEl0 = ts.tpidrEl0 := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle]
  have hdit' : s'.dit = ts.dit := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle]
  have hfpcr' : s'.fpcr = ts.fpcr := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle]
  have hos' : s'.os = s.os := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s]
  have hicache' : s'.icache = ms.shared.icache := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, GhostMtState.shared, MtState.toThreadSingle]
  have hexcl' : s'.exclFails.length ≤ ts.exclFails.length := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle]
  have hmon' : s'.exclMon = none := by
    rw [hs'_eq]; rfl
  have hdet_exec : (Arm64.execInst (.ldarStlr .W64 false rn rt) s).Rel s' := by
    unfold Arm64.execInst
    rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts (.ldarStlr .W64 false rn rt),
    MtStep.exec hge hts_os htrun hts_fw hfetch (by simp) hdet_exec⟩ ?_
  apply forall_intro; intro ms'_raw
  apply wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms' : ms'_raw = ms.ms.applyThreadSingle os ts s' none true := by
    have := mtStep_exec_inv hts_os hts_fw hfetch (by simp) hstep hmov
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    simpa [execThreadPure, applyThreadExec, instrMayWriteMem, s, s', hmon', GhostMtState.toThreadSingle] using this
  subst hms'
  let ms1 := ms.applyThreadSingle tid ts s' none true
  have hms1_ms : ms1.ms = ms.ms.applyThreadSingle os ts s' none true :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms1 tid := ghostMtStepRel_applyThreadSingle ms tid ts s' none true
  have htn : threadNextU ms1 tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnot_gt : ¬ ms1.nextTid > ms.nextTid := by
    simp [ms1, GhostMtState.nextTid, GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old ∗
             ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans sep_exists_right.mp (exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_write64_apply (newMon := none) (invOthers := true)
      hts hva hsig hregs' hmem' htpidr' hdit' hfpcr' hos' hicache' hexcl'
      (by intro h; rw [hs'_eq]; exact h)
      (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; rfl)
      (hcpu := by rw [hs'_eq]; rfl))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old) ∗
            (ownTraceChanAuth tr rem ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s')
      (newMon := none) (r := r))
    (entails_of_ac (show _ =
      iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
            (ownMtStateAuth ms1 ∗
             ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗ ownTraceChanAuth tr rem ∗ regsOwnAt tid rb ∗
             erasedTrace ∗ codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' none true)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms1 ∗
             exclMonAt tid none ∗
             ownMtStateAuth ms1 ∗
             ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗ regsOwnAt tid rb ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' none true)) rem') ∗
            (ownMtStateAuth ms1 ∗
             regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗
             ownExclMonAuth ms1 ∗
             exclMonAt tid none ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans sep_exists_right.mp (exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (exists_intro ms1)
  simp only [hnot_gt, ↓reduceIte]
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := none) (invOthers := true)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' none true))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms1 ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' none true)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms1) ∗
            (regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗ exclMonAt tid none) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine Entails.trans (sep_mono_left hsi) ?_
  refine Entails.trans (sep_mono_right sep_elim_left) ?_
  refine pure_intro_sep ⟨hms1_ms, hrel⟩ ?_
  refine sep_mono_right ?_
  refine Entails.trans (pure_intro_sep htn .rfl) ?_
  refine Entails.trans sep_emp.mpr ?_
  refine sep_mono_right ?_
  refine Entails.trans sep_emp.mpr ?_
  exact sep_mono_left wokenRegsPoolU_applyThreadSingle

end Stlr64Step

/-! ## 3. Vyukov MPSC Chain Model & Spatial Predicates -/

/-- Ghost-name handle for an intrusive Vyukov MPSC queue:
    - `head` (`GhostVarUR (BitVec 64)`) couples the consumer's exclusive `head` pointer with
      the front of the logical chain in `mpscQueueInv`.
    - `links` (`AuthSetUR (BitVec 64 × BitVec 64)`) tracks pending unlinked `(prev, node)`
      edges between a producer's `SWPAL` and its completing `STLR`. -/
@[ext] public structure MpscHandle where
  head  : GName
  links : GName
  deriving DecidableEq, Repr

/-- Node validity predicate: nonzero and 8-byte aligned (required for `LDAR`/`STLR` and
    non-null `CBZ` termination checks). -/
@[expose] public def mpscNodeValid (a : BitVec 64) : Prop :=
  a ≠ 0#64 ∧ a.toNat % 8 = 0

/-- Tail node of the logical chain starting at `head` with successor entries `entries`. -/
@[expose] public def mpscChainLast : BitVec 64 → List (BitVec 64 × Bool) → BitVec 64
  | cur, [] => cur
  | _, (nxt, _) :: rest => mpscChainLast nxt rest

/-- Ordered list of all node addresses in the logical chain (always non-empty). -/
@[expose] public def mpscChainNodes (head : BitVec 64) (entries : List (BitVec 64 × Bool)) :
    List (BitVec 64) :=
  head :: entries.map Prod.fst

/-- Pure structural well-formedness of the Vyukov chain: all node addresses in the chain
    are pairwise distinct, nonzero, and 8-byte aligned. -/
@[expose] public def mpscChainWf (head : BitVec 64) (entries : List (BitVec 64 × Bool)) : Prop :=
  (mpscChainNodes head entries).Nodup ∧ ∀ x ∈ mpscChainNodes head entries, mpscNodeValid x

/-- Set of pending (unlinked) `(prev, nxt)` edges in the chain whose `STLR` has not yet
    executed. -/
@[expose] public def mpscPendingLinks :
    BitVec 64 → List (BitVec 64 × Bool) → (BitVec 64 × BitVec 64 → Prop)
  | _, [] => fun _ => False
  | cur, (nxt, false) :: rest => fun p => p = (cur, nxt) ∨ mpscPendingLinks nxt rest p
  | _, (nxt, true) :: rest => mpscPendingLinks nxt rest

/-- Timeless spatial ownership of all intrusive link words `[n + 0]` along the chain.
    Kept separate from `mpscPayloads` so producers can open `▷ mpscQueueInv` and update
    link words without needing `Timeless P` or later credits `£ 1`. -/
public def mpscLinks {Extra : Nat → Iris.GFunctor} :
    BitVec 64 → List (BitVec 64 × Bool) → MtIPropFor Extra
  | cur, [] => ptsTo64 (Extra := Extra) cur (.own 1) 0#64
  | cur, (nxt, false) :: rest =>
      iprop(ptsTo64 (Extra := Extra) cur (.own 1) 0#64 ∗ mpscLinks nxt rest)
  | cur, (nxt, true) :: rest =>
      iprop(ptsTo64 (Extra := Extra) cur (.own 1) nxt ∗ mpscLinks nxt rest)

/-- Ownership of published (possibly non-timeless) node payloads along the chain. -/
public def mpscPayloads {Extra : Nat → Iris.GFunctor}
    (P : BitVec 64 → MtIPropFor Extra) : List (BitVec 64 × Bool) → MtIPropFor Extra
  | [] => iprop(emp)
  | (_, false) :: rest => mpscPayloads P rest
  | (nxt, true) :: rest => iprop(P nxt ∗ mpscPayloads P rest)

public instance instTimelessMpscLinks {Extra : Nat → Iris.GFunctor}
    (head : BitVec 64) (entries : List (BitVec 64 × Bool)) :
    Timeless (mpscLinks (Extra := Extra) head entries) := by
  induction entries generalizing head with
  | nil => unfold mpscLinks; infer_instance
  | cons hd rest ih =>
    rcases hd with ⟨nxt, b⟩
    cases b <;> (unfold mpscLinks; have := ih nxt; infer_instance)

section ChainLemmas

variable {Extra : Nat → Iris.GFunctor}

private theorem mpscChainLast_mem_nodes (head : BitVec 64) (entries : List (BitVec 64 × Bool)) :
    mpscChainLast head entries ∈ mpscChainNodes head entries := by
  induction entries generalizing head with
  | nil => simp [mpscChainLast, mpscChainNodes]
  | cons hd rest ih =>
    rcases hd with ⟨nxt, _⟩
    simp only [mpscChainLast, mpscChainNodes, List.map_cons, List.mem_cons]
    have hmem := ih nxt
    simp only [mpscChainNodes, List.mem_cons] at hmem
    exact Or.inr hmem

private theorem mpscChainLast_append_singleton (head : BitVec 64)
    (entries : List (BitVec 64 × Bool)) (n : BitVec 64) (b : Bool) :
    mpscChainLast head (entries ++ [(n, b)]) = n := by
  induction entries generalizing head with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨nxt, _⟩
    exact ih nxt

private theorem mpscChainNodes_append_singleton (head : BitVec 64)
    (entries : List (BitVec 64 × Bool)) (n : BitVec 64) (b : Bool) :
    mpscChainNodes head (entries ++ [(n, b)]) = mpscChainNodes head entries ++ [n] := by
  simp [mpscChainNodes]

private theorem mpscChainWf_append_singleton {head : BitVec 64}
    {entries : List (BitVec 64 × Bool)} {n : BitVec 64} {b : Bool}
    (hwf : mpscChainWf head entries) (hnot : n ∉ mpscChainNodes head entries)
    (hval : mpscNodeValid n) :
    mpscChainWf head (entries ++ [(n, b)]) := by
  refine ⟨?_, ?_⟩
  · rw [mpscChainNodes_append_singleton]
    exact List.nodup_append.mpr ⟨hwf.1, by simp, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy; intro h; subst h; exact hnot hx⟩
  · intro x hx
    rw [mpscChainNodes_append_singleton, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hwf.2 x hx
    · exact hval

private theorem mpscChainWf_tail {head nxt : BitVec 64} {linked : Bool}
    {rest : List (BitVec 64 × Bool)}
    (hwf : mpscChainWf head ((nxt, linked) :: rest)) :
    mpscChainWf nxt rest ∧ mpscNodeValid nxt := by
  have hwf_tail : mpscChainWf nxt rest := by
    refine ⟨?_, ?_⟩
    · have hnd := hwf.1
      simp only [mpscChainNodes, List.map_cons, List.nodup_cons] at hnd
      exact List.nodup_cons.mpr hnd.2
    · intro x hx
      refine hwf.2 x ?_
      simp only [mpscChainNodes, List.map_cons, List.mem_cons] at hx ⊢
      exact Or.inr hx
  have hval : mpscNodeValid nxt := hwf.2 nxt (by simp [mpscChainNodes])
  exact ⟨hwf_tail, hval⟩

private theorem mpscPendingLinks_snd_mem (head : BitVec 64) (entries : List (BitVec 64 × Bool))
    {a b : BitVec 64} (hp : mpscPendingLinks head entries (a, b)) :
    b ∈ entries.map Prod.fst := by
  induction entries generalizing head with
  | nil => exact False.elim hp
  | cons hd rest ih =>
    rcases hd with ⟨nxt, linked⟩
    cases linked with
    | false =>
      rcases hp with heq | hrest
      · injection heq with _ hb
        simp [hb]
      · exact List.mem_cons_of_mem _ (ih nxt hrest)
    | true =>
      exact List.mem_cons_of_mem _ (ih nxt hp)

private theorem mpscPendingLinks_append_false (head : BitVec 64)
    (entries : List (BitVec 64 × Bool)) (n : BitVec 64) (p : BitVec 64 × BitVec 64) :
    mpscPendingLinks head (entries ++ [(n, false)]) p ↔
      mpscPendingLinks head entries p ∨ p = (mpscChainLast head entries, n) := by
  induction entries generalizing head with
  | nil => simp [mpscPendingLinks, mpscChainLast]
  | cons hd rest ih =>
    rcases hd with ⟨nxt, linked⟩
    cases linked with
    | false =>
      simp only [List.cons_append, mpscPendingLinks, mpscChainLast, ih nxt, or_assoc]
    | true => simp only [List.cons_append, mpscPendingLinks, mpscChainLast, ih nxt]

private theorem mpscLinks_extract_ptsTo (head : BitVec 64) (entries : List (BitVec 64 × Bool))
    {x : BitVec 64} (hx : x ∈ mpscChainNodes head entries) :
    mpscLinks (Extra := Extra) head entries ⊢
      iprop(∃ v : BitVec 64, ptsTo64 x (.own 1) v ∗ True) := by
  induction entries generalizing head with
  | nil =>
    simp only [mpscChainNodes, List.map_nil, List.mem_singleton] at hx
    subst hx
    refine Entails.trans ?_ (exists_intro 0#64)
    exact sep_emp.mpr.trans (sep_mono .rfl true_intro)
  | cons hd rest ih =>
    rcases hd with ⟨nxt, linked⟩
    simp only [mpscChainNodes, List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · cases linked with
      | false =>
        unfold mpscLinks
        refine Entails.trans ?_ (exists_intro 0#64)
        exact sep_mono .rfl true_intro
      | true =>
        unfold mpscLinks
        refine Entails.trans ?_ (exists_intro nxt)
        exact sep_mono .rfl true_intro
    · have hih := ih nxt (by simpa [mpscChainNodes] using hrest)
      cases linked with
      | false => unfold mpscLinks; exact sep_elim_right.trans hih
      | true => unfold mpscLinks; exact sep_elim_right.trans hih

private theorem mpscLinks_not_mem (head : BitVec 64) (entries : List (BitVec 64 × Bool))
    (n v : BitVec 64) :
    iprop(mpscLinks (Extra := Extra) head entries ∗ ptsTo64 n (.own 1) v) ⊢
      ⌜n ∉ mpscChainNodes head entries⌝ := by
  by_cases hmem : n ∈ mpscChainNodes head entries
  · refine (sep_mono (mpscLinks_extract_ptsTo head entries hmem) .rfl).trans ?_
    refine sep_exists_right.mp.trans (exists_elim fun w => ?_)
    refine (entails_of_ac (show _ = iprop((ptsTo64 (Extra := Extra) n (.own 1) w ∗
      ptsTo64 n (.own 1) v) ∗ True) by ac_rfl)).trans ?_
    refine (sep_mono (ptsTo64_exclusive n (.own 1) w v) .rfl).trans ?_
    exact sep_elim_left.trans (pure_mono False.elim)
  · exact pure_intro hmem

private theorem mpscLinks_append_false (head : BitVec 64) (entries : List (BitVec 64 × Bool))
    (n : BitVec 64) :
    iprop(mpscLinks (Extra := Extra) head entries ∗ ptsTo64 n (.own 1) 0#64) ⊣⊢
      mpscLinks head (entries ++ [(n, false)]) := by
  induction entries generalizing head with
  | nil => exact .rfl
  | cons hd rest ih =>
    rcases hd with ⟨nxt, linked⟩
    cases linked with
    | false =>
      simp only [List.cons_append, mpscLinks]
      exact sep_assoc.trans (sep_congr .rfl (ih nxt))
    | true =>
      simp only [List.cons_append, mpscLinks]
      exact sep_assoc.trans (sep_congr .rfl (ih nxt))

private theorem mpscPayloads_append_false (P : BitVec 64 → MtIPropFor Extra)
    (entries : List (BitVec 64 × Bool)) (n : BitVec 64) :
    mpscPayloads P (entries ++ [(n, false)]) ⊣⊢ mpscPayloads P entries := by
  induction entries with
  | nil => exact .rfl
  | cons hd rest ih =>
    rcases hd with ⟨nxt, linked⟩
    cases linked with
    | false => exact ih
    | true => exact sep_congr .rfl ih

private theorem mpsc_link_pending (P : BitVec 64 → MtIPropFor Extra)
    (head : BitVec 64) (entries : List (BitVec 64 × Bool))
    {prev n : BitVec 64}
    (hwf : mpscChainWf head entries)
    (hp : mpscPendingLinks head entries (prev, n)) :
    ∃ entries' : List (BitVec 64 × Bool),
      mpscChainNodes head entries' = mpscChainNodes head entries ∧
      mpscChainLast head entries' = mpscChainLast head entries ∧
      (∀ p, mpscPendingLinks head entries' p ↔
        mpscPendingLinks head entries p ∧ p ≠ (prev, n)) ∧
      (mpscLinks (Extra := Extra) head entries ⊢
        iprop(ptsTo64 prev (.own 1) 0#64 ∗
          (ptsTo64 prev (.own 1) n -∗ mpscLinks head entries'))) ∧
      (iprop(P n ∗ mpscPayloads P entries) ⊢ mpscPayloads P entries') := by
  induction entries generalizing head with
  | nil => exact False.elim hp
  | cons hd rest ih =>
    rcases hd with ⟨nxt, linked⟩
    have hwf_tail := (mpscChainWf_tail hwf).1
    have hnxt_not_rest : nxt ∉ rest.map Prod.fst := by
      have hnd := hwf.1
      simp only [mpscChainNodes, List.map_cons, List.nodup_cons] at hnd
      exact hnd.2.1
    cases linked with
    | false =>
      rcases hp with heq | hrest
      · rcases heq with ⟨rfl, rfl⟩
        refine ⟨(n, true) :: rest, rfl, rfl, ?_, ?_, .rfl⟩
        · intro p
          simp only [mpscPendingLinks]
          constructor
          · intro hp'
            refine ⟨Or.inr hp', ?_⟩
            rintro rfl
            exact hnxt_not_rest (mpscPendingLinks_snd_mem n rest hp')
          · rintro ⟨rfl | hp', hne⟩
            · exact False.elim (hne rfl)
            · exact hp'
        · simp only [mpscLinks]
          exact sep_mono .rfl (wand_intro sep_comm.mp)
      · obtain ⟨rest', hnodes, hlast, hpend, hlinks, hpay⟩ := ih nxt hwf_tail hrest
        have hn_ne_nxt : n ≠ nxt := by
          intro heq; rw [heq] at hrest
          exact hnxt_not_rest (mpscPendingLinks_snd_mem nxt rest hrest)
        refine ⟨(nxt, false) :: rest', ?_, ?_, ?_, ?_, ?_⟩
        · simp only [mpscChainNodes, List.map_cons] at hnodes ⊢
          injection hnodes with _ hmap
          rw [hmap]
        · exact hlast
        · intro p
          simp only [mpscPendingLinks, hpend]
          constructor
          · rintro (rfl | ⟨hp', hne⟩)
            · refine ⟨Or.inl rfl, ?_⟩
              intro heq; injection heq with _ hnxt_eq
              exact hn_ne_nxt hnxt_eq.symm
            · exact ⟨Or.inr hp', hne⟩
          · rintro ⟨rfl | hp', hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hp', hne⟩
        · simp only [mpscLinks]
          refine (sep_mono .rfl hlinks).trans ?_
          refine (entails_of_ac (show _ = iprop(ptsTo64 (Extra := Extra) prev (.own 1) 0#64 ∗
            (ptsTo64 head (.own 1) 0#64 ∗
              (ptsTo64 prev (.own 1) n -∗ mpscLinks nxt rest'))) by ac_rfl)).trans ?_
          refine sep_mono .rfl (wand_intro ?_)
          refine (entails_of_ac (show _ = iprop(ptsTo64 (Extra := Extra) head (.own 1) 0#64 ∗
            ((ptsTo64 prev (.own 1) n -∗ mpscLinks nxt rest') ∗
              ptsTo64 prev (.own 1) n)) by ac_rfl)).trans ?_
          exact sep_mono .rfl wand_elim_left
        · exact hpay
    | true =>
      obtain ⟨rest', hnodes, hlast, hpend, hlinks, hpay⟩ := ih nxt hwf_tail hp
      refine ⟨(nxt, true) :: rest', ?_, ?_, hpend, ?_, ?_⟩
      · simp only [mpscChainNodes, List.map_cons] at hnodes ⊢
        injection hnodes with _ hmap
        rw [hmap]
      · exact hlast
      · simp only [mpscLinks]
        refine (sep_mono .rfl hlinks).trans ?_
        refine (entails_of_ac (show _ = iprop(ptsTo64 (Extra := Extra) prev (.own 1) 0#64 ∗
          (ptsTo64 head (.own 1) nxt ∗
            (ptsTo64 prev (.own 1) n -∗ mpscLinks nxt rest'))) by ac_rfl)).trans ?_
        refine sep_mono .rfl (wand_intro ?_)
        refine (entails_of_ac (show _ = iprop(ptsTo64 (Extra := Extra) head (.own 1) nxt ∗
          ((ptsTo64 prev (.own 1) n -∗ mpscLinks nxt rest') ∗
            ptsTo64 prev (.own 1) n)) by ac_rfl)).trans ?_
        exact sep_mono .rfl wand_elim_left
      · simp only [mpscPayloads]
        refine (entails_of_ac (show _ = iprop(P nxt ∗ (P n ∗ mpscPayloads P rest)) by ac_rfl)).trans ?_
        exact sep_mono .rfl hpay

end ChainLemmas

/-! ## 4. MPSC Queue Invariant, Consumer Handle, & Allocation -/

section QueueState

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR (BitVec 64))]
variable [InConstG Extra (AuthSetUR (BitVec 64 × BitVec 64))]

/-- Shared invariant of the intrusive Vyukov MPSC queue at `qAddr` transferring arbitrary
    (possibly non-timeless) node payloads `P : BitVec 64 → MtIPropFor Extra`. -/
public def mpscQueueInv (γ : MpscHandle) (qAddr : BitVec 64)
    (P : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ (head : BitVec 64) (entries : List (BitVec 64 × Bool)),
    ⌜mpscChainWf head entries⌝ ∗
    ghostHalf (Extra := Extra) γ.head head ∗
    setAuth (Extra := Extra) γ.links (mpscPendingLinks head entries) ∗
    ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head entries) ∗
    mpscLinks head entries ∗
    mpscPayloads P entries)

/-- Persistent handle witnessing a valid Vyukov MPSC queue at 8-byte-aligned `qAddr` in
    invariant namespace `N`, bundling `mtCpuLse` (`FEAT_LSE`) for LSE `SWPAL` pushes. -/
public def isMpscQueue (N : AtomSep.MtIris.Namespace) (γ : MpscHandle) (qAddr : BitVec 64)
    (P : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜qAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗ inv N.mask (mpscQueueInv γ qAddr P))

/-- Exclusive single-consumer capability owning the header's `head` word `[qAddr + 0]` and
    the consumer half of the logical head ghost variable. -/
public def mpscConsumer (γ : MpscHandle) (qAddr headNode : BitVec 64) : MtIPropFor Extra :=
  iprop(⌜mpscNodeValid headNode⌝ ∗
    ghostHalf (Extra := Extra) γ.head headNode ∗
    ptsTo64 qAddr (.own 1) headNode)

public instance instPersistentIsMpscQueue (N : AtomSep.MtIris.Namespace) (γ : MpscHandle) (qAddr : BitVec 64)
    (P : BitVec 64 → MtIPropFor Extra) :
    Persistent (isMpscQueue (Extra := Extra) N γ qAddr P) := by
  unfold isMpscQueue; infer_instance

public instance instTimelessMpscConsumer (γ : MpscHandle) (qAddr headNode : BitVec 64) :
    Timeless (mpscConsumer (Extra := Extra) γ qAddr headNode) := by
  unfold mpscConsumer; infer_instance

omit [InConstG Extra (AuthSetUR (BitVec 64 × BitVec 64))] in
/-- Extract node validity (`headNode ≠ 0#64 ∧ headNode.toNat % 8 = 0`) from `mpscConsumer`. -/
public theorem mpscConsumer_valid (γ : MpscHandle) (qAddr headNode : BitVec 64) :
    mpscConsumer (Extra := Extra) γ qAddr headNode ⊢ ⌜mpscNodeValid headNode⌝ := by
  unfold mpscConsumer
  exact sep_elim_left

omit [InConstG Extra (AuthSetUR (BitVec 64 × BitVec 64))] in
/-- Single-consumer exclusivity: two `mpscConsumer` tokens for the same queue cannot coexist. -/
public theorem mpscConsumer_exclusive (γ : MpscHandle) (qAddr h1 h2 : BitVec 64) :
    iprop(mpscConsumer (Extra := Extra) γ qAddr h1 ∗ mpscConsumer γ qAddr h2) ⊢ ⌜False⌝ := by
  unfold mpscConsumer
  refine (entails_of_ac (show _ = iprop((ptsTo64 (Extra := Extra) qAddr (.own 1) h1 ∗
    ptsTo64 qAddr (.own 1) h2) ∗
    (⌜mpscNodeValid h1⌝ ∗ ghostHalf γ.head h1 ∗ ⌜mpscNodeValid h2⌝ ∗ ghostHalf γ.head h2)) by ac_rfl)).trans ?_
  exact (sep_mono (ptsTo64_exclusive qAddr (.own 1) h1 h2) .rfl).trans sep_elim_left

/-- Allocate a fresh intrusive Vyukov MPSC queue at 8-byte-aligned `qAddr` initialized with
    sentinel stub node `stub` (`[qAddr + 0] = stub`, `[qAddr + 8] = stub`, `[stub + 0] = 0`).
    Supports arbitrary (possibly non-timeless) payload predicate `P`. -/
public theorem mpscQueue_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset)
    {qAddr stub : BitVec 64} (P : BitVec 64 → MtIPropFor Extra)
    (halign_q : qAddr.toNat % 8 = 0)
    (hstub_nz : stub ≠ 0#64)
    (halign_stub : stub.toNat % 8 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗
          ptsTo64 qAddr (.own 1) stub ∗
          ptsTo64 (qAddr + 8#64) (.own 1) stub ∗
          ptsTo64 stub (.own 1) 0#64) ⊢
      |={E, E}=> iprop(∃ γ : MpscHandle,
        isMpscQueue N γ qAddr P ∗ mpscConsumer γ qAddr stub) := by
  have hstub_val : mpscNodeValid stub := ⟨hstub_nz, halign_stub⟩
  have hwf0 : mpscChainWf stub [] := by
    refine ⟨?_, ?_⟩
    · simp [mpscChainNodes]
    · intro x hx
      simp only [mpscChainNodes, List.map_nil, List.mem_singleton] at hx
      subst hx; exact hstub_val
  refine fupd_step (ghostHalf_alloc_fupd (Extra := Extra) E stub)
    (emp_sep.mpr) ?_
  refine sep_exists_right.mp.trans (exists_elim fun γh => ?_)
  refine fupd_step
    ((setAuth_alloc (Extra := Extra) (α := BitVec 64 × BitVec 64) (fun _ => False)).trans
      (bupd_fupd (E := E)))
    (emp_sep.mpr) ?_
  refine sep_exists_right.mp.trans (exists_elim fun γl => ?_)
  let γ : MpscHandle := ⟨γh, γl⟩
  have hinv_init : iprop(ghostHalf (Extra := Extra) γ.head stub ∗
      setAuth γ.links (mpscPendingLinks stub []) ∗
      ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast stub []) ∗
      mpscLinks stub [] ∗ mpscPayloads P []) ⊢ mpscQueueInv γ qAddr P := by
    unfold mpscQueueInv
    refine Entails.trans ?_ (exists_intro stub)
    refine Entails.trans ?_ (exists_intro [])
    exact pure_intro_sep hwf0 .rfl
  refine fupd_step (inv_alloc_ns N E (mpscQueueInv γ qAddr P))
    (by
      refine (entails_of_ac (show _ = iprop(
        (ghostHalf (Extra := Extra) γ.head stub ∗
         setAuth γ.links (mpscPendingLinks stub []) ∗
         ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast stub []) ∗
         mpscLinks stub [] ∗ mpscPayloads P []) ∗
        (mtCpuLse ∗ ghostHalf γ.head stub ∗ ptsTo64 qAddr (.own 1) stub)) by
        simp only [mpscPendingLinks, mpscChainLast, mpscLinks, mpscPayloads, γ,
          Iris.BI.equiv_iff.2 Iris.BI.sep_emp]
        ac_rfl)).trans ?_
      exact sep_mono (hinv_init.trans later_intro) .rfl) ?_
  refine Entails.trans ?_ Iris.fupd_intro
  refine Entails.trans ?_ (exists_intro γ)
  unfold isMpscQueue mpscConsumer
  refine Entails.trans (pure_intro_sep halign_q .rfl) ?_
  refine Entails.trans (pure_intro_sep hstub_val .rfl) ?_
  exact entails_of_ac (by ac_rfl)

end QueueState

/-! ## 5. Verified AArch64 Machine Code -/

/-- Wait-free multi-producer push (`x0 = qAddr`, `x1 = nodeAddr`): 5 instructions, 0 loops.
    ```asm
    +0x00: STR   xzr, [x1, #0]    ; node.next := 0
    +0x04: ADD   x3, x0, #8       ; x3 := &q.tail
    +0x08: SWPAL x1, x2, [x3]     ; x2 := swap(&q.tail, node)
    +0x0c: STLR  x1, [x2, #0]     ; prev.next := node (release)
    +0x10: RET
    ``` -/
@[expose] public def mpscPushWords : List (BitVec 32) :=
  [ 0xf900003f#32  -- STR xzr, [x1, #0]
  , 0x91002003#32  -- ADD x3, x0, #8
  , 0xf8e18062#32  -- SWPAL x1, x2, [x3]
  , 0xc89ffc41#32  -- STLR x1, [x2, #0]
  , 0xd65f03c0#32  -- RET
  ]

/-- Non-blocking single-consumer `tryPop` (`x0 = qAddr`): 6 instructions.
    Returns `x0 = 0#64` if empty/pending, or `x0 = next ≠ 0#64` and `x1 = oldHead` on pop.
    ```asm
    +0x00: LDR  x1, [x0, #0]      ; x1 := q.head (old stub)
    +0x04: LDAR x2, [x1, #0]      ; x2 := oldHead.next (acquire)
    +0x08: CBZ  x2, +8 (+0x10)    ; if next == 0, return 0
    +0x0c: STR  x2, [x0, #0]      ; q.head := next
    +0x10: MOV  x0, x2            ; x0 := next (0 on empty)
    +0x14: RET
    ``` -/
@[expose] public def mpscTryPopWords : List (BitVec 32) :=
  [ 0xf9400001#32  -- LDR x1, [x0, #0]
  , 0xc8dffc22#32  -- LDAR x2, [x1, #0]
  , 0xb4000042#32  -- CBZ x2, +8 (+0x10)
  , 0xf9000002#32  -- STR x2, [x0, #0]
  , 0xaa0203e0#32  -- MOV x0, x2 (ORR x0, xzr, x2)
  , 0xd65f03c0#32  -- RET
  ]

/-- Spinning single-consumer `pop` (`x0 = qAddr`): 6 instructions.
    Spins on `LDAR x2, [x1, #0]; CBZ x2, -4` until a linked successor arrives, then advances
    `q.head := next` and returns `x0 = next ≠ 0#64`, `x1 = oldHead`.
    ```asm
    +0x00: LDR  x1, [x0, #0]      ; x1 := q.head (old stub)
    +0x04: LDAR x2, [x1, #0]      ; x2 := oldHead.next (acquire, spin target)
    +0x08: CBZ  x2, -4 (+0x04)    ; if next == 0, retry LDAR
    +0x0c: STR  x2, [x0, #0]      ; q.head := next
    +0x10: MOV  x0, x2            ; x0 := next
    +0x14: RET
    ``` -/
@[expose] public def mpscPopWords : List (BitVec 32) :=
  [ 0xf9400001#32  -- LDR x1, [x0, #0]
  , 0xc8dffc22#32  -- LDAR x2, [x1, #0]
  , 0xb4ffffe2#32  -- CBZ x2, -4 (+0x04)
  , 0xf9000002#32  -- STR x2, [x0, #0]
  , 0xaa0203e0#32  -- MOV x0, x2 (ORR x0, xzr, x2)
  , 0xd65f03c0#32  -- RET
  ]

/-! ## 6. Verified Operations (`push`, `tryPop`, `pop`) -/

section Operations

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR (BitVec 64))]
variable [InConstG Extra (AuthSetUR (BitVec 64 × BitVec 64))]

private theorem open_later_mpscInv_step
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {γ : MpscHandle} {qAddr : BitVec 64} {P : BitVec 64 → MtIPropFor Extra}
    {R : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hbody : ∀ (head : BitVec 64) (entries : List (BitVec 64 × Bool)),
      mpscChainWf head entries →
      iprop(ghostHalf (Extra := Extra) γ.head head ∗
            setAuth γ.links (mpscPendingLinks head entries) ∗
            ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head entries) ∗
            mpscLinks head entries ∗
            ▷ mpscPayloads P entries ∗ R) ⊢
        wpOneStepModeStop m prog stop W tid E pc Post) :
    iprop(▷ mpscQueueInv (Extra := Extra) γ qAddr P ∗ R) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post := by
  unfold mpscQueueInv
  refine (sep_mono (later_exists (PROP := MtIPropFor Extra) (α := BitVec 64)).mpr .rfl).trans ?_
  refine sep_exists_right.mp.trans (exists_elim fun head => ?_)
  refine (sep_mono (later_exists (PROP := MtIPropFor Extra) (α := List (BitVec 64 × Bool))).mpr .rfl).trans ?_
  refine sep_exists_right.mp.trans (exists_elim fun entries => ?_)
  refine (sep_mono (later_sep.mp.trans (sep_mono .rfl (later_sep.mp.trans (sep_mono .rfl
    (later_sep.mp.trans (sep_mono .rfl (later_sep.mp.trans (sep_mono .rfl later_sep.mp)))))))) .rfl).trans ?_
  refine wpOneStepModeStop_timeless_step (A := iprop(⌜mpscChainWf head entries⌝ ∗
      ghostHalf (Extra := Extra) γ.head head ∗
      setAuth γ.links (mpscPendingLinks head entries) ∗
      ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head entries) ∗
      mpscLinks head entries))
    (by
      refine (entails_of_ac (show _ = iprop((▷ ⌜mpscChainWf head entries⌝ ∗
        ▷ ghostHalf (Extra := Extra) γ.head head ∗
        ▷ setAuth γ.links (mpscPendingLinks head entries) ∗
        ▷ ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head entries) ∗
        ▷ mpscLinks head entries) ∗ (▷ mpscPayloads P entries ∗ R)) by ac_rfl)).trans ?_
      refine sep_mono ?_ .rfl
      exact (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl later_sep.mpr |>.trans later_sep.mpr)
        |>.trans later_sep.mpr) |>.trans later_sep.mpr)) ?_
  refine (entails_of_ac (show _ = iprop(⌜mpscChainWf head entries⌝ ∗
    (ghostHalf (Extra := Extra) γ.head head ∗
     setAuth γ.links (mpscPendingLinks head entries) ∗
     ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head entries) ∗
     mpscLinks head entries ∗ ▷ mpscPayloads P entries ∗ R)) by ac_rfl)).trans ?_
  exact pure_elim_sep_l fun hwf => hbody head entries hwf

private theorem close_later_mpscInv {γ : MpscHandle} {qAddr : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra} {head : BitVec 64}
    {entries : List (BitVec 64 × Bool)} (hwf : mpscChainWf head entries) :
    iprop(ghostHalf (Extra := Extra) γ.head head ∗
          setAuth γ.links (mpscPendingLinks head entries) ∗
          ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head entries) ∗
          mpscLinks head entries ∗
          ▷ mpscPayloads P entries) ⊢
      ▷ mpscQueueInv γ qAddr P := by
  unfold mpscQueueInv
  refine Entails.trans ?_ (later_mono (exists_intro head))
  refine Entails.trans ?_ (later_mono (exists_intro entries))
  refine Entails.trans ?_ later_sep.mpr
  refine Entails.trans (pure_intro_sep hwf .rfl) ?_
  refine sep_mono later_intro ?_
  refine Entails.trans ?_ later_sep.mpr
  refine sep_mono later_intro ?_
  refine Entails.trans ?_ later_sep.mpr
  refine sep_mono later_intro ?_
  refine Entails.trans ?_ later_sep.mpr
  refine sep_mono later_intro ?_
  refine Entails.trans ?_ later_sep.mpr
  exact sep_mono later_intro .rfl

private theorem close_mpscInv {γ : MpscHandle} {qAddr : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra} {head : BitVec 64}
    {entries : List (BitVec 64 × Bool)} (hwf : mpscChainWf head entries) :
    iprop(ghostHalf (Extra := Extra) γ.head head ∗
          setAuth γ.links (mpscPendingLinks head entries) ∗
          ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head entries) ∗
          mpscLinks head entries ∗
          mpscPayloads P entries) ⊢
      mpscQueueInv γ qAddr P := by
  unfold mpscQueueInv
  refine Entails.trans ?_ (exists_intro head)
  refine Entails.trans ?_ (exists_intro entries)
  exact pure_intro_sep hwf .rfl

end Operations

section StepHelpers

variable {Extra : Nat → Iris.GFunctor}

private theorem eval_add_x3_x0_8 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0x91002003#32 rb =
      some (pc + 4#64, rb.writeReg64 .x3 (rb.x0 + 8#64)) := by
  have hdec : Arm64.decode 0x91002003#32 =
      some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) 8#12 false) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.applyOptPState, AtomSep.evalAddSubNoCarry,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr,
    AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64]

private theorem eval_cbz_x2_8 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0xb4000042#32 rb =
      some (if rb.x2 == 0#64 then pc + 8#64 else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0xb4000042#32 = some (.cbz .W64 false (.gpr 2#5) 8#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr]

private theorem eval_cbz_x2_neg4 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0xb4ffffe2#32 rb =
      some (if rb.x2 == 0#64 then pc + (-4#64) else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0xb4ffffe2#32 = some (.cbz .W64 false (.gpr 2#5) (-4#64)) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr]

private theorem eval_mov_x0_x2 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0xaa0203e0#32 rb =
      some (pc + 4#64, rb.writeReg64 .x0 rb.x2) := by
  have hdec : Arm64.decode 0xaa0203e0#32 =
      some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 2#5) .LSL 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.applyOptPState, AtomSep.evalLogicalPure, shiftVal, shift64,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr,
    AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64]

private theorem eval_ret (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  have hdec : Arm64.decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr]

private theorem step_pure_at {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {basePc pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32} {i : Nat}
    {rb rb' : AtomSep.MachineRegs} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ R) ⊢
      wpModeStop m prog stop tid E pc') :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢
      wpModeStop m prog stop tid E pc :=
  wpModeStop_step_run (R := iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval)
    (by
      refine (sep_mono ((dup_pers _).trans (sep_mono (codeWords_lookup i hget haddr) .rfl))
        (sep_mono (dup_pers _) .rfl)).trans ?_
      exact entails_of_ac (by ac_rfl))
    ((entails_of_ac (by ac_rfl)).trans hcont)

private theorem step_pure_later_at {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {basePc pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32} {i : Nat}
    {rb rb' : AtomSep.MachineRegs} {L R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ L ∗
        codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ R) ⊢
      wpStop prog stop tid E pc') :
    iprop(▷ L ∗ codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢
      wpStop prog stop tid E pc :=
  wpStop_step_run_later (L := L) (R := iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval)
    (by
      refine (sep_mono .rfl (sep_mono ((dup_pers _).trans (sep_mono (codeWords_lookup i hget haddr) .rfl))
        (sep_mono (dup_pers _) .rfl))).trans ?_
      exact entails_of_ac (by ac_rfl))
    ((entails_of_ac (by ac_rfl)).trans hcont)

private theorem step_str64_at {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32} {i : Nat}
    {old : BitVec 64} {rn rt : Reg} {rb : AtomSep.MachineRegs} {r : ExclRes}
    {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.str .W64 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗ R) ⊢
      wpModeStop m prog stop tid E (pc + 4#64)) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗ R) ⊢
      wpModeStop m prog stop tid E pc :=
  wpModeStop_step_run (R := iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_str64 (old := old) halign hdec hrn hea)
    (by
      refine (sep_mono ((dup_pers _).trans (sep_mono (codeWords_lookup i hget haddr) .rfl))
        (sep_mono (dup_pers _) .rfl)).trans ?_
      exact entails_of_ac (by ac_rfl))
    ((entails_of_ac (by ac_rfl)).trans hcont)

private theorem step_ldr64_at {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32} {i : Nat}
    {v : BitVec 64} {rn rt : Reg} {dq : DFrac} {rb : AtomSep.MachineRegs}
    {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗
        regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v ∗ R) ⊢
      wpModeStop m prog stop tid E (pc + 4#64)) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea dq v ∗ R) ⊢
      wpModeStop m prog stop tid E pc :=
  wpModeStop_step_run (R := iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_ldr64 (v := v) (dq := dq) halign hdec hrn hea)
    (by
      refine (sep_mono ((dup_pers _).trans (sep_mono (codeWords_lookup i hget haddr) .rfl))
        (sep_mono (dup_pers _) .rfl)).trans ?_
      exact entails_of_ac (by ac_rfl))
    ((entails_of_ac (by ac_rfl)).trans hcont)

private theorem step_ldr64_lc_at {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32} {i : Nat}
    {v : BitVec 64} {rn rt : Reg} {dq : DFrac} {rb : AtomSep.MachineRegs}
    {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗
        regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v ∗ R) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea dq v ∗ R) ⊢
      wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_ldr64 (v := v) (dq := dq) halign hdec hrn hea)
    (by
      refine (sep_mono ((dup_pers _).trans (sep_mono (codeWords_lookup i hget haddr) .rfl))
        (sep_mono (dup_pers _) .rfl)).trans ?_
      exact entails_of_ac (by ac_rfl))
    ((entails_of_ac (by ac_rfl)).trans hcont)

private theorem step_atomicRmw64_in_inv {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {basePc pc ea : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {i : Nat}
    {old : BitVec 64} {op : AtomicOp} {acq rel : Bool} {rs rn rt : Reg}
    {rb : AtomSep.MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    {Q : ThreadNextU → MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.atomicRmw op .W64 acq rel rs rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) (hea_align : ea.toNat % 8 = 0)
    (hcont : iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗
        regsOwnAt tid (rb.writeReg .W64 rt old) ∗
        ptsTo64 ea (.own 1) (evalAtomicOp op .W64 old (rb.readReg64 rs)) ∗
        exclMonAt tid none ∗ R) ⊢ Q (.runnable (pc + 4#64))) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea (.own 1) old ∗ exclMonAt tid r ∗ R) ⊢
      wpOneStepModeStop m prog stop W tid E pc Q :=
  wpOneStepModeStop_mode_run_of_tot
    (R := iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_atomicRmw64 (old := old) halign hdec hrn hea hea_align)
    (by
      refine (sep_mono .rfl (sep_mono ((dup_pers _).trans (sep_mono (codeWords_lookup i hget haddr) .rfl))
        (sep_mono (dup_pers _) .rfl))).trans ?_
      exact entails_of_ac (by ac_rfl))
    ((entails_of_ac (by ac_rfl)).trans hcont)

private theorem step_stlr64_in_inv {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {basePc pc ea : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {i : Nat}
    {old : BitVec 64} {rn rt : Reg}
    {rb : AtomSep.MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    {Q : ThreadNextU → MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.ldarStlr .W64 false rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) (hea_align : ea.toNat % 8 = 0)
    (hcont : iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗ exclMonAt tid none ∗ R) ⊢
      Q (.runnable (pc + 4#64))) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea (.own 1) old ∗ exclMonAt tid r ∗ R) ⊢
      wpOneStepModeStop m prog stop W tid E pc Q :=
  wpOneStepModeStop_mode_run_of_tot
    (R := iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_stlr64 (old := old) halign hdec hrn hea hea_align)
    (by
      refine (sep_mono ((dup_pers _).trans (sep_mono (codeWords_lookup i hget haddr) .rfl))
        (sep_mono (dup_pers _) .rfl)).trans ?_
      exact entails_of_ac (by ac_rfl))
    ((entails_of_ac (by ac_rfl)).trans hcont)

private theorem step_ldar64_in_inv {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {basePc pc ea : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {i : Nat}
    {v : BitVec 64} {rn rt : Reg} {dq : DFrac}
    {rb : AtomSep.MachineRegs} {R : MtIPropFor Extra}
    {Q : ThreadNextU → MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hget : ws[i]? = some w)
    (haddr : pc = basePc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.ldarStlr .W64 true rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) (hea_align : ea.toNat % 8 = 0)
    (hcont : iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗
        regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v ∗ R) ⊢
      Q (.runnable (pc + 4#64))) :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea dq v ∗ R) ⊢
      wpOneStepModeStop m prog stop W tid E pc Q :=
  wpOneStepModeStop_mode_run_of_tot
    (R := iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_ldar64 (v := v) (dq := dq) halign hdec hrn hea hea_align)
    (by
      refine (sep_mono ((dup_pers _).trans (sep_mono (codeWords_lookup i hget haddr) .rfl))
        (sep_mono (dup_pers _) .rfl)).trans ?_
      exact entails_of_ac (by ac_rfl))
    ((entails_of_ac (by ac_rfl)).trans hcont)

end StepHelpers

section Operations

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR (BitVec 64))]
variable [InConstG Extra (AuthSetUR (BitVec 64 × BitVec 64))]

/-- **Wait-free multi-producer push (`mpscPushWords`, 5 insns, arbitrary `m : WpMode`)**.
    Consumes caller's exclusive link word `ptsTo64 nodeAddr (.own 1) initNext` and arbitrary
    (possibly non-timeless) payload `P nodeAddr`, performs `STR xzr, [x1]`, `ADD x3, x0, #8`,
    `SWPAL x1, x2, [x3]`, `STLR x1, [x2]`, `RET`, requiring zero later credits `£ 1` and
    preserving `PreservesCalleeRegs`, `X0 = qAddr`, and `X1 = nodeAddr`. -/
public theorem mpscQueue_push {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : MpscHandle} {qAddr nodeAddr initNext pushPc : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra}
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : pushPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = qAddr)
    (hx1 : rb.x1 = nodeAddr)
    (hnode_nz : nodeAddr ≠ 0#64)
    (hnode_align : nodeAddr.toNat % 8 = 0) :
    iprop(codeWords (Extra := Extra) pushPc mpscPushWords ∗
          isMpscQueue N γ qAddr P ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          ptsTo64 nodeAddr (.own 1) initNext ∗
          P nodeAddr ∗
          (∀ rb' : AtomSep.MachineRegs,
            ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = qAddr ∧ rb'.x1 = nodeAddr⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E pushPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = qAddr ∧ rb'.x1 = nodeAddr⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) pushPc mpscPushWords ∗
      isMpscQueue N γ qAddr P ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      ptsTo64 nodeAddr (.own 1) initNext ∗ P nodeAddr ∗ K) ⊢ _
  have hnode_val : mpscNodeValid nodeAddr := ⟨hnode_nz, hnode_align⟩
  unfold isMpscQueue
  refine (entails_of_ac (show _ = iprop(⌜qAddr.toNat % 8 = 0⌝ ∗
    (codeWords (Extra := Extra) pushPc mpscPushWords ∗ mtCpuLse ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗
     erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
     ptsTo64 nodeAddr (.own 1) initNext ∗ P nodeAddr ∗ K)) by ac_rfl)).trans ?_
  refine pure_elim_sep_l fun halign_q => ?_
  have hq8_align : (qAddr + 8#64).toNat % 8 = 0 := add8_mod8 halign_q
  -- Step 1 (+0x00): STR xzr, [x1, #0]  (node.next := 0)
  refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) pushPc mpscPushWords ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 nodeAddr (.own 1) initNext ∗
    (mtCpuLse ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗ P nodeAddr ∗ K)) by ac_rfl)).trans ?_
  refine step_str64_at (i := 0) halign rfl (by bv_omega)
    (by decide : Arm64.decode 0xf900003f#32 = some (.str .W64 .xzr (.Offset .x1 0#64)))
    (by decide) (by simp [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr, hx1]) ?_
  have hxzr : rb.readReg64 .xzr = 0#64 := rfl
  rw [hxzr]
  -- Step 2 (+0x04): ADD x3, x0, #8
  let rb1 : AtomSep.MachineRegs := rb.writeReg64 .x3 (qAddr + 8#64)
  have heval2 : evalPureWord? (pushPc + 4#64) 0x91002003#32 rb = some (pushPc + 8#64, rb1) := by
    rw [eval_add_x3_x0_8, hx0]
    have hpc2 : pushPc + 4#64 + 4#64 = pushPc + 8#64 := by bv_omega
    rw [hpc2]
  refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) pushPc mpscPushWords ∗
    erasedTrace ∗ regsOwnAt tid rb ∗
    (exclMonAt tid none ∗ ptsTo64 nodeAddr (.own 1) 0#64 ∗
     mtCpuLse ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗ P nodeAddr ∗ K)) by ac_rfl)).trans ?_
  refine step_pure_at (i := 1) (add4_mod4 halign) rfl (by bv_omega) heval2 ?_
  -- Step 3 (+0x08): SWPAL x1, x2, [x3]  (open mpscQueueInv)
  refine wpModeStop_step_inv hsub
    (by
      refine (entails_of_ac (show _ = iprop(inv N.mask (mpscQueueInv (Extra := Extra) γ qAddr P) ∗
        (mtCpuLse ∗ codeWords pushPc mpscPushWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid none ∗
         ptsTo64 nodeAddr (.own 1) 0#64 ∗ P nodeAddr ∗ K)) by ac_rfl)).trans ?_
      exact (sep_mono (dup_pers _) .rfl).trans (entails_of_ac (show _ = iprop(
        inv N.mask (mpscQueueInv (Extra := Extra) γ qAddr P) ∗
        (inv N.mask (mpscQueueInv γ qAddr P) ∗ mtCpuLse ∗ codeWords pushPc mpscPushWords ∗ erasedTrace ∗
         regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ ptsTo64 nodeAddr (.own 1) 0#64 ∗
         P nodeAddr ∗ K)) by ac_rfl))) ?_
  refine open_later_mpscInv_step fun head entries hwf => ?_
  let prev : BitVec 64 := mpscChainLast head entries
  have hprev_val : mpscNodeValid prev := hwf.2 prev (mpscChainLast_mem_nodes head entries)
  refine (entails_of_ac (show _ = iprop((mpscLinks (Extra := Extra) head entries ∗
    ptsTo64 nodeAddr (.own 1) 0#64) ∗
    (ghostHalf γ.head head ∗ setAuth γ.links (mpscPendingLinks head entries) ∗
     ptsTo64 (qAddr + 8#64) (.own 1) prev ∗ ▷ mpscPayloads P entries ∗
     inv N.mask (mpscQueueInv γ qAddr P) ∗ mtCpuLse ∗ codeWords pushPc mpscPushWords ∗ erasedTrace ∗
     regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ P nodeAddr ∗ K)) by ac_rfl)).trans ?_
  refine persist_extract_pure (mpscLinks_not_mem head entries nodeAddr 0#64) fun hnot_mem => ?_
  have hfresh_edge : ¬ mpscPendingLinks head entries (prev, nodeAddr) := fun hp =>
    hnot_mem (List.mem_cons_of_mem head (mpscPendingLinks_snd_mem head entries hp))
  let rb2 : AtomSep.MachineRegs := rb1.writeReg .W64 .x2 prev
  refine (entails_of_ac (show _ = iprop(mtCpuLse (Extra := Extra) ∗ codeWords pushPc mpscPushWords ∗
    erasedTrace ∗ regsOwnAt tid rb1 ∗ ptsTo64 (qAddr + 8#64) (.own 1) prev ∗ exclMonAt tid none ∗
    (mpscLinks head entries ∗ ptsTo64 nodeAddr (.own 1) 0#64 ∗
     ghostHalf γ.head head ∗ setAuth γ.links (mpscPendingLinks head entries) ∗
     ▷ mpscPayloads P entries ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗ P nodeAddr ∗ K)) by ac_rfl)).trans ?_
  refine step_atomicRmw64_in_inv (i := 2) (add8_mod4 halign) rfl (by bv_omega)
    (by decide : Arm64.decode 0xf8e18062#32 = some (.atomicRmw .SWP .W64 true true .x1 .x3 .x2))
    (by decide)
    (by simp [rb1, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.writeReg64,
      AtomSep.MachineRegs.readGpr, AtomSep.MachineRegs.writeGpr])
    hq8_align ?_
  have hswp_val : evalAtomicOp .SWP .W64 prev (rb1.readReg64 .x1) = nodeAddr := by
    rw [evalAtomicOp_swp64]
    simpa [rb1, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.writeReg64,
      AtomSep.MachineRegs.readGpr, AtomSep.MachineRegs.writeGpr] using hx1
  have hpc3 : pushPc + 8#64 + 4#64 = pushPc + 12#64 := by bv_omega
  rw [hswp_val, hpc3, threadContOf_runnable]
  refine fupd_bupd_step (setAuth_insert (Extra := Extra) γ.links hfresh_edge)
    (entails_of_ac (show _ = iprop(setAuth (Extra := Extra) γ.links (mpscPendingLinks head entries) ∗
      (regsOwnAt tid rb2 ∗ ptsTo64 (qAddr + 8#64) (.own 1) nodeAddr ∗ exclMonAt tid none ∗
       mpscLinks head entries ∗ ptsTo64 nodeAddr (.own 1) 0#64 ∗
       ghostHalf γ.head head ∗ ▷ mpscPayloads P entries ∗
       inv N.mask (mpscQueueInv γ qAddr P) ∗ codeWords pushPc mpscPushWords ∗ erasedTrace ∗
       P nodeAddr ∗ K)) by ac_rfl)) ?_
  refine Entails.trans ?_ Iris.fupd_intro
  let entries1 := entries ++ [(nodeAddr, false)]
  have hwf1 : mpscChainWf head entries1 := mpscChainWf_append_singleton hwf hnot_mem hnode_val
  have hlast1 : mpscChainLast head entries1 = nodeAddr :=
    mpscChainLast_append_singleton head entries nodeAddr false
  have hset1 : setAuth (Extra := Extra) γ.links
      (fun x => mpscPendingLinks head entries x ∨ x = (prev, nodeAddr)) =
      setAuth γ.links (mpscPendingLinks head entries1) :=
    setAuth_congr γ.links fun p => (mpscPendingLinks_append_false head entries nodeAddr p).symm
  rw [hset1]
  refine (entails_of_ac (show _ = iprop(
    (ghostHalf (Extra := Extra) γ.head head ∗
     setAuth γ.links (mpscPendingLinks head entries1) ∗
     ptsTo64 (qAddr + 8#64) (.own 1) nodeAddr ∗
     (mpscLinks head entries ∗ ptsTo64 nodeAddr (.own 1) 0#64) ∗
     ▷ mpscPayloads P entries) ∗
    (setElem γ.links (prev, nodeAddr) ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
     inv N.mask (mpscQueueInv γ qAddr P) ∗ codeWords pushPc mpscPushWords ∗ erasedTrace ∗
     P nodeAddr ∗ K)) by ac_rfl)).trans ?_
  refine sep_mono ?_ ?_
  · have htail1 : ptsTo64 (Extra := Extra) (qAddr + 8#64) (.own 1) nodeAddr =
        ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head entries1) := by rw [hlast1]
    rw [htail1]
    refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
      (sep_mono (mpscLinks_append_false head entries nodeAddr).mp
        (later_mono (mpscPayloads_append_false P entries nodeAddr).mpr))))).trans ?_
    exact close_later_mpscInv hwf1
  -- Step 4 (+0x0c): STLR x1, [x2, #0]  (prev.next := nodeAddr, publishing P nodeAddr)
  refine wpModeStop_step_inv hsub
    (entails_of_ac (show _ = iprop(inv N.mask (mpscQueueInv (Extra := Extra) γ qAddr P) ∗
      (setElem γ.links (prev, nodeAddr) ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
       codeWords pushPc mpscPushWords ∗ erasedTrace ∗ P nodeAddr ∗ K)) by ac_rfl)) ?_
  refine open_later_mpscInv_step fun head2 entries2 hwf2 => ?_
  refine (entails_of_ac (show _ = iprop(
    (setAuth (Extra := Extra) γ.links (mpscPendingLinks head2 entries2) ∗
     setElem γ.links (prev, nodeAddr)) ∗
    (ghostHalf γ.head head2 ∗
     ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head2 entries2) ∗
     mpscLinks head2 entries2 ∗ ▷ mpscPayloads P entries2 ∗
     regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
     codeWords pushPc mpscPushWords ∗ erasedTrace ∗ P nodeAddr ∗ K)) by ac_rfl)).trans ?_
  refine persist_extract_pure (setAuth_elem_mem γ.links _ (prev, nodeAddr)) fun hp_mem => ?_
  obtain ⟨entries3, hnodes3, hlast3, hpend3, hlinks3, hpay3⟩ :=
    mpsc_link_pending P head2 entries2 hwf2 hp_mem
  have hwf3 : mpscChainWf head2 entries3 := ⟨hnodes3 ▸ hwf2.1, by simpa [hnodes3] using hwf2.2⟩
  refine (entails_of_ac (show _ = iprop(mpscLinks (Extra := Extra) head2 entries2 ∗
    (codeWords pushPc mpscPushWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
     setAuth γ.links (mpscPendingLinks head2 entries2) ∗ setElem γ.links (prev, nodeAddr) ∗
     ghostHalf γ.head head2 ∗
     ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head2 entries2) ∗
     ▷ mpscPayloads P entries2 ∗ P nodeAddr ∗ K)) by ac_rfl)).trans ?_
  refine (sep_mono hlinks3 .rfl).trans ?_
  refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) pushPc mpscPushWords ∗
    erasedTrace ∗ regsOwnAt tid rb2 ∗ ptsTo64 prev (.own 1) 0#64 ∗ exclMonAt tid none ∗
    ((ptsTo64 prev (.own 1) nodeAddr -∗ mpscLinks head2 entries3) ∗
     setAuth γ.links (mpscPendingLinks head2 entries2) ∗ setElem γ.links (prev, nodeAddr) ∗
     ghostHalf γ.head head2 ∗
     ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head2 entries2) ∗
     ▷ mpscPayloads P entries2 ∗ P nodeAddr ∗ K)) by ac_rfl)).trans ?_
  refine step_stlr64_in_inv (i := 3) (add12_mod4 halign) rfl (by bv_omega)
    (by decide : Arm64.decode 0xc89ffc41#32 = some (.ldarStlr .W64 false .x2 .x1))
    (by decide)
    (by simp [rb2, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.writeReg,
      AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.readGpr, AtomSep.MachineRegs.writeGpr])
    hprev_val.2 ?_
  have hrb2_x1 : rb2.readReg64 .x1 = nodeAddr := by
    simpa [rb2, rb1, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.writeReg,
      AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.readGpr,
      AtomSep.MachineRegs.writeGpr] using hx1
  have hpc4 : pushPc + 12#64 + 4#64 = pushPc + 16#64 := by bv_omega
  rw [hrb2_x1, hpc4, threadContOf_runnable]
  refine fupd_bupd_step (setAuth_delete (Extra := Extra) γ.links _ (prev, nodeAddr))
    (entails_of_ac (show _ = iprop(
      (setAuth (Extra := Extra) γ.links (mpscPendingLinks head2 entries2) ∗
       setElem γ.links (prev, nodeAddr)) ∗
      (regsOwnAt tid rb2 ∗ ptsTo64 prev (.own 1) nodeAddr ∗ exclMonAt tid none ∗
       (ptsTo64 prev (.own 1) nodeAddr -∗ mpscLinks head2 entries3) ∗
       ghostHalf γ.head head2 ∗
       ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head2 entries2) ∗
       ▷ mpscPayloads P entries2 ∗ P nodeAddr ∗
       codeWords pushPc mpscPushWords ∗ erasedTrace ∗ K)) by ac_rfl)) ?_
  refine Entails.trans ?_ Iris.fupd_intro
  have hset3 : setAuth (Extra := Extra) γ.links
      (fun x => mpscPendingLinks head2 entries2 x ∧ x ≠ (prev, nodeAddr)) =
      setAuth γ.links (mpscPendingLinks head2 entries3) :=
    setAuth_congr γ.links fun p => (hpend3 p).symm
  rw [hset3]
  refine (entails_of_ac (show _ = iprop(
    (ghostHalf (Extra := Extra) γ.head head2 ∗
     setAuth γ.links (mpscPendingLinks head2 entries3) ∗
     ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head2 entries2) ∗
     ((ptsTo64 prev (.own 1) nodeAddr -∗ mpscLinks head2 entries3) ∗
       ptsTo64 prev (.own 1) nodeAddr) ∗
     (P nodeAddr ∗ ▷ mpscPayloads P entries2)) ∗
    (codeWords pushPc mpscPushWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
     (exclMonAt tid none ∗ K))) by ac_rfl)).trans ?_
  refine sep_mono ?_ ?_
  · rw [← hlast3]
    refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
      (sep_mono wand_elim_left
        ((sep_mono later_intro .rfl).trans (later_sep.mpr.trans (later_mono hpay3))))))).trans ?_
    exact close_later_mpscInv hwf3
  -- Step 5 (+0x10): RET
  have hrb2_x30 : rb2.x30 = rb.x30 := rfl
  refine step_pure_at (i := 4) (add16_mod4 halign) rfl (by bv_omega)
    (by rw [eval_ret, hrb2_x30]) ?_
  have hpres : PreservesCalleeRegs rb rb2 ∧ rb2.x0 = qAddr ∧ rb2.x1 = nodeAddr := by
    refine ⟨?_, ?_, ?_⟩
    · exact (preservesCalleeRegs_writeReg64_x3 rb (qAddr + 8#64)).trans
        (preservesCalleeRegs_writeReg64_x2 rb1 prev)
    · simpa [rb2, rb1, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
        AtomSep.MachineRegs.writeGpr] using hx0
    · simpa [rb2, rb1, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
        AtomSep.MachineRegs.writeGpr] using hx1
  refine (entails_of_ac (show _ = iprop(
    (codeWords (Extra := Extra) pushPc mpscPushWords ∗ erasedTrace) ∗
    (K ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none)) by ac_rfl)).trans ?_
  refine sep_elim_right.trans ?_
  dsimp only [K]
  refine (sep_mono (forall_elim rb2) .rfl).trans ?_
  refine (sep_mono ((pure_intro_sep hpres .rfl).trans (sep_comm.mp.trans wand_elim_left)) .rfl).trans ?_
  refine (entails_of_ac (show _ = iprop(
    ((regsOwnAt (Extra := Extra) tid rb2 -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30) ∗ regsOwnAt tid rb2) ∗
    exclMonAt tid none) by ac_rfl)).trans ?_
  exact (sep_mono wand_elim_left .rfl).trans wand_elim_left

/-- Internal helper: execute `mpscTryPopWords` starting at `+0x04` (`LDAR x2, [x1, #0]`) after
    `LDR x1, [x0, #0]` has loaded `headNode` into `x1`. Delivers `▷ P rb'.x0` on success. -/
private theorem mpscTryPop_from_ldar_later {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : MpscHandle} {qAddr headNode popPc : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra}
    {rb rb1 : AtomSep.MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hpres1 : PreservesCalleeRegs rb rb1)
    (hx0_1 : rb1.x0 = qAddr)
    (hx1_1 : rb1.x1 = headNode)
    (hhead_val : mpscNodeValid headNode) :
    iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
          inv N.mask (mpscQueueInv γ qAddr P) ∗
          erasedTrace ∗
          regsOwnAt tid rb1 ∗
          exclMonAt tid r ∗
          ghostHalf γ.head headNode ∗
          ptsTo64 qAddr (.own 1) headNode ∗
          (∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
              mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ ▷ P rb'.x0) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E (popPc + 4#64) := by
  let Post : AtomSep.MachineRegs → MtIPropFor Extra := fun rb' =>
    iprop((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
           mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ ▷ P rb'.x0) ∨
          (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode))
  let K : MtIPropFor Extra :=
    iprop(∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ Post rb' -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
      inv N.mask (mpscQueueInv γ qAddr P) ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
      ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K) ⊢ _
  have happK : ∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
      PreservesCalleeRegs rb rb' →
      iprop(K ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ Post rb') ⊢
        wpModeStop m prog stop tid E rb.x30 := fun rb' r' hpres => by
    dsimp only [K]
    refine (sep_mono ((forall_elim rb').trans (forall_elim r')) .rfl).trans ?_
    refine (sep_mono ((pure_intro_sep hpres .rfl).trans (sep_comm.mp.trans wand_elim_left)) .rfl).trans ?_
    refine (entails_of_ac (show _ = iprop(
      ((regsOwnAt (Extra := Extra) tid rb' -∗ exclMonAt tid r' -∗ Post rb' -∗
        wpModeStop m prog stop tid E rb.x30) ∗ regsOwnAt tid rb') ∗
      exclMonAt tid r' ∗ Post rb') by ac_rfl)).trans ?_
    refine (sep_mono wand_elim_left .rfl).trans ?_
    refine (entails_of_ac (show _ = iprop(
      ((exclMonAt (Extra := Extra) tid r' -∗ Post rb' -∗
        wpModeStop m prog stop tid E rb.x30) ∗ exclMonAt tid r') ∗ Post rb') by ac_rfl)).trans ?_
    exact (sep_mono wand_elim_left .rfl).trans wand_elim_left
  -- Shared empty-branch continuation starting at `popPc + 8#64` with `x2 = 0#64`.
  have hempty_cont :
      iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
            erasedTrace ∗
            regsOwnAt tid (rb1.writeReg64 .x2 0#64) ∗
            (exclMonAt tid r ∗ ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K)) ⊢
        wpModeStop m prog stop tid E (popPc + 8#64) := by
    let rb2 := rb1.writeReg64 .x2 0#64
    let rb3 := rb2.writeReg64 .x0 0#64
    have heval_cbz : evalPureWord? (popPc + 8#64) 0xb4000042#32 rb2 = some (popPc + 16#64, rb2) := by
      rw [eval_cbz_x2_8]
      have hx2_0 : rb2.x2 = 0#64 := rfl
      have hpc_jmp : popPc + 8#64 + 8#64 = popPc + 16#64 := by bv_omega
      simp [hx2_0, hpc_jmp]
    refine step_pure_at (i := 2) (add8_mod4 halign) rfl (by bv_omega) heval_cbz ?_
    have heval_mov : evalPureWord? (popPc + 16#64) 0xaa0203e0#32 rb2 = some (popPc + 20#64, rb3) := by
      rw [eval_mov_x0_x2]
      have hx2_0 : rb2.x2 = 0#64 := rfl
      have hpc_next : popPc + 16#64 + 4#64 = popPc + 20#64 := by bv_omega
      rw [hx2_0, hpc_next]
    refine step_pure_at (i := 4) (add16_mod4 halign) rfl (by bv_omega) heval_mov ?_
    have hpres3 : PreservesCalleeRegs rb rb3 :=
      (hpres1.trans (preservesCalleeRegs_writeReg64_x2 rb1 0#64)).trans
        (preservesCalleeRegs_writeReg64_x0 rb2 0#64)
    refine step_pure_at (i := 5) (add20_mod4 halign) rfl (by bv_omega)
      (by rw [eval_ret, hpres3.x30_eq]) ?_
    refine (entails_of_ac (show _ = iprop((codeWords (Extra := Extra) popPc mpscTryPopWords ∗
      erasedTrace) ∗ (K ∗ regsOwnAt tid rb3 ∗ exclMonAt tid r ∗
      (ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode))) by ac_rfl)).trans ?_
    refine sep_elim_right.trans ?_
    refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))).trans (happK rb3 r hpres3)
    refine Entails.trans ?_ or_intro_r
    refine pure_intro_sep (by rfl : rb3.x0 = 0#64) ?_
    unfold mpscConsumer
    exact pure_intro_sep hhead_val .rfl
  -- Step 2 (+0x04): LDAR x2, [x1, #0]  (open mpscQueueInv)
  refine wpModeStop_step_inv hsub
    (entails_of_ac (show _ = iprop(inv N.mask (mpscQueueInv (Extra := Extra) γ qAddr P) ∗
      (codeWords popPc mpscTryPopWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
       ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K)) by ac_rfl)) ?_
  refine open_later_mpscInv_step fun head_inv entries hwf => ?_
  refine (entails_of_ac (show _ = iprop(
    (ghostHalf (Extra := Extra) γ.head head_inv ∗ ghostHalf γ.head headNode) ∗
    (setAuth γ.links (mpscPendingLinks head_inv entries) ∗
     ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv entries) ∗
     mpscLinks head_inv entries ∗ ▷ mpscPayloads P entries ∗
     codeWords popPc mpscTryPopWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
     ptsTo64 qAddr (.own 1) headNode ∗ K)) by ac_rfl)).trans ?_
  refine persist_extract_pure (ghostHalf_agree γ.head head_inv headNode) fun hhead_eq => ?_
  subst hhead_eq
  have hpc2 : popPc + 4#64 + 4#64 = popPc + 8#64 := by bv_omega
  cases entries with
  | nil =>
    refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ ptsTo64 head_inv (.own 1) 0#64 ∗
      (ghostHalf γ.head head_inv ∗ ghostHalf γ.head head_inv ∗
       setAuth γ.links (mpscPendingLinks head_inv []) ∗
       ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv []) ∗
       ▷ mpscPayloads P [] ∗ exclMonAt tid r ∗ ptsTo64 qAddr (.own 1) head_inv ∗ K)) by
      simp only [mpscLinks]; ac_rfl)).trans ?_
    refine step_ldar64_in_inv (i := 1) (add4_mod4 halign) rfl (by bv_omega)
      (by decide : Arm64.decode 0xc8dffc22#32 = some (.ldarStlr .W64 true .x1 .x2))
      (by decide) (by simpa [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr] using hx1_1)
      hhead_val.2 ?_
    rw [hpc2, threadContOf_runnable]
    refine Entails.trans ?_ Iris.fupd_intro
    refine (entails_of_ac (show _ = iprop(
      (ghostHalf (Extra := Extra) γ.head head_inv ∗
       setAuth γ.links (mpscPendingLinks head_inv []) ∗
       ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv []) ∗
       mpscLinks head_inv [] ∗ ▷ mpscPayloads P []) ∗
      (codeWords popPc mpscTryPopWords ∗ erasedTrace ∗
       regsOwnAt tid (rb1.writeReg64 .x2 0#64) ∗
       (exclMonAt tid r ∗ ghostHalf γ.head head_inv ∗ ptsTo64 qAddr (.own 1) head_inv ∗ K))) by
      simp only [mpscLinks]; ac_rfl)).trans ?_
    exact sep_mono (close_later_mpscInv hwf) hempty_cont
  | cons hd rest =>
    rcases hd with ⟨nxt, linked⟩
    cases linked with
    | false =>
      refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
        erasedTrace ∗ regsOwnAt tid rb1 ∗ ptsTo64 head_inv (.own 1) 0#64 ∗
        (mpscLinks nxt rest ∗ ghostHalf γ.head head_inv ∗ ghostHalf γ.head head_inv ∗
         setAuth γ.links (mpscPendingLinks head_inv ((nxt, false) :: rest)) ∗
         ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv ((nxt, false) :: rest)) ∗
         ▷ mpscPayloads P ((nxt, false) :: rest) ∗ exclMonAt tid r ∗
         ptsTo64 qAddr (.own 1) head_inv ∗ K)) by simp only [mpscLinks]; ac_rfl)).trans ?_
      refine step_ldar64_in_inv (i := 1) (add4_mod4 halign) rfl (by bv_omega)
        (by decide : Arm64.decode 0xc8dffc22#32 = some (.ldarStlr .W64 true .x1 .x2))
        (by decide) (by simpa [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr] using hx1_1)
        hhead_val.2 ?_
      rw [hpc2, threadContOf_runnable]
      refine Entails.trans ?_ Iris.fupd_intro
      refine (entails_of_ac (show _ = iprop(
        (ghostHalf (Extra := Extra) γ.head head_inv ∗
         setAuth γ.links (mpscPendingLinks head_inv ((nxt, false) :: rest)) ∗
         ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv ((nxt, false) :: rest)) ∗
         mpscLinks head_inv ((nxt, false) :: rest) ∗
         ▷ mpscPayloads P ((nxt, false) :: rest)) ∗
        (codeWords popPc mpscTryPopWords ∗ erasedTrace ∗
         regsOwnAt tid (rb1.writeReg64 .x2 0#64) ∗
         (exclMonAt tid r ∗ ghostHalf γ.head head_inv ∗ ptsTo64 qAddr (.own 1) head_inv ∗ K))) by
        simp only [mpscLinks]; ac_rfl)).trans ?_
      exact sep_mono (close_later_mpscInv hwf) hempty_cont
    | true =>
      obtain ⟨hwf_rest, hnxt_val⟩ := mpscChainWf_tail hwf
      refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
        erasedTrace ∗ regsOwnAt tid rb1 ∗ ptsTo64 head_inv (.own 1) nxt ∗
        (mpscLinks nxt rest ∗ ghostHalf γ.head head_inv ∗ ghostHalf γ.head head_inv ∗
         setAuth γ.links (mpscPendingLinks nxt rest) ∗
         ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast nxt rest) ∗
         ▷ iprop(P nxt ∗ mpscPayloads P rest) ∗ exclMonAt tid r ∗
         ptsTo64 qAddr (.own 1) head_inv ∗ K)) by
        simp only [mpscLinks, mpscPayloads, mpscPendingLinks, mpscChainLast]; ac_rfl)).trans ?_
      refine step_ldar64_in_inv (i := 1) (add4_mod4 halign) rfl (by bv_omega)
        (by decide : Arm64.decode 0xc8dffc22#32 = some (.ldarStlr .W64 true .x1 .x2))
        (by decide) (by simpa [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr] using hx1_1)
        hhead_val.2 ?_
      rw [hpc2, threadContOf_runnable]
      refine fupd_bupd_step (ghostHalf_update (Extra := Extra) γ.head head_inv head_inv nxt)
        (entails_of_ac (show _ = iprop(
          (ghostHalf (Extra := Extra) γ.head head_inv ∗ ghostHalf γ.head head_inv) ∗
          (regsOwnAt tid (rb1.writeReg64 .x2 nxt) ∗ ptsTo64 head_inv (.own 1) nxt ∗
           mpscLinks nxt rest ∗ setAuth γ.links (mpscPendingLinks nxt rest) ∗
           ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast nxt rest) ∗
           ▷ iprop(P nxt ∗ mpscPayloads P rest) ∗ exclMonAt tid r ∗
           ptsTo64 qAddr (.own 1) head_inv ∗ codeWords popPc mpscTryPopWords ∗ erasedTrace ∗ K)) by ac_rfl)) ?_
      refine Entails.trans ?_ Iris.fupd_intro
      refine (entails_of_ac (show _ = iprop(▷ iprop(P nxt ∗ mpscPayloads P rest) ∗
        (ghostHalf (Extra := Extra) γ.head nxt ∗ ghostHalf γ.head nxt ∗
         setAuth γ.links (mpscPendingLinks nxt rest) ∗
         ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast nxt rest) ∗
         mpscLinks nxt rest ∗ regsOwnAt tid (rb1.writeReg64 .x2 nxt) ∗
         ptsTo64 head_inv (.own 1) nxt ∗ exclMonAt tid r ∗ ptsTo64 qAddr (.own 1) head_inv ∗
         codeWords popPc mpscTryPopWords ∗ erasedTrace ∗ K)) by ac_rfl)).trans ?_
      refine (sep_mono later_sep.mp .rfl).trans ?_
      refine (entails_of_ac (show _ = iprop(
        (ghostHalf (Extra := Extra) γ.head nxt ∗
         setAuth γ.links (mpscPendingLinks nxt rest) ∗
         ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast nxt rest) ∗
         mpscLinks nxt rest ∗ ▷ mpscPayloads P rest) ∗
        (codeWords popPc mpscTryPopWords ∗ erasedTrace ∗
         regsOwnAt tid (rb1.writeReg64 .x2 nxt) ∗
         (exclMonAt tid r ∗ ghostHalf γ.head nxt ∗ ptsTo64 qAddr (.own 1) head_inv ∗
          ptsTo64 head_inv (.own 1) nxt ∗ ▷ P nxt ∗ K))) by ac_rfl)).trans ?_
      refine sep_mono (close_later_mpscInv hwf_rest) ?_
      -- Step 3 (+0x08): CBZ x2, +8 (not taken since `nxt ≠ 0#64`)
      let rb2 := rb1.writeReg64 .x2 nxt
      let rb3 := rb2.writeReg64 .x0 nxt
      have heval_cbz : evalPureWord? (popPc + 8#64) 0xb4000042#32 rb2 = some (popPc + 12#64, rb2) := by
        rw [eval_cbz_x2_8]
        have hx2_nxt : rb2.x2 = nxt := rfl
        have hne : (nxt == 0#64) = false := beq_false_of_ne hnxt_val.1
        have hpc_ft : popPc + 8#64 + 4#64 = popPc + 12#64 := by bv_omega
        simp [hx2_nxt, hne, hpc_ft]
      refine step_pure_at (i := 2) (add8_mod4 halign) rfl (by bv_omega) heval_cbz ?_
      -- Step 4 (+0x0c): STR x2, [x0, #0]  (q.head := nxt)
      refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
        erasedTrace ∗ regsOwnAt tid rb2 ∗ exclMonAt tid r ∗ ptsTo64 qAddr (.own 1) head_inv ∗
        (ghostHalf γ.head nxt ∗ ptsTo64 head_inv (.own 1) nxt ∗ ▷ P nxt ∗ K)) by ac_rfl)).trans ?_
      refine step_str64_at (i := 3) (add12_mod4 halign) rfl (by bv_omega)
        (by decide : Arm64.decode 0xf9000002#32 = some (.str .W64 .x2 (.Offset .x0 0#64)))
        (by decide)
        (by simp [rb2, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.writeReg64,
          AtomSep.MachineRegs.readGpr, AtomSep.MachineRegs.writeGpr, hx0_1]) ?_
      have hrb2_x2 : rb2.readReg64 .x2 = nxt := rfl
      have hpc4 : popPc + 12#64 + 4#64 = popPc + 16#64 := by bv_omega
      rw [hrb2_x2, hpc4]
      -- Step 5 (+0x10): MOV x0, x2  (x0 := nxt, x1 = head_inv)
      have heval_mov : evalPureWord? (popPc + 16#64) 0xaa0203e0#32 rb2 = some (popPc + 20#64, rb3) := by
        rw [eval_mov_x0_x2]
        have hx2_nxt : rb2.x2 = nxt := rfl
        have hpc5 : popPc + 16#64 + 4#64 = popPc + 20#64 := by bv_omega
        rw [hx2_nxt, hpc5]
      refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
        erasedTrace ∗ regsOwnAt tid rb2 ∗
        (exclMonAt tid none ∗ ptsTo64 qAddr (.own 1) nxt ∗
         ghostHalf γ.head nxt ∗ ptsTo64 head_inv (.own 1) nxt ∗ ▷ P nxt ∗ K)) by ac_rfl)).trans ?_
      refine step_pure_at (i := 4) (add16_mod4 halign) rfl (by bv_omega) heval_mov ?_
      -- Step 6 (+0x14): RET
      have hpres3 : PreservesCalleeRegs rb rb3 :=
        (hpres1.trans (preservesCalleeRegs_writeReg64_x2 rb1 nxt)).trans
          (preservesCalleeRegs_writeReg64_x0 rb2 nxt)
      refine step_pure_at (i := 5) (add20_mod4 halign) rfl (by bv_omega)
        (by rw [eval_ret, hpres3.x30_eq]) ?_
      have hrb3_x0 : rb3.x0 = nxt := rfl
      have hrb3_x1 : rb3.x1 = head_inv := by
        simpa [rb3, rb2, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr] using hx1_1
      refine (entails_of_ac (show _ = iprop((codeWords (Extra := Extra) popPc mpscTryPopWords ∗
        erasedTrace) ∗ (K ∗ regsOwnAt tid rb3 ∗ exclMonAt tid none ∗
        (ghostHalf γ.head nxt ∗ ptsTo64 qAddr (.own 1) nxt ∗
         ptsTo64 head_inv (.own 1) nxt ∗ ▷ P nxt))) by ac_rfl)).trans ?_
      refine sep_elim_right.trans ?_
      refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))).trans (happK rb3 none hpres3)
      refine Entails.trans ?_ or_intro_l
      rw [hrb3_x0]
      refine pure_intro_sep ⟨hnxt_val.1, hnxt_val.2, hrb3_x1⟩ ?_
      unfold mpscConsumer
      refine Entails.trans (pure_intro_sep hnxt_val .rfl) ?_
      exact entails_of_ac (by ac_rfl)

omit [InConstG Extra (AuthSetUR (BitVec 64 × BitVec 64))] in
/-- Shared continuation adapter stripping `▷` from `mpscTryPop_from_ldar_later`'s postcondition
    given any eliminator `hel : ∀ v, iprop(Aux ∗ ▷ P v) ⊢ |={E, E}=> P v`. -/
private theorem mpscTryPop_strip_later_cont {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {γ : MpscHandle} {qAddr headNode : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra} {rb : AtomSep.MachineRegs}
    {Aux : MtIPropFor Extra}
    (hel : ∀ v : BitVec 64, iprop(Aux ∗ ▷ P v) ⊢ |={E, E}=> P v) :
    iprop(Aux ∗
      (∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
        ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
        ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
          mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ P rb'.x0) ∨
         (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
        wpModeStop m prog stop tid E rb.x30)) ⊢
      iprop(∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
        ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
        ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
          mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ ▷ P rb'.x0) ∨
         (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
        wpModeStop m prog stop tid E rb.x30) := by
  let Post0 : AtomSep.MachineRegs → MtIPropFor Extra := fun rb' =>
    iprop((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
           mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ P rb'.x0) ∨
          (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode))
  let K0 : MtIPropFor Extra :=
    iprop(∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ Post0 rb' -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(Aux ∗ K0) ⊢ _
  refine forall_intro fun rb' => forall_intro fun r' =>
    wand_intro (wand_intro (wand_intro (wand_intro ?_)))
  have happ0 : iprop(K0 ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ regsOwnAt tid rb' ∗
      exclMonAt tid r' ∗ Post0 rb') ⊢ wpModeStop m prog stop tid E rb.x30 := by
    dsimp only [K0]
    refine (sep_mono ((forall_elim rb').trans (forall_elim r')) .rfl).trans ?_
    refine (entails_of_ac (show _ = iprop(
      ((⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ Post0 rb' -∗
        wpModeStop m prog stop tid E rb.x30) ∗ ⌜PreservesCalleeRegs rb rb'⌝) ∗
      regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ Post0 rb') by ac_rfl)).trans ?_
    refine (sep_mono wand_elim_left .rfl).trans ?_
    refine (entails_of_ac (show _ = iprop(
      ((regsOwnAt (Extra := Extra) tid rb' -∗ exclMonAt tid r' -∗ Post0 rb' -∗
        wpModeStop m prog stop tid E rb.x30) ∗ regsOwnAt tid rb') ∗
      exclMonAt tid r' ∗ Post0 rb') by ac_rfl)).trans ?_
    refine (sep_mono wand_elim_left .rfl).trans ?_
    refine (entails_of_ac (show _ = iprop(
      ((exclMonAt (Extra := Extra) tid r' -∗ Post0 rb' -∗
        wpModeStop m prog stop tid E rb.x30) ∗ exclMonAt tid r') ∗ Post0 rb') by ac_rfl)).trans ?_
    exact (sep_mono wand_elim_left .rfl).trans wand_elim_left
  refine (entails_of_ac (show _ = iprop(
    ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
      mpscConsumer (Extra := Extra) γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ ▷ P rb'.x0) ∨
     (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) ∗
    (Aux ∗ K0 ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ regsOwnAt tid rb' ∗ exclMonAt tid r')) by ac_rfl)).trans ?_
  refine sep_or_right.mp.trans (or_elim ?_ ?_)
  · refine wpModeStop_fupd_step (hel rb'.x0)
      (entails_of_ac (show _ = iprop((Aux ∗ ▷ P rb'.x0) ∗
        (K0 ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗
         ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
         mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0)) by ac_rfl)) ?_
    refine (entails_of_ac (show _ = iprop(K0 ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗
      regsOwnAt tid rb' ∗ exclMonAt tid r' ∗
      (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
       mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ P rb'.x0)) by ac_rfl)).trans ?_
    exact (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl or_intro_l)))).trans happ0
  · refine (entails_of_ac (show _ = iprop(Aux ∗
      (K0 ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗
       (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode))) by ac_rfl)).trans ?_
    refine sep_elim_right.trans ?_
    exact (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl or_intro_r)))).trans happ0

/-- **Mode-polymorphic non-blocking single-consumer `tryPop` (`_later` variant)**.
    Works in both `.tot` and `.div` for arbitrary (possibly non-timeless) `P`; on a successful
    pop (`rb'.x0 ≠ 0#64`), advances `mpscConsumer γ qAddr rb'.x0`, recycles the old stub
    `ptsTo64 headNode (.own 1) rb'.x0` (`rb'.x1 = headNode`), and delivers `▷ P rb'.x0`. -/
public theorem mpscQueue_tryPop_later {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : MpscHandle} {qAddr headNode popPc : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra}
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = qAddr) :
    iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
          isMpscQueue N γ qAddr P ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          mpscConsumer γ qAddr headNode ∗
          (∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
              mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ ▷ P rb'.x0) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E popPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
      ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
        mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ ▷ P rb'.x0) ∨
       (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
      isMpscQueue N γ qAddr P ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      mpscConsumer γ qAddr headNode ∗ K) ⊢ _
  unfold isMpscQueue mpscConsumer
  refine (entails_of_ac (show _ = iprop(mtCpuLse (Extra := Extra) ∗
    (⌜qAddr.toNat % 8 = 0⌝ ∗ ⌜mpscNodeValid headNode⌝ ∗
    (codeWords (Extra := Extra) popPc mpscTryPopWords ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗
     erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
     ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K))) by ac_rfl)).trans ?_
  refine sep_elim_right.trans ?_
  refine pure_elim_sep_l fun _ => pure_elim_sep_l fun hhead_val => ?_
  let rb1 := rb.writeReg64 .x1 headNode
  refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 qAddr (.own 1) headNode ∗
    (inv N.mask (mpscQueueInv γ qAddr P) ∗ exclMonAt tid r ∗ ghostHalf γ.head headNode ∗ K)) by ac_rfl)).trans ?_
  refine step_ldr64_at (i := 0) halign rfl (by bv_omega)
    (by decide : Arm64.decode 0xf9400001#32 = some (.ldr .W64 .W64 false .x1 (.Offset .x0 0#64)))
    (by decide) (by simp [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr, hx0]) ?_
  have hrest := mpscTryPop_from_ldar_later (Extra := Extra) (m := m) (prog := prog)
    (stop := stop) (tid := tid) (γ := γ) (qAddr := qAddr) (headNode := headNode) (P := P) (r := r)
    halign hsub (preservesCalleeRegs_writeReg64_x1 rb headNode)
    (by simpa [rb1, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr] using hx0)
    (by rfl : rb1.x1 = headNode) hhead_val
  exact (entails_of_ac (by dsimp only [K]; ac_rfl)).trans hrest

/-- **Mode-polymorphic non-blocking single-consumer `tryPop` (`_timeless` variant)**.
    For timeless payload predicates `[∀ v, Timeless (P v)]`, strips `▷` directly in any
    `m : WpMode` without consuming any later credit `£ 1`. -/
public theorem mpscQueue_tryPop_timeless {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : MpscHandle} {qAddr headNode popPc : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (P v)]
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = qAddr) :
    iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
          isMpscQueue N γ qAddr P ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          mpscConsumer γ qAddr headNode ∗
          (∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
              mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ P rb'.x0) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E popPc := by
  refine Entails.trans ?_
    (mpscQueue_tryPop_later (γ := γ) (headNode := headNode) (P := P) (r := r) halign hsub hx0)
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_)))))
  refine emp_sep.mpr.trans ?_
  exact mpscTryPop_strip_later_cont (Aux := iprop(emp)) fun v =>
    fupd_timeless_elim (A := P v) (R := iprop(emp)) sep_comm.mp (sep_elim_left.trans Iris.fupd_intro)

/-- **Mode-polymorphic non-blocking single-consumer `tryPop` (`_lc` variant)**.
    For arbitrary (possibly non-timeless) `P` in any `m : WpMode`, consumes one later credit
    `£ 1` to deliver `P rb'.x0` without `▷` on a successful pop. -/
public theorem mpscQueue_tryPop_lc {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : MpscHandle} {qAddr headNode popPc : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra}
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = qAddr) :
    iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
          isMpscQueue N γ qAddr P ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          mpscConsumer γ qAddr headNode ∗
          (£ 1 : MtIPropFor Extra) ∗
          (∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
              mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ P rb'.x0) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E popPc := by
  refine Entails.trans ?_
    (mpscQueue_tryPop_later (γ := γ) (headNode := headNode) (P := P) (r := r) halign hsub hx0)
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_)))))
  exact mpscTryPop_strip_later_cont (Aux := iprop((£ 1 : MtIPropFor Extra)))
    fun v => lc_elim_later_fupd E (P v)

/-- **Non-blocking single-consumer `tryPop` in `.div` mode (`wpStop`, zero caller `£ 1`)**.
    The initial `LDR x1, [x0, #0]` automatically mints a `£ 1` later credit, so arbitrary
    (possibly non-timeless) `P rb'.x0` is delivered without `▷` and with zero caller credits. -/
public theorem mpscQueue_tryPop {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : MpscHandle} {qAddr headNode popPc : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra}
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = qAddr) :
    iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
          isMpscQueue N γ qAddr P ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          mpscConsumer γ qAddr headNode ∗
          (∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
              mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ P rb'.x0) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E popPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
      ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
        mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ P rb'.x0) ∨
       (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
      wpStop prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
      isMpscQueue N γ qAddr P ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      mpscConsumer γ qAddr headNode ∗ K) ⊢ _
  unfold isMpscQueue mpscConsumer
  refine (entails_of_ac (show _ = iprop(mtCpuLse (Extra := Extra) ∗
    (⌜qAddr.toNat % 8 = 0⌝ ∗ ⌜mpscNodeValid headNode⌝ ∗
    (codeWords (Extra := Extra) popPc mpscTryPopWords ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗
     erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
     ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K))) by ac_rfl)).trans ?_
  refine sep_elim_right.trans ?_
  refine pure_elim_sep_l fun _ => pure_elim_sep_l fun hhead_val => ?_
  let rb1 := rb.writeReg64 .x1 headNode
  refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 qAddr (.own 1) headNode ∗
    (inv N.mask (mpscQueueInv γ qAddr P) ∗ exclMonAt tid r ∗ ghostHalf γ.head headNode ∗ K)) by ac_rfl)).trans ?_
  refine step_ldr64_lc_at (i := 0) halign rfl (by bv_omega)
    (by decide : Arm64.decode 0xf9400001#32 = some (.ldr .W64 .W64 false .x1 (.Offset .x0 0#64)))
    (by decide) (by simp [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr, hx0]) ?_
  rw [← wpModeStop_div]
  refine Entails.trans ?_
    (mpscTryPop_from_ldar_later (Extra := Extra) (m := .div) (γ := γ) (qAddr := qAddr) (headNode := headNode)
      (P := P) (r := r) halign hsub (preservesCalleeRegs_writeReg64_x1 rb headNode)
      (by simpa [rb1, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr] using hx0)
      rfl hhead_val)
  refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscTryPopWords ∗
    inv N.mask (mpscQueueInv γ qAddr P) ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
    ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗
    ((£ 1 : MtIPropFor Extra) ∗ K)) by ac_rfl)).trans ?_
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))
  have hK : K = iprop(∀ (rb' : AtomSep.MachineRegs) (r' : ExclRes),
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
      ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
        mpscConsumer γ qAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ P rb'.x0) ∨
       (⌜rb'.x0 = 0#64⌝ ∗ mpscConsumer γ qAddr headNode)) -∗
      wpModeStop .div prog stop tid E rb.x30) := by
    simp only [K, wpModeStop_div]
  rw [hK]
  exact mpscTryPop_strip_later_cont (m := .div) (Aux := iprop((£ 1 : MtIPropFor Extra)))
    fun v => lc_elim_later_fupd E (P v)

/-- **Spinning single-consumer `pop` in `.div` mode (`mpscPopWords`, 6 insns, zero caller `£ 1`)**.
    Spins via Löb induction until a linked successor arrives, advances `mpscConsumer γ qAddr rb'.x0`,
    returns the recycled old stub (`rb'.x1 = headNode`, `ptsTo64 headNode (.own 1) rb'.x0`), and
    delivers arbitrary (possibly non-timeless) payload `P rb'.x0` without `▷`. -/
public theorem mpscQueue_pop {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : MpscHandle} {qAddr headNode popPc : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra}
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = qAddr) :
    iprop(codeWords (Extra := Extra) popPc mpscPopWords ∗
          isMpscQueue N γ qAddr P ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          mpscConsumer γ qAddr headNode ∗
          (∀ rb' : AtomSep.MachineRegs,
            ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧
              rb'.x1 = headNode⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            mpscConsumer γ qAddr rb'.x0 -∗ ptsTo64 headNode (.own 1) rb'.x0 -∗ P rb'.x0 -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E popPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧
        rb'.x1 = headNode⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      mpscConsumer γ qAddr rb'.x0 -∗ ptsTo64 headNode (.own 1) rb'.x0 -∗ P rb'.x0 -∗
      wpStop prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) popPc mpscPopWords ∗
      isMpscQueue N γ qAddr P ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      mpscConsumer γ qAddr headNode ∗ K) ⊢ _
  unfold isMpscQueue mpscConsumer
  refine (entails_of_ac (show _ = iprop(mtCpuLse (Extra := Extra) ∗
    (⌜qAddr.toNat % 8 = 0⌝ ∗ ⌜mpscNodeValid headNode⌝ ∗
    (codeWords (Extra := Extra) popPc mpscPopWords ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗
     erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
     ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K))) by ac_rfl)).trans ?_
  refine sep_elim_right.trans ?_
  refine pure_elim_sep_l fun _ => pure_elim_sep_l fun hhead_val => ?_
  -- Step 1 (+0x00): LDR x1, [x0, #0]  (mints `£ 1` for the spin loop)
  let rb1 := rb.writeReg64 .x1 headNode
  refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscPopWords ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 qAddr (.own 1) headNode ∗
    (inv N.mask (mpscQueueInv γ qAddr P) ∗ exclMonAt tid r ∗ ghostHalf γ.head headNode ∗ K)) by ac_rfl)).trans ?_
  refine step_ldr64_lc_at (i := 0) halign rfl (by bv_omega)
    (by decide : Arm64.decode 0xf9400001#32 = some (.ldr .W64 .W64 false .x1 (.Offset .x0 0#64)))
    (by decide) (by simp [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr, hx0]) ?_
  -- Spin loop invariant at `popPc + 4#64` (`LDAR x2, [x1, #0]`).
  let loopP : AtomSep.MachineRegs → MtIPropFor Extra := fun rb_l =>
    iprop(⌜PreservesCalleeRegs rb rb_l ∧ rb_l.x0 = qAddr ∧ rb_l.x1 = headNode⌝ ∗
          (£ 1 : MtIPropFor Extra) ∗
          codeWords popPc mpscPopWords ∗
          inv N.mask (mpscQueueInv γ qAddr P) ∗
          erasedTrace ∗
          regsOwnAt tid rb_l ∗
          exclMonAt tid r ∗
          ghostHalf γ.head headNode ∗
          ptsTo64 qAddr (.own 1) headNode ∗ K)
  have hloop : ∀ rb_l : AtomSep.MachineRegs, loopP rb_l ⊢ wpStop prog stop tid E (popPc + 4#64) := by
    refine wpStop_loeb_at (P := loopP) fun rb_l => ?_
    let IH : MtIPropFor Extra :=
      iprop(∀ y : AtomSep.MachineRegs, loopP y -∗ wpStop prog stop tid E (popPc + 4#64))
    change iprop(▷ IH ∗ loopP rb_l) ⊢ _
    dsimp only [loopP]
    refine (entails_of_ac (show _ = iprop(
      ⌜PreservesCalleeRegs rb rb_l ∧ rb_l.x0 = qAddr ∧ rb_l.x1 = headNode⌝ ∗
      (▷ IH ∗ (£ 1 : MtIPropFor Extra) ∗ codeWords popPc mpscPopWords ∗
       inv N.mask (mpscQueueInv γ qAddr P) ∗ erasedTrace ∗
       regsOwnAt tid rb_l ∗ exclMonAt tid r ∗
       ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K)) by ac_rfl)).trans ?_
    refine pure_elim_sep_l fun ⟨hpres_l, hx0_l, hx1_l⟩ => ?_
    -- Shared retry path at `popPc + 8#64` with `x2 = 0#64`: `CBZ x2, -4` strips `▷ IH` and mints `£ 1`.
    have hretry :
        iprop(▷ IH ∗ codeWords (Extra := Extra) popPc mpscPopWords ∗ erasedTrace ∗
              regsOwnAt tid (rb_l.writeReg64 .x2 0#64) ∗
              (inv N.mask (mpscQueueInv γ qAddr P) ∗ exclMonAt tid r ∗
               ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K)) ⊢
          wpStop prog stop tid E (popPc + 8#64) := by
      let rb_next := rb_l.writeReg64 .x2 0#64
      have heval_cbz : evalPureWord? (popPc + 8#64) 0xb4ffffe2#32 rb_next =
          some (popPc + 4#64, rb_next) := by
        rw [eval_cbz_x2_neg4]
        have hx2_0 : rb_next.x2 = 0#64 := rfl
        have hpc_back : popPc + 8#64 + (-4#64) = popPc + 4#64 := by bv_omega
        rw [hx2_0, hpc_back]; rfl
      refine step_pure_later_at (i := 2) (add8_mod4 halign) rfl (by bv_omega) heval_cbz ?_
      have hnext_wf : PreservesCalleeRegs rb rb_next ∧ rb_next.x0 = qAddr ∧ rb_next.x1 = headNode :=
        ⟨hpres_l.trans (preservesCalleeRegs_writeReg64_x2 rb_l 0#64),
         by simpa [rb_next, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr] using hx0_l,
         by simpa [rb_next, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr] using hx1_l⟩
      refine (entails_of_ac (show _ = iprop(IH ∗
        ((£ 1 : MtIPropFor Extra) ∗ codeWords popPc mpscPopWords ∗
         inv N.mask (mpscQueueInv γ qAddr P) ∗ erasedTrace ∗
         regsOwnAt tid rb_next ∗ exclMonAt tid r ∗
         ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K)) by ac_rfl)).trans ?_
      refine (sep_mono (forall_elim rb_next) (pure_intro_sep hnext_wf .rfl)).trans ?_
      exact wand_elim_left
    -- Open `mpscQueueInv` with `wpStop_step_inv_lc` (consumes `£ 1`, exposes `mpscQueueInv` without `▷`).
    refine wpStop_step_inv_lc hsub
      (by
        refine (entails_of_ac (show _ = iprop(inv N.mask (mpscQueueInv (Extra := Extra) γ qAddr P) ∗
          ((£ 1 : MtIPropFor Extra) ∗ ▷ IH ∗ codeWords popPc mpscPopWords ∗ erasedTrace ∗
           regsOwnAt tid rb_l ∗ exclMonAt tid r ∗
           ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K)) by ac_rfl)).trans ?_
        exact (sep_mono (dup_pers _) .rfl).trans (entails_of_ac (show _ = iprop(
          inv N.mask (mpscQueueInv (Extra := Extra) γ qAddr P) ∗
          (£ 1 : MtIPropFor Extra) ∗
          (inv N.mask (mpscQueueInv γ qAddr P) ∗ ▷ IH ∗ codeWords popPc mpscPopWords ∗
           erasedTrace ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r ∗
           ghostHalf γ.head headNode ∗ ptsTo64 qAddr (.own 1) headNode ∗ K)) by ac_rfl))) ?_
    refine (sep_mono (by unfold mpscQueueInv; exact .rfl) .rfl).trans ?_
    refine sep_exists_right.mp.trans (exists_elim fun head_inv => ?_)
    refine sep_exists_right.mp.trans (exists_elim fun entries => ?_)
    refine (entails_of_ac (show _ = iprop(⌜mpscChainWf head_inv entries⌝ ∗
      (ghostHalf (Extra := Extra) γ.head head_inv ∗ ghostHalf γ.head headNode) ∗
      (setAuth γ.links (mpscPendingLinks head_inv entries) ∗
       ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv entries) ∗
       mpscLinks head_inv entries ∗ mpscPayloads P entries ∗
       ▷ IH ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗
       codeWords popPc mpscPopWords ∗ erasedTrace ∗
       regsOwnAt tid rb_l ∗ exclMonAt tid r ∗
       ptsTo64 qAddr (.own 1) headNode ∗ K)) by ac_rfl)).trans ?_
    refine pure_elim_sep_l fun hwf => ?_
    refine persist_extract_pure (ghostHalf_agree γ.head head_inv headNode) fun hhead_eq => ?_
    subst hhead_eq
    have hpc2 : popPc + 4#64 + 4#64 = popPc + 8#64 := by bv_omega
    cases entries with
    | nil =>
      refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscPopWords ∗
        erasedTrace ∗ regsOwnAt tid rb_l ∗ ptsTo64 head_inv (.own 1) 0#64 ∗
        (ghostHalf γ.head head_inv ∗ ghostHalf γ.head head_inv ∗
         setAuth γ.links (mpscPendingLinks head_inv []) ∗
         ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv []) ∗
         mpscPayloads P [] ∗ ▷ IH ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗
         exclMonAt tid r ∗ ptsTo64 qAddr (.own 1) head_inv ∗ K)) by
        simp only [mpscLinks]; ac_rfl)).trans ?_
      refine step_ldar64_in_inv (i := 1) (add4_mod4 halign) rfl (by bv_omega)
        (by decide : Arm64.decode 0xc8dffc22#32 = some (.ldarStlr .W64 true .x1 .x2))
        (by decide) (by simpa [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr] using hx1_l)
        hhead_val.2 ?_
      rw [hpc2, threadContOf_runnable]
      refine Entails.trans ?_ Iris.fupd_intro
      refine (entails_of_ac (show _ = iprop(
        (ghostHalf (Extra := Extra) γ.head head_inv ∗
         setAuth γ.links (mpscPendingLinks head_inv []) ∗
         ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv []) ∗
         mpscLinks head_inv [] ∗ mpscPayloads P []) ∗
        (▷ IH ∗ codeWords popPc mpscPopWords ∗ erasedTrace ∗
         regsOwnAt tid (rb_l.writeReg64 .x2 0#64) ∗
         (inv N.mask (mpscQueueInv γ qAddr P) ∗ exclMonAt tid r ∗
          ghostHalf γ.head head_inv ∗ ptsTo64 qAddr (.own 1) head_inv ∗ K))) by
        simp only [mpscLinks]; ac_rfl)).trans ?_
      exact sep_mono (close_mpscInv hwf) hretry
    | cons hd rest =>
      rcases hd with ⟨nxt, linked⟩
      cases linked with
      | false =>
        refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscPopWords ∗
          erasedTrace ∗ regsOwnAt tid rb_l ∗ ptsTo64 head_inv (.own 1) 0#64 ∗
          (mpscLinks nxt rest ∗ ghostHalf γ.head head_inv ∗ ghostHalf γ.head head_inv ∗
           setAuth γ.links (mpscPendingLinks head_inv ((nxt, false) :: rest)) ∗
           ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv ((nxt, false) :: rest)) ∗
           mpscPayloads P ((nxt, false) :: rest) ∗ ▷ IH ∗
           inv N.mask (mpscQueueInv γ qAddr P) ∗ exclMonAt tid r ∗
           ptsTo64 qAddr (.own 1) head_inv ∗ K)) by simp only [mpscLinks]; ac_rfl)).trans ?_
        refine step_ldar64_in_inv (i := 1) (add4_mod4 halign) rfl (by bv_omega)
          (by decide : Arm64.decode 0xc8dffc22#32 = some (.ldarStlr .W64 true .x1 .x2))
          (by decide) (by simpa [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr] using hx1_l)
          hhead_val.2 ?_
        rw [hpc2, threadContOf_runnable]
        refine Entails.trans ?_ Iris.fupd_intro
        refine (entails_of_ac (show _ = iprop(
          (ghostHalf (Extra := Extra) γ.head head_inv ∗
           setAuth γ.links (mpscPendingLinks head_inv ((nxt, false) :: rest)) ∗
           ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast head_inv ((nxt, false) :: rest)) ∗
           mpscLinks head_inv ((nxt, false) :: rest) ∗
           mpscPayloads P ((nxt, false) :: rest)) ∗
          (▷ IH ∗ codeWords popPc mpscPopWords ∗ erasedTrace ∗
           regsOwnAt tid (rb_l.writeReg64 .x2 0#64) ∗
           (inv N.mask (mpscQueueInv γ qAddr P) ∗ exclMonAt tid r ∗
            ghostHalf γ.head head_inv ∗ ptsTo64 qAddr (.own 1) head_inv ∗ K))) by
          simp only [mpscLinks]; ac_rfl)).trans ?_
        exact sep_mono (close_mpscInv hwf) hretry
      | true =>
        obtain ⟨hwf_rest, hnxt_val⟩ := mpscChainWf_tail hwf
        refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscPopWords ∗
          erasedTrace ∗ regsOwnAt tid rb_l ∗ ptsTo64 head_inv (.own 1) nxt ∗
          (mpscLinks nxt rest ∗ ghostHalf γ.head head_inv ∗ ghostHalf γ.head head_inv ∗
           setAuth γ.links (mpscPendingLinks nxt rest) ∗
           ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast nxt rest) ∗
           P nxt ∗ mpscPayloads P rest ∗ ▷ IH ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗
           exclMonAt tid r ∗ ptsTo64 qAddr (.own 1) head_inv ∗ K)) by
          simp only [mpscLinks, mpscPayloads, mpscPendingLinks, mpscChainLast]; ac_rfl)).trans ?_
        refine step_ldar64_in_inv (i := 1) (add4_mod4 halign) rfl (by bv_omega)
          (by decide : Arm64.decode 0xc8dffc22#32 = some (.ldarStlr .W64 true .x1 .x2))
          (by decide) (by simpa [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr] using hx1_l)
          hhead_val.2 ?_
        rw [hpc2, threadContOf_runnable]
        refine fupd_bupd_step (ghostHalf_update (Extra := Extra) γ.head head_inv head_inv nxt)
          (entails_of_ac (show _ = iprop(
            (ghostHalf (Extra := Extra) γ.head head_inv ∗ ghostHalf γ.head head_inv) ∗
            (regsOwnAt tid (rb_l.writeReg64 .x2 nxt) ∗ ptsTo64 head_inv (.own 1) nxt ∗
             mpscLinks nxt rest ∗ setAuth γ.links (mpscPendingLinks nxt rest) ∗
             ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast nxt rest) ∗
             P nxt ∗ mpscPayloads P rest ∗ ▷ IH ∗ inv N.mask (mpscQueueInv γ qAddr P) ∗
             exclMonAt tid r ∗ ptsTo64 qAddr (.own 1) head_inv ∗
             codeWords popPc mpscPopWords ∗ erasedTrace ∗ K)) by ac_rfl)) ?_
        refine Entails.trans ?_ Iris.fupd_intro
        refine (entails_of_ac (show _ = iprop(
          (ghostHalf (Extra := Extra) γ.head nxt ∗
           setAuth γ.links (mpscPendingLinks nxt rest) ∗
           ptsTo64 (qAddr + 8#64) (.own 1) (mpscChainLast nxt rest) ∗
           mpscLinks nxt rest ∗ mpscPayloads P rest) ∗
          ((▷ IH ∗ inv N.mask (mpscQueueInv γ qAddr P)) ∗
           (codeWords popPc mpscPopWords ∗ erasedTrace ∗
            regsOwnAt tid (rb_l.writeReg64 .x2 nxt) ∗
            (exclMonAt tid r ∗ ghostHalf γ.head nxt ∗ ptsTo64 qAddr (.own 1) head_inv ∗
             ptsTo64 head_inv (.own 1) nxt ∗ P nxt ∗ K)))) by ac_rfl)).trans ?_
        refine sep_mono (close_mpscInv hwf_rest) (sep_elim_right.trans ?_)
        -- Step 3 (+0x08): CBZ x2, -4 (not taken since `nxt ≠ 0#64`)
        let rb2 := rb_l.writeReg64 .x2 nxt
        let rb3 := rb2.writeReg64 .x0 nxt
        have heval_cbz : evalPureWord? (popPc + 8#64) 0xb4ffffe2#32 rb2 =
            some (popPc + 12#64, rb2) := by
          rw [eval_cbz_x2_neg4]
          have hx2_nxt : rb2.x2 = nxt := rfl
          have hne : (nxt == 0#64) = false := beq_false_of_ne hnxt_val.1
          have hpc_ft : popPc + 8#64 + 4#64 = popPc + 12#64 := by bv_omega
          simp [hx2_nxt, hne, hpc_ft]
        rw [← wpModeStop_div]
        refine step_pure_at (m := .div) (i := 2) (add8_mod4 halign) rfl (by bv_omega) heval_cbz ?_
        -- Step 4 (+0x0c): STR x2, [x0, #0]  (q.head := nxt)
        refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscPopWords ∗
          erasedTrace ∗ regsOwnAt tid rb2 ∗ exclMonAt tid r ∗ ptsTo64 qAddr (.own 1) head_inv ∗
          (ghostHalf γ.head nxt ∗ ptsTo64 head_inv (.own 1) nxt ∗ P nxt ∗ K)) by ac_rfl)).trans ?_
        refine step_str64_at (m := .div) (i := 3) (add12_mod4 halign) rfl (by bv_omega)
          (by decide : Arm64.decode 0xf9000002#32 = some (.str .W64 .x2 (.Offset .x0 0#64)))
          (by decide)
          (by simp [rb2, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.writeReg64,
            AtomSep.MachineRegs.readGpr, AtomSep.MachineRegs.writeGpr, hx0_l]) ?_
        have hrb2_x2 : rb2.readReg64 .x2 = nxt := rfl
        have hpc4 : popPc + 12#64 + 4#64 = popPc + 16#64 := by bv_omega
        rw [hrb2_x2, hpc4]
        -- Step 5 (+0x10): MOV x0, x2  (x0 := nxt, x1 = head_inv)
        have heval_mov : evalPureWord? (popPc + 16#64) 0xaa0203e0#32 rb2 =
            some (popPc + 20#64, rb3) := by
          rw [eval_mov_x0_x2]
          have hx2_nxt : rb2.x2 = nxt := rfl
          have hpc5 : popPc + 16#64 + 4#64 = popPc + 20#64 := by bv_omega
          rw [hx2_nxt, hpc5]
        refine (entails_of_ac (show _ = iprop(codeWords (Extra := Extra) popPc mpscPopWords ∗
          erasedTrace ∗ regsOwnAt tid rb2 ∗
          (exclMonAt tid none ∗ ptsTo64 qAddr (.own 1) nxt ∗
           ghostHalf γ.head nxt ∗ ptsTo64 head_inv (.own 1) nxt ∗ P nxt ∗ K)) by ac_rfl)).trans ?_
        refine step_pure_at (m := .div) (i := 4) (add16_mod4 halign) rfl (by bv_omega) heval_mov ?_
        -- Step 6 (+0x14): RET
        have hpres3 : PreservesCalleeRegs rb rb3 :=
          (hpres_l.trans (preservesCalleeRegs_writeReg64_x2 rb_l nxt)).trans
            (preservesCalleeRegs_writeReg64_x0 rb2 nxt)
        refine step_pure_at (m := .div) (i := 5) (add20_mod4 halign) rfl (by bv_omega)
          (by rw [eval_ret, hpres3.x30_eq]) ?_
        rw [wpModeStop_div]
        have hrb3_x0 : rb3.x0 = nxt := rfl
        have hrb3_x1 : rb3.x1 = head_inv := by
          simpa [rb3, rb2, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr] using hx1_l
        have hpost_pure : PreservesCalleeRegs rb rb3 ∧ rb3.x0 ≠ 0#64 ∧
            rb3.x0.toNat % 8 = 0 ∧ rb3.x1 = head_inv :=
          ⟨hpres3, hrb3_x0 ▸ hnxt_val.1, hrb3_x0 ▸ hnxt_val.2, hrb3_x1⟩
        refine (entails_of_ac (show _ = iprop((codeWords (Extra := Extra) popPc mpscPopWords ∗
          erasedTrace) ∗ (K ∗ regsOwnAt tid rb3 ∗ exclMonAt tid none ∗
          (ghostHalf γ.head nxt ∗ ptsTo64 qAddr (.own 1) nxt) ∗
          ptsTo64 head_inv (.own 1) nxt ∗ P nxt)) by ac_rfl)).trans ?_
        refine sep_elim_right.trans ?_
        dsimp only [K]
        refine (sep_mono (forall_elim rb3) .rfl).trans ?_
        refine (sep_mono ((pure_intro_sep hpost_pure .rfl).trans
          (sep_comm.mp.trans wand_elim_left)) .rfl).trans ?_
        refine (entails_of_ac (show _ = iprop(
          ((regsOwnAt (Extra := Extra) tid rb3 -∗ exclMonAt tid none -∗
            mpscConsumer γ qAddr rb3.x0 -∗ ptsTo64 head_inv (.own 1) rb3.x0 -∗
            P rb3.x0 -∗ wpStop prog stop tid E rb.x30) ∗ regsOwnAt tid rb3) ∗
          exclMonAt tid none ∗ (ghostHalf γ.head nxt ∗ ptsTo64 qAddr (.own 1) nxt) ∗
          ptsTo64 head_inv (.own 1) nxt ∗ P nxt) by ac_rfl)).trans ?_
        refine (sep_mono wand_elim_left .rfl).trans ?_
        refine (entails_of_ac (show _ = iprop(
          ((exclMonAt (Extra := Extra) tid none -∗
            mpscConsumer γ qAddr rb3.x0 -∗ ptsTo64 head_inv (.own 1) rb3.x0 -∗
            P rb3.x0 -∗ wpStop prog stop tid E rb.x30) ∗ exclMonAt tid none) ∗
          (ghostHalf γ.head nxt ∗ ptsTo64 qAddr (.own 1) nxt) ∗
          ptsTo64 head_inv (.own 1) nxt ∗ P nxt) by ac_rfl)).trans ?_
        refine (sep_mono wand_elim_left .rfl).trans ?_
        rw [hrb3_x0]
        refine (entails_of_ac (show _ = iprop(
          ((mpscConsumer (Extra := Extra) γ qAddr nxt -∗ ptsTo64 head_inv (.own 1) nxt -∗
            P nxt -∗ wpStop prog stop tid E rb.x30) ∗
           (ghostHalf γ.head nxt ∗ ptsTo64 qAddr (.own 1) nxt)) ∗
          ptsTo64 head_inv (.own 1) nxt ∗ P nxt) by ac_rfl)).trans ?_
        refine (sep_mono (sep_mono .rfl (by unfold mpscConsumer; exact pure_intro_sep hnxt_val .rfl) |>.trans wand_elim_left) .rfl).trans ?_
        refine (entails_of_ac (show _ = iprop(
          ((ptsTo64 (Extra := Extra) head_inv (.own 1) nxt -∗ P nxt -∗
            wpStop prog stop tid E rb.x30) ∗ ptsTo64 head_inv (.own 1) nxt) ∗ P nxt) by ac_rfl)).trans ?_
        exact (sep_mono wand_elim_left .rfl).trans wand_elim_left
  -- Enter the loop at `rb1 = rb.writeReg64 .x1 headNode`.
  have hrb1_wf : PreservesCalleeRegs rb rb1 ∧ rb1.x0 = qAddr ∧ rb1.x1 = headNode :=
    ⟨preservesCalleeRegs_writeReg64_x1 rb headNode,
     by simpa [rb1, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr] using hx0, rfl⟩
  refine Entails.trans ?_ (hloop rb1)
  dsimp only [loopP]
  refine pure_intro_sep hrb1_wf ?_
  exact entails_of_ac (by ac_rfl)

end Operations

end ProofLib.Arm64.Concurrent.Lib
