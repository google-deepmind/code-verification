/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

import ProofLib.Arm64.Core.MtAdequacyUnified
import ProofLib.Arm64.Core.MtWpUnified
import ProofLib.Arm64.Core.MtWorld
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Arm64.Core.MtInvariants
import ProofLib.Arm64.Core.MtCameras
import ProofLib.Arm64.Core.MtCoreBridge
import Iris.BI.DerivedLaws

/-!
# End-to-End Unified Iris-ARM64 OOM, CPS Call, & Constant-Time Tests

Untrusted regression suite (`Role::Test`, zero Iris/`ProofLib` in public signatures):
1. OOM policies (`single_twp_outcome_adequacy`): `oom_policy_strict`, `oom_policy_tolerant`, `oom_policy_prefix_safe`.
2. CPS `EntryCallOk` (`entryCallOk_adequacy`): `add_leaf_entryCallOk`.
3. Constant-time `EntryCallCt` (`entryCallCt_adequacy`): `ct_xor_add_entryCallCt`.
-/

set_option autoImplicit false
local stepindex Nat
open AsmCore AsmCore.Process Arm64 Arm64.Process AtomSep AtomSep.MtIris Iris Iris.OFE Iris.ORA Iris.UORA Iris.BI

namespace ProofLib.Arm64.Testing.Concurrency

/-! ## Section 0: BI Helpers & AArch64 Encodings -/

local instance {Extra : Nat → Iris.GFunctor} : Std.Associative (α := MtIPropFor Extra) Iris.BI.BIBase.sep := ⟨fun _ _ _ => Iris.BI.BiEntails.to_eq Iris.BI.sep_assoc⟩
local instance {Extra : Nat → Iris.GFunctor} : Std.Commutative (α := MtIPropFor Extra) Iris.BI.BIBase.sep := ⟨fun _ _ => Iris.BI.BiEntails.to_eq Iris.BI.sep_comm⟩
private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := h ▸ .rfl
private theorem bupd_frame_l {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} : iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
  Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))
private theorem bupd_sep {Extra : Nat → Iris.GFunctor} {P P' Q Q' : MtIPropFor Extra} (h1 : P ⊢ |==> P') (h2 : Q ⊢ |==> Q') : iprop(P ∗ Q) ⊢ |==> iprop(P' ∗ Q') :=
  (Iris.BI.sep_mono h1 h2).trans (Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono bupd_frame_l).trans Iris.BIUpdate.trans))
private theorem coPset_empty_sub (E : CoPset) : (∅ : CoPset) ⊆ E := fun _ h => False.elim (CoPset.mem_empty h)
private theorem fupd_drop_mask {Extra : Nat → Iris.GFunctor} {E : CoPset} {P : MtIPropFor Extra} : P ⊢ |={E, ∅}=> P :=
  (Iris.BI.wand_intro Iris.BI.sep_elim_left).trans (MtIris.fupd_mask_intro (coPset_empty_sub E))

private def demoBase : BitVec 64 := 0x10000#64
private def movzX0_42Word : BitVec 32 := 0xd2800540#32
private def movzX8_94Word : BitVec 32 := 0xd2800bc8#32
private def svc0Word      : BitVec 32 := 0xd4000001#32
private def addX0X0X1Word : BitVec 32 := 0x8b010000#32
private def eorX0X0X2Word : BitVec 32 := 0xca020000#32
private def retX30Word    : BitVec 32 := 0xd65f03c0#32
private theorem dec_movzX0_42 : Arm64.decode movzX0_42Word = some (.moveWide .W64 .MOVZ (.gpr 0#5) 42#16 0) := by decide
private theorem dec_movzX8_94 : Arm64.decode movzX8_94Word = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0) := by decide
private theorem dec_svc0      : Arm64.decode svc0WordU     = some (.system false 0#16) := by decide
private theorem dec_addX0X0X1 : Arm64.decode addX0X0X1Word = some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) := by decide
private theorem dec_eorX0X0X2 : Arm64.decode eorX0X0X2Word = some (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) := by decide
private theorem dec_retX30    : Arm64.decode retX30Word    = some (.ret (.gpr 30#5)) := by decide
private def demoBytes (words : List (BitVec 32)) : List (BitVec 8) := words.flatMap fun w => [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-! ## Section 1: Trusted Public Specifications & Initial States -/

public def mkOomDemoState (words : List (BitVec 32)) (regs0 : RegFile) (stdoutPrefix : List (BitVec 8)) (physAvail : Nat) : Arm64.State :=
  let bs := words.flatMap fun w => [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]
  { regs := regs0, vregs := VRegFile.empty, sp := 0x40000#64, pc := 0x10000#64, pstate := PState.zero,
    mem := Mem.ofFn (fun a => if h : (a - 0x10000#64).toNat < bs.length then bs[(a - 0x10000#64).toNat]'h else 0#8)
      (fun a => if (a - 0x10000#64).toNat < bs.length then some Perm.rx else none),
    tpidrEl0 := 0#64, fpsr := 0#32, dit := false, exclFails := [], sve := SveState.empty, status := .Running,
    os := { ({} : LinuxOsState) with
      fs := initFsState {},
      trace := stdoutPrefix.map (TraceEvent.writeByte .stdout), physMemAvail := physAvail } }
public def exit42InitState : Arm64.State := mkOomDemoState [movzX0_42Word, movzX8_94Word, svc0Word] RegFile.empty [] 0
public def mmapOomRegs : RegFile := ((((RegFile.empty.write 1#5 (1#64 <<< 48)).write 2#5 3#64).write 3#5 0x22#64).write 5#5 0#64).write 8#5 222#64
public def mmapOomInitState (stdoutPrefix : List (BitVec 8)) (physAvail : Nat) : Arm64.State := mkOomDemoState [svc0Word] mmapOomRegs stdoutPrefix physAvail
public def codeWordsAt (m : Memory) (base : BitVec 64) (words : List (BitVec 32)) : Prop :=
  let bs := words.flatMap fun w => [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]
  ∀ (i : Nat) (hi : i < bs.length), let a := base + BitVec.ofNat 64 i; m.perm a = some Perm.rx ∧ m.metaReadable a = true ∧ m.read8 a = bs[i]'hi
public def addLeafPre (entry a b : BitVec 64) (ms : MtState) : Prop :=
  entry.toNat % 4 = 0 ∧ entry.toNat + 8 < 2 ^ 64 ∧ ∃ s0 : Arm64.State, ms = MtState.ofSingle s0 ∧ s0.regs.read 0#5 = a ∧ s0.regs.read 1#5 = b ∧
    (∀ addr, (s0.mem.perm addr).mapped = true → addr.toNat < USER_VA_LIMIT) ∧ (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
    (s0.os.sigPending &&& ~~~SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {} ∧ s0.fpcr = 0#32 ∧ s0.sve.pendingMovprfx = none ∧ codeWordsAt s0.mem entry [addX0X0X1Word, retX30Word] ∧
    (∀ i < 8, s0.icache (entry + BitVec.ofNat 64 i) = .synced)
public def addLeafPost (a b : BitVec 64) (ms0 msf : MtState) (_tr : List Arm64.Effect) : Prop :=
  ∃ ts0 tsf, ms0.threads mainTid = some ts0 ∧ msf.threads mainTid = some tsf ∧ tsf.regs.read 0#5 = a + b ∧ tsf.regs.read 30#5 = ts0.regs.read 30#5 ∧
    ∀ addr, (ms0.shared.mem.perm addr).r = true → ms0.shared.mem.metaReadable addr = true →
      (msf.shared.mem.perm addr).r = true ∧ msf.shared.mem.metaReadable addr = true ∧ msf.shared.mem.read8 addr = ms0.shared.mem.read8 addr
public def ctXorAddInit (entry : BitVec 64) (pub : BitVec 64 × BitVec 64) (sec : BitVec 64) (ms : MtState) : Prop :=
  entry.toNat % 4 = 0 ∧ entry.toNat + 12 < 2 ^ 64 ∧ ∃ s0 : Arm64.State, ms = MtState.ofSingle s0 ∧ s0.dit = true ∧
    s0.regs.read 0#5 = sec ∧ s0.regs.read 1#5 = pub.1 ∧ s0.regs.read 2#5 = pub.2 ∧ (∀ addr, (s0.mem.perm addr).mapped = true → addr.toNat < USER_VA_LIMIT) ∧
    (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧ (s0.os.sigPending &&& ~~~SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {} ∧ s0.fpcr = 0#32 ∧ s0.sve.pendingMovprfx = none ∧
    codeWordsAt s0.mem entry [addX0X0X1Word, eorX0X0X2Word, retX30Word] ∧
    (∀ i < 12, s0.icache (entry + BitVec.ofNat 64 i) = .synced)
public def ctXorAddSpec (pub : BitVec 64 × BitVec 64) (sec : BitVec 64) (_ms0 msf : MtState) : Prop :=
  ∃ tsf, msf.threads mainTid = some tsf ∧ tsf.regs.read 0#5 = (sec + pub.1) ^^^ pub.2 ∧ tsf.dit = true

/-! ## Section 2: Trace Channels, Code Fetch, & Unified Pure Stepping -/

private abbrev erasedNoMem {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra := iprop(effIgnored ∗ ctIgnored ∗ syscIgnored)
private abbrev ctOnlyChan {Extra : Nat → Iris.GFunctor} (ct : List Arm64.Effect) : MtIPropFor Extra := iprop(effIgnored ∗ ctOwn ct ∗ syscIgnored)
private theorem memBudget_step_any (spent spent' rem : Nat) : memBudgetAuth spent rem • memBudgetCred 0 ~~> memBudgetAuth spent' rem • memBudgetCred 0 := by
  unfold memBudgetAuth memBudgetCred; simp only [↓reduceIte]; exact Iris.View.auth_one_op_frag_update fun _ bf h => by cases bf <;> first | trivial | exact h
private theorem ownTraceChanRaw_ig_ct {Extra : Nat → Iris.GFunctor} (b : OptOutAuthUR (Option (List Arm64.Effect))) :
    ownTraceChanRaw (Extra := Extra) (optOutIgnored, b, optOutIgnored, memBudgetCred 0) = iprop(effIgnored ∗ ownTraceChanRaw (injCtChan b) ∗ syscIgnored) := by
  rw [ownTraceChanRaw_quad]; change iprop(ownTraceChanRaw effChanIgnored ∗ _ ∗ ownTraceChanRaw syscChanIgnored ∗ ownTraceChanRaw (memChanCred 0)) = _
  rw [← effIgnored_eq, ← syscIgnored_eq, ← memCred_eq, memCred_zero]; exact congrArg (fun X => iprop(effIgnored ∗ ownTraceChanRaw (injCtChan b) ∗ X)) (Iris.BI.BiEntails.to_eq Iris.BI.sep_emp)
private theorem traceChan_step_erasedNoMem {Extra : Nat → Iris.GFunctor} (tr delta : List Arm64.Effect) (rem : Nat) :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedNoMem) ⊢ |==> iprop(ownTraceChanAuth (tr ++ delta) rem ∗ erasedNoMem) := by
  have hQ : ownTraceChanRaw (Extra := Extra) (optOutIgnored, optOutIgnored, optOutIgnored, memBudgetCred 0) = erasedNoMem := by
    rw [ownTraceChanRaw_ig_ct]; change iprop(effIgnored ∗ ownTraceChanRaw ctChanIgnored ∗ syscIgnored) = _; rw [← ctIgnored_eq]
  rw [← hQ]; exact traceChan_step (optOut_update_ignored _ _) (optOut_update_ignored _ _) (optOut_update_ignored _ _) (memBudget_step_any _ _ rem)
private theorem traceChanStep_erasedNoMem {Extra : Nat → Iris.GFunctor} (delta : List Arm64.Effect) : TraceChanStep (Extra := Extra) delta erasedNoMem erasedNoMem :=
  (traceChanStep_iff _ _ _).mpr fun tr rem => (traceChan_step_erasedNoMem tr delta rem).trans (Iris.BIUpdate.mono (Iris.BI.sep_mono (Iris.BI.exists_intro_trans rem .rfl) .rfl))
private theorem traceChanStep_ctOnly {Extra : Nat → Iris.GFunctor} {delta ct ctDelta : List Arm64.Effect} (hd : Arm64.ctTrace? delta = some ctDelta) :
    TraceChanStep (Extra := Extra) delta (ctOnlyChan ct) (ctOnlyChan (ct ++ ctDelta)) := (traceChanStep_iff _ _ _).mpr fun tr rem => by
  have hQ (c : List Arm64.Effect) : ownTraceChanRaw (Extra := Extra) (optOutIgnored, optOutActive (some c), optOutIgnored, memBudgetCred 0) = ctOnlyChan c := by
    rw [ownTraceChanRaw_ig_ct]; change iprop(effIgnored ∗ ownTraceChanRaw (ctChanOwn c) ∗ syscIgnored) = _; rw [← ctOwn_eq]
  have hagree : iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ ctOnlyChan ct) ⊢ ⌜Arm64.ctTrace? tr = some ct⌝ :=
    (entails_of_eq (Q := iprop((ownTraceChanAuth tr rem ∗ ctOwn ct) ∗ (effIgnored ∗ syscIgnored))) (by dsimp only [ctOnlyChan]; ac_rfl)).trans (Iris.BI.sep_elim_left.trans (ownTraceChanAuth_ctOwn_agree tr ct rem))
  refine (Iris.BI.and_intro hagree .rfl).trans (Iris.BI.persistent_and_sep.mp.trans (mtU_sep_pure_elim_l fun hct => ?_))
  rw [← hQ ct, ← hQ (ct ++ ctDelta)]
  exact (traceChan_step (optOut_update_ignored _ _) (traceChannels_step_ct_active hct hd) (optOut_update_ignored _ _) (memBudget_step_any _ _ rem)).trans (Iris.BIUpdate.mono (Iris.BI.sep_mono (Iris.BI.exists_intro_trans rem .rfl) .rfl))
private theorem discard_to_erased {Extra : Nat → Iris.GFunctor} {f0 : MtMachineFrag} {W : MtIPropFor Extra} (h : iprop(ownMtFrag (Extra := Extra) f0 ∗ erasedNoMem) ⊢ W) :
    iprop(singleThread (Extra := Extra) .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ⊢ |={⊤,⊤}=> W :=
  ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (bupd_sep (effOwn_discard []) (bupd_sep (ctOwn_discard []) (bupd_sep (syscOwn_discard []) Iris.BIUpdate.intro))))).trans
    ((entails_of_eq (Q := iprop((singleThread .discard ∗ ownMtFrag f0) ∗ |==> (effIgnored ∗ ctIgnored ∗ syscIgnored ∗ memCred 0))) (by ac_rfl)).trans
      (bupd_frame_l.trans (Iris.BIUpdate.mono ((entails_of_eq (Q := iprop((ownMtFrag f0 ∗ erasedNoMem) ∗ (singleThread .discard ∗ memCred 0))) (by dsimp only [erasedNoMem]; ac_rfl)).trans (Iris.BI.sep_elim_left.trans h)))))).trans MtIris.bupd_fupd
private theorem fragCodeAt_split2 (base : BitVec 64) (w0 w1 : BitVec 32) :
    AtomSep.fragCodeAt base (demoBytes [w0, w1]) = AtomSep.fragCodeAt base (leBytes32 w0) • AtomSep.fragCodeAt (base + 4#64) (leBytes32 w1) := by
  simpa [demoBytes, leBytes32] using fragCodeAt_append (addr := base) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1) (by simp [leBytes32])
private theorem fragCodeAt_split3 (base : BitVec 64) (w0 w1 w2 : BitVec 32) :
    AtomSep.fragCodeAt base (demoBytes [w0, w1, w2]) = AtomSep.fragCodeAt base (leBytes32 w0) • (AtomSep.fragCodeAt (base + 4#64) (leBytes32 w1) • AtomSep.fragCodeAt (base + 8#64) (leBytes32 w2)) := by
  have h1 := fragCodeAt_append (addr := base) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1 ++ leBytes32 w2) (by simp [leBytes32])
  have h2 := fragCodeAt_append (addr := base + 4#64) (bs1 := leBytes32 w1) (bs2 := leBytes32 w2) (by simp [leBytes32])
  simp only [leBytes32, List.length_cons, List.length_nil] at h1 h2
  rw [show AtomSep.fragCodeAt base (demoBytes [w0, w1, w2]) = AtomSep.fragCodeAt base (leBytes32 w0) • AtomSep.fragCodeAt (base + 4#64) (leBytes32 w1 ++ leBytes32 w2) by simpa [demoBytes, leBytes32, List.append_assoc] using h1,
      show AtomSep.fragCodeAt (base + 4#64) (leBytes32 w1 ++ leBytes32 w2) = AtomSep.fragCodeAt (base + 4#64) (leBytes32 w1) • AtomSep.fragCodeAt (base + 8#64) (leBytes32 w2) by simpa [leBytes32, show base + 4#64 + 4#64 = base + 8#64 by bv_omega] using h2]
private theorem fragCodeAt_codeMem_some (bs : List (BitVec 8)) (base a : BitVec 64) (ag : CodeCellUR) (hl : bs.length ≤ 64) (h : (AtomSep.fragCodeAt base bs).codeMem a = some ag) :
    ∃ (i : Nat) (hi : i < bs.length), a = base + BitVec.ofNat 64 i ∧ ag = Iris.toAgree ⟨bs[i]'hi⟩ := by
  have hle : bs.length ≤ 2 ^ 64 := by omega
  simp only [AtomSep.fragCodeAt, hle, ↓reduceIte] at h
  split at h
  · next hi => exact ⟨(a - base).toNat, hi, by bv_omega, (Option.some.inj h).symm⟩
  · cases h
private theorem fetchMem_of_mtCode {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    (hts : ms.threads tid = some ts) (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst) (hrel : MtMachineRelProp ms (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word)))) :
    Program.pureMem.fetchMem ms.shared.mem pc = some inst := by
  have h1 : MtMachineRelProp ms (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word)) • ({} : MtMachineFrag)) := by
    have hu : atTid tid (AtomSep.fragCodeAt pc (leBytes32 word)) • ({} : MtMachineFrag) = atTid tid (AtomSep.fragCodeAt pc (leBytes32 word)) := ORA.comm.trans UORA.unit_left_id
    rwa [hu]
  exact fetchMem_of_mtRelU hts halign hdec h1
private theorem fetchState_of_mtCode {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    (hts : ms.threads tid = some ts) (hpc : ts.pc = pc) (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hrel : MtMachineRelProp ms (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word)))) :
    Program.pureMem.fetchState (ms.toThreadSingle ts) = some inst := by
  have hf := fetchMem_of_mtCode hts halign hdec hrel
  have hts_s := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid, machineRelProp_iff_linux] at hts_s
  have hic := hts_s.2.2.2.1.1
  have hsync : ∀ i : Nat, i < 4 → ms.shared.icache (pc + BitVec.ofNat 64 i) = .synced := fun i hi => by
    have hle64 : (leBytes32 word).length ≤ 2 ^ 64 := by simp [leBytes32]
    have hdiff : ((pc + BitVec.ofNat 64 i) - pc).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
    have hidx : ((pc + BitVec.ofNat 64 i) - pc).toNat < (leBytes32 word).length := by simp [leBytes32]; omega
    have hc : (AtomSep.fragCodeAt pc (leBytes32 word)).codeMem (pc + BitVec.ofNat 64 i) =
        some (Iris.toAgree ⟨(leBytes32 word)[((pc + BitVec.ofNat 64 i) - pc).toNat]'hidx⟩) := by
      simp only [AtomSep.fragCodeAt, hle64, hidx, ↓reduceIte, ↓reduceDIte]
    have hrk := hic _ _ hc
    cases hst : ms.shared.icache (pc + BitVec.ofNat 64 i) <;> simp [arm64LinuxCpuView, MtState.toThreadSingle, hst, ICacheState.rank] at hrk ⊢
  have h0 : (ms.toThreadSingle ts).icache pc = .synced := by simpa [MtState.toThreadSingle] using hsync 0 (by omega)
  have h1 : (ms.toThreadSingle ts).icache (pc + 1#64) = .synced := by simpa [MtState.toThreadSingle] using hsync 1 (by omega)
  have h2 : (ms.toThreadSingle ts).icache (pc + 1#64 + 1#64) = .synced := by
    rw [show pc + 1#64 + 1#64 = pc + BitVec.ofNat 64 2 by bv_omega]; exact hsync 2 (by omega)
  have h3 : (ms.toThreadSingle ts).icache (pc + 1#64 + 1#64 + 1#64) = .synced := by
    rw [show pc + 1#64 + 1#64 + 1#64 = pc + BitVec.ofNat 64 3 by bv_omega]; exact hsync 3 (by omega)
  have hall : (ms.toThreadSingle ts).allIcacheSynced (ms.toThreadSingle ts).pc 4 = true := by
    change (ms.toThreadSingle ts).allIcacheSynced ts.pc 4 = true
    rw [hpc]; simp only [CpuState.allIcacheSynced, h0, h1, h2, h3]; rfl
  simp only [CpuProgram.fetchState, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change Program.pureMem.fetchMem ms.shared.mem ts.pc = some inst; rw [hpc]; exact hf
private theorem stepStop_pure_reg {Extra : Nat → Iris.GFunctor} {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {f_extra : MtMachineFrag} {P_tc Q_tc F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst) (hnot_svc : inst ≠ .system false 0#16) (hnot_stxr : isExclStoreInstrU inst = false) (hdisc_ex : MtTpidrDiscardOnly f_extra)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc' ∧ s'.mem = s.mem ∧ s'.os = s.os ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.icache = s.icache ∧ MachineRegs.ofState s' = rb')
    (htc : ∀ (os : Tid) (ms : GhostMtState) (ts : ThreadState), ms.osTid tid = some os → ms.threads tid = some ts → ts.status = .Running → ts.pc = pc → ts.futexWait = none →
      MtMachineRelProp ms (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word)) • (atTid tid (fragRegs rb) • f_extra)) →
      MtDitRel ms (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word)) • (atTid tid (fragRegs rb) • f_extra)) →
      TraceChanStep (Extra := Extra) (mtStepEffects Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst)) P_tc Q_tc)
    (hcont : iprop(regsOwnAt tid rb' ∗ ownMtFrag f_extra ∗ Q_tc ∗ F) ⊢ wpModeStop m Program.pureMem stop tid E pc')
    (hnot_ldxr : isExclLoadInstrU inst = false := by decide)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstrU inst = true := by decide)
    (hnm : isMovprfxInstrU inst = false := by decide) :
    iprop(ownMtFrag (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word))) ∗ regsOwnAt tid rb ∗ ownMtFrag f_extra ∗ P_tc ∗ F) ⊢ wpModeStop m Program.pureMem stop tid E pc := by
  have hre_in : iprop(ownMtFrag (Extra := Extra) (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word))) ∗ regsOwnAt tid rb ∗ ownMtFrag f_extra ∗ P_tc ∗ F) ⊢
      iprop(ownMtFrag (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word))) ∗ ownMtFrag (atTid tid (fragRegs rb) • f_extra) ∗ P_tc ∗ (ownMtFrag (atTid tid (fragRegs rb') • f_extra) -∗ Q_tc -∗ wpModeStop m Program.pureMem stop tid E pc')) := by
    rw [regsOwnAt_eq, ownMtFrag_op, ownMtFrag_op]
    exact (entails_of_eq (Q := iprop(ownMtFrag (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word))) ∗ (ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag f_extra) ∗ P_tc ∗ F)) (by ac_rfl)).trans
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro (Iris.BI.wand_intro ((entails_of_eq (Q := iprop(regsOwnAt tid rb' ∗ ownMtFrag f_extra ∗ Q_tc ∗ F)) (by rw [regsOwnAt_eq]; ac_rfl)).trans hcont))))))
  refine hre_in.trans ((wpStepModeStop_pure_gen (f := atTid tid (fragRegs rb) • f_extra) (f' := atTid tid (fragRegs rb') • f_extra) halign hdec hnot_svc hnot_stxr ?_
    (hmon_unk := fun h t => by
      have ht := h t
      dsimp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon, fragRegs, fragRegsCore] at ht ⊢
      cases hteq : (t == tid) <;> simp only [hteq] at ht ⊢ <;> exact ht)
    (hnot_ldxr := hnot_ldxr) (h_not_msr_fpcr := h_not_msr_fpcr) (hdet := hdet) (hnm := hnm)
    (hhw_upd := ⟨fun t => by
      dsimp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr, fragRegs, fragRegsCore]
      cases (t == tid) <;> rfl,
      fun t => by
      dsimp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr, fragRegs, fragRegsCore]
      cases (t == tid) <;> rfl, rfl, rfl⟩)).trans wpStepModeStop_to_wpModeStop)
  intro ms ts hts hrun hpc hfw hva _ hrel hdit
  have hrb : machineRegsOfThread ts = rb := by
    have hregs := ((mtMachineRelProp_threadSingle_iff hts _).mp (mtMachineRelProp_mono_left (ORA.assoc (x := atTid tid (AtomSep.fragCodeAt pc (leBytes32 word))) (y := atTid tid (fragRegs rb)) (z := f_extra) ▸ hrel))).2.1
    rw [projectTid_op, projectTid_atTid, projectTid_atTid, machineRelProp_iff_linux] at hregs; rw [machineRegsOfThread_eq_toThreadSingle]; exact hregs.1
  obtain ⟨hs_run, hs_pc, hs_mem, hs_os, hs_tp, hs_ef, hs_dit, hs_ic, hs_rb⟩ := heval (ms.toThreadSingle ts) hrun hpc (by rwa [← machineRegsOfThread_eq_toThreadSingle])
  refine ⟨hs_run, hs_pc, hs_mem, hs_mem ▸ hva, hs_os, ?_, fun _ => mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff tid _).mpr tpidrDiscardOnly_none) hdisc_ex,
    fun newMon invOthers ff hd => (ORA.assoc (x := atTid tid (fragRegs rb')) (y := f_extra) (z := ff)).symm ▸
      mtDitRel_applyThreadSingle (s' := execInstPure inst (ms.toThreadSingle ts)) (newMon := newMon) (invOthers := invOthers) (f' := fragRegs rb') hts hs_dit
        (mtDitRel_mono_right (ORA.assoc (x := atTid tid (fragRegs rb)) (y := f_extra) (z := ff) ▸ hd)), fun os hos => htc os ms ts hos hts hrun hpc hfw hrel hdit⟩
  intro newMon invOthers ff _ _ hrf
  have hrf' : MtMachineRelProp ms (atTid tid (fragRegs rb) • (f_extra • ff)) := ORA.assoc (x := atTid tid (fragRegs rb)) (y := f_extra) (z := ff) ▸ hrf
  refine (ORA.assoc (x := atTid tid (fragRegs rb')) (y := f_extra) (z := ff)).symm ▸ mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_left (ORA.comm (x := f_extra • ff) ▸ hrf')) ?_
    (by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, projectTid, ThreadCpuFrag.op_exclMon, fragRegs, fragRegsCore] using ((mtMachineRelProp_threadSingle_iff hts _).mp hrf').2.2.2.2.1)
    (by have hhw := ((mtMachineRelProp_threadSingle_iff hts _).mp hrf').2.2.2.2.2.1
        rw [projectTid_op, projectTid_atTid] at hhw; simpa [fragRegs, fragRegsCore] using hhw)
  have hts_s := ((mtMachineRelProp_threadSingle_iff hts _).mp hrf').2.1; rw [projectTid_op, projectTid_atTid, machineRelProp_iff_linux] at hts_s; rw [machineRelProp_iff_linux]
  exact ⟨by change ExclOptRel _ (some (Iris.Excl.excl ⟨rb'⟩) • _); rw [(exclOptRel_op_some_frame_none hts_s.1).1]; exact hs_rb, hs_tp ▸ hts_s.2.1, hs_ef ▸ hts_s.2.2.1,
    by simpa [IcacheRelCore, arm64LinuxCpuView, hs_ic, hs_mem, fragRegs, fragRegsCore] using hts_s.2.2.2.1, hs_mem ▸ hs_os ▸ hts_s.2.2.2.2⟩
private theorem stepStop_erased {Extra : Nat → Iris.GFunctor} {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst) (hnot_svc : inst ≠ .system false 0#16) (hnot_stxr : isExclStoreInstrU inst = false)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc' ∧ s'.mem = s.mem ∧ s'.os = s.os ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.icache = s.icache ∧ MachineRegs.ofState s' = rb')
    (hcont : iprop(regsOwnAt tid rb' ∗ erasedNoMem ∗ F) ⊢ wpModeStop m Program.pureMem stop tid E pc')
    (hnot_ldxr : isExclLoadInstrU inst = false := by decide)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstrU inst = true := by decide)
    (hnm : isMovprfxInstrU inst = false := by decide) :
    iprop(ownMtFrag (atTid tid (AtomSep.fragCodeAt pc (leBytes32 word))) ∗ regsOwnAt tid rb ∗ erasedNoMem ∗ F) ⊢ wpModeStop m Program.pureMem stop tid E pc := by
  have h1 := stepStop_pure_reg (Extra := Extra) (m := m) (stop := stop) (tid := tid) (E := E) (f_extra := {}) (P_tc := erasedNoMem) (Q_tc := erasedNoMem) (F := F)
    halign hdec hnot_svc hnot_stxr mtTpidrDiscardOnly_unit heval (fun _ _ _ _ _ _ _ _ _ _ => traceChanStep_erasedNoMem _) (hnot_ldxr := hnot_ldxr) (h_not_msr_fpcr := h_not_msr_fpcr) (hdet := hdet) (hnm := hnm)
  rw [ownMtFrag_unit] at h1
  exact (Iris.BI.emp_sep.mpr.trans (entails_of_eq (by ac_rfl))).trans (h1 ((entails_of_eq (Q := iprop(emp ∗ regsOwnAt tid rb' ∗ erasedNoMem ∗ F)) (by ac_rfl)).trans (Iris.BI.emp_sep.mp.trans hcont)))
private theorem eval_movz (r : BitVec 5) (imm : BitVec 16) (pc : BitVec 64) (rb : MachineRegs) (hr : r = 0#5 ∨ r = 8#5) :
    ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → let s' := execInstPure (.moveWide .W64 .MOVZ (.gpr r) imm 0) s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧ s'.mem = s.mem ∧ s'.os = s.os ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.icache = s.icache ∧
      MachineRegs.ofState s' = (if r = 0#5 then { rb with x0 := imm.zeroExtend 64 } else { rb with x8 := imm.zeroExtend 64 }) := fun s hrun hpc hrb => by
  subst hrb; rcases hr with rfl | rfl <;> refine ⟨by simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hrun],
    by simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hpc], rfl, rfl, rfl, rfl, rfl, rfl,
    by ext <;> simp [execInstPure, execMoveWide, MachineRegs.ofState, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write]⟩
private theorem eval_add_x0_x1 (pc : BitVec 64) (rb : MachineRegs) :
    ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → let s' := execInstPure (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧ s'.mem = s.mem ∧ s'.os = s.os ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.icache = s.icache ∧ MachineRegs.ofState s' = { rb with x0 := rb.x0 + rb.x1 } := fun s hrun hpc hrb => by
  subst hrb; exact ⟨by simp [execInstPure, execAddSubShift, evalAddSub, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hrun],
    by simp [execInstPure, execAddSubShift, evalAddSub, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hpc], rfl, rfl, rfl, rfl, rfl, rfl,
    by ext <;> simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, MachineRegs.ofState, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write]⟩
private theorem eval_eor_x0_x2 (pc : BitVec 64) (rb : MachineRegs) :
    ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → let s' := execInstPure (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧ s'.mem = s.mem ∧ s'.os = s.os ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.icache = s.icache ∧ MachineRegs.ofState s' = { rb with x0 := rb.x0 ^^^ rb.x2 } := fun s hrun hpc hrb => by
  subst hrb; exact ⟨by simp [execInstPure, execLogicalShift, evalLogical, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hrun],
    by simp [execInstPure, execLogicalShift, evalLogical, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hpc], rfl, rfl, rfl, rfl, rfl, rfl,
    by ext <;> simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64, MachineRegs.ofState, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write]⟩
private theorem eval_ret_x30 (pc : BitVec 64) (rb : MachineRegs) :
    ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → let s' := execInstPure (.ret (.gpr 30#5)) s
      s'.status = .Running ∧ s'.pc = rb.x30 ∧ s'.mem = s.mem ∧ s'.os = s.os ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.icache = s.icache ∧ MachineRegs.ofState s' = rb := fun s hrun _ hrb => by
  subst hrb; exact ⟨by simp [execInstPure, CpuState.setPC, hrun], by simp [execInstPure, CpuState.setPC, MachineRegs.ofState, CpuState.readReg64],
    rfl, rfl, rfl, rfl, rfl, rfl, by ext <;> simp [execInstPure, CpuState.setPC, MachineRegs.ofState]⟩

/-! ## Section 3: First-Class OOM Policy Examples (`single_twp_outcome_adequacy`) -/

private theorem traceStreamBytes_map_stdout (bs : List (BitVec 8)) : ProcessOutcome.traceStreamBytes .stdout (bs.map (TraceEvent.writeByte .stdout)) = bs := by induction bs with | nil => rfl | cons b _ ih => exact congrArg (List.cons b) ih
private theorem traceStreamBytes_stderr_of_stdout (bs : List (BitVec 8)) : ProcessOutcome.traceStreamBytes .stderr (bs.map (TraceEvent.writeByte .stdout)) = [] := by induction bs with | nil => rfl | cons _ _ ih => exact ih
private theorem linuxRelProp_unit (s : State) : LinuxRelProp s {} :=
  ⟨(fun _ _ h => by cases h), trivial, Nat.zero_le _, fdsRel_unit s.os.fs, Nat.zero_le _, trivial, trivial, trivial, trivial, vaSlotsRel_unit _, trivial, trivial, trivial, trivial, (fun _ h => by cases h), (fun _ => trivial)⟩
private def oomDemoInitFrag (words : List (BitVec 32)) (regs0 : RegFile) (stdoutPrefix : List (BitVec 8)) (physAvail : Nat) : MachineFrag :=
  AtomSep.fragCodeAt demoBase (demoBytes words) • (fragRegs (MachineRegs.ofState (mkOomDemoState words regs0 stdoutPrefix physAvail)) • (fragStdout stdoutPrefix • (fragStderr [] • fragFsEntries (.own 1) ({} : FsState).entries)))
private theorem demoBytes_len (words : List (BitVec 32)) : (demoBytes words).length = 4 * words.length := by induction words with | nil => rfl | cons _ tl ih => simp [demoBytes] at ih ⊢; omega

private theorem mkOomDemoState_valid (words : List (BitVec 32)) (hlen : words.length ≤ 16) (regs0 : RegFile) (stdoutPrefix : List (BitVec 8)) (physAvail : Nat) :
    let s0 := mkOomDemoState words regs0 stdoutPrefix physAvail; let f0 := atTid mainTid (oomDemoInitFrag words regs0 stdoutPrefix physAvail)
    s0.status = .Running ∧ UserVaMapped s0.mem ∧ SigStateInvCore s0.os ∧ MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧ MtTpidrDiscardOnly f0 ∧ MtDitRel (GhostMtState.ofSingle s0) f0 ∧ MtExclMonUnknownOnly f0 := by
  have hblen : (demoBytes words).length ≤ 64 := by rw [demoBytes_len]; omega
  refine ⟨rfl, fun a hm => ?_, ⟨by simp [mkOomDemoState], by simp [mkOomDemoState], rfl⟩, ?_, (mtTpidrDiscardOnly_atTid_iff mainTid _).mpr tpidrDiscardOnly_none, mtDitRel_atTid _ _ _, (mtExclMonUnknownOnly_atTid_iff mainTid _).mpr trivial⟩
  · dsimp only [mkOomDemoState, Mem.ofFn, Mem.perm] at hm; change a.toNat < USER_VA_LIMIT
    by_cases h1 : (a - 0x10000#64).toNat < (demoBytes words).length
    · dsimp only [USER_VA_LIMIT]; bv_omega
    · simp only [demoBytes] at h1; simp only [h1, ↓reduceIte, Option.map_none] at hm; cases hm
  · rw [mtMachineRelProp_ofSingle_iff, machineRelProp_iff_cpu_linux _ _ (fun _ => rfl)]
    refine ⟨⟨⟨rfl, trivial, (fun _ _ hc => by cases hc), ?_,
      (fun _ hk => by cases hk), (fun _ _ _ => Nat.le_refl 5), (fun _ _ hr => by cases hr)⟩, ?_⟩, trivial, ⟨trivial, trivial, trivial, trivial⟩⟩
    · intro a ag ha
      have ha' : (AtomSep.fragCodeAt demoBase (demoBytes words)).codeMem a = some ag := by
        change (AtomSep.fragCodeAt demoBase (demoBytes words)).codeMem a • ((none : Option CodeCellUR) • ((none : Option CodeCellUR) • ((none : Option CodeCellUR) • (none : Option CodeCellUR)))) = some ag at ha
        cases h : (AtomSep.fragCodeAt demoBase (demoBytes words)).codeMem a with | none => rw [h] at ha; cases ha | some _ => rw [h] at ha; exact ha
      obtain ⟨i, hi, hae, hbe⟩ := fragCodeAt_codeMem_some _ _ _ _ hblen ha'
      have hsub : (a - 0x10000#64).toNat = i := by subst hae; dsimp only [demoBase]; bv_omega
      have hi' : i < (words.flatMap fun w => [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]).length := hi
      exact ⟨(demoBytes words)[i]'hi, hbe, by dsimp only [linuxCpuView, mkOomDemoState, Mem.ofFn, Mem.perm]; simp only [hsub, hi', ↓reduceIte]; rfl,
        by dsimp only [linuxCpuView, mkOomDemoState, Mem.ofFn, Mem.metaReadable]; simp only [hsub, hi', ↓reduceIte]; rfl,
        by dsimp only [linuxCpuView, mkOomDemoState, Mem.ofFn, Mem.read8]; simp only [hsub, hi', ↓reduceDIte]; rfl⟩
    · have hos_eq : (oomDemoInitFrag words regs0 stdoutPrefix physAvail).os = { ({} : LinuxUR) with
          stdout := some (Iris.Excl.excl ⟨.batch stdoutPrefix⟩), stderr := some (Iris.Excl.excl ⟨.batch []⟩), fsEntries := some (.own 1, Iris.toAgree ⟨AtomSep.FsView.plain ({} : FsState).entries⟩) } := by apply LinuxUR.ext <;> rfl
      rw [hos_eq]; refine ⟨(fun _ _ h => by cases h), trivial, Nat.zero_le _, ⟨fun _ => fsOfdInv_initFsState {}, fun _ _ h => by cases h⟩, Nat.zero_le _, trivial,
        by dsimp only [ExclOptRel, StdoutViewRel]; exact ⟨by dsimp only [mkOomDemoState]; decide, ⟨{ accMode := .wronly, kind := .stdio }, rfl, rfl, rfl⟩, traceStreamBytes_map_stdout stdoutPrefix⟩,
        by dsimp only [ExclOptRel, StderrViewRel]; exact ⟨by dsimp only [mkOomDemoState]; decide, ⟨{ accMode := .wronly, kind := .stdio }, rfl, rfl, rfl⟩, traceStreamBytes_stderr_of_stdout stdoutPrefix⟩,
        ⟨Iris.DFrac.valid_own_one, ⟨.plain ({} : FsState).entries, rfl, ⟨rfl, rfl, rfl⟩⟩⟩, vaSlotsRel_unit _, trivial, trivial, trivial, trivial, (fun _ h => by cases h), (fun _ => trivial)⟩

private theorem oomDemoInitFrag_hwMon (words : List (BitVec 32)) (regs0 : RegFile) (stdoutPrefix : List (BitVec 8)) (physAvail : Nat) :
    MtHwMonRel .conc (GhostMtState.ofSingle (mkOomDemoState words regs0 stdoutPrefix physAvail))
      (atTid mainTid (oomDemoInitFrag words regs0 stdoutPrefix physAvail)) :=
  ⟨⟨(mtExclMonAddrUnknownOnly_atTid_iff mainTid _).mpr trivial,
    fun _ _ _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
    fun _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
    fun _ ⟨_, hc⟩ => by dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc⟩,
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩

private abbrev MmapOomArgs (rb : MachineRegs) : Prop := rb.x1 = 1#64 <<< 48 ∧ rb.x2 = 3#64 ∧ rb.x3 = 0x22#64 ∧ rb.x5 = 0#64 ∧ rb.x8 = SYS_MMAP
private theorem mmapOomInit_args (out : List (BitVec 8)) (p : Nat) : MmapOomArgs (MachineRegs.ofState (mmapOomInitState out p)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [mmapOomInitState, mkOomDemoState, mmapOomRegs, MachineRegs.ofState, RegFile.read, RegFile.write, SYS_MMAP]

private theorem mmap_oom_step_facts {Extra : Nat → Iris.GFunctor} {tid : Tid} {pc : BitVec 64} {rb : MachineRegs} (halign : pc.toNat % 4 = 0) (hargs : MmapOomArgs rb)
    (ms : GhostMtState) (os : Tid) (ts : ThreadState) (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none) (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running) (hpc : ts.pc = pc) (hfw : ts.futexWait = none) :
    iprop((ownMtFrag (Extra := Extra) (atTid tid (AtomSep.fragCodeAt pc (leBytes32 svc0WordU))) ∗ regsOwnAt tid rb) ∗ ownMtStateAuth ms) ⊢
      ⌜(∃ ms'_raw, MtStep Program.pureMem ms.ms os ms'_raw) ∧ ∀ ms'_raw, MtStep Program.pureMem ms.ms os ms'_raw →
        ∃ ms' : GhostMtState, ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧
        ms'.shared.groupExit = some .OutOfMemory ∧ ms'.nextTid = ms.nextTid ∧
        (∀ ts', ms'.threads tid = some ts' → ms'_raw.threads os = some ts') ∧
        UserVaMapped ms'.shared.mem ∧ MtSigStateInv ms' ∧ MtStateWfU ms' ∧ ms'.toLinuxOsState.trace = ms.toLinuxOsState.trace ∧
        (∀ t, 1 ≤ t → t ≤ ms.nextTid - 1 → t ≠ tid → wokenRegOfThreadU (Extra := Extra) ms ms' tid t = iprop(emp)) ∧
        (∀ ff : MtMachineFrag, UserVaMapped ms.shared.mem → MtSigStateInv ms → MtMachineRelProp ms ff → MtMachineRelProp ms' ff) ∧
        (∀ ff : MtMachineFrag, MtDitRel ms ff → MtDitRel ms' ff) ∧ (MtFpcrInv ms → MtFpcrInv ms') ∧
        ((iprop(emp) : MtIPropFor Extra) ⊢ wokenRegsPoolU ms ms' tid (ms.nextTid - 1)) ∧
        MtMovprfxInv ms' ∧ (∀ ff : MtMachineFrag, MtHwMonRel .conc ms ff → MtHwMonRel .conc ms' ff)⌝ := by
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hts_os : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  obtain ⟨hx1, hx2, hx3, hx5, hx8⟩ := hargs; rw [regsOwnAt_eq]
  refine (entails_of_eq (Q := iprop(ownMtStateAuth ms ∗ (ownMtFrag (atTid tid (AtomSep.fragCodeAt pc (leBytes32 svc0WordU))) ∗ ownMtFrag (atTid tid (fragRegs rb))))) (by ac_rfl)).trans ?_
  rw [← ownMtFrag_op]
  refine ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _) (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp).trans (Iris.BI.pure_mono fun ⟨⟨hva, hsig, hrel⟩, hmov_inv⟩ => ?_)
  have hmov : ts.sve.pendingMovprfx = none := hmov_inv tid ts hts
  have hts_s := ((mtMachineRelProp_threadSingle_iff hts _).mp (mtMachineRelProp_mono_left (ORA.comm (x := atTid tid (AtomSep.fragCodeAt pc (leBytes32 svc0WordU))) ▸ hrel))).2.1
  rw [projectTid_atTid, machineRelProp_iff_linux] at hts_s; have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := hts_s.1
  have hfetch := fetchState_of_mtCode hts hpc halign dec_svc0 (mtMachineRelProp_mono_left hrel); let s := ms.toThreadSingle ts
  have hr1 : s.readReg64 Reg.x1 = 1#64 <<< 48 := by simpa [s, CpuState.readReg64, MachineRegs.ofState, MtState.toThreadSingle] using (congrArg MachineRegs.x1 hrb).trans hx1
  have hr2 : s.readReg64 Reg.x2 = 3#64 := by simpa [s, CpuState.readReg64, MachineRegs.ofState, MtState.toThreadSingle] using (congrArg MachineRegs.x2 hrb).trans hx2
  have hr3 : s.readReg64 Reg.x3 = 0x22#64 := by simpa [s, CpuState.readReg64, MachineRegs.ofState, MtState.toThreadSingle] using (congrArg MachineRegs.x3 hrb).trans hx3
  have hr5 : s.readReg64 Reg.x5 = 0#64 := by simpa [s, CpuState.readReg64, MachineRegs.ofState, MtState.toThreadSingle] using (congrArg MachineRegs.x5 hrb).trans hx5
  have hnr : s.readReg64 Reg.x8 = 222#64 := by simpa [s, CpuState.readReg64, MachineRegs.ofState, MtState.toThreadSingle, SYS_MMAP] using (congrArg MachineRegs.x8 hrb).trans hx8
  have hwrap (sve' : SveState) : { wrapSvcState s (applySyscallResult s (SyscallResult.oom s.mem s.os)) with sve := sve' } = { s with status := .OutOfMemory, exclMon := none, sve := sve' } := by
    cases hs : s with | mk r v sp pc ps m tp fp fc tb dt ef em cp sv ic st os => cases m with | mk cells =>
      simp only [wrapSvcState, SyscallResult.oom, Bool.false_eq_true, ↓reduceIte]; congr 1
      · congr 1; funext a; simp [ite_self]
      · funext a; cases ({ cells := cells } : Memory).perm a |>.frozen <;> cases ic a <;> rfl
  have hraw_iff (sRaw : Arm64.State) : Program.pureMem.svc s sRaw ↔ sRaw = applySyscallResult s (SyscallResult.oom s.mem s.os) := by
    have hdisp : Program.pureMem.svc s sRaw ↔ Arm64.execMmapRel s sRaw := by
      change Arm64.Syscall.dispatch Arm64.Syscall.standardTable s sRaw ↔ _; unfold Arm64.Syscall.dispatch; rw [hnr, show Arm64.Syscall.standardTable.find? (·.1 == 222#64) = some (222#64, Arm64.execMmapRel) from rfl]
    rw [hdisp]
    have hno : ∀ base, ¬ AsmCore.ValidMmapAddr (USER_VA_LIMIT % 18446744073709551616) s.mem base (AsmCore.pageAlignUp 281474976710656) := by
      rintro base ⟨_, _, hmin, _, hlim, _⟩; have hsz : AsmCore.pageAlignUp 281474976710656 = 2 ^ 48 := by decide
      have hv : USER_VA_LIMIT % 18446744073709551616 = 2 ^ 48 := by decide
      have hm : MMAP_MIN_ADDR = 65536 := rfl; omega
    have hsupp : AsmCore.mmapFlagsSupported 34#64 = true := by decide
    have hle : ¬ (18446744073709551616 - PAGE_SIZE < 281474976710656) := by decide
    have hnrp : (34#64 &&& AsmCore.MAP_FIXED_NOREPLACE) = 0#64 := by decide
    have hfix : (34#64 &&& AsmCore.MAP_FIXED) = 0#64 := by decide
    simp [Arm64.execMmapRel, AsmCore.execMmapRel, hr1, hr2, hr3, hr5, MMAP_PROT_RW, MMAP_PROT_NONE,
      hsupp, hle, hnrp, hfix, hno]
  have heval_iff (s' : Arm64.State) : evalSvcRel Program.pureMem.svc s s' ↔ ∃ sve', sve'.vlLen = s.sve.vlLen ∧ sve'.pendingMovprfx = none ∧ s' = { s with status := .OutOfMemory, exclMon := none, sve := sve' } :=
    ⟨by rintro ⟨sRaw, sve', hs, hvl, hmp, rfl⟩; rw [(hraw_iff sRaw).mp hs, hwrap]; exact ⟨sve', hvl, hmp, rfl⟩, by rintro ⟨sve', hvl, hmp, rfl⟩; exact ⟨_, sve', (hraw_iff _).mpr rfl, hvl, hmp, (hwrap sve').symm⟩⟩
  have hsvc_iff (ms'_raw : MtState) : MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔ ∃ sve', sve'.vlLen = s.sve.vlLen ∧ sve'.pendingMovprfx = none ∧ ms'_raw = ms.ms.applyThreadSingle os ts { s with status := .OutOfMemory, exclMon := none, sve := sve' } none true := by
    unfold MtSvcStep; dsimp only [Program.pureMem, Program.pureWithSvc]; rw [hnr]
    simp only [SYS_CLONE, SYS_EXIT, SYS_EXIT_GROUP, SYS_GETTID, SYS_SET_TID_ADDRESS, SYS_FUTEX, SYS_TKILL, SYS_TGKILL, SYS_RT_SIGACTION]
    have hn : (222#64 == 220#64) = false ∧ (222#64 == 93#64) = false ∧ (222#64 == 94#64) = false ∧ (222#64 == 178#64) = false ∧ (222#64 == 96#64) = false ∧ (222#64 == 98#64) = false ∧ (222#64 == 130#64) = false ∧ (222#64 == 131#64) = false ∧ (222#64 == 134#64) = false := by decide
    simp only [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2, Bool.false_and]
    exact ⟨by rintro ⟨s', hs', rfl⟩; obtain ⟨sve', hvl, hmp, rfl⟩ := (heval_iff s').mp hs'; exact ⟨sve', hvl, hmp, rfl⟩, by rintro ⟨sve', hvl, hmp, rfl⟩; exact ⟨_, (heval_iff _).mpr ⟨sve', hvl, hmp, rfl⟩, rfl⟩⟩
  refine ⟨⟨_, MtStep.exec_svc hge hts_os hrun hfw hfetch hmov ((hsvc_iff _).mpr ⟨s.sve, rfl, hmov, rfl⟩)⟩, fun ms'_raw hmt => ?_⟩
  have ⟨sve', _, hmp', hms'_raw⟩ : ∃ sve', sve'.vlLen = s.sve.vlLen ∧ sve'.pendingMovprfx = none ∧ ms'_raw = ms.ms.applyThreadSingle os ts { s with status := .OutOfMemory, exclMon := none, sve := sve' } none true := by
    cases hmt with
    | exec _ htid _ _ hf hns _ => rw [hts_os] at htid; cases htid; rw [hfetch] at hf; cases hf; exact False.elim (hns rfl)
    | exec_svc _ htid _ _ _ _ hsvc => rw [hts_os] at htid; cases htid; exact (hsvc_iff ms'_raw).mp hsvc
    | exec_svc_movprfx _ htid _ _ _ hmp => rw [hts_os] at htid; cases htid; simp [hmov] at hmp
    | halt_unmapped _ htid _ _ _ hf => rw [hts_os] at htid; cases htid; rw [hfetch] at hf; cases hf
    | deliver_sig _ _ htid _ _ _ hdel _ => rw [hts_os] at htid; cases htid; rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hdel; cases hdel
    | exec_rt_sigreturn_trampoline _ _ htid _ _ hdep _ _ => rw [hts_os] at htid; cases htid; have h0 := mtStateWfU_sigTrampolineDepth hwf hts; omega
    | futex_spurious_wake _ htid _ hw _ | futex_deadlock_stutter _ htid _ hw _ | futex_signal_wake _ _ htid _ hw _ _ => rw [hts_os] at htid; cases htid; rw [hfw] at hw; cases hw
  subst hms'_raw
  let ms' : GhostMtState := ms.applyThreadSingle tid ts { s with status := .OutOfMemory, exclMon := none, sve := sve' } none true
  refine ⟨ms', by simp [ms', GhostMtState.applyThreadSingle, hos_eq], ghostMtStepRel_applyThreadSingle ms tid ts _ none true,
    by simp [ms', GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle], rfl,
    fun ts' hth => by rw [GhostMtState.threads_applyThreadSingle_self] at hth; cases Option.some.inj hth; simp [MtState.applyThreadSingle, MtState.invalidateOtherMonitors],
    by simpa [ms', GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, s, MtState.toThreadSingle] using hva,
    ⟨by simpa [ms', GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, s, MtState.toThreadSingle] using hsig.1, fun t ts' hth => by
      by_cases ht : t = tid
      · subst ht; rw [GhostMtState.threads_applyThreadSingle_self] at hth; cases Option.some.inj hth; simpa [s, MtState.toThreadSingle] using hsig.2 t ts hts
      · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hth; simp only [↓reduceIte] at hth
        cases hmt0 : ms.threads t with | none => rw [hmt0] at hth; cases hth | some ts0 => rw [hmt0] at hth; cases Option.some.inj hth; simpa [ThreadState.invalidateExclMonIfChanged] using hsig.2 t ts0 hmt0⟩,
    mtStateWfU_applyThreadSingle hwf hts hrun (fun _ => Or.inr (by simp)) (fun _ _ _ => trivial) (fun _ h => by simp at h),
    by simp [ms', GhostMtState.applyThreadSingle, GhostMtState.toLinuxOsState, MtState.applyThreadSingle, MtState.toLinuxOsState, s, MtState.toThreadSingle],
    fun t _ _ hne => by
      rw [wokenRegOfThreadU_eq]; simp only [ms', hne, ↓reduceIte, GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ hne]
      cases ms.threads t with | none => rfl | some ts0 => cases hfw0 : ts0.futexWait <;> simp [hfw0, ThreadState.invalidateExclMonIfChanged],
    fun ff _ _ hrf => mtMachineRelProp_mono_left (ORA.comm (x := atTid tid ({} : MachineFrag)) ▸ mtMachineRelProp_applyThreadSingle (f' := {}) hts hrf (by
      have hts_f := ((mtMachineRelProp_threadSingle_iff hts _).mp hrf).2.1; have hu : ({} : MachineFrag) = UORA.unit := rfl; rw [hu, UORA.unit_left_id, machineRelProp_iff_linux]; rw [machineRelProp_iff_linux] at hts_f; exact hts_f)
      (by have hu : ({} : MachineFrag) = UORA.unit := rfl; rw [hu, UORA.unit_left_id]; exact ((mtMachineRelProp_threadSingle_iff hts _).mp hrf).2.2.2.2.1)
      (by have hu : ({} : MachineFrag) = UORA.unit := rfl; rw [hu, UORA.unit_left_id]; exact ((mtMachineRelProp_threadSingle_iff hts _).mp hrf).2.2.2.2.2.1)),
    fun ff hdit => mtDitRel_mono_right (mtDitRel_applyThreadSingle (f' := {}) hts rfl hdit),
    fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr rfl,
    wokenRegsPoolU_applyThreadSingle,
    mtMovprfxInv_applyThreadSingle hts hmov_inv hmp',
    fun ff hhw => mtHwMonRel_conc_of_shared_eq (by rfl) (by rfl) (exclMonPreservedOrCleared_applyThreadSingle hts (Or.inl rfl)) hhw⟩

private theorem wpStepMode_mmap_oom_stdout {Extra : Nat → Iris.GFunctor} {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {outBytes : List (BitVec 8)} {W : WpCarrier Extra} (halign : pc.toNat % 4 = 0) (hargs : MmapOomArgs rb)
    (hpost : ∀ ms' tr' oomOut, oomOut.stdout = outBytes → Φ_exit ms' (.oom oomOut) tr') :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 svc0WordU))) ∗ regsOwnAt mainTid rb ∗ ownMtFrag (atTid mainTid (fragStdout outBytes)) ∗ erasedNoMem) ⊢ wpStepMode .tot Program.pureMem Φ_exit mainTid E pc W := by
  rw [wpStepMode_eq, wpPreMode_eq, wpPreModeStop_eq, wpOneStepModeStop_eq]
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  rw [mtStateInterpStop_eq]
  let cF := ownMtFrag (Extra := Extra) (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 svc0WordU))); let oF := ownMtFrag (Extra := Extra) (atTid mainTid (fragStdout outBytes))
  let Pool := iprop((if ms.shared.groupExit.isNone then blockedRegsPoolU (Extra := Extra) ms (ms.nextTid - 1) else iprop(emp)) ∗
    (if ms.shared.groupExit.isNone then ownExclMonAuth (Extra := Extra) ms else iprop(emp)))
  let Pre := iprop(cF ∗ regsOwnAt mainTid rb ∗ oF ∗ erasedNoMem); let Rest := iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ Pool)
  refine (entails_of_eq (Q := iprop(⌜∀ ts, ms.threads mainTid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ ∗ ⌜MtStateWfU ms⌝ ∗ ⌜ms.procStatus = .Running ∨ termStop Φ_exit ms.ms tr⌝ ∗ Pre ∗ Rest))
    (by dsimp only [Pre, Rest, Pool, cF, oF]; ac_rfl)).trans (mtU_sep_pure_elim_l fun hrun_pc => mtU_sep_pure_elim_l fun hwf => mtU_sep_pure_elim_l fun hproc => ?_)
  by_cases hge : ms.shared.groupExit = none
  · obtain ⟨ts, hts, hrun⟩ := hwf.2.2.2.2.2.2.1 hge; obtain ⟨hpc, hfw⟩ := hrun_pc ts hts hrun
    obtain ⟨os, hl⟩ := (GhostMtState.threads_eq_some_iff ms mainTid ts).mp hts
    have hlive_os : liveOsTid ms mainTid = some os := liveOsTid_of_lthreads hl hrun
    have hfacts : iprop(Pre ∗ Rest) ⊢ _ := (Iris.BI.and_intro
      ((entails_of_eq (P := iprop(Pre ∗ Rest)) (Q := iprop(((cF ∗ regsOwnAt mainTid rb) ∗ ownMtStateAuth ms) ∗ (oF ∗ erasedNoMem ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ Pool)))
        (by dsimp only [Pre, Rest]; ac_rfl)).trans (Iris.BI.sep_elim_left.trans (mmap_oom_step_facts halign hargs ms os ts hwf hge hl hrun hpc hfw)))
      ((entails_of_eq (P := iprop(Pre ∗ Rest)) (Q := iprop((ownMtStateAuth ms ∗ oF) ∗ (cF ∗ regsOwnAt mainTid rb ∗ erasedNoMem ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ Pool)))
        (by dsimp only [Pre, Rest]; ac_rfl)).trans (Iris.BI.sep_elim_left.trans ((ownMtStateAuth_frag_agree ms _).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ =>
          let hts_s := (machineRelProp_iff_linux _ _).mp (projectTid_atTid mainTid (fragStdout outBytes) ▸ ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1)
          (hts_s.2.2.2.2.2.2.2.2.2.2.2.2.1 : StdoutViewRel (ms.toThreadSingle ts).os none (.batch outBytes)).2.2))))).trans Iris.BI.pure_and.mp
    refine (Iris.BI.and_intro hfacts .rfl).trans (Iris.BI.persistent_and_sep.mp.trans (mtU_sep_pure_elim_l fun ⟨⟨⟨ms'_ex, hprog⟩, hall⟩, hout_ms⟩ => ?_))
    refine (Iris.BI.wand_intro ?_).trans (MtIris.fupd_mask_intro (coPset_empty_sub E))
    refine (mtU_sep_pure_intro_l (by rw [threadCanStepOrDoneU_eq]; exact Or.inr (Or.inr ⟨os, ms'_ex, hlive_os, hprog⟩) : ThreadCanStepOrDoneU Program.pureMem ms mainTid)
      (Iris.BI.forall_intro fun os' => Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_)).trans Iris.BI.or_intro_r
    refine (entails_of_eq (Q := iprop(⌜liveOsTid ms mainTid = some os' ∧ MtStep Program.pureMem ms.ms os' ms'_raw⌝ ∗ (|={∅, E}=> emp) ∗ Pre ∗ Rest)) (by ac_rfl)).trans
      (mtU_sep_pure_elim_l fun ⟨hlive', hmt⟩ => ?_)
    have hos' : os' = os := Option.some.inj (hlive'.symm.trans hlive_os)
    subst os'
    obtain ⟨ms', hms'_ms, hstepRel, hge', hnext', _, hva', hsig', hwf', hos', _, hrel', hdit', hfpcr', hpw, hmov', hhw'⟩ := hall ms'_raw hmt; rw [laterMode_tot, lcMode_tot]; refine Iris.BI.wand_intro ?_
    have hupd_m := ownMtStateAuth_update_alloc (Extra := Extra) (ms := ms) (ms' := ms') (f' := {}) hva' hsig'
      (fun ff hva hsig hrel => by have hu : ({} : MtMachineFrag) = UORA.unit := rfl; rw [hu, UORA.unit_left_id]; exact hrel' ff hva hsig hrel)
      mtTpidrDiscardOnly_unit (fun ff hdit => by have hu : ({} : MtMachineFrag) = UORA.unit := rfl; rw [hu, UORA.unit_left_id]; exact hdit' ff hdit)
      (hfpcr' := hfpcr')
      (hmov' := fun _ => hmov')
      (hhw' := fun ff _ hhw => by have hu : ({} : MtMachineFrag) = UORA.unit := rfl; rw [hu, UORA.unit_left_id]; exact hhw' ff hhw)
    have hupd_tc : iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ erasedNoMem) ⊢ |==> iprop(∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem') :=
      Iris.BI.wand_elim (Iris.BI.exists_elim fun rem => Iris.BI.wand_intro ((traceChan_step_erasedNoMem tr _ rem).trans (Iris.BIUpdate.mono (Iris.BI.sep_elim_left.trans (Iris.BI.exists_intro rem)))))
    refine (entails_of_eq (Q := iprop((|={∅, E}=> emp) ∗ ((ownMtStateAuth ms ∗ ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedNoMem)) ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (emp ∗ cF ∗ regsOwnAt mainTid rb ∗ oF ∗ Pool)))) (by dsimp only [Pre, Rest]; ac_rfl)).trans
      ((Iris.BI.sep_mono .rfl (((Iris.BI.sep_mono (bupd_sep hupd_m hupd_tc) .rfl).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_))).trans MtIris.bupd_fupd)).trans
        (MtIris.fupd_frame_l.trans ((MtIris.fupd_mono (MtIris.fupd_frame_r.trans (MtIris.fupd_mono Iris.BI.emp_sep.mp))).trans MtIris.fupd_trans)))
    rw [ownMtFrag_unit]
    refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro ms')
    refine mtU_sep_pure_intro_l ⟨hms'_ms, hstepRel⟩ ?_
    have hsi' : iprop(ownMtStateAuth (Extra := Extra) ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem')) ⊢
        MtStateInterpStop Program.pureMem (termStop Φ_exit) ms' (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) := by
      have hintro := mtStateInterpStop_intro (Extra := Extra) (prog := Program.pureMem) (stop := termStop Φ_exit) (tr := tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) hwf'
        (Or.inr ⟨.oom (ProcessOomOutcome.ofOsState ms'.ms.toLinuxOsState), Or.inr ⟨by simp [MtState.procStatus, SharedLinuxState.procStatus, GhostMtState.shared] at hge' ⊢; simp [hge'], rfl⟩,
          hpost ms'.ms _ _ (by simp only [ProcessOomOutcome.ofOsState]; change ProcessOutcome.traceStreamBytes .stdout ms'.toLinuxOsState.trace = _; rw [hos']; exact hout_ms)⟩)
      rw [show mtIsMultiThreaded ms' = mtIsMultiThreaded ms by simp [mtIsMultiThreaded, hnext'], hge'] at hintro; simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hintro
      exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr) |>.trans (entails_of_eq (Q := iprop(ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem') ∗ emp ∗ emp)) (by ac_rfl))).trans hintro
    rw [show threadNextU ms' mainTid = .done by rw [threadNextU_eq]; simp [hge'], threadContOf_done, show (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else iprop(emp)) = iprop(emp) by rw [hnext']; simp]
    exact (entails_of_eq (Q := iprop((ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem')) ∗ (emp ∗ emp ∗ cF ∗ regsOwnAt mainTid rb ∗ oF ∗ Pool))) (by ac_rfl)).trans
      (Iris.BI.sep_mono hsi' (Iris.BI.sep_elim_left.trans (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono hpw .rfl))))))
  · rcases hproc with hr | hstop
    · exact False.elim (hge ((mtStateWfU_procStatus_running_iff hwf).mp hr))
    · exact (Iris.BI.pure_intro hstop).trans (Iris.BI.or_intro_l.trans fupd_drop_mask)

/-- **Theorem 1a (Strict OOM Policy)**: `exit_group(42)` never hits `.oom` (`wpStepMode_exit_group_gen`). -/
public theorem oom_policy_strict :
    Arm64.Process.ProcessRunsToOutcome Program.pureMem (MtState.ofSingle exit42InitState) (fun term _ => match term with | .exited out => out.exitCode = 42#64 | .oom _ => False) := by
  let Φ : TermOutcome → List Arm64.Effect → Prop := fun term _ => match term with | .exited out => out.exitCode = 42#64 | .oom _ => False
  have ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon⟩ := mkOomDemoState_valid [movzX0_42Word, movzX8_94Word, svc0Word] (by decide) RegFile.empty [] 0
  refine single_twp_outcome_adequacy (Extra := DefaultExtra) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := oomDemoInitFrag_hwMon _ _ _ _)
  rw [twp_eq, twpGen_eq, ← wpModeStop_tot]; refine discard_to_erased ?_
  let rb0 := MachineRegs.ofState exit42InitState; let rb1 := { rb0 with x0 := 42#64 }; let rb2 := { rb1 with x8 := SYS_EXIT_GROUP }
  let c0 := ownMtFrag (Extra := DefaultExtra) (atTid mainTid (AtomSep.fragCodeAt demoBase (leBytes32 movzX0_42Word)))
  let c1 := ownMtFrag (Extra := DefaultExtra) (atTid mainTid (AtomSep.fragCodeAt (demoBase + 4#64) (leBytes32 movzX8_94Word)))
  let c2 := ownMtFrag (Extra := DefaultExtra) (atTid mainTid (AtomSep.fragCodeAt (demoBase + 8#64) (leBytes32 svc0WordU)))
  let osF := iprop(ownMtFrag (Extra := DefaultExtra) (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗ ownMtFrag (atTid mainTid (fragFsEntries (.own 1) ({} : FsState).entries)))
  simp only [oomDemoInitFrag, fragCodeAt_split3, svc0Word, atTid_op, ownMtFrag_op, ← regsOwnAt_eq]
  refine (entails_of_eq (Q := iprop(c0 ∗ regsOwnAt mainTid rb0 ∗ erasedNoMem ∗ (c1 ∗ c2 ∗ osF))) (by dsimp only [c0, c1, c2, osF, svc0WordU]; ac_rfl)).trans ?_
  refine stepStop_erased (pc := demoBase) (pc' := demoBase + 4#64) (rb := rb0) (rb' := rb1) (by decide) dec_movzX0_42 (by decide) (by decide) (by simpa [rb1] using eval_movz 0#5 42#16 demoBase rb0 (Or.inl rfl)) ?_
  refine (entails_of_eq (Q := iprop(c1 ∗ regsOwnAt mainTid rb1 ∗ erasedNoMem ∗ (c2 ∗ osF))) (by ac_rfl)).trans ?_
  refine stepStop_erased (pc := demoBase + 4#64) (pc' := demoBase + 8#64) (rb := rb1) (rb' := rb2) (by decide) dec_movzX8_94 (by decide) (by decide)
    (by simpa [rb2, SYS_EXIT_GROUP, show (8#5 : BitVec 5) ≠ 0#5 by decide, show demoBase + 4#64 + 4#64 = demoBase + 8#64 by decide] using eval_movz 8#5 94#16 (demoBase + 4#64) rb1 (Or.inr rfl)) ?_
  have hexit := wpStepMode_exit_group_gen (Extra := DefaultExtra) (m := .tot) (prog := Program.pureMem) (Φ_exit := fun _ => Φ) (tid := mainTid) (E := ⊤) (pc := demoBase + 8#64) (rb := rb2) (outBytes := []) (errBytes := []) (dq := .own 1)
    (entries := ({} : FsState).entries) (P_tc := erasedNoMem) (W := wpMode .tot Program.pureMem (fun _ => Φ)) rfl (by decide) rfl (fun _ ms ms' _ tr rem _ _ _ =>
      (traceChan_step_erasedNoMem tr (mtStepEffects Program.pureMem ms _ ms') rem).trans (Iris.BIUpdate.mono (mtU_sep_pure_intro_l (by show (rb2.x0 &&& 0xff#64) = 42#64; decide) (Iris.BI.sep_elim_left.trans (Iris.BI.exists_intro_trans rem .rfl)))))
  rw [wpModeStop_tot, ← twpGen_eq, ← wpMode_tot]
  exact (entails_of_eq (Q := iprop(c2 ∗ regsOwnAt mainTid rb2 ∗ osF ∗ erasedNoMem)) (by ac_rfl)).trans ((entails_of_eq (Q := _) (by dsimp only [c2, osF]; ac_rfl)).trans (hexit.trans wpStepMode_to_wpMode))

private theorem mmapOom_run (stdoutPrefix : List (BitVec 8)) (physAvail : Nat) (Φ : TermOutcome → List Arm64.Effect → Prop)
    (hsvc : let rb0 := MachineRegs.ofState (mmapOomInitState stdoutPrefix physAvail)
      iprop(ownMtFrag (Extra := DefaultExtra) (atTid mainTid (AtomSep.fragCodeAt demoBase (leBytes32 svc0WordU))) ∗ regsOwnAt mainTid rb0 ∗ ownMtFrag (atTid mainTid (fragStdout stdoutPrefix)) ∗ erasedNoMem) ⊢
        wpStepMode .tot Program.pureMem (fun _ => Φ) mainTid ⊤ demoBase (wpMode .tot Program.pureMem (fun _ => Φ))) :
    Arm64.Process.ProcessRunsToOutcome Program.pureMem (MtState.ofSingle (mmapOomInitState stdoutPrefix physAvail)) Φ := by
  have ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon⟩ := mkOomDemoState_valid [svc0Word] (by decide) mmapOomRegs stdoutPrefix physAvail
  refine single_twp_outcome_adequacy (Extra := DefaultExtra) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := oomDemoInitFrag_hwMon _ _ _ _)
  rw [twp_eq, ← wpMode_tot]; refine discard_to_erased ?_; have hcode : demoBytes [svc0Word] = leBytes32 svc0WordU := by decide
  simp only [oomDemoInitFrag, hcode, atTid_op, ownMtFrag_op, ← regsOwnAt_eq]
  exact (entails_of_eq (Q := iprop((ownMtFrag (atTid mainTid (AtomSep.fragCodeAt demoBase (leBytes32 svc0WordU))) ∗ regsOwnAt mainTid (MachineRegs.ofState (mmapOomInitState stdoutPrefix physAvail)) ∗
    ownMtFrag (atTid mainTid (fragStdout stdoutPrefix)) ∗ erasedNoMem) ∗ (ownMtFrag (atTid mainTid (fragStderr [])) ∗ ownMtFrag (atTid mainTid (fragFsEntries (.own 1) ({} : FsState).entries))))) (by ac_rfl)).trans (Iris.BI.sep_elim_left.trans (hsvc.trans wpStepMode_to_wpMode))

/-- **Theorem 1b (OOM-Tolerant Policy)**: OOMing `SYS_mmap` discharged directly via `wpStepMode_oom_gen`. -/
public theorem oom_policy_tolerant (physAvail : Nat) :
    Arm64.Process.ProcessRunsToOutcome Program.pureMem (MtState.ofSingle (mmapOomInitState [] physAvail)) (fun term _ => match term with | .exited out => out.exitCode = 42#64 | .oom _ => True) := by
  let Φ : TermOutcome → List Arm64.Effect → Prop := fun term _ => match term with | .exited out => out.exitCode = 42#64 | .oom _ => True
  refine mmapOom_run [] physAvail Φ ?_; intro rb0
  have hoom := wpStepMode_oom_gen (Extra := DefaultExtra) (m := .tot) (prog := Program.pureMem) (Φ_exit := fun _ => Φ) (tid := mainTid) (E := ⊤) (pc := demoBase)
    (Pre := iprop(ownMtFrag (atTid mainTid (AtomSep.fragCodeAt demoBase (leBytes32 svc0WordU))) ∗ regsOwnAt mainTid rb0)) (P_tc := erasedNoMem) (W := wpMode .tot Program.pureMem (fun _ => Φ))
    (fun ms os ts _ hwf hge hl hrun hpc hfw => (mmap_oom_step_facts (by decide) (mmapOomInit_args [] physAvail) ms os ts hwf hge hl hrun hpc hfw).trans
      (Iris.BI.pure_mono fun ⟨hex, hall⟩ => ⟨hex, fun ms'_raw hmt => let ⟨ms', hms', hrel', h1, h2, hself, h3, h4, h5, _, h7, h8, h9, _, _, _, _⟩ := hall ms'_raw hmt; ⟨ms', hms', hrel', h1, h2, hself, h3, h4, h5, h7, h8, h9⟩⟩))
    (fun os ms ms' tr rem _ _ => (traceChan_step_erasedNoMem tr (mtStepEffects Program.pureMem ms os ms') rem).trans (Iris.BIUpdate.mono (mtU_sep_pure_intro_l trivial (Iris.BI.sep_elim_left.trans (Iris.BI.exists_intro_trans rem .rfl)))))
  exact (entails_of_eq (Q := iprop(((ownMtFrag (atTid mainTid (AtomSep.fragCodeAt demoBase (leBytes32 svc0WordU))) ∗ regsOwnAt mainTid rb0) ∗ erasedNoMem) ∗ ownMtFrag (atTid mainTid (fragStdout [])))) (by ac_rfl)).trans (Iris.BI.sep_elim_left.trans hoom)

/-- **Theorem 1c (Prefix-Safe OOM Policy)**: OOMing `SYS_mmap` hits `.oom oomOut` with `oomOut.stdout = stdoutPrefix`. -/
public theorem oom_policy_prefix_safe (stdoutPrefix : List (BitVec 8)) (physAvail : Nat) :
    Arm64.Process.ProcessRunsToOutcome Program.pureMem (MtState.ofSingle (mmapOomInitState stdoutPrefix physAvail))
      (fun term _ => match term with | .exited out => out.stdout = stdoutPrefix ∧ out.exitCode = 42#64 | .oom oomOut => oomOut.stdout = stdoutPrefix) := by
  let Φ : TermOutcome → List Arm64.Effect → Prop := fun term _ => match term with | .exited out => out.stdout = stdoutPrefix ∧ out.exitCode = 42#64 | .oom oomOut => oomOut.stdout = stdoutPrefix
  refine mmapOom_run stdoutPrefix physAvail Φ ?_; intro rb0
  exact wpStepMode_mmap_oom_stdout (Extra := DefaultExtra) (Φ_exit := fun _ => Φ) (E := ⊤) (pc := demoBase) (rb := rb0) (outBytes := stdoutPrefix)
    (W := wpMode .tot Program.pureMem (fun _ => Φ)) (by decide) (mmapOomInit_args stdoutPrefix physAvail) (fun _ _ _ hout => hout)

/-! ## Section 4: Function-Level CPS `EntryCallOk` (`entryCallOk_adequacy`) -/

private def memReadSnap (m : Memory) : MachineFrag := { ({} : MachineFrag) with dataMem := fun a => if (m.perm a).r = true ∧ m.metaReadable a = true then some (.inr (Iris.DFrac.discard, Iris.toAgree ⟨m.read8 a⟩)) else none }
private theorem codeWordsAt_rel {s0 : Arm64.State} {entry : BitVec 64} {words : List (BitVec 32)} (hlen : words.length ≤ 16) (hcode : codeWordsAt s0.mem entry words)
    (hic : ∀ i < 4 * words.length, s0.icache (entry + BitVec.ofNat 64 i) = .synced) (withSnap : Bool) :
    let f0 := AtomSep.fragCodeAt entry (demoBytes words) • (fragRegs (MachineRegs.ofState s0) • (if withSnap then memReadSnap s0.mem else {}))
    MtMachineRelProp (GhostMtState.ofSingle s0) (atTid mainTid f0) ∧ MtTpidrDiscardOnly (atTid mainTid f0) := by
  have hblen : (demoBytes words).length ≤ 64 := by rw [demoBytes_len]; omega
  refine ⟨?_, (mtTpidrDiscardOnly_atTid_iff mainTid _).mpr (by cases withSnap <;> exact tpidrDiscardOnly_none)⟩
  rw [mtMachineRelProp_ofSingle_iff, machineRelProp_iff_linux]
  have hcode_some : ∀ a ag,
      (AtomSep.fragCodeAt entry (demoBytes words) • (fragRegs (MachineRegs.ofState s0) • (if withSnap then memReadSnap s0.mem else {}))).codeMem a = some ag →
      ∃ (i : Nat) (hi : i < (demoBytes words).length), a = entry + BitVec.ofNat 64 i ∧ ag = Iris.toAgree ⟨(demoBytes words)[i]'hi⟩ := fun a ag ha => by
    have ha' : (AtomSep.fragCodeAt entry (demoBytes words)).codeMem a = some ag := by
      cases withSnap <;> (
        change (AtomSep.fragCodeAt entry (demoBytes words)).codeMem a • ((none : Option CodeCellUR) • (none : Option CodeCellUR)) = some ag at ha
        cases h : (AtomSep.fragCodeAt entry (demoBytes words)).codeMem a with
        | none => rw [h] at ha; cases ha
        | some _ => rw [h] at ha; exact ha)
    exact fragCodeAt_codeMem_some _ _ _ _ hblen ha'
  refine ⟨⟨by cases withSnap <;> rfl, by cases withSnap <;> exact trivial, (fun _ hk => by cases withSnap <;> cases hk),
    ⟨fun a ag ha => by
      obtain ⟨i, hi, hae, _⟩ := hcode_some a ag ha
      have hi' : i < 4 * words.length := by rwa [demoBytes_len] at hi
      simp [arm64LinuxCpuView, hae, hic i hi', ICacheState.rank],
     fun _ _ hr => by cases withSnap <;> cases hr⟩,
    ⟨?_, ?_, by cases withSnap <;> exact linuxRelProp_unit s0⟩⟩, by cases withSnap <;> trivial, by cases withSnap <;> exact ⟨trivial, trivial, trivial, trivial⟩⟩
  · intro a c hc; cases withSnap with
    | false => cases hc
    | true =>
      have hc' : (memReadSnap s0.mem).dataMem a = some c := hc; dsimp only [memReadSnap] at hc'; split at hc'
      · next hrm => cases Option.some.inj hc'; exact ⟨Iris.DFrac.valid_discard, s0.mem.read8 a, rfl, (mem_metaReadable_iff_not_isLazyFree s0.mem a).mp hrm.2, rfl, hrm.1⟩
      · cases hc'
  · intro a ag ha
    obtain ⟨i, hi, hae, hbe⟩ := hcode_some a ag ha; obtain ⟨hp, hmr, hr8⟩ := hcode i hi
    exact ⟨(demoBytes words)[i]'hi, hbe, hae ▸ hp, (mem_metaReadable_iff_not_isLazyFree s0.mem a).mp (hae ▸ hmr), hae ▸ hr8⟩

private theorem calleeSaved_eq_of_machineRegs {s0 sf : Arm64.State} (h : MachineRegs.ofState sf = { MachineRegs.ofState s0 with x0 := sf.regs.read 0#5 })
    (i : BitVec 5) (hi1 : 19 ≤ i.toNat) (hi2 : i.toNat ≤ 29) : sf.regs.read i = s0.regs.read i := by
  have hi : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 := by bv_omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (first | exact congrArg MachineRegs.x19 h | exact congrArg MachineRegs.x20 h | exact congrArg MachineRegs.x21 h | exact congrArg MachineRegs.x22 h | exact congrArg MachineRegs.x23 h
           | exact congrArg MachineRegs.x24 h | exact congrArg MachineRegs.x25 h | exact congrArg MachineRegs.x26 h | exact congrArg MachineRegs.x27 h | exact congrArg MachineRegs.x28 h | exact congrArg MachineRegs.x29 h)

private theorem entryCall_here {Extra : Nat → Iris.GFunctor} {stop : MtState → List Arm64.Effect → Prop} {pc : BitVec 64} {f : MtMachineFrag} {P : MtIPropFor Extra}
    (h : ∀ (msf : GhostMtState) trf tsf, msf.shared.groupExit = none → msf.threads mainTid = some tsf → msf.ms.threads mainTid = some tsf → tsf.status = .Running → tsf.pc = pc →
      MtMachineRelProp msf f → MtDitRel msf f → iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) trf rem) ∗ P) ⊢ ⌜stop msf.ms trf⌝) :
    iprop(ownMtFrag (Extra := Extra) f ∗ P) ⊢ wpModeStop .tot Program.pureMem stop mainTid ⊤ pc := by
  refine wpModeStop_here_fupd (Iris.BI.forall_intro fun msf => Iris.BI.forall_intro fun trf => Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
  rw [mtStateInterpStop_eq]
  let Pool := iprop((if msf.shared.groupExit.isNone then blockedRegsPoolU (Extra := Extra) msf (msf.nextTid - 1) else iprop(emp)) ∗
    (if msf.shared.groupExit.isNone then ownExclMonAuth (Extra := Extra) msf else iprop(emp)))
  refine (entails_of_eq (Q := iprop(⌜∀ ts, msf.threads mainTid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ ∗ ⌜MtStateWfU msf⌝ ∗ ⌜msf.procStatus = .Running ∨ stop msf.ms trf⌝ ∗
    (ownMtStateAuth msf ∗ ownMtFrag f) ∗ ((∃ rem : Nat, ownTraceChanAuth trf rem) ∗ P) ∗ (ownSpawnAuth (mtIsMultiThreaded msf) ∗ Pool))) (by dsimp only [Pool]; ac_rfl)).trans
    (mtU_sep_pure_elim_l fun hrun_pc => mtU_sep_pure_elim_l fun hwf => mtU_sep_pure_elim_l fun hproc => ?_)
  by_cases hge : msf.shared.groupExit = none
  · obtain ⟨tsf, htsf, hrunf⟩ := hwf.2.2.2.2.2.2.1 hge; have hpcf : tsf.pc = pc := (hrun_pc tsf htsf hrunf).1
    obtain ⟨os, hl⟩ := (GhostMtState.threads_eq_some_iff msf mainTid tsf).mp htsf
    have hos : os = mainTid := ((mtStateWfU_coupled hwf).1 mainTid os tsf hl).mp rfl
    have htsf_ms : msf.ms.threads mainTid = some tsf := hos ▸ ((mtStateWfU_coupled hwf).2.1 mainTid os tsf hl hrunf).2.2
    have hst : iprop(ownMtStateAuth (Extra := Extra) msf ∗ ownMtFrag f) ⊢ ⌜MtMachineRelProp msf f ∧ MtDitRel msf f⌝ :=
      (Iris.BI.and_intro ((ownMtStateAuth_frag_agree msf _).trans (Iris.BI.pure_mono fun h => h.2.2)) (ownMtStateAuth_frag_ditRel msf _)).trans Iris.BI.pure_and.mp
    exact (Iris.BI.sep_mono hst .rfl).trans (mtU_sep_pure_elim_l fun ⟨hrel, hdit⟩ => (Iris.BI.sep_elim_left.trans (h msf trf tsf hge htsf htsf_ms hrunf hpcf hrel hdit)).trans fupd_drop_mask)
  · rcases hproc with hr | hstop
    · exact False.elim (hge ((mtStateWfU_procStatus_running_iff hwf).mp hr))
    · exact (Iris.BI.pure_intro hstop).trans fupd_drop_mask

/-- **Theorem 2 (`EntryCallOk`)**: concrete 2-instruction leaf `ADD X0, X0, X1; RET` via `entryCallOk_adequacy`. -/
public theorem add_leaf_entryCallOk (entry a b : BitVec 64) :
    Arm64.Process.EntryCallOk Program.pureMem entry (addLeafPre entry a b) (addLeafPost a b) := by
  refine entryCallOk_adequacy (Extra := DefaultExtra) fun ms0 ts0 hts0 _ hrun0 _ _ hpre => ?_
  obtain ⟨halign, _, s0, rfl, hx0, hx1, hva, hsp1, hsp2, hrl, hfpcr, hmov0, hcode, hic⟩ := hpre
  have hts0_eq : ts0 = ThreadState.ofSingle s0 := (by simpa [MtState.ofSingle] using hts0 : ThreadState.ofSingle s0 = ts0).symm
  subst hts0_eq; have hs0_run : s0.status = .Running := hrun0
  let f0 := atTid mainTid (AtomSep.fragCodeAt entry (demoBytes [addX0X0X1Word, retX30Word]) • (fragRegs (MachineRegs.ofState s0) • memReadSnap s0.mem))
  have ⟨hrel0, hdisc0⟩ := codeWordsAt_rel (by decide) hcode hic true
  have hhw0 : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 :=
    ⟨⟨(mtExclMonAddrUnknownOnly_atTid_iff mainTid _).mpr trivial,
      fun _ _ _ => by dsimp only [f0, atTid, toThreadCpu]; split <;> trivial,
      fun _ => by dsimp only [f0, atTid, toThreadCpu]; split <;> trivial,
      fun _ ⟨_, hc⟩ => by dsimp only [f0, atTid, toThreadCpu] at hc; split at hc <;> cases hc⟩,
      ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
  refine ⟨mtStateWfU_ofSingle hs0_run, by simp [mtIsMultiThreaded, GhostMtState.ofMain, GhostMtState.nextTid, mainTid], rfl, hva, (mtSigStateInv_ofSingle_iff s0).mpr ⟨hsp1, hsp2, hrl⟩, (mtFpcrInv_ofSingle_iff s0).mpr hfpcr, (mtMovprfxInv_ofSingle_iff s0).mpr hmov0, f0, 0, hrel0, hdisc0, mtDitRel_atTid _ _ _, (mtExclMonUnknownOnly_atTid_iff mainTid _).mpr trivial, hhw0, ?_⟩
  rw [← wpModeStop_tot]; refine discard_to_erased ?_
  let rb0 := MachineRegs.ofState s0; let rb1 := { rb0 with x0 := rb0.x0 + rb0.x1 }
  let c0 := ownMtFrag (Extra := DefaultExtra) (atTid mainTid (AtomSep.fragCodeAt entry (leBytes32 addX0X0X1Word)))
  let c1 := ownMtFrag (Extra := DefaultExtra) (atTid mainTid (AtomSep.fragCodeAt (entry + 4#64) (leBytes32 retX30Word)))
  let sn := ownMtFrag (Extra := DefaultExtra) (atTid mainTid (memReadSnap s0.mem))
  dsimp only [f0]; simp only [fragCodeAt_split2, atTid_op, ownMtFrag_op, ← regsOwnAt_eq]
  refine (entails_of_eq (Q := iprop(c0 ∗ regsOwnAt mainTid rb0 ∗ erasedNoMem ∗ (c1 ∗ sn))) (by dsimp only [c0, c1, sn]; ac_rfl)).trans ?_
  refine stepStop_erased (pc := entry) (pc' := entry + 4#64) (rb := rb0) (rb' := rb1) halign dec_addX0X0X1 (by decide) (by decide) (eval_add_x0_x1 entry rb0) ?_
  refine (entails_of_eq (Q := iprop(c1 ∗ regsOwnAt mainTid rb1 ∗ erasedNoMem ∗ sn)) (by ac_rfl)).trans ?_
  refine stepStop_erased (pc := entry + 4#64) (pc' := rb1.x30) (rb := rb1) (rb' := rb1) (by bv_omega) dec_retX30 (by decide) (by decide) (eval_ret_x30 (entry + 4#64) rb1) ?_
  refine (entails_of_eq (Q := iprop((ownMtFrag (atTid mainTid (fragRegs rb1)) ∗ sn) ∗ erasedNoMem)) (by rw [regsOwnAt_eq]; ac_rfl)).trans ?_
  rw [← ownMtFrag_op]; refine entryCall_here fun msf _ tsf hge htsf htsf_ms hrunf hpcf hrel _ => Iris.BI.pure_intro ?_
  have hts_f := ((mtMachineRelProp_threadSingle_iff htsf _).mp hrel).2.1; rw [projectTid_op, projectTid_atTid, projectTid_atTid, machineRelProp_iff_linux] at hts_f
  have hrb_f : MachineRegs.ofState (msf.toThreadSingle tsf) = rb1 := hts_f.1
  have hx0f : tsf.regs.read 0#5 = a + b := by simpa [MachineRegs.ofState, MtState.toThreadSingle, rb1, rb0, hx0, hx1] using congrArg MachineRegs.x0 hrb_f
  have hrb_eq : MachineRegs.ofState (msf.toThreadSingle tsf) = { MachineRegs.ofState s0 with x0 := (msf.toThreadSingle tsf).regs.read 0#5 } := by
    rw [hrb_f, show rb1 = { MachineRegs.ofState s0 with x0 := a + b } by simp [rb1, rb0, MachineRegs.ofState, hx0, hx1]]; change { MachineRegs.ofState s0 with x0 := a + b } = { MachineRegs.ofState s0 with x0 := tsf.regs.read 0#5 }; rw [hx0f]
  refine ⟨tsf, htsf_ms, hge, hrunf, hpcf, by simpa [MachineRegs.ofState, MtState.toThreadSingle, ThreadState.ofSingle, rb1, rb0] using congrArg MachineRegs.sp hrb_f,
    fun i hi1 hi2 => calleeSaved_eq_of_machineRegs hrb_eq i hi1 hi2, ⟨ThreadState.ofSingle s0, tsf, by simp [MtState.ofSingle], htsf_ms, hx0f,
      by simpa [MachineRegs.ofState, MtState.toThreadSingle, ThreadState.ofSingle, rb1, rb0] using congrArg MachineRegs.x30 hrb_f, fun addr hr hmr => ?_⟩⟩
  have hc : (fragRegs rb1 • memReadSnap s0.mem).dataMem addr = some (.inr (Iris.DFrac.discard, Iris.toAgree ⟨s0.mem.read8 addr⟩)) := by
    simp only [MtState.ofSingle, SharedState.ofSingle] at hr hmr; change ((none : Option DataCellUR) • (memReadSnap s0.mem).dataMem addr) = _; simp [memReadSnap, hr, hmr]; rfl
  obtain ⟨_, _, hag, hmr', hr8', hperm'⟩ := hts_f.2.2.2.2.1 addr _ hc; exact ⟨hperm', (mem_metaReadable_iff_not_isLazyFree msf.shared.mem addr).mpr hmr', (DiscreteVal.mk.inj (Iris.Agree.toAgree_inj hag)).symm ▸ hr8'⟩

/-! ## Section 5: Function-Level Constant-Time `EntryCallCt` (`entryCallCt_adequacy`) -/

private theorem ctXorAdd_mem_invariant {entry : BitVec 64} {s0 : Arm64.State} (halign : entry.toNat % 4 = 0) (hs0_run : s0.status = .Running) (hs0_pc : s0.pc = entry)
    (hunm : Program.pureMem.fetchMem s0.mem (s0.regs.read 30#5) = none) (hmov0 : s0.sve.pendingMovprfx = none)
    (hdel0 : ∀ sig, isDeliverableSig (MtState.ofSingle s0) (ThreadState.ofSingle s0) sig = false)
    (hcode : codeWordsAt s0.mem entry [addX0X0X1Word, eorX0X0X2Word, retX30Word])
    (hic : ∀ i < 12, s0.icache (entry + BitVec.ofNat 64 i) = .synced) :
    ∀ ms1 tr1, MtStepsTrace Program.pureMem (MtState.ofSingle s0) ms1 tr1 → Program.pureMem.fetchMem ms1.shared.mem (s0.regs.read 30#5) = none := by
  have hrel0 : MtMachineRelProp (GhostMtState.ofSingle s0) (atTid mainTid (AtomSep.fragCodeAt entry (demoBytes [addX0X0X1Word, eorX0X0X2Word, retX30Word]))) :=
    mtMachineRelProp_mono_left (by simpa [atTid_op] using (codeWordsAt_rel (by decide) hcode hic false).1)
  rw [fragCodeAt_split3, atTid_op, atTid_op] at hrel0
  have hts0 : (GhostMtState.ofSingle s0).threads mainTid = some (ThreadState.ofSingle s0) := by simp [GhostMtState.threads_ofSingle]
  have hrel12 : MtMachineRelProp (GhostMtState.ofSingle s0) (atTid mainTid (AtomSep.fragCodeAt (entry + 4#64) (leBytes32 eorX0X0X2Word)) • atTid mainTid (AtomSep.fragCodeAt (entry + 8#64) (leBytes32 retX30Word))) :=
    mtMachineRelProp_mono_left (ORA.comm (x := atTid mainTid (AtomSep.fragCodeAt entry (leBytes32 addX0X0X1Word))) ▸ hrel0)
  have hf0 : Program.pureMem.fetchMem s0.mem entry = some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) := fetchMem_of_mtCode hts0 halign dec_addX0X0X1 (mtMachineRelProp_mono_left hrel0)
  have hf1 : Program.pureMem.fetchMem s0.mem (entry + 4#64) = some (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) := fetchMem_of_mtCode hts0 (by bv_omega) dec_eorX0X0X2 (mtMachineRelProp_mono_left hrel12)
  have hf2 : Program.pureMem.fetchMem s0.mem (entry + 8#64) = some (.ret (.gpr 30#5)) := fetchMem_of_mtCode hts0 (by bv_omega) dec_retX30 (mtMachineRelProp_mono_left (ORA.comm (x := atTid mainTid (AtomSep.fragCodeAt (entry + 4#64) (leBytes32 eorX0X0X2Word))) ▸ hrel12))
  have hfs_eq : ∀ (ms : MtState) (ts : ThreadState) (off : Nat), off + 4 ≤ 12 → ms.shared.icache = s0.icache → ts.pc = entry + BitVec.ofNat 64 off →
      Program.pureMem.fetchState (ms.toThreadSingle ts) = Program.pureMem.fetchMem ms.shared.mem (entry + BitVec.ofNat 64 off) := fun ms ts off hoff hic_ms hpc => by
    have hb : ∀ k < 4, (ms.toThreadSingle ts).icache (entry + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = .synced := fun k hk => by
      change ms.shared.icache _ = _; rw [hic_ms, show entry + BitVec.ofNat 64 off + BitVec.ofNat 64 k = entry + BitVec.ofNat 64 (off + k) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]; exact hic (off + k) (by omega)
    have h0 : (ms.toThreadSingle ts).icache (entry + BitVec.ofNat 64 off) = .synced := by simpa using hb 0 (by omega)
    have h1 : (ms.toThreadSingle ts).icache (entry + BitVec.ofNat 64 off + 1#64) = .synced := by simpa using hb 1 (by omega)
    have h2 : (ms.toThreadSingle ts).icache (entry + BitVec.ofNat 64 off + 1#64 + 1#64) = .synced := by
      rw [show entry + BitVec.ofNat 64 off + 1#64 + 1#64 = entry + BitVec.ofNat 64 off + BitVec.ofNat 64 2 by bv_omega]; exact hb 2 (by omega)
    have h3 : (ms.toThreadSingle ts).icache (entry + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64) = .synced := by
      rw [show entry + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64 = entry + BitVec.ofNat 64 off + BitVec.ofNat 64 3 by bv_omega]; exact hb 3 (by omega)
    have hall : (ms.toThreadSingle ts).allIcacheSynced (ms.toThreadSingle ts).pc 4 = true := by
      change (ms.toThreadSingle ts).allIcacheSynced ts.pc 4 = true
      rw [hpc]; simp only [CpuState.allIcacheSynced, h0, h1, h2, h3]; rfl
    simp only [CpuProgram.fetchState, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; change Program.pureMem.fetchMem ms.shared.mem ts.pc = _; rw [hpc]
  let Inv (ms : MtState) : Prop := ms.shared.mem = s0.mem ∧ ms.shared.icache = s0.icache ∧ ms.shared.sharedSigPending = 0#64 ∧ (ms.shared.groupExit = none → (∀ t, t ≠ mainTid → ms.threads t = none) ∧
    ∃ ts, ms.threads mainTid = some ts ∧ ts.status = .Running ∧ ts.futexWait = none ∧ ts.sigPending = s0.os.sigPending ∧ ts.sigMask = s0.os.sigMask ∧ ts.sigTrampolineDepth = 0 ∧ ts.regs.read 30#5 = s0.regs.read 30#5 ∧ ts.sve.pendingMovprfx = none ∧ (ts.pc = entry ∨ ts.pc = entry + 4#64 ∨ ts.pc = entry + 8#64 ∨ ts.pc = s0.regs.read 30#5))
  have hstep_inv : ∀ ms tid ms', Inv ms → MtStep Program.pureMem ms tid ms' → Inv ms' := fun ms tid ms' ⟨hmem, hic_ms, hsh_sp, hlive⟩ hmt => by
    have hge : ms.shared.groupExit = none := by cases hmt <;> assumption
    obtain ⟨honly, ts, hts, hrun, hfw, hsp, hsm, hdep, hlr, hmov, hpc⟩ := hlive hge
    have htid : tid = mainTid := Classical.byContradiction fun h => (by cases hmt <;> simp_all : ms.threads tid ≠ none) (honly tid h)
    subst htid; cases hmt with
    | exec _ hts' _ _ hf _ hexec =>
      rw [hts] at hts'; cases hts'
      have hpc_case (inst : Instr) (pc' : BitVec 64) (hm : execThreadPure ms mainTid ts inst = ms.applyThreadSingle mainTid ts (execInstPure inst (ms.toThreadSingle ts)) ts.exclMon false)
          (he : let s' := execInstPure inst (ms.toThreadSingle ts); s'.status = .Running ∧ s'.pc = pc' ∧ s'.mem = ms.shared.mem ∧ s'.os = (ms.toThreadSingle ts).os ∧ s'.icache = ms.shared.icache ∧ s'.regs.read 30#5 = ts.regs.read 30#5 ∧ s'.sve = ts.sve)
          (hpc' : pc' = entry ∨ pc' = entry + 4#64 ∨ pc' = entry + 8#64 ∨ pc' = s0.regs.read 30#5) : Inv (execThreadPure ms mainTid ts inst) := by
        obtain ⟨hr', hp', hm', hos', hic', hlr', hsve'⟩ := he; rw [hm]
        refine ⟨by simpa [MtState.applyThreadSingle, hmem] using hm', by simpa [MtState.applyThreadSingle, hic_ms] using hic', by simpa [MtState.applyThreadSingle] using hsh_sp, fun _ => ⟨fun t ht => by simp [MtState.applyThreadSingle, ht, honly t ht], ?_⟩⟩
        simp only [MtState.applyThreadSingle, BEq.rfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']; exact ⟨hr', trivial, by rw [hos']; exact hsp, by rw [hos']; exact hsm, hdep, hlr'.trans hlr, by rw [hsve']; exact hmov, hp' ▸ hpc'⟩
      rcases hpc with hpc | hpc | hpc | hpc
      · rw [hfs_eq ms ts 0 (by omega) hic_ms (by simpa using hpc)] at hf; simp only [BitVec.add_zero, hmem, hf0] at hf; cases Option.some.inj hf
        have hdet : execInst (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) (ms.toThreadSingle ts) =
            .det (execInstPure (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) (ms.toThreadSingle ts)) := by
          simp [execInst, execInstCore, MtState.toThreadSingle, hmov]
        rw [hdet] at hexec; cases hexec
        obtain ⟨hr', hp', hm', hos', _, _, _, hic', hrb'⟩ := eval_add_x0_x1 entry (MachineRegs.ofState (ms.toThreadSingle ts)) _ hrun hpc rfl
        exact hpc_case _ (entry + 4#64) rfl ⟨hr', hp', hm', hos', hic', by simpa [MachineRegs.ofState, MtState.toThreadSingle] using congrArg MachineRegs.x30 hrb', rfl⟩ (Or.inr (Or.inl rfl))
      · rw [hfs_eq ms ts 4 (by omega) hic_ms hpc, hmem, hf1] at hf; cases Option.some.inj hf
        have hdet : execInst (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) (ms.toThreadSingle ts) =
            .det (execInstPure (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) (ms.toThreadSingle ts)) := by
          simp [execInst, execInstCore, MtState.toThreadSingle, hmov]
        rw [hdet] at hexec; cases hexec
        obtain ⟨hr', hp', hm', hos', _, _, _, hic', hrb'⟩ := eval_eor_x0_x2 (entry + 4#64) (MachineRegs.ofState (ms.toThreadSingle ts)) _ hrun hpc rfl
        exact hpc_case _ (entry + 8#64) rfl ⟨hr', by simpa [show entry + 4#64 + 4#64 = entry + 8#64 by bv_omega] using hp', hm', hos', hic', by simpa [MachineRegs.ofState, MtState.toThreadSingle] using congrArg MachineRegs.x30 hrb', rfl⟩ (Or.inr (Or.inr (Or.inl rfl)))
      · rw [hfs_eq ms ts 8 (by omega) hic_ms hpc, hmem, hf2] at hf; cases Option.some.inj hf
        have hdet : execInst (.ret (.gpr 30#5)) (ms.toThreadSingle ts) =
            .det (execInstPure (.ret (.gpr 30#5)) (ms.toThreadSingle ts)) := by
          simp [execInst, execInstCore, MtState.toThreadSingle, hmov]
        rw [hdet] at hexec; cases hexec
        obtain ⟨hr', hp', hm', hos', _, _, _, hic', hrb'⟩ := eval_ret_x30 (entry + 8#64) (MachineRegs.ofState (ms.toThreadSingle ts)) _ hrun hpc rfl
        exact hpc_case _ (s0.regs.read 30#5) rfl ⟨hr', by simpa [MachineRegs.ofState, MtState.toThreadSingle, hlr] using hp', hm', hos', hic', by simpa [MachineRegs.ofState, MtState.toThreadSingle] using congrArg MachineRegs.x30 hrb', rfl⟩ (Or.inr (Or.inr (Or.inr rfl)))
      · simp only [CpuProgram.fetchState, MtState.toThreadSingle, hmem, hpc, hunm, ite_self] at hf; cases hf
    | exec_svc _ hts' _ _ hf _ _ | exec_svc_movprfx _ hts' _ _ hf _ =>
      rw [hts] at hts'; cases hts'
      rcases hpc with hpc | hpc | hpc | hpc
      · rw [hfs_eq ms ts 0 (by omega) hic_ms (by simpa using hpc)] at hf; simp [hmem, hf0] at hf
      · rw [hfs_eq ms ts 4 (by omega) hic_ms hpc, hmem, hf1] at hf; cases hf
      · rw [hfs_eq ms ts 8 (by omega) hic_ms hpc, hmem, hf2] at hf; cases hf
      · simp only [CpuProgram.fetchState, MtState.toThreadSingle, hmem, hpc, hunm, ite_self] at hf; cases hf
    | halt_unmapped _ _ _ _ _ _ => exact ⟨by simpa [MtState.applyThreadSingle, MtState.toThreadSingle] using hmem, by simpa [MtState.applyThreadSingle, MtState.toThreadSingle] using hic_ms, by simpa [MtState.applyThreadSingle] using hsh_sp, fun h => by simp [MtState.applyThreadSingle] at h⟩
    | deliver_sig _ _ hts' _ _ _ hdel _ =>
      rename_i sig _ _ _ _ _ _
      rw [hts] at hts'; cases hts'
      have hfalse : isDeliverableSig ms ts sig = false := by
        have h := hdel0 sig
        unfold isDeliverableSig deliverableStdSigs effectiveSigMask at h ⊢
        simpa [hsh_sp, hsp, hsm, MtState.ofSingle, SharedState.ofSingle, ThreadState.ofSingle] using h
      rw [hfalse] at hdel; cases hdel
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep' _ _ => rw [hts] at hts'; cases hts'; omega
    | futex_spurious_wake _ hts' _ hw _ | futex_deadlock_stutter _ hts' _ hw _ | futex_signal_wake _ _ hts' _ hw _ _ => rw [hts] at hts'; cases hts'; rw [hfw] at hw; cases hw
  have htr_inv : ∀ ms ms1 tr1, MtStepsTrace Program.pureMem ms ms1 tr1 → Inv ms → Inv ms1 := fun _ _ _ htr => by induction htr with | refl _ => exact id | step h1 _ ih => exact fun hI => ih (hstep_inv _ _ _ hI h1)
  intro ms1 tr1 htr; rw [(htr_inv _ _ _ htr ⟨rfl, rfl, rfl, fun _ => ⟨fun t ht => by simp [MtState.ofSingle, ht], ThreadState.ofSingle s0, by simp [MtState.ofSingle], hs0_run, rfl, rfl, rfl, rfl, rfl, hmov0, Or.inl hs0_pc⟩⟩).1]; exact hunm

private theorem stepStop_ct_dit {Extra : Nat → Iris.GFunctor} {stop : MtState → List Arm64.Effect → Prop}
    {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {ct : List Arm64.Effect} {F : MtIPropFor Extra}
    (hal : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst) (hns : inst ≠ .system false 0#16) (hnx : isExclStoreInstrU inst = false)
    (hmt_eq : ∀ ms os ts, execThreadPure ms os ts inst = ms.applyThreadSingle os ts (execInstPure inst (ms.toThreadSingle ts)) ts.exclMon false)
    (heff : ∀ s s' : State, s.dit = true → instEffects s s' inst = [])
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc' ∧ s'.mem = s.mem ∧ s'.os = s.os ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.icache = s.icache ∧ MachineRegs.ofState s' = rb')
    (hcont : iprop(regsOwnAt mainTid rb' ∗ ownMtFrag (ditFragAt mainTid .discard true) ∗ ctOnlyChan (ct ++ [.pc pc]) ∗ F) ⊢ wpModeStop .tot Program.pureMem stop mainTid ⊤ pc')
    (hfpcr : ∀ s : State, (execInstPure inst s).fpcr = s.fpcr)
    (hdet : ∀ s : State, execInstCore inst s = .det (execInstPure inst s) := by intro _; rfl)
    (hsve : ∀ s : State, (execInstPure inst s).sve = s.sve := by intro _; rfl)
    (hcpu : ∀ s : State, (execInstPure inst s).cpu = s.cpu := by intro _; rfl) :
    iprop(ownMtFrag (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 word))) ∗ regsOwnAt mainTid rb ∗ ownMtFrag (ditFragAt mainTid .discard true) ∗ ctOnlyChan ct ∗ F) ⊢ wpModeStop .tot Program.pureMem stop mainTid ⊤ pc := by
  let cF : MtIPropFor Extra := ownMtFrag (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 word)))
  let f : MtMachineFrag := atTid mainTid (fragRegs rb) • ditFragAt mainTid .discard true
  let f' : MtMachineFrag := atTid mainTid (fragRegs rb') • ditFragAt mainTid .discard true
  rw [wpModeStop_tot]
  refine Iris.BI.Entails.trans ?_ twpStop_fold
  rw [wpPreModeStop_eq]
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc hfw => ?_
  have hts : ms.threads mainTid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_eq : (ms.osTid mainTid).getD mainTid = os := by simp [GhostMtState.osTid, hl]
  have hts_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 mainTid os ts hl hrun).2.2
  have hagree :
      iprop((cF ∗ regsOwnAt mainTid rb ∗ ownMtFrag (ditFragAt mainTid .discard true) ∗ ctOnlyChan ct ∗ F) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
         MtMachineRelProp ms (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 word)) • f) ∧
         MtDitRel ms (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 word)) • f) ∧
         MtMovprfxInv ms⌝ := by
    have hpick :
        iprop((cF ∗ regsOwnAt mainTid rb ∗ ownMtFrag (ditFragAt mainTid .discard true) ∗ ctOnlyChan ct ∗ F) ∗
              ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 word)) • f)) := by
      rw [regsOwnAt_eq, ownMtFrag_op, ownMtFrag_op]
      exact (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ (cF ∗ (ownMtFrag (atTid mainTid (fragRegs rb)) ∗ ownMtFrag (ditFragAt mainTid .discard true)))) ∗
        (ctOnlyChan ct ∗ F ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))) (by dsimp only [cF]; ac_rfl)).trans Iris.BI.sep_elim_left
    exact hpick.trans ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
      ((Iris.BI.and_intro (ownMtStateAuth_frag_ditRel ms _) (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_and.mp.trans (Iris.BI.pure_mono fun ⟨⟨hva, hsig, hrel⟩, hdit, hmov_inv⟩ => ⟨hva, hsig, hrel, hdit, hmov_inv⟩)))
  refine (Iris.BI.and_intro hagree .rfl).trans (Iris.BI.persistent_and_sep.mp.trans (mtU_sep_pure_elim_l fun ⟨hva, hsig, hrel, hdit, hmov_inv⟩ => ?_))
  have hrb : machineRegsOfThread ts = rb := by
    have hregs := ((mtMachineRelProp_threadSingle_iff hts _).mp (mtMachineRelProp_mono_left (ORA.assoc (x := atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 word))) (y := atTid mainTid (fragRegs rb)) (z := ditFragAt mainTid .discard true) ▸ hrel))).2.1
    rw [projectTid_op, projectTid_atTid, projectTid_atTid, machineRelProp_iff_linux] at hregs; rw [machineRegsOfThread_eq_toThreadSingle]; exact hregs.1
  obtain ⟨hs_run, hs_pc, hs_mem, hs_os, hs_tp, hs_ef, hs_dit, hs_ic, hs_rb⟩ := heval (ms.toThreadSingle ts) hrun hpc (by rwa [← machineRegsOfThread_eq_toThreadSingle])
  have hts_dit : ts.dit = true := mtDitRel_dit_eq (mtDitRel_mono_right (mtDitRel_mono_right hdit)) hts rfl
  have hmov : ts.sve.pendingMovprfx = none := hmov_inv mainTid ts hts
  have hfetch := fetchState_of_mtCode hts hpc hal hdec (mtMachineRelProp_mono_left hrel)
  let s' := execInstPure inst (ms.toThreadSingle ts)
  let ms1 : GhostMtState := ms.applyThreadSingle mainTid ts s' ts.exclMon false
  have hms1_ms : ms1.ms = execThreadPure ms.ms os ts inst := by
    rw [hmt_eq ms.ms os ts]; simp [ms1, GhostMtState.applyThreadSingle, hos_eq, s']
  have hexec_eq : execInst inst (ms.toThreadSingle ts) = .det s' := by
    simp only [execInst, MtState.toThreadSingle, hmov, hdet, s']
  have hstep : MtStep Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst) :=
    MtStep.exec hge hts_ms hrun hfw hfetch hns (by rw [hexec_eq]; rfl)
  refine mtU_sep_pure_intro_l ⟨execThreadPure ms.ms os ts inst, hstep⟩ (Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_)
  refine (Iris.BI.sep_comm.mp).trans (mtU_sep_pure_elim_l fun hmt => ?_)
  have hms'_det : ms'_raw = execThreadPure ms.ms os ts inst := by
    cases hmt with
    | exec _ htid _ _ hf _ hrel' =>
      rw [hts_ms] at htid; cases htid; rw [hfetch] at hf; cases hf
      rw [hexec_eq] at hrel'; cases hrel'; rfl
    | exec_svc _ htid _ _ hf _ _ => rw [hts_ms] at htid; cases htid; rw [hfetch] at hf; cases hf; exact False.elim (hns rfl)
    | exec_svc_movprfx _ htid _ _ hf _ => rw [hts_ms] at htid; cases htid; rw [hfetch] at hf; cases hf; exact False.elim (hns rfl)
    | halt_unmapped _ htid _ _ _ hf => rw [hts_ms] at htid; cases htid; rw [hfetch] at hf; cases hf
    | deliver_sig _ _ htid _ _ _ hdel _ => rw [hts_ms] at htid; cases htid; rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hdel; cases hdel
    | exec_rt_sigreturn_trampoline _ _ htid _ _ hdep _ _ => rw [hts_ms] at htid; cases htid; have h0 := mtStateWfU_sigTrampolineDepth hwf hts; omega
    | futex_spurious_wake _ htid _ hw _ | futex_deadlock_stutter _ htid _ hw _ | futex_signal_wake _ _ htid _ hw _ _ => rw [hts_ms] at htid; cases htid; rw [hfw] at hw; cases hw
  subst hms'_det
  have hdelta : mtStepEffects Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst) = [.pc pc] := by
    have hdep0 : decide (ts.sigTrampolineDepth > 0) = false := by
      have := mtStateWfU_sigTrampolineDepth hwf hts; simp [this]
    have hndel := hasDeliverableSig_eq_false_of_inv hsig hwf hts
    rw [hmt_eq]; unfold mtStepEffects
    simp only [hts_ms, hfw, hdep0, hndel, Option.isSome_none, MtState.applyThreadSingle,
      Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.or_self, BEq.rfl, ↓reduceIte, hfetch]
    split
    · rename_i heq; cases heq; exact False.elim (hns rfl)
    · simp only [stepEffects]; rw [hfetch]; simp only [MtState.toThreadSingle, hpc]; rw [heff _ _ hts_dit]
  have hupd_m := ownMtStateAuth_frag_update (Extra := Extra) (ms := ms) (ms' := ms1) (f := f) (f' := f')
    (by change UserVaMapped s'.mem; dsimp only [s']; rw [hs_mem]; exact hva)
    ⟨by dsimp only [ms1, GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, s']; rw [hs_os]; exact hsig.1, fun t ts' hth => by
      by_cases ht : t = mainTid
      · subst ht; rw [GhostMtState.threads_applyThreadSingle_self] at hth; cases Option.some.inj hth
        dsimp only [s']; rw [hs_os]; exact hsig.2 mainTid ts hts
      · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hth; simp only [Bool.false_eq_true, ↓reduceIte] at hth; exact hsig.2 t ts' hth⟩
    (fun ff _ _ hrf => by
      have hrf' : MtMachineRelProp ms (atTid mainTid (fragRegs rb) • (ditFragAt mainTid .discard true • ff)) :=
        ORA.assoc (x := atTid mainTid (fragRegs rb)) (y := ditFragAt mainTid .discard true) (z := ff) ▸ hrf
      refine (ORA.assoc (x := atTid mainTid (fragRegs rb')) (y := ditFragAt mainTid .discard true) (z := ff)).symm ▸
        mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_left (ORA.comm (x := ditFragAt mainTid .discard true • ff) ▸ hrf')) ?_
          (by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, projectTid, ThreadCpuFrag.op_exclMon, fragRegs, fragRegsCore] using ((mtMachineRelProp_threadSingle_iff hts _).mp hrf').2.2.2.2.1)
          (by have hhw := ((mtMachineRelProp_threadSingle_iff hts _).mp hrf').2.2.2.2.2.1
              rw [projectTid_op, projectTid_atTid] at hhw; simpa [fragRegs, fragRegsCore] using hhw)
      have hts_s := ((mtMachineRelProp_threadSingle_iff hts _).mp hrf').2.1; rw [projectTid_op, projectTid_atTid, machineRelProp_iff_linux] at hts_s; rw [machineRelProp_iff_linux]
      exact ⟨by change ExclOptRel _ (some (Iris.Excl.excl ⟨rb'⟩) • _); rw [(exclOptRel_op_some_frame_none hts_s.1).1]; exact hs_rb, hs_tp ▸ hts_s.2.1, hs_ef ▸ hts_s.2.2.1,
        by dsimp only [s']; simpa [IcacheRelCore, arm64LinuxCpuView, hs_ic, hs_mem, fragRegs, fragRegsCore] using hts_s.2.2.2.1,
        by dsimp only [s']; exact hs_mem ▸ hs_os ▸ hts_s.2.2.2.2⟩)
    (fun _ => mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff mainTid _).mpr tpidrDiscardOnly_none) (mtTpidrDiscardOnly_ditFragAt _ _ _))
    (fun ff hd => (ORA.assoc (x := atTid mainTid (fragRegs rb')) (y := ditFragAt mainTid .discard true) (z := ff)).symm ▸
      mtDitRel_applyThreadSingle (s' := s') (newMon := ts.exclMon) (invOthers := false) (f' := fragRegs rb') hts hs_dit
        (mtDitRel_mono_right (ORA.assoc (x := atTid mainTid (fragRegs rb)) (y := ditFragAt mainTid .discard true) (z := ff) ▸ hd)))
    (fun _ t => by by_cases ht : t = mainTid <;> simp [f', MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon, fragRegs, fragRegsCore, ditFragAt, ThreadCpuFrag.ditFrag, ht] <;> trivial)
    (hfpcr' := fun hfpcr0 => mtFpcrInv_applyThreadSingle hts hfpcr0 (hfpcr (ms.toThreadSingle ts)))
    (hmov' := fun hmov0 => mtMovprfxInv_applyThreadSingle hts hmov0 (by dsimp only [s']; rw [hsve]; exact hmov))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_preserved_swap (ms := ms) (ms' := ms1) (f := f) (f' := f')
      (fun t => by dsimp only [f, f', MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr, fragRegs, fragRegsCore]; cases (t == mainTid) <;> rfl)
      (fun t => by dsimp only [f, f', MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr, fragRegs, fragRegsCore]; cases (t == mainTid) <;> rfl)
      rfl rfl
      (by dsimp only [ms1, GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, SharedState.zvaGranule, s']; rw [hcpu]; rfl)
      (by dsimp only [ms1, GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, SharedState.cacheLine, s']; rw [hcpu]; rfl)
      (exclMonPreservedOrCleared_applyThreadSingle hts (Or.inr rfl)) hhw
      (hcpu := by dsimp only [ms1, GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, s']; rw [hcpu]; rfl))
  have hupd_tc :
      iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ ctOnlyChan ct) ⊢
        |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst)) rem') ∗ ctOnlyChan (ct ++ [.pc pc])) := by
    rw [hdelta]
    exact Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun rem =>
      (traceChanStep_iff _ _ _).mp (traceChanStep_ctOnly (by simp [Arm64.ctTrace?, Arm64.ctEffect?])) tr rem)
  have hupd_em :
      iprop(ownExclMonAuth (Extra := Extra) ms) ⊢ |==> iprop(ownExclMonAuth ms1) :=
    exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms1)
      (by dsimp only [ms1, GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, s']; exact hs_mem)
      (Nat.le_refl _)
      (fun t ts' hth => by
        by_cases ht : t = mainTid
        · subst ht; rw [GhostMtState.threads_applyThreadSingle_self] at hth; cases Option.some.inj hth; exact Or.inr ⟨ts, hts, rfl⟩
        · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hth; simp only [Bool.false_eq_true, ↓reduceIte] at hth; exact Or.inr ⟨ts', hth, rfl⟩)
  have hre_in :
      iprop((cF ∗ regsOwnAt mainTid rb ∗ ownMtFrag (ditFragAt mainTid .discard true) ∗ ctOnlyChan ct ∗ F) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop((ownMtStateAuth ms ∗ ownMtFrag f) ∗
              ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ctOnlyChan ct) ∗
              ownExclMonAuth ms ∗
              (ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ F ∗ cF)) := by
    rw [regsOwnAt_eq, ownMtFrag_op]
    exact entails_of_eq (by dsimp only [cF]; ac_rfl)
  refine hre_in.trans ((bupd_sep hupd_m (bupd_sep hupd_tc (bupd_sep hupd_em Iris.BIUpdate.intro))).trans (Iris.BIUpdate.mono ?_))
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro ms1)
  refine mtU_sep_pure_intro_l ⟨hms1_ms, ghostMtStepRel_applyThreadSingle ms mainTid ts s' ts.exclMon false⟩ ?_
  have hwf1 : MtStateWfU ms1 := mtStateWfU_applyThreadSingle hwf hts hrun (fun _ => Or.inl hs_run) (fun _ _ _ => trivial) (fun _ _ => hs_run)
  have hge1 : ms1.shared.groupExit = none := by
    dsimp only [ms1, GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, s']; rw [hs_run]; exact hge
  have hsi1 :
      iprop(ownMtStateAuth (Extra := Extra) ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst)) rem') ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms1) ⊢
        MtStateInterpStop Program.pureMem stop ms1 (tr ++ mtStepEffects Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst)) := by
    have hintro := mtStateInterpStop_intro (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tr := tr ++ mtStepEffects Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst))
      hwf1 (Or.inl ((mtStateWfU_procStatus_running_iff hwf1).mpr hge1))
    rw [show mtIsMultiThreaded ms1 = mtIsMultiThreaded ms from rfl] at hintro
    simp only [ms1, hge1, Option.isNone_none, ↓reduceIte,
      blockedRegsPoolU_applyThreadSingle hts hfw] at hintro
    exact hintro
  have htn : threadNextU ms1 mainTid = .runnable pc' := by
    rw [threadNextU_eq, GhostMtState.threads_applyThreadSingle_self]; simp only [hge1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, s', hs_run, hs_pc]; rfl
  rw [htn, threadContOf_runnable, show (if ms1.nextTid > ms.nextTid then threadContU .tot (twpStop Program.pureMem stop) ms1 ms.nextTid ⊤ else iprop(emp)) = iprop(emp) by simp [ms1, GhostMtState.applyThreadSingle, GhostMtState.nextTid]]
  rw [ownMtFrag_op, ← regsOwnAt_eq, ← wpModeStop_tot]
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
    (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst)) rem') ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms1) ∗
    (regsOwnAt mainTid rb' ∗ ownMtFrag (ditFragAt mainTid .discard true) ∗ ctOnlyChan (ct ++ [.pc pc]) ∗ F) ∗ cF)) (by ac_rfl)).trans ?_
  refine Iris.BI.sep_mono hsi1 (Iris.BI.sep_mono hcont ?_)
  exact (Iris.BI.sep_emp.mpr.trans Iris.BI.sep_elim_right).trans
    (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wokenRegsPoolU_applyThreadSingle (ms := ms) (tid := mainTid) (ts := ts) (s' := s') (newMon := ts.exclMon) (invOthers := false)) .rfl))

/-- **Theorem 3 (`EntryCallCt`)**: 3-instruction `PSTATE.DIT = 1` constant-time function `ADD X0, X0, X1; EOR X0, X0, X2; RET` via `entryCallCt_adequacy`. -/
public theorem ct_xor_add_entryCallCt (entry : BitVec 64) :
    Arm64.Process.EntryCallCt Program.pureMem entry (ctXorAddInit entry) ctXorAddSpec := by
  let ctOfPub : BitVec 64 × BitVec 64 → List Arm64.Effect := fun _ => [.pc entry, .pc (entry + 4#64), .pc (entry + 8#64)]
  refine entryCallCt_adequacy (Extra := DefaultExtra) ctOfPub fun pub sec ms0 ts0 hts0 _ hrun0 hpc0 hunm0 hinit => ?_
  obtain ⟨halign, _, s0, rfl, hdit0, hx0, hx1, hx2, hva, hsp1, hsp2, hrl, hfpcr, hmov0, hcode, hic⟩ := hinit
  have hts0_eq : ts0 = ThreadState.ofSingle s0 := (by simpa [MtState.ofSingle] using hts0 : ThreadState.ofSingle s0 = ts0).symm
  subst hts0_eq; have hs0_run : s0.status = .Running := hrun0; have hs0_pc : s0.pc = entry := hpc0
  let fCode := AtomSep.fragCodeAt entry (demoBytes [addX0X0X1Word, eorX0X0X2Word, retX30Word]); let fDit := ditFragAt mainTid .discard true
  let f0 := atTid mainTid (fCode • fragRegs (MachineRegs.ofState s0)) • fDit
  have hrel0 : MtMachineRelProp (GhostMtState.ofSingle s0) f0 := by
    have hts_base : MtMachineRelProp (GhostMtState.ofSingle s0) (atTid mainTid (fCode • fragRegs (MachineRegs.ofState s0))) := by
      have hu : fragRegs (MachineRegs.ofState s0) • ({} : MachineFrag) = fragRegs (MachineRegs.ofState s0) := ORA.comm.trans UORA.unit_left_id
      simpa [fCode, hu] using (codeWordsAt_rel (by decide) hcode hic false).1
    have hts_s : (GhostMtState.ofSingle s0).threads mainTid = some (ThreadState.ofSingle s0) := by simp [GhostMtState.threads_ofSingle]
    rw [mtMachineRelProp_threadSingle_iff hts_s] at hts_base ⊢
    have hpt : projectTid mainTid fDit = {} := by simp only [projectTid, fDit, ditFragAt, BEq.rfl, ↓reduceIte, ThreadCpuFrag.ditFrag]; rfl
    exact ⟨by have hl : f0.linux = (atTid mainTid (fCode • fragRegs (MachineRegs.ofState s0))).linux := ORA.comm.trans UORA.unit_left_id; rw [hl]; exact hts_base.1,
      by have hu : ({} : MachineFrag) = UORA.unit := rfl; rw [projectTid_op, hpt, ORA.comm, hu, UORA.unit_left_id]; exact hts_base.2.1,
      fun t hne => by have hth : f0.threads t = (atTid mainTid (fCode • fragRegs (MachineRegs.ofState s0))).threads t := by
                        change (atTid mainTid _).threads t • fDit.threads t = _; rw [show fDit.threads t = {} by simp [fDit, ditFragAt, hne]]; exact ORA.comm.trans UORA.unit_left_id
                      rw [hth]; exact hts_base.2.2.1 t hne,
      by change ✓ (((atTid mainTid _).threads mainTid).dit • (fDit.threads mainTid).dit)
         rw [show ((atTid mainTid (fCode • fragRegs (MachineRegs.ofState s0))).threads mainTid).dit = none by simp [atTid, toThreadCpu]]; exact ⟨Iris.DFrac.valid_discard, Iris.Agree.toAgree_valid⟩,
      by change ✓ (((atTid mainTid _).threads mainTid).exclMon • (fDit.threads mainTid).exclMon)
         simp [fCode, fDit, ditFragAt, ThreadCpuFrag.ditFrag, atTid, toThreadCpu, AtomSep.fragCodeAt, fragRegs, fragRegsCore]; trivial,
      by have hu : ({} : MachineFrag) = UORA.unit := rfl; rw [projectTid_op, hpt, ORA.comm, hu, UORA.unit_left_id]; exact hts_base.2.2.2.2.2.1,
      by change ✓ (((atTid mainTid _).threads mainTid).concExclMonAddr • (fDit.threads mainTid).concExclMonAddr)
         simp [fCode, fDit, ditFragAt, ThreadCpuFrag.ditFrag, atTid, toThreadCpu, AtomSep.fragCodeAt, fragRegs, fragRegsCore]; trivial⟩
  have hditRel0 : MtDitRel (GhostMtState.ofSingle s0) f0 := fun t hne => by
    by_cases ht : t = mainTid
    · subst ht; refine ⟨ThreadState.ofSingle s0, by simp [GhostMtState.threads_ofSingle], ?_⟩
      change DfracAgreeOptRel s0.dit (((atTid mainTid _).threads mainTid).dit • (fDit.threads mainTid).dit)
      rw [show ((atTid mainTid (fCode • fragRegs (MachineRegs.ofState s0))).threads mainTid).dit = none by simp [atTid, toThreadCpu]]; exact ⟨Iris.DFrac.valid_discard, by simp [hdit0]⟩
    · exfalso; apply hne; change (((atTid mainTid _).threads t).dit • (fDit.threads t).dit) = none
      rw [show ((atTid mainTid (fCode • fragRegs (MachineRegs.ofState s0))).threads t).dit = none by simp [atTid, ht], show (fDit.threads t).dit = none by simp [fDit, ditFragAt, ht]]; rfl
  have hhw0 : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 :=
    ⟨⟨fun t => by dsimp only [f0, fDit, ditFragAt, atTid, toThreadCpu, ThreadCpuFrag.ditFrag, MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr]; split <;> trivial,
      fun _ _ _ => by dsimp only [f0, fDit, ditFragAt, atTid, toThreadCpu, ThreadCpuFrag.ditFrag, MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr]; split <;> trivial,
      fun _ => by dsimp only [f0, fDit, ditFragAt, atTid, toThreadCpu, ThreadCpuFrag.ditFrag, MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr]; split <;> trivial,
      fun _ ⟨_, hc⟩ => by dsimp only [f0, fDit, ditFragAt, atTid, toThreadCpu, ThreadCpuFrag.ditFrag, MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr] at hc; split at hc <;> cases hc⟩,
      ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
  refine ⟨mtStateWfU_ofSingle hs0_run, by simp [mtIsMultiThreaded, GhostMtState.ofMain, GhostMtState.nextTid, mainTid], rfl, hva, (mtSigStateInv_ofSingle_iff s0).mpr ⟨hsp1, hsp2, hrl⟩, (mtFpcrInv_ofSingle_iff s0).mpr hfpcr, (mtMovprfxInv_ofSingle_iff s0).mpr hmov0,
    ctXorAdd_mem_invariant halign hs0_run hs0_pc hunm0 hmov0
      (fun sig => isDeliverableSig_eq_false_of_inv (ms := GhostMtState.ofSingle s0) (t := mainTid) ((mtSigStateInv_ofSingle_iff s0).mpr ⟨hsp1, hsp2, hrl⟩) (mtStateWfU_ofSingle hs0_run) (by simp [GhostMtState.threads_ofSingle]))
      hcode hic, f0, 0, hrel0, mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff mainTid _).mpr tpidrDiscardOnly_none) (mtTpidrDiscardOnly_ditFragAt _ _ _), hditRel0,
    mtExclMonUnknownOnly_op_of_valid ((mtExclMonUnknownOnly_atTid_iff mainTid _).mpr trivial) (mtExclMonUnknownOnly_ditFragAt _ _ _) (mtMachineRelProp_valid hrel0), hhw0, ?_⟩
  rw [← wpModeStop_tot]; let rb0 := MachineRegs.ofState s0; let rb1 := { rb0 with x0 := rb0.x0 + rb0.x1 }; let rb2 := { rb1 with x0 := rb1.x0 ^^^ rb1.x2 }
  have hstep : iprop(ownMtFrag (Extra := DefaultExtra) f0 ∗ ctOnlyChan []) ⊢ wpModeStop .tot Program.pureMem (entryCallStop (MtState.ofSingle s0) (ThreadState.ofSingle s0)
        (fun ms0 msf tr => ctXorAddSpec pub sec ms0 msf ∧ Arm64.ctTrace? tr = some (ctOfPub pub))) mainTid ⊤ entry := by
    let c0 := ownMtFrag (Extra := DefaultExtra) (atTid mainTid (AtomSep.fragCodeAt entry (leBytes32 addX0X0X1Word)))
    let c1 := ownMtFrag (Extra := DefaultExtra) (atTid mainTid (AtomSep.fragCodeAt (entry + 4#64) (leBytes32 eorX0X0X2Word)))
    let c2 := ownMtFrag (Extra := DefaultExtra) (atTid mainTid (AtomSep.fragCodeAt (entry + 8#64) (leBytes32 retX30Word)))
    dsimp only [f0, fCode]; simp only [fragCodeAt_split3, atTid_op, ownMtFrag_op, ← regsOwnAt_eq]
    refine (entails_of_eq (Q := iprop(c0 ∗ regsOwnAt mainTid rb0 ∗ ownMtFrag fDit ∗ ctOnlyChan [] ∗ (c1 ∗ c2))) (by dsimp only [c0, c1, c2]; ac_rfl)).trans ?_
    refine stepStop_ct_dit (pc := entry) (pc' := entry + 4#64) (rb := rb0) (rb' := rb1) (ct := []) halign dec_addX0X0X1 (by decide) (by decide) (fun _ _ _ => rfl) (fun s _ hd => by simp [instEffects, instEffectsBase, isDitCovered, hd]) (eval_add_x0_x1 entry rb0) ?_ (fun _ => rfl)
    refine (entails_of_eq (Q := iprop(c1 ∗ regsOwnAt mainTid rb1 ∗ ownMtFrag fDit ∗ ctOnlyChan [.pc entry] ∗ c2)) (by ac_rfl)).trans ?_
    refine stepStop_ct_dit (pc := entry + 4#64) (pc' := entry + 8#64) (rb := rb1) (rb' := rb2) (ct := [.pc entry]) (by bv_omega) dec_eorX0X0X2 (by decide) (by decide) (fun _ _ _ => rfl) (fun s _ hd => by simp [instEffects, instEffectsBase, isDitCovered, hd])
      (by simpa [show entry + 4#64 + 4#64 = entry + 8#64 by bv_omega] using eval_eor_x0_x2 (entry + 4#64) rb1) ?_ (fun _ => rfl)
    refine (Iris.BI.emp_sep.mpr.trans (entails_of_eq (Q := iprop(c2 ∗ regsOwnAt mainTid rb2 ∗ ownMtFrag fDit ∗ ctOnlyChan [.pc entry, .pc (entry + 4#64)] ∗ emp)) (by ac_rfl))).trans ?_
    refine stepStop_ct_dit (pc := entry + 8#64) (pc' := rb2.x30) (rb := rb2) (rb' := rb2) (ct := [.pc entry, .pc (entry + 4#64)]) (by bv_omega) dec_retX30 (by decide) (by decide) (fun _ _ _ => rfl) (fun s _ hd => by simp [instEffects, instEffectsBase, isDitCovered, hd]) (eval_ret_x30 (entry + 8#64) rb2) ?_ (fun _ => rfl)
    refine (entails_of_eq (Q := iprop((ownMtFrag (atTid mainTid (fragRegs rb2)) ∗ ownMtFrag fDit) ∗ (ctOwn (ctOfPub pub) ∗ effIgnored ∗ syscIgnored ∗ emp)))
      (by rw [regsOwnAt_eq]; dsimp only [ctOnlyChan, ctOfPub, fDit]; simp only [List.cons_append, List.nil_append]; ac_rfl)).trans ?_
    rw [← ownMtFrag_op]; refine entryCall_here fun msf trf tsf hge htsf htsf_ms hrunf hpcf hrel hdit => ?_
    refine (entails_of_eq (Q := iprop(((∃ rem : Nat, ownTraceChanAuth trf rem) ∗ ctOwn (ctOfPub pub)) ∗ (effIgnored ∗ syscIgnored ∗ emp))) (by ac_rfl)).trans
      (Iris.BI.sep_elim_left.trans ((Iris.BI.wand_elim (Iris.BI.exists_elim fun rem => Iris.BI.wand_intro (ownTraceChanAuth_ctOwn_agree trf (ctOfPub pub) rem))).trans (Iris.BI.pure_mono fun hct_tr => ?_)))
    have hts_f := ((mtMachineRelProp_threadSingle_iff htsf _).mp (mtMachineRelProp_mono_left hrel)).2.1; rw [projectTid_atTid, machineRelProp_iff_linux] at hts_f
    have hrb_f : MachineRegs.ofState (msf.toThreadSingle tsf) = rb2 := hts_f.1
    have hx0f : tsf.regs.read 0#5 = (sec + pub.1) ^^^ pub.2 := by simpa [MachineRegs.ofState, MtState.toThreadSingle, rb2, rb1, rb0, hx0, hx1, hx2] using congrArg MachineRegs.x0 hrb_f
    have hrb_eq : MachineRegs.ofState (msf.toThreadSingle tsf) = { MachineRegs.ofState s0 with x0 := (msf.toThreadSingle tsf).regs.read 0#5 } := by
      rw [hrb_f, show rb2 = { MachineRegs.ofState s0 with x0 := (sec + pub.1) ^^^ pub.2 } by simp [rb2, rb1, rb0, MachineRegs.ofState, hx0, hx1, hx2]]; change { MachineRegs.ofState s0 with x0 := (sec + pub.1) ^^^ pub.2 } = { MachineRegs.ofState s0 with x0 := tsf.regs.read 0#5 }; rw [hx0f]
    exact ⟨tsf, htsf_ms, hge, hrunf, hpcf, by simpa [MachineRegs.ofState, MtState.toThreadSingle, ThreadState.ofSingle, rb2, rb1, rb0] using congrArg MachineRegs.sp hrb_f,
      fun i hi1 hi2 => calleeSaved_eq_of_machineRegs hrb_eq i hi1 hi2, ⟨⟨tsf, htsf_ms, hx0f, mtDitRel_dit_eq (mtDitRel_mono_right hdit) htsf rfl⟩, hct_tr⟩⟩
  exact ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (bupd_sep (effOwn_discard []) (bupd_sep Iris.BIUpdate.intro (bupd_sep (syscOwn_discard []) Iris.BIUpdate.intro))))).trans
    ((entails_of_eq (Q := iprop((singleThread .discard ∗ ownMtFrag f0) ∗ |==> (effIgnored ∗ ctOwn [] ∗ syscIgnored ∗ memCred 0))) (by ac_rfl)).trans
      (bupd_frame_l.trans (Iris.BIUpdate.mono ((entails_of_eq (Q := iprop((ownMtFrag f0 ∗ ctOnlyChan []) ∗ (singleThread .discard ∗ memCred 0))) (by dsimp only [ctOnlyChan]; ac_rfl)).trans (Iris.BI.sep_elim_left.trans hstep)))))).trans MtIris.bupd_fupd

/-! ## Section 4: Slot-2 `mtMappedPageTok` / `mtMappedPageRange` Regression Tests -/

private theorem mtMappedPageTok_excl_test {Extra : Nat → Iris.GFunctor} (p : Nat) :
    iprop(mtMappedPageTok (Extra := Extra) p ∗ mtMappedPageTok p) ⊢ iprop(⌜False⌝) :=
  mtMappedPageTok_excl p

private theorem mtMappedPageRange_add_test {Extra : Nat → Iris.GFunctor} (base a b : Nat) :
    mtMappedPageRange (Extra := Extra) base (a + b) =
      iprop(mtMappedPageRange (Extra := Extra) base a ∗ mtMappedPageRange (base + a) b) :=
  mtMappedPageRange_add base a b

private theorem mtMappedPageRange_split_bytes_test {Extra : Nat → Iris.GFunctor} :
    mtMappedPageRange (Extra := Extra) ((0x10000#64 : BitVec 64).toNat / Arm64.PAGE_SIZE)
        ((4096 + 8192) / Arm64.PAGE_SIZE) =
      iprop(mtMappedPageRange (Extra := Extra) ((0x10000#64 : BitVec 64).toNat / Arm64.PAGE_SIZE)
              (4096 / Arm64.PAGE_SIZE) ∗
            mtMappedPageRange ((0x10000#64 + BitVec.ofNat 64 4096).toNat / Arm64.PAGE_SIZE)
              (8192 / Arm64.PAGE_SIZE)) :=
  mtMappedPageRange_split_bytes (addr := 0x10000#64) (n1 := 4096) (n2 := 8192)
    (by decide) (by decide) (by decide) (by decide)

end ProofLib.Arm64.Testing.Concurrency
