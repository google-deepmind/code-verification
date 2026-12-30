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
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
public import ProofLib.Arm64.Concurrent.Lib.Ipm

import ProofLib.Core.LinuxMemHelpers
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Core.Object.ElfSliceCore
import ProofLib.Core.Pure.Bytes
import Iris.BI.DerivedLaws

/-!
# Shared Memory-Step, Persistence & Slice Helpers for `lazy_once_crc`

Self-contained zero-TCB helpers for `CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc`:
1. Frame-preserving persistence (`(.own 1) ~~> .discard`) for `ptsToBytes`, `ptsTo32`, and `ptsTo64`.
2. Single-step `.tot` rules for the AArch64 memory instructions emitted in `lazy_once_crc.c`
   (`STR W, [X, X, LSL #2]`, `LDR W, [X, X, LSL #2]`, `LDR W, [X], #off`, `LDRB W, [X], #1`,
   `STP X, X, [Xn, #off]`, `STP X, X, [Xn, #off]!`, `LDP X, X, [Xn, #off]`, `LDP X, X, [Xn], #off`).
3. Pure byte/slice, `bigSepFin`, and `PreservesCalleeRegs` utilities.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs fragPtsTo fragPtsToUninit fragPtsToCore fragRegs MachineFrag MachineRelProp
  DataCellUR DiscreteVal UserVaMapped arm64LinuxCpuView canWrite_of_fragPtsToUninitCore
  canRead_and_readBytes_of_fragPtsToCore machineRelPropCore_update_regs_writeBytes_uninit
  write32_eq_writeBytes_core write64_eq_writeBytes_core writeBytes_append_core)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

/-! ## 1. Frame-Preserving Persistence (`dq ~~> .discard`) -/

private theorem atTid_fragPtsTo_threads (tid : Tid) (addr : BitVec 64) (dq : Iris.DFrac)
    (bs : List (BitVec 8)) :
    (atTid tid (fragPtsTo addr dq bs)).threads = fun _ => {} := by
  funext t; simp only [atTid, toThreadCpu, fragPtsTo]; split <;> rfl

private theorem mtMachine_discard_ptsTo (addr : BitVec 64) (dq : Iris.DFrac)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    (◯V (atTid mainTid (fragPtsTo addr dq bs)) : MtMachineUR) ~~>
      (◯V (atTid mainTid (fragPtsTo addr .discard bs)) : MtMachineUR) := by
  let f1 : MtMachineFrag := atTid mainTid (fragPtsTo addr dq bs)
  let f2 : MtMachineFrag := atTid mainTid (fragPtsTo addr .discard bs)
  refine Iris.View.frag_update (R := MtMachineViewRel) fun a _ bf hvr => ?_
  rcases a with ⟨⟨mode, allowOom, ms⟩⟩
  rcases hvr with ⟨hva, hsig, ⟨hthreads, hshared, hlinux, hrx⟩, hconc, htot, hfpcr⟩
  have hth_eq : (f2 • bf).threads = (f1 • bf).threads := by
    funext t; change f2.threads t • bf.threads t = f1.threads t • bf.threads t
    rw [atTid_fragPtsTo_threads, atTid_fragPtsTo_threads]
  have hcode_eq : (f2 • bf).linux.codeMem = (f1 • bf).linux.codeMem := rfl
  have hos_eq : (f2 • bf).linux.os = (f1 • bf).linux.os := rfl
  dsimp only [f1, f2] at hth_eq hcode_eq hos_eq
  have hth_t : ∀ t, (atTid mainTid (fragPtsTo addr .discard bs) • bf).threads t =
      (atTid mainTid (fragPtsTo addr dq bs) • bf).threads t := fun t => congrFun hth_eq t
  refine ⟨hva, hsig,
    ⟨fun t ht => by rw [hth_eq] at ht ⊢; exact hthreads t ht, hshared, ?_, hrx⟩,
    ?_, ?_, ⟨hfpcr.1, hfpcr.2.1, ?_⟩⟩
  · rcases hlinux with ⟨hdata, hrest⟩
    refine ⟨fun x c hc => ?_, hrest⟩
    change f2.linux.dataMem x • bf.linux.dataMem x = some c at hc
    by_cases hidx : (x - addr).toNat < bs.length
    · let b : DiscreteVal (BitVec 8) := ⟨bs[(x - addr).toNat]'hidx⟩
      have hf2 : f2.linux.dataMem x = some (.inr (.discard, Iris.toAgree b)) := by
        change (fragPtsTo addr .discard bs).dataMem x = _
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      have hf1 : f1.linux.dataMem x = some (.inr (dq, Iris.toAgree b)) := by
        change (fragPtsTo addr dq bs).dataMem x = _
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      rw [hf2] at hc
      cases hbfx : bf.linux.dataMem x with
      | none =>
        rw [hbfx] at hc; injection hc with hc_eq; subst hc_eq
        have hold : (f1 • bf).linux.dataMem x = some (.inr (dq, Iris.toAgree b)) := by
          change f1.linux.dataMem x • bf.linux.dataMem x = _; rw [hf1, hbfx]; rfl
        obtain ⟨_, b', hb', hnlf, hr8, hperm⟩ := hdata x _ hold
        refine ⟨Iris.DFrac.valid_discard, b', hb', hnlf, hr8, ?_⟩
        cases dq with | discard => exact hperm | own _ | ownDiscard _ => rw [hperm]; rfl
      | some c2 =>
        rw [hbfx] at hc
        have hold : (f1 • bf).linux.dataMem x =
            Iris.ORA.op (some (.inr (dq, Iris.toAgree b) : DataCellUR)) (some c2) := by
          change f1.linux.dataMem x • bf.linux.dataMem x = _; rw [hf1, hbfx]
        cases c2 with
        | inl _ => exact False.elim (hdata x .invalid hold)
        | invalid => exact False.elim (hdata x .invalid hold)
        | inr p2 =>
          rcases p2 with ⟨dq2, ag2⟩; injection hc with hc_eq; subst hc_eq
          obtain ⟨hdq_op, b', hb', hnlf, hr8, hperm⟩ := hdata x _ hold
          refine ⟨Iris.ORA.Discrete.discrete_valid (Iris.DFrac.update_discard 0 (some dq2) hdq_op.validN),
            b', hb', hnlf, hr8, ?_⟩
          cases dq2 with
          | discard =>
            cases dq with
            | discard => exact hperm
            | own _ | ownDiscard _ =>
              change ms.shared.mem.perm x = some Perm.rw at hperm
              change (ms.shared.mem.perm x).r = true; rw [hperm]; rfl
          | own _ | ownDiscard _ => cases dq <;> exact hperm
    · have hf2 : f2.linux.dataMem x = none := by
        change (fragPtsTo addr .discard bs).dataMem x = none
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      have hf1 : f1.linux.dataMem x = none := by
        change (fragPtsTo addr dq bs).dataMem x = none
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hf2] at hc
      exact hdata x c (by change f1.linux.dataMem x • bf.linux.dataMem x = some c; rw [hf1]; exact hc)
  · intro hm; obtain ⟨htp, hdit, hexcl⟩ := hconc hm
    exact ⟨fun t => by have := htp t; rw [← hth_t t] at this; exact this,
           fun t hne => by rw [hth_t t] at hne ⊢; exact hdit t hne,
           fun t => by have := hexcl t; rw [← hth_t t] at this; exact this⟩
  · intro hm
    have h := htot hm
    cases mode with
    | conc => exact False.elim hm
    | total => intro t ts hts; rw [hth_t t]; exact h t ts hts
    | totalMon mons =>
      intro t
      have ht := h t
      cases hfind : mons.find? (fun p => p.1 == t) with
      | some p => rw [hfind] at ht; rw [hth_t t]; exact ht
      | none => rw [hfind] at ht; intro ts hts; rw [hth_t t]; exact ht ts hts
  · rcases hfpcr.2.2 with ⟨hm_hw, hzva, hcl⟩
    refine ⟨?_, hzva, hcl⟩
    cases mode with
    | conc =>
      rcases hm_hw with ⟨h1, h2, h3, h4⟩
      exact ⟨fun t => by rw [hth_t t]; exact h1 t,
             fun t ts hts => by rw [hth_t t]; exact h2 t ts hts,
             fun t => by rw [hth_t t]; exact h3 t,
             fun t => by rw [hth_t t]; exact h4 t⟩
    | total | totalMon _ =>
      exact ⟨fun t ts hts => by rw [hth_t t]; exact hm_hw.1 t ts hts,
             fun t => by rw [hth_t t]; exact hm_hw.2 t⟩

public theorem ptsToBytes_persist {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢ |==> ptsToBytes addr .discard bs := by
  rw [ptsToBytes_eq, ptsToBytes_eq]
  exact ownUCMRA_update 2 MachineGName (mtMachine_discard_ptsTo addr dq bs hlen)

public theorem ptsTo32_persist {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : Iris.DFrac) (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr dq v ⊢ |==> ptsTo32 addr .discard v := by
  rw [ptsTo32_eq, ptsTo32_eq]
  exact ownUCMRA_update 2 MachineGName (mtMachine_discard_ptsTo addr dq (leBytes32 v) (by simp))

public theorem ptsTo64_persist {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : Iris.DFrac) (v : BitVec 64) :
    ptsTo64 (Extra := Extra) addr dq v ⊢ |==> ptsTo64 addr .discard v := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  exact ptsToBytes_persist addr dq (leBytes64 v) (by simp)

/-! ## 2. Low-Level State & Memory Helpers -/

private theorem sep_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P with | mk hP mP =>
  cases Q with | mk hQ mQ =>
  congr
  funext n x
  exact propext ⟨fun hp => h.1 n x hp, fun hq => h.2 n x hq⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc P Q R := sep_eq_of_equiv (BI.sep_assoc (P := P) (Q := Q) (R := R))

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm P Q := sep_eq_of_equiv (BI.sep_comm (P := P) (Q := Q))

private theorem entails_of_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) :
    P ⊢ Q := by rw [h]

private theorem persist_extract_pure {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q R : MtIPropFor Extra} (h : P ⊢ ⌜φ⌝) (k : φ → iprop(P ∗ Q) ⊢ R) :
    iprop(P ∗ Q) ⊢ R := by
  have h1 : iprop(P ∗ Q) ⊢ iprop(⌜φ⌝ ∗ (P ∗ Q)) :=
    (BI.sep_mono_left (BI.and_intro h .rfl)).trans <|
      (BI.sep_mono_left BI.persistent_and_sep.mp).trans BI.sep_assoc.mp
  refine h1.trans ?_
  mt_start as ⟨%hp, hPQ⟩
  mt_apply (k hp); mt_exact hPQ

private theorem pure_intro_sep {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  BI.emp_sep.mpr.trans (BI.sep_mono (BI.pure_intro hφ) h)

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q := by
  mt_start as ⟨%hp, hP⟩; mt_apply (h hp); mt_exact hP

private theorem bupd_step {Extra : Nat → Iris.GFunctor} {P A B R Q : MtIPropFor Extra}
    (hupd : A ⊢ |==> B) (hsplit : P ⊢ iprop(A ∗ R)) (hcont : iprop(B ∗ R) ⊢ |==> Q) :
    P ⊢ |==> Q :=
  hsplit.trans <| (BI.sep_mono_left hupd).trans <|
    Iris.bupd_frame_right.trans <| (BIUpdate.mono hcont).trans BIUpdate.trans

private theorem checkRegSPAligned_of_cond (s : Arm64.State) (rn : Reg)
    (hsp : rn = .sp → s.sp.toNat % 16 = 0) :
    checkRegSPAligned s rn = true := by
  unfold checkRegSPAligned
  cases rn with
  | sp =>
    have h0 := hsp rfl
    unfold CpuState.spAligned
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h3 : s.sp.toNat &&& 15 = s.sp.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4
    change s.sp.toNat &&& (15 % 2 ^ 64) = 0 % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by decide : 15 < 2 ^ 64), Nat.zero_mod, h3]
    exact h0
  | _ => rfl

private theorem ptsTo8_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {b : BitVec 8}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq [b]))) :
    ms.shared.mem.canRead addr 1 = true ∧ ms.shared.mem.read8 addr = b := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1
  rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr dq [b] • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hm'
  refine ⟨?_, ?_⟩
  · simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcr.2.1
  · have h0 := hcr.2.2.2 0 (by simp)
    simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle, BitVec.add_zero] using h0

private theorem ownMtStateAuth_ptsTo8_read {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {b : BitVec 8}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo8 addr dq b) ⊢
      ⌜ms.shared.mem.canRead addr 1 = true ∧ ms.shared.mem.read8 addr = b⌝ := by
  rw [ptsTo8_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsTo8_read_of_mtRel hts h.2.2)

private theorem ownMtStateAuth_ptsTo64_read {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr dq v) ⊢
      ⌜ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v⌝ := by
  rw [← ptsToBytes_leBytes64_eq, ptsToBytes_eq_atTid tid]
  refine (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ?_)
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp h.2.2
  have hm := hiff.2.1
  rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq (leBytes64 v) • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hm'
  refine ⟨?_, ?_⟩
  · simpa [show (leBytes64 v).length = 8 by simp [leBytes64], arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcr.2.1
  · have hr := AtomSep.ObjLink.read64_eq_word64OfBytesLE ms.shared.mem addr (leBytes64 v) 0
      (fun i hi => by simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcr.2.2.2 i hi)
      (by simp [leBytes64])
    simpa [BitVec.add_zero, AtomSep.Pure.word64OfBytesLE_leBytes64] using hr

private theorem ownMtStateAuth_ptsTo64_canWrite {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr (.own 1) v) ⊢
      ⌜ms.shared.mem.canWrite addr 8 = true⌝ := by
  rw [← ptsToBytes_leBytes64_eq, ptsToBytes_eq_atTid tid]
  refine (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ?_)
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp h.2.2
  have hm := hiff.2.1
  rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr (.own 1) (leBytes64 v) • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have huninit := ptsTo_to_uninit_rel (by simp [leBytes64]) hm'
  have hcw := canWrite_of_fragPtsToUninitCore arm64LinuxCpuView huninit
  simpa [show (leBytes64 v).length = 8 by simp [leBytes64], arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcw.2

private theorem mtHwMonRel_conc_regs_applyThreadSingle_loc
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
    (hva : UserVaMapped ms.shared.mem) (hsig : MtSigStateInv ms)
    (hlen_eq : oldBs.length = newBs.length) (hlen64 : newBs.length ≤ 2 ^ 64)
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0) (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os) (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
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
    (hva' := by change UserVaMapped s'.mem; rw [hmem]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hva ea newBs)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_loc rfl rfl hzva hcache hcpu hhw)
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
    have hu := ptsTo_to_uninit_rel (by omega) hs
    rw [hlen_eq, hswap2] at hu
    have hu_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hu
    exact machineRelPropCore_update_regs_writeBytes_uninit arm64LinuxCpuView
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

/-! ## 3. Generic `.tot` Load & Store Single-Step Combinators -/

/-- Generic single-step `.tot` rule for read-only instructions (loads) preserving memory and `exclMon`. -/
private theorem wpOneStep_load_gen {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {MemP : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ (ms : MtState) (os : Tid) (ts : ThreadState),
      execThreadPure ms os ts inst =
        ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
          (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon false)
    (hstep_eval : ∀ (ms : GhostMtState) (ts : ThreadState),
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      UserVaMapped ms.shared.mem →
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ MemP) ⊢
        ⌜let s := ms.toThreadSingle ts
         let s' := Arm64.execInstPure inst s
         s'.pc = pc + 4#64 ∧ s'.status = .Running ∧ MachineRegs.ofState s' = rb' ∧
         s'.mem = ms.shared.mem ∧ s'.tpidrEl0 = ts.tpidrEl0 ∧ s'.dit = ts.dit ∧
         s'.os = s.os ∧ s'.exclFails.length ≤ ts.exclFails.length⌝)
    (hicache : ∀ s : Arm64.State, (Arm64.execInstPure inst s).icache = s.icache := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hfpcr : ∀ s : Arm64.State, (Arm64.execInstPure inst s).fpcr = s.fpcr := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hsve : ∀ s : Arm64.State, (Arm64.execInstPure inst s).sve = s.sve := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hzva : ∀ s : Arm64.State, (Arm64.execInstPure inst s).zvaGranule = s.zvaGranule := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hcache : ∀ s : Arm64.State, (Arm64.execInstPure inst s).cacheLine = s.cacheLine := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hcpu : ∀ s : Arm64.State, (Arm64.execInstPure inst s).cpu = s.cpu := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hexclMon : ∀ s : Arm64.State, (Arm64.execInstPure inst s).exclMon = s.exclMon := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by
      intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ MemP) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ MemP)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ MemP ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _)
    fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ MemP ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ MemP) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (hstep_eval ms ts hts htrun hts_pc hrb_eq hva) fun heval => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  rcases heval with ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl'⟩
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    rw [hexec_eq, hexclMon s] at this; exact this
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' ts.exclMon false
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' ts.exclMon false :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' ts.exclMon false
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr rfl)
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ MemP ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by rw [show s'.icache = ms.shared.icache from hicache s])
      (hfpcr := hfpcr s)
      (hmov := fun h => by rw [hsve s]; exact h)
      (hzva := hzva s) (hcache := hcache s) (hcpu := hcpu s))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
             MemP ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_ro (by exact hmem')
      (by simp [ms', GhostMtState.applyThreadSingle]) hmon_pres)
    (entails_of_ac (show _ =
      iprop(ownExclMonAuth (Extra := Extra) ms ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ownTraceChanAuth tr rem ∗ erasedTrace ∗
             codeWord pc word ∗ MemP ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ codeWord pc word ∗ MemP ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ MemP ∗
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
            (regsOwnAt tid rb' ∗ MemP) ∗ (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine Entails.trans (BI.sep_mono_left hsi) ?_
  refine Entails.trans (BI.sep_mono_right BI.sep_elim_left) ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans (pure_intro_sep htn .rfl) ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  exact BI.sep_mono_left wokenRegsPoolU_applyThreadSingle

/-- Generic single-step `.tot` rule for store instructions writing `newBs` over `oldBs` at `ea`. -/
private theorem wpOneStep_store_bytes_gen {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {r : ExclRes} {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ (ms : MtState) (os : Tid) (ts : ThreadState),
      execThreadPure ms os ts inst =
        ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
          (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (hlen_eq : oldBs.length = newBs.length)
    (hlen64 : newBs.length ≤ 2 ^ 64)
    (hstep_eval : ∀ (ms : GhostMtState) (ts : ThreadState),
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      UserVaMapped ms.shared.mem →
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea (.own 1) oldBs) ⊢
        ⌜let s := ms.toThreadSingle ts
         let s' := Arm64.execInstPure inst s
         s'.pc = pc + 4#64 ∧ s'.status = .Running ∧ MachineRegs.ofState s' = rb' ∧
         s'.mem = ms.shared.mem.writeBytes ea newBs ∧ s'.tpidrEl0 = ts.tpidrEl0 ∧ s'.dit = ts.dit ∧
         s'.os = s.os ∧ s'.exclFails.length ≤ ts.exclFails.length⌝)
    (hicache : ∀ s : Arm64.State, (Arm64.execInstPure inst s).icache = s.icache := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hfpcr : ∀ s : Arm64.State, (Arm64.execInstPure inst s).fpcr = s.fpcr := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hsve : ∀ s : Arm64.State, (Arm64.execInstPure inst s).sve = s.sve := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hzva : ∀ s : Arm64.State, (Arm64.execInstPure inst s).zvaGranule = s.zvaGranule := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hcache : ∀ s : Arm64.State, (Arm64.execInstPure inst s).cacheLine = s.cacheLine := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hcpu : ∀ s : Arm64.State, (Arm64.execInstPure inst s).cpu = s.cpu := by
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
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _)
    fun hagree => ?_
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
  refine persist_extract_pure (hstep_eval ms ts hts htrun hts_pc hrb_eq hva) fun heval => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  rcases heval with ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl'⟩
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    rw [hexec_eq] at this; exact this
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' s'.exclMon true :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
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
      hts hva hsig hlen_eq hlen64 hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by rw [show s'.icache = ms.shared.icache from hicache s])
      (hfpcr := hfpcr s)
      (hmov := fun h => by rw [hsve s]; exact h)
      (hzva := hzva s) (hcache := hcache s) (hcpu := hcpu s))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ exclMonAt tid r ∗ erasedTrace ∗
             codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts) (s' := s')
      (newMon := s'.exclMon) (r := r))
    (entails_of_ac (show _ =
      iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗ ownTraceChanAuth tr rem ∗
             erasedTrace ∗ codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             exclMonAt tid none ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗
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

/-! ## 4. Concrete Memory-Instruction Step Rules -/

/-- `STR Wt, [Xn, Xm, LSL #2]` (32-bit scaled register-offset store). -/
public theorem wpOneStep_str32_regOff2 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word old : BitVec 32}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W32 rt (.RegOffset rn rm .UXTX 2)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 2) = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo32 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32))) := by
  have h1 := wpOneStep_store_bytes_gen (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := word)
    (inst := .str .W32 rt (.RegOffset rn rm .UXTX 2))
    (rb := rb) (rb' := rb) (r := r)
    (oldBs := leBytes32 old) (newBs := leBytes32 ((rb.readReg64 rt).truncate 32))
    halign hdec (by simp) (fun _ _ _ => rfl) (by simp) (by simp) fun ms ts hts htrun hts_pc hrb_eq hva => by
      rw [ptsToBytes_leBytes32_eq]
      refine (ownMtStateAuth_ptsTo32_canWrite hts).trans (BI.pure_mono fun hcw => ?_)
      have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
      have hs_rm : (ms.toThreadSingle ts).readReg64 rm = rb.readReg64 rm := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rm) hrb_eq
      have hs_rt : (ms.toThreadSingle ts).readReg64 rt = rb.readReg64 rt := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt) hrb_eq
      have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
        AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw
      have hs'_eq : Arm64.execInstPure (.str .W32 rt (.RegOffset rn rm .UXTX 2)) (ms.toThreadSingle ts) =
          ((ms.toThreadSingle ts).storeMem (ms.shared.mem.write32 ea ((rb.readReg64 rt).truncate 32))).advancePC := by
        simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
          checkRegSPAligned_of_cond _ _ (fun h => absurd h hrn), Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, evalAddrMode, extendVal, hs_rn, hs_rm, hea, huntag, MemWidth.bytes,
          show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hcw, hs_rt, AsmCore.Mem.writeSized]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun]
      · rw [hs'_eq, ← hrb_eq]; rfl
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, write32_eq_writeBytes_core]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]
  simpa [ptsToBytes_leBytes32_eq] using h1

/-- `LDR Wt, [Xn, Xm, LSL #2]` (32-bit scaled register-offset load). -/
public theorem wpOneStep_ldr32_regOff2 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word v : BitVec 32}
    {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.RegOffset rn rm .UXTX 2)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 2) = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg64 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v)) := by
  exact wpOneStep_load_gen halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
    refine (ownMtStateAuth_ptsTo32_read hts).trans (BI.pure_mono fun hread => ?_)
    have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
    have hs_rm : (ms.toThreadSingle ts).readReg64 rm = rb.readReg64 rm := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rm) hrb_eq
    have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W32 .W32 false rt (.RegOffset rn rm .UXTX 2)) (ms.toThreadSingle ts) =
        ((ms.toThreadSingle ts).writeReg64 rt (v.zeroExtend 64)).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_cond _ _ (fun h => absurd h hrn), Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, evalAddrMode, extendVal, hs_rn, hs_rm, hea, huntag, MemWidth.bytes,
        show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized,
        hread.2.1, CpuState.writeReg]
      congr 2; ext <;> simp [BitVec.zeroExtend]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun]
    · rw [hs'_eq, ← hrb_eq]; exact MachineRegs.ofState_writeReg64 _ rt (v.zeroExtend 64)
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]

/-- `LDR Wt, [Xn], #off` (32-bit post-indexed load). -/
public theorem wpOneStep_ldr32_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word v : BitVec 32}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt (v.zeroExtend 64)) ∗
              ptsTo32 ea dq v)) := by
  exact wpOneStep_load_gen halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
    refine (ownMtStateAuth_ptsTo32_read hts).trans (BI.pure_mono fun hread => ?_)
    have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
    have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W32 .W32 false rt (.PostIndex rn off)) (ms.toThreadSingle ts) =
        (((ms.toThreadSingle ts).writeReg64 rn (ea + off)).writeReg64 rt (v.zeroExtend 64)).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_cond _ _ (fun h => absurd h hrn), Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, evalAddrMode, hs_rn, hea, huntag, MemWidth.bytes,
        show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized,
        hread.2.1, CpuState.writeReg]
      congr 2; ext <;> simp [BitVec.zeroExtend]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun]
    · rw [hs'_eq, ← hrb_eq]
      have h1 := MachineRegs.ofState_writeReg64 ((ms.toThreadSingle ts).writeReg64 rn (ea + off)) rt (v.zeroExtend 64)
      have h2 := MachineRegs.ofState_writeReg64 (ms.toThreadSingle ts) rn (ea + off)
      change MachineRegs.ofState (((ms.toThreadSingle ts).writeReg64 rn (ea + off)).writeReg64 rt (v.zeroExtend 64)) = _
      rw [h1, h2]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]

/-- `LDRB Wt, [Xn], #off` (8-bit unsigned post-indexed byte load). -/
public theorem wpOneStep_ldrb_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {b : BitVec 8}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .B8 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt (b.zeroExtend 64)) ∗
              ptsTo8 ea dq b)) := by
  exact wpOneStep_load_gen halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
    refine (ownMtStateAuth_ptsTo8_read hts).trans (BI.pure_mono fun hread => ?_)
    have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
    have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W32 .B8 false rt (.PostIndex rn off)) (ms.toThreadSingle ts) =
        (((ms.toThreadSingle ts).writeReg64 rn (ea + off)).writeReg64 rt (b.zeroExtend 64)).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_cond _ _ (fun h => absurd h hrn), Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, evalAddrMode, hs_rn, hea, huntag, MemWidth.bytes,
        show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized,
        hread.2, CpuState.writeReg]
      congr 2; ext <;> simp [BitVec.zeroExtend]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun]
    · rw [hs'_eq, ← hrb_eq]
      have h1 := MachineRegs.ofState_writeReg64 ((ms.toThreadSingle ts).writeReg64 rn (ea + off)) rt (b.zeroExtend 64)
      have h2 := MachineRegs.ofState_writeReg64 (ms.toThreadSingle ts) rn (ea + off)
      change MachineRegs.ofState (((ms.toThreadSingle ts).writeReg64 rn (ea + off)).writeReg64 rt (b.zeroExtend 64)) = _
      rw [h1, h2]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64]
    · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]

private theorem ptsTo64_pair_eq_bytes {Extra : Nat → Iris.GFunctor}
    (ea : BitVec 64) (dq : DFrac) (v1 v2 : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  simpa using (ptsToBytes_append (Extra := Extra) ea dq (leBytes64 v1) (leBytes64 v2) (by simp)).symm

/-- `STP Xt1, Xt2, [Xn, #off]` (64-bit signed-offset pair store). -/
public theorem wpOneStep_stp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  have h1 := wpOneStep_store_bytes_gen (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := word)
    (inst := .stp .W64 rt1 rt2 (.Offset rn off))
    (rb := rb) (rb' := rb) (r := r)
    (oldBs := leBytes64 old1 ++ leBytes64 old2)
    (newBs := leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))
    halign hdec (by simp) (fun _ _ _ => rfl) (by simp) (by simp) fun ms ts hts htrun hts_pc hrb_eq hva => by
      rw [← ptsTo64_pair_eq_bytes]
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old1) ∗
                ptsTo64 (ea + 8#64) (.own 1) old2) by ac_rfl)) ?_
      refine persist_extract_pure (ownMtStateAuth_ptsTo64_canWrite hts) fun hcw1 => ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ∗
                ptsTo64 ea (.own 1) old1) by ac_rfl)) ?_
      refine (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_canWrite hts)).trans (BI.pure_mono fun hcw2 => ?_)
      have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
      have hs_sp : (ms.toThreadSingle ts).sp = rb.sp := by
        simpa [MachineRegs.ofState] using congrArg (fun x => x.sp) hrb_eq
      have hs_rt1 : (ms.toThreadSingle ts).readReg64 rt1 = rb.readReg64 rt1 := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt1) hrb_eq
      have hs_rt2 : (ms.toThreadSingle ts).readReg64 rt2 = rb.readReg64 rt2 := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt2) hrb_eq
      have huntag1 : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
        AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw1
      have huntag2 : (ms.toThreadSingle ts).untagDataAddr (ea + 8#64) = ea + 8#64 :=
        AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw2
      have hs'_eq : Arm64.execInstPure (.stp .W64 rt1 rt2 (.Offset rn off)) (ms.toThreadSingle ts) =
          ((ms.toThreadSingle ts).storeMem
            ((ms.shared.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2))).advancePC := by
        simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
          checkRegSPAligned_of_cond _ _ (fun h => by rw [hs_sp]; exact hsp h),
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, hs_rn, hea, huntag1, huntag2,
          MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hcw1, hcw2, Bool.and_self,
          hs_rt1, hs_rt2, AsmCore.Mem.writeSized]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun]
      · rw [hs'_eq, ← hrb_eq]; rfl
      · rw [hs'_eq]
        simp only [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle,
          write64_eq_writeBytes_core]
        simpa using writeBytes_append_core ms.shared.mem ea
          (leBytes64 (rb.readReg64 rt1)) (leBytes64 (rb.readReg64 rt2))
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]
  rw [← ptsTo64_pair_eq_bytes] at h1
  simpa [← ptsTo64_pair_eq_bytes] using h1

/-- `STP Xt1, Xt2, [Xn, #off]!` (64-bit pre-indexed pair store). -/
public theorem wpOneStep_stp64_preIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  have h1 := wpOneStep_store_bytes_gen (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := word)
    (inst := .stp .W64 rt1 rt2 (.PreIndex rn off))
    (rb := rb) (rb' := rb.writeReg64 rn ea) (r := r)
    (oldBs := leBytes64 old1 ++ leBytes64 old2)
    (newBs := leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))
    halign hdec (by simp) (fun _ _ _ => rfl) (by simp) (by simp) fun ms ts hts htrun hts_pc hrb_eq hva => by
      rw [← ptsTo64_pair_eq_bytes]
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old1) ∗
                ptsTo64 (ea + 8#64) (.own 1) old2) by ac_rfl)) ?_
      refine persist_extract_pure (ownMtStateAuth_ptsTo64_canWrite hts) fun hcw1 => ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ∗
                ptsTo64 ea (.own 1) old1) by ac_rfl)) ?_
      refine (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_canWrite hts)).trans (BI.pure_mono fun hcw2 => ?_)
      have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
      have hs_sp : (ms.toThreadSingle ts).sp = rb.sp := by
        simpa [MachineRegs.ofState] using congrArg (fun x => x.sp) hrb_eq
      have hs_rt1 : (ms.toThreadSingle ts).readReg64 rt1 = rb.readReg64 rt1 := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt1) hrb_eq
      have hs_rt2 : (ms.toThreadSingle ts).readReg64 rt2 = rb.readReg64 rt2 := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt2) hrb_eq
      have huntag1 : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
        AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw1
      have huntag2 : (ms.toThreadSingle ts).untagDataAddr (ea + 8#64) = ea + 8#64 :=
        AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw2
      have hs'_eq : Arm64.execInstPure (.stp .W64 rt1 rt2 (.PreIndex rn off)) (ms.toThreadSingle ts) =
          (((ms.toThreadSingle ts).storeMem
            ((ms.shared.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2))).writeReg64 rn ea).advancePC := by
        simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
          checkRegSPAligned_of_cond _ _ (fun h => by rw [hs_sp]; exact hsp h),
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, hs_rn, hea, huntag1, huntag2,
          MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hcw1, hcw2, Bool.and_self,
          hs_rt1, hs_rt2, AsmCore.Mem.writeSized]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun]
      · rw [hs'_eq, ← hrb_eq]
        change MachineRegs.ofState (((ms.toThreadSingle ts).storeMem _).writeReg64 rn ea) = _
        rw [MachineRegs.ofState_writeReg64]; rfl
      · rw [hs'_eq]
        simp only [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle,
          write64_eq_writeBytes_core]
        simpa using writeBytes_append_core ms.shared.mem ea
          (leBytes64 (rb.readReg64 rt1)) (leBytes64 (rb.readReg64 rt2))
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
  rw [← ptsTo64_pair_eq_bytes] at h1
  simpa [← ptsTo64_pair_eq_bytes] using h1

/-- `LDP Xt1, Xt2, [Xn, #off]` (64-bit signed-offset pair load). -/
public theorem wpOneStep_ldp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq1 dq2 : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq1 v1 ∗ ptsTo64 (ea + 8#64) dq2 v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq1 v1 ∗ ptsTo64 (ea + 8#64) dq2 v2)) := by
  have h1 := wpOneStep_load_gen (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (word := word)
    (inst := .ldp .W64 false rt1 rt2 (.Offset rn off))
    (rb := rb) (rb' := (rb.writeReg64 rt1 v1).writeReg64 rt2 v2)
    (MemP := iprop(ptsTo64 ea dq1 v1 ∗ ptsTo64 (ea + 8#64) dq2 v2))
    halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea dq1 v1) ∗
                ptsTo64 (ea + 8#64) dq2 v2) by ac_rfl)) ?_
      refine persist_extract_pure (ownMtStateAuth_ptsTo64_read hts) fun hr1 => ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 (ea + 8#64) dq2 v2) ∗
                ptsTo64 ea dq1 v1) by ac_rfl)) ?_
      refine (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_read hts)).trans (BI.pure_mono fun hr2 => ?_)
      have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
      have hs_sp : (ms.toThreadSingle ts).sp = rb.sp := by
        simpa [MachineRegs.ofState] using congrArg (fun x => x.sp) hrb_eq
      have huntag1 : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
        AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hr1.1
      have huntag2 : (ms.toThreadSingle ts).untagDataAddr (ea + 8#64) = ea + 8#64 :=
        AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hr2.1
      have hs'_eq : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.Offset rn off)) (ms.toThreadSingle ts) =
          (((ms.toThreadSingle ts).writeReg64 rt1 v1).writeReg64 rt2 v2).advancePC := by
        simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
          checkRegSPAligned_of_cond _ _ (fun h => by rw [hs_sp]; exact hsp h),
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, hs_rn, hea, huntag1, huntag2,
          MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hr1.1, hr2.1, Bool.and_self,
          AsmCore.Mem.readSized, hr1.2, hr2.2, CpuState.writeReg]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun]
      · rw [hs'_eq, ← hrb_eq]
        change MachineRegs.ofState (((ms.toThreadSingle ts).writeReg64 rt1 v1).writeReg64 rt2 v2) = _
        rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
  exact h1

/-- `LDP Xt1, Xt2, [Xn], #off` (64-bit post-indexed pair load). -/
public theorem wpOneStep_ldp64_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq1 dq2 : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq1 v1 ∗ ptsTo64 (ea + 8#64) dq2 v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq1 v1 ∗ ptsTo64 (ea + 8#64) dq2 v2)) := by
  have h1 := wpOneStep_load_gen (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (word := word)
    (inst := .ldp .W64 false rt1 rt2 (.PostIndex rn off))
    (rb := rb) (rb' := ((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2)
    (MemP := iprop(ptsTo64 ea dq1 v1 ∗ ptsTo64 (ea + 8#64) dq2 v2))
    halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea dq1 v1) ∗
                ptsTo64 (ea + 8#64) dq2 v2) by ac_rfl)) ?_
      refine persist_extract_pure (ownMtStateAuth_ptsTo64_read hts) fun hr1 => ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 (ea + 8#64) dq2 v2) ∗
                ptsTo64 ea dq1 v1) by ac_rfl)) ?_
      refine (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_read hts)).trans (BI.pure_mono fun hr2 => ?_)
      have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
        simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
      have hs_sp : (ms.toThreadSingle ts).sp = rb.sp := by
        simpa [MachineRegs.ofState] using congrArg (fun x => x.sp) hrb_eq
      have huntag1 : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
        AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hr1.1
      have huntag2 : (ms.toThreadSingle ts).untagDataAddr (ea + 8#64) = ea + 8#64 :=
        AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hr2.1
      have hs'_eq : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.PostIndex rn off)) (ms.toThreadSingle ts) =
          ((((ms.toThreadSingle ts).writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2).advancePC := by
        simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
          checkRegSPAligned_of_cond _ _ (fun h => by rw [hs_sp]; exact hsp h),
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, hs_rn, hea, huntag1, huntag2,
          MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hr1.1, hr2.1, Bool.and_self,
          AsmCore.Mem.readSized, hr1.2, hr2.2, CpuState.writeReg]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun]
      · rw [hs'_eq, ← hrb_eq]
        change MachineRegs.ofState ((((ms.toThreadSingle ts).writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) = _
        rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64]
      · rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]
  exact h1

/-! ## 5. `ptsToBytes`, `bigSepFin`, and `PreservesCalleeRegs` Utilities -/

@[expose] public def zeroBytes (n : Nat) : List (BitVec 8) := List.replicate n 0#8

public theorem zeroBytes_length (n : Nat) : (zeroBytes n).length = n := List.length_replicate

public theorem ptsToBytes_cons_eq {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) (bs : List (BitVec 8))
    (hlen : bs.length + 1 ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (b :: bs) =
      iprop(ptsTo8 addr dq b ∗ ptsToBytes (addr + 1#64) dq bs) := by
  have h1 : b :: bs = [b] ++ bs := rfl
  rw [h1, ptsToBytes_append (hlen := by simp; omega)]
  have h8 : ptsToBytes (Extra := Extra) addr dq [b] = ptsTo8 addr dq b := by
    rw [ptsToBytes_eq, ptsTo8_eq]
  rw [h8]; rfl

public theorem ptsToBytes_slice_ro {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (s e : Nat)
    (hs : s ≤ e) (he : e ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr .discard bs ⊢
      ptsToBytes (addr + BitVec.ofNat 64 s) .discard ((bs.drop s).take (e - s)) := by
  have hsplit1 : bs = bs.take s ++ bs.drop s := (List.take_append_drop s bs).symm
  have hsplit2 : bs.drop s = (bs.drop s).take (e - s) ++ (bs.drop s).drop (e - s) :=
    (List.take_append_drop (e - s) (bs.drop s)).symm
  have hlen1 : (bs.take s).length = s := by simp; omega
  have hlen_d : (bs.drop s).length = bs.length - s := List.length_drop
  have h1 : ptsToBytes (Extra := Extra) addr .discard bs =
      iprop(ptsToBytes addr .discard (bs.take s) ∗
            ptsToBytes (addr + BitVec.ofNat 64 s) .discard (bs.drop s)) := by
    calc ptsToBytes (Extra := Extra) addr .discard bs
        = ptsToBytes addr .discard (bs.take s ++ bs.drop s) := by rw [← hsplit1]
      _ = iprop(ptsToBytes addr .discard (bs.take s) ∗
                ptsToBytes (addr + BitVec.ofNat 64 (bs.take s).length) .discard (bs.drop s)) :=
            ptsToBytes_append addr .discard _ _ (by simp; omega)
      _ = _ := by rw [hlen1]
  have h2 : ptsToBytes (Extra := Extra) (addr + BitVec.ofNat 64 s) .discard (bs.drop s) =
      iprop(ptsToBytes (addr + BitVec.ofNat 64 s) .discard ((bs.drop s).take (e - s)) ∗
            ptsToBytes (addr + BitVec.ofNat 64 s + BitVec.ofNat 64 ((bs.drop s).take (e - s)).length)
              .discard ((bs.drop s).drop (e - s))) := by
    calc ptsToBytes (Extra := Extra) (addr + BitVec.ofNat 64 s) .discard (bs.drop s)
        = ptsToBytes (addr + BitVec.ofNat 64 s) .discard ((bs.drop s).take (e - s) ++ (bs.drop s).drop (e - s)) := by
            rw [← hsplit2]
      _ = _ := ptsToBytes_append _ .discard _ _ (by simp; omega)
  rw [h1]
  refine BI.sep_elim_right.trans ?_
  rw [h2]
  exact BI.sep_elim_left

public theorem ptsToBytes_rep4_to_ptsTo32 {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) :
    ptsToBytes (Extra := Extra) addr (.own 1) (zeroBytes 4) ⊢ ptsTo32 addr (.own 1) 0#32 :=
  entails_of_ac (ptsTo32_zero_of_ptsToBytes_replicate4 addr (.own 1))

public theorem ptsToBytes_rep8_to_ptsTo64 {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) :
    ptsToBytes (Extra := Extra) addr (.own 1) (zeroBytes 8) ⊢ ptsTo64 addr (.own 1) 0#64 :=
  entails_of_ac (ptsTo64_zero_of_ptsToBytes_replicate8 addr (.own 1))

public theorem ptsToBytes_zero_split {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr (.own 1) (zeroBytes (a + b)) =
      iprop(ptsToBytes addr (.own 1) (zeroBytes a) ∗
            ptsToBytes (addr + BitVec.ofNat 64 a) (.own 1) (zeroBytes b)) := by
  simpa [zeroBytes] using ptsToBytes_replicate_split (Extra := Extra) addr (.own 1) 0#8 a b h

public theorem bigSepFin_persist_forall {Extra : Nat → Iris.GFunctor} {n : Nat}
    {P : Fin n → MtIPropFor Extra} [∀ i, Persistent (P i)] :
    bigSepFin n P ⊢ iprop(∀ i : Fin n, P i) := by
  apply BI.forall_intro; intro i
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [bigSepFin_succ]
    refine Fin.cases ?_ ?_ i
    · exact BI.sep_elim_left
    · intro j; exact BI.sep_elim_right.trans (ih (P := fun k => P k.succ) j)

public theorem bigSepFin_of_forall_bupd {Extra : Nat → Iris.GFunctor} {n : Nat}
    {P Q : Fin n → MtIPropFor Extra} (h : ∀ i : Fin n, P i ⊢ |==> Q i) :
    bigSepFin n P ⊢ |==> bigSepFin n Q := by
  induction n with
  | zero => rw [bigSepFin_zero, bigSepFin_zero]; exact BIUpdate.intro
  | succ m ih =>
    rw [bigSepFin_succ, bigSepFin_succ]
    refine (BI.sep_mono (h 0) (ih (fun j => h j.succ))).trans ?_
    exact Iris.bupd_frame_right.trans <| (BIUpdate.mono Iris.bupd_frame_left).trans BIUpdate.trans

public theorem bigSepFin_cons_iff {Extra : Nat → Iris.GFunctor} {n : Nat}
    (P : Fin (n + 1) → MtIPropFor Extra) :
    bigSepFin (n + 1) P = iprop(P 0 ∗ bigSepFin n (fun i => P i.succ)) := bigSepFin_succ P

public theorem bigSepFin_snoc_iff {Extra : Nat → Iris.GFunctor} {n : Nat}
    (P : Fin (n + 1) → MtIPropFor Extra) :
    bigSepFin (n + 1) P ⊣⊢ iprop(bigSepFin n (fun i => P i.castSucc) ∗ P (Fin.last n)) := by
  induction n with
  | zero =>
    rw [bigSepFin_succ, bigSepFin_zero, bigSepFin_zero]
    exact BI.sep_comm
  | succ m ih =>
    rw [bigSepFin_succ P, bigSepFin_succ (fun i => P i.castSucc)]
    have hstep := ih (fun i => P i.succ)
    constructor
    · refine (BI.sep_mono_right hstep.mp).trans ?_
      exact BI.sep_assoc.symm.mp
    · refine BI.sep_assoc.mp.trans ?_
      exact BI.sep_mono_right hstep.mpr

public theorem bigSepFin_elim_elem {Extra : Nat → Iris.GFunctor} {n : Nat}
    (P : Fin n → MtIPropFor Extra) (i : Fin n) :
    bigSepFin n P ⊢ iprop(P i ∗ (P i -∗ bigSepFin n P)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [bigSepFin_succ]
    refine Fin.cases ?_ ?_ i
    · mt_start as ⟨h0, hRest⟩
      mt_splitl [h0]; · mt_exact h0
      · mt_intro h0'; mt_frame
    · intro j
      refine (BI.sep_mono_right (ih (fun k => P k.succ) j)).trans ?_
      mt_start as ⟨h0, ⟨hj, hK⟩⟩
      mt_splitl [hj]; · mt_exact hj
      · mt_intro hj'
        mt_splitl [h0]; · mt_exact h0
        · mt_apply hK; mt_exact hj'

public theorem bigSepFin_zero_u32 {Extra : Nat → Iris.GFunctor}
    (base : BitVec 64) (n : Nat) (hn : 4 * n ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base (.own 1) (zeroBytes (4 * n)) ⊢
      bigSepFin n (fun i => ptsTo32 (base + BitVec.ofNat 64 (4 * i.val)) (.own 1) 0#32) := by
  induction n generalizing base with
  | zero =>
    simp only [Nat.mul_zero, zeroBytes, List.replicate_zero, ptsToBytes_nil, bigSepFin_zero]; exact .rfl
  | succ m ih =>
    have hsplit : 4 * (m + 1) = 4 + 4 * m := by omega
    rw [hsplit, ptsToBytes_zero_split base 4 (4 * m) (by omega), bigSepFin_succ]
    refine BI.sep_mono ?_ ?_
    · simpa [BitVec.add_zero] using ptsToBytes_rep4_to_ptsTo32 (Extra := Extra) base
    · refine (ih (base + 4#64) (by omega)).trans ?_
      refine entails_of_ac ?_
      congr 1; funext j; congr 1
      simp only [Fin.val_succ, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

public theorem cal_x19_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x19 = a.x19 := h.1
public theorem cal_x20_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x20 = a.x20 := h.2.1
public theorem cal_x21_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x21 = a.x21 := h.2.2.1
public theorem cal_x22_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x22 = a.x22 := h.2.2.2.1
public theorem cal_x23_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x23 = a.x23 := h.2.2.2.2.1
public theorem cal_x24_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x24 = a.x24 := h.2.2.2.2.2.1
public theorem cal_x25_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x25 = a.x25 := h.2.2.2.2.2.2.1
public theorem cal_x26_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x26 = a.x26 := h.2.2.2.2.2.2.2.1
public theorem cal_x27_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x27 = a.x27 := h.2.2.2.2.2.2.2.2.1
public theorem cal_x28_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x28 = a.x28 := h.2.2.2.2.2.2.2.2.2.1
public theorem cal_x29_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x29 = a.x29 := h.2.2.2.2.2.2.2.2.2.2.1
public theorem cal_x30_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x30 = a.x30 := h.2.2.2.2.2.2.2.2.2.2.2.1
public theorem cal_sp_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.sp = a.sp := h.2.2.2.2.2.2.2.2.2.2.2.2

public theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (BI.sep_mono h .rfl).trans (BI.sep_comm.mp.trans (BI.wand_elim .rfl))

end CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc
