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
import ProofLib.Arm64.Core.MtInvariants
import ProofLib.Arm64.Core.MtCameras
import Iris.BI.DerivedLaws

/-!
# End-to-End Unified Iris-ARM64 Feature Tests

Untrusted regression suite (`Role::Test`, `0` TCB edits, zero Iris in public signatures):
1. **User-Extensible Custom Camera** (`custom_camera_auth_partialRunsTo`): discrete
   `ExclAuthUR (DiscreteVal Nat)` via `MtGF (singleExtra MyUserUR)` + `InConstG`, `ownInG_alloc`,
   `ownInG_op`, `ownInG_update` (`bupd_wpMode`), and `ownInG_valid`, closing to `ProcessPartialRunsTo`.
2. **Later Credits (`£ 1`) + Non-Timeless Higher-Order Invariant + `savedProp`**
   (`later_credit_savedProp_inv_partialRunsTo`): `savedProp_alloc` / `savedProp_agree` on a
   non-timeless higher-order proposition with nested `inv`, opened via `wpStepMode_inv_lc`,
   `Iris.lc_fupd_elim_later`, and `inv_acc_lc`.
3. **Zero-Duplication `twp → wp`, Spawn Token (`singleThread` → `multiThreaded`), & Discards**
   (`twp_same_proof_totalRunsTo`, `twp_lifted_to_wp_partialRunsTo`, `spawn_token_clone_partialRunsTo`):
   one `twp` proof closed to both `ProcessRunsTo` and `ProcessPartialRunsTo` via `twp_to_wp` +
   `singleThread_discard` + channel opt-outs (`effOwn_discard`, `ctOwn_discard`, `syscOwn_discard`,
   `memCred_discard_full`), plus real `SYS_clone` (`wpStepMode_clone_first` + `wpMode_loeb`).
-/

set_option autoImplicit false
local stepindex Nat

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep AtomSep.MtIris
open Iris Iris.OFE Iris.ORA Iris.UORA Iris.BI

namespace ProofLib.Arm64.Testing.Concurrency

/-! ## Section 0: BI Helpers, Minimal Machine Setup, & Framed Unified Stepping -/

local instance {Extra : Nat → Iris.GFunctor} : Std.Associative (α := MtIPropFor Extra) BIBase.sep := ⟨fun _ _ _ => BiEntails.to_eq sep_assoc⟩
local instance {Extra : Nat → Iris.GFunctor} : Std.Commutative (α := MtIPropFor Extra) BIBase.sep := ⟨fun _ _ => BiEntails.to_eq sep_comm⟩
private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := h ▸ .rfl
private theorem bupd_frame_l {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} : iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
  sep_comm.mp.trans (BIUpdate.frame_right.trans (BIUpdate.mono sep_comm.mp))
private theorem bupd_sep {Extra : Nat → Iris.GFunctor} {P P' Q Q' : MtIPropFor Extra} (h1 : P ⊢ |==> P') (h2 : Q ⊢ |==> Q') :
    iprop(P ∗ Q) ⊢ |==> iprop(P' ∗ Q') := (sep_mono h1 h2).trans (BIUpdate.frame_right.trans ((BIUpdate.mono bupd_frame_l).trans BIUpdate.trans))
private theorem pers_dup {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} (hp : P ⊢ □ P) : P ⊢ iprop(P ∗ P) :=
  hp.trans ((persistent_sep_dup (P := iprop(□ P))).mp.trans (sep_mono intuitionistically_elim intuitionistically_elim))
private abbrev lc1 {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra := £ 1
private abbrev codeAt {Extra : Nat → Iris.GFunctor} (t : Tid) (pc : BitVec 64) (w : BitVec 32) : MtIPropFor Extra :=
  ownMtFrag (atTid t (AtomSep.fragCodeAt pc (leBytes32 w)))
private abbrev idleFrags {Extra : Nat → Iris.GFunctor} (t : Tid) : MtIPropFor Extra :=
  iprop(tpidrOwnAt t .discard 0#64 ∗ ownMtFrag (atTid t (fragSigAltStack {})) ∗ ownMtFrag (atTid t (fragSigMask 0#64)))
private abbrev exitIo {Extra : Nat → Iris.GFunctor} (t : Tid) : MtIPropFor Extra :=
  iprop(ownMtFrag (atTid t (fragStdout [])) ∗ ownMtFrag (atTid t (fragStderr [])) ∗ ownMtFrag (atTid t (fragFsEntries (.own 1) (fun _ => none))))
private abbrev erasedNoMem {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra := iprop(effIgnored ∗ ctIgnored ∗ syscIgnored)

private def codeBase      : BitVec 64 := 0x10000#64
private def nopWord       : BitVec 32 := 0xd503201f#32 -- NOP
private def movzX0_42Word : BitVec 32 := 0xd2800540#32 -- MOVZ X0, #42
private def movzX0_99Word : BitVec 32 := 0xd2800c60#32 -- MOVZ X0, #99
private def movzX8_94Word : BitVec 32 := 0xd2800bc8#32 -- MOVZ X8, #94 (SYS_exit_group)
private def cbzX0_16Word  : BitVec 32 := 0xb4000080#32 -- CBZ X0, +0x10
private def bSelfWord     : BitVec 32 := 0x14000000#32 -- B #0
private theorem cb8  : codeBase + 4#64 + 4#64 = codeBase + 8#64 := by decide
private theorem cb12 : codeBase + 8#64 + 4#64 = codeBase + 12#64 := by decide
private theorem cb16 : codeBase + 12#64 + 4#64 = codeBase + 16#64 := by decide
private theorem cb20 : codeBase + 16#64 + 4#64 = codeBase + 20#64 := by decide
private def tinyBytes (words : List (BitVec 32)) : List (BitVec 8) :=
  words.flatMap fun w => [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- Construct a minimal running AArch64 machine state hosting `words` at `0x10000`. -/
public def mkTinyInitState (words : List (BitVec 32)) (regs0 : RegFile) : Arm64.State :=
  let bs := words.flatMap fun w => [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]
  { regs := regs0, vregs := VRegFile.empty, sp := 0x40000#64, pc := 0x10000#64, pstate := PState.zero,
    mem := Mem.ofFn (fun a => if h : (a - 0x10000#64).toNat < bs.length then bs[(a - 0x10000#64).toNat]'h else 0#8)
      (fun a => if (a - 0x10000#64).toNat < bs.length then some Perm.rx else none),
    tpidrEl0 := 0#64, fpsr := 0#32, dit := false, exclFails := [], sve := SveState.empty, status := .Running,
    os := { fs := (initFsState {}).setTree { names := [] } } }

private theorem tinyBytes_length (words : List (BitVec 32)) : (tinyBytes words).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons _ _ ih => simp only [tinyBytes, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega

private def initFragOf (words : List (BitVec 32)) (regs0 : RegFile) : MachineFrag :=
  AtomSep.fragCodeAt codeBase (tinyBytes words) • (fragRegs (MachineRegs.ofState (mkTinyInitState words regs0)) •
  (fragTpidr .discard 0#64 • (fragSigAltStack {} • (fragSigMask 0#64 •
  (fragStdout [] • (fragStderr [] • fragFsEntries (.own 1) (fun _ => none)))))))

private theorem mkTinyInitState_valid (words : List (BitVec 32)) (hlen : words.length ≤ 16) (regs0 : RegFile) :
    let s0 := mkTinyInitState words regs0; let f0 := atTid mainTid (initFragOf words regs0)
    s0.status = .Running ∧ UserVaMapped s0.mem ∧ SigStateInvCore s0.os ∧
    MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧ MtTpidrDiscardOnly f0 ∧ MtDitRel (GhostMtState.ofSingle s0) f0 ∧
    MtExclMonUnknownOnly f0 := by
  have hblen : (tinyBytes words).length ≤ 64 := by rw [tinyBytes_length]; omega
  refine ⟨rfl, ?_, ⟨by dsimp only [mkTinyInitState]; decide, by dsimp only [mkTinyInitState]; decide, rfl⟩,
    ?_, (mtTpidrDiscardOnly_atTid_iff _ _).mpr (tpidrDiscardOnly_discard _), mtDitRel_atTid _ _ _,
    (mtExclMonUnknownOnly_atTid_iff _ _).mpr trivial⟩
  · intro a hm; dsimp only [mkTinyInitState, Mem.ofFn, Mem.perm] at hm; change a.toNat < USER_VA_LIMIT
    by_cases h1 : (a - 0x10000#64).toNat < (tinyBytes words).length
    · dsimp only [USER_VA_LIMIT]; bv_omega
    · simp only [tinyBytes] at h1; simp only [h1, ↓reduceIte, Option.map_none] at hm; cases hm
  · rw [mtMachineRelProp_ofSingle_iff, machineRelProp_iff_cpu_linux _ _ (fun _ => rfl)]
    refine ⟨⟨⟨rfl, ⟨trivial, rfl⟩, ?_, ?_, fun _ hk => (by cases hk), fun _ _ _ => Nat.le_refl _, fun _ _ hr => by
      simp only [initFragOf, AtomSep.fragCodeAt, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack,
        fragSigMask, fragStdout, fragStderr, fragFsEntries] at hr
      cases hr⟩, ?_⟩, trivial, ⟨trivial, trivial, trivial, trivial⟩⟩
    · intro _ _ hc; simp only [initFragOf, AtomSep.fragCodeAt, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack,
        fragSigMask, fragStdout, fragStderr, fragFsEntries] at hc; cases hc
    · intro a ag ha
      have ha' : (AtomSep.fragCodeAt codeBase (tinyBytes words)).codeMem a = some ag := by
        have hnil : ((AtomSep.fragCodeAt codeBase (tinyBytes words)).codeMem a • (none : Option CodeCellUR)) =
            (AtomSep.fragCodeAt codeBase (tinyBytes words)).codeMem a := by
          cases (AtomSep.fragCodeAt codeBase (tinyBytes words)).codeMem a <;> rfl
        exact hnil ▸ ha
      have hle : (tinyBytes words).length ≤ 2 ^ 64 := by omega
      simp only [AtomSep.fragCodeAt, codeBase, hle, ↓reduceIte] at ha'
      by_cases hIdx : (a - 0x10000#64).toNat < (tinyBytes words).length
      · simp only [hIdx, ↓reduceDIte] at ha'; have hIdx' : (a - 0x10000#64).toNat < (words.flatMap fun w =>
            [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]).length := hIdx
        exact ⟨(tinyBytes words)[(a - 0x10000#64).toNat]'hIdx, (Option.some.inj ha').symm,
          by simp only [linuxCpuView, mkTinyInitState, Mem.ofFn, Mem.perm, hIdx', ↓reduceIte]; rfl,
          by simp only [linuxCpuView, mkTinyInitState, Mem.ofFn, Mem.metaReadable, hIdx', ↓reduceIte]; rfl,
          by simp only [linuxCpuView, mkTinyInitState, Mem.ofFn, Mem.read8, hIdx', ↓reduceDIte]; rfl⟩
      · simp only [hIdx, ↓reduceDIte] at ha'; cases ha'
    · exact ⟨fun _ _ h => (by cases h), trivial, Nat.zero_le _, ⟨fun _ => fsOfdInv_setTree (fsOfdInv_initFsState {}) _, fun _ _ h => (by cases h)⟩, Nat.zero_le _, trivial,
        ⟨by dsimp only [mkTinyInitState]; decide, ⟨stdioOutFdEntry, rfl, rfl, rfl⟩, rfl⟩,
        ⟨by dsimp only [mkTinyInitState]; decide, ⟨stdioOutFdEntry, rfl, rfl, rfl⟩, rfl⟩,
        ⟨Iris.DFrac.valid_own_one, ⟨.plain (fun _ => none), rfl, ⟨rfl, rfl, rfl⟩⟩⟩,
        ⟨.gib64, fun _ _ => ⟨by simp [initFragOf, AtomSep.fragCodeAt, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, VaPool.add],
          fun _ _ => by simp [initFragOf, AtomSep.fragCodeAt, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, VaPool.add]⟩,
          Or.inl ⟨by simp [initFragOf, AtomSep.fragCodeAt, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, VaPool.add],
            fun _ _ => by simp [initFragOf, AtomSep.fragCodeAt, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, VaPool.add]⟩⟩,
        trivial, rfl, rfl, trivial, fun _ h => (by cases h), fun _ => trivial⟩

private theorem atTid_fragCodeAt_eq_tid (t1 t2 : Tid) (pc : BitVec 64) (bs : List (BitVec 8)) :
    atTid t1 (AtomSep.fragCodeAt pc bs) = atTid t2 (AtomSep.fragCodeAt pc bs) := by
  rw [← ofLinux_fragCodeAt]; exact atTid_ofLinux_shared t1 t2 _ ⟨rfl, rfl, rfl⟩

private theorem codeAt_pers {Extra : Nat → Iris.GFunctor} (tid : Tid) (pc : BitVec 64) (w : BitVec 32) :
    codeAt (Extra := Extra) tid pc w ⊢ □ codeAt tid pc w := by
  have hcore : Iris.ORA.core (AtomSep.fragCodeAt pc (leBytes32 w)) = AtomSep.fragCodeAt pc (leBytes32 w) := by
    apply MachineFragCore.ext <;> try rfl
    funext a; change Iris.ORA.core ((AtomSep.fragCodeAt pc (leBytes32 w)).codeMem a) = _
    cases (AtomSep.fragCodeAt pc (leBytes32 w)).codeMem a <;> rfl
  haveI : Iris.ORA.CoreId (atTid tid (AtomSep.fragCodeAt pc (leBytes32 w))) := ⟨by
    change some (Iris.ORA.core (atTid tid (AtomSep.fragCodeAt pc (leBytes32 w)))) = some _; rw [← atTid_core, hcore]⟩
  exact ownMtFrag_coreId_pers _

private theorem erasedNoMem_dup {Extra : Nat → Iris.GFunctor} : erasedNoMem (Extra := Extra) ⊢ iprop(erasedNoMem ∗ erasedNoMem) :=
  pers_dup ((sep_mono effIgnored_pers ((sep_mono ctIgnored_pers syscIgnored_pers).trans intuitionistically_sep.mpr)).trans intuitionistically_sep.mpr)
private theorem discard_three_channels {Extra : Nat → Iris.GFunctor} (tr ct : List Arm64.Effect) (sy : List Arm64.SyscallEvent) :
    iprop(effOwn (Extra := Extra) tr ∗ ctOwn ct ∗ syscOwn sy) ⊢ |==> erasedNoMem :=
  bupd_sep (effOwn_discard tr) (bupd_sep (ctOwn_discard ct) (syscOwn_discard sy))
/-- Demonstrates all 4 channel opt-outs (`effOwn_discard`, `ctOwn_discard`, `syscOwn_discard`,
    `memCred_discard_full`) together with `singleThread_discard`. -/
private theorem discard_all_channels_and_singleThread {Extra : Nat → Iris.GFunctor}
    (tr ct : List Arm64.Effect) (sy : List Arm64.SyscallEvent) (rem : Nat) (q : Iris.Qp) :
    iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ memCred rem) ∗ (effOwn tr ∗ ctOwn ct ∗ syscOwn sy) ∗ singleThread (.own q)) ⊢
      |==> iprop(ownTraceChanAuth tr 0 ∗ erasedTrace ∗ singleThread .discard) := by
  refine (bupd_sep (memCred_discard_full tr rem) (bupd_sep (discard_three_channels tr ct sy) (singleThread_discard q))).trans (BIUpdate.mono ?_)
  rw [erasedTrace_eq]; exact entails_of_eq (by dsimp only [erasedNoMem]; ac_rfl)
private theorem unpack_init {Extra : Nat → Iris.GFunctor} (words : List (BitVec 32)) (regs0 : RegFile) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (initFragOf words regs0)) ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ⊢
      |==> iprop(ownMtFrag (atTid mainTid (AtomSep.fragCodeAt codeBase (tinyBytes words))) ∗
                 regsOwnAt mainTid (MachineRegs.ofState (mkTinyInitState words regs0)) ∗ idleFrags mainTid ∗ exitIo mainTid ∗ erasedNoMem) := by
  unfold initFragOf; rw [memCred_zero]; simp only [atTid_op, ownMtFrag_op, ← regsOwnAt_eq, ← tpidrOwnAt_eq]
  exact (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl sep_emp.mp))).trans
    ((sep_mono .rfl (discard_three_channels [] [] [])).trans (bupd_frame_l.trans (BIUpdate.mono (entails_of_eq (by dsimp only [idleFrags, exitIo]; ac_rfl)))))
private theorem codeAt_cons {Extra : Nat → Iris.GFunctor} (tid : Tid) (pc : BitVec 64)
    (w : BitVec 32) (ws : List (BitVec 32)) (h : (tinyBytes ws).length ≤ 64) :
    ownMtFrag (Extra := Extra) (atTid tid (AtomSep.fragCodeAt pc (tinyBytes (w :: ws)))) =
      iprop(codeAt tid pc w ∗ ownMtFrag (atTid tid (AtomSep.fragCodeAt (pc + 4#64) (tinyBytes ws)))) := by
  have h1 : tinyBytes (w :: ws) = leBytes32 w ++ tinyBytes ws := rfl
  rw [h1, fragCodeAt_append (by simp only [leBytes32, List.length_cons, List.length_nil]; omega), atTid_op, ownMtFrag_op]; rfl
private theorem traceChan_step_erasedNoMem {Extra : Nat → Iris.GFunctor} (tr delta : List Arm64.Effect) (rem : Nat) :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedNoMem) ⊢ |==> iprop(ownTraceChanAuth (tr ++ delta) rem ∗ erasedNoMem) := by
  have hQ : ownTraceChanRaw (Extra := Extra) (optOutIgnored, optOutIgnored, optOutIgnored, memBudgetCred 0) = erasedNoMem := by
    rw [ownTraceChanRaw_quad]
    change iprop(ownTraceChanRaw effChanIgnored ∗ ownTraceChanRaw ctChanIgnored ∗ ownTraceChanRaw syscChanIgnored ∗ ownTraceChanRaw (memChanCred 0)) = erasedNoMem
    rw [← effIgnored_eq, ← ctIgnored_eq, ← syscIgnored_eq, ← memCred_eq, memCred_zero]
    exact congrArg (fun X => iprop(effIgnored ∗ ctIgnored ∗ X)) (BiEntails.to_eq sep_emp)
  have hMem : memBudgetAuth (Arm64.memAccessBytes tr) rem • memBudgetCred 0 ~~> memBudgetAuth (Arm64.memAccessBytes (tr ++ delta)) rem • memBudgetCred 0 := by
    unfold memBudgetAuth memBudgetCred; simp only [↓reduceIte]; exact Iris.View.auth_one_op_frag_update fun _ bf hrel => by cases bf <;> first | trivial | exact hrel
  rw [← hQ]; exact traceChan_step (optOut_update_ignored tr (tr ++ delta))
    (optOut_update_ignored (Arm64.ctTrace? tr) (Arm64.ctTrace? (tr ++ delta))) (optOut_update_ignored (Arm64.syscallTrace tr) (Arm64.syscallTrace (tr ++ delta))) hMem
private theorem traceChanStep_erasedNoMem {Extra : Nat → Iris.GFunctor} (delta : List Arm64.Effect) :
    TraceChanStep (Extra := Extra) delta erasedNoMem erasedNoMem :=
  (traceChanStep_iff _ _ _).mpr fun tr rem => (traceChan_step_erasedNoMem tr delta rem).trans (BIUpdate.mono (sep_mono (exists_intro_trans rem .rfl) .rfl))

/-- Lift any `.tot` `wpStepMode` step into `.div`, delivering `£ 1` to thread `tid`'s continuation. -/
private theorem wpStepMode_tot_to_div_lc {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    wpStepMode .tot prog Φ_exit tid E pc (fun t e p => if t == tid then iprop(lc1 -∗ W t e p) else W t e p) ⊢ wpStepMode .div prog Φ_exit tid E pc W := by
  rw [wpStepMode_eq, wpPreMode_eq, wpPreModeStop_eq, wpStepMode_eq, wpPreMode_eq, wpPreModeStop_eq]
  refine Entails.trans ?_ wpOneStepModeStop_tot_to_div_lc; rw [wpOneStepModeStop_eq, wpOneStepModeStop_eq]
  refine forall_intro fun ms => (forall_elim ms).trans (forall_intro fun tr => (forall_elim tr).trans (wand_intro ?_))
  have hwf : MtStateInterpStop (Extra := Extra) prog (termStop Φ_exit) ms tr ⊢ iprop(⌜MtStateWfU ms⌝ ∗ MtStateInterpStop prog (termStop Φ_exit) ms tr) :=
    (and_intro (by rw [mtStateInterpStop_eq]; exact sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))) .rfl).trans persistent_and_sep.mp
  refine (sep_mono .rfl hwf).trans ((sep_comm.mp.trans (sep_assoc.mp.trans (sep_mono .rfl sep_comm.mp))).trans
    (mtU_sep_pure_elim_l fun hwfMs => (wand_elim .rfl).trans (wand_intro ((wand_elim .rfl).trans
      (MtIris.fupd_mono (or_mono .rfl (sep_mono .rfl (forall_intro fun os => (forall_elim os).trans
        (forall_intro fun ms'_raw => (forall_elim ms'_raw).trans (wand_intro ?_))))))))))
  refine (sep_mono .rfl (persistent_sep_dup (P := iprop(⌜liveOsTid ms tid = some os ∧ MtStep prog ms.ms os ms'_raw⌝))).mp).trans
    ((sep_comm.mp.trans (sep_assoc.mp.trans (sep_mono .rfl sep_comm.mp))).trans (mtU_sep_pure_elim_l fun ⟨hlive, _⟩ => ?_))
  refine (wand_elim .rfl).trans (laterMode_mono (wand_mono .rfl (MtIris.fupd_mono (exists_mono fun ms' => ?_))))
  have hne : ms.nextTid ≠ tid := by
    obtain ⟨ts, hl, _⟩ := (liveOsTid_eq_some_iff ms tid os).mp hlive
    have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
    exact Nat.ne_of_gt (mtStateWfU_tid_bounds hwfMs hts).2
  refine sep_mono .rfl (sep_mono .rfl (sep_mono ?_ (sep_mono .rfl ?_)))
  · cases threadNextU ms' tid with
    | done => rw [threadContOf_done, threadContOf_done]; exact wand_intro sep_elim_left
    | runnable _ => rw [threadContOf_runnable, threadContOf_runnable]; simp
    | blocked _ _ => rw [threadContOf_blocked_tot]; exact pure_elim' False.elim
  · split
    · rw [threadContU_eq, threadContU_eq]; cases threadNextU ms' ms.nextTid with
      | done => rw [threadContOf_done, threadContOf_done]
      | runnable _ => rw [threadContOf_runnable, threadContOf_runnable]; simp [beq_eq_false_iff_ne.mpr hne]
      | blocked _ _ => rw [threadContOf_blocked_tot, threadContOf_blocked_tot]
    · exact .rfl
private def PureStepOk (inst : Instr) (pc pc' : BitVec 64) (rb rb' : MachineRegs) : Prop :=
  ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → let s' := execInstPure inst s
    s'.status = .Running ∧ s'.pc = pc' ∧ s'.mem = s.mem ∧ s'.os = s.os ∧
    s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.icache = s.icache ∧ MachineRegs.ofState s' = rb'
private theorem step_pure_reg {Extra : Nat → Iris.GFunctor} {m : WpMode}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {W : WpCarrier Extra}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16) (hnot_stxr : isExclStoreInstrU inst = false) (heval : PureStepOk inst pc pc' rb rb')
    (hnot_ldxr : isExclLoadInstrU inst = false := by decide)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstrU inst = true := by decide)
    (hnm : isMovprfxInstrU inst = false := by decide) :
    iprop(codeAt tid pc word ∗ regsOwnAt tid rb ∗ erasedNoMem ∗ (regsOwnAt tid rb' -∗ erasedNoMem -∗ W tid E pc')) ⊢ wpStepMode m Program.pureMem Φ_exit tid E pc W := by
  rw [regsOwnAt_eq, regsOwnAt_eq]; refine wpStepMode_pure_gen halign hdec hnot_svc hnot_stxr (hnot_ldxr := hnot_ldxr) (h_not_msr_fpcr := h_not_msr_fpcr) (hdet := hdet) (hnm := hnm) (hhw_upd := ⟨fun _ => by dsimp only [atTid]; split <;> rfl, fun _ => by dsimp only [atTid]; split <;> rfl, rfl, rfl⟩) fun ms ts hts hrun hpc _ hva _ hrel _ => ?_
  have hrb : machineRegsOfThread ts = rb := by
    have hregs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
    rw [projectTid_op, projectTid_atTid, projectTid_atTid] at hregs; rw [machineRegsOfThread_eq_toThreadSingle]; exact ((machineRelPropCore_iff_cpu_linux arm64LinuxCpuView _ _).mp hregs).1.1
  obtain ⟨hs_run, hs_pc, hs_mem, hs_os, hs_tp, hs_ef, hs_dit, hs_ic, hs_rb⟩ := heval (ms.toThreadSingle ts) hrun hpc (by rwa [← machineRegsOfThread_eq_toThreadSingle])
  refine ⟨hs_run, hs_pc, hs_mem, hs_mem ▸ hva, hs_os, fun _ _ ff _ _ hrf => ?_, fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr tpidrDiscardOnly_none,
    fun _ _ _ hdit => mtDitRel_applyThreadSingle hts hs_dit (mtDitRel_mono_right hdit), fun _ _ => traceChanStep_erasedNoMem _⟩
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_left (Iris.ORA.comm (x := ff) ▸ hrf)) ?_
    (by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, projectTid, ThreadCpuFrag.op_exclMon, fragRegs, fragRegsCore] using ((mtMachineRelProp_threadSingle_iff hts _).mp hrf).2.2.2.2.1)
    (by have hhw := ((mtMachineRelProp_threadSingle_iff hts _).mp hrf).2.2.2.2.2.1
        rw [projectTid_op, projectTid_atTid] at hhw; simpa [fragRegs, fragRegsCore] using hhw)
  have hts_s := ((mtMachineRelProp_threadSingle_iff hts _).mp hrf).2.1
  rw [projectTid_op, projectTid_atTid] at hts_s
  rw [MachineRelProp, machineRelPropCore_iff_cpu_linux] at hts_s ⊢
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hlin⟩ := hts_s; have hfr_none : (projectTid tid ff).regs = none := (exclOptRel_op_some_frame_none h1).1
  exact ⟨⟨by change ExclOptRel _ (some (Iris.Excl.excl ⟨rb'⟩) • (projectTid tid ff).regs); rw [hfr_none]; exact hs_rb,
      by simpa [arm64LinuxCpuView, fragRegs, fragRegsCore, hs_tp] using h2,
      by simpa [arm64LinuxCpuView, fragRegs, fragRegsCore, hs_mem] using h3,
      by simpa [arm64LinuxCpuView, fragRegs, fragRegsCore, hs_mem] using h4,
      by simpa [arm64LinuxCpuView, fragRegs, fragRegsCore, hs_ef] using h5,
      by simpa [arm64LinuxCpuView, fragRegs, fragRegsCore, hs_ic] using h6,
      by simpa [arm64LinuxCpuView, fragRegs, fragRegsCore, hs_mem, hs_ic] using h7⟩,
    by simpa [LinuxRelPropCore, arm64LinuxCpuView, fragRegs, fragRegsCore, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail,
      CpuState.fs, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending, hs_mem, hs_os] using hlin⟩
private theorem step_pure_frame {Extra : Nat → Iris.GFunctor} {m : WpMode}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16) (hnot_stxr : isExclStoreInstrU inst = false) (heval : PureStepOk inst pc pc' rb rb')
    (hcont : iprop(regsOwnAt tid rb' ∗ erasedNoMem ∗ F) ⊢ wpMode m Program.pureMem Φ_exit tid E pc')
    (hnot_ldxr : isExclLoadInstrU inst = false := by decide)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstrU inst = true := by decide)
    (hnm : isMovprfxInstrU inst = false := by decide) :
    iprop(codeAt tid pc word ∗ regsOwnAt tid rb ∗ erasedNoMem ∗ F) ⊢ wpMode m Program.pureMem Φ_exit tid E pc :=
  (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (wand_intro (wand_intro ((entails_of_eq (by ac_rfl)).trans hcont)))))).trans
    ((step_pure_reg halign hdec hnot_svc hnot_stxr heval (hnot_ldxr := hnot_ldxr) (h_not_msr_fpcr := h_not_msr_fpcr) (hdet := hdet) (hnm := hnm)).trans wpStepMode_to_wpMode)
private theorem step_pure_lc_frame {Extra : Nat → Iris.GFunctor}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16) (hnot_stxr : isExclStoreInstrU inst = false) (heval : PureStepOk inst pc pc' rb rb')
    (hcont : iprop(lc1 ∗ regsOwnAt tid rb' ∗ erasedNoMem ∗ F) ⊢ wpMode .div Program.pureMem Φ_exit tid E pc')
    (hnot_ldxr : isExclLoadInstrU inst = false := by decide)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstrU inst = true := by decide)
    (hnm : isMovprfxInstrU inst = false := by decide) :
    iprop(codeAt tid pc word ∗ regsOwnAt tid rb ∗ erasedNoMem ∗ F) ⊢ wpMode .div Program.pureMem Φ_exit tid E pc :=
  (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (wand_intro (wand_intro (by simp only [BEq.rfl, ↓reduceIte]; exact wand_intro ((entails_of_eq (by ac_rfl)).trans hcont))))))).trans
    ((step_pure_reg halign hdec hnot_svc hnot_stxr heval (hnot_ldxr := hnot_ldxr) (h_not_msr_fpcr := h_not_msr_fpcr) (hdet := hdet) (hnm := hnm)).trans (wpStepMode_tot_to_div_lc.trans wpStepMode_to_wpMode))

private theorem eval_movz_x0 (pc : BitVec 64) (imm : BitVec 16) (rb : MachineRegs) :
    PureStepOk (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0) pc (pc + 4#64) rb { rb with x0 := imm.zeroExtend 64 } := fun _ hrun hpc hrb => by
  subst hrb; exact ⟨by simp [execInstPure, execMoveWide, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun],
    by simp [execInstPure, execMoveWide, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc], rfl, rfl, rfl, rfl, rfl, rfl,
    by simp only [execInstPure, execMoveWide, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, MachineRegs.ofState, RegFile.read, RegFile.write, BitVec.zeroExtend, BitVec.shiftLeft_zero]; rfl⟩
private theorem eval_movz_x8 (pc : BitVec 64) (imm : BitVec 16) (rb : MachineRegs) :
    PureStepOk (.moveWide .W64 .MOVZ (.gpr 8#5) imm 0) pc (pc + 4#64) rb { rb with x8 := imm.zeroExtend 64 } := fun _ hrun hpc hrb => by
  subst hrb; exact ⟨by simp [execInstPure, execMoveWide, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun],
    by simp [execInstPure, execMoveWide, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc], rfl, rfl, rfl, rfl, rfl, rfl,
    by simp only [execInstPure, execMoveWide, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, MachineRegs.ofState, RegFile.read, RegFile.write, BitVec.zeroExtend, BitVec.shiftLeft_zero]; rfl⟩
private theorem eval_nop (pc : BitVec 64) (rb : MachineRegs) : PureStepOk .nop pc (pc + 4#64) rb rb := fun _ hrun hpc hrb => by
  subst hrb; exact ⟨by simp [execInstPure, CpuState.advancePC, hrun], by simp [execInstPure, CpuState.advancePC, hpc], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem eval_b_self (pc : BitVec 64) (rb : MachineRegs) : PureStepOk (.b 0#64) pc pc rb rb := fun _ hrun hpc hrb => by
  subst hrb; exact ⟨by simp [execInstPure, CpuState.setPC, hrun], by simp [execInstPure, CpuState.setPC, hpc], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem eval_cbz_x0_16 (pc : BitVec 64) (rb : MachineRegs) :
    PureStepOk (.cbz .W64 false (.gpr 0#5) 0x10#64) pc (if rb.x0 == 0#64 then pc + 0x10#64 else pc + 4#64) rb rb := fun s hrun hpc hrb => by
  subst hrb; have h031 : (0#5 == 31#5) = false := by decide
  by_cases hz : s.regs.read 0#5 = 0#64
  · rw [show ((MachineRegs.ofState s).x0 == 0#64) = true by simp [MachineRegs.ofState, hz]]
    simp only [execInstPure, CpuState.readReg, CpuState.readReg64, h031, hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hrun, by simp [CpuState.setPC, hpc], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hb0 : (s.regs.read 0#5 == 0#64) = false := beq_eq_false_iff_ne.mpr hz
    rw [show ((MachineRegs.ofState s).x0 == 0#64) = false by simp [MachineRegs.ofState, hb0]]
    simp only [execInstPure, CpuState.readReg, CpuState.readReg64, h031, hb0, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hrun, by simp [CpuState.advancePC, hpc], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_exit_group {Extra : Nat → Iris.GFunctor} {m : WpMode}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {W : WpCarrier Extra}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hpost : ∀ ms' tr' fs', Φ_exit ms' (.exited { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := [], stderr := [], fs := fs' }) tr') :
    iprop(codeAt (Extra := Extra) tid pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedNoMem ∗ exitIo tid) ⊢ wpStepMode m Program.pureMem Φ_exit tid E pc W :=
  (entails_of_eq (by dsimp only [codeAt, exitIo]; ac_rfl)).trans (wpStepMode_exit_group_gen rfl halign hnr fun _ ms ms' _ tr rem _ _ _ =>
    (traceChan_step_erasedNoMem tr _ rem).trans (BIUpdate.mono (mtU_sep_pure_intro_l (hpost ms' _ _) (sep_elim_left.trans (exists_intro_trans rem .rfl)))))

private theorem mkTinyInitState_hwMon (words : List (BitVec 32)) (regs0 : RegFile) :
    MtHwMonRel .conc (GhostMtState.ofSingle (mkTinyInitState words regs0)) (atTid mainTid (initFragOf words regs0)) :=
  ⟨⟨(mtExclMonAddrUnknownOnly_atTid_iff mainTid _).mpr trivial,
    fun _ _ _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
    fun _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
    fun _ ⟨_, hc⟩ => by dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc⟩,
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩

/-! ## Section 1: User-Extensible Custom Camera (`InConstG` + `singleExtra` + `ownInG_alloc`) -/

private abbrev MyUserUR := Iris.ExclAuth.ExclAuthUR (A := DiscreteVal Nat)
private def myAuth (n : Nat) : MyUserUR := Iris.ExclAuth.auth ⟨n⟩
private def myFrag (n : Nat) : MyUserUR := Iris.ExclAuth.frag ⟨n⟩

/-- Initial state for Test 1 (`MOVZ X0, #42; SVC #0` with `X8 = SYS_exit_group`). -/
public def customCameraInitState : Arm64.State :=
  mkTinyInitState [movzX0_42Word, svc0WordU] (RegFile.empty.write 8#5 SYS_EXIT_GROUP)

/-- Test 1: End-to-end `ProcessPartialRunsTo` over `MtGF (singleExtra MyUserUR)` exercising
    `InConstG`, `ownInG_alloc`, `ownInG_op`, `ownInG_update` (`bupd_wpMode`), and `ownInG_valid`. -/
public theorem custom_camera_auth_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle customCameraInitState) (fun out => out.exitCode = 42#64) oom := by
  let regs0 := RegFile.empty.write 8#5 SYS_EXIT_GROUP; let rb0 := MachineRegs.ofState customCameraInitState
  have ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon⟩ := mkTinyInitState_valid [movzX0_42Word, svc0WordU] (by decide) regs0
  refine mt_wp_adequacy_processPartialRunsTo (Extra := singleExtra MyUserUR) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := mkTinyInitState_hwMon _ _)
  rw [← wpMode_div]; refine Entails.trans ?_ (bupd_fupd (E := ⊤))
  refine sep_elim_right.trans ((unpack_init [movzX0_42Word, svc0WordU] regs0).trans ?_)
  rw [codeAt_cons _ _ _ _ (by decide)]
  have hAlloc := ownInG_alloc (Extra := singleExtra MyUserUR) (Iris.ExclAuth.valid (a := DiscreteVal.mk 0))
  refine (BIUpdate.mono (emp_sep.mpr.trans (sep_mono hAlloc .rfl))).trans
    (((BIUpdate.mono BIUpdate.frame_right).trans BIUpdate.trans).trans (BIUpdate.mono (sep_exists_right.mp.trans (exists_elim fun γ => ?_))))
  rw [ownInG_op]
  let tail : MtIPropFor (singleExtra MyUserUR) :=
    iprop(ownInG (Extra := singleExtra MyUserUR) γ (myAuth 0) ∗ ownInG (Extra := singleExtra MyUserUR) γ (myFrag 0) ∗
          codeAt mainTid (codeBase + 4#64) svc0WordU ∗ idleFrags mainTid ∗ exitIo mainTid)
  refine (entails_of_eq (by dsimp only [tail, myAuth, myFrag, codeAt]; ac_rfl)).trans
    (step_pure_frame (F := tail) (by decide) (by decide) (by simp) rfl (eval_movz_x0 codeBase 42#16 rb0) ?_)
  have hUpd : iprop(ownInG (Extra := singleExtra MyUserUR) γ (myAuth 0) ∗ ownInG (Extra := singleExtra MyUserUR) γ (myFrag 0)) ⊢ |==> ⌜(42 : Nat) = 42⌝ := by
    rw [← ownInG_op]; exact (ownInG_update γ (Iris.ExclAuth.update (a' := DiscreteVal.mk 42))).trans
      (BIUpdate.mono ((ownInG_valid γ _).trans (pure_mono fun hv => congrArg DiscreteVal.val (Iris.ExclAuth.agree hv))))
  let exitBody : MtIPropFor (singleExtra MyUserUR) :=
    iprop(codeAt mainTid (codeBase + 4#64) svc0WordU ∗ regsOwnAt mainTid { rb0 with x0 := BitVec.zeroExtend 64 42#16 } ∗ erasedNoMem ∗ exitIo mainTid)
  refine (entails_of_eq (Q := iprop((ownInG (Extra := singleExtra MyUserUR) γ (myAuth 0) ∗ ownInG (Extra := singleExtra MyUserUR) γ (myFrag 0)) ∗
      (exitBody ∗ idleFrags mainTid))) (by dsimp only [tail, exitBody]; ac_rfl)).trans
    (((sep_mono hUpd .rfl).trans BIUpdate.frame_right).trans ((BIUpdate.mono ?_).trans bupd_wpMode))
  exact sep_elim_right.trans ((entails_of_eq (Q := iprop(idleFrags mainTid ∗ exitBody)) (by ac_rfl)).trans
    (sep_elim_right.trans ((step_exit_group (by decide) (by dsimp only [rb0, customCameraInitState, mkTinyInitState, regs0, MachineRegs.ofState]; decide)
      (fun _ _ _ => ⟨by dsimp only; decide, trivial⟩)).trans wpStepMode_to_wpMode)))

/-! ## Section 2: Later Credits (`£ 1`) Eliminating Non-Timeless Higher-Order Invariants + `savedProp` -/

/-- Initial state for Test 2 (3× `NOP` + `SVC #0` with `X0 = 7`, `X8 = SYS_exit_group`). -/
public def laterCreditSavedPropInitState : Arm64.State :=
  mkTinyInitState [nopWord, nopWord, nopWord, svc0WordU] ((RegFile.empty.write 0#5 7#64).write 8#5 SYS_EXIT_GROUP)

/-- Test 2: Allocates `savedProp γ P_ho` for a non-timeless higher-order proposition containing
    `inv N_inner (▷ ⌜7#64 = 7#64⌝)` and `SVC #0` code, stores `∃ Q, savedProp γ Q ∗ □ Q` in
    `inv N_outer`, mints 3 `£ 1` credits across AArch64 steps, and opens both invariants via
    `wpStepMode_inv_lc`, `Iris.lc_fupd_elim_later`, and `inv_acc_lc`. -/
public theorem later_credit_savedProp_inv_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle laterCreditSavedPropInitState) (fun out => out.exitCode = 7#64) oom := by
  let ws := [nopWord, nopWord, nopWord, svc0WordU]; let regs0 := (RegFile.empty.write 0#5 7#64).write 8#5 SYS_EXIT_GROUP
  have ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon⟩ := mkTinyInitState_valid ws (by decide) regs0
  refine mt_wp_adequacy_processPartialRunsTo (Extra := DefaultExtra) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := mkTinyInitState_hwMon _ _)
  rw [← wpMode_div]; have hpc0 : laterCreditSavedPropInitState.pc = codeBase := rfl; rw [hpc0]
  let Φ : MtState → TermOutcome → List Arm64.Effect → Prop := fun ms term _ => match term with | .exited out => out.exitCode = 7#64 ∧ True | .oom _ => oom ms
  let N_outer := nsLeft nsRoot; let N_inner := nsRight nsRoot; let rb0 := MachineRegs.ofState laterCreditSavedPropInitState
  let I_inner : MtIPropFor DefaultExtra := iprop(▷ ⌜(7#64 : BitVec 64) = 7#64⌝)
  let codeSvc : MtIPropFor DefaultExtra := codeAt mainTid (codeBase + 12#64) svc0WordU
  let P_ho : MtIPropFor DefaultExtra := iprop(inv N_inner.mask I_inner ∗ codeSvc)
  refine sep_elim_right.trans (((unpack_init ws regs0).trans bupd_fupd).trans ((MtIris.fupd_mono ?_).trans MtIris.fupd_trans))
  rw [codeAt_cons _ _ _ _ (by decide), codeAt_cons _ _ _ _ (by decide), cb8, codeAt_cons _ _ _ _ (by decide), cb12]
  have hInvIn : (iprop(emp) : MtIPropFor DefaultExtra) ⊢ |={⊤,⊤}=> inv N_inner.mask I_inner := (pure_intro rfl).trans (later_intro.trans (later_intro.trans (inv_alloc_ns N_inner ⊤ I_inner)))
  refine (emp_sep.mpr.trans (sep_mono hInvIn .rfl)).trans ((MtIris.fupd_frame_r.trans (MtIris.fupd_mono ?_)).trans MtIris.fupd_trans)
  refine (emp_sep.mpr.trans (sep_mono ((savedProp_alloc P_ho).trans bupd_fupd) .rfl)).trans ((MtIris.fupd_frame_r.trans (MtIris.fupd_mono ?_)).trans MtIris.fupd_trans)
  refine sep_exists_right.mp.trans (exists_elim (PROP := MtIPropFor DefaultExtra) fun γ => ?_)
  let I_outer : MtIPropFor DefaultExtra := iprop(∃ Q : MtIPropFor DefaultExtra, savedProp γ Q ∗ □ Q)
  let c1 : MtIPropFor DefaultExtra := codeAt mainTid (codeBase + 4#64) nopWord; let c2 : MtIPropFor DefaultExtra := codeAt mainTid (codeBase + 8#64) nopWord
  let osBase : MtIPropFor DefaultExtra := iprop(savedProp γ P_ho ∗ idleFrags mainTid ∗ exitIo mainTid)
  have hOuter : iprop(savedProp γ P_ho ∗ P_ho) ⊢ I_outer :=
    (sep_mono .rfl ((sep_mono (inv_pers N_inner.mask I_inner) (codeAt_pers mainTid (codeBase + 12#64) svc0WordU)).trans intuitionistically_sep.mpr)).trans (exists_intro_trans P_ho .rfl)
  refine (sep_mono (pers_dup (savedProp_persistent γ P_ho)) .rfl).trans
    ((entails_of_eq (Q := iprop((savedProp γ P_ho ∗ P_ho) ∗ codeAt mainTid codeBase nopWord ∗ regsOwnAt mainTid rb0 ∗ erasedNoMem ∗ c1 ∗ c2 ∗ osBase))
      (by dsimp only [P_ho, codeSvc, codeAt, c1, c2, osBase]; ac_rfl)).trans
      ((sep_mono (hOuter.trans (later_intro.trans (inv_alloc_ns N_outer ⊤ I_outer))) .rfl).trans (MtIris.fupd_frame_r.trans (MtIris.fupd_mono ?_))))
  let osTail : MtIPropFor DefaultExtra := iprop(inv N_outer.mask I_outer ∗ osBase)
  refine (entails_of_eq (by dsimp only [osTail]; ac_rfl)).trans (step_pure_lc_frame (F := iprop(c1 ∗ c2 ∗ osTail)) (by decide) (by decide) (by simp) rfl (eval_nop codeBase rb0) ?_)
  refine (entails_of_eq (by dsimp only [c1]; ac_rfl)).trans (step_pure_lc_frame (F := iprop(lc1 ∗ c2 ∗ osTail)) (by decide) (by decide) (by simp) rfl (eval_nop (codeBase + 4#64) rb0) ?_)
  rw [cb8]; refine (entails_of_eq (by dsimp only [c2]; ac_rfl)).trans (step_pure_lc_frame (F := iprop(lc1 ∗ lc1 ∗ osTail)) (by decide) (by decide) (by simp) rfl (eval_nop (codeBase + 8#64) rb0) ?_)
  rw [cb12]; refine Entails.trans ?_ ((wpStepMode_inv_lc (N := N_outer.mask) (E := ⊤) (I := I_outer) N_outer.sub_top).trans wpStepMode_to_wpMode)
  let preOpen : MtIPropFor DefaultExtra := iprop(regsOwnAt mainTid rb0 ∗ erasedNoMem ∗ osBase ∗ lc1 ∗ lc1)
  refine (entails_of_eq (Q := iprop(inv N_outer.mask I_outer ∗ lc1 ∗ preOpen)) (by dsimp only [preOpen, osTail]; ac_rfl)).trans
    (sep_mono .rfl (sep_mono .rfl (wand_intro (Entails.trans ?_ fupd_wpOneStepMode))))
  let E1 : CoPset := ⊤ \ N_outer.mask
  refine sep_exists_left.mp.trans (exists_elim (PROP := MtIPropFor DefaultExtra) fun Q => ?_)
  have hExtract : iprop(savedProp γ Q ∗ □ Q ∗ savedProp γ P_ho ∗ lc1 ∗ lc1) ⊢ |={E1, E1}=> iprop(codeSvc ∗ I_outer) := by
    have hAgree : iprop(savedProp γ P_ho ∗ savedProp γ Q ∗ lc1) ⊢ |={E1, E1}=> iprop(Q -∗ P_ho) :=
      ((sep_assoc.mpr.trans (sep_mono (savedProp_agree γ P_ho Q) .rfl)).trans (sep_comm.mp.trans (wand_elim (wand_entails (Iris.lc_fupd_elim_later (E := E1)))))).trans (MtIris.fupd_mono and_elim_r)
    have hInner : iprop(inv N_inner.mask I_inner ∗ lc1) ⊢ |={E1, E1}=> iprop(emp) :=
      (inv_acc_lc N_inner.mask E1 (nsRight_sub_diff_nsLeft nsRoot) I_inner).trans ((MtIris.fupd_mono (sep_comm.mp.trans (wand_elim .rfl))).trans MtIris.fupd_trans)
    have hIOut : iprop(savedProp γ Q ∗ □ Q) ⊢ I_outer := exists_intro_trans Q .rfl
    refine (sep_mono (pers_dup (savedProp_persistent γ Q)) (sep_mono ((persistent_sep_dup (P := iprop(□ Q))).mp.trans (sep_mono .rfl intuitionistically_elim)) .rfl)).trans
      ((entails_of_eq (Q := iprop((savedProp γ P_ho ∗ savedProp γ Q ∗ lc1) ∗ (savedProp γ Q ∗ □ Q) ∗ Q ∗ lc1)) (by ac_rfl)).trans
        ((sep_mono hAgree (sep_mono hIOut .rfl)).trans (MtIris.fupd_frame_r.trans ((MtIris.fupd_mono ?_).trans MtIris.fupd_trans))))
    exact (entails_of_eq (Q := iprop(((Q -∗ P_ho) ∗ Q) ∗ I_outer ∗ lc1)) (by ac_rfl)).trans
      ((sep_mono (wand_elim .rfl) .rfl).trans ((entails_of_eq (Q := iprop((inv N_inner.mask I_inner ∗ lc1) ∗ (codeSvc ∗ I_outer))) (by dsimp only [P_ho]; ac_rfl)).trans
        ((sep_mono hInner .rfl).trans (MtIris.fupd_frame_r.trans (MtIris.fupd_mono emp_sep.mp)))))
  let exitCtx : MtIPropFor DefaultExtra := iprop(regsOwnAt mainTid rb0 ∗ erasedNoMem ∗ exitIo mainTid)
  refine (entails_of_eq (Q := iprop((savedProp γ Q ∗ □ Q ∗ savedProp γ P_ho ∗ lc1 ∗ lc1) ∗ (exitCtx ∗ idleFrags mainTid)))
    (by dsimp only [preOpen, osBase, exitCtx]; ac_rfl)).trans ((sep_mono hExtract .rfl).trans (MtIris.fupd_frame_r.trans (MtIris.fupd_mono ?_)))
  have hStepExit : iprop(codeSvc ∗ exitCtx) ⊢
      wpOneStepMode .div Program.pureMem Φ (wpMode .div Program.pureMem Φ) mainTid E1 (codeBase + 12#64) (threadContOf .div (wpMode .div Program.pureMem Φ) mainTid ⊤) := by
    have h1 := step_exit_group (Extra := DefaultExtra) (m := .div) (Φ_exit := Φ) (tid := mainTid) (E := E1) (pc := codeBase + 12#64) (rb := rb0) (W := wpMode .div Program.pureMem Φ) (by decide)
      (by dsimp only [rb0, laterCreditSavedPropInitState, mkTinyInitState, MachineRegs.ofState]; decide)
      (fun _ _ _ => ⟨by dsimp only [rb0, laterCreditSavedPropInitState, mkTinyInitState, MachineRegs.ofState]; decide, trivial⟩)
    rw [wpStepMode_eq, wpPreMode_eq, wpPreModeStop_eq, ← wpOneStepMode_eq] at h1
    refine h1.trans (wpOneStepMode_mono (fun _ _ _ => .rfl) fun tn => ?_)
    have hSub : E1 ⊆ (⊤ : CoPset) := fun _ _ => CoPset.mem_full
    cases tn with
    | done => rw [threadContOf_done, threadContOf_done]
    | runnable _ => rw [threadContOf_runnable, threadContOf_runnable]; exact wpMode_mask_mono hSub
    | blocked _ _ => rw [threadContOf_blocked_div, threadContOf_blocked_div]; exact wand_mono .rfl (wpMode_mask_mono hSub)
  exact (entails_of_eq (Q := iprop(idleFrags mainTid ∗ ((codeSvc ∗ exitCtx) ∗ I_outer))) (by ac_rfl)).trans
    (sep_elim_right.trans ((sep_mono hStepExit .rfl).trans (wpOneStepMode_frame_r.trans (wpOneStepMode_mono (fun _ _ _ => .rfl) fun _ => sep_comm.mp))))

/-! ## Section 3: Zero-Duplication `twp → wp`, Spawn Token (`singleThread` → `multiThreaded`), & Discards -/

/-- Initial state for Test 3a/3b (`MOVZ X0, #99; SVC #0` with `X8 = SYS_exit_group`). -/
public def twpLiftInitState : Arm64.State :=
  mkTinyInitState [movzX0_99Word, svc0WordU] (RegFile.empty.write 8#5 SYS_EXIT_GROUP)

private theorem twp_routine_99 :
    let Φ : TermOutcome → List Arm64.Effect → Prop := fun term _ => match term with | .exited out => out.exitCode = 99#64 ∧ True | .oom _ => False
    iprop(singleThread (Extra := DefaultExtra) .discard ∗
          ownMtFrag (atTid mainTid (initFragOf [movzX0_99Word, svc0WordU] (RegFile.empty.write 8#5 SYS_EXIT_GROUP))) ∗
          effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ⊢ |={⊤,⊤}=> twp (Extra := DefaultExtra) Program.pureMem Φ mainTid ⊤ codeBase := by
  intro Φ; rw [twp_eq, ← wpMode_tot]; refine Entails.trans ?_ (bupd_fupd (E := ⊤))
  let regs0 := RegFile.empty.write 8#5 SYS_EXIT_GROUP; let rb0 := MachineRegs.ofState twpLiftInitState
  refine sep_elim_right.trans ((unpack_init [movzX0_99Word, svc0WordU] regs0).trans (BIUpdate.mono ?_))
  rw [codeAt_cons _ _ _ _ (by decide)]
  let rest : MtIPropFor DefaultExtra := iprop(codeAt mainTid (codeBase + 4#64) svc0WordU ∗ idleFrags mainTid ∗ exitIo mainTid)
  refine (entails_of_eq (by dsimp only [rest, codeAt]; ac_rfl)).trans (step_pure_frame (F := rest) (by decide) (by decide) (by simp) rfl (eval_movz_x0 codeBase 99#16 rb0) ?_)
  exact (entails_of_eq (Q := iprop(idleFrags mainTid ∗ codeAt mainTid (codeBase + 4#64) svc0WordU ∗
      regsOwnAt mainTid { rb0 with x0 := BitVec.zeroExtend 64 99#16 } ∗ erasedNoMem ∗ exitIo mainTid)) (by dsimp only [rest]; ac_rfl)).trans
    (sep_elim_right.trans ((step_exit_group (by decide) (by dsimp only [rb0, twpLiftInitState, mkTinyInitState, MachineRegs.ofState]; decide)
      (fun _ _ _ => ⟨by dsimp only; decide, trivial⟩)).trans wpStepMode_to_wpMode))

/-- Test 3a (Total correctness): Closes `twp_routine_99` to trusted `ProcessRunsTo`. -/
public theorem twp_same_proof_totalRunsTo :
    ProcessRunsTo Program.pureMem (MtState.ofSingle twpLiftInitState) (fun out => out.exitCode = 99#64) (fun _ => False) := by
  have ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon⟩ := mkTinyInitState_valid [movzX0_99Word, svc0WordU] (by decide) (RegFile.empty.write 8#5 SYS_EXIT_GROUP)
  refine single_twp_processRunsTo_adequacy (Extra := DefaultExtra) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := mkTinyInitState_hwMon _ _)
  exact twp_routine_99.trans (MtIris.fupd_mono (by rw [twp_eq]; exact twpGen_mono (fun _ t _ h => by cases t with | exited _ => exact h | oom _ => exact h) _ _ _))

/-- Test 3b (Zero-duplication `twp → wp` + `singleThread_discard`): Reuses `twp_routine_99` via `twp_to_wp`. -/
public theorem twp_lifted_to_wp_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle twpLiftInitState) (fun out => out.exitCode = 99#64) oom := by
  have ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon⟩ := mkTinyInitState_valid [movzX0_99Word, svc0WordU] (by decide) (RegFile.empty.write 8#5 SYS_EXIT_GROUP)
  refine mt_wp_adequacy_processPartialRunsTo (Extra := DefaultExtra) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := mkTinyInitState_hwMon _ _)
  have hSt : iprop(singleThread (Extra := DefaultExtra) (.own 1) ∗ ownMtFrag (atTid mainTid (initFragOf [movzX0_99Word, svc0WordU] (RegFile.empty.write 8#5 SYS_EXIT_GROUP))) ∗
        effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ⊢ |={⊤,⊤}=> iprop(singleThread (Extra := DefaultExtra) .discard ∗
        ownMtFrag (atTid mainTid (initFragOf [movzX0_99Word, svc0WordU] (RegFile.empty.write 8#5 SYS_EXIT_GROUP))) ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) :=
    ((sep_mono (singleThread_discard 1) .rfl).trans BIUpdate.frame_right).trans bupd_fupd
  refine hSt.trans ((MtIris.fupd_mono (twp_routine_99.trans (MtIris.fupd_mono ?_))).trans MtIris.fupd_trans)
  exact twp_to_wp.trans (by rw [wp_eq]; exact wpGen_mono (fun _ t _ h => by cases t with | exited _ => exact h | oom _ => exact False.elim h) _ _ _)

/-- Initial state for Test 3c (`SYS_clone`; `CBZ X0, +16`; parent loads 42 & exits non-zero; child loops `B #0`). -/
public def spawnTokenInitState : Arm64.State :=
  mkTinyInitState [svc0WordU, cbzX0_16Word, movzX0_42Word, movzX8_94Word, svc0WordU, bSelfWord]
    (((RegFile.empty.write 0#5 CLONE_THREAD_REQUIRED).write 1#5 0x30000#64).write 8#5 SYS_CLONE)

/-- Test 3c (Spawn token `singleThread (.own 1)` → `multiThreaded` via `wpStepMode_clone_first` +
    child `wpMode_loeb` + `-EAGAIN`/`-ENOMEM` `wpMode_st_discard`): closes to `ProcessPartialRunsTo`. -/
public theorem spawn_token_clone_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle spawnTokenInitState) (fun out => out.exitCode ≠ 0#64) oom := by
  let ws := [svc0WordU, cbzX0_16Word, movzX0_42Word, movzX8_94Word, svc0WordU, bSelfWord]
  let regs0 := (((RegFile.empty.write 0#5 CLONE_THREAD_REQUIRED).write 1#5 0x30000#64).write 8#5 SYS_CLONE)
  have ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon⟩ := mkTinyInitState_valid ws (by decide) regs0
  refine mt_wp_adequacy_processPartialRunsTo (Extra := DefaultExtra) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := mkTinyInitState_hwMon _ _)
  rw [← wpMode_div]; have hpc0 : spawnTokenInitState.pc = codeBase := rfl; rw [hpc0]
  refine Entails.trans ?_ (bupd_fupd (E := ⊤))
  let Φ : MtState → TermOutcome → List Arm64.Effect → Prop := fun ms term _ => match term with | .exited out => out.exitCode ≠ 0#64 ∧ True | .oom _ => oom ms
  refine Entails.trans ?_ (BIUpdate.mono (wpMode_mono (Φ1 := Φ) (fun _ t _ h => by cases t with | exited _ => exact h | oom _ => exact h) mainTid ⊤ codeBase))
  let rb0 := MachineRegs.ofState spawnTokenInitState; let childRb : MachineRegs := { rb0 with x0 := 0#64, sp := if rb0.x1 == 0#64 then rb0.sp else rb0.x1 }
  have hChildLoop : ∀ (childTid : Tid),
      iprop(multiThreaded (Extra := DefaultExtra) ∗ codeAt childTid (codeBase + 20#64) bSelfWord ∗ regsOwnAt childTid childRb ∗ erasedNoMem) ⊢
      wpMode (Extra := DefaultExtra) .div Program.pureMem Φ childTid ⊤ (codeBase + 20#64) := by
    intro childTid
    let P : BitVec 64 → MtIPropFor DefaultExtra := fun pc => iprop(⌜pc = codeBase + 20#64⌝ ∗ multiThreaded ∗ codeAt childTid (codeBase + 20#64) bSelfWord ∗ regsOwnAt childTid childRb ∗ erasedNoMem)
    have hLoeb : ∀ pc, P pc ⊢ wpMode (Extra := DefaultExtra) .div Program.pureMem Φ childTid ⊤ pc := by
      refine wpMode_loeb (forall_intro fun pc => wand_intro ((sep_comm.mp.trans sep_assoc.mp).trans (mtU_sep_pure_elim_l fun hpc => ?_)))
      subst hpc; refine (sep_mono (sep_mono .rfl (sep_mono (pers_dup (codeAt_pers childTid (codeBase + 20#64) bSelfWord)) .rfl)) .rfl).trans ?_
      let loopF : MtIPropFor DefaultExtra := iprop(multiThreaded ∗ codeAt childTid (codeBase + 20#64) bSelfWord ∗ ▷ (∀ pc, P pc -∗ wpMode .div Program.pureMem Φ childTid ⊤ pc))
      refine (entails_of_eq (by dsimp only [loopF, P]; ac_rfl)).trans (step_pure_lc_frame (F := loopF) (by decide) (by decide) (by simp) rfl (eval_b_self (codeBase + 20#64) childRb) ?_)
      refine (entails_of_eq (Q := iprop((lc1 ∗ ▷ (∀ pc, P pc -∗ wpMode .div Program.pureMem Φ childTid ⊤ pc)) ∗ multiThreaded ∗ codeAt childTid (codeBase + 20#64) bSelfWord ∗ regsOwnAt childTid childRb ∗ erasedNoMem))
        (by dsimp only [loopF]; ac_rfl)).trans ?_
      exact (sep_mono (wand_elim (wand_entails (Iris.lc_fupd_elim_later (E := ⊤)))) .rfl).trans
        ((MtIris.fupd_frame_r.trans (MtIris.fupd_mono ((sep_mono (forall_elim (codeBase + 20#64)) (mtU_sep_pure_intro_l rfl .rfl)).trans (wand_elim .rfl)))).trans wpMode_fupd)
    exact (mtU_sep_pure_intro_l rfl .rfl).trans (hLoeb (codeBase + 20#64))
  have hParentTail : ∀ (x0Val : BitVec 64), (x0Val == 0#64) = false →
      iprop(codeAt (Extra := DefaultExtra) mainTid (codeBase + 4#64) cbzX0_16Word ∗ regsOwnAt mainTid { rb0 with x0 := x0Val } ∗ erasedNoMem ∗
            codeAt mainTid (codeBase + 8#64) movzX0_42Word ∗ codeAt mainTid (codeBase + 12#64) movzX8_94Word ∗ codeAt mainTid (codeBase + 16#64) svc0WordU ∗ exitIo mainTid) ⊢
      wpMode (Extra := DefaultExtra) .div Program.pureMem Φ mainTid ⊤ (codeBase + 4#64) := by
    intro x0Val hnz
    let pRest : MtIPropFor DefaultExtra := iprop(codeAt mainTid (codeBase + 8#64) movzX0_42Word ∗ codeAt mainTid (codeBase + 12#64) movzX8_94Word ∗ codeAt mainTid (codeBase + 16#64) svc0WordU ∗ exitIo mainTid)
    have hCbz := step_pure_frame (Extra := DefaultExtra) (m := .div) (Φ_exit := Φ) (tid := mainTid) (E := ⊤) (pc := codeBase + 4#64)
      (word := cbzX0_16Word) (F := pRest) (by decide) (by decide) (by simp) rfl (eval_cbz_x0_16 (codeBase + 4#64) { rb0 with x0 := x0Val })
    simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hCbz; rw [cb8] at hCbz
    refine hCbz ((entails_of_eq (by dsimp only [pRest]; ac_rfl)).trans
      (step_pure_frame (F := iprop(codeAt mainTid (codeBase + 12#64) movzX8_94Word ∗ codeAt mainTid (codeBase + 16#64) svc0WordU ∗ exitIo mainTid))
        (by decide) (by decide) (by simp) rfl (eval_movz_x0 (codeBase + 8#64) 42#16 { rb0 with x0 := x0Val }) ?_))
    rw [cb12]
    refine (entails_of_eq (by ac_rfl)).trans (step_pure_frame (F := iprop(codeAt mainTid (codeBase + 16#64) svc0WordU ∗ exitIo mainTid))
      (by decide) (by decide) (by simp) rfl (eval_movz_x8 (codeBase + 12#64) 94#16 { rb0 with x0 := 42#64 }) ?_)
    rw [cb16]; exact (entails_of_eq (by ac_rfl)).trans ((step_exit_group (by decide) rfl (fun _ _ _ => ⟨by show (42#64 &&& 0xff#64) ≠ 0#64; decide, trivial⟩)).trans wpStepMode_to_wpMode)
  refine (sep_mono .rfl (unpack_init ws regs0)).trans (bupd_frame_l.trans (BIUpdate.mono ?_))
  rw [codeAt_cons _ _ _ _ (by decide), codeAt_cons _ _ _ _ (by decide), cb8, codeAt_cons _ _ _ _ (by decide), cb12, codeAt_cons _ _ _ _ (by decide), cb16, codeAt_cons _ _ _ _ (by decide), cb20]
  refine (sep_mono .rfl (sep_mono (sep_mono .rfl (sep_mono (pers_dup (codeAt_pers mainTid (codeBase + 4#64) cbzX0_16Word)) .rfl))
    (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl erasedNoMem_dup))))).trans (Entails.trans ?_ wpStepMode_to_wpMode)
  have hClone := wpStepMode_clone_first (Extra := DefaultExtra) (m := .div) (prog := Program.pureMem) (Φ_exit := Φ)
    (tid := mainTid) (E := ⊤) (pc := codeBase) (rb := rb0) (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    (P_tc := erasedNoMem) (Q_tc := erasedNoMem) (W := wpMode .div Program.pureMem Φ)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ => traceChanStep_erasedNoMem _)
  have hChildTp : (if (rb0.x0 &&& CLONE_SETTLS) != 0#64 then rb0.x3 else 0#64) = 0#64 := by decide
  dsimp only at hClone; rw [hChildTp] at hClone
  let childCtx : MtIPropFor DefaultExtra := iprop(erasedNoMem ∗ codeAt mainTid (codeBase + 4#64) cbzX0_16Word ∗ codeAt mainTid (codeBase + 20#64) bSelfWord)
  let parentCtx : MtIPropFor DefaultExtra := iprop(codeAt mainTid (codeBase + 4#64) cbzX0_16Word ∗ codeAt mainTid (codeBase + 8#64) movzX0_42Word ∗ codeAt mainTid (codeBase + 12#64) movzX8_94Word ∗ codeAt mainTid (codeBase + 16#64) svc0WordU ∗ exitIo mainTid)
  refine (entails_of_eq (Q := iprop(codeAt mainTid codeBase svc0WordU ∗ regsOwnAt mainTid rb0 ∗ tpidrOwnAt mainTid .discard 0#64 ∗
      ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗ ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗ singleThread (.own 1) ∗ erasedNoMem ∗ childCtx ∗ parentCtx))
    (by dsimp only [idleFrags, childCtx, parentCtx, codeAt]; ac_rfl)).trans
    ((sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono ?_ ?_)))))))).trans hClone)
  · refine forall_intro fun childTid => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun _ => wand_intro ?_))
    dsimp only [childCtx, codeAt]
    rw [atTid_fragCodeAt_eq_tid mainTid childTid (codeBase + 4#64), atTid_fragCodeAt_eq_tid mainTid childTid (codeBase + 20#64)]
    let childKeep : MtIPropFor DefaultExtra := iprop(codeAt childTid (codeBase + 4#64) cbzX0_16Word ∗ regsOwnAt childTid childRb ∗ erasedNoMem ∗ (multiThreaded ∗ codeAt childTid (codeBase + 20#64) bSelfWord))
    let childDrop : MtIPropFor DefaultExtra := iprop(idleFrags childTid ∗ ownMtFrag (atTid childTid (fragSigPending 0#64)))
    refine (entails_of_eq (Q := iprop(childDrop ∗ childKeep)) (by dsimp only [childDrop, childKeep, idleFrags, codeAt, childRb]; ac_rfl)).trans (sep_elim_right.trans ?_)
    have hCbz := step_pure_frame (Extra := DefaultExtra) (m := .div) (Φ_exit := Φ) (tid := childTid) (E := ⊤) (pc := codeBase + 4#64)
      (word := cbzX0_16Word) (F := iprop(multiThreaded ∗ codeAt childTid (codeBase + 20#64) bSelfWord)) (by decide) (by decide) (by simp) rfl (eval_cbz_x0_16 (codeBase + 4#64) childRb)
    dsimp only [childRb] at hCbz; simp only [BEq.rfl, ↓reduceIte] at hCbz
    have h20' : codeBase + 4#64 + 0x10#64 = codeBase + 20#64 := by decide
    rw [h20'] at hCbz; exact hCbz ((entails_of_eq (by dsimp only [childRb]; ac_rfl)).trans (hChildLoop childTid))
  · apply wand_intro
    let resOr : MtIPropFor DefaultExtra :=
      iprop((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗ regsOwnAt mainTid { rb0 with x0 := BitVec.ofNat 64 retTid }) ∨
            (∃ err, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ singleThread (.own 1) ∗ regsOwnAt mainTid { rb0 with x0 := err }))
    refine (entails_of_eq (Q := iprop(idleFrags mainTid ∗ (resOr ∗ (erasedNoMem ∗ parentCtx)))) (by dsimp only [idleFrags, resOr]; ac_rfl)).trans
      (sep_elim_right.trans (sep_or_right.mp.trans (or_elim ?_ ?_)))
    · refine sep_exists_right.mp.trans (exists_elim fun retTid =>
        (entails_of_eq (Q := iprop(⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ (multiThreaded ∗ (regsOwnAt mainTid { rb0 with x0 := BitVec.ofNat 64 retTid } ∗ erasedNoMem ∗ parentCtx))))
          (by ac_rfl)).trans (mtU_sep_pure_elim_l fun ⟨hlo, hhi⟩ => ?_))
      have hnz : (BitVec.ofNat 64 retTid == 0#64) = false := by
        refine beq_eq_false_iff_ne.mpr fun h => ?_
        have hnat := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hnat
        dsimp only [Arm64.Process.Tid] at hlo hhi
        unfold Arm64.Process.PID_MAX_LIMIT at hhi
        rw [Nat.mod_eq_of_lt (by omega)] at hnat
        omega
      exact sep_elim_right.trans ((entails_of_eq (by dsimp only [parentCtx]; ac_rfl)).trans (hParentTail (BitVec.ofNat 64 retTid) hnz))
    · refine sep_exists_right.mp.trans (exists_elim fun err =>
        (entails_of_eq (Q := iprop(⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ (singleThread (.own 1) ∗ (regsOwnAt mainTid { rb0 with x0 := err } ∗ erasedNoMem ∗ parentCtx))))
          (by ac_rfl)).trans (mtU_sep_pure_elim_l fun herr => ?_))
      have hnz : (err == 0#64) = false := by rcases herr with rfl | rfl <;> decide
      exact (sep_mono .rfl (wand_intro (sep_elim_left.trans ((entails_of_eq (by dsimp only [parentCtx]; ac_rfl)).trans (hParentTail err hnz))))).trans (wpMode_st_discard (q := 1))

end ProofLib.Arm64.Testing.Concurrency
