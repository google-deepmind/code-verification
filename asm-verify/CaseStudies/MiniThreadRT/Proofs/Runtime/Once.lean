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

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.SpscRing
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.Concurrent.Lib.Ipm
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified Blocking Lazy `OnceCell` Runtime (`CaseStudies.MiniThreadRT.Proofs.Runtime.Once`)

Placement-generic (`pc : BitVec 64` with `pc.toNat % 4 = 0`, `{Extra : Nat → Iris.GFunctor}`)
`MtWpUnified` (`wpStop Program.pureMem`) specifications for `mt_once_init` and `mt_once_call`
in `CaseStudies/MiniThreadRT/Implementation/mt/mt.c`:

- **Zero-Ghost-State Fractional Invariant (`CompiledOnceInv N o Pre Post`)**:
  - State `0#32`: `ptsTo32 o (.own 1) 0#32 ∗ Pre` (uninitialized).
  - State `1#32`: `ptsTo32 o (.own (1/2)) 1#32` (initializing; the unique winner retains the
    complementary `ptsTo32 o (.own (1/2)) 1#32` across `blr x1`, ruling out states `0` and `2`
    via `ptsTo32_exclusive` and recombining to `.own 1` at `stlr #2`).
  - State `2#32`: `ptsTo32 o (.own 1) 2#32 ∗ Post` (initialized, `[Persistent Post]`).
- Works for completely arbitrary `{Extra : Nat → Iris.GFunctor}`, arbitrary (possibly
  non-timeless) `Pre`, and arbitrary (possibly non-timeless) persistent `Post`, requiring zero
  pre-supplied later credits `£ 1`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Runtime

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open AtomSep (MachineRegs DiscreteVal MachineFrag fragPtsTo fragPtsToCore
  fragPtsToUninit fragRegs arm64LinuxCpuView MachineRelProp)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI Iris.ORA

/-! ## 1. Compiled Machine Words & `MtAtoms` Consistency Checks -/

@[expose] public def mtOnceInitWords : List (BitVec 32) :=
  [ 0xb900001f#32, 0xd65f03c0#32 ]

@[expose] public def mtOnceCallWords : List (BitVec 32) :=
  [ 0xa9bf4ffe#32, 0x88dffc08#32, 0x7100091f#32, 0x540001e0#32,
    0x2a1f03e8#32, 0x52800029#32, 0xaa0003f3#32, 0x88e8fc09#32,
    0x7100011f#32, 0x54000161#32, 0xd63f0020#32, 0x52800048#32,
    0xaa1303e0#32, 0x52801021#32, 0x889ffe68#32, 0x12b00002#32,
    0x52800c48#32, 0xd4000001#32, 0xa8c14ffe#32, 0xd65f03c0#32,
    0x88dffe68#32, 0x7100091f#32, 0x54ffff80#32, 0xaa1303e0#32,
    0x52801001#32, 0x52800022#32, 0xaa1f03e3#32, 0x52800c48#32,
    0xd4000001#32, 0x17fffff7#32 ]

section AtomConsistency
open CaseStudies.MiniThreadRT.Mt

private theorem mt_once_initAtom_eq :
    wordsToBytes mtOnceInitWords = mt_once_initAtom.bytes ∧ mt_once_initAtom.relocs = [] := by
  decide

private theorem mt_once_callAtom_eq :
    wordsToBytes mtOnceCallWords = mt_once_callAtom.bytes ∧ mt_once_callAtom.relocs = [] := by
  decide

end AtomConsistency

/-! ## 2. Fractional `CompiledOnceInv` (Zero Ghost State) -/

private abbrev halfFrac : DFrac := DFrac.own (Iris.Qp.half 1)

private def onceBody {Extra : Nat → Iris.GFunctor} (o : BitVec 64)
    (Pre Post : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(
    (ptsTo32 o (.own 1) 0#32 ∗ Pre) ∨
    ptsTo32 o halfFrac 1#32 ∨
    (ptsTo32 o (.own 1) 2#32 ∗ Post)
  )

/-- Persistent 3-state blocking `OnceCell` invariant using fractional `ptsTo32` (zero ghost state). -/
public def CompiledOnceInv {Extra : Nat → Iris.GFunctor} (N : AtomSep.MtIris.Namespace) (o : BitVec 64)
    (Pre Post : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜o.toNat % 4 = 0 ∧ o.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗ inv N.mask (onceBody o Pre Post))

public instance instPersistentCompiledOnceInv {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (o : BitVec 64) (Pre Post : MtIPropFor Extra) :
    Persistent (CompiledOnceInv (Extra := Extra) N o Pre Post) := by
  unfold CompiledOnceInv; infer_instance

/-- Allocate `CompiledOnceInv N o Pre Post` from an initialized `0#32` cell and `Pre`. -/
public theorem compiledOnce_alloc {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {o : BitVec 64} (Pre Post : MtIPropFor Extra) [Persistent Post]
    (ho_align : o.toNat % 4 = 0) (ho_va : o.toNat + 4 ≤ USER_VA_LIMIT) :
    iprop(ptsTo32 (Extra := Extra) o (.own 1) 0#32 ∗ Pre) ⊢
      iprop(|={E}=> CompiledOnceInv N o Pre Post) := by
  have h1 : Iris.BI.Entails iprop(ptsTo32 (Extra := Extra) o (.own 1) 0#32 ∗ Pre) (onceBody o Pre Post) :=
    BI.or_intro_l
  have h2 : Iris.BI.Entails (onceBody (Extra := Extra) o Pre Post)
      iprop(|={E}=> inv N.mask (onceBody o Pre Post)) :=
    BI.later_intro.trans (inv_alloc_ns N E (onceBody o Pre Post))
  have h3 : Iris.BI.Entails (inv N.mask (onceBody (Extra := Extra) o Pre Post)) (CompiledOnceInv N o Pre Post) := by
    unfold CompiledOnceInv
    exact mtU_sep_pure_intro_l ⟨ho_align, ho_va⟩ .rfl
  exact h1.trans (h2.trans (Iris.fupd_mono h3))

private theorem ptsTo32_split_half {Extra : Nat → Iris.GFunctor} (o : BitVec 64) (v : BitVec 32) :
    ptsTo32 (Extra := Extra) o (.own 1) v ⊢ iprop(ptsTo32 o halfFrac v ∗ ptsTo32 o halfFrac v) := by
  have h := ptsTo32_split (Extra := Extra) o halfFrac halfFrac v
  rwa [dfrac_half_op_half] at h

private theorem ptsTo32_combine_half {Extra : Nat → Iris.GFunctor} (o : BitVec 64) (v : BitVec 32) :
    iprop(ptsTo32 (Extra := Extra) o halfFrac v ∗ ptsTo32 o halfFrac v) ⊢ ptsTo32 o (.own 1) v := by
  have h := ptsTo32_combine (Extra := Extra) o halfFrac halfFrac v
  rwa [dfrac_half_op_half] at h

private theorem onceBody_open_half {Extra : Nat → Iris.GFunctor} (o : BitVec 64)
    (Pre Post : MtIPropFor Extra) :
    onceBody o Pre Post ⊢
      iprop(∃ v : BitVec 32, ptsTo32 o halfFrac v ∗ (ptsTo32 o halfFrac v -∗ onceBody o Pre Post)) := by
  unfold onceBody
  refine BI.or_elim ?_ (BI.or_elim ?_ ?_)
  · refine (BI.sep_mono (ptsTo32_split_half o 0#32) .rfl).trans ?_
    mt_start as ⟨⟨hH1, hH2⟩, hPre⟩
    mt_exists 0#32
    mt_splitl [hH1]
    · mt_exact hH1
    · mt_intro hBack
      mt_apply BI.or_intro_l
      mt_splitr [hPre]
      · mt_apply (ptsTo32_combine_half o 0#32); mt_frame
      · mt_exact hPre
  · mt_start as h1
    mt_exists 1#32
    mt_splitl [h1]
    · mt_exact h1
    · mt_intro hBack
      mt_apply BI.or_intro_r; mt_apply BI.or_intro_l; mt_exact hBack
  · refine (BI.sep_mono (ptsTo32_split_half o 2#32) .rfl).trans ?_
    mt_start as ⟨⟨hH1, hH2⟩, hPost⟩
    mt_exists 2#32
    mt_splitl [hH1]
    · mt_exact hH1
    · mt_intro hBack
      mt_apply BI.or_intro_r; mt_apply BI.or_intro_r
      mt_splitr [hPost]
      · mt_apply (ptsTo32_combine_half o 2#32); mt_frame
      · mt_exact hPost

/-! ## 3. Local Helpers & Single-Step Rules (`CASAL` fail, `STP`, `LDP`) -/

private theorem uPred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by
  rw [h]

private theorem persist_pure {Extra : Nat → Iris.GFunctor} {A R Q : MtIPropFor Extra} {φ : Prop}
    (hφ : A ⊢ ⌜φ⌝) (hcont : φ → iprop(A ∗ R) ⊢ Q) : iprop(A ∗ R) ⊢ Q :=
  (BI.and_intro (BI.sep_elim_left.trans hφ) .rfl).trans (pure_elim_left hcont)

private theorem mod4_add_mul4 {pc : BitVec 64} (h : pc.toNat % 4 = 0) (i : Nat) :
    (pc + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 :=
  mod4_add h (by simp [BitVec.toNat_ofNat])

private theorem allPerm_of_forall {V : Type} (m : AsmCore.Mem V) (p : Option Perm → Bool) :
    ∀ (n : Nat) (addr : BitVec 64),
      (∀ i < n, p (m.perm (addr + BitVec.ofNat 64 i)) = true) →
      m.allPerm p addr n = true
  | 0, _, _ => rfl
  | n + 1, addr, h => by
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of_forall m p n (addr + 1#64) fun i hi => ?_⟩
    have ha : addr + 1#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ha]; exact h (i + 1) (by omega)

private theorem allPerm_split {V : Type} (m : AsmCore.Mem V) (p : Option Perm → Bool) :
    ∀ (a b : Nat) (addr : BitVec 64),
      m.allPerm p addr (a + b) = (m.allPerm p addr a && m.allPerm p (addr + BitVec.ofNat 64 a) b)
  | 0, b, addr => by simp [AsmCore.Mem.allPerm]
  | a + 1, b, addr => by
    have hadd : addr + 1#64 + BitVec.ofNat 64 a = addr + BitVec.ofNat 64 (a + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [Nat.succ_add, AsmCore.Mem.allPerm, AsmCore.Mem.allPerm,
      allPerm_split m p a b (addr + 1#64), hadd, Bool.and_assoc]

private theorem allMetaReadable_split {V : Type} [VmMeta V] (m : AsmCore.Mem V) :
    ∀ (a b : Nat) (addr : BitVec 64),
      m.allMetaReadable addr (a + b) =
        (m.allMetaReadable addr a && m.allMetaReadable (addr + BitVec.ofNat 64 a) b)
  | 0, b, addr => by simp [AsmCore.Mem.allMetaReadable]
  | a + 1, b, addr => by
    have hadd : addr + 1#64 + BitVec.ofNat 64 a = addr + BitVec.ofNat 64 (a + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [Nat.succ_add, AsmCore.Mem.allMetaReadable, AsmCore.Mem.allMetaReadable,
      allMetaReadable_split m a b (addr + 1#64), hadd, Bool.and_assoc]

private theorem read64_of_read8_leBytes64 {m : Memory} {addr v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'(by simp [leBytes64]; omega)) :
    m.read64 addr = v := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  by_cases c1 : i < 16
  · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases c2 : i < 24
  · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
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

private theorem bupd_step_traceChan {Extra : Nat → Iris.GFunctor} {P R Q : MtIPropFor Extra}
    (tr delta : List Arm64.Effect)
    (hsplit : P ⊢ iprop(((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗ R))
    (hcont : ∀ rem' : Nat,
      iprop(ownTraceChanAuth (tr ++ delta) rem' ∗ erasedTrace ∗ R) ⊢ |==> Q) :
    P ⊢ |==> Q := by
  refine hsplit.trans ?_
  refine (BI.sep_mono_left (BI.sep_exists_right.mp)).trans ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun rem => ?_)
  refine (BI.sep_mono_left (traceChan_erased_bupd tr delta rem)).trans ?_
  refine bupd_frame_right.trans ((bupd_mono ?_).trans bupd_trans)
  refine (BI.sep_mono_left BI.sep_exists_right.mp).trans ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun rem' => ?_)
  exact BI.sep_assoc.mp.trans (hcont rem')

/-- Common `applyThreadSingle` step finisher for single-step `.tot` rules. -/
private theorem once_finish_step {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {ms : GhostMtState} {tid os : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool} {tr : List Arm64.Effect} {pc' : BitVec 64}
    {A B Frame Drop : MtIPropFor Extra}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running) (haw : ts.futexWait = none)
    (hrun' : s'.status = .Running) (hpc' : s'.pc = pc')
    (hupd : A ⊢ |==> iprop(ownMtStateAuth (Extra := Extra) (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                           ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗ B)) :
    iprop(A ∗ ((∃ rem, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ Frame ∗ Drop) ⊢
      |==> iprop(∃ ms' : GhostMtState,
                 ⌜ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers ∧
                  GhostMtStepRel ms ms' tid⌝ ∗
                 MtStateInterpStop prog stop ms'
                   (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) ∗
                 (⌜threadNextU ms' tid = .runnable pc'⌝ ∗ (B ∗ Frame)) ∗
                 wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                 (if ms'.nextTid > ms.nextTid
                  then threadContU .tot W ms' ms.nextTid ⊤
                  else iprop(emp))) := by
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hms_eq : ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers :=
    ms_applyThreadSingle_of_lthreads hl
  have htn : threadNextU ms' tid = .runnable pc' := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnt : ms'.nextTid = ms.nextTid := rfl
  refine (BI.sep_mono hupd .rfl).trans (bupd_frame_right.trans ((bupd_mono ?_).trans bupd_trans))
  refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers))
    (R := iprop(ownMtStateAuth ms' ∗ ownExclMonAuth ms' ∗ B ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ Frame ∗ Drop))
    (entails_of_eq (by ac_rfl)) fun rem' => ?_
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  rw [htn, hnt]; simp only [Nat.lt_irrefl, ↓reduceIte]
  refine mtU_sep_pure_intro_l ⟨hms_eq, ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra) (prog := prog)
    (stop := stop) (newMon := newMon) (invOthers := invOthers)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers))
    (rem' := rem') hwf hge hts hrun haw hrun'
  refine (entails_of_eq (Q := iprop(
    (ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
     ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem' ∗
     blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms') ∗
    (B ∗ Frame) ∗ (erasedTrace ∗ Drop))) (by ac_rfl)).trans ?_
  refine (BI.sep_mono hsi BI.sep_elim_left).trans (BI.sep_mono .rfl ?_)
  refine (BI.emp_sep.mpr.trans (BI.sep_mono BI.true_intro .rfl)).trans ?_
  refine BI.sep_emp.mpr.trans (BI.sep_mono .rfl ?_)
  exact BI.sep_emp.mpr.trans (BI.sep_mono wokenRegsPoolU_applyThreadSingle .rfl)

/-- Any fractional `DFrac.own q` ownership of a 32-bit word implies `canWrite ea 4 = true`. -/
private theorem ptsTo32_canWrite_own_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {q : Iris.Qp} {v : BitVec 32}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own q) (leBytes32 v)))) :
    ms.shared.mem.canWrite addr 4 = true := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hdata := hs.2.2.1
  unfold AsmCore.Mem.canWrite
  refine allPerm_of_forall ms.shared.mem (fun p => p.w && !p.x) 4 addr fun i hi => ?_
  have hlen : (leBytes32 v).length ≤ 2 ^ 64 := by simp []
  have hsub : (addr + BitVec.ofNat 64 i - addr).toNat = i := by
    have : addr + BitVec.ofNat 64 i - addr = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcell : (fragPtsTo addr (.own q) (leBytes32 v)).dataMem (addr + BitVec.ofNat 64 i) =
      some (.inr (.own q, Iris.toAgree (DiscreteVal.mk ((leBytes32 v)[i]'(by simp []; omega))))) := by
    simp only [fragPtsTo, hsub, leBytes32_length, hi, ↓reduceDIte]
    rfl
  obtain ⟨_, _, _, _, _, hperm⟩ := hdata (addr + BitVec.ofNat 64 i) _ hcell
  change ms.shared.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rw at hperm
  change ((ms.shared.mem.perm (addr + BitVec.ofNat 64 i)).w &&
    !(ms.shared.mem.perm (addr + BitVec.ofNat 64 i)).x) = true
  rw [hperm]; rfl

private theorem ownMtStateAuth_ptsTo32_canWrite_own {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {q : Iris.Qp} {v : BitVec 32}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr (.own q) v) ⊢
      ⌜ms.shared.mem.canWrite addr 4 = true⌝ := by
  rw [ptsTo32_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans
    (BI.pure_mono fun h => ptsTo32_canWrite_own_of_mtRel hts h.2.2)

private theorem mtHwMonRel_conc_regs_applyThreadSingle_once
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

/-- Failed 32-bit LSE `CAS`/`CASAL` under ANY fractional `DFrac.own q` (no memory write). -/
private theorem wpOneStep_cas32_fail {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {q : Iris.Qp} {acq rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.cas .W32 acq rel rs rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) (hea_align : ea.toNat % 4 = 0)
    (hne : old ≠ (rb.readReg64 rs).truncate 32) :
    iprop(mtCpuLse ∗ codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own q) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rs (old.zeroExtend 64)) ∗
          exclMonAt tid none ∗ ptsTo32 ea (.own q) old)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl hrun hpc haw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ mtCpuLse) ∗
    codeWord pc word ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own q) old ∗ exclMonAt tid r ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (ownMtStateAuth_cpuLse ms) fun hlse => ?_
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ codeWord pc word) ∗
    mtCpuLse ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own q) old ∗ exclMonAt tid r ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hcode => ?_
  refine persist_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.cas .W32 acq rel rs rn rt) :=
    fetchState_of_mtRel hts hpc halign hdec hcode.2.2
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗
    mtCpuLse ∗ codeWord pc word ∗ ptsTo32 ea (.own q) old ∗ exclMonAt tid r ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (ownMtStateAuth_regs_eq hts) fun hrb => ?_
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ ptsTo32 ea (.own q) old) ∗
    mtCpuLse ∗ codeWord pc word ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (ownMtStateAuth_ptsTo32_read hts) fun hpt => ?_
  refine persist_pure (ownMtStateAuth_ptsTo32_canWrite_own hts) fun hcw => ?_
  have hsp : checkRegSPAligned (ms.toThreadSingle ts) rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : (ms.toThreadSingle ts).readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrs : (ms.toThreadSingle ts).readReg64 rs = rb.readReg64 rs := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hal : MemWidth.isAligned .W32 ea = true := isAligned_w32_of_mod4 hea_align
  have hcmp : (old.zeroExtend 64 == ((rb.readReg64 rs).truncate 32).zeroExtend 64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, zeroExtend_32_64_eq_iff]; exact hne
  let s := ms.toThreadSingle ts
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hcode.1 (by decide) (by decide) hpt.1
  let s' := execInstPure (.cas .W32 acq rel rs rn rt) s
  have hs' : s' = ((s.clearExclMon).writeReg .W32 rs (old.zeroExtend 64)).advancePC := by
    simp [s', s, execInstPure, show s.cpu.lse = true from hlse, hsp, hbase, huntag, hal, MemWidth.bytes,
      show s.mem = ms.shared.mem from rfl, hpt.1, hcw, Mem.readSized, hpt.2.1, hrs, hcmp]
  have hrun' : s'.status = .Running := by rw [hs']; cases rs <;> exact hrun
  have hpc' : s'.pc = pc + 4#64 := by rw [hs']; cases rs <;> exact congrArg (· + 4#64) hpc
  have hmem' : s'.mem = ms.shared.mem := by rw [hs']; cases rs <;> rfl
  have htp' : s'.tpidrEl0 = ts.tpidrEl0 := by rw [hs']; cases rs <;> rfl
  have hdit' : s'.dit = ts.dit := by rw [hs']; cases rs <;> rfl
  have hos' : s'.os = s.os := by rw [hs']; cases rs <;> rfl
  have hef' : s'.exclFails.length ≤ ts.exclFails.length := by rw [hs']; cases rs <;> exact Nat.le_refl _
  have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs (old.zeroExtend 64) := by
    rw [hs', show MachineRegs.ofState (((s.clearExclMon).writeReg .W32 rs (old.zeroExtend 64)).advancePC) =
      MachineRegs.ofState ((s.clearExclMon).writeReg .W32 rs (old.zeroExtend 64)) from rfl,
      MachineRegs.ofState_writeReg, show MachineRegs.ofState s.clearExclMon = MachineRegs.ofState s from rfl, hrb]
  have hex_det : (Arm64.execInst (.cas .W32 acq rel rs rn rt) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  have hstep : MtStep prog ms.ms os (execThreadPure ms.ms os ts (.cas .W32 acq rel rs rn rt)) :=
    MtStep.exec hge hos_ms hrun haw hfetch (by intro h; cases h) hex_det
  refine mtU_sep_pure_intro_l ⟨_, hstep⟩
    (BI.forall_intro fun ms'_raw => BI.wand_intro (BI.sep_symm.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  have hms' : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true :=
    mtStep_exec_inv hos_ms haw hfetch (by intro h; cases h) hmt hmov
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hcode.2.1 hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
  subst hms'
  have hupd_regs := mtStateAuth_update_regs_apply (Extra := Extra) (newMon := s'.exclMon)
    (invOthers := true) (rb := rb) hts hcode.1 hcode.2.1 hrb' hmem' htp' hdit' hos' hef'
    (hicache := fun _ => by rw [hs']; cases rs <;> exact Nat.le_refl _)
    (hfpcr := by rw [hs']; cases rs <;> rfl)
    (hmov := fun h => by rw [hs']; cases rs <;> exact h)
    (hzva := by rw [hs']; cases rs <;> rfl)
    (hcache := by rw [hs']; cases rs <;> rfl)
    (hcpu := by rw [hs']; cases rs <;> rfl)
  have hupd_mon := exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
    (s' := s') (newMon := s'.exclMon) (r := r)
  have hupd : iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
      (ownExclMonAuth ms ∗ exclMonAt tid r)) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' s'.exclMon true) ∗
        ownExclMonAuth (ms.applyThreadSingle tid ts s' s'.exclMon true) ∗
        (regsOwnAt tid (rb.writeReg .W32 rs (old.zeroExtend 64)) ∗ exclMonAt tid none)) := by
    refine (BI.sep_mono hupd_regs hupd_mon).trans ?_
    refine bupd_frame_right.trans ((bupd_mono (bupd_frame_left.trans (bupd_mono ?_))).trans bupd_trans)
    exact entails_of_eq (by ac_rfl)
  refine (entails_of_eq (Q := iprop(
    ((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗ (ownExclMonAuth ms ∗ exclMonAt tid r)) ∗
    ((∃ rem, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
    ptsTo32 ea (.own q) old ∗ (mtCpuLse ∗ codeWord pc word))) (by ac_rfl)).trans ?_
  refine (once_finish_step (prog := prog) (stop := stop) (W := W) (invOthers := true)
    (Frame := ptsTo32 ea (.own q) old) (Drop := iprop(mtCpuLse ∗ codeWord pc word))
    hwf hge hl hrun haw hrun' hpc' hupd).trans (bupd_mono (BI.exists_mono fun _ => ?_))
  exact entails_of_eq (by ac_rfl)

private theorem bv64_and15_eq_zero {sp : BitVec 64} (h : sp.toNat % 16 = 0) :
    (sp &&& 0b1111#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0b1111#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

private theorem execInstPure_stp64_pre_sp (s : Arm64.State) (sp x30 x19 : BitVec 64)
    (hva : AtomSep.UserVaMapped s.mem)
    (hsp : s.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx30 : s.readReg64 .x30 = x30) (hx19 : s.readReg64 .x19 = x19)
    (hcw_lo : s.mem.canWrite (sp - 16#64) 8 = true)
    (hcw_hi : s.mem.canWrite (sp - 16#64 + 8#64) 8 = true) :
    execInstPure (.stp .W64 .x30 .x19 (.PreIndex .sp (-16#64))) s =
      ((s.storeMem (s.mem.writeBytes (sp - 16#64) (leBytes64 x30 ++ leBytes64 x19))).writeReg64
        .sp (sp - 16#64)).advancePC := by
  have hsp_chk : checkRegSPAligned s .sp = true := by
    simp only [checkRegSPAligned, CpuState.spAligned, hsp, beq_iff_eq]
    exact bv64_and15_eq_zero hsp16
  have hsrsp : s.readReg64 .sp = sp := by simp [CpuState.readReg64, hsp]
  have hsub : sp + (-16#64) = sp - 16#64 := by bv_omega
  have huntag_lo : s.untagDataAddr (sp - 16#64) = sp - 16#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw_lo
  have huntag_hi : s.untagDataAddr (sp - 16#64 + 8#64) = sp - 16#64 + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw_hi
  have hmem_write :
      (s.mem.write64 (sp - 16#64) x30).write64 (sp - 16#64 + 8#64) x19 =
        s.mem.writeBytes (sp - 16#64) (leBytes64 x30 ++ leBytes64 x19) := by
    rw [AtomSep.write64_eq_writeBytes_core, AtomSep.write64_eq_writeBytes_core]
    have h8 : (leBytes64 x30).length = 8 := by simp [leBytes64]
    simpa [h8] using AtomSep.writeBytes_append_core s.mem (sp - 16#64) (leBytes64 x30) (leBytes64 x19)
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, hsp_chk,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, hsrsp, hsub,
    huntag_lo, huntag_hi, MemWidth.bytes, hcw_lo, hcw_hi, Bool.and_self, hx30, hx19, Mem.writeSized, hmem_write]

/-- Single-step `.tot` rule for `stp x30, x19, [sp, #-0x10]!` (`0xa9bf4ffe`). -/
private theorem wpOneStep_stp64_pre_sp {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsp16 : rb.sp.toNat % 16 = 0) (hstk : stkBs.length = 16) :
    iprop(codeWord (Extra := Extra) pc 0xa9bf4ffe#32 ∗ regsOwnAt tid rb ∗
          ptsToBytes (rb.sp - 16#64) (.own 1) stkBs ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid { rb with sp := rb.sp - 16#64 } ∗
          ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
          exclMonAt tid none)) := by
  have hdec : Arm64.decode 0xa9bf4ffe#32 = some (.stp .W64 .x30 .x19 (.PreIndex .sp (-16#64))) := by decide
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl hrun hpc haw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ codeWord pc 0xa9bf4ffe#32) ∗
    regsOwnAt tid rb ∗ ptsToBytes (rb.sp - 16#64) (.own 1) stkBs ∗ exclMonAt tid r ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hcode => ?_
  refine persist_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hfetch : prog.fetchState (ms.toThreadSingle ts) =
      some (.stp .W64 .x30 .x19 (.PreIndex .sp (-16#64))) :=
    fetchState_of_mtRel hts hpc halign hdec hcode.2.2
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗
    codeWord pc 0xa9bf4ffe#32 ∗ ptsToBytes (rb.sp - 16#64) (.own 1) stkBs ∗ exclMonAt tid r ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (ownMtStateAuth_regs_eq hts) fun hrb => ?_
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ ptsToBytes (rb.sp - 16#64) (.own 1) stkBs) ∗
    codeWord pc 0xa9bf4ffe#32 ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (by
    rw [ptsToBytes_eq, atTid_fragPtsTo_eq mainTid tid]
    exact ownMtStateAuth_frag_agree ms _) fun hstk_rel => ?_
  have hcw16 : ms.shared.mem.canWrite (rb.sp - 16#64) 16 = true := by
    have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hstk_rel.2.2).2.1
    rw [projectTid_atTid] at hs
    have hs' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo (rb.sp - 16#64) (.own 1) stkBs • {}) := by
      rwa [show fragPtsTo (rb.sp - 16#64) (.own 1) stkBs • ({} : MachineFrag) =
        fragPtsTo (rb.sp - 16#64) (.own 1) stkBs from ORA.unit_right_id]
    have hc := (AtomSep.canWrite_of_fragPtsToUninitCore arm64LinuxCpuView (ptsTo_to_uninit_rel (by omega) hs')).2
    simpa [hstk, arm64LinuxCpuView, MtState.toThreadSingle] using hc
  have hcw_split := allPerm_split ms.shared.mem (fun p => p.w && !p.x) 8 8 (rb.sp - 16#64)
  have hcw_lo : ms.shared.mem.canWrite (rb.sp - 16#64) 8 = true := by
    unfold AsmCore.Mem.canWrite at hcw16 ⊢
    change ms.shared.mem.allPerm (fun p => p.w && !p.x) (rb.sp - 16#64) (8 + 8) = true at hcw16
    rw [hcw_split, Bool.and_eq_true] at hcw16; exact hcw16.1
  have hcw_hi : ms.shared.mem.canWrite (rb.sp - 16#64 + 8#64) 8 = true := by
    unfold AsmCore.Mem.canWrite at hcw16 ⊢
    change ms.shared.mem.allPerm (fun p => p.w && !p.x) (rb.sp - 16#64) (8 + 8) = true at hcw16
    rw [hcw_split, Bool.and_eq_true] at hcw16; exact hcw16.2
  let s := ms.toThreadSingle ts
  let newBs : List (BitVec 8) := leBytes64 rb.x30 ++ leBytes64 rb.x19
  have hnew_len : newBs.length = 16 := by simp [newBs, leBytes64]
  have hsp_eq : s.sp = rb.sp := by have := congrArg MachineRegs.sp hrb; exact this
  have hx30_eq : s.readReg64 .x30 = rb.x30 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
  have hx19_eq : s.readReg64 .x19 = rb.x19 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
  let s' := execInstPure (.stp .W64 .x30 .x19 (.PreIndex .sp (-16#64))) s
  have hs' : s' = ((s.storeMem (s.mem.writeBytes (rb.sp - 16#64) newBs)).writeReg64 .sp (rb.sp - 16#64)).advancePC :=
    execInstPure_stp64_pre_sp s rb.sp rb.x30 rb.x19 hcode.1 hsp_eq hsp16 hx30_eq hx19_eq hcw_lo hcw_hi
  have hrun' : s'.status = .Running := by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; exact hrun
  have hpc' : s'.pc = pc + 4#64 := by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; exact congrArg (· + 4#64) hpc
  have hmem' : s'.mem = ms.shared.mem.writeBytes (rb.sp - 16#64) newBs := by
    rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; rfl
  have htp' : s'.tpidrEl0 = ts.tpidrEl0 := by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; rfl
  have hdit' : s'.dit = ts.dit := by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; rfl
  have hos' : s'.os = s.os := by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]
  have hef' : s'.exclFails.length ≤ ts.exclFails.length := by
    rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; exact Nat.le_refl _
  have hrb' : MachineRegs.ofState s' = { rb with sp := rb.sp - 16#64 } := by
    rw [hs']
    simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, MachineRegs.ofState]
    have hrb_eq : MachineRegs.ofState s = rb := hrb
    cases rb; simp only [MachineRegs.ofState] at hrb_eq; cases hrb_eq; rfl
  have hex_det : (Arm64.execInst (.stp .W64 .x30 .x19 (.PreIndex .sp (-16#64))) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  have hstep : MtStep prog ms.ms os (execThreadPure ms.ms os ts (.stp .W64 .x30 .x19 (.PreIndex .sp (-16#64)))) :=
    MtStep.exec hge hos_ms hrun haw hfetch (by intro h; cases h) hex_det
  refine mtU_sep_pure_intro_l ⟨_, hstep⟩
    (BI.forall_intro fun ms'_raw => BI.wand_intro (BI.sep_symm.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  have hms' : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true :=
    mtStep_exec_inv hos_ms haw hfetch (by intro h; cases h) hmt hmov
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hcode.2.1 hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
  subst hms'
  have hupd_st :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
            ptsToBytes (rb.sp - 16#64) (.own 1) stkBs) ⊢
        |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' s'.exclMon true) ∗
                   regsOwnAt tid { rb with sp := rb.sp - 16#64 } ∗
                   ptsToBytes (rb.sp - 16#64) (.own 1) newBs) := by
    simp only [regsOwnAt_eq, ptsToBytes_eq, atTid_fragPtsTo_eq mainTid tid]
    rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs { rb with sp := rb.sp - 16#64 })),
        ← atTid_op, ← atTid_op]
    refine ownMtStateAuth_frag_update
      (hva' := by
        change AtomSep.UserVaMapped s'.mem; rw [hmem']
        intro a hmp; rw [AtomSep.perm_writeBytes_core] at hmp; exact hcode.1 a hmp)
      (hsig' := mtSigStateInv_applyThreadSingle hts hcode.2.1 hos')
      (hrel := fun ff _ _ hmr => ?_)
      (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
      (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit' (mtDitRel_mono_right hd))
      (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
      (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h (by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; rfl))
      (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; exact mtMovprfxInv_toThreadSingle h hts))
      (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_once rfl rfl
        (by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; rfl)
        (by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; rfl)
        (by rw [hs']; simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem]; rfl) hhw)
    have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
    refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
    · have hs0 := hts_mr.2.1
      rw [projectTid_op, projectTid_atTid] at hs0
      have hswap1 : (fragRegs rb • fragPtsTo (rb.sp - 16#64) (.own 1) stkBs) • projectTid tid ff =
          fragPtsTo (rb.sp - 16#64) (.own 1) stkBs • (fragRegs rb • projectTid tid ff) := by
        rw [ORA.comm (x := fragRegs rb), ← ORA.assoc]
      have hswap2 : fragPtsToUninit (rb.sp - 16#64) newBs.length • (fragRegs rb • projectTid tid ff) =
          (fragRegs rb • fragPtsToUninit (rb.sp - 16#64) newBs.length) • projectTid tid ff := by
        rw [ORA.assoc, ORA.comm (x := fragPtsToUninit _ _)]
      rw [hswap1] at hs0
      have hu := ptsTo_to_uninit_rel (by omega) hs0
      have hlen_eq : stkBs.length = newBs.length := by rw [hstk, hnew_len]
      rw [hlen_eq, hswap2] at hu
      have hu_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hef' hu
      exact AtomSep.machineRelPropCore_update_regs_writeBytes_uninit arm64LinuxCpuView
        (s := { ms.toThreadSingle ts with exclFails := s'.exclFails }) (s' := s')
        hrb' hmem' htp'
        ⟨congrArg (·.brkStart) hos', congrArg (·.brk) hos'⟩
        (congrArg (·.physMemAvail) hos') (congrArg (·.fs) hos') (congrArg (·.trace) hos')
        (congrArg (·.sigActions) hos') (congrArg (·.sigAltStack) hos') rfl hu_ef
        (congrArg (·.sigMask) hos') (congrArg (·.sigPending) hos')
        (hicache := fun _ => by rw [hs']; exact Nat.le_refl _)
        (hstk := congrArg (·.isStackByte) hos')
    · have hmon := hts_mr.2.2.2.2.1
      simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, fragPtsTo,
        AtomSep.fragPtsToCore] using hmon
    · have hhw := hts_mr.2.2.2.2.2.1; rw [projectTid_op, projectTid_atTid] at hhw; exact hhw
  have hupd_mon := exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
    (s' := s') (newMon := s'.exclMon) (r := r)
  have hupd : iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
        ptsToBytes (rb.sp - 16#64) (.own 1) stkBs) ∗ (ownExclMonAuth ms ∗ exclMonAt tid r)) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' s'.exclMon true) ∗
        ownExclMonAuth (ms.applyThreadSingle tid ts s' s'.exclMon true) ∗
        (regsOwnAt tid { rb with sp := rb.sp - 16#64 } ∗
         ptsToBytes (rb.sp - 16#64) (.own 1) newBs ∗ exclMonAt tid none)) := by
    refine (BI.sep_mono hupd_st hupd_mon).trans ?_
    refine bupd_frame_right.trans ((bupd_mono (bupd_frame_left.trans (bupd_mono ?_))).trans bupd_trans)
    exact entails_of_eq (by ac_rfl)
  refine (entails_of_eq (Q := iprop(
    ((ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsToBytes (rb.sp - 16#64) (.own 1) stkBs) ∗
      (ownExclMonAuth ms ∗ exclMonAt tid r)) ∗
    ((∃ rem, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
    emp ∗ codeWord pc 0xa9bf4ffe#32)) (by rw [uPred_eq_of_equiv BI.emp_sep]; ac_rfl)).trans ?_
  refine (once_finish_step (prog := prog) (stop := stop) (W := W) (invOthers := true)
    (Frame := iprop(emp)) (Drop := codeWord pc 0xa9bf4ffe#32)
    hwf hge hl hrun haw hrun' hpc' hupd).trans (bupd_mono (BI.exists_mono fun _ => ?_))
  exact entails_of_eq (by rw [uPred_eq_of_equiv BI.sep_emp])

private theorem execInstPure_ldp64_post_sp (s : Arm64.State) (sp savedX30 savedX19 : BitVec 64)
    (hva : AtomSep.UserVaMapped s.mem)
    (hsp : s.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hcr_lo : s.mem.canRead sp 8 = true) (hcr_hi : s.mem.canRead (sp + 8#64) 8 = true)
    (hr_lo : s.mem.read64 sp = savedX30) (hr_hi : s.mem.read64 (sp + 8#64) = savedX19) :
    execInstPure (.ldp .W64 false .x30 .x19 (.PostIndex .sp 16#64)) s =
      ((((s.writeReg64 .sp (sp + 16#64)).writeReg .W64 .x30 savedX30).writeReg
        .W64 .x19 savedX19)).advancePC := by
  have hsp_chk : checkRegSPAligned s .sp = true := by
    simp only [checkRegSPAligned, CpuState.spAligned, hsp, beq_iff_eq]
    exact bv64_and15_eq_zero hsp16
  have hsrsp : s.readReg64 .sp = sp := by simp [CpuState.readReg64, hsp]
  have huntag_lo : s.untagDataAddr sp = sp :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr_lo
  have huntag_hi : s.untagDataAddr (sp + 8#64) = sp + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr_hi
  simp only [execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg, hsp_chk,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, hsrsp, huntag_lo, huntag_hi,
    MemWidth.bytes, hcr_lo, hcr_hi, Bool.and_self, Mem.readSized, hr_lo, hr_hi]

/-- Single-step `.tot` rule for `ldp x30, x19, [sp], #0x10` (`0xa8c14ffe`). -/
private theorem wpOneStep_ldp64_post_sp {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc savedX30 savedX19 : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsp16 : rb.sp.toNat % 16 = 0) :
    iprop(codeWord (Extra := Extra) pc 0xa8c14ffe#32 ∗ regsOwnAt tid rb ∗
          ptsToBytes rb.sp (.own 1) (leBytes64 savedX30 ++ leBytes64 savedX19) ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid { rb with sp := rb.sp + 16#64, x30 := savedX30, x19 := savedX19 } ∗
          ptsToBytes rb.sp (.own 1) (leBytes64 savedX30 ++ leBytes64 savedX19))) := by
  have hdec : Arm64.decode 0xa8c14ffe#32 = some (.ldp .W64 false .x30 .x19 (.PostIndex .sp 16#64)) := by decide
  let svBs : List (BitVec 8) := leBytes64 savedX30 ++ leBytes64 savedX19
  have hsv_len : svBs.length = 16 := by simp [svBs, leBytes64]
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl hrun hpc haw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ codeWord pc 0xa8c14ffe#32) ∗
    regsOwnAt tid rb ∗ ptsToBytes rb.sp (.own 1) svBs ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hcode => ?_
  refine persist_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hfetch : prog.fetchState (ms.toThreadSingle ts) =
      some (.ldp .W64 false .x30 .x19 (.PostIndex .sp 16#64)) :=
    fetchState_of_mtRel hts hpc halign hdec hcode.2.2
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗
    codeWord pc 0xa8c14ffe#32 ∗ ptsToBytes rb.sp (.own 1) svBs ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (ownMtStateAuth_regs_eq hts) fun hrb => ?_
  refine (entails_of_eq (Q := iprop((ownMtStateAuth ms ∗ ptsToBytes rb.sp (.own 1) svBs) ∗
    codeWord pc 0xa8c14ffe#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
    blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) (by ac_rfl)).trans ?_
  refine persist_pure (by
    rw [ptsToBytes_eq, atTid_fragPtsTo_eq mainTid tid]
    exact ownMtStateAuth_frag_agree ms _) fun hmem_rel => ?_
  have hcr16 : ms.shared.mem.canRead rb.sp 16 = true ∧
      ∀ (i : Nat) (hi : i < 16), ms.shared.mem.read8 (rb.sp + BitVec.ofNat 64 i) = svBs[i]'(by omega) := by
    have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hmem_rel.2.2).2.1
    rw [projectTid_atTid] at hs
    have hs' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo rb.sp (.own 1) svBs • {}) := by
      rwa [show fragPtsTo rb.sp (.own 1) svBs • ({} : MachineFrag) =
        fragPtsTo rb.sp (.own 1) svBs from ORA.unit_right_id]
    have hcr := AtomSep.canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hs'
    refine ⟨by simpa [hsv_len, arm64LinuxCpuView, MtState.toThreadSingle] using hcr.2.1, fun i hi => ?_⟩
    simpa [arm64LinuxCpuView, MtState.toThreadSingle] using hcr.2.2.2 i (by omega)
  have hcr_lo : ms.shared.mem.canRead rb.sp 8 = true := by
    have h := hcr16.1
    unfold AsmCore.Mem.canRead at h ⊢
    rw [show (16 : Nat) = 8 + 8 from rfl, allPerm_split, allMetaReadable_split] at h
    simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.2.1⟩
  have hcr_hi : ms.shared.mem.canRead (rb.sp + 8#64) 8 = true := by
    have h := hcr16.1
    unfold AsmCore.Mem.canRead at h ⊢
    rw [show (16 : Nat) = 8 + 8 from rfl, allPerm_split, allMetaReadable_split] at h
    simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1.2, h.2.2⟩
  have hr_lo : ms.shared.mem.read64 rb.sp = savedX30 := by
    apply read64_of_read8_leBytes64; intro i hi
    have h1 := hcr16.2 i (by omega)
    have hlen8 : (leBytes64 savedX30).length = 8 := by simp [leBytes64]
    simpa [svBs, List.getElem_append_left (by omega : i < (leBytes64 savedX30).length)] using h1
  have hr_hi : ms.shared.mem.read64 (rb.sp + 8#64) = savedX19 := by
    apply read64_of_read8_leBytes64; intro i hi
    have hadd : rb.sp + 8#64 + BitVec.ofNat 64 i = rb.sp + BitVec.ofNat 64 (8 + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd]
    have h1 := hcr16.2 (8 + i) (by omega)
    have hlen8 : (leBytes64 savedX30).length = 8 := by simp [leBytes64]
    simpa [svBs, hlen8, List.getElem_append_right (by omega : (leBytes64 savedX30).length ≤ 8 + i)] using h1
  let s := ms.toThreadSingle ts
  have hsp_eq : s.sp = rb.sp := by have := congrArg MachineRegs.sp hrb; exact this
  let s' := execInstPure (.ldp .W64 false .x30 .x19 (.PostIndex .sp 16#64)) s
  have hs' : s' = ((((s.writeReg64 .sp (rb.sp + 16#64)).writeReg .W64 .x30 savedX30).writeReg
      .W64 .x19 savedX19)).advancePC :=
    execInstPure_ldp64_post_sp s rb.sp savedX30 savedX19 hcode.1 hsp_eq hsp16 hcr_lo hcr_hi hr_lo hr_hi
  have hrun' : s'.status = .Running := by rw [hs']; exact hrun
  have hpc' : s'.pc = pc + 4#64 := by rw [hs']; exact congrArg (· + 4#64) hpc
  have hmem' : s'.mem = ms.shared.mem := by rw [hs']; rfl
  have htp' : s'.tpidrEl0 = ts.tpidrEl0 := by rw [hs']; rfl
  have hdit' : s'.dit = ts.dit := by rw [hs']; rfl
  have hos' : s'.os = s.os := by rw [hs']; rfl
  have hef' : s'.exclFails.length ≤ ts.exclFails.length := by rw [hs']; exact Nat.le_refl _
  let rb' : MachineRegs := { rb with sp := rb.sp + 16#64, x30 := savedX30, x19 := savedX19 }
  have hrb' : MachineRegs.ofState s' = rb' := by
    rw [hs']
    change MachineRegs.ofState (((s.writeReg64 .sp (rb.sp + 16#64)).writeReg .W64 .x30 savedX30).writeReg
      .W64 .x19 savedX19) = rb'
    rw [MachineRegs.ofState_writeReg, MachineRegs.ofState_writeReg]
    change (({ MachineRegs.ofState s with sp := rb.sp + 16#64 }).writeReg .W64 .x30 savedX30).writeReg
      .W64 .x19 savedX19 = rb'
    rw [hrb]; rfl
  have hex_det : (Arm64.execInst (.ldp .W64 false .x30 .x19 (.PostIndex .sp 16#64)) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  have hstep : MtStep prog ms.ms os (execThreadPure ms.ms os ts (.ldp .W64 false .x30 .x19 (.PostIndex .sp 16#64))) :=
    MtStep.exec hge hos_ms hrun haw hfetch (by intro h; cases h) hex_det
  refine mtU_sep_pure_intro_l ⟨_, hstep⟩
    (BI.forall_intro fun ms'_raw => BI.wand_intro (BI.sep_symm.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  have hms' : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon false :=
    mtStep_exec_inv hos_ms haw hfetch (by intro h; cases h) hmt hmov
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hcode.2.1 hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
  subst hms'
  have hupd_regs := mtStateAuth_update_regs_apply (Extra := Extra) (newMon := s'.exclMon)
    (invOthers := false) (rb := rb) hts hcode.1 hcode.2.1 hrb' hmem' htp' hdit' hos' hef'
    (hicache := fun _ => by rw [hs']; exact Nat.le_refl _)
    (hfpcr := by rw [hs']; rfl)
    (hmov := fun h => by rw [hs']; exact h)
    (hzva := by rw [hs']; rfl)
    (hcache := by rw [hs']; rfl)
    (hcpu := by rw [hs']; rfl)
  have hupd_mon := exclMon_step_ro (Extra := Extra) (ms := ms)
    (ms' := ms.applyThreadSingle tid ts s' s'.exclMon false)
    hmem' (Nat.le_refl _) (exclMonPreserved_applyThreadSingle hts (Or.inr (by rw [hs']; rfl)))
  have hupd : iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗ ownExclMonAuth ms) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' s'.exclMon false) ∗
        ownExclMonAuth (ms.applyThreadSingle tid ts s' s'.exclMon false) ∗
        regsOwnAt tid rb') := by
    refine (BI.sep_mono hupd_regs hupd_mon).trans ?_
    refine bupd_frame_right.trans ((bupd_mono (bupd_frame_left.trans (bupd_mono ?_))).trans bupd_trans)
    exact entails_of_eq (by ac_rfl)
  refine (entails_of_eq (Q := iprop(
    ((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗ ownExclMonAuth ms) ∗
    ((∃ rem, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
    ptsToBytes rb.sp (.own 1) svBs ∗ codeWord pc 0xa8c14ffe#32)) (by ac_rfl)).trans ?_
  refine (once_finish_step (prog := prog) (stop := stop) (W := W) (invOthers := false)
    (Frame := ptsToBytes rb.sp (.own 1) svBs) (Drop := codeWord pc 0xa8c14ffe#32)
    hwf hge hl hrun haw hrun' hpc' hupd).trans (bupd_mono (BI.exists_mono fun _ => ?_))
  exact entails_of_eq (by ac_rfl)

/-! ## 4. `mt_once_init` Specification -/

/-- Specification for `mt_once_init(o)` (`str wzr, [x0]; ret`). -/
public theorem mt_once_init_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc o : BitVec 64} {old : BitVec 32} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = o) :
    iprop(codeWords (Extra := Extra) pc mtOnceInitWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 o (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 o (.own 1) 0#32 -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hdec0 : Arm64.decode 0xb900001f#32 = some (.str .W32 .xzr (.Offset .x0 0#64)) := by decide
  have hea0 : rb.readReg64 .x0 + 0#64 = o := by
    simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]
  have hxzr : (rb.readReg64 .xzr).truncate 32 = 0#32 := by
    simp [MachineRegs.readReg64]
  have heval1 : evalPureWord? (pc + 4#64) 0xd65f03c0#32 rb = some (rb.x30, rb) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xd65f03c0#32 = some (.ret .x30) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr]
  have hw0 : codeWords (Extra := Extra) pc mtOnceInitWords ⊢ codeWord pc 0xb900001f#32 :=
    codeWords_lookup 0 (by decide) (by bv_omega)
  have hw1 : codeWords (Extra := Extra) pc mtOnceInitWords ⊢ codeWord (pc + 4#64) 0xd65f03c0#32 :=
    codeWords_lookup 1 (by decide) (by bv_omega)
  refine wpStop_step_run_lc (pc' := pc + 4#64)
    (A := iprop(codeWord pc 0xb900001f#32 ∗ regsOwnAt tid rb ∗ ptsTo32 o (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb ∗ ptsTo32 o (.own 1) 0#32 ∗ exclMonAt tid none))
    (R := iprop(codeWords pc mtOnceInitWords ∗ erasedTrace ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 o (.own 1) 0#32 -∗
        wpStop Program.pureMem stop tid E rb.x30)))
    ?_
    (by mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩; mt_frame; mt_apply hw0; mt_exact hC) ?_
  · rw [← hxzr]
    exact wpOneStep_str32 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (E := E) (old := old) (r := r) halign hdec0 (by decide) hea0
  refine wpStop_step_run_lc
    (wpOneStep_evalPureWord (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (E := E) (mod4_add_mul4 halign 1) heval1)
    (R := iprop((£ 1 : MtIPropFor Extra) ∗ ptsTo32 o (.own 1) 0#32 ∗ exclMonAt tid none ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 o (.own 1) 0#32 -∗
        wpStop Program.pureMem stop tid E rb.x30)))
    (by mt_start as ⟨hLc, ⟨⟨hR, ⟨hPt, hEx⟩⟩, ⟨#hC, ⟨#hEr, hK⟩⟩⟩⟩; mt_frame; mt_apply hw1; mt_exact hC) ?_
  mt_start as ⟨_, ⟨hR, ⟨_, ⟨hPt, ⟨hEx, hK⟩⟩⟩⟩⟩
  mt_specialize hK with hR hEx hPt
  mt_exact hK

/-! ## 5. `mt_once_call` Phase Lemmas & Main Specification -/

private def PreservesX20to29 (a b : MachineRegs) : Prop :=
  b.x20 = a.x20 ∧ b.x21 = a.x21 ∧ b.x22 = a.x22 ∧ b.x23 = a.x23 ∧ b.x24 = a.x24 ∧
  b.x25 = a.x25 ∧ b.x26 = a.x26 ∧ b.x27 = a.x27 ∧ b.x28 = a.x28 ∧ b.x29 = a.x29

private theorem PreservesX20to29.refl (a : MachineRegs) : PreservesX20to29 a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem PreservesX20to29.trans {a b c : MachineRegs}
    (h1 : PreservesX20to29 a b) (h2 : PreservesX20to29 b c) : PreservesX20to29 a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2⟩

private theorem PreservesX20to29.of_callee {a b : MachineRegs} (h : PreservesCalleeRegs a b) :
    PreservesX20to29 a b :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem preservesCallee_of_epilogue {rb rbE : MachineRegs}
    (hx : PreservesX20to29 rb rbE) (hsp : rbE.sp = rb.sp - 16#64) :
    PreservesCalleeRegs rb { rbE with sp := rbE.sp + 16#64, x30 := rb.x30, x19 := rb.x19 } := by
  refine ⟨rfl, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2, rfl, ?_⟩
  change rbE.sp + 16#64 = rb.sp
  rw [hsp]; bv_omega

private theorem writeReg_w32_x8_eq (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x8 (v.zeroExtend 64) = { rb with x8 := v.zeroExtend 64 } := by
  have ht : (v.zeroExtend 64).truncate 32 = v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := v.isLt; omega
  simp only [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, ht]; rfl

private theorem wand_pure_apply {Extra : Nat → Iris.GFunctor} {φ : Prop} {Q : MtIPropFor Extra}
    (h : φ) : iprop(⌜φ⌝ -∗ Q) ⊢ Q :=
  (mtU_sep_pure_intro_l h .rfl).trans (BI.sep_symm.trans (BI.wand_elim .rfl))

private abbrev onceCallK {Extra : Nat → Iris.GFunctor}
    (stop : MtState → List Arm64.Effect → Prop) (tid : Tid) (E : CoPset)
    (Post F_init : MtIPropFor Extra) (rb : MachineRegs) : MtIPropFor Extra :=
  iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
    ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 16⌝ -∗
    regsOwnAt tid rb' -∗ exclMonAt tid none -∗
    ptsToBytes (rb.sp - 16#64) (.own 1) stkBs' -∗ Post -∗ F_init -∗
    wpStop Program.pureMem stop tid E rb.x30)

private theorem onceCallK_apply {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {Post F_init : MtIPropFor Extra} {rb rb' : MachineRegs} {stkBs' : List (BitVec 8)}
    (hcal : PreservesCalleeRegs rb rb') (hlen : stkBs'.length = 16) :
    iprop(onceCallK stop tid E Post F_init rb ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
          ptsToBytes (rb.sp - 16#64) (.own 1) stkBs' ∗ Post ∗ F_init) ⊢
      wpStop Program.pureMem stop tid E rb.x30 := by
  have h1 : onceCallK stop tid E Post F_init rb ⊢
      iprop(regsOwnAt tid rb' -∗ exclMonAt tid none -∗
        ptsToBytes (rb.sp - 16#64) (.own 1) stkBs' -∗ Post -∗ F_init -∗
        wpStop Program.pureMem stop tid E rb.x30) :=
    ((BI.forall_elim rb').trans (wand_pure_apply hcal)).trans
      ((BI.forall_elim stkBs').trans (wand_pure_apply hlen))
  mt_start as ⟨hK, ⟨hR, ⟨hEx, ⟨hStk, ⟨hPost, hF⟩⟩⟩⟩⟩
  mt_apply (BI.wand_elim (BI.wand_elim (BI.wand_elim (BI.wand_elim (BI.wand_elim h1)))))
  mt_frame

private theorem wpStop_onceCall_pure_wand {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {w : BitVec 32} {rb rb' : MachineRegs}
    (i : Nat) (halign : pc.toNat % 4 = 0) (hget : mtOnceCallWords[i]? = some w)
    (heval : evalPureWord? (pc + BitVec.ofNat 64 (4 * i)) w rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) pc mtOnceCallWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pc')) ⊢
      wpStop Program.pureMem stop tid E (pc + BitVec.ofNat 64 (4 * i)) := by
  have hw : codeWords (Extra := Extra) pc mtOnceCallWords ⊢ codeWord (pc + BitVec.ofNat 64 (4 * i)) w :=
    codeWords_lookup i hget rfl
  refine wpStop_step_run_lc (wpOneStep_evalPureWord (mod4_add_mul4 halign i) heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pc'))
    (by mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hK⟩⟩⟩; mt_frame; mt_apply hw; mt_exact hC) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩
  mt_specialize hK with hLc hR; mt_exact hK

/-- Reusable `LDAR W8, [Xn]` step opening `inv N.mask (onceBody o Pre Post)` with `£ 1`,
    stripping one `▷ L` (for Löb loops), minting a fresh `£ 1`, and dispatching to either
    the `v ≠ 2#32` continuation or the `v = 2#32` continuation with persistent `Post`. -/
private theorem wpStop_onceBody_ldar_later {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc o : BitVec 64} {word : BitVec 32} {rn : Reg}
    {Pre Post L : MtIPropFor Extra} [Persistent Post] {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (ho_align : o.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn .x8))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = o) :
    iprop(inv N.mask (onceBody (Extra := Extra) o Pre Post) ∗ (£ 1 : MtIPropFor Extra) ∗
          codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ BIBase.later L ∗
          (∀ (v : BitVec 32), ∀ (_ : v ≠ 2#32), (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid { rb with x8 := v.zeroExtend 64 } -∗ L -∗
            wpStop Program.pureMem stop tid E (pc + 4#64)) ∧
          ((£ 1 : MtIPropFor Extra) -∗ Post -∗
            regsOwnAt tid { rb with x8 := (2#32 : BitVec 32).zeroExtend 64 } -∗ L -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let Kne : MtIPropFor Extra :=
    iprop(∀ (v : BitVec 32), ∀ (_ : v ≠ 2#32), (£ 1 : MtIPropFor Extra) -∗
      regsOwnAt tid { rb with x8 := v.zeroExtend 64 } -∗ L -∗
      wpStop Program.pureMem stop tid E (pc + 4#64))
  let K2 : MtIPropFor Extra :=
    iprop((£ 1 : MtIPropFor Extra) -∗ Post -∗
      regsOwnAt tid { rb with x8 := (2#32 : BitVec 32).zeroExtend 64 } -∗ L -∗
      wpStop Program.pureMem stop tid E (pc + 4#64))
  refine wpStop_step_inv_lc hsub
    (R := iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ BIBase.later L ∗ (Kne ∧ K2))) .rfl ?_
  mt_start as ⟨hBody, ⟨#hW, ⟨#hEr, ⟨hR, ⟨hL, hK⟩⟩⟩⟩⟩
  dsimp only [onceBody]
  mt_cases hBody as (h0 | h12)
  · mt_cases h0 as ⟨hPt, hPre⟩
    mt_apply (wpOneStepModeStop_div_run_later_of_tot
      (wpOneStep_ldar32 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
        (tid := tid) (E := E \ N.mask)
        (dq := .own 1) (v := 0#32) halign hdec hrn hea ho_align)
      (L := L) (R := iprop(Pre ∗ (Kne ∧ K2))) .rfl ?_)
    · mt_frame
    · rw [threadContOf_runnable, writeReg_w32_x8_eq]
      mt_start as ⟨hLc1, ⟨⟨hR1, hPt1⟩, ⟨hL1, ⟨hPre1, hK1⟩⟩⟩⟩
      mt_modintro
      mt_splitl [hPt1, hPre1]
      · mt_apply BI.or_intro_l; mt_frame
      · have hne0 : (0#32 : BitVec 32) ≠ 2#32 := by decide
        have hsel : iprop(Kne ∧ K2) ⊢ iprop((£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid { rb with x8 := (0#32 : BitVec 32).zeroExtend 64 } -∗ L -∗
            wpStop Program.pureMem stop tid E (pc + 4#64)) :=
          BI.and_elim_l.trans ((BI.forall_elim 0#32).trans (BI.forall_elim hne0))
        mt_apply (BI.wand_elim (BI.wand_elim (BI.wand_elim hsel)))
        mt_frame
  · mt_cases h12 as (h1 | h2)
    · mt_apply (wpOneStepModeStop_div_run_later_of_tot
        (wpOneStep_ldar32 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
          (tid := tid) (E := E \ N.mask)
          (dq := halfFrac) (v := 1#32) halign hdec hrn hea ho_align)
        (L := L) (R := iprop(Kne ∧ K2)) .rfl ?_)
      · mt_frame
      · rw [threadContOf_runnable, writeReg_w32_x8_eq]
        mt_start as ⟨hLc1, ⟨⟨hR1, hPt1⟩, ⟨hL1, hK1⟩⟩⟩
        mt_modintro
        mt_splitl [hPt1]
        · mt_apply BI.or_intro_r; mt_apply BI.or_intro_l; mt_exact hPt1
        · have hne1 : (1#32 : BitVec 32) ≠ 2#32 := by decide
          have hsel : iprop(Kne ∧ K2) ⊢ iprop((£ 1 : MtIPropFor Extra) -∗
              regsOwnAt tid { rb with x8 := (1#32 : BitVec 32).zeroExtend 64 } -∗ L -∗
              wpStop Program.pureMem stop tid E (pc + 4#64)) :=
            BI.and_elim_l.trans ((BI.forall_elim 1#32).trans (BI.forall_elim hne1))
          mt_apply (BI.wand_elim (BI.wand_elim (BI.wand_elim hsel)))
          mt_frame
    · mt_cases h2 as ⟨hPt, #hPost⟩
      mt_apply (wpOneStepModeStop_div_run_later_of_tot
        (wpOneStep_ldar32 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
          (tid := tid) (E := E \ N.mask)
          (dq := .own 1) (v := 2#32) halign hdec hrn hea ho_align)
        (L := L) (R := iprop(Post ∗ (Kne ∧ K2))) .rfl ?_)
      · mt_frame
      · rw [threadContOf_runnable, writeReg_w32_x8_eq]
        mt_start as ⟨hLc1, ⟨⟨hR1, hPt1⟩, ⟨hL1, ⟨#hPost1, hK1⟩⟩⟩⟩
        mt_modintro
        mt_splitl [hPt1]
        · mt_apply BI.or_intro_r; mt_apply BI.or_intro_r; mt_frame
        · mt_apply (BI.wand_elim (BI.wand_elim (BI.wand_elim (BI.wand_elim (BI.and_elim_r (P := Kne) (Q := K2))))))
          mt_frame

/-- Epilogue at `+0x48` (insns 18–19: `ldp x30, x19, [sp], #0x10; ret`). -/
private theorem onceCall_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post F_init : MtIPropFor Extra} {rb rbE : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsp16 : rb.sp.toNat % 16 = 0)
    (hspE : rbE.sp = rb.sp - 16#64) (hx : PreservesX20to29 rb rbE) :
    iprop(codeWords (Extra := Extra) pc mtOnceCallWords ∗ erasedTrace ∗
          regsOwnAt tid rbE ∗ exclMonAt tid none ∗
          ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
          Post ∗ F_init ∗ onceCallK stop tid E Post F_init rb) ⊢
      wpStop Program.pureMem stop tid E (pc + 0x48#64) := by
  have hspE16 : rbE.sp.toNat % 16 = 0 := by rw [hspE]; bv_omega
  let rb' : MachineRegs := { rbE with sp := rbE.sp + 16#64, x30 := rb.x30, x19 := rb.x19 }
  have hpc4c : pc + 0x48#64 + 4#64 = pc + 0x4c#64 := by bv_omega
  have heval_ret : evalPureWord? (pc + 0x4c#64) 0xd65f03c0#32 rb' = some (rb.x30, rb') := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xd65f03c0#32 = some (.ret .x30) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, rb']
  have hw18 : codeWords (Extra := Extra) pc mtOnceCallWords ⊢ codeWord (pc + 0x48#64) 0xa8c14ffe#32 :=
    codeWords_lookup 18 (by decide) (by bv_omega)
  have hw19 : codeWords (Extra := Extra) pc mtOnceCallWords ⊢ codeWord (pc + 0x4c#64) 0xd65f03c0#32 :=
    codeWords_lookup 19 (by decide) (by bv_omega)
  refine wpStop_step_run_lc (pc' := pc + 0x48#64 + 4#64)
    (A := iprop(codeWord (pc + 0x48#64) 0xa8c14ffe#32 ∗ regsOwnAt tid rbE ∗
      ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb' ∗ ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19)))
    (R := iprop(codeWords pc mtOnceCallWords ∗ erasedTrace ∗ exclMonAt tid none ∗
      Post ∗ F_init ∗ onceCallK stop tid E Post F_init rb))
    ?_
    (by mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hPost, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩; mt_frame; mt_apply hw18; mt_exact hC) ?_
  · rw [← hspE]
    exact wpOneStep_ldp64_post_sp (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (E := E) (pc := pc + 0x48#64) (savedX30 := rb.x30) (savedX19 := rb.x19)
      (rb := rbE) (mod4_add halign (by decide)) hspE16
  rw [hpc4c]
  refine wpStop_step_run_lc
    (wpOneStep_evalPureWord (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (E := E) (mod4_add halign (by decide)) heval_ret)
    (R := iprop((£ 1 : MtIPropFor Extra) ∗
      ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
      exclMonAt tid none ∗ Post ∗ F_init ∗ onceCallK stop tid E Post F_init rb))
    (by mt_start as ⟨hLc, ⟨⟨hR, hStk⟩, ⟨#hC, ⟨#hEr, ⟨hEx, ⟨hPost, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩; mt_frame; mt_apply hw19; mt_exact hC) ?_
  mt_start as ⟨_, ⟨hR, ⟨_, ⟨hStk, ⟨hEx, ⟨hPost, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩
  have hcal : PreservesCalleeRegs rb rb' := preservesCallee_of_epilogue hx hspE
  have hlen : (leBytes64 rb.x30 ++ leBytes64 rb.x19).length = 16 := by simp [leBytes64]
  mt_apply (onceCallK_apply hcal hlen); mt_frame

/-- Pure eval helper for `cmp w8, #imm` (`addSubImm .W32 .SUBS .xzr .x8 imm false`). -/
private theorem eval_cmp_w8_imm (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (word : BitVec 32) (imm : BitVec 12)
    (hdec : Arm64.decode word = some (.addSubImm .W32 .SUBS .xzr .x8 imm false))
    (hw8 : rb.x8 = v.zeroExtend 64) :
    evalPureWord? pc word rb =
      some (pc + 4#64, { rb with pstate := AtomSep.subPState v (imm.zeroExtend 32) }) := by
  dsimp only [evalPureWord?]
  rw [hdec]
  have ht : (v.zeroExtend 64).truncate 32 = v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := v.isLt; omega
  have himm : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := imm.isLt; omega
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg32,
    MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
    MachineRegs.setPState, hw8, ht, himm]

private theorem subPState_w32_z_eq (v k : BitVec 32) :
    (AtomSep.subPState v k).z = (v == k) := by
  simp only [AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte]
  have hres : (1#33 + ((~~~k).zeroExtend 33 + v.zeroExtend 33)).truncate 32 = v - k := by bv_omega
  rw [hres]
  cases h : v == k with
  | true =>
    have heq : v = k := beq_iff_eq.mp h; subst heq; simp
  | false =>
    have hne : v ≠ k := beq_eq_false_iff_ne.mp h
    have hnz : v - k ≠ 0#32 := fun hs => hne (by bv_omega)
    simp [beq_eq_false_iff_ne.mpr hnz]

/-- Loser wait loop at `+0x50` (insns 20–29): `ldar; cmp #2; b.eq +0x48; futex_wait(o, 1); b +0x50`. -/
private theorem onceCall_wait_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc o : BitVec 64} {Pre Post F_init : MtIPropFor Extra} [Persistent Post]
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hsp16 : rb.sp.toNat % 16 = 0)
    (ho_align : o.toNat % 4 = 0) (ho_va : o.toNat + 4 ≤ USER_VA_LIMIT) :
    iprop(codeWords (Extra := Extra) pc mtOnceCallWords ∗ inv N.mask (onceBody o Pre Post) ∗ erasedTrace) ⊢
      iprop(∀ rbL : MachineRegs,
        ∀ (_ : rbL.sp = rb.sp - 16#64 ∧ rbL.x19 = o ∧ PreservesX20to29 rb rbL),
        (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rbL -∗ exclMonAt tid none -∗
        ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) -∗
        F_init -∗ onceCallK stop tid E Post F_init rb -∗
        wpStop Program.pureMem stop tid E (pc + 0x50#64)) := by
  mt_start as ⟨#hC, ⟨#hInv, #hEr⟩⟩
  mt_loeb as IH
  mt_intro %rbL %hL hLc hR hEx hStk hF hK
  obtain ⟨hspL, hx19L, hx20L⟩ := hL
  have hdec20 : Arm64.decode 0x88dffe68#32 = some (.ldarStlr .W32 true .x19 .x8) := by decide
  have hea20 : rbL.readReg64 .x19 = o := by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx19L]
  have hw20 : codeWords (Extra := Extra) pc mtOnceCallWords ⊢ codeWord (pc + 0x50#64) 0x88dffe68#32 :=
    codeWords_lookup 20 (by decide) (by bv_omega)
  mt_apply (wpStop_onceBody_ldar_later (Extra := Extra) (stop := stop) (tid := tid) (N := N) (E := E)
    (pc := pc + 0x50#64) (o := o) (word := 0x88dffe68#32) (rn := .x19) (Pre := Pre) (Post := Post)
    (L := iprop(∀ rbL' : MachineRegs,
      ∀ (_ : rbL'.sp = rb.sp - 16#64 ∧ rbL'.x19 = o ∧ PreservesX20to29 rb rbL'),
      (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rbL' -∗ exclMonAt tid none -∗
      ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) -∗
      F_init -∗ onceCallK stop tid E Post F_init rb -∗
      wpStop Program.pureMem stop tid E (pc + 0x50#64)))
    (mod4_add halign (by decide)) hsub ho_align hdec20 (by decide) hea20)
  mt_frame
  mt_splitl []
  · mt_apply hw20; mt_exact hC
  · mt_split
    · -- `v ≠ 2#32`: `cmp #2`, `b.eq` not taken, `futex_wait(o, 1)`, `b +0x50`
      mt_intro %v %hv2 _ hR21 hIH
      have h54 : pc + 0x50#64 + 4#64 = pc + BitVec.ofNat 64 (4 * 21) := by bv_omega
      rw [h54]
      let rb21 : MachineRegs := { rbL with x8 := v.zeroExtend 64 }
      let rb22 : MachineRegs := { rbL with x8 := v.zeroExtend 64, pstate := AtomSep.subPState v 2#32 }
      have heval21 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 21)) 0x7100091f#32 rb21 =
          some (pc + BitVec.ofNat 64 (4 * 21) + 4#64, rb22) :=
        eval_cmp_w8_imm _ rb21 v 0x7100091f#32 2#12 (by decide) rfl
      mt_apply (wpStop_onceCall_pure_wand 21 halign (by decide) heval21); mt_frame; mt_intro _ hR22
      have h58 : pc + BitVec.ofNat 64 (4 * 21) + 4#64 = pc + BitVec.ofNat 64 (4 * 22) := by bv_omega
      rw [h58]
      have heval22 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 22)) 0x54ffff80#32 rb22 =
          some (pc + BitVec.ofNat 64 (4 * 23), rb22) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x54ffff80#32 = some (.bCond .EQ (-16#64)) by decide]
        have hnext : pc + BitVec.ofNat 64 (4 * 22) + 4#64 = pc + BitVec.ofNat 64 (4 * 23) := by bv_omega
        have hbf : (v == 2#32) = false := beq_eq_false_iff_ne.mpr hv2
        simp [isPureRegInstr, AtomSep.evalPureInstr?, ConditionHolds, rb22, hbf, hnext]
      let rb23 : MachineRegs := { rbL with x8 := v.zeroExtend 64, pstate := AtomSep.subPState v 2#32, x0 := o }
      let rb24 : MachineRegs := { rbL with x8 := v.zeroExtend 64, pstate := AtomSep.subPState v 2#32, x0 := o, x1 := 0x80#64 }
      let rb25 : MachineRegs := { rbL with x8 := v.zeroExtend 64, pstate := AtomSep.subPState v 2#32, x0 := o, x1 := 0x80#64, x2 := 1#64 }
      let rb26 : MachineRegs := { rbL with x8 := v.zeroExtend 64, pstate := AtomSep.subPState v 2#32, x0 := o, x1 := 0x80#64, x2 := 1#64, x3 := 0#64 }
      let rb27 : MachineRegs := { rbL with pstate := AtomSep.subPState v 2#32, x0 := o, x1 := 0x80#64, x2 := 1#64, x3 := 0#64, x8 := 0x62#64 }
      have heval23 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 23)) 0xaa1303e0#32 rb22 =
          some (pc + BitVec.ofNat 64 (4 * 24), rb23) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
        have hnext : pc + BitVec.ofNat 64 (4 * 23) + 4#64 = pc + BitVec.ofNat 64 (4 * 24) := by bv_omega
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
          Arm64.shiftVal, shift64, AtomSep.evalLogicalPure, AtomSep.applyOptPState, BitVec.zero_or,
          MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
          MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
          rb23, rb22, hx19L, hnext]
      have heval24 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 24)) 0x52801001#32 rb23 =
          some (pc + BitVec.ofNat 64 (4 * 25), rb24) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x52801001#32 = some (.moveWide .W32 .MOVZ .x1 0x80#16 0) by decide]
        have hnext : pc + BitVec.ofNat 64 (4 * 24) + 4#64 = pc + BitVec.ofNat 64 (4 * 25) := by bv_omega
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
          MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb24, rb23, hnext]
      have heval25 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 25)) 0x52800022#32 rb24 =
          some (pc + BitVec.ofNat 64 (4 * 26), rb25) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x52800022#32 = some (.moveWide .W32 .MOVZ .x2 1#16 0) by decide]
        have hnext : pc + BitVec.ofNat 64 (4 * 25) + 4#64 = pc + BitVec.ofNat 64 (4 * 26) := by bv_omega
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
          MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb25, rb24, hnext]
      have heval26 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 26)) 0xaa1f03e3#32 rb25 =
          some (pc + BitVec.ofNat 64 (4 * 27), rb26) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0xaa1f03e3#32 = some (.logicalShift .W64 .ORR .x3 .xzr .xzr .LSL 0) by decide]
        have hnext : pc + BitVec.ofNat 64 (4 * 26) + 4#64 = pc + BitVec.ofNat 64 (4 * 27) := by bv_omega
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
          Arm64.shiftVal, shift64, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
          MachineRegs.readReg, MachineRegs.readReg64, 
          MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb26, rb25, hnext]
      have heval27 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 27)) 0x52800c48#32 rb26 =
          some (pc + BitVec.ofNat 64 (4 * 28), rb27) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x52800c48#32 = some (.moveWide .W32 .MOVZ .x8 0x62#16 0) by decide]
        have hnext : pc + BitVec.ofNat 64 (4 * 27) + 4#64 = pc + BitVec.ofNat 64 (4 * 28) := by bv_omega
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
          MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb27, rb26, hnext]
      mt_apply (wpStop_onceCall_pure_wand 22 halign (by decide) heval22); mt_frame; mt_intro _ hR22'
      mt_apply (wpStop_onceCall_pure_wand 23 halign (by decide) heval23); mt_frame; mt_intro _ hR23
      mt_apply (wpStop_onceCall_pure_wand 24 halign (by decide) heval24); mt_frame; mt_intro _ hR24
      mt_apply (wpStop_onceCall_pure_wand 25 halign (by decide) heval25); mt_frame; mt_intro _ hR25
      mt_apply (wpStop_onceCall_pure_wand 26 halign (by decide) heval26); mt_frame; mt_intro _ hR26
      mt_apply (wpStop_onceCall_pure_wand 27 halign (by decide) heval27); mt_frame; mt_intro hLc7 hR27
      -- Insn 28 (`+0x70`): `svc #0` (`FUTEX_WAIT_PRIVATE(o, 1, 0)`)
      have hw28 : codeWords (Extra := Extra) pc mtOnceCallWords ⊢
          codeWord (pc + BitVec.ofNat 64 (4 * 28)) svc0WordU :=
        codeWords_lookup 28 (by decide) rfl
      have hfutex_op : (rb27.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT := by
        simp [rb27, FUTEX_WAIT]
      mt_apply (wpStop_futex_wait_inv_lc (Extra := Extra) (prog := Program.pureMem)
        (stop := stop) (tid := tid) (N := N.mask) (E := E)
        (pc := pc + BitVec.ofNat 64 (4 * 28)) (uaddr := o) (dq := halfFrac) (rb := rb27)
        (I := onceBody o Pre Post)
        rfl (mod4_add_mul4 halign 28) rfl hfutex_op rfl rfl ho_align ho_va hsub
        (R := iprop(codeWords pc mtOnceCallWords ∗ erasedTrace ∗ exclMonAt tid none ∗
          ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
          F_init ∗ onceCallK stop tid E Post F_init rb ∗
          (∀ rbL' : MachineRegs,
            ∀ (_ : rbL'.sp = rb.sp - 16#64 ∧ rbL'.x19 = o ∧ PreservesX20to29 rb rbL'),
            (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rbL' -∗ exclMonAt tid none -∗
            ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) -∗
            F_init -∗ onceCallK stop tid E Post F_init rb -∗
            wpStop Program.pureMem stop tid E (pc + 0x50#64))))
        .rfl (onceBody_open_half o Pre Post) ?_)
      · mt_frame; mt_apply hw28; mt_exact hC
      · intro ret _
        have h74 : pc + BitVec.ofNat 64 (4 * 28) + 4#64 = pc + BitVec.ofNat 64 (4 * 29) := by bv_omega
        rw [h74]
        let rb29 : MachineRegs := { rbL with pstate := AtomSep.subPState v 2#32, x0 := ret, x1 := 0x80#64, x2 := 1#64, x3 := 0#64, x8 := 0x62#64 }
        have heval29 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 29)) 0x17fffff7#32 rb29 =
            some (pc + 0x50#64, rb29) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x17fffff7#32 = some (.b (-36#64)) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?]
          bv_omega
        mt_start as ⟨_, ⟨hR29, ⟨#hCd3, ⟨#hEr3, ⟨hEx3, ⟨hSt3, ⟨hF3, ⟨hK3, hIH3⟩⟩⟩⟩⟩⟩⟩⟩
        mt_apply (wpStop_onceCall_pure_wand 29 halign (by decide) heval29)
        mt_frame; mt_intro hLc9 hR29'
        have hL29 : rb29.sp = rb.sp - 16#64 ∧ rb29.x19 = o ∧ PreservesX20to29 rb rb29 :=
          ⟨hspL, hx19L, hx20L⟩
        mt_specialize hIH3 with %rb29 %hL29 hLc9 hR29' hEx3 hSt3 hF3 hK3
        mt_exact hIH3
    · -- `v = 2#32`: `cmp #2`, `b.eq +0x48` -> epilogue!
      mt_intro _ #hPost hR21 _
      have h54 : pc + 0x50#64 + 4#64 = pc + BitVec.ofNat 64 (4 * 21) := by bv_omega
      rw [h54]
      let rb21 : MachineRegs := { rbL with x8 := (2#32 : BitVec 32).zeroExtend 64 }
      let rb22 : MachineRegs := { rb21 with pstate := AtomSep.subPState 2#32 2#32 }
      have heval21 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 21)) 0x7100091f#32 rb21 =
          some (pc + BitVec.ofNat 64 (4 * 21) + 4#64, rb22) :=
        eval_cmp_w8_imm _ rb21 2#32 0x7100091f#32 2#12 (by decide) rfl
      mt_apply (wpStop_onceCall_pure_wand 21 halign (by decide) heval21); mt_frame; mt_intro _ hR22
      have h58 : pc + BitVec.ofNat 64 (4 * 21) + 4#64 = pc + BitVec.ofNat 64 (4 * 22) := by bv_omega
      rw [h58]
      have heval22 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 22)) 0x54ffff80#32 rb22 =
          some (pc + 0x48#64, rb22) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x54ffff80#32 = some (.bCond .EQ (-16#64)) by decide]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, ConditionHolds, rb22]
        bv_omega
      mt_apply (wpStop_onceCall_pure_wand 22 halign (by decide) heval22); mt_frame; mt_intro _ hR22'
      mt_apply (onceCall_epilogue (Post := Post) (F_init := F_init) halign hsp16 (rbE := rb22) hspL hx20L); mt_frame

private theorem wpOneStep_once_stlr2 {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc o : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hea : rb.readReg64 .x19 = o)
    (hw8 : (rb.readReg64 .x8).truncate 32 = 2#32) (ho_align : o.toNat % 4 = 0) :
    iprop(codeWord (Extra := Extra) pc 0x889ffe68#32 ∗ regsOwnAt tid rb ∗
          ptsTo32 o (.own 1) 1#32 ∗ exclMonAt tid none ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid rb ∗ ptsTo32 o (.own 1) 2#32 ∗ exclMonAt tid none)) := by
  rw [← hw8]
  exact wpOneStep_stlr32 halign (by decide) (by decide) hea ho_align

private theorem wpOneStep_once_cas01 {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc o : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hea : rb.readReg64 .x0 = o)
    (hw8 : (rb.readReg64 .x8).truncate 32 = 0#32) (hw9 : (rb.readReg64 .x9).truncate 32 = 1#32)
    (ho_align : o.toNat % 4 = 0) :
    iprop(mtCpuLse ∗ codeWord (Extra := Extra) pc 0x88e8fc09#32 ∗ regsOwnAt tid rb ∗
          ptsTo32 o (.own 1) 0#32 ∗ exclMonAt tid none ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid { rb with x8 := (0#32 : BitVec 32).zeroExtend 64 } ∗
          ptsTo32 o (.own 1) 1#32 ∗ exclMonAt tid none)) := by
  have hdec : Arm64.decode 0x88e8fc09#32 = some (.cas .W32 true true .x8 .x0 .x9) := by decide
  have h := wpOneStep_cas32 (Extra := Extra) (prog := Program.pureMem) (stop := stop) (W := W)
    (tid := tid) (E := E) (old := 0#32) (r := none) halign hdec (by decide) hea ho_align
  rw [hw8, hw9, writeReg_w32_x8_eq] at h
  simpa only [beq_self_eq_true, ↓reduceIte] using h

/-- Winner completion at `+0x2c` (insns 11–17): `stlr #2` (combining `1/2 + 1/2 = 1`) + `futex_wake`. -/
private theorem onceCall_winner_complete {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc o : BitVec 64} {Pre Post F_init : MtIPropFor Extra} [Persistent Post]
    {rb rb1 : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hsp16 : rb.sp.toNat % 16 = 0)
    (ho_align : o.toNat % 4 = 0) (ho_va : o.toNat + 4 ≤ USER_VA_LIMIT)
    (hsp1 : rb1.sp = rb.sp - 16#64) (hx19 : rb1.x19 = o) (hx20 : PreservesX20to29 rb rb1) :
    iprop(codeWords (Extra := Extra) pc mtOnceCallWords ∗ inv N.mask (onceBody o Pre Post) ∗
          erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid none ∗
          ptsTo32 o halfFrac 1#32 ∗
          ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
          Post ∗ F_init ∗ onceCallK stop tid E Post F_init rb) ⊢
      wpStop Program.pureMem stop tid E (pc + 0x2c#64) := by
  have h2c : pc + 0x2c#64 = pc + BitVec.ofNat 64 (4 * 11) := by bv_omega
  rw [h2c]
  let rb12 : MachineRegs := { rb1 with x8 := 2#64 }
  let rb13 : MachineRegs := { rb1 with x8 := 2#64, x0 := o }
  let rb14 : MachineRegs := { rb1 with x8 := 2#64, x0 := o, x1 := 0x81#64 }
  have heval11 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 11)) 0x52800048#32 rb1 =
      some (pc + BitVec.ofNat 64 (4 * 12), rb12) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52800048#32 = some (.moveWide .W32 .MOVZ .x8 2#16 0) by decide]
    have hnext : pc + BitVec.ofNat 64 (4 * 11) + 4#64 = pc + BitVec.ofNat 64 (4 * 12) := by bv_omega
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb12, hnext]
  have heval12 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 12)) 0xaa1303e0#32 rb12 =
      some (pc + BitVec.ofNat 64 (4 * 13), rb13) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
    have hnext : pc + BitVec.ofNat 64 (4 * 12) + 4#64 = pc + BitVec.ofNat 64 (4 * 13) := by bv_omega
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
      Arm64.shiftVal, shift64, AtomSep.evalLogicalPure, AtomSep.applyOptPState, BitVec.zero_or,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb13, rb12, hx19, hnext]
  have heval13 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 13)) 0x52801021#32 rb13 =
      some (pc + BitVec.ofNat 64 (4 * 14), rb14) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52801021#32 = some (.moveWide .W32 .MOVZ .x1 0x81#16 0) by decide]
    have hnext : pc + BitVec.ofNat 64 (4 * 13) + 4#64 = pc + BitVec.ofNat 64 (4 * 14) := by bv_omega
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb14, rb13, hnext]
  mt_start as ⟨#hC, ⟨#hInv, ⟨#hEr, ⟨hR1, ⟨hEx, ⟨hHalf, ⟨hStk, ⟨#hPost, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_onceCall_pure_wand 11 halign (by decide) heval11); mt_frame; mt_intro _ hR12
  mt_apply (wpStop_onceCall_pure_wand 12 halign (by decide) heval12); mt_frame; mt_intro _ hR13
  mt_apply (wpStop_onceCall_pure_wand 13 halign (by decide) heval13); mt_frame; mt_intro hLc hR14
  -- Insn 14 (`+0x38`): `stlr w8, [x19]` (`0x889ffe68`)
  have hea14 : rb14.readReg64 .x19 = o := by
    simp [MachineRegs.readReg64, MachineRegs.readGpr, rb14, hx19]
  have hw8_14 : (rb14.readReg64 .x8).truncate 32 = 2#32 := by
    simp [MachineRegs.readReg64, MachineRegs.readGpr, rb14]
  have hw14 : codeWords (Extra := Extra) pc mtOnceCallWords ⊢
      codeWord (pc + BitVec.ofNat 64 (4 * 14)) 0x889ffe68#32 :=
    codeWords_lookup 14 (by decide) rfl
  mt_apply (wpStop_step_inv_lc hsub
    (R := iprop(codeWords pc mtOnceCallWords ∗ erasedTrace ∗ regsOwnAt tid rb14 ∗ exclMonAt tid none ∗
      ptsTo32 o halfFrac 1#32 ∗ Post ∗
      ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
      F_init ∗ onceCallK stop tid E Post F_init rb)) .rfl ?_)
  · mt_frame
  · mt_start as ⟨hBody, ⟨#hCd, ⟨#hE, ⟨hR, ⟨hEx0, ⟨hH, ⟨#hP, ⟨hSt, ⟨hFn, hKt⟩⟩⟩⟩⟩⟩⟩⟩⟩
    dsimp only [onceBody]
    mt_cases hBody as (h0 | h12)
    · mt_cases h0 as ⟨hPt0, _⟩
      mt_apply ((ptsTo32_exclusive o halfFrac 0#32 1#32).trans (BI.pure_elim' False.elim))
      mt_frame
    · mt_cases h12 as (h1 | h2)
      · mt_apply (wpOneStepModeStop_div_run_of_tot
          (wpOneStep_once_stlr2 (mod4_add_mul4 halign 14) hea14 hw8_14 ho_align)
          (R := iprop(codeWords pc mtOnceCallWords ∗ erasedTrace ∗ Post ∗
            ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
            F_init ∗ onceCallK stop tid E Post F_init rb))
          .rfl ?_)
        · mt_frame
          mt_splitl []
          · mt_apply hw14; mt_exact hCd
          · mt_apply (ptsTo32_combine_half o 1#32); mt_frame
        · rw [threadContOf_runnable]
          mt_start as ⟨_, ⟨⟨hR15, ⟨hPt2, hEx15⟩⟩, ⟨#hCd1, ⟨#hEr1, ⟨#hP1, ⟨hSt1, ⟨hFn1, hKt1⟩⟩⟩⟩⟩⟩⟩
          mt_modintro
          mt_splitl [hPt2]
          · mt_apply BI.or_intro_r; mt_apply BI.or_intro_r; mt_frame
          · -- Insns 15..17: `mov w2, #0x7fffffff`, `mov w8, #0x62`, `svc #0` (`FUTEX_WAKE_PRIVATE`)
            have h3c : pc + BitVec.ofNat 64 (4 * 14) + 4#64 = pc + BitVec.ofNat 64 (4 * 15) := by bv_omega
            rw [h3c]
            let rb16 : MachineRegs := { rb1 with x8 := 2#64, x0 := o, x1 := 0x81#64, x2 := 0x7fffffff#64 }
            let rb17 : MachineRegs := { rb1 with x0 := o, x1 := 0x81#64, x2 := 0x7fffffff#64, x8 := 0x62#64 }
            have heval15 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 15)) 0x12b00002#32 rb14 =
                some (pc + BitVec.ofNat 64 (4 * 16), rb16) := by
              dsimp only [evalPureWord?]
              rw [show Arm64.decode 0x12b00002#32 = some (.moveWide .W32 .MOVN .x2 0x8000#16 16) by decide]
              have hnext : pc + BitVec.ofNat 64 (4 * 15) + 4#64 = pc + BitVec.ofNat 64 (4 * 16) := by bv_omega
              simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
                MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb16, rb14, hnext]
            have heval16 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 16)) 0x52800c48#32 rb16 =
                some (pc + BitVec.ofNat 64 (4 * 17), rb17) := by
              dsimp only [evalPureWord?]
              rw [show Arm64.decode 0x52800c48#32 = some (.moveWide .W32 .MOVZ .x8 0x62#16 0) by decide]
              have hnext : pc + BitVec.ofNat 64 (4 * 16) + 4#64 = pc + BitVec.ofNat 64 (4 * 17) := by bv_omega
              simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
                MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb17, rb16, hnext]
            have hw17 : codeWords (Extra := Extra) pc mtOnceCallWords ⊢
                codeWord (pc + BitVec.ofNat 64 (4 * 17)) svc0WordU :=
              codeWords_lookup 17 (by decide) rfl
            have hfutex_wake : rb17.x1.truncate 32 = FUTEX_WAKE_PRIVATE := by
              simp [rb17, FUTEX_WAKE_PRIVATE]
            mt_apply (wpStop_onceCall_pure_wand 15 halign (by decide) heval15); mt_frame; mt_intro _ hR16
            mt_apply (wpStop_onceCall_pure_wand 16 halign (by decide) heval16); mt_frame; mt_intro _ hR17
            mt_apply (wpStop_step_run_lc
              (wpOneStep_futex_wake_private (Extra := Extra) (prog := Program.pureMem)
                (stop := stop) (tid := tid) (E := E)
                (pc := pc + BitVec.ofNat 64 (4 * 17)) (uaddr := o) (rb := rb17)
                rfl (mod4_add_mul4 halign 17) rfl hfutex_wake rfl ho_align ho_va)
              (R := iprop(codeWords pc mtOnceCallWords ∗ erasedTrace ∗ exclMonAt tid none ∗
                ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
                Post ∗ F_init ∗ onceCallK stop tid E Post F_init rb))
              .rfl ?_)
            · mt_frame; mt_apply hw17; mt_exact hCd1
            · have h48 : pc + BitVec.ofNat 64 (4 * 17) + 4#64 = pc + 0x48#64 := by bv_omega
              rw [h48]
              mt_start as ⟨_, ⟨hRes, ⟨#hCd3, ⟨#hEr3, ⟨hEx3, ⟨hSt3, ⟨#hP3, ⟨hFn3, hKt3⟩⟩⟩⟩⟩⟩⟩⟩
              mt_cases hRes as ⟨%n, ⟨%hn, hRn⟩⟩
              mt_apply (onceCall_epilogue (Post := Post) (F_init := F_init) halign hsp16
                (rbE := { rb17 with x0 := BitVec.ofNat 64 n }) hsp1 hx20)
              mt_frame
      · mt_cases h2 as ⟨hPt2, _⟩
        mt_apply ((ptsTo32_exclusive o halfFrac 2#32 1#32).trans (BI.pure_elim' False.elim))
        mt_frame

/-- Main specification for `mt_once_call(o, init_fn)` (30 insns, 16B stack frame). -/
public theorem mt_once_call_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc o initFn : BitVec 64} {Pre Post F_init : MtIPropFor Extra} [Persistent Post]
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hsp16 : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = o) (hx1 : rb.x1 = initFn) (hstk : stkBs.length = 16)
    (hInit : ∀ (rb0 : MachineRegs) (r0 : ExclRes), rb0.sp = rb.sp - 16#64 →
      iprop(erasedTrace ∗ regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ Pre ∗ F_init ∗
            (∀ rb1 : MachineRegs, ⌜PreservesCalleeRegs rb0 rb1⌝ -∗ regsOwnAt tid rb1 -∗ exclMonAt tid none -∗
              Post -∗ F_init -∗ wpStop Program.pureMem stop tid E rb0.x30)) ⊢
        wpStop Program.pureMem stop tid E initFn) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtOnceCallWords ∗ CompiledOnceInv N o Pre Post ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 16#64) (.own 1) stkBs ∗ F_init ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 16⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes (rb.sp - 16#64) (.own 1) stkBs' -∗ Post -∗ F_init -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  unfold CompiledOnceInv
  mt_start as ⟨#hLse, ⟨#hC, ⟨⟨%hO, #hInv⟩, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨ho_align, ho_va⟩ := hO
  -- Insn 0 (`+0x00`): `stp x30, x19, [sp, #-0x10]!` (mints `£ 1`, clears `exclMon` to `none`)
  let rb1 : MachineRegs := { rb with sp := rb.sp - 16#64 }
  have hw0 : codeWords (Extra := Extra) pc mtOnceCallWords ⊢ codeWord pc 0xa9bf4ffe#32 :=
    codeWords_lookup 0 (by decide) (by bv_omega)
  mt_apply (wpStop_step_run_lc
    (wpOneStep_stp64_pre_sp (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (E := E) (pc := pc) (stkBs := stkBs) (rb := rb) (r := r) halign hsp16 hstk)
    (R := iprop(mtCpuLse ∗ codeWords pc mtOnceCallWords ∗ inv N.mask (onceBody o Pre Post) ∗ erasedTrace ∗
      F_init ∗ onceCallK stop tid E Post F_init rb)) .rfl ?_)
  · mt_frame; mt_apply hw0; mt_exact hC
  -- Insn 1 (`+0x04`): `ldar w8, [x0]` (`0x88dffc08`)
  have hdec1 : Arm64.decode 0x88dffc08#32 = some (.ldarStlr .W32 true .x0 .x8) := by decide
  have hea1 : rb1.readReg64 .x0 = o := by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb1, hx0]
  have hw1 : codeWords (Extra := Extra) pc mtOnceCallWords ⊢ codeWord (pc + 4#64) 0x88dffc08#32 :=
    codeWords_lookup 1 (by decide) (by bv_omega)
  mt_start as ⟨hLc0, ⟨⟨hR1, ⟨hSt1, hEx1⟩⟩, ⟨#hLse0, ⟨#hCd0, ⟨#hInv0, ⟨#hEr0, ⟨hF0, hK0⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_onceBody_ldar_later (Extra := Extra) (stop := stop) (tid := tid) (N := N) (E := E)
    (pc := pc + 4#64) (o := o) (word := 0x88dffc08#32) (rn := .x0) (Pre := Pre) (Post := Post)
    (L := iprop(emp))
    (mod4_add_mul4 halign 1) hsub ho_align hdec1 (by decide) hea1)
  mt_frame
  mt_splitl []
  · mt_apply hw1; mt_exact hCd0
  · mt_splitl []
    · mt_modintro; mt_frame
    · mt_split
      · -- Fast path miss (`v ≠ 2#32`): insns 2..7 (`cmp #2`, `b.eq` not taken, `mov`s, `casal`)
        mt_intro %v %hv2 _ hR2 _
        have h08 : pc + 4#64 + 4#64 = pc + BitVec.ofNat 64 (4 * 2) := by bv_omega
        rw [h08]
        let rb2 : MachineRegs := { rb with sp := rb.sp - 16#64, x8 := v.zeroExtend 64 }
        let rb3 : MachineRegs := { rb with sp := rb.sp - 16#64, x8 := v.zeroExtend 64, pstate := AtomSep.subPState v 2#32 }
        have heval2 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 2)) 0x7100091f#32 rb2 =
            some (pc + BitVec.ofNat 64 (4 * 2) + 4#64, rb3) :=
          eval_cmp_w8_imm _ rb2 v 0x7100091f#32 2#12 (by decide) rfl
        mt_apply (wpStop_onceCall_pure_wand 2 halign (by decide) heval2); mt_frame; mt_intro _ hR3
        have h0c : pc + BitVec.ofNat 64 (4 * 2) + 4#64 = pc + BitVec.ofNat 64 (4 * 3) := by bv_omega
        rw [h0c]
        have heval3 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 3)) 0x540001e0#32 rb3 =
            some (pc + BitVec.ofNat 64 (4 * 4), rb3) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x540001e0#32 = some (.bCond .EQ 60#64) by decide]
          have hnext : pc + BitVec.ofNat 64 (4 * 3) + 4#64 = pc + BitVec.ofNat 64 (4 * 4) := by bv_omega
          have hbf : (v == 2#32) = false := beq_eq_false_iff_ne.mpr hv2
          simp [isPureRegInstr, AtomSep.evalPureInstr?, ConditionHolds, rb3, hbf, hnext]
        let rb4 : MachineRegs := { rb with sp := rb.sp - 16#64, pstate := AtomSep.subPState v 2#32, x8 := 0#64 }
        let rb5 : MachineRegs := { rb with sp := rb.sp - 16#64, pstate := AtomSep.subPState v 2#32, x8 := 0#64, x9 := 1#64 }
        let rb6 : MachineRegs := { rb with sp := rb.sp - 16#64, pstate := AtomSep.subPState v 2#32, x8 := 0#64, x9 := 1#64, x19 := o }
        have heval4 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 4)) 0x2a1f03e8#32 rb3 =
            some (pc + BitVec.ofNat 64 (4 * 5), rb4) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x2a1f03e8#32 = some (.logicalShift .W32 .ORR .x8 .xzr .xzr .LSL 0) by decide]
          have hnext : pc + BitVec.ofNat 64 (4 * 4) + 4#64 = pc + BitVec.ofNat 64 (4 * 5) := by bv_omega
          simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
            Arm64.shiftVal, shift32, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
            MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, 
            MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb4, rb3, hnext]
        have heval5 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 5)) 0x52800029#32 rb4 =
            some (pc + BitVec.ofNat 64 (4 * 6), rb5) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x52800029#32 = some (.moveWide .W32 .MOVZ .x9 1#16 0) by decide]
          have hnext : pc + BitVec.ofNat 64 (4 * 5) + 4#64 = pc + BitVec.ofNat 64 (4 * 6) := by bv_omega
          simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
            MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb5, rb4, hnext]
        have heval6 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 6)) 0xaa0003f3#32 rb5 =
            some (pc + BitVec.ofNat 64 (4 * 7), rb6) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0xaa0003f3#32 = some (.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0) by decide]
          have hnext : pc + BitVec.ofNat 64 (4 * 6) + 4#64 = pc + BitVec.ofNat 64 (4 * 7) := by bv_omega
          simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
            Arm64.shiftVal, shift64, AtomSep.evalLogicalPure, AtomSep.applyOptPState, BitVec.zero_or,
            MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
            MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
            rb6, rb5, hx0, hnext]
        mt_apply (wpStop_onceCall_pure_wand 3 halign (by decide) heval3); mt_frame; mt_intro _ hR3'
        mt_apply (wpStop_onceCall_pure_wand 4 halign (by decide) heval4); mt_frame; mt_intro _ hR4
        mt_apply (wpStop_onceCall_pure_wand 5 halign (by decide) heval5); mt_frame; mt_intro _ hR5
        mt_apply (wpStop_onceCall_pure_wand 6 halign (by decide) heval6); mt_frame; mt_intro hLc7 hR6
        -- Insn 7 (`+0x1c`): `casal w8, w9, [x0]` (`0x88e8fc09`)
        have hdec7 : Arm64.decode 0x88e8fc09#32 = some (.cas .W32 true true .x8 .x0 .x9) := by decide
        have hea7 : rb6.readReg64 .x0 = o := by
          simp [MachineRegs.readReg64, MachineRegs.readGpr, rb6, hx0]
        have hw8_7 : (rb6.readReg64 .x8).truncate 32 = 0#32 := by
          simp [MachineRegs.readReg64, MachineRegs.readGpr, rb6]
        have hw9_7 : (rb6.readReg64 .x9).truncate 32 = 1#32 := by
          simp [MachineRegs.readReg64, MachineRegs.readGpr, rb6]
        have hw7 : codeWords (Extra := Extra) pc mtOnceCallWords ⊢
            codeWord (pc + BitVec.ofNat 64 (4 * 7)) 0x88e8fc09#32 :=
          codeWords_lookup 7 (by decide) rfl
        -- Common loser continuation after failed `casal` returning `old ≠ 0#32`
        have hLoser : ∀ (old : BitVec 32), old ≠ 0#32 →
            iprop((£ 1 : MtIPropFor Extra) ∗ codeWords pc mtOnceCallWords ∗
                  inv N.mask (onceBody o Pre Post) ∗ erasedTrace ∗
                  regsOwnAt tid { rb with sp := rb.sp - 16#64, pstate := AtomSep.subPState v 2#32, x8 := old.zeroExtend 64, x9 := 1#64, x19 := o } ∗ exclMonAt tid none ∗
                  ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
                  F_init ∗ onceCallK stop tid E Post F_init rb) ⊢
              wpStop Program.pureMem stop tid E (pc + BitVec.ofNat 64 (4 * 7) + 4#64) := by
          intro old hne0
          have h20 : pc + BitVec.ofNat 64 (4 * 7) + 4#64 = pc + BitVec.ofNat 64 (4 * 8) := by bv_omega
          rw [h20]
          let rb8 : MachineRegs := { rb with sp := rb.sp - 16#64, pstate := AtomSep.subPState v 2#32, x8 := old.zeroExtend 64, x9 := 1#64, x19 := o }
          let rb9 : MachineRegs := { rb with sp := rb.sp - 16#64, x8 := old.zeroExtend 64, x9 := 1#64, x19 := o, pstate := AtomSep.subPState old 0#32 }
          have heval8 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 8)) 0x7100011f#32 rb8 =
              some (pc + BitVec.ofNat 64 (4 * 8) + 4#64, rb9) :=
            eval_cmp_w8_imm _ rb8 old 0x7100011f#32 0#12 (by decide) rfl
          have heval9 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 9)) 0x54000161#32 rb9 =
              some (pc + 0x50#64, rb9) := by
            dsimp only [evalPureWord?]
            rw [show Arm64.decode 0x54000161#32 = some (.bCond .NE 44#64) by decide]
            have hdest : pc + BitVec.ofNat 64 (4 * 9) + 44#64 = pc + 0x50#64 := by bv_omega
            have hbf : (old == 0#32) = false := beq_eq_false_iff_ne.mpr hne0
            simp [isPureRegInstr, AtomSep.evalPureInstr?, ConditionHolds, rb9, hbf, hdest]
          mt_start as ⟨_, ⟨#hCdL, ⟨#hInvL, ⟨#hErL, ⟨hR8, ⟨hExL, ⟨hStL, ⟨hFL, hKL⟩⟩⟩⟩⟩⟩⟩⟩
          mt_apply (wpStop_onceCall_pure_wand 8 halign (by decide) heval8); mt_frame; mt_intro _ hR9
          have h24 : pc + BitVec.ofNat 64 (4 * 8) + 4#64 = pc + BitVec.ofNat 64 (4 * 9) := by bv_omega
          rw [h24]
          mt_apply (wpStop_onceCall_pure_wand 9 halign (by decide) heval9); mt_frame; mt_intro hLc9 hR9'
          have hLoop := onceCall_wait_loop (Extra := Extra) (stop := stop) (tid := tid) (N := N) (E := E)
            (pc := pc) (o := o) (Pre := Pre) (Post := Post) (F_init := F_init) (rb := rb)
            halign hsub hsp16 ho_align ho_va
          have hL9 : rb9.sp = rb.sp - 16#64 ∧ rb9.x19 = o ∧ PreservesX20to29 rb rb9 :=
            ⟨rfl, rfl, PreservesX20to29.refl rb⟩
          have h2 : iprop(codeWords (Extra := Extra) pc mtOnceCallWords ∗
              inv N.mask (onceBody o Pre Post) ∗ erasedTrace) ⊢
              iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb9 -∗ exclMonAt tid none -∗
                ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) -∗
                F_init -∗ onceCallK stop tid E Post F_init rb -∗
                wpStop Program.pureMem stop tid E (pc + 0x50#64)) :=
            (hLoop.trans (BI.forall_elim rb9)).trans (BI.forall_elim hL9)
          mt_apply (BI.wand_elim (BI.wand_elim (BI.wand_elim (BI.wand_elim (BI.wand_elim (BI.wand_elim h2))))))
          mt_frame
        -- Open invariant for `casal w8, w9, [x0]`
        mt_apply (wpStop_step_inv_lc hsub
          (R := iprop(mtCpuLse ∗ codeWords pc mtOnceCallWords ∗ inv N.mask (onceBody o Pre Post) ∗
            erasedTrace ∗ regsOwnAt tid rb6 ∗ exclMonAt tid none ∗
            ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
            F_init ∗ onceCallK stop tid E Post F_init rb)) .rfl ?_)
        · mt_frame
        · mt_start as ⟨hBody, ⟨#hLseCas, ⟨#hCd, ⟨#hInvCas, ⟨#hE, ⟨hRg, ⟨hEx0, ⟨hSt, ⟨hFn, hKt⟩⟩⟩⟩⟩⟩⟩⟩⟩
          dsimp only [onceBody]
          mt_cases hBody as (h0 | h12)
          · -- Case 0: Winner! `CASAL 0 → 1`, splits `1` into `halfFrac ∗ halfFrac`, runs `blr x1`!
            mt_cases h0 as ⟨hPt0, hPre⟩
            mt_apply (wpOneStepModeStop_div_run_of_tot
              (wpOneStep_once_cas01 (mod4_add_mul4 halign 7) hea7 hw8_7 hw9_7 ho_align)
              (R := iprop(Pre ∗ codeWords pc mtOnceCallWords ∗ inv N.mask (onceBody o Pre Post) ∗
                erasedTrace ∗
                ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
                F_init ∗ onceCallK stop tid E Post F_init rb))
              .rfl ?_)
            · mt_frame; mt_apply hw7; mt_exact hCd
            · rw [threadContOf_runnable]
              refine (BI.sep_mono .rfl (BI.sep_mono (BI.sep_mono .rfl (BI.sep_mono (ptsTo32_split_half o 1#32) .rfl)) .rfl)).trans ?_
              mt_start as ⟨_, ⟨⟨hR8, ⟨⟨hHInv, hHWinner⟩, hEx8⟩⟩, ⟨hPre1, ⟨#hCdW, ⟨#hInvW, ⟨#hErW, ⟨hStW, ⟨hFW, hKW⟩⟩⟩⟩⟩⟩⟩⟩
              mt_modintro
              mt_splitl [hHInv]
              · mt_apply BI.or_intro_r; mt_apply BI.or_intro_l; mt_exact hHInv
              · -- Insns 8..10: `cmp w8, #0` (Z=1), `b.ne +0x50` (not taken), `blr x1`!
                have h20 : pc + BitVec.ofNat 64 (4 * 7) + 4#64 = pc + BitVec.ofNat 64 (4 * 8) := by bv_omega
                rw [h20]
                let rb8 : MachineRegs := { rb with sp := rb.sp - 16#64, pstate := AtomSep.subPState v 2#32, x8 := (0#32 : BitVec 32).zeroExtend 64, x9 := 1#64, x19 := o }
                let rb9 : MachineRegs := { rb with sp := rb.sp - 16#64, x8 := (0#32 : BitVec 32).zeroExtend 64, x9 := 1#64, x19 := o, pstate := AtomSep.subPState 0#32 0#32 }
                let rb0 : MachineRegs := { rb with sp := rb.sp - 16#64, x8 := (0#32 : BitVec 32).zeroExtend 64, x9 := 1#64, x19 := o, pstate := AtomSep.subPState 0#32 0#32, x30 := pc + 0x2c#64 }
                have heval8 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 8)) 0x7100011f#32 rb8 =
                    some (pc + BitVec.ofNat 64 (4 * 8) + 4#64, rb9) :=
                  eval_cmp_w8_imm _ rb8 0#32 0x7100011f#32 0#12 (by decide) rfl
                have heval9 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 9)) 0x54000161#32 rb9 =
                    some (pc + BitVec.ofNat 64 (4 * 10), rb9) := by
                  dsimp only [evalPureWord?]
                  rw [show Arm64.decode 0x54000161#32 = some (.bCond .NE 44#64) by decide]
                  have hnext : pc + BitVec.ofNat 64 (4 * 9) + 4#64 = pc + BitVec.ofNat 64 (4 * 10) := by bv_omega
                  simp [isPureRegInstr, AtomSep.evalPureInstr?, ConditionHolds, rb9, hnext]
                have heval10 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 10)) 0xd63f0020#32 rb9 =
                    some (initFn, rb0) := by
                  dsimp only [evalPureWord?]
                  rw [show Arm64.decode 0xd63f0020#32 = some (.blr .x1) by decide]
                  have h2c : pc + BitVec.ofNat 64 (4 * 10) + 4#64 = pc + 0x2c#64 := by bv_omega
                  simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr,
                    MachineRegs.writeReg64, MachineRegs.writeGpr, rb0, rb9, hx1, h2c]
                mt_apply (wpStop_onceCall_pure_wand 8 halign (by decide) heval8); mt_frame; mt_intro _ hR9
                have h24 : pc + BitVec.ofNat 64 (4 * 8) + 4#64 = pc + BitVec.ofNat 64 (4 * 9) := by bv_omega
                rw [h24]
                mt_apply (wpStop_onceCall_pure_wand 9 halign (by decide) heval9); mt_frame; mt_intro _ hR9'
                mt_apply (wpStop_onceCall_pure_wand 10 halign (by decide) heval10); mt_frame; mt_intro _ hR0
                mt_apply (hInit rb0 none rfl)
                mt_frame
                mt_intro %rb1 %hcal1 hR1 hEx1 hPost1 hF1
                have hsp1 : rb1.sp = rb.sp - 16#64 := hcal1.sp_eq
                have hx19_1 : rb1.x19 = o := hcal1.x19_eq
                have hx20_0 : PreservesX20to29 rb rb0 := PreservesX20to29.refl rb
                have hx20_1 : PreservesX20to29 rb rb1 := hx20_0.trans (PreservesX20to29.of_callee hcal1)
                mt_apply (onceCall_winner_complete (Pre := Pre) (Post := Post) (F_init := F_init)
                  halign hsub hsp16 ho_align ho_va hsp1 hx19_1 hx20_1)
                mt_frame
          · mt_cases h12 as (h1 | h2)
            · -- Case 1: Failed `CASAL` on `halfFrac` (`1#32 ≠ 0#32`) -> loser wait loop!
              mt_apply (wpOneStepModeStop_div_run_of_tot
                (wpOneStep_cas32_fail (Extra := Extra) (prog := Program.pureMem) (stop := stop)
                  (tid := tid) (E := E \ N.mask) (old := 1#32) (q := Iris.Qp.half 1) (r := none)
                  (mod4_add_mul4 halign 7) hdec7 (by decide) hea7 ho_align (by rw [hw8_7]; decide))
                (R := iprop(codeWords pc mtOnceCallWords ∗ inv N.mask (onceBody o Pre Post) ∗
                  erasedTrace ∗
                  ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
                  F_init ∗ onceCallK stop tid E Post F_init rb))
                .rfl ?_)
              · mt_frame; mt_apply hw7; mt_exact hCd
              · rw [threadContOf_runnable, writeReg_w32_x8_eq]
                mt_start as ⟨hLc8, ⟨⟨hR8, ⟨hEx8, hPt1⟩⟩, ⟨#hCdL, ⟨#hInvL, ⟨#hErL, ⟨hStL, ⟨hFL, hKL⟩⟩⟩⟩⟩⟩⟩
                mt_modintro
                mt_splitl [hPt1]
                · mt_apply BI.or_intro_r; mt_apply BI.or_intro_l; mt_exact hPt1
                · mt_apply (hLoser 1#32 (by decide)); mt_frame
            · -- Case 2: Failed `CASAL` on `.own 1` (`2#32 ≠ 0#32`) -> loser wait loop!
              mt_cases h2 as ⟨hPt2, hPost2⟩
              mt_apply (wpOneStepModeStop_div_run_of_tot
                (wpOneStep_cas32_fail (Extra := Extra) (prog := Program.pureMem) (stop := stop)
                  (tid := tid) (E := E \ N.mask) (old := 2#32) (q := 1) (r := none)
                  (mod4_add_mul4 halign 7) hdec7 (by decide) hea7 ho_align (by rw [hw8_7]; decide))
                (R := iprop(Post ∗ codeWords pc mtOnceCallWords ∗ inv N.mask (onceBody o Pre Post) ∗
                  erasedTrace ∗
                  ptsToBytes (rb.sp - 16#64) (.own 1) (leBytes64 rb.x30 ++ leBytes64 rb.x19) ∗
                  F_init ∗ onceCallK stop tid E Post F_init rb))
                .rfl ?_)
              · mt_frame; mt_apply hw7; mt_exact hCd
              · rw [threadContOf_runnable, writeReg_w32_x8_eq]
                mt_start as ⟨hLc8, ⟨⟨hR8, ⟨hEx8, hPt2'⟩⟩, ⟨hPost2', ⟨#hCdL, ⟨#hInvL, ⟨#hErL, ⟨hStL, ⟨hFL, hKL⟩⟩⟩⟩⟩⟩⟩⟩
                mt_modintro
                mt_splitl [hPt2', hPost2']
                · mt_apply BI.or_intro_r; mt_apply BI.or_intro_r; mt_frame
                · mt_apply (hLoser 2#32 (by decide)); mt_frame
      · -- Fast path hit (`v = 2#32`): `cmp #2`, `b.eq +0x48` -> epilogue!
        mt_intro _ #hPost hR2 _
        have h08 : pc + 4#64 + 4#64 = pc + BitVec.ofNat 64 (4 * 2) := by bv_omega
        rw [h08]
        let rb2 : MachineRegs := { rb1 with x8 := (2#32 : BitVec 32).zeroExtend 64 }
        let rb3 : MachineRegs := { rb2 with pstate := AtomSep.subPState 2#32 2#32 }
        have heval2 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 2)) 0x7100091f#32 rb2 =
            some (pc + BitVec.ofNat 64 (4 * 2) + 4#64, rb3) :=
          eval_cmp_w8_imm _ rb2 2#32 0x7100091f#32 2#12 (by decide) rfl
        mt_apply (wpStop_onceCall_pure_wand 2 halign (by decide) heval2); mt_frame; mt_intro _ hR3
        have h0c : pc + BitVec.ofNat 64 (4 * 2) + 4#64 = pc + BitVec.ofNat 64 (4 * 3) := by bv_omega
        rw [h0c]
        have heval3 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 3)) 0x540001e0#32 rb3 =
            some (pc + 0x48#64, rb3) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x540001e0#32 = some (.bCond .EQ 60#64) by decide]
          have hdest : pc + BitVec.ofNat 64 (4 * 3) + 60#64 = pc + 0x48#64 := by bv_omega
          simp [isPureRegInstr, AtomSep.evalPureInstr?, ConditionHolds, rb3, hdest]
        mt_apply (wpStop_onceCall_pure_wand 3 halign (by decide) heval3); mt_frame; mt_intro _ hR3'
        mt_apply (onceCall_epilogue (Post := Post) (F_init := F_init) halign hsp16
          (rbE := rb3) rfl (PreservesX20to29.refl rb))
        mt_frame

end CaseStudies.MiniThreadRT.Proofs.Runtime
