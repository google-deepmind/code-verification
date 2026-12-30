/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.Wp
public import X86.Trusted.Process.Semantics
import Iris.BI.DerivedLaws
import Iris.Instances.UPred.Instance

/-!
# Step-Indexed Multi-Threaded Adequacy for Iris-x86-64 (`ProofLib.X86.Concurrent.Adequacy`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Arm64` imports,
  zero Iris in the TCB).
- **Purpose**: Bridges the step-indexed Iris-x86-64 multi-threaded SC weakest precondition
  (`ProofLib.X86.Concurrent.Wp`, polymorphic over user-extensible cameras `{Extra : ExtraGF}`)
  down to the trusted x86-64 Linux operational semantics (`X86.Trusted.Process.Semantics`):
  1. Initial global resource builder (`initX86MtResDq`, `initX86MtRes`, `initX86MtResDq_validN`,
     `ownM_initX86MtResDq_entails`) leaving slots `n + 6` free for arbitrary `Extra` ghost cameras.
  2. Step-indexed thread-pool adequacy (`threadPoolWp`, `mt_wp_adequacy_step`,
     `mt_wp_adequacy_steps`) preserving `MtStateInterpStop` across every `X86.Process.MtStep`
     transition (`exec`, `exec_nondet`, `exec_svc`, `halt_unmapped`, `futex_spurious_wake`,
     `futex_deadlock_stutter`) and minting `£ 1` per runnable step via `lc_alloc`.
  3. Top-level adequacy theorems:
     - `mt_wpStop_adequacy` (general stopping predicate + `always` invariant),
     - `mt_wp_adequacy_processPartialRunsTo` (`X86.Process.ProcessPartialRunsTo`),
     - `mt_wp_adequacy_elfPartialRunsTo` (`X86.Process.ElfPartialRunsTo` universally quantified
       over `cpu` satisfying `cpuPre`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open AsmCore AsmCore.Process X86 X86.Process X86.World
open AtomSep (DiscreteVal)
open Iris Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA View

private theorem execStatus_beq_running : (ExecStatus.Running == ExecStatus.Running) = true := rfl

/-! ## 0. Small BI Rearrangement Helpers -/

private theorem sep_feed_lc {Extra : ExtraGF}
    (Q W E L C R : X86MtIPropFor Extra) :
    iprop((C -∗ Q) ∗ (W ∗ E ∗ (L ∗ C) ∗ R)) ⊢
      iprop(W ∗ E ∗ L ∗ Q ∗ R) := by
  calc iprop((C -∗ Q) ∗ (W ∗ (E ∗ ((L ∗ C) ∗ R))))
      ⊢ iprop((C -∗ Q) ∗ (W ∗ (E ∗ (L ∗ (C ∗ R))))) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
    _ ⊢ iprop((C -∗ Q) ∗ ((W ∗ E) ∗ (L ∗ (C ∗ R)))) :=
        Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
    _ ⊢ iprop((C -∗ Q) ∗ (((W ∗ E) ∗ L) ∗ (C ∗ R))) :=
        Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
    _ ⊢ iprop((((W ∗ E) ∗ L) ∗ (C ∗ R)) ∗ (C -∗ Q)) := Iris.BI.sep_comm.mp
    _ ⊢ iprop(((W ∗ E) ∗ L) ∗ ((C ∗ R) ∗ (C -∗ Q))) := Iris.BI.sep_assoc.mp
    _ ⊢ iprop(((W ∗ E) ∗ L) ∗ ((C -∗ Q) ∗ (C ∗ R))) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
    _ ⊢ iprop(((W ∗ E) ∗ L) ∗ (((C -∗ Q) ∗ C) ∗ R)) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
    _ ⊢ iprop(((W ∗ E) ∗ L) ∗ (Q ∗ R)) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)
    _ ⊢ iprop((W ∗ E) ∗ (L ∗ (Q ∗ R))) := Iris.BI.sep_assoc.mp
    _ ⊢ iprop(W ∗ (E ∗ (L ∗ (Q ∗ R)))) := Iris.BI.sep_assoc.mp

private theorem later_strip_holds {Extra : ExtraGF}
    {P Q : X86MtIPropFor Extra} {n : Nat}
    {x : ValidAt (IResUR (X86MtGF Extra)) (n + 1)}
    (h : iprop(▷ P ∗ Q) (n + 1) x) :
    iprop(P ∗ Q) n ⟨x.val, ORA.validN_of_le (Nat.le_succ n) x.property⟩ := by
  rcases h with ⟨a, b, hord, hP, hQ⟩
  exact ⟨a, b, ORA.ordN_of_ordN_succ hord,
    hP n (Nat.lt_succ_self n),
    Q.mono hQ (ORA.ordN_refl _) (Nat.le_succ n)⟩

private theorem opt_none_op_r {α : Type _} [ORA α] (x : Option α) :
    x • (none : Option α) = x := by
  cases x <;> rfl

/-! ## 1. Initial Global Resource Builder (`initX86MtResDq`, `initX86MtRes`) -/

/-- Initial Iris global resource for x86-64 SC concurrency:
    - Slots `0, 1, 3`: empty invariant table + full masks `⊤` + `lcAuth k`.
    - Slot `2`: `●V ms0 • ◯V f0` (`X86MtMachineUR`).
    - Slot `4`: `spawnAuth false • spawnSingle dq` (`SpawnUR`).
    - Slots `5` and `n + 6`: empty `GenMap.empty` (free for dynamic ghost heap and arbitrary
      user-registered `Extra` cameras via `ownInG_alloc`). -/
def initX86MtResDq {Extra : ExtraGF}
    (g0 : GhostMtState) (f0 : X86MtMachineFrag) (k : Nat) (dq : DFrac) :
    IResUR (X86MtGF Extra) :=
  (((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
     (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
      resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
    resAt (Extra := Extra) 3 LcGName (lcAuth k)) •
   (resAt (Extra := Extra) 2 MachineGName
      ((●V (DiscreteVal.mk g0) : X86MtMachineUR) • (◯V f0 : X86MtMachineUR)) •
    resAt (Extra := Extra) 4 SpawnGName (spawnAuth false • spawnSingle dq)))

/-- Initial Iris global resource with full `singleThread (.own 1)` ownership. -/
abbrev initX86MtRes {Extra : ExtraGF}
    (g0 : GhostMtState) (f0 : X86MtMachineFrag) (k : Nat) :
    IResUR (X86MtGF Extra) :=
  initX86MtResDq g0 f0 k (.own 1)

theorem initX86MtResDq_validN {Extra : ExtraGF}
    {g0 : GhostMtState} {f0 : X86MtMachineFrag} {k : Nat} {dq : DFrac}
    (hrel : X86MtMachineRelProp g0 f0) (hdq : ✓ dq) (n : Nat) :
    ✓{n} initX86MtResDq (Extra := Extra) g0 f0 k dq := by
  let wsatLc : IResUR (X86MtGF Extra) :=
    (resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
     (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
      resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
    resAt (Extra := Extra) 3 LcGName (lcAuth k)
  have hwsat : ∀ j g, ✓{n} ((wsatLc j).car g) :=
    (ORA.valid_iff_validN.mp (wsat_empty_lc_valid (Extra := Extra) k)) n
  have hwsat_none : ∀ j g, j ≠ 0 → j ≠ 1 → j ≠ 3 → (wsatLc j).car g = none := by
    intro j g h0 h1 h3
    change (((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) j).car g •
      ((resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) j).car g •
       (resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤) j).car g)) •
      (resAt (Extra := Extra) 3 LcGName (lcAuth k) j).car g) = none
    rw [resAt_apply_ne_slot h0, resAt_apply_ne_slot h1, resAt_apply_ne_slot h1,
        resAt_apply_ne_slot h3]
    rfl
  intro j g
  change ✓{n}
    (((wsatLc j).car g) •
     (((resAt (Extra := Extra) 2 MachineGName
          ((●V (DiscreteVal.mk g0) : X86MtMachineUR) • (◯V f0 : X86MtMachineUR)) j).car g) •
      ((resAt (Extra := Extra) 4 SpawnGName (spawnAuth false • spawnSingle dq) j).car g)))
  by_cases hj2 : j = 2
  · subst hj2
    rw [hwsat_none 2 g (by decide) (by decide) (by decide),
        resAt_apply_ne_slot (by decide : (2 : GType) ≠ 4), opt_none_op_r]
    by_cases hg : g = MachineGName
    · subst hg
      rw [resAt_apply_eq]
      change ✓{n} ((●V (DiscreteVal.mk g0) : X86MtMachineUR) • (◯V f0 : X86MtMachineUR))
      exact (View.auth_one_op_frag_validN_iff (R := X86MtMachineViewRel)).mpr hrel
    · rw [resAt_apply_ne_gname 2 hg]; trivial
  · by_cases hj4 : j = 4
    · subst hj4
      rw [hwsat_none 4 g (by decide) (by decide) (by decide),
          resAt_apply_ne_slot (by decide : (4 : GType) ≠ 2)]
      by_cases hg : g = SpawnGName
      · subst hg
        rw [resAt_apply_eq]
        change ✓{n} (spawnAuth false • spawnSingle dq)
        exact (spawnAuth_false_single_valid hdq).validN
      · rw [resAt_apply_ne_gname 4 hg]; trivial
    · rw [resAt_apply_ne_slot hj2, resAt_apply_ne_slot hj4]
      change ✓{n} (((wsatLc j).car g) • (none : Option _))
      rw [opt_none_op_r]
      exact hwsat j g

theorem ownM_initX86MtResDq_entails {Extra : ExtraGF}
    (g0 : GhostMtState) (f0 : X86MtMachineFrag) (k : Nat) (dq : DFrac) :
    (UPred.ownM (M := IResUR (X86MtGF Extra)) (initX86MtResDq g0 f0 k dq) : X86MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k ∗
            ownMtStateAuth g0 ∗ ownSpawnAuth false ∗ ownMtFrag f0 ∗ singleThread dq) := by
  unfold initX86MtResDq
  refine (UPred.ownM_op _ _).mp.trans ?_
  refine (Iris.BI.sep_mono (wsat_empty_with_mask_lc k) (UPred.ownM_op _ _).mp).trans ?_
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono
    (ownM_resAt_machine_to_auth_frag g0 f0)
    (ownM_resAt_spawn_to_auth_single false dq))).trans ?_
  have hre : ∀ A F B S : X86MtIPropFor Extra,
      iprop((A ∗ F) ∗ (B ∗ S)) ⊢ iprop(A ∗ B ∗ F ∗ S) := fun _ _ _ _ =>
    Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)))
  refine (Iris.BI.sep_mono .rfl (hre _ _ _ _)).trans ?_
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)

/-! ## 2. Thread Pool & `MtStep` Structural Lemmas -/

/-- Separating conjunction of `threadCont (wpStopCarrier ...) g t ⊤` over `1 ≤ t ≤ k`. -/
def threadPoolWp {Extra : ExtraGF}
    (prog : X86.Program)
    (stop always : MtState → List X86.Effect → Prop)
    (cpuPre : CpuProfile → Prop)
    (g : GhostMtState) : Nat → X86MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 =>
    iprop(threadPoolWp prog stop always cpuPre g k ∗
          threadCont (wpStopCarrier prog stop always cpuPre) g (k + 1) ⊤)

/-- Thread-pool separating conjunction over `1 ≤ t ≤ k` skipping thread `skip`. -/
private def threadPoolWpSkip {Extra : ExtraGF}
    (prog : X86.Program)
    (stop always : MtState → List X86.Effect → Prop)
    (cpuPre : CpuProfile → Prop)
    (g : GhostMtState) (skip : Tid) : Nat → X86MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 =>
    iprop(threadPoolWpSkip prog stop always cpuPre g skip k ∗
      (if k + 1 = skip then (iprop(emp) : X86MtIPropFor Extra)
       else threadCont (wpStopCarrier prog stop always cpuPre) g (k + 1) ⊤))

private theorem threadPoolWpSkip_eq_of_lt {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {g : GhostMtState} {skip k : Nat} (hlt : k < skip) :
    threadPoolWpSkip (Extra := Extra) prog stop always cpuPre g skip k =
      threadPoolWp prog stop always cpuPre g k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hne : m + 1 ≠ skip := by omega
    change iprop(threadPoolWpSkip prog stop always cpuPre g skip m ∗
        (if m + 1 = skip then (iprop(emp) : X86MtIPropFor Extra)
         else threadCont (wpStopCarrier prog stop always cpuPre) g (m + 1) ⊤)) =
      iprop(threadPoolWp prog stop always cpuPre g m ∗
        threadCont (wpStopCarrier prog stop always cpuPre) g (m + 1) ⊤)
    rw [ih (by omega), ite_eq_right (fun h => absurd h hne)]

private theorem threadPoolWp_split {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {g : GhostMtState} {k tid : Nat}
    (h1 : 1 ≤ tid) (hle : tid ≤ k) :
    threadPoolWp (Extra := Extra) prog stop always cpuPre g k ⊣⊢
      iprop(threadCont (wpStopCarrier prog stop always cpuPre) g tid ⊤ ∗
            threadPoolWpSkip prog stop always cpuPre g tid k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    change iprop(threadPoolWp prog stop always cpuPre g m ∗
        threadCont (wpStopCarrier prog stop always cpuPre) g (m + 1) ⊤) ⊣⊢
      iprop(threadCont (wpStopCarrier prog stop always cpuPre) g tid ⊤ ∗
        (threadPoolWpSkip prog stop always cpuPre g tid m ∗
          (if m + 1 = tid then (iprop(emp) : X86MtIPropFor Extra)
           else threadCont (wpStopCarrier prog stop always cpuPre) g (m + 1) ⊤)))
    by_cases heq : m + 1 = tid
    · subst heq
      simp only [↓reduceIte, threadPoolWpSkip_eq_of_lt (Nat.lt_succ_self m)]
      exact ⟨Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr),
             (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp).trans Iris.BI.sep_comm.mp⟩
    · simp only [heq, ↓reduceIte]
      have hih := ih (by omega)
      exact ⟨(Iris.BI.sep_mono hih.1 .rfl).trans Iris.BI.sep_assoc.mp,
             Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono hih.2 .rfl)⟩

private theorem threadPoolWpSkip_congr {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {g1 g2 : GhostMtState} {skip k : Nat}
    (heq : ∀ t, 1 ≤ t → t ≤ k → t ≠ skip → threadNext g1 t = threadNext g2 t) :
    threadPoolWpSkip (Extra := Extra) prog stop always cpuPre g1 skip k =
      threadPoolWpSkip prog stop always cpuPre g2 skip k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change iprop(threadPoolWpSkip prog stop always cpuPre g1 skip m ∗
        (if m + 1 = skip then (iprop(emp) : X86MtIPropFor Extra)
         else threadCont (wpStopCarrier prog stop always cpuPre) g1 (m + 1) ⊤)) =
      iprop(threadPoolWpSkip prog stop always cpuPre g2 skip m ∗
        (if m + 1 = skip then (iprop(emp) : X86MtIPropFor Extra)
         else threadCont (wpStopCarrier prog stop always cpuPre) g2 (m + 1) ⊤))
    rw [ih (fun t h1 hle hne => heq t h1 (Nat.le_succ_of_le hle) hne)]
    by_cases hskip : m + 1 = skip
    · simp [hskip]
    · simp only [hskip, ↓reduceIte]
      have hpc := heq (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) hskip
      rw [threadCont_eq, threadCont_eq, hpc]

private theorem threadPoolWpSkip_step_woken {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {g g' : GhostMtState} {tid k : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ k → t ≠ tid →
      iprop(threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g t ⊤ ∗
            wokenRegOfThread g g' tid t) ⊢
        threadCont (wpStopCarrier prog stop always cpuPre) g' t ⊤) :
    iprop(threadPoolWpSkip (Extra := Extra) prog stop always cpuPre g tid k ∗
          wokenRegsPool g g' tid k) ⊢
      threadPoolWpSkip prog stop always cpuPre g' tid k := by
  induction k with
  | zero => exact Iris.BI.sep_elim_left
  | succ m ih =>
    rw [wokenRegsPool_succ]
    change iprop((threadPoolWpSkip prog stop always cpuPre g tid m ∗
        (if m + 1 = tid then (iprop(emp) : X86MtIPropFor Extra)
         else threadCont (wpStopCarrier prog stop always cpuPre) g (m + 1) ⊤)) ∗
        (wokenRegsPool g g' tid m ∗ wokenRegOfThread g g' tid (m + 1))) ⊢
      iprop(threadPoolWpSkip prog stop always cpuPre g' tid m ∗
        (if m + 1 = tid then (iprop(emp) : X86MtIPropFor Extra)
         else threadCont (wpStopCarrier prog stop always cpuPre) g' (m + 1) ⊤))
    have hre : ∀ A B C D : X86MtIPropFor Extra, iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((A ∗ C) ∗ (B ∗ D)) :=
      fun _ _ _ _ =>
        Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl
          (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
          Iris.BI.sep_assoc.mpr)
    refine (hre _ _ _ _).trans (Iris.BI.sep_mono (ih fun t h1 hle hne =>
      h t h1 (Nat.le_succ_of_le hle) hne) ?_)
    by_cases heq : m + 1 = tid
    · simp only [heq, ↓reduceIte]; exact Iris.BI.sep_elim_left
    · simp only [heq, ↓reduceIte]
      exact h (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) heq

private theorem mtStep_has_thread {prog : X86.Program} {ms ms' : MtState} {tid : Tid}
    (hstep : MtStep prog ms tid ms') :
    ms.shared.groupExit = none ∧ ∃ ts, ms.threads tid = some ts ∧ ts.status = .Running := by
  cases hstep with
  | exec hp ht hr => exact ⟨hp, _, ht, hr⟩
  | exec_nondet hp ht hr => exact ⟨hp, _, ht, hr⟩
  | exec_svc hp ht hr => exact ⟨hp, _, ht, hr⟩
  | halt_unmapped hp ht hr => exact ⟨hp, _, ht, hr⟩
  | futex_spurious_wake hp ht hr => exact ⟨hp, _, ht, hr⟩
  | futex_deadlock_stutter hp ht hr => exact ⟨hp, _, ht, hr⟩

private theorem threadNext_eq_of_same_thread {g g' : GhostMtState} {t : Tid}
    (hge : g.shared.groupExit = none) (hge' : g'.shared.groupExit = none)
    (hth : g'.threads t = g.threads t) :
    threadNext g' t = threadNext g t := by
  rw [threadNext_eq, threadNext_eq, hge, hge', hth]

private theorem ghostStepCompat_other_threadCont {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {g g' : GhostMtState} {ltid t : Tid}
    (hcompat : GhostStepCompat g g' ltid)
    (hge : g.shared.groupExit = none) (hge' : g'.shared.groupExit = none)
    (hne : t ≠ ltid) (hlt : t < g.nextTid) :
    iprop(threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g t ⊤ ∗
          wokenRegOfThread g g' ltid t) ⊢
      threadCont (wpStopCarrier prog stop always cpuPre) g' t ⊤ := by
  rcases hcompat.2 t hne hlt with hth | ⟨wts, uaddr, rcx', r11', hwts, hwrun, hwfw, hts'_eq⟩ | ⟨wts, uaddr, uaddr2, hwts, hwrun, hwfw, hts'_eq⟩
  · rw [threadCont_eq, threadCont_eq, threadNext_eq_of_same_thread hge hge' hth]
    exact Iris.BI.sep_elim_left
  · let wts' : ThreadState :=
      { (wts.syscallRet 0#64 wts.rip rcx' r11') with futexWait := none }
    have htc_pre :
        threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g t ⊤ =
          iprop(∀ (rcx1 r111 : BitVec 64),
            regsOwnAt t (wakeRegs (x86RegsOfThread wts) rcx1 r111) -∗
              wpStopCarrier prog stop always cpuPre t ⊤ wts.rip) := by
      rw [threadCont_eq, threadNext_eq]
      simp only [hge, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hwts, hwrun, execStatus_beq_running, hwfw]
      rw [threadContOf_blocked]
    have htc_post :
        threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g' t ⊤ =
          wpStopCarrier prog stop always cpuPre t ⊤ wts.rip := by
      rw [threadCont_eq, threadNext_eq]
      simp only [hge', Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hts'_eq, ThreadState.syscallRet, hwrun, execStatus_beq_running]
      rw [threadContOf_running]
    have hwreg : wokenRegOfThread (Extra := Extra) g g' ltid t =
        regsOwnAt t (wakeRegs (x86RegsOfThread wts) rcx' r11') := by
      rw [wokenRegOfThread_eq]
      simp only [hne, ↓reduceIte, hwts, hts'_eq]
      rw [x86RegsOfThread_wake wts rcx' r11']
      simp [ThreadState.syscallRet, hwrun, execStatus_beq_running, hwfw]
    rw [htc_pre, htc_post, hwreg]
    exact (Iris.BI.sep_mono
      ((Iris.BI.forall_elim rcx').trans (Iris.BI.forall_elim r11')) .rfl).trans
      (Iris.BI.wand_elim .rfl)
  · have htn : threadNext g' t = threadNext g t := by
      rw [threadNext_eq, threadNext_eq]
      simp only [hge, hge', Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hwts, hts'_eq, hwrun, execStatus_beq_running, hwfw]
      rfl
    rw [threadCont_eq, threadCont_eq, htn]
    exact Iris.BI.sep_elim_left

/-! ## 3. Spurious-Wake Preservation & Single-Step / Multi-Step Adequacy -/

/-- Side condition for non-trivial `always` invariants: preserved by Linux-permitted spurious
    `FUTEX_WAIT` wakeups (which leave `ms.shared` and `tr` unchanged and only clear `futexWait`
    and set `RAX := 0`, havocing `RCX`/`R11`, on a blocked thread). Automatically holds for
    `fun _ _ => True` and for any invariant depending only on `(ms.shared, tr)`. -/
@[expose] def AlwaysSpuriousWakePreserved (always : MtState → List X86.Effect → Prop) : Prop :=
  ∀ (ms : MtState) (tid : Tid) (ts : ThreadState) (uaddr rcx' r11' : BitVec 64) (tr : List X86.Effect),
    ms.shared.groupExit = none →
    ms.threads tid = some ts →
    ts.status = .Running →
    ts.futexWait = some uaddr →
    always ms tr →
    always (ms.setThread tid { (ts.syscallRet 0#64 ts.rip rcx' r11') with futexWait := none }) tr

theorem alwaysSpuriousWakePreserved_true :
    AlwaysSpuriousWakePreserved (fun _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial

theorem alwaysSpuriousWakePreserved_of_shared {P : SharedState → List X86.Effect → Prop} :
    AlwaysSpuriousWakePreserved (fun ms tr => P ms.shared tr) :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => h

/-- Standard termination stopping predicate for `ProcessPartialRunsTo`: either terminated with
    `ProcessTerminatedOutcome` satisfying `post` and `tracePost`, or `.OutOfMemory` satisfying
    `oom`. -/
@[expose] def termStop
    (post : ProcessOutcome → Prop)
    (oom : MtState → Prop)
    (tracePost : ProcessOutcome → List X86.Effect → Prop)
    (ms : MtState) (tr : List X86.Effect) : Prop :=
  (∃ out, ProcessTerminatedOutcome ms out ∧ post out ∧ tracePost out tr) ∨
  (ms.procStatus = .OutOfMemory ∧ oom ms)

theorem termStop_not_running
    {post : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List X86.Effect → Prop}
    {ms : MtState} {tr : List X86.Effect}
    (ht : termStop post oom tracePost ms tr) :
    ms.procStatus ≠ .Running := by
  rcases ht with ⟨out, hto, _, _⟩ | ⟨hoom, _⟩
  · rcases hto with ⟨_, hst, _⟩ | ⟨_, hst, _⟩
    · change ms.procStatus = _ at hst; simp [hst]
    · change ms.procStatus = _ at hst; simp [hst]
  · simp [hoom]

/-- Single-step preservation across any `MtStep prog ms tid ms'` (including `futex_spurious_wake`
    and `futex_deadlock_stutter`), minting `£ 1` on runnable steps while maintaining step-index
    slack `m' - lc' ≥ m - lc - 2`. -/
private theorem mt_wp_adequacy_step {Extra : ExtraGF}
    {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (halw_wake : AlwaysSpuriousWakePreserved always)
    (hstop_term : ∀ ms tr, stop ms tr → ms.procStatus ≠ .Running)
    {g : GhostMtState} {ms' : MtState} {os : Tid} {tr : List X86.Effect} {lc m : Nat}
    {x : ValidAt (IResUR (X86MtGF Extra)) m}
    (hslack : lc + 3 ≤ m)
    (hstep : MtStep prog g.ms os ms')
    (h : iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
               MtStateInterpStop prog stop g tr always cpuPre ∗
               threadPoolWp prog stop always cpuPre g (g.nextTid - 1)) m x) :
    (always ms' (tr ++ mtStepEffects prog g.ms os ms') ∧
      stop ms' (tr ++ mtStepEffects prog g.ms os ms')) ∨
    (ms'.shared.groupExit = none ∧
      ∃ (g' : GhostMtState), g'.ms = ms' ∧
      ∃ lc' m', m - lc - 2 ≤ m' - lc' ∧ lc' ≤ m' ∧
      ∃ z : ValidAt (IResUR (X86MtGF Extra)) m',
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
              MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
              threadPoolWp prog stop always cpuPre g' (g'.nextTid - 1)) m' z) := by
  have ⟨hwf, halw⟩ : MtStateWf cpuPre g ∧ always g.ms tr := by
    have he :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
              MtStateInterpStop prog stop g tr always cpuPre ∗
              threadPoolWp prog stop always cpuPre g (g.nextTid - 1)) ⊢
          ⌜MtStateWf cpuPre g ∧ always g.ms tr⌝ := by
      refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans ?_)))
      rw [mtStateInterpStop_eq]
      refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans ?_)
      exact (Iris.BI.and_intro Iris.BI.sep_elim_left
        (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)).trans Iris.BI.pure_and.mp
    exact he m x h
  obtain ⟨hge, ts, hms_ts, hrun⟩ := mtStep_has_thread hstep
  have hge_g : g.shared.groupExit = none := hge
  obtain ⟨tid, hl⟩ := (mtStateWf_coupled hwf).2.2.2 os ts hms_ts hrun
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  obtain ⟨h1, hlt⟩ := mtStateWf_tid_bounds hwf hts
  have hge2 : 2 ≤ g.nextTid := hwf.2.1
  have hle_next : tid ≤ g.nextTid - 1 := Nat.le_sub_one_of_lt hlt
  let R := threadPoolWpSkip (Extra := Extra) prog stop always cpuPre g tid (g.nextTid - 1)
  cases hfw : ts.futexWait with
  | some uaddr =>
    -- Blocked in `FUTEX_WAIT`: `mtStepEffects = []`, either `futex_deadlock_stutter` or `futex_spurious_wake`.
    have heff_nil : mtStepEffects prog g.ms os ms' = [] := by
      simp [mtStepEffects, hms_ts, hfw]
    rw [heff_nil, List.append_nil]
    have hsp : ms' = g.ms ∨ ∃ rcx' r11' : BitVec 64,
        ms' = g.ms.setThread os { (ts.syscallRet 0#64 ts.rip rcx' r11') with futexWait := none } := by
      cases hstep with
      | exec _ hts' _ haw _ _ _ _ => rw [hms_ts] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | exec_nondet _ hts' _ haw _ _ _ => rw [hms_ts] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | exec_svc _ hts' _ haw _ _ => rw [hms_ts] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | halt_unmapped _ hts' _ haw _ _ => rw [hms_ts] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | futex_deadlock_stutter _ _ _ _ _ => exact Or.inl rfl
      | futex_spurious_wake _ hts' _ _ =>
        rw [hms_ts] at hts'; cases hts'
        exact Or.inr ⟨_, _, rfl⟩
    rcases hsp with rfl | ⟨rcx', r11', rfl⟩
    · exact Or.inr ⟨hge, g, rfl, lc, m, by omega, by omega, x, h⟩
    -- `futex_spurious_wake`: pure `|==>` update via `regsOwnAt_update` (0 credits, 0 step drop)
    let ts' : ThreadState := { (ts.syscallRet 0#64 ts.rip rcx' r11') with futexWait := none }
    let g1 : GhostMtState := g.setThread tid ts'
    have hg1_ms : g1.ms = g.ms.setThread os ts' := GhostMtState.setThread_ms_of_some hl
    have hge1 : g1.shared.groupExit = none := by rw [GhostMtState.setThread_shared]; exact hge
    have hts1 : g1.threads tid = some ts' := GhostMtState.setThread_threads_self_of_some hts
    have ⟨hvec, hkm⟩ := hwf.2.2.2.2.2.1 tid ts hts hrun
    have hsig : (ts.sigPending &&& ~~~ts.sigMask) = 0#64 ∧
        (ts.sigPending &&& ~~~SIGABRT_MASK) = 0#64 := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
    have hwf1 : MtStateWf cpuPre g1 :=
      mtStateWf_setThread hwf hts hrun (fun hnr => absurd hrun hnr)
        (fun _ => ⟨hvec, hkm⟩) hsig (fun _ => Or.inl hrun)
    have halw1 : always g1.ms tr := by
      rw [hg1_ms]; exact halw_wake g.ms os ts uaddr rcx' r11' tr hge hms_ts hrun hfw halw
    have hmulti_eq : mtIsMultiThreaded g1 = mtIsMultiThreaded g := by
      simp [g1, mtIsMultiThreaded]
    have hrun1_proc : g1.procStatus = .Running := (mtStateWf_procStatus_running_iff hwf1).mpr hge1
    have htc_pre :
        threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g tid ⊤ =
          iprop(∀ (rcx1 r111 : BitVec 64),
            regsOwnAt tid (wakeRegs (x86RegsOfThread ts) rcx1 r111) -∗
              wpStopCarrier prog stop always cpuPre tid ⊤ ts.rip) := by
      rw [threadCont_eq, threadNext_eq]
      simp only [hge_g, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hts, hrun, execStatus_beq_running, hfw]
      rw [threadContOf_blocked]
    have htc_post :
        threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g1 tid ⊤ =
          wpStopCarrier prog stop always cpuPre tid ⊤ ts.rip := by
      rw [threadCont_eq, threadNext_eq]
      simp only [hge1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hts1, ts', ThreadState.syscallRet, hrun, execStatus_beq_running]
      rw [threadContOf_running]
    have hR_eq :
        threadPoolWpSkip (Extra := Extra) prog stop always cpuPre g tid (g.nextTid - 1) =
          threadPoolWpSkip prog stop always cpuPre g1 tid (g1.nextTid - 1) := by
      rw [show g1.nextTid = g.nextTid from GhostMtState.setThread_nextTid g tid ts']
      exact threadPoolWpSkip_congr fun t _ _ hne_t =>
        (threadNext_eq_of_same_thread hge hge1 (GhostMtState.setThread_threads_ne g ts' hne_t)).symm
    have hupd :
        iprop(ownMtStateAuth (Extra := Extra) g ∗ regsOwnAt tid (x86RegsOfThread ts)) ⊢
          |==> iprop(ownMtStateAuth g1 ∗ regsOwnAt tid (wakeRegs (x86RegsOfThread ts) rcx' r11')) :=
      regsOwnAt_update g tid ts ts' (x86RegsOfThread ts)
        (wakeRegs (x86RegsOfThread ts) rcx' r11')
        hts (x86RegsOfThread_wake ts rcx' r11') hvec hkm rfl rfl rfl rfl rfl hsig
    have hbupd :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
              MtStateInterpStop prog stop g tr always cpuPre ∗
              threadPoolWp prog stop always cpuPre g (g.nextTid - 1)) ⊢
          |==> iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc ∗
                     MtStateInterpStop prog stop g1 tr always cpuPre ∗
                     threadPoolWp prog stop always cpuPre g1 (g1.nextTid - 1)) := by
      have hbody :
          iprop(MtStateInterpStop (Extra := Extra) prog stop g tr always cpuPre ∗
                threadPoolWp prog stop always cpuPre g (g.nextTid - 1)) ⊢
            |==> iprop(MtStateInterpStop prog stop g1 tr always cpuPre ∗
                       threadPoolWp prog stop always cpuPre g1 (g1.nextTid - 1)) := by
        have hsi_split :
            MtStateInterpStop (Extra := Extra) prog stop g tr always cpuPre ⊢
              iprop((ownMtStateAuth g ∗ regsOwnAt tid (x86RegsOfThread ts)) ∗
                    ownSpawnAuth (mtIsMultiThreaded g1) ∗
                    blockedRegsPool g1 (g1.nextTid - 1)) := by
          rw [mtStateInterpStop_eq]
          simp only [hge_g, Option.isNone_none, ↓reduceIte]
          rw [hmulti_eq, show g1.nextTid = g.nextTid from GhostMtState.setThread_nextTid g tid ts']
          have hblk := blockedRegsPool_remove_blocked (Extra := Extra) h1 hle_next hts hrun hfw
            (ts' := ts') rfl
          refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
            (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
              (Iris.BI.sep_elim_right.trans hblk))))).trans ?_
          have hre : ∀ A S B G : X86MtIPropFor Extra,
              iprop(A ∗ S ∗ (B ∗ G)) ⊢ iprop((A ∗ G) ∗ S ∗ B) := fun _ _ _ _ =>
            (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_comm.mp)).trans
              (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp |>.trans
                (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)))
          exact hre _ _ _ _
        refine (Iris.BI.sep_mono hsi_split (threadPoolWp_split h1 hle_next).1).trans ?_
        rw [htc_pre, hR_eq]
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono hupd .rfl).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_))
        have hsi1 :
            iprop(ownMtStateAuth (Extra := Extra) g1 ∗ ownSpawnAuth (mtIsMultiThreaded g1) ∗
                  blockedRegsPool g1 (g1.nextTid - 1)) ⊢
              MtStateInterpStop prog stop g1 tr always cpuPre := by
          have h0 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop)
            (always := always) (cpuPre := cpuPre) (tr := tr) hwf1 halw1 (Or.inl hrun1_proc)
          simpa only [hge1, Option.isNone_none, ↓reduceIte] using h0
        have hinst :
            iprop(∀ (rcx1 r111 : BitVec 64),
              regsOwnAt (Extra := Extra) tid (wakeRegs (x86RegsOfThread ts) rcx1 r111) -∗
                wpStopCarrier prog stop always cpuPre tid ⊤ ts.rip) ⊢
            iprop(regsOwnAt tid (wakeRegs (x86RegsOfThread ts) rcx' r11') -∗
              wpStopCarrier prog stop always cpuPre tid ⊤ ts.rip) :=
          (Iris.BI.forall_elim rcx').trans (Iris.BI.forall_elim r11')
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hinst .rfl))).trans ?_
        have hre2 : ∀ A F S B W R' : X86MtIPropFor Extra,
            iprop((A ∗ F) ∗ ((S ∗ B) ∗ ((F -∗ W) ∗ R'))) ⊢
              iprop((A ∗ S ∗ B) ∗ (W ∗ R')) := fun _ _ _ _ _ _ => by
          calc iprop((_ ∗ _) ∗ ((_ ∗ _) ∗ ((_ -∗ _) ∗ _)))
              ⊢ iprop(_ ∗ (_ ∗ ((_ ∗ _) ∗ ((_ -∗ _) ∗ _)))) := Iris.BI.sep_assoc.mp
            _ ⊢ iprop(_ ∗ ((_ ∗ _) ∗ (_ ∗ ((_ -∗ _) ∗ _)))) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
                  ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
            _ ⊢ iprop(_ ∗ ((_ ∗ _) ∗ (_ ∗ _))) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                  ((Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)).trans
                    (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)))
            _ ⊢ iprop((_ ∗ (_ ∗ _)) ∗ (_ ∗ _)) := Iris.BI.sep_assoc.mpr
        refine (hre2 _ _ _ _ _ _).trans ?_
        rw [← htc_post]
        exact Iris.BI.sep_mono hsi1
          (threadPoolWp_split h1 (by rw [GhostMtState.setThread_nextTid]; exact hle_next)).2
      have bupd_l : ∀ P Q : X86MtIPropFor Extra, iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
        fun _ _ => Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))
      exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hbody))).trans
        ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (bupd_l _ _))).trans
          ((Iris.BI.sep_mono .rfl (bupd_l _ _)).trans (bupd_l _ _)))
    obtain ⟨z, hz⟩ := bupd_elim_holds (hbupd m x h)
    exact Or.inr ⟨by rw [← hg1_ms]; exact hge1, g1, hg1_ms, lc, m, by omega, by omega, z, hz⟩
  | none =>
    -- Runnable step of `tid`: open `|={⊤, ∅}=>`, strip `▷`, mint `£ 1`, close `|={∅, ⊤}=>`
    have htc :
        threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g tid ⊤ =
          wpStop prog stop tid ⊤ ts.rip always cpuPre := by
      rw [threadCont_eq, threadNext_eq]
      simp only [hge_g, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hts, hrun, execStatus_beq_running, hfw]
      rw [threadContOf_running, wpStop_eq_carrier]
    have hguard : ∀ ts', g.threads tid = some ts' → ts'.status = .Running →
        ts'.rip = ts.rip ∧ ts'.futexWait = none := by
      intro ts' hts' _
      rw [hts] at hts'; cases hts'
      exact ⟨rfl, hfw⟩
    have hprep :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
              MtStateInterpStop prog stop g tr always cpuPre ∗
              threadPoolWp prog stop always cpuPre g (g.nextTid - 1)) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc ∗
          (|={⊤, ∅}=> (
            ⌜stop g.ms tr⌝ ∨
            (⌜ThreadCanStepOrDone prog g tid⌝ ∗
             ∀ (os2 : Tid) (ms2 : MtState),
               ⌜(∃ ts2, g.lthreads tid = some (os2, ts2) ∧ ts2.status = .Running ∧ ts2.futexWait = none) ∧
                 MtStep prog g.ms os2 ms2⌝ -∗
               ▷ ((£ 1 : X86MtIPropFor Extra) -∗
                 |={∅, ⊤}=> (
                   ∃ g2 : GhostMtState,
                     ⌜g2.ms = ms2 ∧ GhostStepCompat g g2 tid⌝ ∗
                     MtStateInterpStop prog stop g2 (tr ++ mtStepEffects prog g.ms os2 ms2) always cpuPre ∗
                     threadCont (wpStopCarrier prog stop always cpuPre) g2 tid ⊤ ∗
                     wokenRegsPool g g2 tid (g.nextTid - 1) ∗
                     (if g2.nextTid > g.nextTid then
                       threadCont (wpStopCarrier prog stop always cpuPre) g2 g.nextTid ⊤
                      else emp)))))) ∗
          R) := by
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
      refine (Iris.BI.sep_mono .rfl (threadPoolWp_split h1 hle_next).1).trans ?_
      rw [htc]
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      refine Iris.BI.sep_comm.mp.trans ?_
      conv => lhs; rw [wpStop_unfold]
      rw [wpPreStop_eq, wpOneStepStop_eq]
      simp only [threadCont_eq]
      refine ((Iris.BI.sep_mono ((Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) g).trans
        (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
      exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hguard))).trans
        (Iris.BI.wand_elim .rfl)
    obtain ⟨lc1, hlc1_le, y1, hy1⟩ := fupd_elim_holds_lc_frame (by omega : lc + 1 ≤ m) (hprep m x h)
    let m1 := m - (lc - lc1)
    have hnot_stop : ¬ stop g.ms tr := fun hs =>
      hstop_term g.ms tr hs ((mtStateWf_procStatus_running_iff hwf).mpr hge)
    have happ :
        iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth lc1 ∗
          (⌜stop g.ms tr⌝ ∨
           (⌜ThreadCanStepOrDone prog g tid⌝ ∗
            ∀ (os2 : Tid) (ms2 : MtState),
              ⌜(∃ ts2, g.lthreads tid = some (os2, ts2) ∧ ts2.status = .Running ∧ ts2.futexWait = none) ∧
                MtStep prog g.ms os2 ms2⌝ -∗
              ▷ ((£ 1 : X86MtIPropFor Extra) -∗
                |={∅, ⊤}=> (
                  ∃ g2 : GhostMtState,
                    ⌜g2.ms = ms2 ∧ GhostStepCompat g g2 tid⌝ ∗
                    MtStateInterpStop prog stop g2 (tr ++ mtStepEffects prog g.ms os2 ms2) always cpuPre ∗
                    threadCont (wpStopCarrier prog stop always cpuPre) g2 tid ⊤ ∗
                    wokenRegsPool g g2 tid (g.nextTid - 1) ∗
                    (if g2.nextTid > g.nextTid then
                      threadCont (wpStopCarrier prog stop always cpuPre) g2 g.nextTid ⊤
                     else emp))))) ∗
          R) ⊢
        iprop((▷ ((£ 1 : X86MtIPropFor Extra) -∗
                |={∅, ⊤}=> (
                  ∃ g' : GhostMtState,
                    ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
                    MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
                    threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
                    wokenRegsPool g g' tid (g.nextTid - 1) ∗
                    (if g'.nextTid > g.nextTid then
                      threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
                     else emp)))) ∗
              (wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R)) := by
      have hstep_app :
          iprop(⌜stop g.ms tr⌝ ∨
           (⌜ThreadCanStepOrDone prog g tid⌝ ∗
            ∀ (os2 : Tid) (ms2 : MtState),
              ⌜(∃ ts2, g.lthreads tid = some (os2, ts2) ∧ ts2.status = .Running ∧ ts2.futexWait = none) ∧
                MtStep prog g.ms os2 ms2⌝ -∗
              ▷ ((£ 1 : X86MtIPropFor Extra) -∗
                |={∅, ⊤}=> (
                  ∃ g2 : GhostMtState,
                    ⌜g2.ms = ms2 ∧ GhostStepCompat g g2 tid⌝ ∗
                    MtStateInterpStop prog stop g2 (tr ++ mtStepEffects prog g.ms os2 ms2) always cpuPre ∗
                    threadCont (wpStopCarrier prog stop always cpuPre) g2 tid ⊤ ∗
                    wokenRegsPool g g2 tid (g.nextTid - 1) ∗
                    (if g2.nextTid > g.nextTid then
                      threadCont (wpStopCarrier prog stop always cpuPre) g2 g.nextTid ⊤
                     else emp))))) ⊢
          iprop(▷ ((£ 1 : X86MtIPropFor Extra) -∗
                |={∅, ⊤}=> (
                  ∃ g' : GhostMtState,
                    ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
                    MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
                    threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
                    wokenRegsPool g g' tid (g.nextTid - 1) ∗
                    (if g'.nextTid > g.nextTid then
                      threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
                     else emp)))) := by
        refine Iris.BI.or_elim (Iris.BI.pure_elim' fun hs => False.elim (hnot_stop hs)) ?_
        refine Iris.BI.sep_elim_right.trans (((Iris.BI.forall_elim os).trans (Iris.BI.forall_elim ms')).trans ?_)
        exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl
          (Iris.BI.pure_intro ⟨⟨ts, hl, hrun, hfw⟩, hstep⟩))).trans (Iris.BI.wand_elim .rfl)
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hstep_app .rfl)))).trans ?_
      calc iprop(wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ _ ∗ R)
          ⊢ iprop((wsat ∗ ownE ∅ ∗ ownLcAuth lc1) ∗ (_ ∗ R)) :=
            (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
        _ ⊢ iprop((_ ∗ R) ∗ (wsat ∗ ownE ∅ ∗ ownLcAuth lc1)) := Iris.BI.sep_comm.mp
        _ ⊢ iprop(_ ∗ (R ∗ (wsat ∗ ownE ∅ ∗ ownLcAuth lc1))) := Iris.BI.sep_assoc.mp
        _ ⊢ iprop(_ ∗ ((wsat ∗ ownE ∅ ∗ ownLcAuth lc1) ∗ R)) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
        _ ⊢ iprop(_ ∗ (wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R)) :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
    -- Drop 1 step index to strip `▷`
    obtain ⟨m2, hm1_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - (lc - lc1) ≠ 0)
    have hy2_stripped :
        ∃ y2_pre : ValidAt (IResUR (X86MtGF Extra)) m2,
          iprop((((£ 1 : X86MtIPropFor Extra) -∗
                  |={∅, ⊤}=> (
                    ∃ g' : GhostMtState,
                      ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
                      MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
                      threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
                      wokenRegsPool g g' tid (g.nextTid - 1) ∗
                      (if g'.nextTid > g.nextTid then
                        threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
                       else emp)))) ∗
                (wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R)) m2 y2_pre := by
      have hy1_app := happ (m - (lc - lc1)) y1 hy1
      generalize hm_gen : m - (lc - lc1) = mg at y1 hy1_app hm1_eq
      subst hm1_eq
      exact ⟨_, later_strip_holds hy1_app⟩
    obtain ⟨y2_pre, hy2_stripped⟩ := hy2_stripped
    -- Mint `£ 1` via `lc_alloc lc1 1` and feed it to `£ 1 -∗ |={∅, ⊤}=> ...`
    have hmint :
        iprop((((£ 1 : X86MtIPropFor Extra) -∗
                |={∅, ⊤}=> (
                  ∃ g' : GhostMtState,
                    ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
                    MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
                    threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
                    wokenRegsPool g g' tid (g.nextTid - 1) ∗
                    (if g'.nextTid > g.nextTid then
                      threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
                     else emp)))) ∗
              (wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R)) ⊢
          |==> iprop(wsat ∗ ownE ∅ ∗ ownLcAuth (lc1 + 1) ∗
            (|={∅, ⊤}=> (
              ∃ g' : GhostMtState,
                ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
                MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
                threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
                wokenRegsPool g g' tid (g.nextTid - 1) ∗
                (if g'.nextTid > g.nextTid then
                  threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
                 else emp))) ∗
            R) := by
      have bupd_l : ∀ P Q : X86MtIPropFor Extra, iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
        fun _ _ => Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))
      have halloc :
          iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R) ⊢
            |==> iprop(wsat ∗ ownE ∅ ∗ (ownLcAuth (lc1 + 1) ∗ (£ 1 : X86MtIPropFor Extra)) ∗ R) := by
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          ((Iris.BI.sep_mono (lc_alloc lc1 1) .rfl).trans Iris.BIUpdate.frame_right))).trans ?_
        exact (Iris.BI.sep_mono .rfl (bupd_l _ _)).trans (bupd_l _ _)
      refine (Iris.BI.sep_mono .rfl halloc).trans ((bupd_l _ _).trans (Iris.BIUpdate.mono ?_))
      exact sep_feed_lc _ _ _ _ _ _
    obtain ⟨y2, hy2⟩ := bupd_elim_holds (hmint m2 _ hy2_stripped)
    -- Close `|={∅, ⊤}=>` with `lc1 + 1` credits at step index `m2`
    have hm2_slack : (lc1 + 1) + 1 ≤ m2 := by omega
    obtain ⟨lc3, hlc3_le, z, hz⟩ := fupd_elim_holds_lc_frame hm2_slack hy2
    let m3 := m2 - (lc1 + 1 - lc3)
    have hm3_slack : m - lc - 2 ≤ m3 - lc3 ∧ lc3 ≤ m3 := by omega
    let tr' := tr ++ mtStepEffects prog g.ms os ms'
    have hex_pull :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
          (∃ g' : GhostMtState,
            ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
            MtStateInterpStop prog stop g' tr' always cpuPre ∗
            threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
            wokenRegsPool g g' tid (g.nextTid - 1) ∗
            (if g'.nextTid > g.nextTid then
              threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
             else emp)) ∗
          R) ⊢
        iprop(∃ g' : GhostMtState,
          ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
          (wsat ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
            (MtStateInterpStop prog stop g' tr' always cpuPre ∗
             threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
             wokenRegsPool g g' tid (g.nextTid - 1) ∗
             (if g'.nextTid > g.nextTid then
               threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
              else emp)) ∗
            R)) := by
      have sep_ex_l : ∀ {α : Type _} (P : α → X86MtIPropFor Extra) (Q : X86MtIPropFor Extra),
          iprop((∃ x, P x) ∗ Q) ⊢ iprop(∃ x, P x ∗ Q) := fun P Q =>
        (Iris.BI.sep_mono (Iris.BI.exists_elim fun x =>
          Iris.BI.wand_intro (Iris.BI.exists_intro (Ψ := fun y => iprop(P y ∗ Q)) x)) .rfl).trans
          (Iris.BI.wand_elim .rfl)
      have sep_ex_r : ∀ {α : Type _} (Q : X86MtIPropFor Extra) (P : α → X86MtIPropFor Extra),
          iprop(Q ∗ (∃ x, P x)) ⊢ iprop(∃ x, Q ∗ P x) := fun _ _ =>
        Iris.BI.sep_comm.mp.trans ((sep_ex_l _ _).trans (Iris.BI.exists_mono fun _ => Iris.BI.sep_comm.mp))
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (sep_ex_l _ _)))).trans ?_
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (sep_ex_r _ _))).trans ?_
      refine (Iris.BI.sep_mono .rfl (sep_ex_r _ _)).trans ?_
      refine (sep_ex_r _ _).trans (Iris.BI.exists_mono fun g' => ?_)
      have pull_pure : ∀ (φ : Prop) (A B C D E : X86MtIPropFor Extra),
          iprop(A ∗ B ∗ C ∗ ((⌜φ⌝ ∗ D) ∗ E)) ⊢ iprop(⌜φ⌝ ∗ (A ∗ B ∗ C ∗ (D ∗ E))) :=
        fun _ _ _ _ _ _ =>
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))).trans
            ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
              (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)))).trans
              ((Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
                (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))))
      exact pull_pure _ _ _ _ _ _
    obtain ⟨_, ⟨g', rfl⟩, hz_ex⟩ := hex_pull m3 z hz
    have ⟨hg'_ms, hcompat⟩ : g'.ms = ms' ∧ GhostStepCompat g g' tid :=
      (Iris.BI.sep_elim_left : iprop(⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗ _ : X86MtIPropFor Extra) ⊢ _) m3 z hz_ex
    have hz_body :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
          (MtStateInterpStop prog stop g' tr' always cpuPre ∗
           threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
           wokenRegsPool g g' tid (g.nextTid - 1) ∗
           (if g'.nextTid > g.nextTid then
             threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
            else emp)) ∗
          R) m3 z :=
      (Iris.BI.sep_elim_right : iprop(⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗ _ : X86MtIPropFor Extra) ⊢ _) m3 z hz_ex
    cases hge' : g'.shared.groupExit with
    | some st =>
      left
      have hterm' :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
            (MtStateInterpStop prog stop g' tr' always cpuPre ∗
             threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
             wokenRegsPool g g' tid (g.nextTid - 1) ∗
             (if g'.nextTid > g.nextTid then
               threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
              else emp)) ∗
            R) ⊢
            ⌜always g'.ms tr' ∧ stop g'.ms tr'⌝ := by
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_left.trans ?_))))
        rw [mtStateInterpStop_eq]
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans ?_)
        refine (Iris.BI.and_intro Iris.BI.sep_elim_left
          (Iris.BI.sep_elim_right.trans
            (Iris.BI.and_intro Iris.BI.sep_elim_left
              (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)))).trans ?_
        refine (Iris.BI.and_mono .rfl Iris.BI.pure_and.mp).trans
          (Iris.BI.pure_and.mp.trans (Iris.BI.pure_mono fun ⟨hwf', halw', hrun_or⟩ => ?_))
        rcases hrun_or with hrun' | hstop'
        · exfalso
          have hne := (mtStateWf_procStatus_running_iff hwf').mp hrun'
          rw [hge'] at hne; cases hne
        · exact ⟨halw', hstop'⟩
      have hres : always g'.ms tr' ∧ stop g'.ms tr' := hterm' m3 z hz_body
      rw [hg'_ms] at hres
      exact hres
    | none =>
      right
      refine ⟨by rw [← hg'_ms]; exact hge', g', hg'_ms, lc3, m3, hm3_slack.1, hm3_slack.2, z, ?_⟩
      have hR_step :
          iprop(R ∗ wokenRegsPool g g' tid (g.nextTid - 1)) ⊢
            threadPoolWpSkip prog stop always cpuPre g' tid (g.nextTid - 1) :=
        threadPoolWpSkip_step_woken fun t _ hle_t hne_t =>
          ghostStepCompat_other_threadCont hcompat hge hge' hne_t
            (Nat.lt_of_le_of_lt hle_t (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hge2) (by decide)))
      rcases hcompat.1 with hsame | hsucc
      · have hngt : ¬ (g'.nextTid > g.nextTid) := by
          unfold GhostMtState.nextTid; rw [hsame]; exact Nat.lt_irrefl _
        have hre :
            iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
              (MtStateInterpStop prog stop g' tr' always cpuPre ∗
               threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
               wokenRegsPool g g' tid (g.nextTid - 1) ∗
               (if g'.nextTid > g.nextTid then
                 threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
                else emp)) ∗
              R) ⊢
            iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
                  MtStateInterpStop prog stop g' tr' always cpuPre ∗
                  threadPoolWp prog stop always cpuPre g' (g'.nextTid - 1)) := by
          rw [ite_eq_right (fun hc => absurd hc hngt)]
          rw [show g'.nextTid = g.nextTid from hsame]
          refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
          refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
          refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp) .rfl).trans ?_
          refine Iris.BI.sep_assoc.mp.trans ?_
          refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans hR_step)).trans ?_
          exact (threadPoolWp_split h1 hle_next).2
        exact hre m3 z hz_body
      · have hgt : g'.nextTid > g.nextTid := by
          unfold GhostMtState.nextTid; exact hsucc ▸ Nat.lt_succ_self g.nextLtid
        have hpos1 : 1 ≤ g.nextTid := Nat.le_trans (by decide : 1 ≤ 2) hge2
        have htid_eq : (g.nextTid - 1) + 1 = g.nextTid := Nat.sub_add_cancel hpos1
        have hsub_eq : g'.nextTid - 1 = (g.nextTid - 1) + 1 := by
          unfold GhostMtState.nextTid at htid_eq ⊢; rw [hsucc, Nat.add_sub_cancel, htid_eq]
        have hpool_eq :
            threadPoolWp (Extra := Extra) prog stop always cpuPre g' (g'.nextTid - 1) =
              iprop(threadPoolWp prog stop always cpuPre g' (g.nextTid - 1) ∗
                    threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤) := by
          rw [hsub_eq]
          change iprop(threadPoolWp prog stop always cpuPre g' (g.nextTid - 1) ∗
                       threadCont (wpStopCarrier prog stop always cpuPre) g' ((g.nextTid - 1) + 1) ⊤) = _
          rw [htid_eq]
        have hre :
            iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
              (MtStateInterpStop prog stop g' tr' always cpuPre ∗
               threadCont (wpStopCarrier prog stop always cpuPre) g' tid ⊤ ∗
               wokenRegsPool g g' tid (g.nextTid - 1) ∗
               (if g'.nextTid > g.nextTid then
                 threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
                else emp)) ∗
              R) ⊢
            iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
                  MtStateInterpStop prog stop g' tr' always cpuPre ∗
                  threadPoolWp prog stop always cpuPre g' (g'.nextTid - 1)) := by
          rw [hpool_eq]
          simp only [hgt, ↓reduceIte]
          refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
          refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
          calc iprop((_ ∗ (_ ∗ _)) ∗ R)
              ⊢ iprop(_ ∗ ((_ ∗ _) ∗ R)) := Iris.BI.sep_assoc.mp
            _ ⊢ iprop(_ ∗ (_ ∗ (_ ∗ R))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
            _ ⊢ iprop(_ ∗ (_ ∗ (R ∗ _))) := Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)
            _ ⊢ iprop(_ ∗ ((_ ∗ R) ∗ _)) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
            _ ⊢ iprop(_ ∗ (threadPoolWpSkip prog stop always cpuPre g' tid (g.nextTid - 1) ∗ _)) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.sep_comm.mp.trans hR_step) .rfl)
            _ ⊢ iprop((_ ∗ threadPoolWpSkip prog stop always cpuPre g' tid (g.nextTid - 1)) ∗ _) :=
                Iris.BI.sep_assoc.mpr
            _ ⊢ iprop(threadPoolWp prog stop always cpuPre g' (g.nextTid - 1) ∗ _) :=
                Iris.BI.sep_mono (threadPoolWp_split h1 hle_next).2 .rfl
        exact hre m3 z hz_body

/-- Step-counted traced execution helper for multi-step induction. -/
private inductive MtStepsTraceN (prog : X86.Program) :
    Nat → MtState → MtState → List X86.Effect → Prop where
  | refl (ms : MtState) : MtStepsTraceN prog 0 ms ms []
  | step {k : Nat} {ms1 ms2 ms3 : MtState} {tid : Tid} {tr : List X86.Effect}
      (h1 : MtStep prog ms1 tid ms2)
      (h2 : MtStepsTraceN prog k ms2 ms3 tr) :
      MtStepsTraceN prog (k + 1) ms1 ms3 (mtStepEffects prog ms1 tid ms2 ++ tr)

private theorem mtStepsTraceN_of_stepsTrace {prog : X86.Program} {ms0 ms : MtState}
    {tr : List X86.Effect} (h : MtStepsTrace prog ms0 ms tr) :
    ∃ k, MtStepsTraceN prog k ms0 ms tr := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | step h1 _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .step h1 hk⟩

private theorem mt_wp_adequacy_steps {Extra : ExtraGF}
    {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (halw_wake : AlwaysSpuriousWakePreserved always)
    (hstop_term : ∀ ms tr, stop ms tr → ms.procStatus ≠ .Running)
    {k : Nat} {ms0 ms : MtState} {tr_rem : List X86.Effect}
    (hsteps : MtStepsTraceN prog k ms0 ms tr_rem) :
    ∀ (g0 : GhostMtState) (_hg0 : g0.ms = ms0) (tr_acc : List X86.Effect) (lc m : Nat),
      lc + 2 * k + 3 ≤ m →
      (∃ x : ValidAt (IResUR (X86MtGF Extra)) m,
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
              MtStateInterpStop prog stop g0 tr_acc always cpuPre ∗
              threadPoolWp prog stop always cpuPre g0 (g0.nextTid - 1)) m x) →
      (always ms (tr_acc ++ tr_rem) ∧ stop ms (tr_acc ++ tr_rem)) ∨
      (ms.shared.groupExit = none ∧
        ∃ (g : GhostMtState), g.ms = ms ∧
        ∃ lc' m', lc' + 1 ≤ m' ∧
        ∃ z : ValidAt (IResUR (X86MtGF Extra)) m',
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
                MtStateInterpStop prog stop g (tr_acc ++ tr_rem) always cpuPre ∗
                threadPoolWp prog stop always cpuPre g (g.nextTid - 1)) m' z) := by
  induction hsteps with
  | refl ms =>
    intro g0 hg0 tr_acc lc m hslack ⟨x, hx⟩
    rw [List.append_nil]
    cases hge : g0.shared.groupExit with
    | some st =>
      left
      have hterm :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
                MtStateInterpStop prog stop g0 tr_acc always cpuPre ∗
                threadPoolWp prog stop always cpuPre g0 (g0.nextTid - 1)) ⊢
            ⌜always g0.ms tr_acc ∧ stop g0.ms tr_acc⌝ := by
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans ?_)))
        rw [mtStateInterpStop_eq]
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans ?_)
        refine (Iris.BI.and_intro Iris.BI.sep_elim_left
          (Iris.BI.sep_elim_right.trans
            (Iris.BI.and_intro Iris.BI.sep_elim_left
              (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)))).trans ?_
        refine (Iris.BI.and_mono .rfl Iris.BI.pure_and.mp).trans
          (Iris.BI.pure_and.mp.trans (Iris.BI.pure_mono fun ⟨hwf, halw, hrun_or⟩ => ?_))
        rcases hrun_or with hrun | hstop
        · exfalso
          have hne := (mtStateWf_procStatus_running_iff hwf).mp hrun
          rw [hge] at hne; cases hne
        · exact ⟨halw, hstop⟩
      rw [← hg0]
      exact hterm m x hx
    | none =>
      exact Or.inr ⟨by rw [← hg0]; exact hge, g0, hg0, lc, m, by omega, x, hx⟩
  | @step k' ms1 ms2 ms3 os tr2 h1 h2 ih =>
    intro g0 hg0 tr_acc lc m hslack ⟨x, hx⟩
    subst hg0
    rw [← List.append_assoc]
    rcases mt_wp_adequacy_step halw_wake hstop_term (by omega : lc + 3 ≤ m) h1 hx with
      hterm | ⟨_, g2, hg2, lc', m', hslack', hle', z, hz⟩
    · cases h2 with
      | refl =>
        rw [List.append_nil]
        exact Or.inl hterm
      | step hnext _ =>
        exfalso
        have hge2 : ms2.shared.groupExit = none := (mtStep_has_thread hnext).1
        exact hstop_term ms2 (tr_acc ++ mtStepEffects prog g0.ms os ms2) hterm.2
          (by simp [MtState.procStatus, SharedLinuxState.procStatus, hge2])
    · exact ih g2 hg2 (tr_acc ++ mtStepEffects prog g0.ms os ms2) lc' m' (by omega) ⟨z, hz⟩

private theorem mtStateInterpStop_ofSingle_init {Extra : ExtraGF}
    {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {s0 : X86.State}
    (hcpu : cpuPre s0.cpu)
    (hrun : s0.status = .Running)
    (hvec : s0.vecHi = VecHiFile.empty)
    (hkm : s0.kmasks = KMaskRegFile.empty)
    (hva : X86UserVaMapped s0.mem)
    (hsig : X86MtSigStateInv (GhostMtState.ofSingle s0))
    (halw0 : always (MtState.ofSingle s0) []) :
    iprop(ownMtStateAuth (Extra := Extra) (GhostMtState.ofSingle s0) ∗ ownSpawnAuth false) ⊢
      MtStateInterpStop prog stop (GhostMtState.ofSingle s0) [] always cpuPre := by
  let g0 := GhostMtState.ofSingle s0
  have hwf0 : MtStateWf cpuPre g0 := mtStateWf_ofSingle hcpu hrun hvec hkm hva hsig
  have hge0 : g0.shared.groupExit = none := by simp [g0, GhostMtState.ofSingle_shared, SharedState.ofSingle, hrun]
  have hintro := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop)
    (always := always) (cpuPre := cpuPre) (tr := [])
    hwf0 halw0 (Or.inl ((mtStateWf_procStatus_running_iff hwf0).mpr hge0))
  have hm0 : mtIsMultiThreaded g0 = false := by simp [g0, mtIsMultiThreaded, mainTid]
  rw [hm0, hge0] at hintro
  simp only [Option.isNone_none, ↓reduceIte] at hintro
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans
    (Iris.BI.sep_mono .rfl (blockedRegsPool_ofSingle s0)))).trans hintro

/-! ## 4. Top-Level Adequacy Theorems (`mt_wpStop_adequacy`, `ProcessPartialRunsTo`, `ElfPartialRunsTo`) -/

/-- General multi-threaded SC partial-correctness adequacy for `wpStop` with `£ 1` later credits
    and arbitrary user-registered cameras `{Extra : ExtraGF}`. -/
theorem mt_wpStop_adequacy {Extra : ExtraGF}
    {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {s0 : X86.State} {f0 : X86MtMachineFrag}
    (hrun : s0.status = .Running)
    (hcpu : cpuPre s0.cpu)
    (hvec : s0.vecHi = VecHiFile.empty)
    (hkm : s0.kmasks = KMaskRegFile.empty)
    (hva : X86UserVaMapped s0.mem)
    (hsig : X86MtSigStateInv (GhostMtState.ofSingle s0))
    (hrel : X86MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (halw0 : always (MtState.ofSingle s0) [])
    (halw_wake : AlwaysSpuriousWakePreserved always)
    (hstop_term : ∀ ms tr, stop ms tr → ms.procStatus ≠ .Running)
    (hwp : iprop(singleThread (Extra := Extra) (.own 1) ∗ ownMtFrag f0) ⊢
      |={⊤, ⊤}=> wpStop (Extra := Extra) prog stop mainTid ⊤ s0.rip always cpuPre) :
    ∀ ms' tr, MtStepsTrace prog (MtState.ofSingle s0) ms' tr →
      always ms' tr ∧
      (stop ms' tr ∨ (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU prog ms' ms'')) := by
  intro ms' tr hstepsTrace
  obtain ⟨k, hstepsN⟩ := mtStepsTraceN_of_stepsTrace hstepsTrace
  let g0 := GhostMtState.ofSingle s0
  have hge0 : g0.shared.groupExit = none := by simp [g0, GhostMtState.ofSingle_shared, SharedState.ofSingle, hrun]
  have hts0 : g0.threads mainTid = some (ThreadState.ofSingle s0) := by
    rw [show g0 = GhostMtState.ofSingle s0 from rfl, GhostMtState.ofSingle_threads]; simp
  have hinit_ent :
      (UPred.ownM (M := IResUR (X86MtGF Extra)) (initX86MtRes g0 f0 0) : X86MtIPropFor Extra) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
          (|={⊤, ⊤}=> (wpStop (Extra := Extra) prog stop mainTid ⊤ s0.rip always cpuPre ∗
            MtStateInterpStop prog stop g0 [] always cpuPre))) := by
    refine (ownM_initX86MtResDq_entails g0 f0 0 (.own 1)).trans ?_
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
    have hre : ∀ A B F S : X86MtIPropFor Extra,
        iprop(A ∗ B ∗ F ∗ S) ⊢ iprop((S ∗ F) ∗ (A ∗ B)) := fun _ _ _ _ =>
      (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_comm.mp).trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
    refine (hre _ _ _ _).trans ?_
    exact (Iris.BI.sep_mono hwp (mtStateInterpStop_ofSingle_init hcpu hrun hvec hkm hva hsig halw0)).trans
      fupd_frame_r
  let m0 := 2 * k + 3
  let x0 : ValidAt (IResUR (X86MtGF Extra)) m0 :=
    ⟨initX86MtRes g0 f0 0, initX86MtResDq_validN hrel (by trivial) m0⟩
  obtain ⟨lc1, hlc1_le, x1, hx1⟩ := fupd_elim_holds_lc (by omega : 0 + 1 ≤ m0)
    (hinit_ent m0 x0 (ORA.ordN_refl _))
  have hlc1_zero : lc1 = 0 := Nat.le_zero.mp hlc1_le
  subst hlc1_zero
  have htc0 :
      threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g0 mainTid ⊤ =
        wpStop prog stop mainTid ⊤ s0.rip always cpuPre := by
    rw [threadCont_eq, threadNext_eq]
    simp only [hge0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      hts0, ThreadState.ofSingle, hrun, execStatus_beq_running]
    rw [threadContOf_running, wpStop_eq_carrier]
  have hx1_pool :
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
            MtStateInterpStop prog stop g0 [] always cpuPre ∗
            threadPoolWp prog stop always cpuPre g0 (g0.nextTid - 1)) m0 x1 := by
    have hcomb :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              wpStop prog stop mainTid ⊤ s0.rip always cpuPre ∗
              MtStateInterpStop prog stop g0 [] always cpuPre) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              MtStateInterpStop prog stop g0 [] always cpuPre ∗
              threadPoolWp prog stop always cpuPre g0 (g0.nextTid - 1)) := by
      have hnt : g0.nextTid - 1 = 1 := rfl
      rw [hnt]
      change iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              wpStop prog stop mainTid ⊤ s0.rip always cpuPre ∗
              MtStateInterpStop prog stop g0 [] always cpuPre) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              MtStateInterpStop prog stop g0 [] always cpuPre ∗
              (emp ∗ threadCont (wpStopCarrier prog stop always cpuPre) g0 mainTid ⊤))
      rw [htc0]
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
      exact Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.emp_sep.mpr)
    exact hcomb m0 x1 hx1
  rcases mt_wp_adequacy_steps halw_wake hstop_term hstepsN g0 rfl [] 0 m0 (by omega) ⟨x1, hx1_pool⟩ with
    ⟨halw', hstop'⟩ | ⟨hge', g', hg'_ms, lc', m', hslack', z, hz⟩
  · exact ⟨halw', Or.inl hstop'⟩
  · have ⟨hwf', halw'⟩ : MtStateWf cpuPre g' ∧ always g'.ms tr := by
      have he :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
                MtStateInterpStop prog stop g' tr always cpuPre ∗
                threadPoolWp prog stop always cpuPre g' (g'.nextTid - 1)) ⊢
            ⌜MtStateWf cpuPre g' ∧ always g'.ms tr⌝ := by
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans ?_)))
        rw [mtStateInterpStop_eq]
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans ?_)
        exact (Iris.BI.and_intro Iris.BI.sep_elim_left
          (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)).trans Iris.BI.pure_and.mp
      exact he m' z hz
    rw [hg'_ms] at halw'
    have hge'_g : g'.shared.groupExit = none := by rw [GhostMtState.shared, hg'_ms]; exact hge'
    refine ⟨halw', Or.inr ⟨by rw [← hg'_ms]; exact (mtStateWf_procStatus_running_iff hwf').mpr hge'_g, ?_⟩⟩
    obtain ⟨t, ts, hts, hrun_t⟩ := hwf'.2.2.2.2.2.2.2.2.2.1 hge'_g
    obtain ⟨os, hl_t⟩ := GhostMtState.threads_eq_some_iff.mp hts
    have hms_t : g'.ms.threads os = some ts := ((mtStateWf_coupled hwf').2.1 t os ts hl_t hrun_t).2.2
    obtain ⟨h1, hlt⟩ := mtStateWf_tid_bounds hwf' hts
    have hle_next : t ≤ g'.nextTid - 1 := Nat.le_sub_one_of_lt hlt
    cases hfw : ts.futexWait with
    | some uaddr =>
      exact ⟨_, os, MtStep.futex_spurious_wake (rcx' := 0#64) (r11' := 0#64) hge' (hg'_ms ▸ hms_t) hrun_t hfw⟩
    | none =>
      have htc_t :
          threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g' t ⊤ =
            wpStop prog stop t ⊤ ts.rip always cpuPre := by
        rw [threadCont_eq, threadNext_eq]
        simp only [hge'_g, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          hts, hrun_t, execStatus_beq_running, hfw]
        rw [threadContOf_running, wpStop_eq_carrier]
      have hguard_t : ∀ ts', g'.threads t = some ts' → ts'.status = .Running →
          ts'.rip = ts.rip ∧ ts'.futexWait = none := by
        intro ts' hts' _
        rw [hts] at hts'; cases hts'
        exact ⟨rfl, hfw⟩
      have hprog_fupd :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
                MtStateInterpStop prog stop g' tr always cpuPre ∗
                threadPoolWp prog stop always cpuPre g' (g'.nextTid - 1)) ⊢
          iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
                (|={⊤, ∅}=> ⌜stop g'.ms tr ∨ ThreadCanStepOrDone prog g' t⌝) ∗
                (iprop(emp) : X86MtIPropFor Extra)) := by
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
        refine (Iris.BI.sep_mono .rfl (threadPoolWp_split h1 hle_next).1).trans ?_
        rw [htc_t]
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine Iris.BI.sep_mono ?_ (Iris.BI.Affine.affine (PROP := X86MtIPropFor Extra))
        refine Iris.BI.sep_comm.mp.trans ?_
        conv => lhs; rw [wpStop_unfold]
        rw [wpPreStop_eq, wpOneStepStop_eq]
        refine ((Iris.BI.sep_mono ((Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) g').trans
          (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
        refine ((Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hguard_t))).trans
          (Iris.BI.wand_elim .rfl)).trans ?_
        exact fupd_mono ((Iris.BI.or_mono .rfl Iris.BI.sep_elim_left).trans Iris.BI.pure_or.mpr)
      obtain ⟨lc'', _, z', hz'⟩ := fupd_elim_holds_lc_frame hslack' (hprog_fupd m' z hz)
      have hcan_e :
          iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth lc'' ∗
                ⌜stop g'.ms tr ∨ ThreadCanStepOrDone prog g' t⌝ ∗
                (iprop(emp) : X86MtIPropFor Extra)) ⊢
            ⌜stop g'.ms tr ∨ ThreadCanStepOrDone prog g' t⌝ :=
        Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))
      rcases hcan_e _ z' hz' with hstop' | hcan
      · exact False.elim (hstop_term g'.ms tr hstop' ((mtStateWf_procStatus_running_iff hwf').mpr hge'_g))
      · rw [threadCanStepOrDone_eq] at hcan
        rcases hcan with hsome | hcan_t
        · simp [hge'_g] at hsome
        · rw [hl_t] at hcan_t
          rcases hcan_t with hnotrun | ⟨ms'', hstep⟩
          · simp only [ThreadState.isRunnable, hrun_t, hfw, Option.isNone_none, Bool.and_true] at hnotrun
            exact absurd hnotrun (by decide)
          · exact ⟨ms'', os, hg'_ms ▸ hstep⟩

/-- Multi-threaded SC partial-correctness adequacy into `X86.Process.ProcessPartialRunsTo`,
    with `£ 1` later credits and arbitrary user cameras `{Extra : ExtraGF}`. -/
theorem mt_wp_adequacy_processPartialRunsTo {Extra : ExtraGF}
    {prog : X86.Program}
    {post : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List X86.Effect → Prop}
    {always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {s0 : X86.State} {f0 : X86MtMachineFrag}
    (hrun : s0.status = .Running)
    (hcpu : cpuPre s0.cpu)
    (hvec : s0.vecHi = VecHiFile.empty)
    (hkm : s0.kmasks = KMaskRegFile.empty)
    (hva : X86UserVaMapped s0.mem)
    (hsig : X86MtSigStateInv (GhostMtState.ofSingle s0))
    (hrel : X86MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (halw0 : always (MtState.ofSingle s0) [])
    (halw_wake : AlwaysSpuriousWakePreserved always)
    (hwp : iprop(singleThread (Extra := Extra) (.own 1) ∗ ownMtFrag f0) ⊢
      |={⊤, ⊤}=> wpStop (Extra := Extra) prog (termStop post oom tracePost)
        mainTid ⊤ s0.rip always cpuPre) :
    X86.Process.ProcessPartialRunsTo prog (MtState.ofSingle s0) post oom tracePost always := by
  intro ms' tr hsteps
  rcases mt_wpStop_adequacy hrun hcpu hvec hkm hva hsig hrel halw0 halw_wake
      (fun _ _ => termStop_not_running) hwp ms' tr hsteps with ⟨halw', hdone | hrun'⟩
  · refine ⟨halw', ?_⟩
    rcases hdone with ⟨out, hto, hp, htp⟩ | ⟨hoom, ho⟩
    · exact Or.inl ⟨out, hto, hp, htp⟩
    · exact Or.inr (Or.inl ⟨hoom, ho⟩)
  · exact ⟨halw', Or.inr (Or.inr hrun')⟩

/-- Whole-binary multi-threaded SC partial-correctness adequacy into
    `X86.Process.ElfPartialRunsTo`, universally quantified over all CPU feature profiles `cpu`
    satisfying `cpuPre` and all `inputs` satisfying `pre`. -/
theorem mt_wp_adequacy_elfPartialRunsTo {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {prog : X86.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List X86.Effect → Prop}
    {always : ProcessInputs → MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        ∃ (s0 : X86.State) (f0 : X86MtMachineFrag),
          loadState img inputs cpu = .ok s0 ∧
          s0.status = .Running ∧
          s0.cpu = cpu ∧
          s0.vecHi = VecHiFile.empty ∧
          s0.kmasks = KMaskRegFile.empty ∧
          X86UserVaMapped s0.mem ∧
          X86MtSigStateInv (GhostMtState.ofSingle s0) ∧
          X86MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧
          always inputs (MtState.ofSingle s0) [] ∧
          AlwaysSpuriousWakePreserved (always inputs) ∧
          (iprop(singleThread (Extra := Extra) (.own 1) ∗ ownMtFrag f0) ⊢
            |={⊤, ⊤}=> wpStop (Extra := Extra) prog
              (termStop (post inputs) (oom inputs) (tracePost inputs))
              mainTid ⊤ s0.rip (always inputs) cpuPre)) :
    X86.Process.ElfPartialRunsTo elfBytes pre post oom prog tracePost always cpuPre := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre => ?_⟩
  obtain ⟨s0, f0, hload, hst, hcpu_eq, hvec, hkm, hva, hsig, hrel, halw0, halw_wake, hwp⟩ :=
    hrun cpu hcpu inputs hpre
  exact ⟨s0, hload,
    mt_wp_adequacy_processPartialRunsTo hst (hcpu_eq ▸ hcpu) hvec hkm hva hsig hrel halw0 halw_wake hwp⟩

end X86.Concurrent
