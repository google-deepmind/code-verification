/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.MtSignal
public import Arm64.Trusted.Process.MtSemantics

/-!
# Asynchronous AArch64 Signal Preemption Invariants & Lifting (`ProofLib.Arm64.Concurrent.SignalPreempt`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: General operational-semantics infrastructure for verifying user-space runtimes
  that use Linux AArch64 POSIX signals (in particular `SIGURG` = `23`) for asynchronous thread
  preemption (including signal-handler `ucontext` call-injection and register-save/restore
  preemption stubs):
  1. **`MtSigStateInvSigUrg`**: multi-threaded signal-state invariant permitting queued/deliverable
     `SIGURG` (across per-thread `sigPending` and process-wide `sharedSigPending`, alongside
     blocked `SIGABRT`) with preservation under `execInst`/`execThreadPure`, `MtTgkillStep`,
     `MtDeliverSigStep`, `MtSigReturnStep`, `MtFutexSignalWakeStep`, `MtRtSigactionFlushStep`,
     and `MtEnvStep`.
  2. **`UserRegsEquiv` / `UserRegsEquivAt`**: architectural thread-state equivalence modulo the
     `X27` scratch/link register clobbered by indirect `RET (X27)` preemption stubs.
  3. **`MemPreservedOutside`**: exact byte-cell memory framing outside a downward scratch stack
     window `[lo, hi)`.
  4. **`PreemptObliviousPred`**: preemption-oblivious thread-and-memory predicates preserved under
     `UserRegsEquiv` and `MemPreservedOutside stackLo (sp - 8)` plus compositional combinators.
  5. **Asynchronous `MtStep` lifting**: `IsDeliverSigStep`, `CoopMtStep`, `SigUrgRoundTripSpec`,
     `preempt_oblivious_partial_safety_lifting`, and `sigurg_handler_composition_lemma` combining
     blocked (no-op `rt_sigreturn`) and preempting (`pushCall` + register-save/restore stub) paths.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Concurrent.SignalPreempt

open _root_.Arm64 _root_.Arm64.Process AsmCore

/-! ## 1. `MtSigStateInvSigUrg`: Multi-Threaded `SIGURG` Signal Invariant -/

/-- Multi-threaded signal/rlimit invariant permitting asynchronous `SIGURG` (`23`) delivery:
    - process resource limits remain unbounded (`ms.shared.rlimits = {}`),
    - process-wide `sharedSigPending` may contain only `SIGURG`,
    - every thread has no deliverable per-thread pending signal other than `SIGURG`, and
    - only `SIGABRT` and `SIGURG` bits may ever be set in any thread's `sigPending`. -/
@[expose] def MtSigStateInvSigUrg (ms : MtState) : Prop :=
  ms.shared.rlimits = {} ∧
  (ms.shared.sharedSigPending &&& ~~~SIGURG_MASK) = 0#64 ∧
  ∀ t ts, ms.threads t = some ts →
    ((ts.sigPending &&& ~~~ts.sigMask) &&& ~~~SIGURG_MASK) = 0#64 ∧
    (ts.sigPending &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64

/-- Any multi-threaded state with default resource limits, zero `sharedSigPending`, and zero
    per-thread pending signals satisfies `MtSigStateInvSigUrg`. -/
theorem mtSigStateInvSigUrg_of_zero_pending {ms : MtState}
    (hrlim : ms.shared.rlimits = {})
    (hshared : ms.shared.sharedSigPending = 0#64)
    (hpend : ∀ t ts, ms.threads t = some ts → ts.sigPending = 0#64) :
    MtSigStateInvSigUrg ms := by
  refine ⟨hrlim, by rw [hshared]; simp, fun t ts hts => ?_⟩
  rw [hpend t ts hts]; simp

private theorem sigUrg_or_deliv {p m : BitVec 64}
    (h : ((p &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64) :
    (((p ||| SIGURG_MASK) &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi0 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hi0 ⊢
  cases hp : p[i]'hi <;> cases hm : m[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;> simp_all

private theorem sigUrg_or_only {p : BitVec 64}
    (h : (p &&& ~~~SIGURG_MASK) = 0#64) :
    ((p ||| SIGURG_MASK) &&& ~~~SIGURG_MASK) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi0 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hi0 ⊢
  cases hp : p[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;> simp_all

private theorem sigUrg_or_allow {p : BitVec 64}
    (h : (p &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64) :
    ((p ||| SIGURG_MASK) &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi0 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hi0 ⊢
  cases hp : p[i]'hi <;> cases ha : SIGABRT_MASK[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;> simp_all

private theorem sigAbrt_or_allow {p : BitVec 64}
    (h : (p &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64) :
    ((p ||| SIGABRT_MASK) &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi0 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hi0 ⊢
  cases hp : p[i]'hi <;> cases ha : SIGABRT_MASK[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;> simp_all

private theorem sigAbrt_or_deliv_masked {p m : BitVec 64}
    (h : ((p &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64)
    (hmask : (m &&& SIGABRT_MASK) = SIGABRT_MASK) :
    (((p ||| SIGABRT_MASK) &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi0 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h
  have him := congrArg (fun bv : BitVec 64 => bv[i]'hi) hmask
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hi0 him ⊢
  cases hp : p[i]'hi <;> cases hm : m[i]'hi <;> cases ha : SIGABRT_MASK[i]'hi <;>
    cases hu : SIGURG_MASK[i]'hi <;> simp_all

private theorem sigBit_clear_only {p bit : BitVec 64}
    (h : (p &&& ~~~SIGURG_MASK) = 0#64) :
    ((p &&& ~~~bit) &&& ~~~SIGURG_MASK) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi0 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi0 ⊢
  cases hp : p[i]'hi <;> cases hb : bit[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;> simp_all

private theorem sigBit_clear_allow {p bit : BitVec 64}
    (h : (p &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64) :
    ((p &&& ~~~bit) &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi0 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hi0 ⊢
  cases hp : p[i]'hi <;> cases hb : bit[i]'hi <;> cases ha : SIGABRT_MASK[i]'hi <;>
    cases hu : SIGURG_MASK[i]'hi <;> simp_all

private theorem sigBit_clear_deliv_same {p m bit : BitVec 64}
    (h : ((p &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64) :
    (((p &&& ~~~bit) &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi0 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi0 ⊢
  cases hp : p[i]'hi <;> cases hb : bit[i]'hi <;> cases hm : m[i]'hi <;>
    cases hu : SIGURG_MASK[i]'hi <;> simp_all

private theorem sigabrt_disjoint_unblockable :
    (SIGABRT_MASK &&& SIG_UNBLOCKABLE_MASK) = 0#64 := by decide

private theorem sigUrg_deliv_grow {p m extra : BitVec 64}
    (h1 : ((p &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64)
    (h2 : (p &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64) :
    ((p &&& ~~~((m ||| extra) &&& ~~~SIG_UNBLOCKABLE_MASK)) &&& ~~~SIGURG_MASK) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi1 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h1
  have hi2 := congrArg (fun bv : BitVec 64 => bv[i]'hi) h2
  have hi3 := congrArg (fun bv : BitVec 64 => bv[i]'hi) sigabrt_disjoint_unblockable
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hi1 hi2 hi3 ⊢
  cases hp : p[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;>
    cases ha : SIGABRT_MASK[i]'hi <;> cases hm : m[i]'hi <;>
    cases hunb : SIG_UNBLOCKABLE_MASK[i]'hi <;> simp_all

private theorem sigUrg_clear_deliv_grow {p m extra bit : BitVec 64}
    (h1 : ((p &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64)
    (h2 : (p &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64) :
    (((p &&& ~~~bit) &&& ~~~((m ||| extra) &&& ~~~SIG_UNBLOCKABLE_MASK)) &&& ~~~SIGURG_MASK) = 0#64 :=
  sigBit_clear_deliv_same (sigUrg_deliv_grow h1 h2)

private theorem sigUrg_deliv_of_no_abrt {p m : BitVec 64}
    (hallow : (p &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64)
    (hnoAbrt : (p &&& SIGABRT_MASK) = 0#64) :
    ((p &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hi1 := congrArg (fun bv : BitVec 64 => bv[i]'hi) hallow
  have hi2 := congrArg (fun bv : BitVec 64 => bv[i]'hi) hnoAbrt
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hi1 hi2 ⊢
  cases hp : p[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;> cases ha : SIGABRT_MASK[i]'hi <;> simp_all

private theorem sigMaskBit_sigurg : sigMaskBit LINUX_SIGURG = SIGURG_MASK := by decide
private theorem sigMaskBit_sigabrt : sigMaskBit LINUX_SIGABRT = SIGABRT_MASK := by decide

/-- Under `MtSigStateInvSigUrg`, the only standard POSIX signal that can be deliverable on any
    thread is `LINUX_SIGURG` (`23`). -/
theorem isDeliverableSig_eq_sigurg_of_inv {ms : MtState} {tid : Tid} {ts : ThreadState}
    {sig : BitVec 32}
    (hts : ms.threads tid = some ts)
    (hinv : MtSigStateInvSigUrg ms)
    (hdeliv : isDeliverableSig ms ts sig = true) :
    sig = LINUX_SIGURG := by
  have hsh := hinv.2.1
  have ⟨hthDeliv, hthAllow⟩ := hinv.2.2 tid ts hts
  have hzero : (deliverableStdSigs ms ts &&& ~~~SIGURG_MASK) = 0#64 := by
    unfold deliverableStdSigs effectiveSigMask
    apply BitVec.eq_of_getElem_eq; intro i hi
    have h1 := congrArg (fun bv : BitVec 64 => bv[i]'hi) hsh
    have h2 := congrArg (fun bv : BitVec 64 => bv[i]'hi) hthDeliv
    have h3 := congrArg (fun bv : BitVec 64 => bv[i]'hi) hthAllow
    have h4 := congrArg (fun bv : BitVec 64 => bv[i]'hi) sigabrt_disjoint_unblockable
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 h3 h4 ⊢
    cases hp : ts.sigPending[i]'hi <;> cases hs : ms.shared.sharedSigPending[i]'hi <;>
      cases hm : ts.sigMask[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;>
      cases ha : SIGABRT_MASK[i]'hi <;> cases hunb : SIG_UNBLOCKABLE_MASK[i]'hi <;> simp_all
  unfold isDeliverableSig at hdeliv
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hdeliv
  obtain ⟨hstd, hne⟩ := hdeliv
  by_cases hUrg : sig = LINUX_SIGURG
  · exact hUrg
  · exfalso
    apply hne
    have hbitSub : (sigMaskBit sig &&& SIGURG_MASK) = 0#64 := by
      have hrange : 1 ≤ sig.toNat ∧ sig.toNat ≤ 31 := decide_eq_true_eq.mp hstd
      have hne23 : sig.toNat ≠ 23 := fun h => hUrg (BitVec.eq_of_toNat_eq (by simpa [LINUX_SIGURG] using h))
      have hne22 : sig.toNat - 1 ≠ 22 := by omega
      have hfin : ∀ k : Fin 31, k.val ≠ 22 → ((1#64 <<< k.val) &&& SIGURG_MASK) = 0#64 := by decide
      have hcond : decide (1 ≤ sig.toNat ∧ sig.toNat ≤ 64) = true := decide_eq_true (by omega)
      unfold sigMaskBit
      simp only [hcond, ↓reduceIte]
      exact hfin ⟨sig.toNat - 1, by omega⟩ hne22
    apply BitVec.eq_of_getElem_eq; intro i hi
    have h0 := congrArg (fun bv : BitVec 64 => bv[i]'hi) hzero
    have hb := congrArg (fun bv : BitVec 64 => bv[i]'hi) hbitSub
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at h0 hb ⊢
    cases hd : (deliverableStdSigs ms ts)[i]'hi <;> cases hs : (sigMaskBit sig)[i]'hi <;>
      cases hu : SIGURG_MASK[i]'hi <;> simp_all

private theorem invalidateOtherMonitors_sig {threads : Tid → Option ThreadState}
    {writerTid : Tid} {m1 m2 : Memory} {t : Tid} {ts : ThreadState}
    (h : MtState.invalidateOtherMonitors threads writerTid m1 m2 t = some ts) :
    ∃ ts0, threads t = some ts0 ∧ ts.sigPending = ts0.sigPending ∧ ts.sigMask = ts0.sigMask := by
  unfold MtState.invalidateOtherMonitors at h
  split at h
  · exact ⟨ts, h, rfl, rfl⟩
  · cases ht : threads t with
    | none => simp [ht] at h
    | some ts0 =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h; exact ⟨ts0, rfl, rfl, rfl⟩

/-- `MtState.applyThreadSingle` preserves `MtSigStateInvSigUrg` whenever the updated single-thread
    OS state maintains default resource limits and the `SIGURG` signal invariant. -/
theorem mtSigStateInvSigUrg_applyThreadSingle {ms : MtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hinv : MtSigStateInvSigUrg ms)
    (hrlim' : s'.os.rlimits = {})
    (hdeliv' : ((s'.os.sigPending &&& ~~~s'.os.sigMask) &&& ~~~SIGURG_MASK) = 0#64)
    (hallow' : (s'.os.sigPending &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64) :
    MtSigStateInvSigUrg (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  refine ⟨hrlim', hinv.2.1, fun t ts' ht => ?_⟩
  simp only [MtState.applyThreadSingle] at ht
  cases invOthers with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    by_cases htid : (t == tid) = true
    · simp only [htid, ↓reduceIte, Option.some.injEq] at ht; subst ht; exact ⟨hdeliv', hallow'⟩
    · simp only [htid] at ht; exact hinv.2.2 t ts' ht
  | true =>
    simp only [↓reduceIte] at ht
    obtain ⟨ts0, hts0, hpend, hmask⟩ := invalidateOtherMonitors_sig ht
    rw [hpend, hmask]
    by_cases htid : (t == tid) = true
    · simp only [htid, ↓reduceIte, Option.some.injEq] at hts0; subst hts0; exact ⟨hdeliv', hallow'⟩
    · simp only [htid] at hts0; exact hinv.2.2 t ts0 hts0

private theorem mtSigStateInvSigUrg_setThread_same_sig {ms : MtState} {tid : Tid}
    {ts ts' : ThreadState} (hts : ms.threads tid = some ts) (hinv : MtSigStateInvSigUrg ms)
    (hpend : ts'.sigPending = ts.sigPending) (hmask : ts'.sigMask = ts.sigMask) :
    MtSigStateInvSigUrg (ms.setThread tid ts') := by
  refine ⟨hinv.1, hinv.2.1, fun t ts'' ht => ?_⟩
  simp only [MtState.setThread] at ht
  by_cases htid : (t == tid) = true
  · simp only [htid, ↓reduceIte, Option.some.injEq] at ht; subst ht
    rw [hpend, hmask]; exact hinv.2.2 tid ts hts
  · simp only [htid] at ht; exact hinv.2.2 t ts'' ht

private theorem mtSigStateInvSigUrg_mtRetVal {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} {ret : BitVec 64}
    (hts : ms.threads tid = some ts) (hinv : MtSigStateInvSigUrg ms)
    (hret : mtRetVal ms tid ts ret ms') : MtSigStateInvSigUrg ms' := by
  obtain ⟨_, _, _, rfl⟩ := hret
  exact mtSigStateInvSigUrg_setThread_same_sig hts hinv rfl rfl

private def OptOsEq {OsExt VmExt : Type} (o : Option (CpuState OsExt VmExt)) (os : OsExt) : Prop :=
  ∀ s', o = some s' → s'.os = os

private theorem optOsEq_none {OsExt VmExt : Type} {os : OsExt} :
    OptOsEq (none : Option (CpuState OsExt VmExt)) os := fun _ h => by cases h

private theorem optOsEq_some {OsExt VmExt : Type} {s' : CpuState OsExt VmExt} {os : OsExt}
    (h : s'.os = os) : OptOsEq (some s') os := fun _ heq => by cases heq; exact h

private theorem optOsEq_ite {OsExt VmExt : Type} {c : Prop} [Decidable c]
    {a b : Option (CpuState OsExt VmExt)} {os : OsExt}
    (ha : OptOsEq a os) (hb : OptOsEq b os) :
    OptOsEq (if c then a else b) os := by split <;> assumption

private theorem sve_execLd1_os {OsExt VmExt : Type} [VmMeta VmExt]
    (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1 kind es msz signed pg zt addr s).os = s.os := by
  unfold Sve.execLd1
  cases kind with
  | normal | nonTemporal =>
    unfold Sve.execLd1Normal; dsimp only; split <;> rfl
  | firstFault | nonFault => rfl

private theorem sve_execSt1_os {OsExt VmExt : Type} [VmMeta VmExt]
    (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execSt1 es msz pg zt addr s).os = s.os := by
  unfold Sve.execSt1; dsimp only; split <;> rfl

private theorem sve_execLd1rq_os {OsExt VmExt : Type} [VmMeta VmExt]
    (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1rq es pg zt addr s).os = s.os := by
  unfold Sve.execLd1rq; dsimp only; split <;> rfl

private theorem sve_execLdN_os {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLdN nreg es pg zt addr s).os = s.os := by
  unfold Sve.execLdN
  have hgo : ∀ (loadOne : Nat → Option (BitVec 2048)) (rem r : Nat) (cur s' : CpuState OsExt VmExt),
      Sve.execLdN.goRegs zt loadOne rem r cur = some s' → s'.os = cur.os := by
    intro loadOne rem; induction rem with
    | zero => intro _ _ _ h; cases h; rfl
    | succ k ih =>
      intro r cur s' h
      dsimp only [Sve.execLdN.goRegs] at h
      cases hl : loadOne r with
      | none => simp only [hl] at h; cases h
      | some z =>
        simp only [hl] at h
        exact ih (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) z) s' h
  dsimp only
  cases hg : Sve.execLdN.goRegs zt (fun r => Sve.execLdN.goLane nreg es addr s (s.readPReg (pg.zeroExtend 4)) r (es.lanes s.sve.vlBytes) 0 0#2048) nreg 0 s with
  | none => rfl
  | some s' => exact hgo _ nreg 0 s s' hg

private theorem sve_execStN_os {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execStN nreg es pg zt addr s).os = s.os := by
  unfold Sve.execStN; dsimp only; split <;> rfl

private theorem execSveInst_os_eq {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s : CpuState OsExt VmExt) :
    (execSveInst op s).os = s.os := by
  unfold execSveInst
  have h1 : OptOsEq (Sve.execMemOrCtrl? op s) s.os := by
    cases op <;> (
      dsimp only [Sve.execMemOrCtrl?]
      repeat' (first
        | exact optOsEq_none
        | exact optOsEq_some rfl
        | exact optOsEq_some (sve_execLd1_os _ _ _ _ _ _ _ _)
        | exact optOsEq_some (sve_execSt1_os _ _ _ _ _ _)
        | exact optOsEq_some (sve_execLd1rq_os _ _ _ _ _)
        | exact optOsEq_some (sve_execLdN_os _ _ _ _ _ _)
        | exact optOsEq_some (sve_execStN_os _ _ _ _ _ _)
        | refine optOsEq_ite ?_ ?_
        | split))
  have h2 : OptOsEq (Sve.execArith? op s) s.os := by
    cases op <;> (
      dsimp only [Sve.execArith?]
      repeat' (first | exact optOsEq_none | exact optOsEq_some rfl | refine optOsEq_ite ?_ ?_ | split))
  have h3 : OptOsEq (Sve.execFp? op s) s.os := by
    cases op <;> (
      dsimp only [Sve.execFp?]
      repeat' (first | exact optOsEq_none | exact optOsEq_some rfl | refine optOsEq_ite ?_ ?_ | split))
  split
  · rfl
  · split
    · rfl
    · cases hm : Sve.execMemOrCtrl? op s with
      | some s' => exact h1 s' hm
      | none =>
        cases ha : Sve.execArith? op s with
        | some s' => exact h2 s' ha
        | none =>
          cases hf : Sve.execFp? op s with
          | some s' => exact h3 s' hf
          | none => rfl

private theorem execInstPure_os_eq (inst : Instr) (s : Arm64.State) :
    (execInstPure inst s).os = s.os := by
  have hite : ∀ {c : Prop} [Decidable c] {a b : Arm64.State},
      a.os = s.os → b.os = s.os → (if c then a else b).os = s.os := by
    intro c _ a b ha hb; split <;> assumption
  have hsimdr : ∀ {rd : BitVec 5} {r : Except String (BitVec 128)} {s1 : Arm64.State},
      s1.os = s.os → (applySimdResult s1 rd r).os = s.os := by
    intro rd r s1 h1; unfold applySimdResult; cases r <;> simpa [CpuState.advancePC, CpuState.writeVReg128, CpuState.setStatus]
  have hsimds : ∀ {rd : BitVec 5} {r : Except String (BitVec 128)} {sf : Option (BitVec 32)} {s1 : Arm64.State},
      s1.os = s.os → (applySimdSatResult s1 rd r sf).os = s.os := by
    intro rd r sf s1 h1; unfold applySimdSatResult; cases r <;> cases sf <;>
      simpa [CpuState.advancePC, CpuState.writeVReg128, CpuState.orFpsr, CpuState.setStatus]
  have hsimdld : ∀ (sz : SimdMemSize) (m : Memory) (n : Nat) (vt : VReg) (addr : BitVec 64) (s1 : Arm64.State),
      s1.os = s.os → (simdLoadRegs sz m n vt addr s1).os = s.os := by
    intro sz m n; induction n with
    | zero => intro _ _ _ h; exact h
    | succ k ih => intro vt addr s1 h; dsimp only [simdLoadRegs]; exact ih _ _ _ (by simpa [CpuState.writeVReg128] using h)
  have hsimdldu : ∀ (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize) (m : Memory) (n : Nat) (vt : VReg) (addr : BitVec 64) (s1 : Arm64.State),
      s1.os = s.os → (simdLoadRegsUntag untag sz m n vt addr s1).os = s.os := by
    intro untag sz m n; induction n with
    | zero => intro _ _ _ h; exact h
    | succ k ih => intro vt addr s1 h; dsimp only [simdLoadRegsUntag]; exact ih _ _ _ (by simpa [CpuState.writeVReg128] using h)
  cases inst with
  | sve op => exact execSveInst_os_eq op s
  | _ =>
    dsimp only [execInstPure, execAddSubImm, execLogicalImm, execLogicalShift, execAddSubShift,
      execAddSubExt, execAddSubCarry, execCondCompare, execMoveWide, execBitfield, execCondSelect,
      execDataProc1, execDataProc2, execDataProc3, execLdr, execLdrLit, execStr, execLdp, execStp]
    repeat' (first
      | rfl
      | exact hsimdld _ _ _ _ _ _ rfl
      | exact hsimdldu _ _ _ _ _ _ _ rfl
      | (dsimp only [CpuState.advancePC, CpuState.setPC, CpuState.setStatus, CpuState.setPState,
          CpuState.setFpsr, CpuState.orFpsr, CpuState.setFpcr, CpuState.setDit, CpuState.stepExclOracle,
          CpuState.writeReg, CpuState.writeReg64, CpuState.writeReg32,
          CpuState.writeVReg128, CpuState.writeVReg64, CpuState.writeVReg32, CpuState.setMem,
          CpuState.setExclMon, CpuState.clearExclMon];
          first | rfl | exact hsimdld _ _ _ _ _ _ rfl | exact hsimdldu _ _ _ _ _ _ _ rfl)
      | refine hite ?_ ?_
      | refine hsimdr ?_
      | refine hsimds ?_
      | split)

private theorem execInstCore_rel_os_eq (inst : Instr) {s s' : Arm64.State}
    (h : (execInstCore inst s).Rel s') : s'.os = s.os := by
  unfold execInstCore at h
  split at h
  · split at h
    · cases h; rfl
    · extract_lets op at h
      split at h
      · cases h; rfl
      · rcases h with ⟨_, rfl⟩; rfl
  · cases h; exact execInstPure_os_eq inst s

/-- Every non-`SVC #0` instruction step under `Arm64.execInst` preserves `s.os`. -/
theorem execInst_rel_os_eq (inst : Instr) {s s' : Arm64.State}
    (h : (execInst inst s).Rel s') : s'.os = s.os := by
  unfold execInst at h
  split at h
  · split at h
    · exact execInstCore_rel_os_eq inst (s := { s with sve := { s.sve with pendingMovprfx := none } }) h
    · cases h; rfl
  · exact execInstCore_rel_os_eq inst h

/-- Every non-`SVC #0` instruction transition (`applyThreadExec` on `execInst`) preserves
    `MtSigStateInvSigUrg`. -/
theorem mtSigStateInvSigUrg_applyThreadExec {ms : MtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} (inst : Instr)
    (hts : ms.threads tid = some ts) (hinv : MtSigStateInvSigUrg ms)
    (hexec : (execInst inst (ms.toThreadSingle ts)).Rel s') :
    MtSigStateInvSigUrg (applyThreadExec ms tid ts inst s') := by
  have ⟨hdeliv, hallow⟩ := hinv.2.2 tid ts hts
  have hs' : s'.os = (ms.toThreadSingle ts).os := execInst_rel_os_eq inst hexec
  exact mtSigStateInvSigUrg_applyThreadSingle hinv
    (by rw [hs']; exact hinv.1) (by rw [hs']; exact hdeliv) (by rw [hs']; exact hallow)

/-- Every pure non-`SVC #0` instruction step (`execThreadPure`) preserves `MtSigStateInvSigUrg`. -/
theorem mtSigStateInvSigUrg_execThreadPure {ms : MtState} {tid : Tid} {ts : ThreadState}
    (inst : Instr) (hts : ms.threads tid = some ts) (hinv : MtSigStateInvSigUrg ms) :
    MtSigStateInvSigUrg (execThreadPure ms tid ts inst) := by
  have ⟨hdeliv, hallow⟩ := hinv.2.2 tid ts hts
  have hs' : (execInstPure inst (ms.toThreadSingle ts)).os = (ms.toThreadSingle ts).os :=
    execInstPure_os_eq inst (ms.toThreadSingle ts)
  exact mtSigStateInvSigUrg_applyThreadSingle hinv
    (by rw [hs']; exact hinv.1) (by rw [hs']; exact hdeliv) (by rw [hs']; exact hallow)

/-- `MtTgkillStep` preserves `MtSigStateInvSigUrg` whenever any standard POSIX signal sent is
    either `LINUX_SIGURG` or `LINUX_SIGABRT` (with `hsvc` covering single-thread `SIGABRT`
    delegation and `habrtMasked` covering multi-thread queued `SIGABRT`). -/
theorem mtSigStateInvSigUrg_tgkill {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState}
    (hts : ms.threads tid = some ts)
    (hinv : MtSigStateInvSigUrg ms)
    (hstep : MtTgkillStep prog ms tid ts ms')
    (hsigOk : isStdSig ((ts.regs.read 2#5).truncate 32) = true →
      (ts.regs.read 2#5).truncate 32 = LINUX_SIGURG ∨
      (ts.regs.read 2#5).truncate 32 = LINUX_SIGABRT)
    (hsvc : (ts.regs.read 2#5).truncate 32 = LINUX_SIGABRT →
      ∀ s', evalSvcRel prog.svc (ms.toThreadSingle ts) s' →
        s'.os.rlimits = {} ∧
        ((s'.os.sigPending &&& ~~~s'.os.sigMask) &&& ~~~SIGURG_MASK) = 0#64 ∧
        (s'.os.sigPending &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64)
    (habrtMasked : (ts.regs.read 2#5).truncate 32 = LINUX_SIGABRT →
      ∀ tts, ms.threads ((ts.regs.read 1#5).truncate 32).toNat = some tts →
        (tts.sigMask &&& SIGABRT_MASK) = SIGABRT_MASK) :
    MtSigStateInvSigUrg ms' := by
  have ⟨hdeliv, hallow⟩ := hinv.2.2 tid ts hts
  have htrap : ∀ msg, MtSigStateInvSigUrg
      (ms.applyThreadSingle tid ts ((ms.toThreadSingle ts).setStatus (.Exception msg)) none false) :=
    fun _ => mtSigStateInvSigUrg_applyThreadSingle hinv hinv.1 hdeliv hallow
  unfold MtTgkillStep at hstep
  extract_lets s tgid targetTid sig at hstep
  split at hstep
  · exact mtSigStateInvSigUrg_mtRetVal hts hinv hstep
  split at hstep
  · cases htarget : ms.threads targetTid.toNat with
    | none =>
      simp only [htarget] at hstep
      split at hstep
      · exact mtSigStateInvSigUrg_mtRetVal hts hinv hstep
      · subst hstep; exact htrap _
    | some tts =>
      simp only [htarget] at hstep
      split at hstep
      · exact mtSigStateInvSigUrg_mtRetVal hts hinv hstep
      split at hstep
      · exact mtSigStateInvSigUrg_mtRetVal hts hinv hstep
      · subst hstep; exact htrap _
  · cases htarget : ms.threads targetTid.toNat with
    | none =>
      simp only [htarget] at hstep
      exact mtSigStateInvSigUrg_mtRetVal hts hinv hstep
    | some tts =>
      simp only [htarget] at hstep
      split at hstep
      · exact mtSigStateInvSigUrg_mtRetVal hts hinv hstep
      split at hstep
      · exact mtSigStateInvSigUrg_mtRetVal hts hinv hstep
      split at hstep
      · exact mtSigStateInvSigUrg_mtRetVal hts hinv hstep
      split at hstep
      · next hcond =>
        have habrt : sig = LINUX_SIGABRT := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1
        rcases hstep with ⟨_, s', heval, rfl⟩ | ⟨_, hmt⟩
        · have ⟨hr', hd', ha'⟩ := hsvc habrt s' heval
          exact mtSigStateInvSigUrg_applyThreadSingle hinv hr' hd' ha'
        · split at hmt
          · exact mtSigStateInvSigUrg_mtRetVal hts hinv hmt
          · obtain ⟨_, _, _, rfl⟩ := hmt
            have htidEq : targetTid.toNat = tid := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              exact hcond.1.2.trans hcond.1.1.2.symm
            have httsEq : tts = ts := by
              rw [htidEq, hts] at htarget; exact Option.some.inj htarget.symm
            have hmask := habrtMasked habrt tts htarget
            rw [httsEq] at hmask
            refine ⟨hinv.1, hinv.2.1, fun t ts' ht => ?_⟩
            simp only [MtState.setThread] at ht
            by_cases htid : (t == tid) = true
            · simp only [htid, ↓reduceIte, Option.some.injEq] at ht; subst ht
              show (((ts.sigPending ||| sigMaskBit sig) &&& ~~~ts.sigMask) &&& ~~~SIGURG_MASK) = 0#64 ∧
                ((ts.sigPending ||| sigMaskBit sig) &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64
              rw [habrt, sigMaskBit_sigabrt]
              exact ⟨sigAbrt_or_deliv_masked hdeliv hmask, sigAbrt_or_allow hallow⟩
            · simp only [htid] at ht; exact hinv.2.2 t ts' ht
      split at hstep
      · next hstd =>
        split at hstep
        · exact mtSigStateInvSigUrg_mtRetVal hts hinv hstep
        · obtain ⟨_, _, _, rfl⟩ := hstep
          have ⟨htdeliv, htallow⟩ := hinv.2.2 _ tts htarget
          have hqueue : ∀ (p m : BitVec 64),
              ((p &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64 →
              (p &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64 →
              (sig = LINUX_SIGABRT → (m &&& SIGABRT_MASK) = SIGABRT_MASK) →
              (((p ||| sigMaskBit sig) &&& ~~~m) &&& ~~~SIGURG_MASK) = 0#64 ∧
              ((p ||| sigMaskBit sig) &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64 := by
            intro p m hdm ham hmb
            rcases hsigOk hstd with hurg | habrt
            · have hb : sigMaskBit sig = SIGURG_MASK := by change sig = LINUX_SIGURG at hurg; rw [hurg]; exact sigMaskBit_sigurg
              rw [hb]; exact ⟨sigUrg_or_deliv hdm, sigUrg_or_allow ham⟩
            · have hb : sigMaskBit sig = SIGABRT_MASK := by change sig = LINUX_SIGABRT at habrt; rw [habrt]; exact sigMaskBit_sigabrt
              rw [hb]; exact ⟨sigAbrt_or_deliv_masked hdm (hmb habrt), sigAbrt_or_allow ham⟩
          by_cases hself : (targetTid.toNat == tid) = true
          · simp only [hself, ↓reduceIte]
            have htidEq : targetTid.toNat = tid := beq_iff_eq.mp hself
            have httsEq : tts = ts := by
              rw [htidEq, hts] at htarget; exact Option.some.inj htarget.symm
            refine ⟨hinv.1, hinv.2.1, fun t ts' ht => ?_⟩
            simp only [MtState.setThread] at ht
            by_cases htid : (t == tid) = true
            · simp only [htid, ↓reduceIte, Option.some.injEq] at ht; subst ht
              exact hqueue ts.sigPending ts.sigMask hdeliv hallow (fun ha => by
                simpa [httsEq] using habrtMasked ha tts htarget)
            · simp only [htid] at ht; exact hinv.2.2 t ts' ht
          · simp only [hself, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hinv.1, hinv.2.1, fun t ts' ht => ?_⟩
            simp only [MtState.setThread] at ht
            by_cases htgt : (t == targetTid.toNat) = true
            · simp only [htgt, ↓reduceIte, Option.some.injEq] at ht; subst ht
              exact hqueue tts.sigPending tts.sigMask htdeliv htallow (fun ha => habrtMasked ha tts htarget)
            · simp only [htgt, Bool.false_eq_true, ↓reduceIte] at ht
              by_cases htid : (t == tid) = true
              · simp only [htid, ↓reduceIte, Option.some.injEq] at ht; subst ht
                exact ⟨hdeliv, hallow⟩
              · simp only [htid] at ht; exact hinv.2.2 t ts' ht
      · subst hstep; exact htrap _

/-- `MtTgkillStep` sending `SIGURG` (`23`) or performing a `sig = 0` liveness probe unconditionally
    preserves `MtSigStateInvSigUrg` for any `prog : Arm64.Program`. -/
theorem mtSigStateInvSigUrg_tgkill_sigurg {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState}
    (hts : ms.threads tid = some ts) (hinv : MtSigStateInvSigUrg ms)
    (hsig : (ts.regs.read 2#5).truncate 32 = LINUX_SIGURG ∨ (ts.regs.read 2#5).truncate 32 = 0#32)
    (hstep : MtTgkillStep prog ms tid ts ms') :
    MtSigStateInvSigUrg ms' :=
  mtSigStateInvSigUrg_tgkill hts hinv hstep
    (fun hstd => by
      rcases hsig with hurg | h0
      · exact Or.inl hurg
      · rw [h0] at hstd; simp [isStdSig] at hstd)
    (fun habrt => by
      rcases hsig with hurg | h0
      · rw [habrt] at hurg; exact absurd hurg (by decide)
      · rw [habrt] at h0; exact absurd h0 (by decide))
    (fun habrt => by
      rcases hsig with hurg | h0
      · rw [habrt] at hurg; exact absurd hurg (by decide)
      · rw [habrt] at h0; exact absurd h0 (by decide))

private theorem mtSigStateInvSigUrg_forceSigsegvState {ms : MtState} {ts : ThreadState}
    {msg : String} (hinv : MtSigStateInvSigUrg ms) :
    MtSigStateInvSigUrg (forceSigsegvState ms ts msg) := by
  unfold forceSigsegvState
  dsimp only
  split <;> exact ⟨hinv.1, hinv.2.1, hinv.2.2⟩

/-- Asynchronous signal delivery (`MtDeliverSigStep`) for any `sig : BitVec 32` unconditionally
    preserves `MtSigStateInvSigUrg` (clearing at most one pending bit from `sigPending` or
    `sharedSigPending` and only growing `sigMask` outside `SIG_UNBLOCKABLE_MASK`). -/
theorem mtSigStateInvSigUrg_deliverSig {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {sig : BitVec 32}
    (hts : ms.threads tid = some ts) (hinv : MtSigStateInvSigUrg ms)
    (hstep : MtDeliverSigStep ms tid ts sig ms') :
    MtSigStateInvSigUrg ms' := by
  have hsh := hinv.2.1
  have ⟨hdeliv, hallow⟩ := hinv.2.2 tid ts hts
  have hsh' :
      ((if (ts.sigPending &&& sigMaskBit sig) != 0#64 then ms.shared.sharedSigPending
        else ms.shared.sharedSigPending &&& ~~~sigMaskBit sig) &&& ~~~SIGURG_MASK) = 0#64 := by
    split
    · exact hsh
    · exact sigBit_clear_only hsh
  have hprivAllow :
      ((if (ts.sigPending &&& sigMaskBit sig) != 0#64 then ts.sigPending &&& ~~~sigMaskBit sig
        else ts.sigPending) &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64 := by
    split
    · exact sigBit_clear_allow hallow
    · exact hallow
  have hprivSame :
      (((if (ts.sigPending &&& sigMaskBit sig) != 0#64 then ts.sigPending &&& ~~~sigMaskBit sig
         else ts.sigPending) &&& ~~~ts.sigMask) &&& ~~~SIGURG_MASK) = 0#64 := by
    split
    · exact sigBit_clear_deliv_same hdeliv
    · exact hdeliv
  have hsimple : ∀ (ge : Option ExecStatus),
      MtSigStateInvSigUrg {
        shared := { ms.shared with
          sharedSigPending :=
            if (ts.sigPending &&& sigMaskBit sig) != 0#64 then ms.shared.sharedSigPending
            else ms.shared.sharedSigPending &&& ~~~sigMaskBit sig
          groupExit := ge }
        threads := fun t =>
          if t == tid then
            some { ts with
              sigPending :=
                if (ts.sigPending &&& sigMaskBit sig) != 0#64 then ts.sigPending &&& ~~~sigMaskBit sig
                else ts.sigPending }
          else ms.threads t } := by
    intro ge
    refine ⟨hinv.1, hsh', fun t ts' ht => ?_⟩
    by_cases htid : (t == tid) = true
    · simp only [htid, ↓reduceIte, Option.some.injEq] at ht; subst ht
      exact ⟨hprivSame, hprivAllow⟩
    · simp only [htid, Bool.false_eq_true, ↓reduceIte] at ht; exact hinv.2.2 t ts' ht
  unfold MtDeliverSigStep at hstep
  extract_lets bit fromPriv privPending' sharedPending' sa at hstep
  split at hstep
  · subst hstep; exact hsimple _
  split at hstep
  · subst hstep; exact hsimple _
  split at hstep
  · subst hstep; exact hsimple _
  split at hstep
  · cases hdisp : defaultSigDisposition sig <;> (simp only [hdisp] at hstep; subst hstep; exact hsimple _)
  split at hstep
  · subst hstep; exact ⟨hinv.1, hsh, hinv.2.2⟩
  · split at hstep
    · subst hstep; exact mtSigStateInvSigUrg_forceSigsegvState hinv
    · obtain ⟨_, _, _, _, _, rfl⟩ := hstep
      refine ⟨hinv.1, hsh', fun t ts' ht => ?_⟩
      simp only [MtState.setThread] at ht
      by_cases htid : (t == tid) = true
      · simp only [htid, ↓reduceIte, Option.some.injEq] at ht; subst ht
        refine ⟨?_, hprivAllow⟩
        have hgrow := sigUrg_deliv_grow (extra := sa.mask |||
          (if (sa.flags &&& SA_NODEFER == 0#64) then bit else 0#64))
          hdeliv hallow
        rw [← BitVec.or_assoc] at hgrow
        show (((if fromPriv then ts.sigPending &&& ~~~bit else ts.sigPending) &&&
            ~~~((ts.sigMask ||| sa.mask ||| (if (sa.flags &&& SA_NODEFER == 0#64) then bit else 0#64)) &&&
              ~~~SIG_UNBLOCKABLE_MASK)) &&& ~~~SIGURG_MASK) = 0#64
        split
        · exact sigBit_clear_deliv_same hgrow
        · exact hgrow
      · simp only [htid, Bool.false_eq_true, ↓reduceIte] at ht
        obtain ⟨ts0, hts0, hpend, hmask⟩ := invalidateOtherMonitors_sig ht
        rw [hpend, hmask]; exact hinv.2.2 t ts0 hts0

/-- `MtSigReturnStep` preserves `MtSigStateInvSigUrg` whenever the restored `uc_sigmask` does not
    unblock any non-`SIGURG` pending signal on thread `tid`. -/
theorem mtSigStateInvSigUrg_sigReturn_of_mask {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {fromTrampoline : Bool}
    (hts : ms.threads tid = some ts) (hinv : MtSigStateInvSigUrg ms)
    (hmaskOk :
      ((ts.sigPending &&& ~~~((ms.shared.mem.read64 (ts.sp + OFF_SF_UC_SIGMASK)) &&& ~~~SIG_UNBLOCKABLE_MASK)) &&&
        ~~~SIGURG_MASK) = 0#64)
    (hstep : MtSigReturnStep ms tid ts ms' fromTrampoline) :
    MtSigStateInvSigUrg ms' := by
  have ⟨_, hallow⟩ := hinv.2.2 tid ts hts
  unfold MtSigReturnStep at hstep
  dsimp only at hstep
  split at hstep
  · subst hstep; exact mtSigStateInvSigUrg_forceSigsegvState hinv
  split at hstep
  · subst hstep; exact mtSigStateInvSigUrg_setThread_same_sig hts hinv rfl rfl
  · cases hps : decodePstate? (ms.shared.mem.read64 (ts.sp + OFF_SF_MC_PSTATE)) with
    | none => simp only [hps] at hstep; subst hstep; exact mtSigStateInvSigUrg_forceSigsegvState hinv
    | some p =>
      simp only [hps] at hstep
      cases hres : parseReservedRecs ms.shared.mem ms.shared.cpu (ts.sp + OFF_SF_MC_RESERVED) 256 0 none with
      | badFrame => simp only [hres] at hstep; subst hstep; exact mtSigStateInvSigUrg_forceSigsegvState hinv
      | unmodeled msg =>
        simp only [hres] at hstep; subst hstep
        exact mtSigStateInvSigUrg_setThread_same_sig hts hinv rfl rfl
      | ok fpsr' fpcr' vregs' =>
        simp only [hres] at hstep
        obtain ⟨_, _, _, rfl⟩ := hstep
        refine ⟨hinv.1, hinv.2.1, fun t ts' ht => ?_⟩
        simp only [MtState.setThread] at ht
        by_cases htid : (t == tid) = true
        · simp only [htid, ↓reduceIte, Option.some.injEq] at ht; subst ht
          exact ⟨hmaskOk, hallow⟩
        · simp only [htid] at ht; exact hinv.2.2 t ts' ht

/-- `MtSigReturnStep` preserves `MtSigStateInvSigUrg` whenever `SIGABRT` is not pending on `tid`. -/
theorem mtSigStateInvSigUrg_sigReturn {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {fromTrampoline : Bool}
    (hts : ms.threads tid = some ts) (hinv : MtSigStateInvSigUrg ms)
    (hnoAbrt : (ts.sigPending &&& SIGABRT_MASK) = 0#64)
    (hstep : MtSigReturnStep ms tid ts ms' fromTrampoline) :
    MtSigStateInvSigUrg ms' :=
  mtSigStateInvSigUrg_sigReturn_of_mask hts hinv
    (sigUrg_deliv_of_no_abrt (hinv.2.2 tid ts hts).2 hnoAbrt) hstep

/-- `MtFutexSignalWakeStep` unconditionally preserves `MtSigStateInvSigUrg` for any `sig`. -/
theorem mtSigStateInvSigUrg_futexSignalWake {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {sig : BitVec 32}
    (hts : ms.threads tid = some ts) (hinv : MtSigStateInvSigUrg ms)
    (hstep : MtFutexSignalWakeStep ms tid ts sig ms') :
    MtSigStateInvSigUrg ms' := by
  obtain ⟨_, _, _, hdisj⟩ := hstep
  rcases hdisj with rfl | ⟨_, _, _, _, _, rfl⟩ <;>
    exact mtSigStateInvSigUrg_setThread_same_sig hts hinv rfl rfl

/-- `MtRtSigactionFlushStep` preserves `MtSigStateInvSigUrg` whenever the underlying `evalSvcRel`
    step preserves the caller's single-thread signal invariant. -/
theorem mtSigStateInvSigUrg_rtSigactionFlush {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState}
    (hinv : MtSigStateInvSigUrg ms)
    (hstep : MtRtSigactionFlushStep prog ms tid ts ms')
    (hsvc : ∀ s', evalSvcRel prog.svc (ms.toThreadSingle ts) s' →
      s'.os.rlimits = {} ∧
      ((s'.os.sigPending &&& ~~~s'.os.sigMask) &&& ~~~SIGURG_MASK) = 0#64 ∧
      (s'.os.sigPending &&& ~~~(SIGABRT_MASK ||| SIGURG_MASK)) = 0#64) :
    MtSigStateInvSigUrg ms' := by
  obtain ⟨s', heval, rfl⟩ := hstep
  have ⟨hr', hd', ha'⟩ := hsvc s' heval
  have h1 : MtSigStateInvSigUrg (ms.applyThreadSingle tid ts s' none true) :=
    mtSigStateInvSigUrg_applyThreadSingle hinv hr' hd' ha'
  refine ⟨h1.1, sigBit_clear_only h1.2.1, fun t ts' ht => ?_⟩
  cases hmt : (ms.applyThreadSingle tid ts s' none true).threads t with
  | none => simp [hmt] at ht
  | some tts =>
    simp only [hmt, Option.map_some, Option.some.injEq] at ht
    have ⟨htd, hta⟩ := h1.2.2 t tts hmt
    split at ht
    · subst ht; exact ⟨sigBit_clear_deliv_same htd, sigBit_clear_allow hta⟩
    · subst ht; exact ⟨htd, hta⟩

/-- External environment injection (`MtEnvStep`) preserves `MtSigStateInvSigUrg` for logical clock
    ticks (`.extTick`) and `SIGURG` injections (process-directed or thread-directed). -/
theorem mtSigStateInvSigUrg_envStep {ev : ExtEvent} {ms ms' : MtState}
    (hinv : MtSigStateInvSigUrg ms)
    (hev : (∃ target, ev = .extSignal LINUX_SIGURG target) ∨ (∃ d, ev = .extTick d))
    (hstep : MtEnvStep ev ms ms') :
    MtSigStateInvSigUrg ms' := by
  rcases hev with ⟨target, rfl⟩ | ⟨d, rfl⟩
  · cases target with
    | none =>
      rcases hstep with ⟨_, _, rfl⟩
      rw [sigMaskBit_sigurg]
      exact ⟨hinv.1, sigUrg_or_only hinv.2.1, hinv.2.2⟩
    | some targetTid =>
      rcases hstep with ⟨_, _, tts, htarget, _, rfl⟩
      rw [sigMaskBit_sigurg]
      refine ⟨hinv.1, hinv.2.1, fun t ts' ht => ?_⟩
      simp only [MtState.setThread] at ht
      by_cases htgt : (t == targetTid) = true
      · simp only [htgt, ↓reduceIte, Option.some.injEq] at ht; subst ht
        have ⟨htd, hta⟩ := hinv.2.2 targetTid tts htarget
        exact ⟨sigUrg_or_deliv htd, sigUrg_or_allow hta⟩
      · simp only [htgt, Bool.false_eq_true, ↓reduceIte] at ht
        exact hinv.2.2 t ts' ht
  · rcases hstep with ⟨_, rfl⟩
    exact ⟨hinv.1, hinv.2.1, hinv.2.2⟩

/-! ## 2. `UserRegsEquiv` & `UserRegsEquivAt` (Register Equivalence Modulo `X27`) -/

/-- Exact user-visible architectural thread-state equality (all registers, flags, `FPSR`/`FPCR`,
    `DIT`, SIMD registers, TLS base, signal mask, and alternate signal stack match identically). -/
@[expose] def ExactUserRegs (ts₁ ts₂ : ThreadState) : Prop :=
  ts₁.pc = ts₂.pc ∧ ts₁.sp = ts₂.sp ∧ ts₁.pstate = ts₂.pstate ∧ ts₁.fpsr = ts₂.fpsr ∧
  ts₁.fpcr = ts₂.fpcr ∧ ts₁.dit = ts₂.dit ∧ ts₁.vregs = ts₂.vregs ∧
  ts₁.tpidrEl0 = ts₂.tpidrEl0 ∧ ts₁.sigMask = ts₂.sigMask ∧
  ts₁.sigAltStack = ts₂.sigAltStack ∧ ts₁.regs = ts₂.regs

/-- User architectural thread-state equivalence modulo the `X27` scratch/link register
    (clobbered by an indirect `RET (X27)` preemption-stub return). -/
@[expose] def UserRegsEquiv (ts₁ ts₂ : ThreadState) : Prop :=
  ts₁.pc = ts₂.pc ∧ ts₁.sp = ts₂.sp ∧ ts₁.pstate = ts₂.pstate ∧ ts₁.fpsr = ts₂.fpsr ∧
  ts₁.fpcr = ts₂.fpcr ∧ ts₁.dit = ts₂.dit ∧ ts₁.vregs = ts₂.vregs ∧
  ts₁.tpidrEl0 = ts₂.tpidrEl0 ∧ ts₁.sigMask = ts₂.sigMask ∧
  ts₁.sigAltStack = ts₂.sigAltStack ∧
  (∀ r : BitVec 5, r ≠ 27#5 → ts₁.regs.read r = ts₂.regs.read r)

/-- User architectural thread-state equivalence modulo `X27`, parameterized by the target
    resumption address `resumePc` in `ts₂.pc`. -/
@[expose] def UserRegsEquivAt (resumePc : BitVec 64) (ts₁ ts₂ : ThreadState) : Prop :=
  ts₂.pc = resumePc ∧ ts₁.sp = ts₂.sp ∧ ts₁.pstate = ts₂.pstate ∧ ts₁.fpsr = ts₂.fpsr ∧
  ts₁.fpcr = ts₂.fpcr ∧ ts₁.dit = ts₂.dit ∧ ts₁.vregs = ts₂.vregs ∧
  ts₁.tpidrEl0 = ts₂.tpidrEl0 ∧ ts₁.sigMask = ts₂.sigMask ∧
  ts₁.sigAltStack = ts₂.sigAltStack ∧
  (∀ r : BitVec 5, r ≠ 27#5 → ts₁.regs.read r = ts₂.regs.read r)

theorem exactUserRegs_of_eq {ts₁ ts₂ : ThreadState} (h : ts₁ = ts₂) : ExactUserRegs ts₁ ts₂ := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem userRegsEquiv_of_exact {ts₁ ts₂ : ThreadState} (h : ExactUserRegs ts₁ ts₂) :
    UserRegsEquiv ts₁ ts₂ := by
  rcases h with ⟨hpc, hsp, hps, hfp, hfpcr, hdit, hvr, htpidr, hsm, hsas, hregs⟩
  exact ⟨hpc, hsp, hps, hfp, hfpcr, hdit, hvr, htpidr, hsm, hsas, fun r _ => by rw [hregs]⟩

theorem userRegsEquiv_refl (ts : ThreadState) : UserRegsEquiv ts ts :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem userRegsEquiv_of_eq {ts₁ ts₂ : ThreadState} (h : ts₁ = ts₂) : UserRegsEquiv ts₁ ts₂ := by
  subst h; exact userRegsEquiv_refl ts₁

theorem userRegsEquiv_symm {ts₁ ts₂ : ThreadState} (h : UserRegsEquiv ts₁ ts₂) :
    UserRegsEquiv ts₂ ts₁ := by
  rcases h with ⟨hpc, hsp, hps, hfp, hfpcr, hdit, hvr, htpidr, hsm, hsas, hregs⟩
  exact ⟨hpc.symm, hsp.symm, hps.symm, hfp.symm, hfpcr.symm, hdit.symm, hvr.symm, htpidr.symm,
    hsm.symm, hsas.symm, fun r hr => (hregs r hr).symm⟩

theorem userRegsEquiv_trans {ts₁ ts₂ ts₃ : ThreadState}
    (h12 : UserRegsEquiv ts₁ ts₂) (h23 : UserRegsEquiv ts₂ ts₃) :
    UserRegsEquiv ts₁ ts₃ := by
  rcases h12 with ⟨hpc1, hsp1, hps1, hfp1, hfpcr1, hdit1, hvr1, htpidr1, hsm1, hsas1, hregs1⟩
  rcases h23 with ⟨hpc2, hsp2, hps2, hfp2, hfpcr2, hdit2, hvr2, htpidr2, hsm2, hsas2, hregs2⟩
  exact ⟨hpc1.trans hpc2, hsp1.trans hsp2, hps1.trans hps2, hfp1.trans hfp2, hfpcr1.trans hfpcr2,
    hdit1.trans hdit2, hvr1.trans hvr2, htpidr1.trans htpidr2, hsm1.trans hsm2, hsas1.trans hsas2,
    fun r hr => (hregs1 r hr).trans (hregs2 r hr)⟩

theorem userRegsEquiv_of_at {ts₁ ts₂ : ThreadState} (h : UserRegsEquivAt ts₁.pc ts₁ ts₂) :
    UserRegsEquiv ts₁ ts₂ := ⟨h.1.symm, h.2⟩

theorem userRegsEquivAt_of_equiv {ts₁ ts₂ : ThreadState} (h : UserRegsEquiv ts₁ ts₂) :
    UserRegsEquivAt ts₁.pc ts₁ ts₂ := ⟨h.1.symm, h.2⟩

theorem userRegsEquiv_iff_at (ts₁ ts₂ : ThreadState) :
    UserRegsEquiv ts₁ ts₂ ↔ UserRegsEquivAt ts₁.pc ts₁ ts₂ :=
  ⟨userRegsEquivAt_of_equiv, userRegsEquiv_of_at⟩

theorem userRegsEquivAt_trans_left {resumePc : BitVec 64} {ts₁ ts₂ ts₃ : ThreadState}
    (h12 : UserRegsEquiv ts₁ ts₂) (h23 : UserRegsEquivAt resumePc ts₂ ts₃) :
    UserRegsEquivAt resumePc ts₁ ts₃ := by
  rcases h12 with ⟨_, hsp1, hps1, hfp1, hfpcr1, hdit1, hvr1, htpidr1, hsm1, hsas1, hregs1⟩
  rcases h23 with ⟨hpc2, hsp2, hps2, hfp2, hfpcr2, hdit2, hvr2, htpidr2, hsm2, hsas2, hregs2⟩
  exact ⟨hpc2, hsp1.trans hsp2, hps1.trans hps2, hfp1.trans hfp2, hfpcr1.trans hfpcr2,
    hdit1.trans hdit2, hvr1.trans hvr2, htpidr1.trans htpidr2, hsm1.trans hsm2, hsas1.trans hsas2,
    fun r hr => (hregs1 r hr).trans (hregs2 r hr)⟩

theorem userRegsEquivAt_trans_right {resumePc : BitVec 64} {ts₁ ts₂ ts₃ : ThreadState}
    (h12 : UserRegsEquivAt resumePc ts₁ ts₂) (h23 : UserRegsEquiv ts₂ ts₃) :
    UserRegsEquivAt resumePc ts₁ ts₃ := by
  rcases h12 with ⟨hpc1, hsp1, hps1, hfp1, hfpcr1, hdit1, hvr1, htpidr1, hsm1, hsas1, hregs1⟩
  rcases h23 with ⟨hpc2, hsp2, hps2, hfp2, hfpcr2, hdit2, hvr2, htpidr2, hsm2, hsas2, hregs2⟩
  exact ⟨hpc2.symm.trans hpc1, hsp1.trans hsp2, hps1.trans hps2, hfp1.trans hfp2,
    hfpcr1.trans hfpcr2, hdit1.trans hdit2, hvr1.trans hvr2, htpidr1.trans htpidr2,
    hsm1.trans hsm2, hsas1.trans hsas2, fun r hr => (hregs1 r hr).trans (hregs2 r hr)⟩

/-! ## 3. `MemPreservedOutside`: Exact Scratch-Stack Memory Framing -/

/-- Exact byte-cell memory preservation outside the half-open unsigned address interval
    `[lo, hi)` (e.g., framing a scratch stack window `[stackLo, origSp - 8)` while leaving
    `[origSp - 8, stackHi)` and all heap/global addresses untouched). -/
@[expose] def MemPreservedOutside (lo hi : BitVec 64) (m₁ m₂ : Memory) : Prop :=
  ∀ a : BitVec 64, ¬ (BitVec.ule lo a = true ∧ BitVec.ult a hi = true) → m₂.cells a = m₁.cells a

theorem memPreservedOutside_refl (lo hi : BitVec 64) (m : Memory) :
    MemPreservedOutside lo hi m m := fun _ _ => rfl

theorem memPreservedOutside_symm {lo hi : BitVec 64} {m₁ m₂ : Memory}
    (h : MemPreservedOutside lo hi m₁ m₂) : MemPreservedOutside lo hi m₂ m₁ :=
  fun a ha => (h a ha).symm

theorem memPreservedOutside_trans {lo hi : BitVec 64} {m₁ m₂ m₃ : Memory}
    (h12 : MemPreservedOutside lo hi m₁ m₂) (h23 : MemPreservedOutside lo hi m₂ m₃) :
    MemPreservedOutside lo hi m₁ m₃ :=
  fun a ha => (h23 a ha).trans (h12 a ha)

/-- Enlarging the scratch interval `[lo, hi) ⊆ [lo', hi')` weakens `MemPreservedOutside`. -/
theorem memPreservedOutside_mono {lo hi lo' hi' : BitVec 64} {m₁ m₂ : Memory}
    (hlo : BitVec.ule lo' lo = true) (hhi : BitVec.ule hi hi' = true)
    (h : MemPreservedOutside lo hi m₁ m₂) : MemPreservedOutside lo' hi' m₁ m₂ := by
  intro a hnot
  apply h a; intro ⟨hloa, hahi⟩; apply hnot
  simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq] at hlo hhi hloa hahi ⊢
  exact ⟨Nat.le_trans hlo hloa, Nat.lt_of_lt_of_le hahi hhi⟩

theorem memPreservedOutside_read8 {lo hi a : BitVec 64} {m₁ m₂ : Memory}
    (h : MemPreservedOutside lo hi m₁ m₂)
    (hout : ¬ (BitVec.ule lo a = true ∧ BitVec.ult a hi = true)) :
    m₂.read8 a = m₁.read8 a := by simp only [Mem.read8, h a hout]

theorem memPreservedOutside_read64 {lo hi a : BitVec 64} {m₁ m₂ : Memory}
    (h : MemPreservedOutside lo hi m₁ m₂)
    (hout : ∀ i : Nat, i < 8 →
      ¬ (BitVec.ule lo (a + BitVec.ofNat 64 i) = true ∧ BitVec.ult (a + BitVec.ofNat 64 i) hi = true)) :
    m₂.read64 a = m₁.read64 a := by
  have hb : ∀ i : Nat, i < 8 → m₂.read8 (a + BitVec.ofNat 64 i) = m₁.read8 (a + BitVec.ofNat 64 i) :=
    fun i hi => memPreservedOutside_read8 h (hout i hi)
  simp only [Mem.read64, hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

/-! ## 4. `PreemptObliviousPred` & Combinators -/

/-- A thread-and-memory predicate `P` is preemption-oblivious above `stackLo` if it is invariant
    under `UserRegsEquiv` (exact architectural state modulo `X27`) and arbitrary scratch writes
    confined to `[stackLo, ts₁.sp - 8)`. -/
@[expose] def PreemptObliviousPred (stackLo : BitVec 64) (P : ThreadState → Memory → Prop) : Prop :=
  ∀ ts₁ ts₂ m₁ m₂,
    UserRegsEquiv ts₁ ts₂ →
    MemPreservedOutside stackLo (ts₁.sp - 8#64) m₁ m₂ →
    P ts₁ m₁ → P ts₂ m₂

theorem preemptOblivious_const (stackLo : BitVec 64) (p : Prop) :
    PreemptObliviousPred stackLo (fun _ _ => p) := fun _ _ _ _ _ _ hp => hp

theorem preemptOblivious_and {stackLo : BitVec 64} {P Q : ThreadState → Memory → Prop}
    (hP : PreemptObliviousPred stackLo P) (hQ : PreemptObliviousPred stackLo Q) :
    PreemptObliviousPred stackLo (fun ts m => P ts m ∧ Q ts m) :=
  fun ts₁ ts₂ m₁ m₂ hreg hmem ⟨hp, hq⟩ => ⟨hP ts₁ ts₂ m₁ m₂ hreg hmem hp, hQ ts₁ ts₂ m₁ m₂ hreg hmem hq⟩

theorem preemptOblivious_or {stackLo : BitVec 64} {P Q : ThreadState → Memory → Prop}
    (hP : PreemptObliviousPred stackLo P) (hQ : PreemptObliviousPred stackLo Q) :
    PreemptObliviousPred stackLo (fun ts m => P ts m ∨ Q ts m) :=
  fun ts₁ ts₂ m₁ m₂ hreg hmem h =>
    h.elim (fun hp => Or.inl (hP ts₁ ts₂ m₁ m₂ hreg hmem hp))
           (fun hq => Or.inr (hQ ts₁ ts₂ m₁ m₂ hreg hmem hq))

theorem preemptOblivious_imp {stackLo : BitVec 64} {P Q : ThreadState → Memory → Prop}
    (hP : PreemptObliviousPred stackLo P) (hQ : PreemptObliviousPred stackLo Q) :
    PreemptObliviousPred stackLo (fun ts m => P ts m → Q ts m) := by
  intro ts₁ ts₂ m₁ m₂ hreg hmem hpq hp2
  have hmem' : MemPreservedOutside stackLo (ts₂.sp - 8#64) m₂ m₁ := by
    rw [← hreg.2.1]; exact memPreservedOutside_symm hmem
  exact hQ ts₁ ts₂ m₁ m₂ hreg hmem (hpq (hP ts₂ ts₁ m₂ m₁ (userRegsEquiv_symm hreg) hmem' hp2))

/-- Any predicate depending only on a non-`X27` GPR `r` is preemption-oblivious. -/
theorem preemptOblivious_reg (stackLo : BitVec 64) {r : BitVec 5} (hr : r ≠ 27#5)
    (Q : BitVec 64 → Prop) :
    PreemptObliviousPred stackLo (fun ts _ => Q (ts.regs.read r)) := by
  intro ts₁ ts₂ _ _ hreg _ hq
  rw [← hreg.2.2.2.2.2.2.2.2.2.2 r hr]; exact hq

/-- Any predicate depending only on `(ts.pc, ts.sp, ts.regs.read 28#5)` is preemption-oblivious. -/
theorem preemptOblivious_pc_sp_r28 (stackLo : BitVec 64)
    (Q : BitVec 64 → BitVec 64 → BitVec 64 → Prop) :
    PreemptObliviousPred stackLo (fun ts _ => Q ts.pc ts.sp (ts.regs.read 28#5)) := by
  intro ts₁ ts₂ _ _ hreg _ hq
  rw [← hreg.1, ← hreg.2.1, ← hreg.2.2.2.2.2.2.2.2.2.2 28#5 (by decide)]; exact hq

/-- Any memory predicate depending only on bytes at or above the frame pointer `FP = X29`
    (with `sp - 8 ≤ FP`) is preemption-oblivious. -/
theorem preemptOblivious_mem_above_fp (stackLo : BitVec 64)
    {Q : BitVec 64 → Memory → Prop}
    (hQ : ∀ fp m₁ m₂, (∀ a : BitVec 64, BitVec.ule fp a = true → m₂.cells a = m₁.cells a) →
      Q fp m₁ → Q fp m₂) :
    PreemptObliviousPred stackLo
      (fun ts m => BitVec.ule (ts.sp - 8#64) (ts.regs.read 29#5) = true ∧ Q (ts.regs.read 29#5) m) := by
  intro ts₁ ts₂ m₁ m₂ hreg hmem ⟨hle, hq1⟩
  have hfp : ts₁.regs.read 29#5 = ts₂.regs.read 29#5 := hreg.2.2.2.2.2.2.2.2.2.2 29#5 (by decide)
  refine ⟨by rw [← hreg.2.1, ← hfp]; exact hle, ?_⟩
  rw [← hfp]
  apply hQ (ts₁.regs.read 29#5) m₁ m₂ _ hq1
  intro a hfa; apply hmem a; intro ⟨_, halt⟩
  simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq] at hle hfa halt
  omega

/-! ## 5. Core `MtStep` Async-Preemption Lifting & Handler Composition -/

/-- Predicate characterizing asynchronous POSIX signal delivery steps (`MtStep.deliver_sig`). -/
@[expose] def IsDeliverSigStep (prog : Arm64.Program) (ms : MtState) (tid : Tid)
    (ms' : MtState) : Prop :=
  prog.threading = .multiThread ∧
  ms.shared.groupExit = none ∧
  ∃ (ts : ThreadState) (sig : BitVec 32),
    ms.threads tid = some ts ∧
    ts.status = .Running ∧
    ts.futexWait = none ∧
    ts.sve.pendingMovprfx = none ∧
    isDeliverableSig ms ts sig = true ∧
    MtDeliverSigStep ms tid ts sig ms'

/-- Cooperative / non-`deliver_sig` multi-threaded transitions (`MtStep` excluding asynchronous
    signal delivery, covering normal instructions, `SVC #0`, `exec_rt_sigreturn_trampoline`,
    and futex wakeups). -/
@[expose] def CoopMtStep (prog : Arm64.Program) (ms : MtState) (tid : Tid) (ms' : MtState) : Prop :=
  MtStep prog ms tid ms' ∧ ¬ IsDeliverSigStep prog ms tid ms'

theorem coopMtStep_to_mtStep {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    (h : CoopMtStep prog ms tid ms') : MtStep prog ms tid ms' := h.1

theorem deliverSigStep_to_mtStep {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    (h : IsDeliverSigStep prog ms tid ms') : MtStep prog ms tid ms' := by
  rcases h with ⟨hth, hp, _, _, ht, hr, ha, hmp, hs, hd⟩
  exact .deliver_sig hth hp ht hr ha hmp hs hd

theorem mtStep_cases_coop_or_deliverSig {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    (h : MtStep prog ms tid ms') :
    CoopMtStep prog ms tid ms' ∨ IsDeliverSigStep prog ms tid ms' :=
  (Classical.em (IsDeliverSigStep prog ms tid ms')).elim Or.inr (fun hne => Or.inl ⟨h, hne⟩)

theorem mtStep_iff_coop_or_deliverSig (prog : Arm64.Program) (ms : MtState) (tid : Tid)
    (ms' : MtState) :
    MtStep prog ms tid ms' ↔ CoopMtStep prog ms tid ms' ∨ IsDeliverSigStep prog ms tid ms' :=
  ⟨mtStep_cases_coop_or_deliverSig, fun h => h.elim coopMtStep_to_mtStep deliverSigStep_to_mtStep⟩

theorem mtSteps_single {prog : Arm64.Program} {ms₁ ms₂ : MtState} {tid : Tid}
    (h : MtStep prog ms₁ tid ms₂) : MtSteps prog ms₁ ms₂ :=
  .step ⟨tid, h⟩ (.refl ms₂)

theorem mtSteps_trans {prog : Arm64.Program} {ms₁ ms₂ ms₃ : MtState}
    (h12 : MtSteps prog ms₁ ms₂) (h23 : MtSteps prog ms₂ ms₃) : MtSteps prog ms₁ ms₃ := by
  induction h12 with
  | refl _ => exact h23
  | step h1 _ ih => exact .step h1 (ih h23)

/-- Multi-step round-trip specification for asynchronous signal delivery on thread `tid`:
    from any state `ms` satisfying `inv ms` and any `deliver_sig` step to `ms₁`, the signal
    handler (either the blocked no-op return path or the call-injection + register-save/restore
    `RET (X27)` preemption path) reaches in `MtSteps prog ms₁ ms₂` a state `ms₂` re-establishing
    `inv ms₂`. -/
@[expose] def SigUrgRoundTripSpec (prog : Arm64.Program) (tid : Tid) (inv : MtState → Prop) : Prop :=
  ∀ ms ms₁ : MtState,
    inv ms →
    IsDeliverSigStep prog ms tid ms₁ →
    ∃ ms₂ : MtState, MtSteps prog ms₁ ms₂ ∧ inv ms₂

/-- **Partial-safety lifting across asynchronous signal preemption**:
    if a cooperative invariant `inv` is preserved by every non-`deliver_sig` `MtStep`, and
    asynchronous `deliver_sig` either preserves `inv` directly or enters a handler/stub invariant
    `sigHandlerInv` that stays closed under `MtStep` (or re-establishes `inv` on `rt_sigreturn`
    / preemption-stub return), then `inv ∨ sigHandlerInv` is an inductive invariant of ALL
    multi-step `MtSteps prog` executions. -/
theorem preempt_oblivious_partial_safety_lifting
    {prog : Arm64.Program} {inv sigHandlerInv : MtState → Prop}
    (h_coop : ∀ ms tid ms', inv ms → CoopMtStep prog ms tid ms' → inv ms')
    (h_deliver : ∀ ms tid ms', inv ms → IsDeliverSigStep prog ms tid ms' →
      inv ms' ∨ sigHandlerInv ms')
    (h_handler : ∀ ms tid ms', sigHandlerInv ms → MtStep prog ms tid ms' →
      inv ms' ∨ sigHandlerInv ms')
    {ms₀ ms : MtState}
    (hinit : inv ms₀ ∨ sigHandlerInv ms₀)
    (hsteps : MtSteps prog ms₀ ms) :
    inv ms ∨ sigHandlerInv ms := by
  induction hsteps with
  | refl _ => exact hinit
  | step hstep _ ih =>
    apply ih
    obtain ⟨tid, hmt⟩ := hstep
    rcases hinit with hinv | hsig
    · rcases mtStep_cases_coop_or_deliverSig hmt with hcoop | hdeliv
      · exact Or.inl (h_coop _ tid _ hinv hcoop)
      · exact h_deliver _ tid _ hinv hdeliv
    · exact h_handler _ tid _ hsig hmt

/-- Any safety property `Safe` implied by both `inv` and `sigHandlerInv` holds across all
    reachable states of full asynchronous `MtSteps prog`. -/
theorem preempt_oblivious_safety_of_lifting
    {prog : Arm64.Program} {inv sigHandlerInv Safe : MtState → Prop}
    (h_coop : ∀ ms tid ms', inv ms → CoopMtStep prog ms tid ms' → inv ms')
    (h_deliver : ∀ ms tid ms', inv ms → IsDeliverSigStep prog ms tid ms' →
      inv ms' ∨ sigHandlerInv ms')
    (h_handler : ∀ ms tid ms', sigHandlerInv ms → MtStep prog ms tid ms' →
      inv ms' ∨ sigHandlerInv ms')
    (h_safe_inv : ∀ ms, inv ms → Safe ms)
    (h_safe_handler : ∀ ms, sigHandlerInv ms → Safe ms)
    {ms₀ ms : MtState}
    (hinit : inv ms₀)
    (hsteps : MtSteps prog ms₀ ms) :
    Safe ms :=
  (preempt_oblivious_partial_safety_lifting h_coop h_deliver h_handler (Or.inl hinit) hsteps).elim
    (h_safe_inv ms) (h_safe_handler ms)

/-- When `sigHandlerInv` additionally has a multi-step return witness back to `inv`, entering
    `sigHandlerInv` on `deliver_sig` yields `SigUrgRoundTripSpec`. -/
theorem sigUrgRoundTripSpec_of_handlerInv
    {prog : Arm64.Program} {tid : Tid} {inv sigHandlerInv : MtState → Prop}
    (h_deliver : ∀ ms ms₁, inv ms → IsDeliverSigStep prog ms tid ms₁ →
      inv ms₁ ∨ sigHandlerInv ms₁)
    (h_return : ∀ ms₁, sigHandlerInv ms₁ → ∃ ms₂, MtSteps prog ms₁ ms₂ ∧ inv ms₂) :
    SigUrgRoundTripSpec prog tid inv := by
  intro ms ms₁ hinv hdeliv
  rcases h_deliver ms ms₁ hinv hdeliv with hinv1 | hsig1
  · exact ⟨ms₁, .refl ms₁, hinv1⟩
  · exact h_return ms₁ hsig1

/-- Witness for the blocked (no-op) signal handler path: from post-delivery state `ms₁`, the
    handler leaves `rt_sigframe` intact up to `ms_ret`, and `rt_sigreturn` transitions to `ms₂`
    restoring exact user architectural state `ExactUserRegs ts₀ ts₂` and framing memory outside
    `[stackLo, ts₀.sp - 8)`. -/
@[expose] def BlockedSigUrgPath (prog : Arm64.Program) (tid : Tid) (stackLo : BitVec 64)
    (ts₀ : ThreadState) (m₀ : Memory) (ms₁ : MtState) : Prop :=
  ∃ ms_ret ms₂ ts₂,
    MtSteps prog ms₁ ms_ret ∧
    MtStep prog ms_ret tid ms₂ ∧
    ms₂.threads tid = some ts₂ ∧
    ExactUserRegs ts₀ ts₂ ∧
    MemPreservedOutside stackLo (ts₀.sp - 8#64) m₀ ms₂.shared.mem

/-- Witness for the preempting signal handler path: from post-delivery state `ms₁`, the
    handler patches `ucontext.{sp, lr, pc}` and spills saved link/frame words up to `ms_patch`,
    `rt_sigreturn` transfers control to the preemption stub at `ms_stub`, and the
    register-save/restore stub returns via `RET (X27)` to `ms₂` restoring `UserRegsEquiv ts₀ ts₂`
    (modulo `X27`) and framing memory outside `[stackLo, ts₀.sp - 8)`. -/
@[expose] def PreemptSigUrgPath (prog : Arm64.Program) (tid : Tid) (stackLo : BitVec 64)
    (ts₀ : ThreadState) (m₀ : Memory) (ms₁ : MtState) : Prop :=
  ∃ ms_patch ms_stub ms₂ ts₂,
    MtSteps prog ms₁ ms_patch ∧
    MtStep prog ms_patch tid ms_stub ∧
    MtSteps prog ms_stub ms₂ ∧
    ms₂.threads tid = some ts₂ ∧
    UserRegsEquiv ts₀ ts₂ ∧
    MemPreservedOutside stackLo (ts₀.sp - 8#64) m₀ ms₂.shared.mem

/-- **Handler composition lemma for asynchronous signal preemption**:
    given either (a) a blocked-handler proof (`deliver_sig` → intact `rt_sigframe` →
    `rt_sigreturn` restoring exact `ts₀`) or (b) a preempt-handler proof (`deliver_sig` →
    `pushCall` patching `ucontext.{sp, lr, pc}` & spilling caller link/frame → `rt_sigreturn` →
    register-save/restore stub returning via `RET (X27)` with `UserRegsEquiv` modulo `X27` and
    `MemPreservedOutside stackLo (ts₀.sp - 8)`), any `PreemptObliviousPred` invariant `P` is
    preserved across both paths. -/
theorem sigurg_handler_composition_lemma
    {prog : Arm64.Program} {tid : Tid} {stackLo : BitVec 64}
    {P : ThreadState → Memory → Prop}
    {ts₀ : ThreadState} {m₀ : Memory} {ms₁ : MtState}
    (hP : PreemptObliviousPred stackLo P)
    (hP₀ : P ts₀ m₀)
    (hpath : BlockedSigUrgPath prog tid stackLo ts₀ m₀ ms₁ ∨
             PreemptSigUrgPath prog tid stackLo ts₀ m₀ ms₁) :
    ∃ ms₂ ts₂,
      MtSteps prog ms₁ ms₂ ∧
      ms₂.threads tid = some ts₂ ∧
      UserRegsEquiv ts₀ ts₂ ∧
      MemPreservedOutside stackLo (ts₀.sp - 8#64) m₀ ms₂.shared.mem ∧
      P ts₂ ms₂.shared.mem := by
  rcases hpath with ⟨ms_ret, ms₂, ts₂, h1, hret, hts₂, hexact, hmem⟩ |
                    ⟨ms_patch, ms_stub, ms₂, ts₂, h1, hret, h2, hts₂, hequiv, hmem⟩
  · have hequiv : UserRegsEquiv ts₀ ts₂ := userRegsEquiv_of_exact hexact
    exact ⟨ms₂, ts₂, mtSteps_trans h1 (mtSteps_single hret), hts₂, hequiv, hmem,
      hP ts₀ ts₂ m₀ ms₂.shared.mem hequiv hmem hP₀⟩
  · exact ⟨ms₂, ts₂, mtSteps_trans h1 (mtSteps_trans (mtSteps_single hret) h2), hts₂, hequiv, hmem,
      hP ts₀ ts₂ m₀ ms₂.shared.mem hequiv hmem hP₀⟩

/-- Lifting `sigurg_handler_composition_lemma` directly to a `SigUrgRoundTripSpec` for any
    thread-local `PreemptObliviousPred` invariant. -/
theorem sigUrgRoundTripSpec_of_handler_composition
    {prog : Arm64.Program} {tid : Tid} {stackLo : BitVec 64}
    {P : ThreadState → Memory → Prop}
    (hP : PreemptObliviousPred stackLo P)
    (hpaths : ∀ ms ts₀ ms₁,
      ms.threads tid = some ts₀ →
      P ts₀ ms.shared.mem →
      IsDeliverSigStep prog ms tid ms₁ →
      BlockedSigUrgPath prog tid stackLo ts₀ ms.shared.mem ms₁ ∨
      PreemptSigUrgPath prog tid stackLo ts₀ ms.shared.mem ms₁) :
    SigUrgRoundTripSpec prog tid (fun ms => ∃ ts, ms.threads tid = some ts ∧ P ts ms.shared.mem) := by
  intro ms ms₁ ⟨ts₀, hts₀, hP₀⟩ hdeliv
  obtain ⟨ms₂, ts₂, hsteps, hts₂, _, _, hP₂⟩ :=
    sigurg_handler_composition_lemma hP hP₀ (hpaths ms ts₀ ms₁ hts₀ hP₀ hdeliv)
  exact ⟨ms₂, hsteps, ts₂, hts₂, hP₂⟩

end ProofLib.Arm64.Concurrent.SignalPreempt
