/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Core.ModelCore
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Lock-Free AArch64 SPSC Bounded Ring Buffer (`ProofLib.Arm64.Concurrent.Lib.SpscRing`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Verifies a real, lock-free, wait-free-try / spinning Single-Producer
  Single-Consumer (SPSC) bounded ring buffer in AArch64 machine code using only ordinary
  `LDR`/`STR` and release-acquire `LDAR`/`STLR` (zero locks, zero RMW instructions), over
  power-of-two capacities `2 ^ k` (`1 ≤ k ≤ 16`) with full 32-bit index wraparound safety
  and arbitrary (possibly non-timeless) Iris payload ownership `Φ : BitVec 64 → MtIPropFor Extra`.
- **Memory Layout** at 8-byte-aligned `ringAddr` (`ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT`):
  - `ringAddr + 0`: 32-bit `head` (producer index, monotonically incremented mod `2^32`).
  - `ringAddr + 4`: 32-bit `tail` (consumer index, monotonically incremented mod `2^32`).
  - `ringAddr + 8 + 8 * j` (`0 ≤ j < 2 ^ k`): 64-bit payload slots (`ptsTo64`).
- **Key Exports**:
  - 64-bit memory helpers: `ptsTo64`, `ptsTo64_split`, `ptsTo64_combine`, `ptsTo64_agree`,
    `ptsTo64_exclusive`, `wpOneStep_ldr64`, `wpOneStep_str64`.
  - Machine code: `spscRingNewWords`, `spscTryPushWords`, `spscTryPopWords`, `spscPushWords`,
    `spscPopWords`.
  - Ghost state & ownership: `SpscGhostUR`, `SpscHandle`, `spscSlotAddr`, `spscFreeSlots`,
    `spscProducer`, `spscConsumer`, `spscRingInv`, `isSpscRing`, `spscRing_alloc`, `spscRing_new`,
    `spsc_fifo_prefix`.
  - Operations: `spsc_try_push` (any `WpMode`), `spsc_try_pop_later` / `spsc_try_pop_timeless` /
    `spsc_try_pop_lc` (any `WpMode`), `spsc_try_pop` (`.div`, non-timeless `Φ`, zero extra
    preconditions), `spsc_push` (`.div`), and `spsc_pop` (`.div`).
-/

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep AtomSep.MtIris
open Iris Iris.BI Iris.ORA

namespace ProofLib.Arm64.Concurrent.Lib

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

private theorem entails_of_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by rw [h]

private theorem pure_intro_sep {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Entails.trans BI.emp_sep.mpr (BI.sep_mono (BI.pure_intro hφ) h)

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans BI.sep_and (BI.pure_elim_left h)

private theorem persist_extract_pure {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q R : MtIPropFor Extra}
    (hobs : P ⊢ ⌜φ⌝) (hcont : φ → iprop(P ∗ Q) ⊢ R) : iprop(P ∗ Q) ⊢ R := by
  have h1 : iprop(P ∗ Q) ⊢ iprop((⌜φ⌝ ∧ P) ∗ Q) :=
    BI.sep_mono_left (BI.and_intro hobs .rfl)
  refine Entails.trans h1 ?_
  have h2 : iprop((⌜φ⌝ ∧ P) ∗ Q) ⊢ iprop(⌜φ⌝ ∗ (P ∗ Q)) :=
    Entails.trans (BI.sep_mono_left BI.persistent_and_sep.mp) BI.sep_assoc.mp
  exact Entails.trans h2 (pure_elim_sep_l hcont)

/-! ## Section 1: 64-Bit Memory Ownership & Single-Step Rules -/

section Mem64

variable {Extra : Nat → Iris.GFunctor}

private theorem leBytes64_length (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem leBytes64_eq_append (v : BitVec 64) :
    leBytes64 v = leBytes32 (v.truncate 32) ++ leBytes32 (v.extractLsb' 32 32) := by
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 32 + (8 + i) = 40 + i by omega]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 32 + (16 + i) = 48 + i by omega]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 32 + (24 + i) = 56 + i by omega]; intro _; omega

private theorem read64_of_read8_leBytes64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8),
      m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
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

private theorem leBytes64_inj {v1 v2 : BitVec 64}
    (h : leBytes64 v1 = leBytes64 v2) : v1 = v2 := by
  simp only [leBytes64, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hget : ∀ k, (k < 8) →
      v1.extractLsb' (8 * k) 8 = v2.extractLsb' (8 * k) 8 := by
    intro k hk
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | 7 => exact h7
  have hbit := congrArg (fun b => b.getLsbD (i % 8)) (hget (i / 8) (by omega))
  have hlt : i % 8 < 8 := Nat.mod_lt i (by omega)
  simpa [BitVec.getLsbD_extractLsb', hlt, show 8 * (i / 8) + i % 8 = i by omega] using hbit

private theorem userVaMapped_write64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (hva : UserVaMapped m) : UserVaMapped (m.write64 addr v) := by
  rw [write64_eq_writeBytes_core]
  intro a ha
  rw [perm_writeBytes_core] at ha
  exact hva a ha

/-- Thread-independent ownership of a 64-bit little-endian doubleword at `addr` with fraction `dq`,
    defined as two adjacent 32-bit words (`addr` and `addr + 4`). -/
public def ptsTo64 (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) : MtIPropFor Extra :=
  iprop(ptsTo32 addr dq (v.truncate 32) ∗ ptsTo32 (addr + 4#64) dq (v.extractLsb' 32 32))

public theorem ptsTo64_eq_atTid (tid : Tid) (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) :
    ptsTo64 (Extra := Extra) addr dq v =
      ownMtFrag (atTid tid (fragPtsTo addr dq (leBytes64 v))) := by
  unfold ptsTo64
  rw [ptsTo32_eq_atTid tid, ptsTo32_eq_atTid tid, ← ownMtFrag_op, ← atTid_op,
    leBytes64_eq_append, fragPtsTo_append (by simp [leBytes32])]
  simp [leBytes32]

public theorem ptsTo64_of_ptsTo32 (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) :
    iprop(ptsTo32 addr dq (v.truncate 32) ∗ ptsTo32 (addr + 4#64) dq (v.extractLsb' 32 32)) ⊢
      ptsTo64 (Extra := Extra) addr dq v := by
  unfold ptsTo64
  exact .rfl

public instance instTimelessPtsTo64 (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) :
    Timeless (ptsTo64 (Extra := Extra) addr dq v) := by
  unfold ptsTo64
  infer_instance

public instance instPersistentPtsTo64Discard (addr : BitVec 64) (v : BitVec 64) :
    Persistent (ptsTo64 (Extra := Extra) addr .discard v) := by
  unfold ptsTo64
  infer_instance

public theorem ptsTo64_op (addr : BitVec 64) (dq1 dq2 : DFrac) (v : BitVec 64) :
    ptsTo64 (Extra := Extra) addr (dq1 • dq2) v =
      iprop(ptsTo64 addr dq1 v ∗ ptsTo64 addr dq2 v) := by
  unfold ptsTo64
  rw [ptsTo32_op, ptsTo32_op]
  ac_rfl

public theorem ptsTo64_split (addr : BitVec 64) (dq1 dq2 : DFrac) (v : BitVec 64) :
    ptsTo64 (Extra := Extra) addr (dq1 • dq2) v ⊢
      iprop(ptsTo64 addr dq1 v ∗ ptsTo64 addr dq2 v) := by
  rw [ptsTo64_op]

public theorem ptsTo64_combine (addr : BitVec 64) (dq1 dq2 : DFrac) (v : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) addr dq1 v ∗ ptsTo64 addr dq2 v) ⊢
      ptsTo64 addr (dq1 • dq2) v := by
  rw [ptsTo64_op]

public theorem ptsTo64_agree (addr : BitVec 64) (dq1 dq2 : DFrac) (v1 v2 : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) addr dq1 v1 ∗ ptsTo64 addr dq2 v2) ⊢ ⌜v1 = v2⌝ := by
  unfold ptsTo64
  have hrearr :
      iprop((ptsTo32 (Extra := Extra) addr dq1 (v1.truncate 32) ∗
             ptsTo32 (addr + 4#64) dq1 (v1.extractLsb' 32 32)) ∗
            (ptsTo32 addr dq2 (v2.truncate 32) ∗
             ptsTo32 (addr + 4#64) dq2 (v2.extractLsb' 32 32))) =
      iprop((ptsTo32 addr dq1 (v1.truncate 32) ∗ ptsTo32 addr dq2 (v2.truncate 32)) ∗
            (ptsTo32 (addr + 4#64) dq1 (v1.extractLsb' 32 32) ∗
             ptsTo32 (addr + 4#64) dq2 (v2.extractLsb' 32 32))) := by ac_rfl
  rw [hrearr]
  refine Entails.trans (BI.sep_mono (ptsTo32_agree _ _ _ _ _) (ptsTo32_agree _ _ _ _ _)) ?_
  refine pure_elim_sep_l fun hlo => BI.pure_elim' fun hhi => BI.pure_intro ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h32 : i < 32
  · have := congrArg (fun x => x.getLsbD i) hlo
    simpa [BitVec.truncate, BitVec.getLsbD_setWidth, h32] using this
  · have := congrArg (fun x => x.getLsbD (i - 32)) hhi
    simpa [BitVec.getLsbD_extractLsb', show i - 32 < 32 by omega,
      show 32 + (i - 32) = i by omega] using this

public theorem ptsTo64_exclusive (addr : BitVec 64) (dq : DFrac) (v1 v2 : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) addr (.own 1) v1 ∗ ptsTo64 addr dq v2) ⊢ ⌜False⌝ := by
  unfold ptsTo64
  have h1 :
      iprop((ptsTo32 (Extra := Extra) addr (.own 1) (v1.truncate 32) ∗
             ptsTo32 (addr + 4#64) (.own 1) (v1.extractLsb' 32 32)) ∗
            (ptsTo32 addr dq (v2.truncate 32) ∗
             ptsTo32 (addr + 4#64) dq (v2.extractLsb' 32 32))) =
      iprop((ptsTo32 addr (.own 1) (v1.truncate 32) ∗ ptsTo32 addr dq (v2.truncate 32)) ∗
            (ptsTo32 (addr + 4#64) (.own 1) (v1.extractLsb' 32 32) ∗
             ptsTo32 (addr + 4#64) dq (v2.extractLsb' 32 32))) := by ac_rfl
  rw [h1]
  refine Entails.trans (BI.sep_mono_left (ptsTo32_exclusive _ _ _ _)) ?_
  exact pure_elim_sep_l False.elim

private theorem ptsTo64_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq (leBytes64 v)))) :
    ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1
  rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq (leBytes64 v) • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hm'
  refine ⟨?_, ?_⟩
  · simpa [leBytes64_length, arm64LinuxCpuView, MtState.toThreadSingle] using hcr.2.1
  · apply read64_of_read8_leBytes64
    intro i hi
    exact hcr.2.2.2 i hi

private theorem ptsTo64_canWrite_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) (leBytes64 v)))) :
    ms.shared.mem.canWrite addr 8 = true := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1
  rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr (.own 1) (leBytes64 v) • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have huninit := ptsTo_to_uninit_rel (by simp [leBytes64]) hm'
  have hcw := canWrite_of_fragPtsToUninitCore arm64LinuxCpuView huninit
  simpa [leBytes64_length, arm64LinuxCpuView, MtState.toThreadSingle] using hcw.2

private theorem ownMtStateAuth_ptsTo64_read {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr dq v) ⊢
      ⌜ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v⌝ := by
  rw [ptsTo64_eq_atTid tid]
  refine Entails.trans (ownMtStateAuth_frag_agree ms _) ?_
  exact BI.pure_mono (fun h => ptsTo64_read_of_mtRel hts h.2.2)

private theorem ownMtStateAuth_ptsTo64_canWrite {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr (.own 1) v) ⊢
      ⌜ms.shared.mem.canWrite addr 8 = true⌝ := by
  rw [ptsTo64_eq_atTid tid]
  refine Entails.trans (ownMtStateAuth_frag_agree ms _) ?_
  exact BI.pure_mono (fun h => ptsTo64_canWrite_of_mtRel hts h.2.2)

private theorem mtStateAuth_update_write64_apply
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    {ea : BitVec 64} {old new : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hregs : MachineRegs.ofState s' = MachineRegs.ofState (ms.toThreadSingle ts))
    (hmem : s'.mem = ms.shared.mem.write64 ea new)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank)
    (hfpcr : s'.fpcr = ts.fpcr)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hmon : newMon = none ∨ newMon = ts.exclMon := by exact Or.inl rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                  ptsTo64 ea (.own 1) new) := by
  rw [ptsTo64_eq_atTid tid ea (.own 1) old, ptsTo64_eq_atTid tid ea (.own 1) new]
  have hva' : UserVaMapped (ms.applyThreadSingle tid ts s' newMon invOthers).shared.mem := by
    simp only [GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hmem]
    exact userVaMapped_write64 hva
  have hsig' : MtSigStateInv (ms.applyThreadSingle tid ts s' newMon invOthers) :=
    mtSigStateInv_applyThreadSingle hts hsig hos
  let f : MtMachineFrag := atTid tid (fragPtsTo ea (.own 1) (leBytes64 old))
  let f' : MtMachineFrag := atTid tid (fragPtsTo ea (.own 1) (leBytes64 new))
  have hrel : ∀ f_frame : MtMachineFrag, UserVaMapped ms.shared.mem → MtSigStateInv ms →
      MtMachineRelProp ms (f • f_frame) →
      MtMachineRelProp (ms.applyThreadSingle tid ts s' newMon invOthers) (f' • f_frame) := by
    intro f_frame _ _ hprev
    have hframe : MtMachineRelProp ms f_frame := mtMachineRelProp_mono_right hprev
    have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hprev
    have hm_prev : MachineRelProp (ms.toThreadSingle ts)
        (fragPtsTo ea (.own 1) (leBytes64 old) • projectTid tid f_frame) := by
      have hm := hiff.2.1
      rwa [projectTid_op, projectTid_atTid] at hm
    have hm_uninit : MachineRelProp (ms.toThreadSingle ts)
        (fragPtsToUninit ea (leBytes64 new).length • projectTid tid f_frame) := by
      simpa [leBytes64_length] using ptsTo_to_uninit_rel (by simp [leBytes64]) hm_prev
    have hmem_wb : s'.mem = (ms.toThreadSingle ts).mem.writeBytes ea (leBytes64 new) := by
      simpa [MtState.toThreadSingle, write64_eq_writeBytes_core] using hmem
    have hm_next_ef : MachineRelProp { s' with exclFails := ts.exclFails }
        (fragPtsTo ea (.own 1) (leBytes64 new) • projectTid tid f_frame) :=
      machineRelPropCore_setMem_writeBytes_uninit arm64LinuxCpuView
        (s := ms.toThreadSingle ts) (s' := { s' with exclFails := ts.exclFails })
        (ea := ea) (newBs := leBytes64 new) (bf := projectTid tid f_frame)
        (by simpa [arm64LinuxCpuView] using hmem_wb)
        (by simpa [arm64LinuxCpuView, MachineRegs.ofState] using hregs)
        (by simpa [arm64LinuxCpuView, MtState.toThreadSingle] using htpidr)
        (by simpa [arm64LinuxCpuView, MtState.toThreadSingle] using hos)
        (by simp [arm64LinuxCpuView, MtState.toThreadSingle])
        hm_uninit
        (by simpa [arm64LinuxCpuView, MtState.toThreadSingle] using hicache)
    have hm_next : MachineRelProp s'
        (fragPtsTo ea (.own 1) (leBytes64 new) • projectTid tid f_frame) := by
      simpa using machineRelProp_exclFails_le (ef' := s'.exclFails) (by exact hexcl) hm_next_ef
    have hmf := (mtMachineRelProp_threadSingle_iff hts f_frame).mp hframe
    refine mtMachineRelProp_applyThreadSingle hts hframe hm_next ?_ ?_
    · change ✓ ((none : Option (Excl (DiscreteVal (Option Bool)))) • (f_frame.threads tid).exclMon)
      exact hmf.2.2.2.2.1
    · exact hmf.2.2.2.2.2.1
  exact ownMtStateAuth_frag_update (Extra := Extra) (f := f) (f' := f')
    hva' hsig' hrel
    (by intro _; rw [mtTpidrDiscardOnly_atTid_iff]; simp [TpidrDiscardOnly, fragPtsTo])
    (by intro f_frame hdit_prev
        exact mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hdit_prev))
    (by intro _; rw [mtExclMonUnknownOnly_atTid_iff]; simp [ExclMonUnknownOnly, fragPtsTo])
    (fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (fun f_frame _ hhw =>
      mtHwMonRel_conc_preserved_swap (ms := ms)
        (ms' := ms.applyThreadSingle tid ts s' newMon invOthers) (f := f) (f' := f')
        (fun _ => by simp only [f, f', atTid, toThreadCpu]; split <;> rfl)
        (fun _ => by simp only [f, f', atTid, toThreadCpu]; split <;> rfl)
        rfl rfl hzva hcache (exclMonPreservedOrCleared_applyThreadSingle hts hmon) hhw (hcpu := hcpu))

/-- Single-step `.tot` rule for 64-bit unsigned-offset `LDR Xt, [Xn, #off]`. -/
public theorem wpOneStep_ldr64 {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  -- Extract fetch, register, and 64-bit read observations from `ownMtStateAuth ms`.
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _)
    fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) =
      some (.ldr .W64 .W64 false rt (.Offset rn off)) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ ptsTo64 ea dq v ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea dq v) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsTo64_read hts) fun hread => ?_
  have hs_rn : (ms.toThreadSingle ts).readReg64 rn = rb.readReg64 rn := by
    have := congrArg (fun r => r.readReg64 rn) hrb_eq
    simpa [MachineRegs.readReg64_ofState] using this
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure (.ldr .W64 .W64 false rt (.Offset rn off)) s
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by omega) (by omega) hread.1
  have hs'_eq : s' = (s.writeReg .W64 rt v).advancePC := by
    simp only [s', Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, show s.readReg64 rn = rb.readReg64 rn from hs_rn, hea, huntag, MemWidth.bytes,
      show s.mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized, hread.2]
  have hpc' : s'.pc = pc + 4#64 := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s, MtState.toThreadSingle, hts_pc]
  have hrun' : s'.status = .Running := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s, MtState.toThreadSingle, htrun]
  have hrb' : MachineRegs.ofState s' = rb.writeReg64 rt v := by
    rw [hs'_eq, ← hrb_eq]
    exact MachineRegs.ofState_writeReg64 s rt v
  have hmem' : s'.mem = ms.shared.mem := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s, MtState.toThreadSingle]
  have htpidr' : s'.tpidrEl0 = ts.tpidrEl0 := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s, MtState.toThreadSingle]
  have hdit' : s'.dit = ts.dit := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s, MtState.toThreadSingle]
  have hos' : s'.os = s.os := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s]
  have hexcl' : s'.exclFails.length ≤ ts.exclFails.length := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s, MtState.toThreadSingle]
  have hmon' : s'.exclMon = ts.exclMon := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s, MtState.toThreadSingle]
  have hdet_exec : (Arm64.execInst (.ldr .W64 .W64 false rt (.Offset rn off)) s).Rel s' := by
    unfold Arm64.execInst
    rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts (.ldr .W64 .W64 false rt (.Offset rn off)),
    MtStep.exec hge hos_ms htrun hts_fw hfetch (by simp) hdet_exec⟩ ?_
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch (by simp) hstep hmov
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    simpa [execThreadPure, applyThreadExec, instrMayWriteMem, s, s', hmon'] using this
  subst hms'_raw
  let ms' : GhostMtState := ms.applyThreadSingle tid ts s' ts.exclMon false
  have hms_eq : ms'.ms = ms.ms.applyThreadSingle os ts s' ts.exclMon false :=
    ms_applyThreadSingle_of_lthreads hl
  have hstep_rel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' ts.exclMon false
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr rfl)
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := Nat.lt_irrefl _
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ ptsTo64 ea dq v ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htpidr' hdit' hos' hexcl'
      (by intro a; rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
        s, MtState.toThreadSingle])
      (by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
        s, MtState.toThreadSingle])
      (by intro h; rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
        s, MtState.toThreadSingle, h])
      (by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
        CpuState.zvaGranule, s, MtState.toThreadSingle]; rfl)
      (by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
        CpuState.cacheLine, s, MtState.toThreadSingle]; rfl)
      (by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
        s, MtState.toThreadSingle]))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
             ptsTo64 ea dq v ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_ro (ms := ms) (ms' := ms') (by simp [ms', GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hmem'])
      (Nat.le_refl _) hmon_pres)
    (entails_of_ac (show _ =
      iprop(ownExclMonAuth (Extra := Extra) ms ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid (rb.writeReg64 rt v) ∗ ownTraceChanAuth tr rem ∗ erasedTrace ∗
             codeWord pc word ∗ ptsTo64 ea dq v ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid (rb.writeReg64 rt v) ∗ codeWord pc word ∗ ptsTo64 ea dq v ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid (rb.writeReg64 rt v) ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ ptsTo64 ea dq v ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  refine pure_intro_sep ⟨hms_eq, hstep_rel⟩ ?_
  simp only [hnot_gt, ↓reduceIte]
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
            (regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine Entails.trans (BI.sep_mono_left hsi) ?_
  refine Entails.trans (BI.sep_mono_right BI.sep_elim_left) ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans (pure_intro_sep htn .rfl) ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  exact BI.sep_mono_left wokenRegsPoolU_applyThreadSingle

/-- Single-step `.tot` rule for 64-bit unsigned-offset `STR Xt, [Xn, #off]`. -/
public theorem wpOneStep_str64 {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _)
    fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) =
      some (.str .W64 rt (.Offset rn off)) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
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
    simpa [MachineRegs.readReg64_ofState] using this
  have hs_rt : (ms.toThreadSingle ts).readReg64 rt = rb.readReg64 rt := by
    have := congrArg (fun x => x.readReg64 rt) hrb_eq
    simpa [MachineRegs.readReg64_ofState] using this
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure (.str .W64 rt (.Offset rn off)) s
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by omega) (by omega) hcw
  have hs'_eq : s' = (s.storeMem (s.mem.write64 ea (rb.readReg64 rt))).advancePC := by
    simp only [s', Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, show s.readReg64 rn = rb.readReg64 rn from hs_rn, hea, huntag, MemWidth.bytes,
      show s.mem = ms.shared.mem from rfl, hcw,
      show s.readReg64 rt = rb.readReg64 rt from hs_rt, AsmCore.Mem.writeSized]
  have hpc' : s'.pc = pc + 4#64 := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s,
      MtState.toThreadSingle, hts_pc]
  have hrun' : s'.status = .Running := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s,
      MtState.toThreadSingle, htrun]
  have hregs' : MachineRegs.ofState s' = MachineRegs.ofState (ms.toThreadSingle ts) := by
    rw [hs'_eq]; rfl
  have hmem' : s'.mem = ms.shared.mem.write64 ea (rb.readReg64 rt) := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s,
      MtState.toThreadSingle]
  have htpidr' : s'.tpidrEl0 = ts.tpidrEl0 := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s,
      MtState.toThreadSingle]
  have hdit' : s'.dit = ts.dit := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s,
      MtState.toThreadSingle]
  have hos' : s'.os = s.os := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s]
  have hexcl' : s'.exclFails.length ≤ ts.exclFails.length := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s,
      MtState.toThreadSingle]
  have hmon' : s'.exclMon = none := by
    rw [hs'_eq]; rfl
  have hdet_exec : (Arm64.execInst (.str .W64 rt (.Offset rn off)) s).Rel s' := by
    unfold Arm64.execInst
    rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts (.str .W64 rt (.Offset rn off)),
    MtStep.exec hge hos_ms htrun hts_fw hfetch (by simp) hdet_exec⟩ ?_
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' none true := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch (by simp) hstep hmov
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    simpa [execThreadPure, applyThreadExec, instrMayWriteMem, s, s', hmon'] using this
  subst hms'_raw
  let ms' : GhostMtState := ms.applyThreadSingle tid ts s' none true
  have hms_eq : ms'.ms = ms.ms.applyThreadSingle os ts s' none true :=
    ms_applyThreadSingle_of_lthreads hl
  have hstep_rel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' none true
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := Nat.lt_irrefl _
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old ∗
             ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_write64_apply (newMon := none) (invOthers := true)
      hts hva hsig hregs' hmem' htpidr' hdit' hos' hexcl'
      (by intro a; rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s,
        MtState.toThreadSingle])
      (by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s,
        MtState.toThreadSingle])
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
            (ownMtStateAuth ms' ∗
             ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗ ownTraceChanAuth tr rem ∗ regsOwnAt tid rb ∗
             erasedTrace ∗ codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' none true)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             exclMonAt tid none ∗
             ownMtStateAuth ms' ∗
             ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗ regsOwnAt tid rb ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' none true)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) ∗
             ownExclMonAuth ms' ∗
             exclMonAt tid none ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  refine pure_intro_sep ⟨hms_eq, hstep_rel⟩ ?_
  simp only [hnot_gt, ↓reduceIte]
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := none) (invOthers := true)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' none true))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' none true)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb ∗ exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt)) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine Entails.trans (BI.sep_mono_left hsi) ?_
  refine Entails.trans (BI.sep_mono_right BI.sep_elim_left) ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans (pure_intro_sep htn .rfl) ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  exact BI.sep_mono_left wokenRegsPoolU_applyThreadSingle

end Mem64

/-! ## Section 2: Separating Range/List Combinators & Ring-Index Arithmetic -/

section Combinators

variable {Extra : Nat → Iris.GFunctor}

/-- Separating conjunction over `0 ≤ j < n`. -/
public def sepRange (n : Nat) (P : Nat → MtIPropFor Extra) : MtIPropFor Extra :=
  match n with
  | 0 => iprop(emp)
  | n' + 1 => iprop(sepRange n' P ∗ P n')

public theorem sepRange_timeless (n : Nat) (P : Nat → MtIPropFor Extra)
    (h : ∀ j, j < n → Timeless (P j)) : Timeless (sepRange n P) := by
  induction n with
  | zero =>
    unfold sepRange
    infer_instance
  | succ n' ih =>
    unfold sepRange
    haveI : Timeless (sepRange n' P) := ih (fun j hj => h j (by omega))
    haveI : Timeless (P n') := h n' (by omega)
    infer_instance

private theorem sepRange_congr {n : Nat} {P Q : Nat → MtIPropFor Extra}
    (h : ∀ j, j < n → P j ⊢ Q j) : sepRange n P ⊢ sepRange n Q := by
  induction n with
  | zero => exact .rfl
  | succ n' ih =>
    unfold sepRange
    exact BI.sep_mono (ih (fun j hj => h j (by omega))) (h n' (by omega))

private theorem sepRange_congr_equiv {n : Nat} {P Q : Nat → MtIPropFor Extra}
    (h : ∀ j, j < n → P j ⊣⊢ Q j) : sepRange n P ⊣⊢ sepRange n Q :=
  ⟨sepRange_congr (fun j hj => (h j hj).mp), sepRange_congr (fun j hj => (h j hj).mpr)⟩

private theorem sepRange_focus {n idx : Nat} (hidx : idx < n) (P : Nat → MtIPropFor Extra) :
    sepRange n P =
      iprop(P idx ∗ sepRange n (fun j => if j = idx then iprop(emp) else P j)) := by
  induction n with
  | zero => omega
  | succ n' ih =>
    unfold sepRange
    by_cases heq : idx = n'
    · subst heq
      have hrest : sepRange idx P =
          sepRange idx (fun j => if j = idx then iprop(emp) else P j) :=
        sep_eq_of_equiv (sepRange_congr_equiv (fun j hj => by
          have hne : j ≠ idx := by omega
          simp [hne]))
      simp only [↓reduceIte]
      rw [hrest, sep_eq_of_equiv BI.sep_emp]
      ac_rfl
    · have hlt : idx < n' := by omega
      have hne : n' ≠ idx := Ne.symm heq
      simp only [hne, ↓reduceIte]
      rw [ih hlt]
      ac_rfl

/-- Separating conjunction over a list of payload values. -/
public def sepList (Φ : BitVec 64 → MtIPropFor Extra) : List (BitVec 64) → MtIPropFor Extra
  | [] => iprop(emp)
  | x :: xs => iprop(Φ x ∗ sepList Φ xs)

private theorem sepList_append (Φ : BitVec 64 → MtIPropFor Extra)
    (xs ys : List (BitVec 64)) :
    sepList Φ (xs ++ ys) = iprop(sepList Φ xs ∗ sepList Φ ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sepList]
    exact (sep_eq_of_equiv BI.emp_sep).symm
  | cons x xs ih =>
    simp only [List.cons_append, sepList]
    rw [ih]
    ac_rfl

end Combinators

section RingArith

private theorem cap_pos {k : Nat} : 0 < 2 ^ k := Nat.two_pow_pos k

private theorem cap_le_65536 {k : Nat} (hk : k ≤ 16) : 2 ^ k ≤ 65536 := by
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hk
  omega

private theorem spsc_diff32_eq {head tail k : Nat}
    (hk16 : k ≤ 16) (hle : tail ≤ head) (_hcap : head - tail ≤ 2 ^ k) :
    BitVec.ofNat 32 head - BitVec.ofNat 32 tail = BitVec.ofNat 32 (head - tail) := by
  have hle64 := cap_le_65536 hk16
  apply BitVec.eq_of_toNat_eq
  have hhead : head = tail + (head - tail) := by omega
  calc (BitVec.ofNat 32 head - BitVec.ofNat 32 tail).toNat
      = (BitVec.ofNat 32 (tail + (head - tail)) - BitVec.ofNat 32 tail).toNat := by rw [← hhead]
    _ = (BitVec.ofNat 32 (head - tail)).toNat := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega

private theorem spsc_lsr_zero_iff {d k : Nat}
    (_hk1 : 1 ≤ k) (hk16 : k ≤ 16) (hd : d ≤ 2 ^ k) :
    (BitVec.ofNat 32 d >>> k) = 0#32 ↔ d < 2 ^ k := by
  have hcap := cap_le_65536 hk16
  constructor
  · intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
      Nat.zero_mod] at hto
    exact Classical.byContradiction fun hge => by
      have hdeq : d = 2 ^ k := by omega
      rw [hdeq, Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.two_pow_pos k)] at hto
      omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 32), Nat.zero_mod, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hlt

private theorem spsc_mod_ne_of_lt {head tail cap : Nat}
    (hlt : tail < head) (hcap : head - tail < cap) :
    head % cap ≠ tail % cap := by
  intro heq
  have hpos : 0 < cap := by omega
  have h1 : head = cap * (head / cap) + head % cap := (Nat.div_add_mod head cap).symm
  have h2 : tail = cap * (tail / cap) + tail % cap := (Nat.div_add_mod tail cap).symm
  rw [heq] at h1
  have hdiv : tail / cap < head / cap := Classical.byContradiction fun hge => by
    have : head / cap ≤ tail / cap := by omega
    have : cap * (head / cap) ≤ cap * (tail / cap) := Nat.mul_le_mul_left cap this
    omega
  have : cap * (tail / cap + 1) ≤ cap * (head / cap) := Nat.mul_le_mul_left cap (by omega)
  have : cap * (tail / cap) + cap ≤ cap * (head / cap) := by
    simpa [Nat.mul_add] using this
  omega

private theorem spsc_off_head {head tail cap : Nat}
    (hle : tail ≤ head) (hlt : head - tail < cap) :
    (head % cap + cap - tail % cap) % cap = head - tail := by
  have hpos : 0 < cap := by omega
  have hhead : head = tail + (head - tail) := by omega
  have hmod : head % cap = (tail % cap + (head - tail)) % cap := by
    calc head % cap = (tail + (head - tail)) % cap := by rw [← hhead]
      _ = (tail % cap + (head - tail) % cap) % cap := Nat.add_mod _ _ _
      _ = (tail % cap + (head - tail)) % cap := by rw [Nat.mod_eq_of_lt hlt]
  rw [hmod]
  by_cases hsum : tail % cap + (head - tail) < cap
  · rw [Nat.mod_eq_of_lt hsum]
    have : tail % cap + (head - tail) + cap - tail % cap = (head - tail) + cap := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have ht : tail % cap < cap := Nat.mod_lt tail hpos
    have hmod2 : (tail % cap + (head - tail)) % cap = tail % cap + (head - tail) - cap := by
      have h1 : tail % cap + (head - tail) = (tail % cap + (head - tail) - cap) + cap := by omega
      calc (tail % cap + (head - tail)) % cap
          = ((tail % cap + (head - tail) - cap) + cap) % cap := by rw [← h1]
        _ = (tail % cap + (head - tail) - cap) % cap := Nat.add_mod_right _ _
        _ = tail % cap + (head - tail) - cap := Nat.mod_eq_of_lt (by omega)
    rw [hmod2]
    have : tail % cap + (head - tail) - cap + cap - tail % cap = head - tail := by omega
    rw [this, Nat.mod_eq_of_lt hlt]

private theorem spsc_off_ne_of_ne {j head tail cap : Nat}
    (hj : j < cap) (hle : tail ≤ head) (hlt : head - tail < cap) (hne : j ≠ head % cap) :
    (j + cap - tail % cap) % cap ≠ head - tail := by
  intro heq
  apply hne
  have hpos : 0 < cap := by omega
  have ht : tail % cap < cap := Nat.mod_lt tail hpos
  have hhead : head = tail + (head - tail) := by omega
  have hmod : head % cap = (tail % cap + (head - tail)) % cap := by
    calc head % cap = (tail + (head - tail)) % cap := by rw [← hhead]
      _ = (tail % cap + (head - tail) % cap) % cap := Nat.add_mod _ _ _
      _ = (tail % cap + (head - tail)) % cap := by rw [Nat.mod_eq_of_lt hlt]
  rw [hmod, ← heq]
  by_cases hjt : tail % cap ≤ j
  · have h1 : (j + cap - tail % cap) % cap = j - tail % cap := by
      have : j + cap - tail % cap = (j - tail % cap) + cap := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : tail % cap + (j - tail % cap) = j := by omega
    rw [this, Nat.mod_eq_of_lt hj]
  · have h1 : (j + cap - tail % cap) % cap = j + cap - tail % cap :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : tail % cap + (j + cap - tail % cap) = j + cap := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem spsc_off_tail {tail cap : Nat} (hpos : 0 < cap) :
    (tail % cap + cap - tail % cap) % cap = 0 := by
  have : tail % cap + cap - tail % cap = cap := by omega
  rw [this, Nat.mod_self]

private theorem spsc_off_tail_succ_self {tail cap : Nat} (hpos : 0 < cap) :
    (tail % cap + cap - (tail + 1) % cap) % cap = cap - 1 := by
  have ht : tail % cap < cap := Nat.mod_lt tail hpos
  by_cases hc : cap = 1
  · subst hc; simp
  · have hsucc : (tail + 1) % cap = if tail % cap + 1 = cap then 0 else tail % cap + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < cap)]
      split
      · rename_i h; rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hsucc]
    split
    · have : tail % cap + cap - 0 = (cap - 1) + cap := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have : tail % cap + cap - (tail % cap + 1) = cap - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]

private theorem spsc_off_tail_succ_other {j tail cap : Nat}
    (hj : j < cap) (hpos : 0 < cap) (hne : j ≠ tail % cap) :
    (j + cap - tail % cap) % cap = (j + cap - (tail + 1) % cap) % cap + 1 := by
  have ht : tail % cap < cap := Nat.mod_lt tail hpos
  have hsucc : (tail + 1) % cap = if tail % cap + 1 = cap then 0 else tail % cap + 1 := by
    rw [Nat.add_mod]
    by_cases hc : cap = 1
    · subst hc; omega
    · rw [Nat.mod_eq_of_lt (by omega : 1 < cap)]
      split
      · rename_i h; rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
  rw [hsucc]
  split
  · rename_i hwrap
    have h1 : (j + cap - tail % cap) % cap = j + 1 := by
      have : j + cap - tail % cap = j + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have h2 : (j + cap - 0) % cap = j := by
      simpa using (Nat.add_mod_right j cap).trans (Nat.mod_eq_of_lt hj)
    omega
  · rename_i hwrap
    by_cases hjt : tail % cap < j
    · have h1 : (j + cap - tail % cap) % cap = j - tail % cap := by
        have : j + cap - tail % cap = (j - tail % cap) + cap := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (j + cap - (tail % cap + 1)) % cap = j - (tail % cap + 1) := by
        have : j + cap - (tail % cap + 1) = (j - (tail % cap + 1)) + cap := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : j < tail % cap := by omega
      have h1 : (j + cap - tail % cap) % cap = j + cap - tail % cap :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (j + cap - (tail % cap + 1)) % cap = j + cap - (tail % cap + 1) :=
        Nat.mod_eq_of_lt (by omega)
      omega

end RingArith

/-! ## Section 3: Lock-Free AArch64 Machine Code -/

section Code

/-- `LSR w4, w4, #k` (`UBFM w4, w4, #k, #31`), for `1 ≤ k ≤ 16`. -/
@[expose] public def spscLsrWord (k : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (0x53007c84 + k * 65536)

/-- `UBFX w5, w2, #0, #k` (`UBFM w5, w2, #0, #(k - 1)`), for `1 ≤ k ≤ 16`. -/
@[expose] public def spscUbfxWord (k : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (0x53000045 + (k - 1) * 1024)

/-- Ring-header initializer (`x0 = ringAddr`):
    `stlr wzr, [x0]; add x1, x0, #4; stlr wzr, [x1]; ret`. -/
@[expose] public def spscRingNewWords : List (BitVec 32) :=
  [ 0x889ffc1f#32  -- +0x00: STLR WZR, [X0]
  , 0x91001001#32  -- +0x04: ADD  X1, X0, #4
  , 0x889ffc3f#32  -- +0x08: STLR WZR, [X1]
  , 0xd65f03c0#32  -- +0x0c: RET
  ]

/-- Lock-free `spsc_try_push` (`x0 = ringAddr`, `x1 = val` → `x0 = 1` if pushed, `0` if full). -/
@[expose] public def spscTryPushWords (k : Nat) : List (BitVec 32) :=
  [ 0xb9400002#32  -- 0  +0x00: LDR  W2, [X0, #0]
  , 0x91001007#32  -- 1  +0x04: ADD  X7, X0, #4
  , 0x88dffce3#32  -- 2  +0x08: LDAR W3, [X7]
  , 0x4b030044#32  -- 3  +0x0c: SUB  W4, W2, W3
  , spscLsrWord k  -- 4  +0x10: LSR  W4, W4, #k
  , 0x35000124#32  -- 5  +0x14: CBNZ W4, +0x24 (full @ +0x38)
  , spscUbfxWord k -- 6  +0x18: UBFX W5, W2, #0, #k
  , 0x91002006#32  -- 7  +0x1c: ADD  X6, X0, #8
  , 0x8b050cc6#32  -- 8  +0x20: ADD  X6, X6, X5, LSL #3
  , 0xf90000c1#32  -- 9  +0x24: STR  X1, [X6, #0]
  , 0x11000442#32  -- 10 +0x28: ADD  W2, W2, #1
  , 0x889ffc02#32  -- 11 +0x2c: STLR W2, [X0]
  , 0xd2800020#32  -- 12 +0x30: MOVZ X0, #1
  , 0xd65f03c0#32  -- 13 +0x34: RET
  , 0xd2800000#32  -- 14 +0x38: MOVZ X0, #0 (full)
  , 0xd65f03c0#32  -- 15 +0x3c: RET
  ]

/-- Lock-free `spsc_try_pop` (`x0 = ringAddr` → `x0 = 1, x1 = val` if popped, `x0 = 0` if empty). -/
@[expose] public def spscTryPopWords (k : Nat) : List (BitVec 32) :=
  [ 0xb9400402#32  -- 0  +0x00: LDR  W2, [X0, #4]
  , 0x88dffc03#32  -- 1  +0x04: LDAR W3, [X0]
  , 0x4b020064#32  -- 2  +0x08: SUB  W4, W3, W2
  , 0x34000144#32  -- 3  +0x0c: CBZ  W4, +0x28 (empty @ +0x34)
  , spscUbfxWord k -- 4  +0x10: UBFX W5, W2, #0, #k
  , 0x91002006#32  -- 5  +0x14: ADD  X6, X0, #8
  , 0x8b050cc6#32  -- 6  +0x18: ADD  X6, X6, X5, LSL #3
  , 0xf94000c1#32  -- 7  +0x1c: LDR  X1, [X6, #0]
  , 0x11000442#32  -- 8  +0x20: ADD  W2, W2, #1
  , 0x91001007#32  -- 9  +0x24: ADD  X7, X0, #4
  , 0x889ffce2#32  -- 10 +0x28: STLR W2, [X7]
  , 0xd2800020#32  -- 11 +0x2c: MOVZ X0, #1
  , 0xd65f03c0#32  -- 12 +0x30: RET
  , 0xd2800000#32  -- 13 +0x34: MOVZ X0, #0 (empty)
  , 0xd65f03c0#32  -- 14 +0x38: RET
  ]

/-- Spinning lock-free `spsc_push` (`x0 = ringAddr`, `x1 = val`): loops until slot is free. -/
@[expose] public def spscPushWords (k : Nat) : List (BitVec 32) :=
  [ 0xb9400002#32  -- 0  +0x00: LDR  W2, [X0, #0]
  , 0x91001007#32  -- 1  +0x04: ADD  X7, X0, #4
  , 0x88dffce3#32  -- 2  +0x08: LDAR W3, [X7]          (loop)
  , 0x4b030044#32  -- 3  +0x0c: SUB  W4, W2, W3
  , spscLsrWord k  -- 4  +0x10: LSR  W4, W4, #k
  , 0x35ffffa4#32  -- 5  +0x14: CBNZ W4, -0x0c (loop @ +0x08)
  , spscUbfxWord k -- 6  +0x18: UBFX W5, W2, #0, #k
  , 0x91002006#32  -- 7  +0x1c: ADD  X6, X0, #8
  , 0x8b050cc6#32  -- 8  +0x20: ADD  X6, X6, X5, LSL #3
  , 0xf90000c1#32  -- 9  +0x24: STR  X1, [X6, #0]
  , 0x11000442#32  -- 10 +0x28: ADD  W2, W2, #1
  , 0x889ffc02#32  -- 11 +0x2c: STLR W2, [X0]
  , 0xd65f03c0#32  -- 12 +0x30: RET
  ]

/-- Spinning lock-free `spsc_pop` (`x0 = ringAddr` → `x1 = val`): loops until non-empty. -/
@[expose] public def spscPopWords (k : Nat) : List (BitVec 32) :=
  [ 0xb9400402#32  -- 0  +0x00: LDR  W2, [X0, #4]
  , 0x88dffc03#32  -- 1  +0x04: LDAR W3, [X0]          (loop)
  , 0x4b020064#32  -- 2  +0x08: SUB  W4, W3, W2
  , 0x34ffffc4#32  -- 3  +0x0c: CBZ  W4, -0x08 (loop @ +0x04)
  , spscUbfxWord k -- 4  +0x10: UBFX W5, W2, #0, #k
  , 0x91002006#32  -- 5  +0x14: ADD  X6, X0, #8
  , 0x8b050cc6#32  -- 6  +0x18: ADD  X6, X6, X5, LSL #3
  , 0xf94000c1#32  -- 7  +0x1c: LDR  X1, [X6, #0]
  , 0x11000442#32  -- 8  +0x20: ADD  W2, W2, #1
  , 0x91001007#32  -- 9  +0x24: ADD  X7, X0, #4
  , 0x889ffce2#32  -- 10 +0x28: STLR W2, [X7]
  , 0xd65f03c0#32  -- 11 +0x2c: RET
  ]

private theorem evalPureWord_lsr_of_dec {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (pc : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode (spscLsrWord k) = some (.bitfield .W32 .UBFM .x4 .x4 k 31)) :
    evalPureWord? pc (spscLsrWord k) rb =
      some (pc + 4#64,
        rb.writeReg64 .x4 (((rb.readReg64 .x4).truncate 32 >>> k).zeroExtend 64)) := by
  unfold evalPureWord?
  rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, evalBitfieldPure, evalBitfield,
    MachineRegs.readReg, MachineRegs.writeReg, MachineRegs.writeReg32]
  have hmod : k % 32 = k := Nat.mod_eq_of_lt (by omega)
  have hop : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp only [hmod, hop, BEq.rfl, Bool.and_self, ↓reduceIte]
  apply congrArg (fun v => some (pc + 4#64, rb.writeReg64 .x4 v))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, MachineRegs.readReg32, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · by_cases hsum : k + i < 32
    · simp [h32, hsum, show k + i < 64 by omega]
    · simp [h32, hsum]
  · simp [h32, show ¬ k + i < 32 by omega]

private theorem evalPureWord_lsr_1_8 {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc (spscLsrWord k) rb =
      some (pc + 4#64,
        rb.writeReg64 .x4 (((rb.readReg64 .x4).truncate 32 >>> k).zeroExtend 64)) := by
  apply evalPureWord_lsr_of_dec hk1 (by omega)
  have hdecAll : ∀ j : Fin 8,
      Arm64.decode (spscLsrWord (j.val + 1)) =
        some (.bitfield .W32 .UBFM .x4 .x4 (j.val + 1) 31) := by decide +kernel
  have h := hdecAll ⟨k - 1, by omega⟩
  simpa [show k - 1 + 1 = k by omega] using h

private theorem evalPureWord_lsr_9_16 {k : Nat} (hk9 : 9 ≤ k) (hk16 : k ≤ 16)
    (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc (spscLsrWord k) rb =
      some (pc + 4#64,
        rb.writeReg64 .x4 (((rb.readReg64 .x4).truncate 32 >>> k).zeroExtend 64)) := by
  apply evalPureWord_lsr_of_dec (by omega) hk16
  have hdecAll : ∀ j : Fin 8,
      Arm64.decode (spscLsrWord (j.val + 9)) =
        some (.bitfield .W32 .UBFM .x4 .x4 (j.val + 9) 31) := by decide +kernel
  have h := hdecAll ⟨k - 9, by omega⟩
  simpa [show k - 9 + 9 = k by omega] using h

private theorem evalPureWord_lsr {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc (spscLsrWord k) rb =
      some (pc + 4#64,
        rb.writeReg64 .x4 (((rb.readReg64 .x4).truncate 32 >>> k).zeroExtend 64)) := by
  by_cases h8 : k ≤ 8
  · exact evalPureWord_lsr_1_8 hk1 h8 pc rb
  · exact evalPureWord_lsr_9_16 (by omega) hk16 pc rb

private theorem evalPureWord_ubfx_of_dec {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (pc : BitVec 64) (rb : MachineRegs) (n : Nat)
    (hx2 : rb.readReg64 .x2 = (BitVec.ofNat 32 n).zeroExtend 64)
    (hdec : Arm64.decode (spscUbfxWord k) = some (.bitfield .W32 .UBFM .x5 .x2 0 (k - 1))) :
    evalPureWord? pc (spscUbfxWord k) rb =
      some (pc + 4#64, rb.writeReg64 .x5 (BitVec.ofNat 64 (n % 2 ^ k))) := by
  unfold evalPureWord?
  rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, evalBitfieldPure, evalBitfield,
    MachineRegs.readReg, MachineRegs.writeReg, MachineRegs.writeReg32, MachineRegs.readReg32]
  rw [hx2]
  have hmod : (k - 1) % 32 = k - 1 := Nat.mod_eq_of_lt (by omega)
  have hne : ((k - 1) + 1 == 32) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hlen : (k - 1) - 0 + 1 = k := by omega
  have hop : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hop2 : (BitfieldOp.UBFM == BitfieldOp.SBFM) = false := rfl
  simp only [Nat.zero_mod, hmod, hne, hop, hop2, Nat.not_lt_zero, decide_false,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_le, hlen,
    BitVec.ushiftRight_zero]
  apply congrArg (fun v => some (pc + 4#64, rb.writeReg64 .x5 v))
  apply BitVec.eq_of_toNat_eq
  have hshift : Nat.shiftLeft 1 k = 2 ^ k := by simp [Nat.shiftLeft_eq]
  have hpow : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  have hlt1 : 2 ^ k - 1 < 2 ^ 64 := by
    have := cap_le_65536 hk16; omega
  have hlt2 : n % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt n (by omega)) (by omega)
  have hlt3 : n % 2 ^ k < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.two_pow_pos k)) hpow
  have hlt4 : n % 2 ^ k < 2 ^ 64 := Nat.lt_trans hlt3 (by omega)
  simp only [hshift, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
    Nat.mod_mod,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ hdvd,
    Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt4]

private theorem evalPureWord_ubfx_1_8 {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (pc : BitVec 64) (rb : MachineRegs) (n : Nat)
    (hx2 : rb.readReg64 .x2 = (BitVec.ofNat 32 n).zeroExtend 64) :
    evalPureWord? pc (spscUbfxWord k) rb =
      some (pc + 4#64, rb.writeReg64 .x5 (BitVec.ofNat 64 (n % 2 ^ k))) := by
  apply evalPureWord_ubfx_of_dec hk1 (by omega) pc rb n hx2
  have hdecAll : ∀ j : Fin 8,
      Arm64.decode (spscUbfxWord (j.val + 1)) =
        some (.bitfield .W32 .UBFM .x5 .x2 0 j.val) := by decide +kernel
  have h := hdecAll ⟨k - 1, by omega⟩
  simpa [show k - 1 + 1 = k by omega] using h

private theorem evalPureWord_ubfx_9_16 {k : Nat} (hk9 : 9 ≤ k) (hk16 : k ≤ 16)
    (pc : BitVec 64) (rb : MachineRegs) (n : Nat)
    (hx2 : rb.readReg64 .x2 = (BitVec.ofNat 32 n).zeroExtend 64) :
    evalPureWord? pc (spscUbfxWord k) rb =
      some (pc + 4#64, rb.writeReg64 .x5 (BitVec.ofNat 64 (n % 2 ^ k))) := by
  apply evalPureWord_ubfx_of_dec (by omega) hk16 pc rb n hx2
  have hdecAll : ∀ j : Fin 8,
      Arm64.decode (spscUbfxWord (j.val + 9)) =
        some (.bitfield .W32 .UBFM .x5 .x2 0 (j.val + 8)) := by decide +kernel
  have h := hdecAll ⟨k - 9, by omega⟩
  simpa [show k - 9 + 9 = k by omega, show k - 9 + 8 = k - 1 by omega] using h

private theorem evalPureWord_ubfx {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (pc : BitVec 64) (rb : MachineRegs) (n : Nat)
    (hx2 : rb.readReg64 .x2 = (BitVec.ofNat 32 n).zeroExtend 64) :
    evalPureWord? pc (spscUbfxWord k) rb =
      some (pc + 4#64, rb.writeReg64 .x5 (BitVec.ofNat 64 (n % 2 ^ k))) := by
  by_cases h8 : k ≤ 8
  · exact evalPureWord_ubfx_1_8 hk1 h8 pc rb n hx2
  · exact evalPureWord_ubfx_9_16 (by omega) hk16 pc rb n hx2

end Code

/-! ## Section 4: Ghost State, Ring Invariant, Allocation, & FIFO Prefix -/

section GhostAndInv

/-- Ghost camera tracking a history list together with an optional checked-out slot witness. -/
public abbrev SpscGhostUR : Type :=
  GhostVarUR (List (BitVec 64) × Option (BitVec 64))

/-- Ghost handle identifying an SPSC ring instance. -/
public structure SpscHandle where
  pushed : AtomSep.GName
  popped : AtomSep.GName
  ringAddr : BitVec 64
  deriving DecidableEq, Repr

/-- Byte address of data slot `idx` (`0 ≤ idx < 2 ^ k`) in a ring at `ringAddr`. -/
@[expose] public def spscSlotAddr (ringAddr : BitVec 64) (idx : Nat) : BitVec 64 :=
  ringAddr + 8#64 + BitVec.ofNat 64 (8 * idx)

/-- Exclusive ownership of `cap` unallocated 64-bit data slots starting at `ringAddr + 8`. -/
public def spscFreeSlots {Extra : Nat → Iris.GFunctor}
    (ringAddr : BitVec 64) (cap : Nat) : MtIPropFor Extra :=
  sepRange cap (fun j => iprop(∃ v : BitVec 64, ptsTo64 (spscSlotAddr ringAddr j) (.own 1) v))

/-- Empty free-slot bundle (`cap = 0`). -/
public theorem spscFreeSlots_zero {Extra : Nat → Iris.GFunctor} (ringAddr : BitVec 64) :
    (emp : MtIPropFor Extra) ⊢ spscFreeSlots ringAddr 0 := by
  unfold spscFreeSlots sepRange
  exact .rfl

/-- Append one 64-bit free slot (`n`) to `spscFreeSlots ringAddr n`. -/
public theorem spscFreeSlots_succ {Extra : Nat → Iris.GFunctor}
    (ringAddr : BitVec 64) (n : Nat) (v : BitVec 64) :
    iprop(spscFreeSlots (Extra := Extra) ringAddr n ∗
        ptsTo64 (spscSlotAddr ringAddr n) (.own 1) v) ⊢
      spscFreeSlots (Extra := Extra) ringAddr (n + 1) := by
  unfold spscFreeSlots
  simp only [sepRange]
  exact Iris.BI.sep_mono .rfl (Iris.BI.exists_intro v)

/-- Per-slot ownership inside the ring invariant:
    - In-flight slots (`off < pushed.length - popped.length`) store `pushed[popped.length + off]`
      unless checked out by the consumer (`off = 0 ∧ consOut.isSome`).
    - Free slots store an arbitrary 64-bit value unless checked out by the producer
      (`j = pushed.length % 2 ^ k ∧ prodOut.isSome`). -/
private def spscSlot {Extra : Nat → Iris.GFunctor}
    (ringAddr : BitVec 64) (k : Nat)
    (pushed popped : List (BitVec 64)) (prodOut consOut : Option (BitVec 64))
    (j : Nat) : MtIPropFor Extra :=
  let cap := 2 ^ k
  let off := (j + cap - popped.length % cap) % cap
  if off < pushed.length - popped.length then
    if off = 0 ∧ consOut.isSome then iprop(emp)
    else ptsTo64 (spscSlotAddr ringAddr j) (.own 1) (pushed.getD (popped.length + off) 0#64)
  else
    if j = pushed.length % cap ∧ prodOut.isSome then iprop(emp)
    else iprop(∃ v : BitVec 64, ptsTo64 (spscSlotAddr ringAddr j) (.own 1) v)

private instance instTimelessSpscSlot {Extra : Nat → Iris.GFunctor}
    (ringAddr : BitVec 64) (k : Nat)
    (pushed popped : List (BitVec 64)) (prodOut consOut : Option (BitVec 64)) (j : Nat) :
    Timeless (spscSlot (Extra := Extra) ringAddr k pushed popped prodOut consOut j) := by
  unfold spscSlot
  dsimp only
  split <;> split <;> infer_instance

/-- Timeless core of the SPSC ring invariant (pure FIFO bounds, ghost quarters, header quarters,
    and all `2 ^ k` physical buffer slots). Separated from `sepList Φ` so opening `▷ spscRingInv`
    strips `▷` off the timeless core without requiring `£ 1` or `Timeless (Φ v)`. -/
private def spscRingCore {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (ringAddr : BitVec 64) (k : Nat) (γ : SpscHandle)
    (pushed popped : List (BitVec 64)) (prodOut consOut : Option (BitVec 64)) :
    MtIPropFor Extra :=
  iprop(⌜popped <+: pushed ∧
        pushed.length - popped.length ≤ 2 ^ k ∧
        (prodOut.isSome → pushed.length - popped.length < 2 ^ k) ∧
        (∀ v, consOut = some v →
          ∃ h : popped.length < pushed.length, pushed[popped.length]'h = v)⌝ ∗
    ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, prodOut) ∗
    ghostVar (Extra := Extra) γ.popped (.own Qp.quarter) (popped, consOut) ∗
    ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
    ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
    sepRange (2 ^ k) (spscSlot ringAddr k pushed popped prodOut consOut))

private instance instTimelessSpscRingCore {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (ringAddr : BitVec 64) (k : Nat) (γ : SpscHandle)
    (pushed popped : List (BitVec 64)) (prodOut consOut : Option (BitVec 64)) :
    Timeless (spscRingCore (Extra := Extra) ringAddr k γ pushed popped prodOut consOut) := by
  unfold spscRingCore
  haveI : Timeless (sepRange (2 ^ k)
      (spscSlot (Extra := Extra) ringAddr k pushed popped prodOut consOut)) :=
    sepRange_timeless (2 ^ k) _ (fun j _ => instTimelessSpscSlot ringAddr k pushed popped prodOut consOut j)
  infer_instance

/-- Full Iris invariant body for an SPSC ring buffer parameterized by arbitrary payload
    ownership `Φ : BitVec 64 → MtIPropFor Extra`. -/
public def spscRingInv {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (ringAddr : BitVec 64) (k : Nat) (γ : SpscHandle)
    (Φ : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ pushed : List (BitVec 64), ∃ popped : List (BitVec 64),
    ∃ prodOut : Option (BitVec 64), ∃ consOut : Option (BitVec 64),
      spscRingCore ringAddr k γ pushed popped prodOut consOut ∗
      sepList Φ (pushed.drop popped.length))

/-- Persistent SPSC ring knowledge: layout/capacity validity plus the Iris invariant. -/
public def isSpscRing {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (N : AtomSep.MtIris.Namespace) (ringAddr : BitVec 64) (k : Nat) (γ : SpscHandle)
    (Φ : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
         ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
    inv N.mask (spscRingInv ringAddr k γ Φ))

public instance instPersistentIsSpscRing {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (N : AtomSep.MtIris.Namespace) (ringAddr : BitVec 64) (k : Nat) (γ : SpscHandle)
    (Φ : BitVec 64 → MtIPropFor Extra) :
    Persistent (isSpscRing (Extra := Extra) N ringAddr k γ Φ) := by
  unfold isSpscRing; infer_instance

/-- Exclusive producer handle recording the exact sequence `pushed` of values pushed so far. -/
public def spscProducer {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (γ : SpscHandle) (pushed : List (BitVec 64)) : MtIPropFor Extra :=
  iprop(ghostVar (Extra := Extra) γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
    ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length))

public instance instTimelessSpscProducer {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (γ : SpscHandle) (pushed : List (BitVec 64)) :
    Timeless (spscProducer (Extra := Extra) γ pushed) := by
  unfold spscProducer; infer_instance

/-- Exclusive consumer handle recording the exact sequence `popped` of values popped so far. -/
public def spscConsumer {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (γ : SpscHandle) (popped : List (BitVec 64)) : MtIPropFor Extra :=
  iprop(ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗
    ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length))

public instance instTimelessSpscConsumer {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (γ : SpscHandle) (popped : List (BitVec 64)) :
    Timeless (spscConsumer (Extra := Extra) γ popped) := by
  unfold spscConsumer; infer_instance

/-- Internal mid-operation producer handle (slot `pushed.length % 2^k` checked out). -/
private def spscProdMid {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (γ : SpscHandle) (pushed : List (BitVec 64)) : MtIPropFor Extra :=
  iprop(ghostVar (Extra := Extra) γ.pushed (.own Qp.threeQuarters) (pushed, some 0#64) ∗
    ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length))

/-- Internal mid-operation consumer handle (slot `popped.length % 2^k` holding `v` checked out). -/
private def spscConsMid {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (γ : SpscHandle) (popped : List (BitVec 64)) (v : BitVec 64) : MtIPropFor Extra :=
  iprop(ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (popped, some v) ∗
    ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length))

/-- Exclusivity: no two threads can simultaneously hold `spscProducer γ _`. -/
public theorem spscProducer_exclusive {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (γ : SpscHandle) (xs ys : List (BitVec 64)) :
    iprop(spscProducer (Extra := Extra) γ xs ∗ spscProducer γ ys) ⊢ iprop(False) := by
  unfold spscProducer
  refine (entails_of_ac (by ac_rfl :
    iprop((ghostVar (Extra := Extra) γ.pushed (.own Qp.threeQuarters) (xs, (none : Option (BitVec 64))) ∗
           ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 xs.length)) ∗
          (ghostVar γ.pushed (.own Qp.threeQuarters) (ys, (none : Option (BitVec 64))) ∗
           ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 ys.length))) =
    iprop((ghostVar γ.pushed (.own Qp.threeQuarters) (xs, (none : Option (BitVec 64))) ∗
           ghostVar γ.pushed (.own Qp.threeQuarters) (ys, (none : Option (BitVec 64)))) ∗
          (ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 xs.length) ∗
           ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 ys.length))))).trans ?_
  refine (BI.sep_mono_left (ghostVar_valid_2 γ.pushed (.own Qp.threeQuarters) (.own Qp.threeQuarters)
    (xs, (none : Option (BitVec 64))) (ys, (none : Option (BitVec 64))))).trans ?_
  exact pure_elim_sep_l fun ⟨hv, _⟩ =>
    False.elim (dfrac_threeQuarters_op_invalid hv)

/-- Exclusivity: no two threads can simultaneously hold `spscConsumer γ _`. -/
public theorem spscConsumer_exclusive {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (γ : SpscHandle) (xs ys : List (BitVec 64)) :
    iprop(spscConsumer (Extra := Extra) γ xs ∗ spscConsumer γ ys) ⊢ iprop(False) := by
  unfold spscConsumer
  refine (entails_of_ac (by ac_rfl :
    iprop((ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (xs, (none : Option (BitVec 64))) ∗
           ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 xs.length)) ∗
          (ghostVar γ.popped (.own Qp.threeQuarters) (ys, (none : Option (BitVec 64))) ∗
           ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 ys.length))) =
    iprop((ghostVar γ.popped (.own Qp.threeQuarters) (xs, (none : Option (BitVec 64))) ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (ys, (none : Option (BitVec 64)))) ∗
          (ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 xs.length) ∗
           ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 ys.length))))).trans ?_
  refine (BI.sep_mono_left (ghostVar_valid_2 γ.popped (.own Qp.threeQuarters) (.own Qp.threeQuarters)
    (xs, (none : Option (BitVec 64))) (ys, (none : Option (BitVec 64))))).trans ?_
  exact pure_elim_sep_l fun ⟨hv, _⟩ =>
    False.elim (dfrac_threeQuarters_op_invalid hv)

/-! ### Invariant Open/Close & Slot Checkout/Checkin Helpers -/

private theorem later_spscRingInv_elim_fupd {Extra : Nat → Iris.GFunctor}
    [InConstG Extra SpscGhostUR]
    {E1 E2 : CoPset} {ringAddr : BitVec 64} {k : Nat} {γ : SpscHandle}
    {Φ : BitVec 64 → MtIPropFor Extra} {R Q : MtIPropFor Extra}
    (hcont : ∀ pushed popped prodOut consOut,
      iprop(spscRingCore ringAddr k γ pushed popped prodOut consOut ∗
            ▷ sepList Φ (pushed.drop popped.length) ∗ R) ⊢ MtIris.fupd E1 E2 Q) :
    iprop(▷ spscRingInv ringAddr k γ Φ ∗ R) ⊢ MtIris.fupd E1 E2 Q := by
  unfold spscRingInv
  have hEx : ∀ {α : Type} {P : α → MtIPropFor Extra} {S : MtIPropFor Extra},
      (∀ a, iprop(▷ P a ∗ S) ⊢ MtIris.fupd E1 E2 Q) →
      iprop(▷ (∃ a, P a) ∗ S) ⊢ MtIris.fupd E1 E2 Q := fun {α P S} h =>
    (BI.sep_mono_left BI.later_exists_except0).trans <|
    BI.except0_frame_right.trans <|
    (BI.except0_mono (BI.sep_exists_right.mp.trans (BI.exists_elim h))).trans
    except0_fupd_elim
  refine hEx fun pushed => hEx fun popped => hEx fun prodOut => hEx fun consOut => ?_
  refine (BI.sep_mono_left BI.later_sep.mp).trans ?_
  refine (entails_of_ac (by ac_rfl :
    iprop((▷ spscRingCore ringAddr k γ pushed popped prodOut consOut ∗
           ▷ sepList Φ (pushed.drop popped.length)) ∗ R) =
    iprop(▷ spscRingCore ringAddr k γ pushed popped prodOut consOut ∗
          (▷ sepList Φ (pushed.drop popped.length) ∗ R)))).trans ?_
  refine (BI.sep_mono_left (MtIris.fupd_timeless (E := E1))).trans ?_
  exact MtIris.fupd_frame_r.trans (MtIris.fupd_elim (hcont pushed popped prodOut consOut))

private theorem later_spscRingInv_elim_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {ringAddr : BitVec 64} {k : Nat} {γ : SpscHandle}
    {Φ : BitVec 64 → MtIPropFor Extra} {R : MtIPropFor Extra}
    {Post : ThreadNextU → MtIPropFor Extra}
    (hcont : ∀ pushed popped prodOut consOut,
      iprop(spscRingCore ringAddr k γ pushed popped prodOut consOut ∗
            ▷ sepList Φ (pushed.drop popped.length) ∗ R) ⊢
        wpOneStepModeStop m prog stop W tid E pc Post) :
    iprop(▷ spscRingInv ringAddr k γ Φ ∗ R) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post :=
  (later_spscRingInv_elim_fupd fun pushed popped prodOut consOut =>
    (hcont pushed popped prodOut consOut).trans MtIris.fupd_intro).trans
    fupd_wpOneStepModeStop

private theorem later_spscRingInv_intro {Extra : Nat → Iris.GFunctor}
    [InConstG Extra SpscGhostUR]
    {ringAddr : BitVec 64} {k : Nat} {γ : SpscHandle}
    {Φ : BitVec 64 → MtIPropFor Extra}
    (pushed popped : List (BitVec 64)) (prodOut consOut : Option (BitVec 64)) :
    iprop(spscRingCore ringAddr k γ pushed popped prodOut consOut ∗
          ▷ sepList Φ (pushed.drop popped.length)) ⊢
      iprop(▷ spscRingInv ringAddr k γ Φ) := by
  unfold spscRingInv
  refine (BI.sep_mono_left BI.later_intro).trans (BI.later_sep.mpr.trans ?_)
  refine BI.later_mono ?_
  have h1 : iprop(spscRingCore (Extra := Extra) ringAddr k γ pushed popped prodOut consOut ∗
      sepList Φ (pushed.drop popped.length)) ⊢
      iprop(∃ c, spscRingCore ringAddr k γ pushed popped prodOut c ∗
        sepList Φ (pushed.drop popped.length)) :=
    BI.exists_intro (Ψ := fun c => iprop(spscRingCore ringAddr k γ pushed popped prodOut c ∗
        sepList Φ (pushed.drop popped.length))) consOut
  have h2 : iprop(∃ c, spscRingCore (Extra := Extra) ringAddr k γ pushed popped prodOut c ∗
      sepList Φ (pushed.drop popped.length)) ⊢
      iprop(∃ p c, spscRingCore ringAddr k γ pushed popped p c ∗
        sepList Φ (pushed.drop popped.length)) :=
    BI.exists_intro (Ψ := fun p => iprop(∃ c, spscRingCore ringAddr k γ pushed popped p c ∗
        sepList Φ (pushed.drop popped.length))) prodOut
  have h3 : iprop(∃ p c, spscRingCore (Extra := Extra) ringAddr k γ pushed popped p c ∗
      sepList Φ (pushed.drop popped.length)) ⊢
      iprop(∃ pop p c, spscRingCore ringAddr k γ pushed pop p c ∗
        sepList Φ (pushed.drop pop.length)) :=
    BI.exists_intro (Ψ := fun pop => iprop(∃ p c, spscRingCore ringAddr k γ pushed pop p c ∗
        sepList Φ (pushed.drop pop.length))) popped
  have h4 : iprop(∃ pop p c, spscRingCore (Extra := Extra) ringAddr k γ pushed pop p c ∗
      sepList Φ (pushed.drop pop.length)) ⊢
      iprop(∃ push pop p c, spscRingCore ringAddr k γ push pop p c ∗
        sepList Φ (push.drop pop.length)) :=
    BI.exists_intro (Ψ := fun push => iprop(∃ pop p c, spscRingCore ringAddr k γ push pop p c ∗
        sepList Φ (push.drop pop.length))) pushed
  exact h1.trans (h2.trans (h3.trans h4))

private theorem sepRange_eq_of_eq {Extra : Nat → Iris.GFunctor}
    (n : Nat) (P Q : Nat → MtIPropFor Extra) (h : ∀ j, j < n → P j = Q j) :
    sepRange n P = sepRange n Q := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sepRange]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

private theorem spsc_off_eq_zero_iff {j tail cap : Nat} (hj : j < cap) (hpos : 0 < cap) :
    (j + cap - tail % cap) % cap = 0 ↔ j = tail % cap := by
  have ht : tail % cap < cap := Nat.mod_lt tail hpos
  constructor
  · intro h
    by_cases hge : tail % cap ≤ j
    · have h1 : j + cap - tail % cap = cap + (j - tail % cap) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro heq
    subst heq
    exact spsc_off_tail hpos

private theorem spscSlots_prod_checkout {Extra : Nat → Iris.GFunctor}
    {ringAddr : BitVec 64} {k : Nat}
    {pushed popped : List (BitVec 64)} {consOut : Option (BitVec 64)}
    (hle : popped.length ≤ pushed.length) (hlt : pushed.length - popped.length < 2 ^ k) :
    sepRange (2 ^ k) (spscSlot (Extra := Extra) ringAddr k pushed popped none consOut) ⊢
      iprop((∃ v : BitVec 64,
              ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) v) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped (some 0#64) consOut)) := by
  have hpos : 0 < 2 ^ k := cap_pos
  have hidx : pushed.length % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  rw [sepRange_focus hidx (spscSlot ringAddr k pushed popped none consOut)]
  rw [sepRange_focus hidx (spscSlot ringAddr k pushed popped (some 0#64) consOut)]
  have hoff : (pushed.length % 2 ^ k + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k =
      pushed.length - popped.length := spsc_off_head hle hlt
  have hself1 : spscSlot (Extra := Extra) ringAddr k pushed popped none consOut
      (pushed.length % 2 ^ k) =
      iprop(∃ v : BitVec 64, ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) v) := by
    unfold spscSlot; dsimp only; rw [hoff]; simp
  have hself2 : spscSlot (Extra := Extra) ringAddr k pushed popped (some 0#64) consOut
      (pushed.length % 2 ^ k) = iprop(emp) := by
    unfold spscSlot; dsimp only; rw [hoff]; simp
  rw [hself1, hself2]
  have hrest : sepRange (2 ^ k)
      (fun j => if j = pushed.length % 2 ^ k then iprop(emp)
        else spscSlot (Extra := Extra) ringAddr k pushed popped none consOut j) =
      sepRange (2 ^ k)
      (fun j => if j = pushed.length % 2 ^ k then iprop(emp)
        else spscSlot (Extra := Extra) ringAddr k pushed popped (some 0#64) consOut j) := by
    apply sepRange_eq_of_eq
    intro j _
    by_cases hjeq : j = pushed.length % 2 ^ k
    · simp [hjeq]
    · simp only [hjeq, ↓reduceIte]
      unfold spscSlot; dsimp only
      split
      · rfl
      · simp [hjeq]
  rw [hrest]
  exact BI.sep_mono_right BI.emp_sep.mpr

private theorem spscSlots_prod_checkin {Extra : Nat → Iris.GFunctor}
    {ringAddr : BitVec 64} {k : Nat}
    {pushed popped : List (BitVec 64)} {consOut : Option (BitVec 64)} (val : BitVec 64)
    (hle : popped.length ≤ pushed.length) (hlt : pushed.length - popped.length < 2 ^ k)
    (hcons : ∀ v, consOut = some v →
      ∃ h : popped.length < pushed.length, pushed[popped.length]'h = v) :
    iprop(ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗
          sepRange (2 ^ k) (spscSlot (Extra := Extra) ringAddr k pushed popped (some 0#64) consOut)) ⊢
      sepRange (2 ^ k) (spscSlot ringAddr k (pushed ++ [val]) popped none consOut) := by
  have hpos : 0 < 2 ^ k := cap_pos
  have hidx : pushed.length % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  rw [sepRange_focus hidx (spscSlot ringAddr k pushed popped (some 0#64) consOut)]
  rw [sepRange_focus hidx (spscSlot ringAddr k (pushed ++ [val]) popped none consOut)]
  have hoff : (pushed.length % 2 ^ k + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k =
      pushed.length - popped.length := spsc_off_head hle hlt
  have hself1 : spscSlot (Extra := Extra) ringAddr k pushed popped (some 0#64) consOut
      (pushed.length % 2 ^ k) = iprop(emp) := by
    unfold spscSlot; dsimp only; rw [hoff]; simp
  have hself2 : spscSlot (Extra := Extra) ringAddr k (pushed ++ [val]) popped none consOut
      (pushed.length % 2 ^ k) =
      ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val := by
    unfold spscSlot; dsimp only
    rw [hoff]
    have hlt' : pushed.length - popped.length < (pushed ++ [val]).length - popped.length := by
      simp; omega
    have hnoCons : ¬ (pushed.length - popped.length = 0 ∧ consOut.isSome) := by
      rintro ⟨h0, hcs⟩
      cases hc : consOut with
      | none => simp [hc] at hcs
      | some w =>
        rcases hcons w hc with ⟨hltc, _⟩
        omega
    have hget : (pushed ++ [val]).getD (popped.length + (pushed.length - popped.length)) 0#64 = val := by
      have hidxEq : popped.length + (pushed.length - popped.length) = pushed.length := by omega
      rw [hidxEq]
      simp [List.getD]
    simp only [hlt', hnoCons, ↓reduceIte, hget]
  rw [hself1, hself2]
  have hrest : sepRange (2 ^ k)
      (fun j => if j = pushed.length % 2 ^ k then iprop(emp)
        else spscSlot (Extra := Extra) ringAddr k pushed popped (some 0#64) consOut j) =
      sepRange (2 ^ k)
      (fun j => if j = pushed.length % 2 ^ k then iprop(emp)
        else spscSlot (Extra := Extra) ringAddr k (pushed ++ [val]) popped none consOut j) := by
    apply sepRange_eq_of_eq
    intro j hj
    by_cases hjeq : j = pushed.length % 2 ^ k
    · simp [hjeq]
    · simp only [hjeq, ↓reduceIte]
      have hneOff := spsc_off_ne_of_ne hj hle hlt hjeq
      unfold spscSlot; dsimp only
      have hiff : ((j + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k < pushed.length - popped.length) ↔
          ((j + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k < (pushed ++ [val]).length - popped.length) := by
        simp; omega
      by_cases hin : (j + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k < pushed.length - popped.length
      · have hin' : (j + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k <
            (pushed ++ [val]).length - popped.length := hiff.mp hin
        simp only [hin, hin', ↓reduceIte]
        have hget : (pushed ++ [val]).getD
            (popped.length + (j + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k) 0#64 =
            pushed.getD (popped.length + (j + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k) 0#64 := by
          have hltp : popped.length + (j + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k < pushed.length := by
            omega
          simp [List.getD, List.getElem?_append_left hltp]
        rw [hget]
      · have hin' : ¬ ((j + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k <
            (pushed ++ [val]).length - popped.length) := fun h => hin (hiff.mpr h)
        simp only [hin, hin', hjeq, ↓reduceIte, false_and, Option.isSome_none, Bool.false_eq_true,
          and_false]
  rw [hrest]
  exact BI.sep_mono_right BI.emp_sep.mp

private theorem spscSlots_cons_checkout {Extra : Nat → Iris.GFunctor}
    {ringAddr : BitVec 64} {k : Nat}
    {pushed popped : List (BitVec 64)} {prodOut : Option (BitVec 64)}
    (hlt : popped.length < pushed.length) :
    sepRange (2 ^ k) (spscSlot (Extra := Extra) ringAddr k pushed popped prodOut none) ⊢
      iprop(ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1)
              (pushed[popped.length]'hlt) ∗
            sepRange (2 ^ k)
              (spscSlot ringAddr k pushed popped prodOut (some (pushed[popped.length]'hlt)))) := by
  have hpos : 0 < 2 ^ k := cap_pos
  have hidx : popped.length % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  rw [sepRange_focus hidx (spscSlot ringAddr k pushed popped prodOut none)]
  rw [sepRange_focus hidx (spscSlot ringAddr k pushed popped prodOut (some (pushed[popped.length]'hlt)))]
  have hoff : (popped.length % 2 ^ k + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k = 0 :=
    spsc_off_tail hpos
  have hself1 : spscSlot (Extra := Extra) ringAddr k pushed popped prodOut none
      (popped.length % 2 ^ k) =
      ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1)
        (pushed[popped.length]'hlt) := by
    unfold spscSlot; dsimp only; rw [hoff]
    have hlt0 : 0 < pushed.length - popped.length := by omega
    have hget : pushed.getD (popped.length + 0) 0#64 = pushed[popped.length]'hlt := by
      simp [List.getD, hlt]
    simp only [hlt0, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false, hget]
  have hself2 : spscSlot (Extra := Extra) ringAddr k pushed popped prodOut
      (some (pushed[popped.length]'hlt)) (popped.length % 2 ^ k) = iprop(emp) := by
    unfold spscSlot; dsimp only; rw [hoff]
    have hlt0 : 0 < pushed.length - popped.length := by omega
    simp [hlt0]
  rw [hself1, hself2]
  have hrest : sepRange (2 ^ k)
      (fun j => if j = popped.length % 2 ^ k then iprop(emp)
        else spscSlot (Extra := Extra) ringAddr k pushed popped prodOut none j) =
      sepRange (2 ^ k)
      (fun j => if j = popped.length % 2 ^ k then iprop(emp)
        else spscSlot (Extra := Extra) ringAddr k pushed popped prodOut
          (some (pushed[popped.length]'hlt)) j) := by
    apply sepRange_eq_of_eq
    intro j hj
    by_cases hjeq : j = popped.length % 2 ^ k
    · simp [hjeq]
    · simp only [hjeq, ↓reduceIte]
      have hne0 : (j + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k ≠ 0 := by
        intro h0
        exact hjeq ((spsc_off_eq_zero_iff hj hpos).mp h0)
      unfold spscSlot; dsimp only
      split
      · simp [hne0]
      · rfl
  rw [hrest]
  exact BI.sep_mono_right (BI.emp_sep.mpr)

private theorem spscSlots_cons_checkin {Extra : Nat → Iris.GFunctor}
    {ringAddr : BitVec 64} {k : Nat}
    {pushed popped : List (BitVec 64)} {prodOut : Option (BitVec 64)} (v : BitVec 64)
    (hlt : popped.length < pushed.length) (hcap : pushed.length - popped.length ≤ 2 ^ k)
    (hprod : prodOut.isSome → pushed.length - popped.length < 2 ^ k) :
    iprop(ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗
          sepRange (2 ^ k) (spscSlot (Extra := Extra) ringAddr k pushed popped prodOut (some v))) ⊢
      sepRange (2 ^ k) (spscSlot ringAddr k pushed (popped ++ [v]) prodOut none) := by
  have hpos : 0 < 2 ^ k := cap_pos
  have hidx : popped.length % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  rw [sepRange_focus hidx (spscSlot ringAddr k pushed popped prodOut (some v))]
  rw [sepRange_focus hidx (spscSlot ringAddr k pushed (popped ++ [v]) prodOut none)]
  have hoff1 : (popped.length % 2 ^ k + 2 ^ k - popped.length % 2 ^ k) % 2 ^ k = 0 :=
    spsc_off_tail hpos
  have hoff2 : (popped.length % 2 ^ k + 2 ^ k - (popped ++ [v]).length % 2 ^ k) % 2 ^ k =
      2 ^ k - 1 := by
    simp only [List.length_append, List.length_singleton]
    exact spsc_off_tail_succ_self hpos
  have hself1 : spscSlot (Extra := Extra) ringAddr k pushed popped prodOut (some v)
      (popped.length % 2 ^ k) = iprop(emp) := by
    unfold spscSlot; dsimp only; rw [hoff1]
    have hlt0 : 0 < pushed.length - popped.length := by omega
    simp [hlt0]
  have hself2 : spscSlot (Extra := Extra) ringAddr k pushed (popped ++ [v]) prodOut none
      (popped.length % 2 ^ k) =
      iprop(∃ w : BitVec 64,
        ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) w) := by
    unfold spscSlot; dsimp only; rw [hoff2]
    have hnlt : ¬ (2 ^ k - 1 < pushed.length - (popped ++ [v]).length) := by
      simp; omega
    have hnoProd : ¬ (popped.length % 2 ^ k = pushed.length % 2 ^ k ∧ prodOut.isSome) := by
      rintro ⟨heq, hp⟩
      exact spsc_mod_ne_of_lt hlt (hprod hp) heq.symm
    simp only [hnlt, hnoProd, ↓reduceIte]
  rw [hself1, hself2]
  have hrest : sepRange (2 ^ k)
      (fun j => if j = popped.length % 2 ^ k then iprop(emp)
        else spscSlot (Extra := Extra) ringAddr k pushed popped prodOut (some v) j) =
      sepRange (2 ^ k)
      (fun j => if j = popped.length % 2 ^ k then iprop(emp)
        else spscSlot (Extra := Extra) ringAddr k pushed (popped ++ [v]) prodOut none j) := by
    apply sepRange_eq_of_eq
    intro j hj
    by_cases hjeq : j = popped.length % 2 ^ k
    · simp [hjeq]
    · simp only [hjeq, ↓reduceIte]
      have hsucc := spsc_off_tail_succ_other hj hpos hjeq
      unfold spscSlot; dsimp only
      simp only [List.length_append, List.length_singleton]
      rw [hsucc]
      have hiff : ((j + 2 ^ k - (popped.length + 1) % 2 ^ k) % 2 ^ k + 1 <
            pushed.length - popped.length) ↔
          ((j + 2 ^ k - (popped.length + 1) % 2 ^ k) % 2 ^ k <
            pushed.length - (popped.length + 1)) := by omega
      by_cases hin : (j + 2 ^ k - (popped.length + 1) % 2 ^ k) % 2 ^ k <
          pushed.length - (popped.length + 1)
      · have hin1 := hiff.mpr hin
        simp only [hin, hin1, ↓reduceIte]
        have hidxEq : popped.length + ((j + 2 ^ k - (popped.length + 1) % 2 ^ k) % 2 ^ k + 1) =
            popped.length + 1 + (j + 2 ^ k - (popped.length + 1) % 2 ^ k) % 2 ^ k := by omega
        rw [hidxEq]
        simp
      · have hin1 : ¬ ((j + 2 ^ k - (popped.length + 1) % 2 ^ k) % 2 ^ k + 1 <
            pushed.length - popped.length) := fun h => hin (hiff.mp h)
        simp [hin, hin1]
  rw [hrest]
  exact BI.sep_mono
    (BI.exists_intro (Ψ := fun w => ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) w) v)
    BI.emp_sep.mp

/-! ### Allocation, Initialization, & FIFO Prefix Corollary -/

/-- Ghost allocation of an SPSC ring buffer from zeroed `head`/`tail` headers and `2 ^ k`
    exclusive 64-bit buffer slots. Supports arbitrary (possibly non-timeless) `Φ`. -/
public theorem spscRing_alloc {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {ringAddr : BitVec 64} {k : Nat}
    (Φ : BitVec 64 → MtIPropFor Extra)
    (hk1 : 1 ≤ k) (hk16 : k ≤ 16) (halign : ringAddr.toNat % 8 = 0)
    (hva : ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT) :
    iprop(ptsTo32 (Extra := Extra) ringAddr (.own 1) 0#32 ∗
          ptsTo32 (ringAddr + 4#64) (.own 1) 0#32 ∗
          spscFreeSlots ringAddr (2 ^ k)) ⊢
      |={E, E}=> iprop(∃ γ : SpscHandle,
        isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ []) := by
  let initVal : List (BitVec 64) × Option (BitVec 64) := ([], none)
  refine fupd_step (ghostVar_alloc_fupd (Extra := Extra) E initVal) (BI.emp_sep.mpr) ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun γpush => ?_)
  refine fupd_step (ghostVar_alloc_fupd (Extra := Extra) E initVal) (BI.emp_sep.mpr) ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun γpop => ?_)
  let γ : SpscHandle := ⟨γpush, γpop, ringAddr⟩
  have hgpSplit : ghostVar (Extra := Extra) γpush (.own 1) initVal ⊢
      iprop(ghostVar γpush (.own Qp.quarter) initVal ∗
            ghostVar γpush (.own Qp.threeQuarters) initVal) := by
    rw [← dfrac_quarter_op_threeQuarters]; exact ghostVar_split _ _ _ _
  have hgcSplit : ghostVar (Extra := Extra) γpop (.own 1) initVal ⊢
      iprop(ghostVar γpop (.own Qp.quarter) initVal ∗
            ghostVar γpop (.own Qp.threeQuarters) initVal) := by
    rw [← dfrac_quarter_op_threeQuarters]; exact ghostVar_split _ _ _ _
  have hhSplit : ptsTo32 (Extra := Extra) ringAddr (.own 1) 0#32 ⊢
      iprop(ptsTo32 ringAddr (.own Qp.quarter) 0#32 ∗
            ptsTo32 ringAddr (.own Qp.threeQuarters) 0#32) := by
    rw [← dfrac_quarter_op_threeQuarters]; exact ptsTo32_split _ _ _ _
  have htSplit : ptsTo32 (Extra := Extra) (ringAddr + 4#64) (.own 1) 0#32 ⊢
      iprop(ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) 0#32 ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) 0#32) := by
    rw [← dfrac_quarter_op_threeQuarters]; exact ptsTo32_split _ _ _ _
  have hfree : spscFreeSlots (Extra := Extra) ringAddr (2 ^ k) =
      sepRange (2 ^ k) (spscSlot ringAddr k [] [] none none) := by
    unfold spscFreeSlots
    apply sepRange_eq_of_eq
    intro j _
    unfold spscSlot; simp
  have hCore : iprop(ghostVar (Extra := Extra) γpush (.own Qp.quarter) initVal ∗
      ghostVar γpop (.own Qp.quarter) initVal ∗
      ptsTo32 ringAddr (.own Qp.quarter) 0#32 ∗
      ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) 0#32 ∗
      spscFreeSlots ringAddr (2 ^ k)) ⊢
      iprop(▷ spscRingInv ringAddr k γ Φ) := by
    rw [hfree]
    have hPure : ([] : List (BitVec 64)) <+: [] ∧
        ([] : List (BitVec 64)).length - ([] : List (BitVec 64)).length ≤ 2 ^ k ∧
        ((none : Option (BitVec 64)).isSome →
          ([] : List (BitVec 64)).length - ([] : List (BitVec 64)).length < 2 ^ k) ∧
        (∀ v, (none : Option (BitVec 64)) = some v →
          ∃ h : ([] : List (BitVec 64)).length < ([] : List (BitVec 64)).length,
            ([] : List (BitVec 64))[([] : List (BitVec 64)).length]'h = v) := by
      refine ⟨List.prefix_refl [], by simp, by simp, fun _ h => nomatch h⟩
    have hCore0 : iprop(ghostVar (Extra := Extra) γpush (.own Qp.quarter) initVal ∗
        ghostVar γpop (.own Qp.quarter) initVal ∗
        ptsTo32 ringAddr (.own Qp.quarter) 0#32 ∗
        ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) 0#32 ∗
        sepRange (2 ^ k) (spscSlot ringAddr k [] [] none none)) ⊢
        spscRingCore ringAddr k γ [] [] none none := by
      unfold spscRingCore
      exact pure_intro_sep hPure .rfl
    refine (hCore0.trans BI.sep_emp.mpr).trans ?_
    refine (BI.sep_mono_right (BI.later_intro (P := sepList Φ (([] : List (BitVec 64)).drop 0)))).trans ?_
    exact later_spscRingInv_intro [] [] none none
  refine fupd_step
    (R := iprop(ghostVar (Extra := Extra) γpop (.own Qp.threeQuarters) initVal ∗
                ghostVar γpush (.own Qp.threeQuarters) initVal ∗
                ptsTo32 ringAddr (.own Qp.threeQuarters) 0#32 ∗
                ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) 0#32))
    (hCore.trans (inv_alloc_ns N E (spscRingInv ringAddr k γ Φ))) ?_ ?_
  · refine (BI.sep_mono hgcSplit (BI.sep_mono hgpSplit
      (BI.sep_mono hhSplit (BI.sep_mono_left htSplit)))).trans ?_
    exact entails_of_ac (by ac_rfl)
  · refine (pure_intro_sep (⟨rfl, hk1, hk16, halign, hva⟩ :
      γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
      ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT) .rfl).trans ?_
    refine (entails_of_ac (by ac_rfl :
      iprop(⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
             ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
            (inv N.mask (spscRingInv ringAddr k γ Φ) ∗
             (ghostVar (Extra := Extra) γpop (.own Qp.threeQuarters) initVal ∗
              ghostVar γpush (.own Qp.threeQuarters) initVal ∗
              ptsTo32 ringAddr (.own Qp.threeQuarters) 0#32 ∗
              ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) 0#32))) =
      iprop((⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
              ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
             inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
            (ghostVar γpush (.own Qp.threeQuarters) initVal ∗
             ptsTo32 ringAddr (.own Qp.threeQuarters) 0#32) ∗
            (ghostVar γpop (.own Qp.threeQuarters) initVal ∗
             ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) 0#32)))).trans ?_
    exact (BI.exists_intro (Ψ := fun γ' =>
      iprop(isSpscRing N ringAddr k γ' Φ ∗ spscProducer γ' [] ∗ spscConsumer γ' [])) γ).trans
      MtIris.fupd_intro

/-- FIFO prefix & bounded-occupancy corollary: whenever the producer has pushed `pushed` and
    the consumer has popped `popped`, `popped` is a prefix of `pushed` with at most `2 ^ k`
    in-flight elements. Works for arbitrary (possibly non-timeless) `Φ`. -/
public theorem spsc_fifo_prefix {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {pushed popped : List (BitVec 64)}
    (hsub : N.mask ⊆ E) :
    iprop(isSpscRing (Extra := Extra) N ringAddr k γ Φ ∗
          spscProducer γ pushed ∗ spscConsumer γ popped) ⊢
      |={E, E}=> iprop(spscProducer γ pushed ∗ spscConsumer γ popped ∗
        ⌜popped <+: pushed ∧ pushed.length - popped.length ≤ 2 ^ k⌝) := by
  unfold isSpscRing
  refine (entails_of_ac (by ac_rfl :
    iprop((⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
            ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
           inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
          spscProducer γ pushed ∗ spscConsumer γ popped) =
    iprop(⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
           ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          spscProducer γ pushed ∗ spscConsumer γ popped))).trans ?_
  refine pure_elim_sep_l fun _ => ?_
  refine (BI.sep_mono_left (inv_acc N.mask E hsub (spscRingInv ringAddr k γ Φ))).trans ?_
  refine MtIris.fupd_frame_r.trans (MtIris.fupd_elim ?_)
  refine (entails_of_ac (by ac_rfl :
    iprop((▷ spscRingInv ringAddr k γ Φ ∗
           (▷ spscRingInv ringAddr k γ Φ -∗ MtIris.fupd (E \ N.mask) E emp)) ∗
          spscProducer γ pushed ∗ spscConsumer γ popped) =
    iprop(▷ spscRingInv ringAddr k γ Φ ∗
          ((▷ spscRingInv ringAddr k γ Φ -∗ MtIris.fupd (E \ N.mask) E emp) ∗
           spscProducer γ pushed ∗ spscConsumer γ popped)))).trans ?_
  refine later_spscRingInv_elim_fupd fun pushed' popped' prodOut consOut => ?_
  unfold spscRingCore spscProducer spscConsumer
  refine (entails_of_ac (by ac_rfl :
    iprop((⌜popped' <+: pushed' ∧
            pushed'.length - popped'.length ≤ 2 ^ k ∧
            (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
            (∀ v, consOut = some v →
              ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = v)⌝ ∗
           ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
           ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
           sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut)) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          (▷ spscRingInv ringAddr k γ Φ -∗ MtIris.fupd (E \ N.mask) E emp) ∗
          (ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
           ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ∗
          (ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗
           ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length))) =
    iprop(⌜popped' <+: pushed' ∧
           pushed'.length - popped'.length ≤ 2 ^ k ∧
           (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
           (∀ v, consOut = some v →
             ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = v)⌝ ∗
          (ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
           ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64)))) ∗
          (ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64)))) ∗
          ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          (▷ spscRingInv ringAddr k γ Φ -∗ MtIris.fupd (E \ N.mask) E emp) ∗
          ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
          ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)))).trans ?_
  refine pure_elim_sep_l fun hInv => ?_
  refine persist_extract_pure
    (ghostVar_agree γ.pushed (.own Qp.quarter) (.own Qp.threeQuarters) (pushed', prodOut) (pushed, none))
    fun hEqPush => ?_
  rcases Prod.mk.inj hEqPush with ⟨hPush, hProdOut⟩
  subst pushed'; subst prodOut
  refine (entails_of_ac (by ac_rfl :
    iprop((ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
           ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64)))) ∗
          (ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64)))) ∗
          ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
          ▷ sepList Φ (pushed.drop popped'.length) ∗
          (▷ spscRingInv ringAddr k γ Φ -∗ MtIris.fupd (E \ N.mask) E emp) ∗
          ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
          ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) =
    iprop((ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64)))) ∗
          ghostVar γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
          ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
          ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
          ▷ sepList Φ (pushed.drop popped'.length) ∗
          (▷ spscRingInv ringAddr k γ Φ -∗ MtIris.fupd (E \ N.mask) E emp) ∗
          ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
          ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)))).trans ?_
  refine persist_extract_pure
    (ghostVar_agree γ.popped (.own Qp.quarter) (.own Qp.threeQuarters) (popped', consOut) (popped, none))
    fun hEqPop => ?_
  rcases Prod.mk.inj hEqPop with ⟨hPop, hConsOut⟩
  subst popped'; subst consOut
  have hClose : iprop(ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
      ghostVar γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
      ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
      ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
      sepRange (2 ^ k) (spscSlot ringAddr k pushed popped none none) ∗
      ▷ sepList Φ (pushed.drop popped.length)) ⊢
      iprop(▷ spscRingInv ringAddr k γ Φ) := by
    refine (pure_intro_sep hInv .rfl).trans ?_
    refine (entails_of_ac (by unfold spscRingCore; ac_rfl :
      iprop(⌜popped <+: pushed ∧
             pushed.length - popped.length ≤ 2 ^ k ∧
             ((none : Option (BitVec 64)).isSome → pushed.length - popped.length < 2 ^ k) ∧
             (∀ v, (none : Option (BitVec 64)) = some v →
               ∃ h : popped.length < pushed.length, pushed[popped.length]'h = v)⌝ ∗
            ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped none none) ∗
            ▷ sepList Φ (pushed.drop popped.length)) =
      iprop(spscRingCore ringAddr k γ pushed popped none none ∗
            ▷ sepList Φ (pushed.drop popped.length)))).trans ?_
    exact later_spscRingInv_intro pushed popped none none
  refine (entails_of_ac (by ac_rfl :
    iprop((ghostVar (Extra := Extra) γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64)))) ∗
          ghostVar γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
          ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
          ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed popped none none) ∗
          ▷ sepList Φ (pushed.drop popped.length) ∗
          (▷ spscRingInv ringAddr k γ Φ -∗ MtIris.fupd (E \ N.mask) E emp) ∗
          ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
          ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) =
    iprop(((▷ spscRingInv ringAddr k γ Φ -∗ MtIris.fupd (E \ N.mask) E emp) ∗
           (ghostVar γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped none none) ∗
            ▷ sepList Φ (pushed.drop popped.length))) ∗
          ((ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
            ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ∗
           (ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗
            ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)))))).trans ?_
  refine (BI.sep_mono_left ((BI.sep_mono_right hClose).trans (BI.wand_elim .rfl))).trans ?_
  refine MtIris.fupd_frame_r.trans (MtIris.fupd_mono ?_)
  refine BI.emp_sep.mp.trans ?_
  refine (pure_intro_sep (⟨hInv.1, hInv.2.1⟩ :
    popped <+: pushed ∧ pushed.length - popped.length ≤ 2 ^ k) .rfl).trans ?_
  exact entails_of_ac (by ac_rfl)

end GhostAndInv

/-! ## Section 5: Verified Lock-Free Operations -/

section Operations

private theorem preservesCalleeRegs_writeReg64_caller {rb : MachineRegs} {r : Reg} {v : BitVec 64}
    (hr : r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6 ∨ r = .x7) :
    PreservesCalleeRegs rb (rb.writeReg64 r v) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [PreservesCalleeRegs, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem zeroExtend64_eq_zero_iff (v : BitVec 32) :
    v.zeroExtend 64 = 0#64 ↔ v = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
    have hlt : v.toNat < 2 ^ 64 := Nat.lt_trans v.isLt (by omega)
    rw [Nat.mod_eq_of_lt hlt] at h1
    simpa using h1
  · intro h; subst h; decide

private theorem dup_pers {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} [Persistent P] :
    P ⊢ iprop(P ∗ P) :=
  BI.persistent_sep_dup.mp

private theorem lc_elim_later_entails {Extra : Nat → Iris.GFunctor}
    (E : CoPset) (P : MtIPropFor Extra) :
    iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) ⊢ |={E, E}=> P :=
  (BI.emp_sep.mpr.trans (BI.sep_mono_left (Iris.lc_fupd_elim_later (E := E) (P := P)))).trans <|
    BI.sep_assoc.mpr.trans <| (BI.sep_mono_left (BI.wand_elim .rfl)).trans (BI.wand_elim .rfl)

private theorem loeb_intro {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra}
    (h : iprop(▷ P) ⊢ P) : (iprop(emp) : MtIPropFor Extra) ⊢ P :=
  (BI.imp_intro (BI.and_elim_r.trans h)).trans BI.loeb

private theorem writeReg_W32_zeroExtend64 (rb : MachineRegs) (r : Reg) (v : BitVec 32) :
    rb.writeReg .W32 r (v.zeroExtend 64) = rb.writeReg64 r (v.zeroExtend 64) := by
  simp only [MachineRegs.writeReg]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  have h1 : v.toNat < 2 ^ 64 := Nat.lt_trans v.isLt (by omega)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt h1]

private theorem evalPureWord_add_x1_x0_4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91001001#32 rb =
      some (pc + 4#64, rb.writeReg64 .x1 (rb.readReg64 .x0 + 4#64)) := by
  have hdec : Arm64.decode 0x91001001#32 = some (.addSubImm .W64 .ADD .x1 .x0 4#12 false) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.writeReg]
  rfl

private theorem evalPureWord_add_x7_x0_4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91001007#32 rb =
      some (pc + 4#64, rb.writeReg64 .x7 (rb.readReg64 .x0 + 4#64)) := by
  have hdec : Arm64.decode 0x91001007#32 = some (.addSubImm .W64 .ADD .x7 .x0 4#12 false) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.writeReg]
  rfl

private theorem evalPureWord_add_x6_x0_8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91002006#32 rb =
      some (pc + 4#64, rb.writeReg64 .x6 (rb.readReg64 .x0 + 8#64)) := by
  have hdec : Arm64.decode 0x91002006#32 = some (.addSubImm .W64 .ADD .x6 .x0 8#12 false) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.writeReg]
  rfl

private theorem evalPureWord_sub_w4_w2_w3 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x4b030044#32 rb =
      some (pc + 4#64,
        rb.writeReg64 .x4 (((rb.readReg64 .x2).truncate 32 - (rb.readReg64 .x3).truncate 32).zeroExtend 64)) := by
  have hdec : Arm64.decode 0x4b030044#32 = some (.addSubShift .W32 .SUB .x4 .x2 .x3 .LSL 0) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, evalAddSubShiftPure, evalAddSubNoCarry,
    applyOptPState, shiftVal, shift32, MachineRegs.readReg, MachineRegs.writeReg,
    MachineRegs.readReg32, MachineRegs.writeReg32]
  apply congrArg (fun v => some (pc + 4#64, rb.writeReg64 .x4 v))
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_sub, BitVec.toNat_setWidth]

private theorem evalPureWord_sub_w4_w3_w2 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x4b020064#32 rb =
      some (pc + 4#64,
        rb.writeReg64 .x4 (((rb.readReg64 .x3).truncate 32 - (rb.readReg64 .x2).truncate 32).zeroExtend 64)) := by
  have hdec : Arm64.decode 0x4b020064#32 = some (.addSubShift .W32 .SUB .x4 .x3 .x2 .LSL 0) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, evalAddSubShiftPure, evalAddSubNoCarry,
    applyOptPState, shiftVal, shift32, MachineRegs.readReg, MachineRegs.writeReg,
    MachineRegs.readReg32, MachineRegs.writeReg32]
  apply congrArg (fun v => some (pc + 4#64, rb.writeReg64 .x4 v))
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_sub, BitVec.toNat_setWidth]

private theorem evalPureWord_add_x6_x6_x5_lsl3 (pc : BitVec 64) (rb : MachineRegs)
    (idx : Nat) (hidx : idx < 2 ^ 16) (hx5 : rb.readReg64 .x5 = BitVec.ofNat 64 idx) :
    evalPureWord? pc 0x8b050cc6#32 rb =
      some (pc + 4#64, rb.writeReg64 .x6 (rb.readReg64 .x6 + BitVec.ofNat 64 (8 * idx))) := by
  have hdec : Arm64.decode 0x8b050cc6#32 = some (.addSubShift .W64 .ADD .x6 .x6 .x5 .LSL 3) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, evalAddSubShiftPure, evalAddSubNoCarry,
    applyOptPState, shiftVal, shift64, MachineRegs.readReg, MachineRegs.writeReg]
  rw [hx5]
  have hsh : (BitVec.ofNat 64 idx) <<< 3 = BitVec.ofNat 64 (8 * idx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h1 : idx < 2 ^ 64 := by omega
    have h2 : 8 * idx < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    have : idx * 2 ^ 3 = 8 * idx := by omega
    rw [this, Nat.mod_eq_of_lt h2]
  simp only [hsh, ↓reduceIte]

private theorem evalPureWord_add_w2_w2_1 (pc : BitVec 64) (rb : MachineRegs) (n : Nat)
    (hx2 : rb.readReg64 .x2 = (BitVec.ofNat 32 n).zeroExtend 64) :
    evalPureWord? pc 0x11000442#32 rb =
      some (pc + 4#64, rb.writeReg64 .x2 ((BitVec.ofNat 32 (n + 1)).zeroExtend 64)) := by
  have hdec : Arm64.decode 0x11000442#32 = some (.addSubImm .W32 .ADD .x2 .x2 1#12 false) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.writeReg,
    MachineRegs.readReg32, MachineRegs.writeReg32]
  rw [hx2]
  apply congrArg (fun v => some (pc + 4#64, rb.writeReg64 .x2 v))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have h1 : n % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt n (by omega)) (by omega)
  have h2 : (n + 1) % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt (n + 1) (by omega)) (by omega)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have h3 : (n % 2 ^ 32 + 1) % 2 ^ 32 = (n + 1) % 2 ^ 32 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod, Nat.mod_eq_of_lt h1, Nat.mod_mod]
  have h1' : (1 : Nat) % 4096 % 2 ^ 64 % 2 ^ 32 = 1 := by decide
  rw [h1', h3, Nat.mod_eq_of_lt h2, Nat.mod_mod, Nat.mod_eq_of_lt h2]

private theorem evalPureWord_cbnz_w4_fwd (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x35000124#32 rb =
      some (if (rb.readReg64 .x4).truncate 32 != 0#32 then pc + 0x24#64 else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x35000124#32 = some (.cbz .W32 true .x4 0x24#64) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32]
  have hz := zeroExtend64_eq_zero_iff ((rb.readReg64 .x4).truncate 32)
  by_cases h : (rb.readReg64 .x4).truncate 32 = 0#32
  · simp [h]
  · have h64 : ((rb.readReg64 .x4).truncate 32).zeroExtend 64 ≠ 0#64 := fun h' => h (hz.mp h')
    simp [h, h64]

private theorem evalPureWord_cbnz_w4_back (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x35ffffa4#32 rb =
      some (if (rb.readReg64 .x4).truncate 32 != 0#32 then pc + (-0xc#64) else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x35ffffa4#32 = some (.cbz .W32 true .x4 (-0xc#64)) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32]
  have hz := zeroExtend64_eq_zero_iff ((rb.readReg64 .x4).truncate 32)
  by_cases h : (rb.readReg64 .x4).truncate 32 = 0#32
  · simp [h]
  · have h64 : ((rb.readReg64 .x4).truncate 32).zeroExtend 64 ≠ 0#64 := fun h' => h (hz.mp h')
    simp [h, h64]

private theorem evalPureWord_cbz_w4_fwd (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x34000144#32 rb =
      some (if (rb.readReg64 .x4).truncate 32 == 0#32 then pc + 0x28#64 else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x34000144#32 = some (.cbz .W32 false .x4 0x28#64) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32]
  have hz := zeroExtend64_eq_zero_iff ((rb.readReg64 .x4).truncate 32)
  by_cases h : (rb.readReg64 .x4).truncate 32 = 0#32
  · simp [h]
  · have h64 : ((rb.readReg64 .x4).truncate 32).zeroExtend 64 ≠ 0#64 := fun h' => h (hz.mp h')
    simp [h, h64]

private theorem evalPureWord_cbz_w4_back (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x34ffffc4#32 rb =
      some (if (rb.readReg64 .x4).truncate 32 == 0#32 then pc + (-0x8#64) else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x34ffffc4#32 = some (.cbz .W32 false .x4 (-0x8#64)) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32]
  have hz := zeroExtend64_eq_zero_iff ((rb.readReg64 .x4).truncate 32)
  by_cases h : (rb.readReg64 .x4).truncate 32 = 0#32
  · simp [h]
  · have h64 : ((rb.readReg64 .x4).truncate 32).zeroExtend 64 ≠ 0#64 := fun h' => h (hz.mp h')
    simp [h, h64]

private theorem evalPureWord_movz_x0_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800020#32 rb = some (pc + 4#64, rb.writeReg64 .x0 1#64) := by
  have hdec : Arm64.decode 0xd2800020#32 = some (.moveWide .W64 .MOVZ .x0 1#16 0) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, MachineRegs.writeReg]
  rfl

private theorem evalPureWord_movz_x0_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800000#32 rb = some (pc + 4#64, rb.writeReg64 .x0 0#64) := by
  have hdec : Arm64.decode 0xd2800000#32 = some (.moveWide .W64 .MOVZ .x0 0#16 0) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  dsimp only [isPureRegInstr, evalPureInstr?, MachineRegs.writeReg]
  rfl

private theorem evalPureWord_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.readReg64 .x30, rb) := by
  have hdec : Arm64.decode 0xd65f03c0#32 = some (.ret .x30) := by
    decide +kernel
  unfold evalPureWord?; rw [hdec]
  rfl

private theorem truncate32_zeroExtend64 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  have h1 : v.toNat < 2 ^ 64 := Nat.lt_trans v.isLt (by omega)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt v.isLt]

private theorem mod4_of_mod8 {a : BitVec 64} (h : a.toNat % 8 = 0) : a.toNat % 4 = 0 := by omega

private theorem mod4_add4_of_mod8 {a : BitVec 64} (h : a.toNat % 8 = 0) :
    (a + 4#64).toNat % 4 = 0 :=
  mod4_add (mod4_of_mod8 h) (by decide)

private theorem readReg64_x0 (rb : MachineRegs) : rb.readReg64 .x0 = rb.x0 := rfl
private theorem readReg64_x1 (rb : MachineRegs) : rb.readReg64 .x1 = rb.x1 := rfl
private theorem readReg64_x30 (rb : MachineRegs) : rb.readReg64 .x30 = rb.x30 := rfl

/-! ### Machine-Code Ring Initializer (`spscRing_new`) -/

/-- Verified AArch64 ring-header initialization (`spscRingNewWords`): zeroes `head` and `tail`
    with `STLR WZR`, allocates the Iris SPSC ring invariant and exclusive producer/consumer
    handles, and returns to `rb.x30` in either `WpMode` (`.tot` or `.div`). -/
public theorem spscRing_new {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr newPc : BitVec 64} {k : Nat}
    {oldHead oldTail : BitVec 32} {Φ : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : newPc.toNat % 4 = 0) (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (hring : ringAddr.toNat % 8 = 0) (hva : ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = ringAddr) :
    iprop(codeWords newPc spscRingNewWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 ringAddr (.own 1) oldHead ∗
          ptsTo32 (ringAddr + 4#64) (.own 1) oldTail ∗
          spscFreeSlots ringAddr (2 ^ k) ∗
          (∀ (γ : SpscHandle) (rb' : MachineRegs),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            isSpscRing N ringAddr k γ Φ -∗
            spscProducer γ [] -∗
            spscConsumer γ [] -∗
            regsOwnAt tid rb' -∗
            exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E newPc := by
  have hcw0 : codeWords (Extra := Extra) newPc spscRingNewWords ⊢ codeWord newPc 0x889ffc1f#32 := by
    simpa using codeWords_lookup (Extra := Extra) (pc := newPc) (ws := spscRingNewWords)
      (addr := newPc) 0 rfl (by simp)
  have hcw1 : codeWords (Extra := Extra) newPc spscRingNewWords ⊢
      codeWord (newPc + 4#64) 0x91001001#32 :=
    codeWords_lookup (Extra := Extra) (pc := newPc) (ws := spscRingNewWords)
      (addr := newPc + 4#64) 1 rfl rfl
  have hcw2 : codeWords (Extra := Extra) newPc spscRingNewWords ⊢
      codeWord (newPc + 8#64) 0x889ffc3f#32 :=
    codeWords_lookup (Extra := Extra) (pc := newPc) (ws := spscRingNewWords)
      (addr := newPc + 8#64) 2 rfl rfl
  have hcw3 : codeWords (Extra := Extra) newPc spscRingNewWords ⊢
      codeWord (newPc + 12#64) 0xd65f03c0#32 :=
    codeWords_lookup (Extra := Extra) (pc := newPc) (ws := spscRingNewWords)
      (addr := newPc + 12#64) 3 rfl rfl
  have hdecStlr0 : Arm64.decode 0x889ffc1f#32 = some (.ldarStlr .W32 false .x0 .xzr) := by
    decide +kernel
  have hdecStlr1 : Arm64.decode 0x889ffc3f#32 = some (.ldarStlr .W32 false .x1 .xzr) := by
    decide +kernel
  let K : MtIPropFor Extra := iprop(∀ (γ : SpscHandle) (rb' : MachineRegs),
    ⌜PreservesCalleeRegs rb rb'⌝ -∗ isSpscRing N ringAddr k γ Φ -∗
    spscProducer γ [] -∗ spscConsumer γ [] -∗ regsOwnAt tid rb' -∗
    exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords newPc spscRingNewWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 ringAddr (.own 1) oldHead ∗
          ptsTo32 (ringAddr + 4#64) (.own 1) oldTail ∗
          spscFreeSlots ringAddr (2 ^ k) ∗ K) ⊢
      wpModeStop m prog stop tid E newPc
  have hst0 := wpOneStep_stlr32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E) (pc := newPc) (ea := ringAddr)
    (word := 0x889ffc1f#32) (old := oldHead) (rn := .x0) (rt := .xzr) (rb := rb) (r := r)
    halign hdecStlr0 (by decide) hx0 (mod4_of_mod8 hring)
  have hxzr0 : (rb.readReg64 .xzr).truncate 32 = 0#32 := rfl
  rw [hxzr0] at hst0
  refine wpModeStop_step_run
    (R := iprop(codeWords newPc spscRingNewWords ∗ erasedTrace ∗
                ptsTo32 (ringAddr + 4#64) (.own 1) oldTail ∗
                spscFreeSlots ringAddr (2 ^ k) ∗ K)) hst0 ?_ ?_
  · refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw0))
      (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  let rb1 := rb.writeReg64 .x1 (ringAddr + 4#64)
  have hpres1 : PreservesCalleeRegs rb rb1 := preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl))
  have hadd1 : evalPureWord? (newPc + 4#64) 0x91001001#32 rb = some (newPc + 8#64, rb1) := by
    rw [evalPureWord_add_x1_x0_4, readReg64_x0, hx0]
    simp [rb1, BitVec.add_assoc]
  have hst1 := wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E) (pc := newPc + 4#64) (pc' := newPc + 8#64)
    (word := 0x91001001#32) (rb := rb) (rb' := rb1) (mod4_add halign (by decide)) hadd1
  refine wpModeStop_step_run
    (R := iprop(codeWords newPc spscRingNewWords ∗ erasedTrace ∗ exclMonAt tid none ∗
                ptsTo32 ringAddr (.own 1) 0#32 ∗
                ptsTo32 (ringAddr + 4#64) (.own 1) oldTail ∗
                spscFreeSlots ringAddr (2 ^ k) ∗ K)) hst1 ?_ ?_
  · refine (entails_of_ac (by ac_rfl :
      iprop((regsOwnAt tid rb ∗ ptsTo32 ringAddr (.own 1) 0#32 ∗ exclMonAt tid none) ∗
            codeWords newPc spscRingNewWords ∗ erasedTrace ∗
            ptsTo32 (ringAddr + 4#64) (.own 1) oldTail ∗
            spscFreeSlots ringAddr (2 ^ k) ∗ K) =
      iprop(codeWords newPc spscRingNewWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid none ∗
            ptsTo32 ringAddr (.own 1) 0#32 ∗
            ptsTo32 (ringAddr + 4#64) (.own 1) oldTail ∗
            spscFreeSlots ringAddr (2 ^ k) ∗ K))).trans ?_
    refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw1))
      (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  have hst2 := wpOneStep_stlr32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E) (pc := newPc + 8#64)
    (ea := ringAddr + 4#64) (word := 0x889ffc3f#32) (old := oldTail) (rn := .x1) (rt := .xzr)
    (rb := rb1) (r := none) (mod4_add halign (by decide)) hdecStlr1 (by decide)
    (by simp [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr]) (mod4_add4_of_mod8 hring)
  have hxzr1 : (rb1.readReg64 .xzr).truncate 32 = 0#32 := rfl
  rw [hxzr1] at hst2
  refine wpModeStop_step_run
    (R := iprop(codeWords newPc spscRingNewWords ∗ erasedTrace ∗
                ptsTo32 ringAddr (.own 1) 0#32 ∗
                spscFreeSlots ringAddr (2 ^ k) ∗ K)) hst2 ?_ ?_
  · refine (entails_of_ac (by ac_rfl :
      iprop(regsOwnAt tid rb1 ∗
            codeWords newPc spscRingNewWords ∗ erasedTrace ∗ exclMonAt tid none ∗
            ptsTo32 ringAddr (.own 1) 0#32 ∗
            ptsTo32 (ringAddr + 4#64) (.own 1) oldTail ∗
            spscFreeSlots ringAddr (2 ^ k) ∗ K) =
      iprop(codeWords newPc spscRingNewWords ∗ erasedTrace ∗
            regsOwnAt tid rb1 ∗ exclMonAt tid none ∗
            ptsTo32 ringAddr (.own 1) 0#32 ∗
            ptsTo32 (ringAddr + 4#64) (.own 1) oldTail ∗
            spscFreeSlots ringAddr (2 ^ k) ∗ K))).trans ?_
    refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw2))
      (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  refine wpModeStop_congr_pc (pc2 := newPc + 12#64) (by simp [BitVec.add_assoc]) ?_
  refine wpModeStop_fupd_step
    (R := iprop(regsOwnAt tid rb1 ∗ exclMonAt tid none ∗
                codeWords newPc spscRingNewWords ∗ erasedTrace ∗ K))
    (spscRing_alloc N E Φ hk1 hk16 hring hva) (entails_of_ac (by ac_rfl)) ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun γ => ?_)
  have hretEval : evalPureWord? (newPc + 12#64) 0xd65f03c0#32 rb1 = some (rb.x30, rb1) := by
    rw [evalPureWord_ret, readReg64_x30, hpres1.x30_eq]
  have hst3 := wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E) (pc := newPc + 12#64) (pc' := rb.x30)
    (word := 0xd65f03c0#32) (rb := rb1) (rb' := rb1) (mod4_add halign (by decide)) hretEval
  refine wpModeStop_step_run
    (R := iprop(codeWords newPc spscRingNewWords ∗ exclMonAt tid none ∗
                isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ [] ∗ K)) hst3 ?_ ?_
  · refine (entails_of_ac (by ac_rfl :
      iprop((isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ []) ∗
            regsOwnAt tid rb1 ∗ exclMonAt tid none ∗
            codeWords newPc spscRingNewWords ∗ erasedTrace ∗ K) =
      iprop(codeWords newPc spscRingNewWords ∗ erasedTrace ∗
            regsOwnAt tid rb1 ∗ exclMonAt tid none ∗
            isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ [] ∗ K))).trans ?_
    refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw3)) .rfl).trans ?_
    exact entails_of_ac (by ac_rfl)
  refine (entails_of_ac (by ac_rfl :
    iprop(regsOwnAt tid rb1 ∗
          codeWords newPc spscRingNewWords ∗ exclMonAt tid none ∗
          isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ [] ∗ K) =
    iprop((K ∗ isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ [] ∗
           regsOwnAt tid rb1 ∗ exclMonAt tid none) ∗
          codeWords newPc spscRingNewWords))).trans ?_
  refine BI.sep_elim_left.trans ?_
  refine (BI.sep_mono_left ((BI.forall_elim γ).trans (BI.forall_elim rb1))).trans ?_
  refine (pure_intro_sep hpres1 .rfl).trans ?_
  refine (entails_of_ac (by ac_rfl :
    iprop(⌜PreservesCalleeRegs rb rb1⌝ ∗
          ((⌜PreservesCalleeRegs rb rb1⌝ -∗ isSpscRing N ringAddr k γ Φ -∗
            spscProducer γ [] -∗ spscConsumer γ [] -∗ regsOwnAt tid rb1 -∗
            exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30) ∗
           isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ [] ∗
           regsOwnAt tid rb1 ∗ exclMonAt tid none)) =
    iprop(((⌜PreservesCalleeRegs rb rb1⌝ -∗ isSpscRing N ringAddr k γ Φ -∗
            spscProducer γ [] -∗ spscConsumer γ [] -∗ regsOwnAt tid rb1 -∗
            exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30) ∗
           ⌜PreservesCalleeRegs rb rb1⌝) ∗
          isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ [] ∗
          regsOwnAt tid rb1 ∗ exclMonAt tid none))).trans ?_
  refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  exact BI.wand_elim .rfl

/-! ### Atomic Invariant Step Helpers (`LDAR` Checkout & `STLR` Checkin) -/

/-- Atomic `LDAR W3, [X7]` (`tail`) inside the SPSC invariant: checks out exclusive slot
    `pushed.length % 2^k` if `pushed.length - tail < 2^k`, or leaves producer idle if full. -/
private theorem spsc_step_prod_ldar_tail {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc ringAddr : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {pushed : List (BitVec 64)} {rb : MachineRegs} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hring : ringAddr.toNat % 8 = 0)
    (hx7 : rb.readReg64 .x7 = ringAddr + 4#64)
    (hfree : ∀ tail : Nat, tail ≤ pushed.length → pushed.length - tail < 2 ^ k →
      iprop(erasedTrace ∗
            regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 tail).zeroExtend 64)) ∗
            spscProdMid γ pushed ∗
            (∃ old : BitVec 64,
              ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 4#64))
    (hfull : ∀ tail : Nat, tail ≤ pushed.length → pushed.length - tail = 2 ^ k →
      iprop(erasedTrace ∗
            regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 tail).zeroExtend 64)) ∗
            spscProducer γ pushed ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          codeWord pc 0x88dffce3#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          spscProducer γ pushed ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  have hdecLdar : Arm64.decode 0x88dffce3#32 = some (.ldarStlr .W32 true .x7 .x3) := by
    decide +kernel
  refine wpModeStop_step_inv hsub .rfl ?_
  refine later_spscRingInv_elim_wp fun pushed' popped' prodOut consOut => ?_
  unfold spscRingCore spscProducer
  refine (entails_of_ac (by ac_rfl :
    iprop((⌜popped' <+: pushed' ∧
            pushed'.length - popped'.length ≤ 2 ^ k ∧
            (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
            (∀ v, consOut = some v →
              ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = v)⌝ ∗
           ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
           ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
           sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut)) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          codeWord pc 0x88dffce3#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
           ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ∗ R) =
    iprop(⌜popped' <+: pushed' ∧
           pushed'.length - popped'.length ≤ 2 ^ k ∧
           (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
           (∀ v, consOut = some v →
             ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = v)⌝ ∗
          (ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
           ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64)))) ∗
          ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
          ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          codeWord pc 0x88dffce3#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗ R))).trans ?_
  refine pure_elim_sep_l fun ⟨hPref, hCap, _, hCons⟩ => ?_
  refine persist_extract_pure
    (ghostVar_agree γ.pushed (.own Qp.quarter) (.own Qp.threeQuarters) (pushed', prodOut) (pushed, none))
    fun hEqPush => ?_
  rcases Prod.mk.inj hEqPush with ⟨hPush, hProdOut⟩
  subst pushed'; subst prodOut
  have hle : popped'.length ≤ pushed.length := hPref.length_le
  have hldar := wpOneStep_ldar32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E \ N.mask) (pc := pc)
    (ea := ringAddr + 4#64) (word := 0x88dffce3#32) (v := BitVec.ofNat 32 popped'.length)
    (rn := .x7) (rt := .x3) (dq := .own Qp.quarter) (rb := rb)
    halign hdecLdar (by decide) hx7 (mod4_add4_of_mod8 hring)
  rw [writeReg_W32_zeroExtend64] at hldar
  refine wpOneStepModeStop_mode_run_of_tot hldar
    (R := iprop((ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
                 ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64)))) ∗
                ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
                ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
                sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
                ▷ sepList Φ (pushed.drop popped'.length) ∗
                erasedTrace ∗
                ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗ R))
    ((entails_of_ac (by ac_rfl :
      iprop((ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
             ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64)))) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
            ▷ sepList Φ (pushed.drop popped'.length) ∗
            codeWord pc 0x88dffce3#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗ R) =
      iprop(erasedTrace ∗
            (ghostVar γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
             ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64)))) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
            ▷ sepList Φ (pushed.drop popped'.length) ∗
            codeWord pc 0x88dffce3#32 ∗ regsOwnAt tid rb ∗
            ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗ R))).trans
      ((BI.sep_mono_left dup_pers).trans (entails_of_ac (by ac_rfl)))) ?_
  rw [threadContOf_runnable]
  by_cases hlt : pushed.length - popped'.length < 2 ^ k
  · -- Non-full: check out slot `pushed.length % 2^k` and update `prodOut := some 0#64`.
    have hupd := ghostVar_update_2 (Extra := Extra) γ.pushed dfrac_quarter_op_threeQuarters
      (pushed, (none : Option (BitVec 64))) (pushed, none) (pushed, some 0#64)
    refine fupd_bupd_step
      (R := iprop(erasedTrace ∗
                  regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 popped'.length).zeroExtend 64)) ∗
                  ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
                  ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
                  ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
                  sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
                  ▷ sepList Φ (pushed.drop popped'.length) ∗
                  ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗ R))
      hupd (entails_of_ac (by ac_rfl)) ?_
    have hchk := spscSlots_prod_checkout (Extra := Extra) (ringAddr := ringAddr) (k := k)
      (pushed := pushed) (popped := popped') (consOut := consOut) hle hlt
    have hCore' : iprop(ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, some 0#64) ∗
        ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
        ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
        ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
        sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut) ∗
        ▷ sepList Φ (pushed.drop popped'.length)) ⊢
        iprop(▷ spscRingInv ringAddr k γ Φ) := by
      refine (pure_intro_sep (⟨hPref, hCap, fun _ => hlt, hCons⟩ :
        popped' <+: pushed ∧ pushed.length - popped'.length ≤ 2 ^ k ∧
        ((some 0#64).isSome → pushed.length - popped'.length < 2 ^ k) ∧
        (∀ v, consOut = some v →
          ∃ h : popped'.length < pushed.length, pushed[popped'.length]'h = v)) .rfl).trans ?_
      refine (entails_of_ac (by unfold spscRingCore; ac_rfl :
        iprop(⌜_⌝ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ▷ sepList Φ (pushed.drop popped'.length)) =
        iprop(spscRingCore ringAddr k γ pushed popped' (some 0#64) consOut ∗
              ▷ sepList Φ (pushed.drop popped'.length)))).trans ?_
      exact later_spscRingInv_intro pushed popped' (some 0#64) consOut
    refine (entails_of_ac (by ac_rfl :
      iprop((ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, some 0#64) ∗
             ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, some 0#64)) ∗
            erasedTrace ∗
            regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 popped'.length).zeroExtend 64)) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
            ▷ sepList Φ (pushed.drop popped'.length) ∗
            ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗ R) =
      iprop(sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
            ghostVar γ.pushed (.own Qp.quarter) (pushed, some 0#64) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
            ▷ sepList Φ (pushed.drop popped'.length) ∗
            erasedTrace ∗
            regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 popped'.length).zeroExtend 64)) ∗
            (ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, some 0#64) ∗
             ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ∗ R))).trans ?_
    refine (BI.sep_mono_left hchk).trans ?_
    refine (entails_of_ac (by unfold spscProdMid; ac_rfl :
      iprop(((∃ old : BitVec 64,
                ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
             sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut)) ∗
            ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, some 0#64) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
            ▷ sepList Φ (pushed.drop popped'.length) ∗
            erasedTrace ∗
            regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 popped'.length).zeroExtend 64)) ∗
            (ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, some 0#64) ∗
             ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ∗ R) =
      iprop((ghostVar γ.pushed (.own Qp.quarter) (pushed, some 0#64) ∗
             ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
             ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
             ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
             sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut) ∗
             ▷ sepList Φ (pushed.drop popped'.length)) ∗
            (erasedTrace ∗
             regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 popped'.length).zeroExtend 64)) ∗
             spscProdMid γ pushed ∗
             (∃ old : BitVec 64,
               ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗ R)))).trans ?_
    exact (BI.sep_mono hCore' (hfree popped'.length hle hlt)).trans MtIris.fupd_intro
  · -- Full: close invariant unchanged and leave producer idle.
    have heqFull : pushed.length - popped'.length = 2 ^ k := by omega
    have hCore' : iprop(ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
        ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
        ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
        ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
        sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
        ▷ sepList Φ (pushed.drop popped'.length)) ⊢
        iprop(▷ spscRingInv ringAddr k γ Φ) := by
      refine (pure_intro_sep (⟨hPref, hCap, by simp, hCons⟩ :
        popped' <+: pushed ∧ pushed.length - popped'.length ≤ 2 ^ k ∧
        ((none : Option (BitVec 64)).isSome → pushed.length - popped'.length < 2 ^ k) ∧
        (∀ v, consOut = some v →
          ∃ h : popped'.length < pushed.length, pushed[popped'.length]'h = v)) .rfl).trans ?_
      refine (entails_of_ac (by unfold spscRingCore; ac_rfl :
        iprop(⌜_⌝ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ▷ sepList Φ (pushed.drop popped'.length)) =
        iprop(spscRingCore ringAddr k γ pushed popped' none consOut ∗
              ▷ sepList Φ (pushed.drop popped'.length)))).trans ?_
      exact later_spscRingInv_intro pushed popped' none consOut
    refine (entails_of_ac (by unfold spscProducer; ac_rfl :
      iprop((regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 popped'.length).zeroExtend 64)) ∗
             ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length)) ∗
            (ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
             ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64)))) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
            ▷ sepList Φ (pushed.drop popped'.length) ∗
            erasedTrace ∗
            ptsTo32 γ.ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗ R) =
      iprop((ghostVar γ.pushed (.own Qp.quarter) (pushed, (none : Option (BitVec 64))) ∗
             ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
             ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
             ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
             sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' none consOut) ∗
             ▷ sepList Φ (pushed.drop popped'.length)) ∗
            (erasedTrace ∗
             regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 popped'.length).zeroExtend 64)) ∗
             spscProducer γ pushed ∗ R)))).trans ?_
    exact (BI.sep_mono hCore' (hfull popped'.length hle heqFull)).trans MtIris.fupd_intro

/-- Atomic `STLR W2, [X0]` (`head := head + 1`) inside the SPSC invariant: checks in the written
    64-bit slot and transfers `Φ val` into the invariant (works for any `WpMode` and non-timeless `Φ`). -/
private theorem spsc_step_prod_stlr_head {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc ringAddr val : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {pushed : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hring : ringAddr.toNat % 8 = 0)
    (hγaddr : γ.ringAddr = ringAddr)
    (hx0 : rb.readReg64 .x0 = ringAddr)
    (hx2 : rb.readReg64 .x2 = (BitVec.ofNat 32 (pushed.length + 1)).zeroExtend 64)
    (hcont : iprop(erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
                   spscProducer γ (pushed ++ [val]) ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          codeWord pc 0x889ffc02#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProdMid γ pushed ∗
          ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗
          Φ val ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  have hdecStlr : Arm64.decode 0x889ffc02#32 = some (.ldarStlr .W32 false .x0 .x2) := by
    decide +kernel
  refine wpModeStop_step_inv hsub .rfl ?_
  refine later_spscRingInv_elim_wp fun pushed' popped' prodOut consOut => ?_
  unfold spscRingCore spscProdMid
  rw [hγaddr]
  refine (entails_of_ac (by ac_rfl :
    iprop((⌜popped' <+: pushed' ∧
            pushed'.length - popped'.length ≤ 2 ^ k ∧
            (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
            (∀ v, consOut = some v →
              ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = v)⌝ ∗
           ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
           ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
           sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut)) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          codeWord pc 0x889ffc02#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, some 0#64) ∗
           ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ∗
          ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗ Φ val ∗ R) =
    iprop(⌜popped' <+: pushed' ∧
           pushed'.length - popped'.length ≤ 2 ^ k ∧
           (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
           (∀ v, consOut = some v →
             ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = v)⌝ ∗
          (ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
           ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, some 0#64)) ∗
          ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
          ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          codeWord pc 0x889ffc02#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
          ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗ Φ val ∗ R))).trans ?_
  refine pure_elim_sep_l fun ⟨hPref, _, hProd, hCons⟩ => ?_
  refine persist_extract_pure
    (ghostVar_agree γ.pushed (.own Qp.quarter) (.own Qp.threeQuarters) (pushed', prodOut) (pushed, some 0#64))
    fun hEqPush => ?_
  rcases Prod.mk.inj hEqPush with ⟨hPush, hProdOut⟩
  subst pushed'; subst prodOut
  have hle : popped'.length ≤ pushed.length := hPref.length_le
  have hlt : pushed.length - popped'.length < 2 ^ k := hProd (by simp)
  have hcomb : iprop(ptsTo32 (Extra := Extra) ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
      ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ⊢
      ptsTo32 ringAddr (.own 1) (BitVec.ofNat 32 pushed.length) := by
    rw [← dfrac_quarter_op_threeQuarters]; exact ptsTo32_combine _ _ _ _
  have hstlr := wpOneStep_stlr32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E \ N.mask) (pc := pc) (ea := ringAddr)
    (word := 0x889ffc02#32) (old := BitVec.ofNat 32 pushed.length)
    (rn := .x0) (rt := .x2) (rb := rb) (r := r)
    halign hdecStlr (by decide) hx0 (mod4_of_mod8 hring)
  have hvalEq : (rb.readReg64 .x2).truncate 32 = BitVec.ofNat 32 (pushed ++ [val]).length := by
    rw [hx2, truncate32_zeroExtend64]; simp
  rw [hvalEq] at hstlr
  refine wpOneStepModeStop_mode_run_of_tot hstlr
    (R := iprop((ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, some 0#64) ∗
                 ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, some 0#64)) ∗
                ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
                ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
                sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut) ∗
                ▷ sepList Φ (pushed.drop popped'.length) ∗
                erasedTrace ∗
                ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗ Φ val ∗ R)) ?_ ?_
  · refine (entails_of_ac (by ac_rfl :
      iprop((ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed, some 0#64) ∗
             ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, some 0#64)) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut) ∗
            ▷ sepList Φ (pushed.drop popped'.length) ∗
            codeWord pc 0x889ffc02#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
            ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗ Φ val ∗ R) =
      iprop((ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed.length) ∗
             ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ∗
            erasedTrace ∗
            codeWord pc 0x889ffc02#32 ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            (ghostVar γ.pushed (.own Qp.quarter) (pushed, some 0#64) ∗
             ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, some 0#64)) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut) ∗
            ▷ sepList Φ (pushed.drop popped'.length) ∗
            ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗ Φ val ∗ R))).trans ?_
    refine (BI.sep_mono hcomb (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  rw [threadContOf_runnable]
  have hupd := ghostVar_update_2 (Extra := Extra) γ.pushed dfrac_quarter_op_threeQuarters
    (pushed, some 0#64) (pushed, some 0#64) (pushed ++ [val], (none : Option (BitVec 64)))
  refine fupd_bupd_step
    (R := iprop(erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
                ptsTo32 ringAddr (.own 1) (BitVec.ofNat 32 (pushed ++ [val]).length) ∗
                ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
                ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
                sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut) ∗
                ▷ sepList Φ (pushed.drop popped'.length) ∗
                ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗ Φ val ∗ R))
    hupd (entails_of_ac (by ac_rfl)) ?_
  have hmSplit : ptsTo32 (Extra := Extra) ringAddr (.own 1) (BitVec.ofNat 32 (pushed ++ [val]).length) ⊢
      iprop(ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 (pushed ++ [val]).length) ∗
            ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 (pushed ++ [val]).length)) := by
    rw [← dfrac_quarter_op_threeQuarters]; exact ptsTo32_split _ _ _ _
  have hchk := spscSlots_prod_checkin (Extra := Extra) (ringAddr := ringAddr) (k := k)
    (pushed := pushed) (popped := popped') (consOut := consOut) val hle hlt hCons
  have hListLater : iprop(▷ sepList Φ (pushed.drop popped'.length) ∗ Φ val) ⊢
      iprop(▷ sepList Φ ((pushed ++ [val]).drop popped'.length)) := by
    rw [List.drop_append_of_le_length hle, sepList_append]
    simp only [sepList]
    refine (BI.sep_mono_right (BI.sep_emp.mpr.trans BI.later_intro)).trans ?_
    exact BI.later_sep.mpr
  have hPure' : popped' <+: pushed ++ [val] ∧
      (pushed ++ [val]).length - popped'.length ≤ 2 ^ k ∧
      ((none : Option (BitVec 64)).isSome → (pushed ++ [val]).length - popped'.length < 2 ^ k) ∧
      (∀ v, consOut = some v →
        ∃ h : popped'.length < (pushed ++ [val]).length, (pushed ++ [val])[popped'.length]'h = v) := by
    refine ⟨hPref.trans (List.prefix_append pushed [val]), by simp; omega, by simp, ?_⟩
    intro v hc
    rcases hCons v hc with ⟨hltc, heqc⟩
    exact ⟨by simp; omega, by rw [List.getElem_append_left hltc]; exact heqc⟩
  have hCore' : iprop(ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed ++ [val], (none : Option (BitVec 64))) ∗
      ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
      ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 (pushed ++ [val]).length) ∗
      ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
      (ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗
       sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut)) ∗
      (▷ sepList Φ (pushed.drop popped'.length) ∗ Φ val)) ⊢
      iprop(▷ spscRingInv ringAddr k γ Φ) := by
    refine (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
      (BI.sep_mono_right (BI.sep_mono hchk hListLater))))).trans ?_
    refine (pure_intro_sep hPure' .rfl).trans ?_
    refine (entails_of_ac (by unfold spscRingCore; ac_rfl :
      iprop(⌜_⌝ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ▷ sepList Φ ((pushed ++ [val]).drop popped'.length)) =
      iprop(spscRingCore ringAddr k γ (pushed ++ [val]) popped' none consOut ∗
            ▷ sepList Φ ((pushed ++ [val]).drop popped'.length)))).trans ?_
    exact later_spscRingInv_intro (pushed ++ [val]) popped' none consOut
  refine (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_left hmSplit))))).trans ?_
  refine (entails_of_ac (by unfold spscProducer; rw [hγaddr]; ac_rfl :
    iprop((ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed ++ [val], (none : Option (BitVec 64))) ∗
           ghostVar γ.pushed (.own Qp.threeQuarters) (pushed ++ [val], (none : Option (BitVec 64)))) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
          (ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 (pushed ++ [val]).length) ∗
           ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 (pushed ++ [val]).length)) ∗
          ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut) ∗
          ▷ sepList Φ (pushed.drop popped'.length) ∗
          ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗ Φ val ∗ R) =
    iprop((ghostVar γ.pushed (.own Qp.quarter) (pushed ++ [val], (none : Option (BitVec 64))) ∗
           ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 (pushed ++ [val]).length) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
           (ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) val ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed popped' (some 0#64) consOut)) ∗
           (▷ sepList Φ (pushed.drop popped'.length) ∗ Φ val)) ∗
          (erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
           spscProducer γ (pushed ++ [val]) ∗ R)))).trans ?_
  exact (BI.sep_mono hCore' hcont).trans MtIris.fupd_intro

/-- Atomic `LDAR W3, [X0]` (`head`) inside the SPSC invariant: checks out exclusive slot
    `popped.length % 2^k` holding `v` if `popped.length < head`, or leaves consumer idle if empty. -/
private theorem spsc_step_cons_ldar_head {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc ringAddr : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {popped : List (BitVec 64)} {rb : MachineRegs} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hring : ringAddr.toNat % 8 = 0)
    (hx0 : rb.readReg64 .x0 = ringAddr)
    (hnonEmpty : ∀ head : Nat, popped.length < head → head - popped.length ≤ 2 ^ k →
      ∀ v : BitVec 64,
        iprop(erasedTrace ∗
              regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 head).zeroExtend 64)) ∗
              spscConsMid γ popped v ∗
              ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R) ⊢
          wpModeStop m prog stop tid E (pc + 4#64))
    (hempty :
      iprop(erasedTrace ∗
            regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 popped.length).zeroExtend 64)) ∗
            spscConsumer γ popped ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          codeWord pc 0x88dffc03#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          spscConsumer γ popped ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  have hdecLdar : Arm64.decode 0x88dffc03#32 = some (.ldarStlr .W32 true .x0 .x3) := by
    decide +kernel
  refine wpModeStop_step_inv hsub .rfl ?_
  refine later_spscRingInv_elim_wp fun pushed' popped' prodOut consOut => ?_
  unfold spscRingCore spscConsumer
  refine (entails_of_ac (by ac_rfl :
    iprop((⌜popped' <+: pushed' ∧
            pushed'.length - popped'.length ≤ 2 ^ k ∧
            (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
            (∀ v, consOut = some v →
              ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = v)⌝ ∗
           ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
           ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
           sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut)) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          codeWord pc 0x88dffc03#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗
           ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ∗ R) =
    iprop(⌜popped' <+: pushed' ∧
           pushed'.length - popped'.length ≤ 2 ^ k ∧
           (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
           (∀ v, consOut = some v →
             ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = v)⌝ ∗
          (ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64)))) ∗
          ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
          ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          codeWord pc 0x88dffc03#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗ R))).trans ?_
  refine pure_elim_sep_l fun ⟨hPref, hCap, hProd, _⟩ => ?_
  refine persist_extract_pure
    (ghostVar_agree γ.popped (.own Qp.quarter) (.own Qp.threeQuarters) (popped', consOut) (popped, none))
    fun hEqPop => ?_
  rcases Prod.mk.inj hEqPop with ⟨hPop, hConsOut⟩
  subst popped'; subst consOut
  have hle : popped.length ≤ pushed'.length := hPref.length_le
  have hldar := wpOneStep_ldar32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E \ N.mask) (pc := pc)
    (ea := ringAddr) (word := 0x88dffc03#32) (v := BitVec.ofNat 32 pushed'.length)
    (rn := .x0) (rt := .x3) (dq := .own Qp.quarter) (rb := rb)
    halign hdecLdar (by decide) hx0 (mod4_of_mod8 hring)
  rw [writeReg_W32_zeroExtend64] at hldar
  refine wpOneStepModeStop_mode_run_of_tot hldar
    (R := iprop((ghostVar (Extra := Extra) γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
                 ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64)))) ∗
                ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
                ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
                sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut none) ∗
                ▷ sepList Φ (pushed'.drop popped.length) ∗
                erasedTrace ∗
                ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗ R))
    ((entails_of_ac (by ac_rfl :
      iprop((ghostVar (Extra := Extra) γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
             ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64)))) ∗
            ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut none) ∗
            ▷ sepList Φ (pushed'.drop popped.length) ∗
            codeWord pc 0x88dffc03#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗ R) =
      iprop(erasedTrace ∗
            (ghostVar γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
             ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64)))) ∗
            ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut none) ∗
            ▷ sepList Φ (pushed'.drop popped.length) ∗
            codeWord pc 0x88dffc03#32 ∗ regsOwnAt tid rb ∗
            ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗ R))).trans
      ((BI.sep_mono_left dup_pers).trans (entails_of_ac (by ac_rfl)))) ?_
  rw [threadContOf_runnable]
  by_cases hlt : popped.length < pushed'.length
  · let v : BitVec 64 := pushed'[popped.length]'hlt
    have hupd := ghostVar_update_2 (Extra := Extra) γ.popped dfrac_quarter_op_threeQuarters
      (popped, (none : Option (BitVec 64))) (popped, none) (popped, some v)
    refine fupd_bupd_step
      (R := iprop(erasedTrace ∗
                  regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 pushed'.length).zeroExtend 64)) ∗
                  ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
                  ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
                  ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
                  sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut none) ∗
                  ▷ sepList Φ (pushed'.drop popped.length) ∗
                  ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗ R))
      hupd (entails_of_ac (by ac_rfl)) ?_
    have hchk := spscSlots_cons_checkout (Extra := Extra) (ringAddr := ringAddr) (k := k)
      (pushed := pushed') (popped := popped) (prodOut := prodOut) hlt
    have hCore' : iprop(ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
        ghostVar γ.popped (.own Qp.quarter) (popped, some v) ∗
        ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
        ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
        sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v)) ∗
        ▷ sepList Φ (pushed'.drop popped.length)) ⊢
        iprop(▷ spscRingInv ringAddr k γ Φ) := by
      refine (pure_intro_sep (⟨hPref, hCap, hProd, fun w hw => by
        cases hw; exact ⟨hlt, rfl⟩⟩ :
        popped <+: pushed' ∧ pushed'.length - popped.length ≤ 2 ^ k ∧
        (prodOut.isSome → pushed'.length - popped.length < 2 ^ k) ∧
        (∀ w, some v = some w →
          ∃ h : popped.length < pushed'.length, pushed'[popped.length]'h = w)) .rfl).trans ?_
      refine (entails_of_ac (by unfold spscRingCore; ac_rfl :
        iprop(⌜_⌝ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ▷ sepList Φ (pushed'.drop popped.length)) =
        iprop(spscRingCore ringAddr k γ pushed' popped prodOut (some v) ∗
              ▷ sepList Φ (pushed'.drop popped.length)))).trans ?_
      exact later_spscRingInv_intro pushed' popped prodOut (some v)
    refine (entails_of_ac (by ac_rfl :
      iprop((ghostVar (Extra := Extra) γ.popped (.own Qp.quarter) (popped, some v) ∗
             ghostVar γ.popped (.own Qp.threeQuarters) (popped, some v)) ∗
            erasedTrace ∗
            regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 pushed'.length).zeroExtend 64)) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
            ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut none) ∗
            ▷ sepList Φ (pushed'.drop popped.length) ∗
            ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗ R) =
      iprop(sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut none) ∗
            ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped, some v) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
            ▷ sepList Φ (pushed'.drop popped.length) ∗
            erasedTrace ∗
            regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 pushed'.length).zeroExtend 64)) ∗
            (ghostVar γ.popped (.own Qp.threeQuarters) (popped, some v) ∗
             ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ∗ R))).trans ?_
    refine (BI.sep_mono_left hchk).trans ?_
    refine (entails_of_ac (by unfold spscConsMid; ac_rfl :
      iprop((ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗
             sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v))) ∗
            ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
            ghostVar γ.popped (.own Qp.quarter) (popped, some v) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
            ▷ sepList Φ (pushed'.drop popped.length) ∗
            erasedTrace ∗
            regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 pushed'.length).zeroExtend 64)) ∗
            (ghostVar γ.popped (.own Qp.threeQuarters) (popped, some v) ∗
             ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ∗ R) =
      iprop((ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
             ghostVar γ.popped (.own Qp.quarter) (popped, some v) ∗
             ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
             ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
             sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v)) ∗
             ▷ sepList Φ (pushed'.drop popped.length)) ∗
            (erasedTrace ∗
             regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 pushed'.length).zeroExtend 64)) ∗
             spscConsMid γ popped v ∗
             ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R)))).trans ?_
    exact (BI.sep_mono hCore' (hnonEmpty pushed'.length hlt hCap v)).trans MtIris.fupd_intro
  · have hlenEq : pushed'.length = popped.length := by omega
    have hCore' : iprop(ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
        ghostVar γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
        ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
        ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
        sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut none) ∗
        ▷ sepList Φ (pushed'.drop popped.length)) ⊢
        iprop(▷ spscRingInv ringAddr k γ Φ) := by
      refine (pure_intro_sep (⟨hPref, hCap, hProd, fun _ h => nomatch h⟩ :
        popped <+: pushed' ∧ pushed'.length - popped.length ≤ 2 ^ k ∧
        (prodOut.isSome → pushed'.length - popped.length < 2 ^ k) ∧
        (∀ v, (none : Option (BitVec 64)) = some v →
          ∃ h : popped.length < pushed'.length, pushed'[popped.length]'h = v)) .rfl).trans ?_
      refine (entails_of_ac (by unfold spscRingCore; ac_rfl :
        iprop(⌜_⌝ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ▷ sepList Φ (pushed'.drop popped.length)) =
        iprop(spscRingCore ringAddr k γ pushed' popped prodOut none ∗
              ▷ sepList Φ (pushed'.drop popped.length)))).trans ?_
      exact later_spscRingInv_intro pushed' popped prodOut none
    refine (entails_of_ac (by unfold spscConsumer; rw [hlenEq]; ac_rfl :
      iprop((regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 pushed'.length).zeroExtend 64)) ∗
             ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length)) ∗
            (ghostVar (Extra := Extra) γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
             ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64)))) ∗
            ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut none) ∗
            ▷ sepList Φ (pushed'.drop popped.length) ∗
            erasedTrace ∗
            ptsTo32 (γ.ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗ R) =
      iprop((ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
             ghostVar γ.popped (.own Qp.quarter) (popped, (none : Option (BitVec 64))) ∗
             ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
             ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
             sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut none) ∗
             ▷ sepList Φ (pushed'.drop popped.length)) ∗
            (erasedTrace ∗
             regsOwnAt tid (rb.writeReg64 .x3 ((BitVec.ofNat 32 popped.length).zeroExtend 64)) ∗
             spscConsumer γ popped ∗ R)))).trans ?_
    exact (BI.sep_mono hCore' hempty).trans MtIris.fupd_intro

/-- Atomic `STLR W2, [X7]` (`tail := tail + 1`) inside the SPSC invariant: checks in the read
    64-bit slot and extracts `▷ Φ v` (works for any `WpMode` and arbitrary non-timeless `Φ`). -/
private theorem spsc_step_cons_stlr_tail {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc ringAddr v : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {popped : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hring : ringAddr.toNat % 8 = 0)
    (hγaddr : γ.ringAddr = ringAddr)
    (hx7 : rb.readReg64 .x7 = ringAddr + 4#64)
    (hx2 : rb.readReg64 .x2 = (BitVec.ofNat 32 (popped.length + 1)).zeroExtend 64)
    (hcont : iprop(erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
                   spscConsumer γ (popped ++ [v]) ∗ ▷ Φ v ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          codeWord pc 0x889ffce2#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscConsMid γ popped v ∗
          ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  have hdecStlr : Arm64.decode 0x889ffce2#32 = some (.ldarStlr .W32 false .x7 .x2) := by
    decide +kernel
  refine wpModeStop_step_inv hsub .rfl ?_
  refine later_spscRingInv_elim_wp fun pushed' popped' prodOut consOut => ?_
  unfold spscRingCore spscConsMid
  rw [hγaddr]
  refine (entails_of_ac (by ac_rfl :
    iprop((⌜popped' <+: pushed' ∧
            pushed'.length - popped'.length ≤ 2 ^ k ∧
            (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
            (∀ w, consOut = some w →
              ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = w)⌝ ∗
           ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
           ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
           sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut)) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          codeWord pc 0x889ffce2#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (ghostVar γ.popped (.own Qp.threeQuarters) (popped, some v) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ∗
          ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R) =
    iprop(⌜popped' <+: pushed' ∧
           pushed'.length - popped'.length ≤ 2 ^ k ∧
           (prodOut.isSome → pushed'.length - popped'.length < 2 ^ k) ∧
           (∀ w, consOut = some w →
             ∃ h : popped'.length < pushed'.length, pushed'[popped'.length]'h = w)⌝ ∗
          (ghostVar γ.popped (.own Qp.quarter) (popped', consOut) ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (popped, some v)) ∗
          ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
          ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped'.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped' prodOut consOut) ∗
          ▷ sepList Φ (pushed'.drop popped'.length) ∗
          codeWord pc 0x889ffce2#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗
          ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R))).trans ?_
  refine pure_elim_sep_l fun ⟨hPref, hCap, hProd, hCons⟩ => ?_
  refine persist_extract_pure
    (ghostVar_agree γ.popped (.own Qp.quarter) (.own Qp.threeQuarters) (popped', consOut) (popped, some v))
    fun hEqPop => ?_
  rcases Prod.mk.inj hEqPop with ⟨hPop, hConsOut⟩
  subst popped'; subst consOut
  rcases hCons v rfl with ⟨hlt, hget⟩
  have hcomb : iprop(ptsTo32 (Extra := Extra) (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
      ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ⊢
      ptsTo32 (ringAddr + 4#64) (.own 1) (BitVec.ofNat 32 popped.length) := by
    rw [← dfrac_quarter_op_threeQuarters]; exact ptsTo32_combine _ _ _ _
  have hstlr := wpOneStep_stlr32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E \ N.mask) (pc := pc)
    (ea := ringAddr + 4#64) (word := 0x889ffce2#32) (old := BitVec.ofNat 32 popped.length)
    (rn := .x7) (rt := .x2) (rb := rb) (r := r)
    halign hdecStlr (by decide) hx7 (mod4_add4_of_mod8 hring)
  have hvalEq : (rb.readReg64 .x2).truncate 32 = BitVec.ofNat 32 (popped ++ [v]).length := by
    rw [hx2, truncate32_zeroExtend64]; simp
  rw [hvalEq] at hstlr
  refine wpOneStepModeStop_mode_run_of_tot hstlr
    (R := iprop((ghostVar (Extra := Extra) γ.popped (.own Qp.quarter) (popped, some v) ∗
                 ghostVar γ.popped (.own Qp.threeQuarters) (popped, some v)) ∗
                ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
                ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
                sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v)) ∗
                ▷ sepList Φ (pushed'.drop popped.length) ∗
                erasedTrace ∗
                ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R)) ?_ ?_
  · refine (entails_of_ac (by ac_rfl :
      iprop((ghostVar (Extra := Extra) γ.popped (.own Qp.quarter) (popped, some v) ∗
             ghostVar γ.popped (.own Qp.threeQuarters) (popped, some v)) ∗
            ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v)) ∗
            ▷ sepList Φ (pushed'.drop popped.length) ∗
            codeWord pc 0x889ffce2#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗
            ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R) =
      iprop((ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 popped.length) ∗
             ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ∗
            erasedTrace ∗
            codeWord pc 0x889ffce2#32 ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            (ghostVar γ.popped (.own Qp.quarter) (popped, some v) ∗
             ghostVar γ.popped (.own Qp.threeQuarters) (popped, some v)) ∗
            ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
            ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v)) ∗
            ▷ sepList Φ (pushed'.drop popped.length) ∗
            ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R))).trans ?_
    refine (BI.sep_mono hcomb (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  rw [threadContOf_runnable]
  have hupd := ghostVar_update_2 (Extra := Extra) γ.popped dfrac_quarter_op_threeQuarters
    (popped, some v) (popped, some v) (popped ++ [v], (none : Option (BitVec 64)))
  refine fupd_bupd_step
    (R := iprop(erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
                ptsTo32 (ringAddr + 4#64) (.own 1) (BitVec.ofNat 32 (popped ++ [v]).length) ∗
                ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
                ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
                sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v)) ∗
                ▷ sepList Φ (pushed'.drop popped.length) ∗
                ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R))
    hupd (entails_of_ac (by ac_rfl)) ?_
  have hmSplit : ptsTo32 (Extra := Extra) (ringAddr + 4#64) (.own 1) (BitVec.ofNat 32 (popped ++ [v]).length) ⊢
      iprop(ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 (popped ++ [v]).length) ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 (popped ++ [v]).length)) := by
    rw [← dfrac_quarter_op_threeQuarters]; exact ptsTo32_split _ _ _ _
  have hchk := spscSlots_cons_checkin (Extra := Extra) (ringAddr := ringAddr) (k := k)
    (pushed := pushed') (popped := popped) (prodOut := prodOut) v hlt hCap hProd
  have hListSplit : iprop(▷ sepList Φ (pushed'.drop popped.length)) ⊢
      iprop(▷ Φ v ∗ ▷ sepList Φ (pushed'.drop (popped ++ [v]).length)) := by
    rw [List.drop_eq_getElem_cons hlt, hget]
    simp only [sepList, List.length_append, List.length_singleton]
    exact BI.later_sep.mp
  have hPref' : popped ++ [v] <+: pushed' := by
    rcases hPref with ⟨rest, hEq⟩
    cases rest with
    | nil =>
      have : pushed'.length = popped.length := by simp [← hEq]
      omega
    | cons w ws =>
      have hw : w = v := by
        have := hget
        simp [← hEq] at this
        exact this
      subst hw
      exact ⟨ws, by simpa [List.append_assoc] using hEq⟩
  have hPure' : popped ++ [v] <+: pushed' ∧
      pushed'.length - (popped ++ [v]).length ≤ 2 ^ k ∧
      (prodOut.isSome → pushed'.length - (popped ++ [v]).length < 2 ^ k) ∧
      (∀ w, (none : Option (BitVec 64)) = some w →
        ∃ h : (popped ++ [v]).length < pushed'.length, pushed'[(popped ++ [v]).length]'h = w) := by
    refine ⟨hPref', by simp; omega, fun hp => by have := hProd hp; simp; omega, fun _ h => nomatch h⟩
  have hCore' : iprop(ghostVar (Extra := Extra) γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
      ghostVar γ.popped (.own Qp.quarter) (popped ++ [v], (none : Option (BitVec 64))) ∗
      ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
      ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 (popped ++ [v]).length) ∗
      (ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗
       sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v))) ∗
      ▷ sepList Φ (pushed'.drop (popped ++ [v]).length)) ⊢
      iprop(▷ spscRingInv ringAddr k γ Φ) := by
    refine (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
      (BI.sep_mono_right (BI.sep_mono_left hchk))))).trans ?_
    refine (pure_intro_sep hPure' .rfl).trans ?_
    refine (entails_of_ac (by unfold spscRingCore; ac_rfl :
      iprop(⌜_⌝ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ▷ sepList Φ (pushed'.drop (popped ++ [v]).length)) =
      iprop(spscRingCore ringAddr k γ pushed' (popped ++ [v]) prodOut none ∗
            ▷ sepList Φ (pushed'.drop (popped ++ [v]).length)))).trans ?_
    exact later_spscRingInv_intro pushed' (popped ++ [v]) prodOut none
  refine (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
      (BI.sep_mono hmSplit (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
        (BI.sep_mono_left hListSplit))))))))).trans ?_
  refine (entails_of_ac (by unfold spscConsumer; rw [hγaddr]; ac_rfl :
    iprop((ghostVar (Extra := Extra) γ.popped (.own Qp.quarter) (popped ++ [v], (none : Option (BitVec 64))) ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (popped ++ [v], (none : Option (BitVec 64)))) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
          (ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 (popped ++ [v]).length) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 (popped ++ [v]).length)) ∗
          ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
          ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
          sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v)) ∗
          (▷ Φ v ∗ ▷ sepList Φ (pushed'.drop (popped ++ [v]).length)) ∗
          ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R) =
    iprop((ghostVar γ.pushed (.own Qp.quarter) (pushed', prodOut) ∗
           ghostVar γ.popped (.own Qp.quarter) (popped ++ [v], (none : Option (BitVec 64))) ∗
           ptsTo32 ringAddr (.own Qp.quarter) (BitVec.ofNat 32 pushed'.length) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.quarter) (BitVec.ofNat 32 (popped ++ [v]).length) ∗
           (ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗
            sepRange (2 ^ k) (spscSlot ringAddr k pushed' popped prodOut (some v))) ∗
           ▷ sepList Φ (pushed'.drop (popped ++ [v]).length)) ∗
          (erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
           spscConsumer γ (popped ++ [v]) ∗ ▷ Φ v ∗ R)))).trans ?_
  exact (BI.sep_mono hCore' hcont).trans MtIris.fupd_intro

/-! ### Reusable Step Combinators & Shared Commit Paths -/

private theorem spsc_step_pure_cw {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc pc' : BitVec 64} {ws : List (BitVec 32)}
    {word : BitVec 32} {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (hcw : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word)
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ R) ⊢
      wpModeStop m prog stop tid E pc') :
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  have hst := wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E) (pc := pc) (pc' := pc')
    (word := word) (rb := rb) (rb' := rb') halign heval
  refine wpModeStop_step_run (R := iprop(codeWords basePc ws ∗ erasedTrace ∗ R)) hst ?_ ?_
  · refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw))
      (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  · exact (entails_of_ac (by ac_rfl)).trans hcont

private theorem spsc_step_pure_cw_later {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc pc' : BitVec 64} {ws : List (BitVec 32)}
    {word : BitVec 32} {rb rb' : MachineRegs} {L R : MtIPropFor Extra}
    (hcw : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word)
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ codeWords basePc ws ∗ erasedTrace ∗
                   regsOwnAt tid rb' ∗ L ∗ R) ⊢
      wpStop prog stop tid E pc') :
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ▷ L ∗ R) ⊢
      wpStop prog stop tid E pc := by
  have hst := wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (pc' := pc')
    (word := word) (rb := rb) (rb' := rb') halign heval
  refine wpStop_step_run_later (L := L)
    (R := iprop(codeWords basePc ws ∗ erasedTrace ∗ R)) hst ?_ ?_
  · refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw))
      (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  · exact (entails_of_ac (by ac_rfl)).trans hcont

private theorem spsc_step_ldr32_cw {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {word v : BitVec 32} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs} {R : MtIPropFor Extra}
    (hcw : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc word)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(codeWords basePc ws ∗ erasedTrace ∗
                   regsOwnAt tid (rb.writeReg64 rt (v.zeroExtend 64)) ∗
                   ptsTo32 ea dq v ∗ R) ⊢
      wpModeStop m prog stop tid E (pc + 4#64)) :
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  have hst := wpOneStep_ldr32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E) (pc := pc) (ea := ea) (off := off)
    (word := word) (v := v) (rn := rn) (rt := rt) (dq := dq) (rb := rb)
    halign hdec hrn hea
  rw [writeReg_W32_zeroExtend64] at hst
  refine wpModeStop_step_run (R := iprop(codeWords basePc ws ∗ erasedTrace ∗ R)) hst ?_ ?_
  · refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw))
      (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  · exact (entails_of_ac (by ac_rfl)).trans hcont

/-- Shared 6-instruction push commit tail (`UBFX; ADD #8; ADD LSL #3; STR; ADD #1; STLR`)
    reused by both `spsc_try_push` (any `WpMode`) and `spsc_push` (`.div`). -/
private theorem spsc_push_commit {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {basePc pc6 ringAddr val : BitVec 64} {k : Nat}
    {ws : List (BitVec 32)} {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {pushed : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    (halign : pc6.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (hring : ringAddr.toNat % 8 = 0) (hγaddr : γ.ringAddr = ringAddr)
    (hx0 : rb.readReg64 .x0 = ringAddr) (hx1 : rb.readReg64 .x1 = val)
    (hx2 : rb.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64)
    (hcw0 : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc6 (spscUbfxWord k))
    (hcw1 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc6 + 4#64) 0x91002006#32)
    (hcw2 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc6 + 8#64) 0x8b050cc6#32)
    (hcw3 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc6 + 12#64) 0xf90000c1#32)
    (hcw4 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc6 + 16#64) 0x11000442#32)
    (hcw5 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc6 + 20#64) 0x889ffc02#32)
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
            spscProducer γ (pushed ++ [val]) ∗ R) ⊢
        wpModeStop m prog stop tid E (pc6 + 24#64)) :
    iprop(codeWords basePc ws ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProdMid γ pushed ∗
          (∃ old : BitVec 64,
            ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
          Φ val ∗ R) ⊢
      wpModeStop m prog stop tid E pc6 := by
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords basePc ws ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProdMid γ pushed ∗
          (∃ old : BitVec 64,
            ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
          Φ val ∗ R) =
    iprop((∃ old : BitVec 64,
            ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
          codeWords basePc ws ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProdMid γ pushed ∗ Φ val ∗ R))).trans ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun old => ?_)
  refine (entails_of_ac (by ac_rfl :
    iprop(ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old ∗
          codeWords basePc ws ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProdMid γ pushed ∗ Φ val ∗ R) =
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           spscProdMid γ pushed ∗
           ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old ∗
           Φ val ∗ R)))).trans ?_
  -- 0: UBFX W5, W2, #0, #k
  let idx := pushed.length % 2 ^ k
  let rb1 := rb.writeReg64 .x5 (BitVec.ofNat 64 idx)
  have hpres1 : PreservesCalleeRegs rb rb1 :=
    preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  refine spsc_step_pure_cw hcw0 halign (evalPureWord_ubfx hk1 hk16 pc6 rb pushed.length hx2) ?_
  -- 1: ADD X6, X0, #8
  let rb2 := rb1.writeReg64 .x6 (ringAddr + 8#64)
  have hpres2 : PreservesCalleeRegs rb rb2 :=
    hpres1.trans (preservesCalleeRegs_writeReg64_caller
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have hev1 : evalPureWord? (pc6 + 4#64) 0x91002006#32 rb1 = some (pc6 + 8#64, rb2) := by
    rw [evalPureWord_add_x6_x0_8]
    have hx0_1 : rb1.readReg64 .x0 = ringAddr := by
      simpa [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr] using hx0
    rw [hx0_1]; simp [rb2, BitVec.add_assoc]
  refine spsc_step_pure_cw hcw1 (mod4_add halign (by decide)) hev1 ?_
  -- 2: ADD X6, X6, X5, LSL #3
  let rb3 := rb2.writeReg64 .x6 (spscSlotAddr ringAddr idx)
  have hpres3 : PreservesCalleeRegs rb rb3 :=
    hpres2.trans (preservesCalleeRegs_writeReg64_caller
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have hidxLt : idx < 2 ^ 16 := Nat.lt_of_lt_of_le (Nat.mod_lt _ cap_pos) (cap_le_65536 hk16)
  have hev2 : evalPureWord? (pc6 + 8#64) 0x8b050cc6#32 rb2 = some (pc6 + 12#64, rb3) := by
    have hx5_2 : rb2.readReg64 .x5 = BitVec.ofNat 64 idx := by
      simp [rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr]
    rw [evalPureWord_add_x6_x6_x5_lsl3 _ _ idx hidxLt hx5_2]
    have hx6_2 : rb2.readReg64 .x6 = ringAddr + 8#64 := by
      simp [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr]
    rw [hx6_2]; simp [rb3, spscSlotAddr, BitVec.add_assoc]
  refine spsc_step_pure_cw hcw2 (mod4_add halign (by decide)) hev2 ?_
  -- 3: STR X1, [X6, #0]
  have hdecStr : Arm64.decode 0xf90000c1#32 = some (.str .X64 .x1 (.Offset .x6 0#64)) := by
    decide +kernel
  have hx6_3 : rb3.readReg64 .x6 + 0#64 = spscSlotAddr ringAddr idx := by
    simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr]
  have hx1_3 : rb3.readReg64 .x1 = val := by
    simpa [rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr] using hx1
  have hstr := wpOneStep_str64 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E) (pc := pc6 + 12#64)
    (ea := spscSlotAddr ringAddr idx) (off := 0#64) (word := 0xf90000c1#32) (old := old)
    (rn := .x6) (rt := .x1) (rb := rb3) (r := r) (mod4_add halign (by decide)) hdecStr
    (by decide) hx6_3
  rw [hx1_3] at hstr
  refine wpModeStop_step_run
    (R := iprop(codeWords basePc ws ∗ erasedTrace ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
                spscProdMid γ pushed ∗ Φ val ∗ R)) hstr ?_ ?_
  · refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw3))
      (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  refine wpModeStop_congr_pc (pc2 := pc6 + 16#64) (by simp [BitVec.add_assoc]) ?_
  -- 4: ADD W2, W2, #1
  let rb4 := rb3.writeReg64 .x2 ((BitVec.ofNat 32 (pushed.length + 1)).zeroExtend 64)
  have hpres4 : PreservesCalleeRegs rb rb4 :=
    hpres3.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl))))
  have hx2_3 : rb3.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 := by
    simpa [rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr] using hx2
  have hev4 : evalPureWord? (pc6 + 16#64) 0x11000442#32 rb3 = some (pc6 + 20#64, rb4) := by
    rw [evalPureWord_add_w2_w2_1 _ _ pushed.length hx2_3]
    simp [rb4, BitVec.add_assoc]
  refine (entails_of_ac (by ac_rfl :
    iprop((regsOwnAt tid rb3 ∗ exclMonAt tid none ∗ ptsTo64 (spscSlotAddr ringAddr idx) (.own 1) val) ∗
          codeWords basePc ws ∗ erasedTrace ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          spscProdMid γ pushed ∗ Φ val ∗ R) =
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid none ∗
           spscProdMid γ pushed ∗ ptsTo64 (spscSlotAddr ringAddr idx) (.own 1) val ∗
           Φ val ∗ R)))).trans ?_
  refine spsc_step_pure_cw hcw4 (mod4_add halign (by decide)) hev4 ?_
  -- 5: STLR W2, [X0]
  have hx0_4 : rb4.readReg64 .x0 = ringAddr := by
    simpa [rb4, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr] using hx0
  have hx2_4 : rb4.readReg64 .x2 = (BitVec.ofNat 32 (pushed.length + 1)).zeroExtend 64 := by
    simp [rb4, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr]
  refine (BI.sep_mono_left (dup_pers.trans (BI.sep_mono_left hcw5))).trans ?_
  refine (entails_of_ac (by ac_rfl :
    iprop((codeWord (pc6 + 20#64) 0x889ffc02#32 ∗ codeWords basePc ws) ∗ erasedTrace ∗
          regsOwnAt tid rb4 ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid none ∗
           spscProdMid γ pushed ∗ ptsTo64 (spscSlotAddr ringAddr idx) (.own 1) val ∗
           Φ val ∗ R)) =
    iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          codeWord (pc6 + 20#64) 0x889ffc02#32 ∗ erasedTrace ∗ regsOwnAt tid rb4 ∗
          exclMonAt tid none ∗ spscProdMid γ pushed ∗
          ptsTo64 (spscSlotAddr ringAddr idx) (.own 1) val ∗ Φ val ∗
          (codeWords basePc ws ∗ R)))).trans ?_
  refine spsc_step_prod_stlr_head (mod4_add halign (by decide)) hsub hring hγaddr hx0_4 hx2_4 ?_
  refine wpModeStop_congr_pc (pc2 := pc6 + 24#64) (by simp [BitVec.add_assoc]) ?_
  exact (entails_of_ac (by ac_rfl)).trans (hcont rb4 hpres4)

/-- Shared 7-instruction pop commit tail (`UBFX; ADD #8; ADD LSL #3; LDR; ADD #1; ADD #4; STLR`)
    reused by both `spsc_try_pop_after_ldr` (any `WpMode`) and `spsc_pop` (`.div`). -/
private theorem spsc_pop_commit {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {basePc pc4 ringAddr v : BitVec 64} {k : Nat}
    {ws : List (BitVec 32)} {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {popped : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    (halign : pc4.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (hring : ringAddr.toNat % 8 = 0) (hγaddr : γ.ringAddr = ringAddr)
    (hx0 : rb.readReg64 .x0 = ringAddr)
    (hx2 : rb.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64)
    (hcw0 : codeWords (Extra := Extra) basePc ws ⊢ codeWord pc4 (spscUbfxWord k))
    (hcw1 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc4 + 4#64) 0x91002006#32)
    (hcw2 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc4 + 8#64) 0x8b050cc6#32)
    (hcw3 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc4 + 12#64) 0xf94000c1#32)
    (hcw4 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc4 + 16#64) 0x11000442#32)
    (hcw5 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc4 + 20#64) 0x91001007#32)
    (hcw6 : codeWords (Extra := Extra) basePc ws ⊢ codeWord (pc4 + 24#64) 0x889ffce2#32)
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' → rb'.x1 = v →
      iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
            spscConsumer γ (popped ++ [v]) ∗ ▷ Φ v ∗ R) ⊢
        wpModeStop m prog stop tid E (pc4 + 28#64)) :
    iprop(codeWords basePc ws ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscConsMid γ popped v ∗
          ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R) ⊢
      wpModeStop m prog stop tid E pc4 := by
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords basePc ws ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscConsMid γ popped v ∗
          ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R) =
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           spscConsMid γ popped v ∗
           ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R)))).trans ?_
  -- 0: UBFX W5, W2, #0, #k
  let idx := popped.length % 2 ^ k
  let rb1 := rb.writeReg64 .x5 (BitVec.ofNat 64 idx)
  have hpres1 : PreservesCalleeRegs rb rb1 :=
    preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  refine spsc_step_pure_cw hcw0 halign (evalPureWord_ubfx hk1 hk16 pc4 rb popped.length hx2) ?_
  -- 1: ADD X6, X0, #8
  let rb2 := rb1.writeReg64 .x6 (ringAddr + 8#64)
  have hpres2 : PreservesCalleeRegs rb rb2 :=
    hpres1.trans (preservesCalleeRegs_writeReg64_caller
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have hev1 : evalPureWord? (pc4 + 4#64) 0x91002006#32 rb1 = some (pc4 + 8#64, rb2) := by
    rw [evalPureWord_add_x6_x0_8]
    have hx0_1 : rb1.readReg64 .x0 = ringAddr := by
      simpa [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr] using hx0
    rw [hx0_1]; simp [rb2, BitVec.add_assoc]
  refine spsc_step_pure_cw hcw1 (mod4_add halign (by decide)) hev1 ?_
  -- 2: ADD X6, X6, X5, LSL #3
  let rb3 := rb2.writeReg64 .x6 (spscSlotAddr ringAddr idx)
  have hpres3 : PreservesCalleeRegs rb rb3 :=
    hpres2.trans (preservesCalleeRegs_writeReg64_caller
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have hidxLt : idx < 2 ^ 16 := Nat.lt_of_lt_of_le (Nat.mod_lt _ cap_pos) (cap_le_65536 hk16)
  have hev2 : evalPureWord? (pc4 + 8#64) 0x8b050cc6#32 rb2 = some (pc4 + 12#64, rb3) := by
    have hx5_2 : rb2.readReg64 .x5 = BitVec.ofNat 64 idx := by
      simp [rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr]
    rw [evalPureWord_add_x6_x6_x5_lsl3 _ _ idx hidxLt hx5_2]
    have hx6_2 : rb2.readReg64 .x6 = ringAddr + 8#64 := by
      simp [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr]
    rw [hx6_2]; simp [rb3, spscSlotAddr, BitVec.add_assoc]
  refine spsc_step_pure_cw hcw2 (mod4_add halign (by decide)) hev2 ?_
  -- 3: LDR X1, [X6, #0]
  have hdecLdr : Arm64.decode 0xf94000c1#32 = some (.ldr .W64 .W64 false .x1 (.Offset .x6 0#64)) := by
    decide +kernel
  have hx6_3 : rb3.readReg64 .x6 + 0#64 = spscSlotAddr ringAddr idx := by
    simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr]
  have hldr := wpOneStep_ldr64 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpModeStop m prog stop) (tid := tid) (E := E) (pc := pc4 + 12#64)
    (ea := spscSlotAddr ringAddr idx) (off := 0#64) (word := 0xf94000c1#32) (v := v)
    (rn := .x6) (rt := .x1) (dq := .own 1) (rb := rb3) (mod4_add halign (by decide)) hdecLdr
    (by decide) hx6_3
  let rb4 := rb3.writeReg64 .x1 v
  have hpres4 : PreservesCalleeRegs rb rb4 :=
    hpres3.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl)))
  refine wpModeStop_step_run
    (R := iprop(codeWords basePc ws ∗ erasedTrace ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
                exclMonAt tid r ∗ spscConsMid γ popped v ∗ R)) hldr ?_ ?_
  · refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw3))
      (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  refine wpModeStop_congr_pc (pc2 := pc4 + 16#64) (by simp [BitVec.add_assoc]) ?_
  -- 4: ADD W2, W2, #1
  let rb5 := rb4.writeReg64 .x2 ((BitVec.ofNat 32 (popped.length + 1)).zeroExtend 64)
  have hpres5 : PreservesCalleeRegs rb rb5 :=
    hpres4.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl))))
  have hx2_4 : rb4.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
    simpa [rb4, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr] using hx2
  have hev4 : evalPureWord? (pc4 + 16#64) 0x11000442#32 rb4 = some (pc4 + 20#64, rb5) := by
    rw [evalPureWord_add_w2_w2_1 _ _ popped.length hx2_4]
    simp [rb5, BitVec.add_assoc]
  refine (entails_of_ac (by ac_rfl :
    iprop((regsOwnAt tid rb4 ∗ ptsTo64 (spscSlotAddr ringAddr idx) (.own 1) v) ∗
          codeWords basePc ws ∗ erasedTrace ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          exclMonAt tid r ∗ spscConsMid γ popped v ∗ R) =
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb4 ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           spscConsMid γ popped v ∗ ptsTo64 (spscSlotAddr ringAddr idx) (.own 1) v ∗ R)))).trans ?_
  refine spsc_step_pure_cw hcw4 (mod4_add halign (by decide)) hev4 ?_
  -- 5: ADD X7, X0, #4
  let rb6 := rb5.writeReg64 .x7 (ringAddr + 4#64)
  have hpres6 : PreservesCalleeRegs rb rb6 :=
    hpres5.trans (preservesCalleeRegs_writeReg64_caller
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  have hev5 : evalPureWord? (pc4 + 20#64) 0x91001007#32 rb5 = some (pc4 + 24#64, rb6) := by
    rw [evalPureWord_add_x7_x0_4]
    have hx0_5 : rb5.readReg64 .x0 = ringAddr := by
      simpa [rb5, rb4, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64,
        MachineRegs.readGpr, MachineRegs.writeGpr] using hx0
    rw [hx0_5]; simp [rb6, BitVec.add_assoc]
  refine spsc_step_pure_cw hcw5 (mod4_add halign (by decide)) hev5 ?_
  -- 6: STLR W2, [X7]
  have hx7_6 : rb6.readReg64 .x7 = ringAddr + 4#64 := by
    simp [rb6, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr]
  have hx2_6 : rb6.readReg64 .x2 = (BitVec.ofNat 32 (popped.length + 1)).zeroExtend 64 := by
    simp [rb6, rb5, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr]
  have hx1_6 : rb6.x1 = v := by
    simp [rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine (BI.sep_mono_left (dup_pers.trans (BI.sep_mono_left hcw6))).trans ?_
  refine (entails_of_ac (by ac_rfl :
    iprop((codeWord (pc4 + 24#64) 0x889ffce2#32 ∗ codeWords basePc ws) ∗ erasedTrace ∗
          regsOwnAt tid rb6 ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           spscConsMid γ popped v ∗ ptsTo64 (spscSlotAddr ringAddr idx) (.own 1) v ∗ R)) =
    iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          codeWord (pc4 + 24#64) 0x889ffce2#32 ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
          exclMonAt tid r ∗ spscConsMid γ popped v ∗
          ptsTo64 (spscSlotAddr ringAddr idx) (.own 1) v ∗
          (codeWords basePc ws ∗ R)))).trans ?_
  refine spsc_step_cons_stlr_tail (mod4_add halign (by decide)) hsub hring hγaddr hx7_6 hx2_6 ?_
  refine wpModeStop_congr_pc (pc2 := pc4 + 28#64) (by simp [BitVec.add_assoc]) ?_
  exact (entails_of_ac (by ac_rfl)).trans (hcont rb6 hpres6 hx1_6)

/-! ### Non-Blocking Try Operations (`spsc_try_push` & `spsc_try_pop*`) -/

/-- Lock-free, wait-free `spsc_try_push` (`spscTryPushWords k`), mode-polymorphic over
    `m : WpMode` (both `.tot` and `.div`) and arbitrary (possibly non-timeless) `Φ`:
    - On success (`x0 = 1`): transfers `Φ val` into the ring and advances `spscProducer γ (pushed ++ [val])`.
    - On full (`x0 = 0`): leaves `spscProducer γ pushed` and `Φ val` with the caller. -/
public theorem spsc_try_push {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr pushPc val : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {pushed : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (halign : pushPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = ringAddr) (hx1 : rb.x1 = val) :
    iprop(codeWords pushPc (spscTryPushWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProducer γ pushed ∗ Φ val ∗
          (∀ (rb' : MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E pushPc := by
  let K : MtIPropFor Extra := iprop(∀ (rb' : MachineRegs) (r' : ExclRes),
    ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
    ((⌜rb'.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
     (⌜rb'.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)) -∗
    wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords pushPc (spscTryPushWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProducer γ pushed ∗ Φ val ∗ K) ⊢
      wpModeStop m prog stop tid E pushPc
  unfold isSpscRing
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords pushPc (spscTryPushWords k) ∗
          (⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
            ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
           inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProducer γ pushed ∗ Φ val ∗ K) =
    iprop(⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
           ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
          codeWords pushPc (spscTryPushWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProducer γ pushed ∗ Φ val ∗ K))).trans ?_
  refine pure_elim_sep_l fun ⟨hγaddr, hk1, hk16, hring, _⟩ => ?_
  have hcw : ∀ i w, (spscTryPushWords k)[i]? = some w →
      codeWords (Extra := Extra) pushPc (spscTryPushWords k) ⊢
        codeWord (pushPc + BitVec.ofNat 64 (4 * i)) w :=
    fun i w h => codeWords_lookup i h rfl
  have hcw0 : codeWords (Extra := Extra) pushPc (spscTryPushWords k) ⊢ codeWord pushPc 0xb9400002#32 := by
    simpa using hcw 0 0xb9400002#32 rfl
  -- 0: LDR W2, [X0, #0]
  have hdecLdr : Arm64.decode 0xb9400002#32 = some (.ldr .W32 .W32 false .x2 (.Offset .x0 0#64)) := by
    decide +kernel
  unfold spscProducer
  rw [hγaddr]
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords pushPc (spscTryPushWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (ghostVar (Extra := Extra) γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
           ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ∗
          Φ val ∗ K) =
    iprop(codeWords pushPc (spscTryPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
           Φ val ∗ K)))).trans ?_
  refine spsc_step_ldr32_cw hcw0 halign hdecLdr (by decide)
    (by simp [readReg64_x0, hx0]) ?_
  let rb1 := rb.writeReg64 .x2 ((BitVec.ofNat 32 pushed.length).zeroExtend 64)
  have hpres1 : PreservesCalleeRegs rb rb1 :=
    preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl)))
  -- 1: ADD X7, X0, #4
  let rb2 := rb1.writeReg64 .x7 (ringAddr + 4#64)
  have hpres2 : PreservesCalleeRegs rb rb2 :=
    hpres1.trans (preservesCalleeRegs_writeReg64_caller
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  have hev1 : evalPureWord? (pushPc + 4#64) 0x91001007#32 rb1 = some (pushPc + 8#64, rb2) := by
    rw [evalPureWord_add_x7_x0_4]
    have hx0_1 : rb1.readReg64 .x0 = ringAddr := by
      simpa [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr] using hx0
    rw [hx0_1]; simp [rb2, BitVec.add_assoc]
  refine spsc_step_pure_cw (hcw 1 0x91001007#32 rfl) (mod4_add halign (by decide)) hev1 ?_
  -- 2: LDAR W3, [X7] inside invariant
  have hx7_2 : rb2.readReg64 .x7 = ringAddr + 4#64 := by
    simp [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr]
  refine (entails_of_ac (by unfold spscProducer; rw [hγaddr]; ac_rfl :
    iprop(codeWords pushPc (spscTryPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
          ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           ghostVar (Extra := Extra) γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
           Φ val ∗ K)) =
    iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          codeWords pushPc (spscTryPushWords k) ∗
          erasedTrace ∗ regsOwnAt tid rb2 ∗ spscProducer γ pushed ∗
          exclMonAt tid r ∗ Φ val ∗ K))).trans ?_
  refine (BI.sep_mono dup_pers (BI.sep_mono_left (dup_pers.trans (BI.sep_mono_left (hcw 2 0x88dffce3#32 rfl))))).trans ?_
  refine (entails_of_ac (by ac_rfl :
    iprop((inv N.mask (spscRingInv ringAddr k γ Φ) ∗ inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
          (codeWord (pushPc + 8#64) 0x88dffce3#32 ∗ codeWords pushPc (spscTryPushWords k)) ∗
          erasedTrace ∗ regsOwnAt tid rb2 ∗ spscProducer γ pushed ∗
          exclMonAt tid r ∗ Φ val ∗ K) =
    iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          codeWord (pushPc + 8#64) 0x88dffce3#32 ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
          spscProducer γ pushed ∗
          (codeWords pushPc (spscTryPushWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
           exclMonAt tid r ∗ Φ val ∗ K)))).trans ?_
  refine spsc_step_prod_ldar_tail (mod4_add halign (by decide)) hsub hring hx7_2 ?_ ?_
  · -- Branch A: non-full (`pushed.length - tail < 2^k`)
    intro tail hle hlt
    refine wpModeStop_congr_pc (pc2 := pushPc + 12#64) (by simp [BitVec.add_assoc]) ?_
    let rb3 := rb2.writeReg64 .x3 ((BitVec.ofNat 32 tail).zeroExtend 64)
    have hpres3 : PreservesCalleeRegs rb rb3 :=
      hpres2.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    let rb4 := rb3.writeReg64 .x4 ((BitVec.ofNat 32 (pushed.length - tail)).zeroExtend 64)
    have hpres4 : PreservesCalleeRegs rb rb4 :=
      hpres3.trans (preservesCalleeRegs_writeReg64_caller
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hev3 : evalPureWord? (pushPc + 12#64) 0x4b030044#32 rb3 = some (pushPc + 16#64, rb4) := by
      rw [evalPureWord_sub_w4_w2_w3]
      have hx2_3 : rb3.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 := by
        simp [rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      have hx3_3 : rb3.readReg64 .x3 = (BitVec.ofNat 32 tail).zeroExtend 64 := by
        simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      rw [hx2_3, hx3_3, truncate32_zeroExtend64, truncate32_zeroExtend64,
        spsc_diff32_eq hk16 hle (Nat.le_of_lt hlt)]
      simp [rb4, BitVec.add_assoc]
    refine (entails_of_ac (by ac_rfl :
      iprop(erasedTrace ∗ regsOwnAt tid rb3 ∗ spscProdMid γ pushed ∗
            (∃ old : BitVec 64,
              ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
            (codeWords pushPc (spscTryPushWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
             exclMonAt tid r ∗ Φ val ∗ K)) =
      iprop(codeWords pushPc (spscTryPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
            (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscProdMid γ pushed ∗
             (∃ old : BitVec 64,
               ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
             Φ val ∗ K)))).trans ?_
    refine spsc_step_pure_cw (hcw 3 0x4b030044#32 rfl) (mod4_add halign (by decide)) hev3 ?_
    -- 4: LSR W4, W4, #k (evaluates to 0#32 since `pushed.length - tail < 2^k`)
    let rb5 := rb4.writeReg64 .x4 0#64
    have hpres5 : PreservesCalleeRegs rb rb5 :=
      hpres4.trans (preservesCalleeRegs_writeReg64_caller
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hev4 : evalPureWord? (pushPc + 16#64) (spscLsrWord k) rb4 = some (pushPc + 20#64, rb5) := by
      rw [evalPureWord_lsr hk1 hk16]
      have hx4_4 : (rb4.readReg64 .x4).truncate 32 = BitVec.ofNat 32 (pushed.length - tail) := by
        simp [rb4, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      rw [hx4_4, (spsc_lsr_zero_iff hk1 hk16 (Nat.le_of_lt hlt)).mpr hlt]
      simp [rb5, BitVec.add_assoc, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 by decide]
    refine spsc_step_pure_cw (hcw 4 (spscLsrWord k) rfl) (mod4_add halign (by decide)) hev4 ?_
    -- 5: CBNZ W4, +0x24 (not taken → falls through to +0x18 = +24)
    have hev5 : evalPureWord? (pushPc + 20#64) 0x35000124#32 rb5 = some (pushPc + 24#64, rb5) := by
      rw [evalPureWord_cbnz_w4_fwd]
      have hx4_5 : (rb5.readReg64 .x4).truncate 32 = 0#32 := by
        simp [rb5, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      rw [hx4_5]; simp [BitVec.add_assoc]
    refine spsc_step_pure_cw (hcw 5 0x35000124#32 rfl) (mod4_add halign (by decide)) hev5 ?_
    -- 6..11: Shared commit tail (`UBFX; ADD #8; ADD LSL #3; STR; ADD #1; STLR`)
    have hx0_5 : rb5.readReg64 .x0 = ringAddr := by
      simpa [rb5, rb4, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64,
        MachineRegs.readGpr, MachineRegs.writeGpr] using hx0
    have hx1_5 : rb5.readReg64 .x1 = val := by
      simpa [rb5, rb4, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64,
        MachineRegs.readGpr, MachineRegs.writeGpr] using hx1
    have hx2_5 : rb5.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 := by
      simp [rb5, rb4, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64,
        MachineRegs.readGpr, MachineRegs.writeGpr]
    refine (entails_of_ac (by ac_rfl :
      iprop(codeWords pushPc (spscTryPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb5 ∗
            (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscProdMid γ pushed ∗
             (∃ old : BitVec 64,
               ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
             Φ val ∗ K)) =
      iprop(codeWords pushPc (spscTryPushWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
            erasedTrace ∗ regsOwnAt tid rb5 ∗ exclMonAt tid r ∗ spscProdMid γ pushed ∗
            (∃ old : BitVec 64,
              ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
            Φ val ∗ K))).trans ?_
    refine spsc_push_commit (pc6 := pushPc + 24#64) (mod4_add halign (by decide)) hsub hk1 hk16
      hring hγaddr hx0_5 hx1_5 hx2_5
      (hcw 6 (spscUbfxWord k) rfl)
      (by simpa [BitVec.add_assoc] using hcw 7 0x91002006#32 rfl)
      (by simpa [BitVec.add_assoc] using hcw 8 0x8b050cc6#32 rfl)
      (by simpa [BitVec.add_assoc] using hcw 9 0xf90000c1#32 rfl)
      (by simpa [BitVec.add_assoc] using hcw 10 0x11000442#32 rfl)
      (by simpa [BitVec.add_assoc] using hcw 11 0x889ffc02#32 rfl) ?_
    intro rb6 hpres56
    refine wpModeStop_congr_pc (pc2 := pushPc + 48#64) (by simp [BitVec.add_assoc]) ?_
    -- 12: MOVZ X0, #1
    let rb7 := rb6.writeReg64 .x0 1#64
    have hpres7 : PreservesCalleeRegs rb rb7 :=
      (hpres5.trans hpres56).trans (preservesCalleeRegs_writeReg64_caller (Or.inl rfl))
    have hev12 : evalPureWord? (pushPc + 48#64) 0xd2800020#32 rb6 = some (pushPc + 52#64, rb7) := by
      rw [evalPureWord_movz_x0_1]; simp [rb7, BitVec.add_assoc]
    refine spsc_step_pure_cw (hcw 12 0xd2800020#32 rfl) (mod4_add halign (by decide)) hev12 ?_
    -- 13: RET
    have hev13 : evalPureWord? (pushPc + 52#64) 0xd65f03c0#32 rb7 = some (rb.x30, rb7) := by
      rw [evalPureWord_ret, readReg64_x30, hpres7.x30_eq]
    refine spsc_step_pure_cw (hcw 13 0xd65f03c0#32 rfl) (mod4_add halign (by decide)) hev13 ?_
    have hx0_7 : rb7.x0 = 1#64 := by simp [rb7, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hDisj : spscProducer (Extra := Extra) γ (pushed ++ [val]) ⊢
        iprop((⌜rb7.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
              (⌜rb7.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)) :=
      (pure_intro_sep hx0_7 .rfl).trans BI.or_intro_l
    refine (entails_of_ac (by ac_rfl :
      iprop(codeWords pushPc (spscTryPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb7 ∗
            exclMonAt tid none ∗ spscProducer γ (pushed ++ [val]) ∗ K) =
      iprop((K ∗ regsOwnAt tid rb7 ∗ exclMonAt tid none ∗ spscProducer γ (pushed ++ [val])) ∗
            (codeWords pushPc (spscTryPushWords k) ∗ erasedTrace)))).trans ?_
    refine BI.sep_elim_left.trans ?_
    refine (BI.sep_mono ((BI.forall_elim rb7).trans (BI.forall_elim (none : ExclRes)))
      (BI.sep_mono_right (BI.sep_mono_right hDisj))).trans ?_
    refine (pure_intro_sep hpres7 .rfl).trans ?_
    refine (entails_of_ac (by ac_rfl :
      iprop(⌜PreservesCalleeRegs rb rb7⌝ ∗
            ((⌜PreservesCalleeRegs rb rb7⌝ -∗ regsOwnAt tid rb7 -∗ exclMonAt tid none -∗
              ((⌜rb7.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
               (⌜rb7.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)) -∗
              wpModeStop m prog stop tid E rb.x30) ∗
             regsOwnAt tid rb7 ∗ exclMonAt tid none ∗
             ((⌜rb7.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
              (⌜rb7.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)))) =
      iprop(((⌜PreservesCalleeRegs rb rb7⌝ -∗ regsOwnAt tid rb7 -∗ exclMonAt tid none -∗
              ((⌜rb7.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
               (⌜rb7.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)) -∗
              wpModeStop m prog stop tid E rb.x30) ∗
             ⌜PreservesCalleeRegs rb rb7⌝) ∗
            regsOwnAt tid rb7 ∗ exclMonAt tid none ∗
            ((⌜rb7.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
             (⌜rb7.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val))))).trans ?_
    refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    exact BI.wand_elim .rfl
  · -- Branch B: full (`pushed.length - tail = 2^k`)
    intro tail hle heqFull
    refine wpModeStop_congr_pc (pc2 := pushPc + 12#64) (by simp [BitVec.add_assoc]) ?_
    let rb3 := rb2.writeReg64 .x3 ((BitVec.ofNat 32 tail).zeroExtend 64)
    have hpres3 : PreservesCalleeRegs rb rb3 :=
      hpres2.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    let rb4 := rb3.writeReg64 .x4 ((BitVec.ofNat 32 (pushed.length - tail)).zeroExtend 64)
    have hpres4 : PreservesCalleeRegs rb rb4 :=
      hpres3.trans (preservesCalleeRegs_writeReg64_caller
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hev3 : evalPureWord? (pushPc + 12#64) 0x4b030044#32 rb3 = some (pushPc + 16#64, rb4) := by
      rw [evalPureWord_sub_w4_w2_w3]
      have hx2_3 : rb3.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 := by
        simp [rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      have hx3_3 : rb3.readReg64 .x3 = (BitVec.ofNat 32 tail).zeroExtend 64 := by
        simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      rw [hx2_3, hx3_3, truncate32_zeroExtend64, truncate32_zeroExtend64,
        spsc_diff32_eq hk16 hle (Nat.le_of_eq heqFull)]
      simp [rb4, BitVec.add_assoc]
    refine (entails_of_ac (by ac_rfl :
      iprop(erasedTrace ∗ regsOwnAt tid rb3 ∗ spscProducer γ pushed ∗
            (codeWords pushPc (spscTryPushWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
             exclMonAt tid r ∗ Φ val ∗ K)) =
      iprop(codeWords pushPc (spscTryPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
            (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
             spscProducer γ pushed ∗ Φ val ∗ K)))).trans ?_
    refine spsc_step_pure_cw (hcw 3 0x4b030044#32 rfl) (mod4_add halign (by decide)) hev3 ?_
    -- 4: LSR W4, W4, #k (evaluates to nonzero since `pushed.length - tail = 2^k`)
    let lsrVal := (BitVec.ofNat 32 (pushed.length - tail)) >>> k
    have hlsrNe : lsrVal ≠ 0#32 := by
      intro hz
      have := (spsc_lsr_zero_iff hk1 hk16 (Nat.le_of_eq heqFull)).mp hz
      omega
    let rb5 := rb4.writeReg64 .x4 (lsrVal.zeroExtend 64)
    have hpres5 : PreservesCalleeRegs rb rb5 :=
      hpres4.trans (preservesCalleeRegs_writeReg64_caller
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hev4 : evalPureWord? (pushPc + 16#64) (spscLsrWord k) rb4 = some (pushPc + 20#64, rb5) := by
      rw [evalPureWord_lsr hk1 hk16]
      have hx4_4 : (rb4.readReg64 .x4).truncate 32 = BitVec.ofNat 32 (pushed.length - tail) := by
        simp [rb4, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      rw [hx4_4]; simp [rb5, lsrVal, BitVec.add_assoc]
    refine spsc_step_pure_cw (hcw 4 (spscLsrWord k) rfl) (mod4_add halign (by decide)) hev4 ?_
    -- 5: CBNZ W4, +0x24 (taken → jumps to +0x38 = +56)
    have hev5 : evalPureWord? (pushPc + 20#64) 0x35000124#32 rb5 = some (pushPc + 56#64, rb5) := by
      rw [evalPureWord_cbnz_w4_fwd]
      have hx4_5 : (rb5.readReg64 .x4).truncate 32 = lsrVal := by
        simp [rb5, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      rw [hx4_5]; simp [hlsrNe, BitVec.add_assoc]
    refine spsc_step_pure_cw (hcw 5 0x35000124#32 rfl) (mod4_add halign (by decide)) hev5 ?_
    -- 14: MOVZ X0, #0
    let rb6 := rb5.writeReg64 .x0 0#64
    have hpres6 : PreservesCalleeRegs rb rb6 :=
      hpres5.trans (preservesCalleeRegs_writeReg64_caller (Or.inl rfl))
    have hev14 : evalPureWord? (pushPc + 56#64) 0xd2800000#32 rb5 = some (pushPc + 60#64, rb6) := by
      rw [evalPureWord_movz_x0_0]; simp [rb6, BitVec.add_assoc]
    refine spsc_step_pure_cw (hcw 14 0xd2800000#32 rfl) (mod4_add halign (by decide)) hev14 ?_
    -- 15: RET
    have hev15 : evalPureWord? (pushPc + 60#64) 0xd65f03c0#32 rb6 = some (rb.x30, rb6) := by
      rw [evalPureWord_ret, readReg64_x30, hpres6.x30_eq]
    refine spsc_step_pure_cw (hcw 15 0xd65f03c0#32 rfl) (mod4_add halign (by decide)) hev15 ?_
    have hx0_6 : rb6.x0 = 0#64 := by simp [rb6, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hDisj : iprop(spscProducer (Extra := Extra) γ pushed ∗ Φ val) ⊢
        iprop((⌜rb6.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
              (⌜rb6.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)) :=
      (pure_intro_sep hx0_6 .rfl).trans BI.or_intro_r
    refine (entails_of_ac (by ac_rfl :
      iprop(codeWords pushPc (spscTryPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
            (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
             spscProducer γ pushed ∗ Φ val ∗ K)) =
      iprop((K ∗ regsOwnAt tid rb6 ∗ exclMonAt tid r ∗ (spscProducer γ pushed ∗ Φ val)) ∗
            (codeWords pushPc (spscTryPushWords k) ∗ erasedTrace ∗
             inv N.mask (spscRingInv ringAddr k γ Φ))))).trans ?_
    refine BI.sep_elim_left.trans ?_
    refine (BI.sep_mono ((BI.forall_elim rb6).trans (BI.forall_elim r))
      (BI.sep_mono_right (BI.sep_mono_right hDisj))).trans ?_
    refine (pure_intro_sep hpres6 .rfl).trans ?_
    refine (entails_of_ac (by ac_rfl :
      iprop(⌜PreservesCalleeRegs rb rb6⌝ ∗
            ((⌜PreservesCalleeRegs rb rb6⌝ -∗ regsOwnAt tid rb6 -∗ exclMonAt tid r -∗
              ((⌜rb6.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
               (⌜rb6.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)) -∗
              wpModeStop m prog stop tid E rb.x30) ∗
             regsOwnAt tid rb6 ∗ exclMonAt tid r ∗
             ((⌜rb6.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
              (⌜rb6.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)))) =
      iprop(((⌜PreservesCalleeRegs rb rb6⌝ -∗ regsOwnAt tid rb6 -∗ exclMonAt tid r -∗
              ((⌜rb6.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
               (⌜rb6.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val)) -∗
              wpModeStop m prog stop tid E rb.x30) ∗
             ⌜PreservesCalleeRegs rb rb6⌝) ∗
            regsOwnAt tid rb6 ∗ exclMonAt tid r ∗
            ((⌜rb6.x0 = 1#64⌝ ∗ spscProducer γ (pushed ++ [val])) ∨
             (⌜rb6.x0 = 0#64⌝ ∗ spscProducer γ pushed ∗ Φ val))))).trans ?_
    refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    exact BI.wand_elim .rfl

/-- Shared mode-polymorphic body of `spsc_try_pop` starting at `popPc + 4` right after the
    initial `LDR W2, [X0, #4]` (returning `▷ Φ rb'.x1` alongside an arbitrary frame `R`).
    Reused by `spsc_try_pop_later`, `spsc_try_pop_timeless`, `spsc_try_pop_lc`, and `spsc_try_pop`. -/
private theorem spsc_try_pop_after_ldr {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr popPc : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {popped : List (BitVec 64)} {rb rb1 : MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    (halign : popPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (hring : ringAddr.toNat % 8 = 0) (hγaddr : γ.ringAddr = ringAddr)
    (hpres1 : PreservesCalleeRegs rb rb1)
    (hx0 : rb1.readReg64 .x0 = ringAddr)
    (hx2 : rb1.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64) :
    iprop(codeWords popPc (spscTryPopWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗ erasedTrace ∗
          regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ R ∗
          (∀ (rb' : MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ R -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ ▷ Φ rb'.x1) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E (popPc + 4#64) := by
  let K : MtIPropFor Extra := iprop(∀ (rb' : MachineRegs) (r' : ExclRes),
    ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ R -∗
    ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ ▷ Φ rb'.x1) ∨
     (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
    wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords popPc (spscTryPopWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗ erasedTrace ∗
          regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ R ∗ K) ⊢
      wpModeStop m prog stop tid E (popPc + 4#64)
  have hcw : ∀ i w, (spscTryPopWords k)[i]? = some w →
      codeWords (Extra := Extra) popPc (spscTryPopWords k) ⊢
        codeWord (popPc + BitVec.ofNat 64 (4 * i)) w :=
    fun i w h => codeWords_lookup i h rfl
  -- 1: LDAR W3, [X0] inside invariant
  refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left (hcw 1 0x88dffc03#32 rfl)))
    (BI.sep_mono_left dup_pers)).trans ?_
  refine (entails_of_ac (by ac_rfl :
    iprop((codeWord (popPc + 4#64) 0x88dffc03#32 ∗ codeWords popPc (spscTryPopWords k)) ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
          erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ R ∗ K) =
    iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          codeWord (popPc + 4#64) 0x88dffc03#32 ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
          spscConsumer γ popped ∗
          (codeWords popPc (spscTryPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
           exclMonAt tid r ∗ R ∗ K)))).trans ?_
  refine spsc_step_cons_ldar_head (mod4_add halign (by decide)) hsub hring hx0 ?_ ?_
  · -- Branch A: non-empty (`popped.length < head`)
    intro head hlt hCap v
    refine wpModeStop_congr_pc (pc2 := popPc + 8#64) (by simp [BitVec.add_assoc]) ?_
    let rb2 := rb1.writeReg64 .x3 ((BitVec.ofNat 32 head).zeroExtend 64)
    have hpres2 : PreservesCalleeRegs rb rb2 :=
      hpres1.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    let rb3 := rb2.writeReg64 .x4 ((BitVec.ofNat 32 (head - popped.length)).zeroExtend 64)
    have hpres3 : PreservesCalleeRegs rb rb3 :=
      hpres2.trans (preservesCalleeRegs_writeReg64_caller
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hev2 : evalPureWord? (popPc + 8#64) 0x4b020064#32 rb2 = some (popPc + 12#64, rb3) := by
      rw [evalPureWord_sub_w4_w3_w2]
      have hx3_2 : rb2.readReg64 .x3 = (BitVec.ofNat 32 head).zeroExtend 64 := by
        simp [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      have hx2_2 : rb2.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
        simpa [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr] using hx2
      rw [hx3_2, hx2_2, truncate32_zeroExtend64, truncate32_zeroExtend64,
        spsc_diff32_eq hk16 (Nat.le_of_lt hlt) hCap]
      simp [rb3, BitVec.add_assoc]
    refine (entails_of_ac (by ac_rfl :
      iprop(erasedTrace ∗ regsOwnAt tid rb2 ∗ spscConsMid γ popped v ∗
            ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗
            (codeWords popPc (spscTryPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
             exclMonAt tid r ∗ R ∗ K)) =
      iprop(codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
            (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscConsMid γ popped v ∗
             ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R ∗ K)))).trans ?_
    refine spsc_step_pure_cw (hcw 2 0x4b020064#32 rfl) (mod4_add halign (by decide)) hev2 ?_
    -- 3: CBZ W4, +0x28 (not taken since `0 < head - popped.length ≤ 2^k ≤ 65536 < 2^32`)
    have hdiffNe : BitVec.ofNat 32 (head - popped.length) ≠ 0#32 := by
      intro hz
      have h1 := congrArg BitVec.toNat hz
      have hlt32 : head - popped.length < 2 ^ 32 :=
        Nat.lt_of_le_of_lt hCap (Nat.lt_of_le_of_lt (cap_le_65536 hk16) (by omega))
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at h1
      omega
    have hev3 : evalPureWord? (popPc + 12#64) 0x34000144#32 rb3 = some (popPc + 16#64, rb3) := by
      rw [evalPureWord_cbz_w4_fwd]
      have hx4_3 : (rb3.readReg64 .x4).truncate 32 = BitVec.ofNat 32 (head - popped.length) := by
        simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      rw [hx4_3]; simp [hdiffNe, BitVec.add_assoc]
    refine spsc_step_pure_cw (hcw 3 0x34000144#32 rfl) (mod4_add halign (by decide)) hev3 ?_
    -- 4..10: Shared pop commit tail
    have hx0_3 : rb3.readReg64 .x0 = ringAddr := by
      simpa [rb3, rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr] using hx0
    have hx2_3 : rb3.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
      simpa [rb3, rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr] using hx2
    refine (entails_of_ac (by ac_rfl :
      iprop(codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
            (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscConsMid γ popped v ∗
             ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ R ∗ K)) =
      iprop(codeWords popPc (spscTryPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
            erasedTrace ∗ regsOwnAt tid rb3 ∗ exclMonAt tid r ∗ spscConsMid γ popped v ∗
            ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ (R ∗ K)))).trans ?_
    refine spsc_pop_commit (pc4 := popPc + 16#64) (mod4_add halign (by decide)) hsub hk1 hk16
      hring hγaddr hx0_3 hx2_3
      (hcw 4 (spscUbfxWord k) rfl)
      (by simpa [BitVec.add_assoc] using hcw 5 0x91002006#32 rfl)
      (by simpa [BitVec.add_assoc] using hcw 6 0x8b050cc6#32 rfl)
      (by simpa [BitVec.add_assoc] using hcw 7 0xf94000c1#32 rfl)
      (by simpa [BitVec.add_assoc] using hcw 8 0x11000442#32 rfl)
      (by simpa [BitVec.add_assoc] using hcw 9 0x91001007#32 rfl)
      (by simpa [BitVec.add_assoc] using hcw 10 0x889ffce2#32 rfl) ?_
    intro rb4 hpres34 hx1_4
    refine wpModeStop_congr_pc (pc2 := popPc + 44#64) (by simp [BitVec.add_assoc]) ?_
    -- 11: MOVZ X0, #1
    let rb5 := rb4.writeReg64 .x0 1#64
    have hpres5 : PreservesCalleeRegs rb rb5 :=
      (hpres3.trans hpres34).trans (preservesCalleeRegs_writeReg64_caller (Or.inl rfl))
    have hev11 : evalPureWord? (popPc + 44#64) 0xd2800020#32 rb4 = some (popPc + 48#64, rb5) := by
      rw [evalPureWord_movz_x0_1]; simp [rb5, BitVec.add_assoc]
    refine spsc_step_pure_cw (hcw 11 0xd2800020#32 rfl) (mod4_add halign (by decide)) hev11 ?_
    -- 12: RET
    have hev12 : evalPureWord? (popPc + 48#64) 0xd65f03c0#32 rb5 = some (rb.x30, rb5) := by
      rw [evalPureWord_ret, readReg64_x30, hpres5.x30_eq]
    refine spsc_step_pure_cw (hcw 12 0xd65f03c0#32 rfl) (mod4_add halign (by decide)) hev12 ?_
    have hx0_5 : rb5.x0 = 1#64 := by simp [rb5, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hx1_5 : rb5.x1 = v := by simpa [rb5, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx1_4
    have hDisj : iprop(spscConsumer (Extra := Extra) γ (popped ++ [v]) ∗ ▷ Φ v) ⊢
        iprop((⌜rb5.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb5.x1]) ∗ ▷ Φ rb5.x1) ∨
              (⌜rb5.x0 = 0#64⌝ ∗ spscConsumer γ popped)) := by
      rw [hx1_5]
      exact (pure_intro_sep hx0_5 .rfl).trans BI.or_intro_l
    refine (entails_of_ac (by ac_rfl :
      iprop(codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb5 ∗
            exclMonAt tid none ∗ spscConsumer γ (popped ++ [v]) ∗ ▷ Φ v ∗ (R ∗ K)) =
      iprop((K ∗ regsOwnAt tid rb5 ∗ exclMonAt tid none ∗ R ∗
             (spscConsumer γ (popped ++ [v]) ∗ ▷ Φ v)) ∗
            (codeWords popPc (spscTryPopWords k) ∗ erasedTrace)))).trans ?_
    refine BI.sep_elim_left.trans ?_
    refine (BI.sep_mono ((BI.forall_elim rb5).trans (BI.forall_elim (none : ExclRes)))
      (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right hDisj)))).trans ?_
    refine (pure_intro_sep hpres5 .rfl).trans ?_
    refine (entails_of_ac (by ac_rfl :
      iprop(⌜PreservesCalleeRegs rb rb5⌝ ∗
            ((⌜PreservesCalleeRegs rb rb5⌝ -∗ regsOwnAt tid rb5 -∗ exclMonAt tid none -∗ R -∗
              ((⌜rb5.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb5.x1]) ∗ ▷ Φ rb5.x1) ∨
               (⌜rb5.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
              wpModeStop m prog stop tid E rb.x30) ∗
             regsOwnAt tid rb5 ∗ exclMonAt tid none ∗ R ∗
             ((⌜rb5.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb5.x1]) ∗ ▷ Φ rb5.x1) ∨
              (⌜rb5.x0 = 0#64⌝ ∗ spscConsumer γ popped)))) =
      iprop(((⌜PreservesCalleeRegs rb rb5⌝ -∗ regsOwnAt tid rb5 -∗ exclMonAt tid none -∗ R -∗
              ((⌜rb5.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb5.x1]) ∗ ▷ Φ rb5.x1) ∨
               (⌜rb5.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
              wpModeStop m prog stop tid E rb.x30) ∗
             ⌜PreservesCalleeRegs rb rb5⌝) ∗
            regsOwnAt tid rb5 ∗ exclMonAt tid none ∗ R ∗
            ((⌜rb5.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb5.x1]) ∗ ▷ Φ rb5.x1) ∨
             (⌜rb5.x0 = 0#64⌝ ∗ spscConsumer γ popped))))).trans ?_
    refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    exact BI.wand_elim .rfl
  · -- Branch B: empty (`head = popped.length`)
    refine wpModeStop_congr_pc (pc2 := popPc + 8#64) (by simp [BitVec.add_assoc]) ?_
    let rb2 := rb1.writeReg64 .x3 ((BitVec.ofNat 32 popped.length).zeroExtend 64)
    have hpres2 : PreservesCalleeRegs rb rb2 :=
      hpres1.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    let rb3 := rb2.writeReg64 .x4 0#64
    have hpres3 : PreservesCalleeRegs rb rb3 :=
      hpres2.trans (preservesCalleeRegs_writeReg64_caller
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hev2 : evalPureWord? (popPc + 8#64) 0x4b020064#32 rb2 = some (popPc + 12#64, rb3) := by
      rw [evalPureWord_sub_w4_w3_w2]
      have hx3_2 : rb2.readReg64 .x3 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
        simp [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      have hx2_2 : rb2.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
        simpa [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr] using hx2
      rw [hx3_2, hx2_2, truncate32_zeroExtend64, BitVec.sub_self]
      simp [rb3, BitVec.add_assoc, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 by decide]
    refine (entails_of_ac (by ac_rfl :
      iprop(erasedTrace ∗ regsOwnAt tid rb2 ∗ spscConsumer γ popped ∗
            (codeWords popPc (spscTryPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
             exclMonAt tid r ∗ R ∗ K)) =
      iprop(codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
            (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
             spscConsumer γ popped ∗ R ∗ K)))).trans ?_
    refine spsc_step_pure_cw (hcw 2 0x4b020064#32 rfl) (mod4_add halign (by decide)) hev2 ?_
    -- 3: CBZ W4, +0x28 (taken → jumps to +0x34 = +52)
    have hev3 : evalPureWord? (popPc + 12#64) 0x34000144#32 rb3 = some (popPc + 52#64, rb3) := by
      rw [evalPureWord_cbz_w4_fwd]
      have hx4_3 : (rb3.readReg64 .x4).truncate 32 = 0#32 := by
        simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr]
      rw [hx4_3]; simp [BitVec.add_assoc]
    refine spsc_step_pure_cw (hcw 3 0x34000144#32 rfl) (mod4_add halign (by decide)) hev3 ?_
    -- 13: MOVZ X0, #0
    let rb4 := rb3.writeReg64 .x0 0#64
    have hpres4 : PreservesCalleeRegs rb rb4 :=
      hpres3.trans (preservesCalleeRegs_writeReg64_caller (Or.inl rfl))
    have hev13 : evalPureWord? (popPc + 52#64) 0xd2800000#32 rb3 = some (popPc + 56#64, rb4) := by
      rw [evalPureWord_movz_x0_0]; simp [rb4, BitVec.add_assoc]
    refine spsc_step_pure_cw (hcw 13 0xd2800000#32 rfl) (mod4_add halign (by decide)) hev13 ?_
    -- 14: RET
    have hev14 : evalPureWord? (popPc + 56#64) 0xd65f03c0#32 rb4 = some (rb.x30, rb4) := by
      rw [evalPureWord_ret, readReg64_x30, hpres4.x30_eq]
    refine spsc_step_pure_cw (hcw 14 0xd65f03c0#32 rfl) (mod4_add halign (by decide)) hev14 ?_
    have hx0_4 : rb4.x0 = 0#64 := by simp [rb4, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hDisj : spscConsumer (Extra := Extra) γ popped ⊢
        iprop((⌜rb4.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb4.x1]) ∗ ▷ Φ rb4.x1) ∨
              (⌜rb4.x0 = 0#64⌝ ∗ spscConsumer γ popped)) :=
      (pure_intro_sep hx0_4 .rfl).trans BI.or_intro_r
    refine (entails_of_ac (by ac_rfl :
      iprop(codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb4 ∗
            (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
             spscConsumer γ popped ∗ R ∗ K)) =
      iprop((K ∗ regsOwnAt tid rb4 ∗ exclMonAt tid r ∗ R ∗ spscConsumer γ popped) ∗
            (codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗
             inv N.mask (spscRingInv ringAddr k γ Φ))))).trans ?_
    refine BI.sep_elim_left.trans ?_
    refine (BI.sep_mono ((BI.forall_elim rb4).trans (BI.forall_elim r))
      (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right hDisj)))).trans ?_
    refine (pure_intro_sep hpres4 .rfl).trans ?_
    refine (entails_of_ac (by ac_rfl :
      iprop(⌜PreservesCalleeRegs rb rb4⌝ ∗
            ((⌜PreservesCalleeRegs rb rb4⌝ -∗ regsOwnAt tid rb4 -∗ exclMonAt tid r -∗ R -∗
              ((⌜rb4.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb4.x1]) ∗ ▷ Φ rb4.x1) ∨
               (⌜rb4.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
              wpModeStop m prog stop tid E rb.x30) ∗
             regsOwnAt tid rb4 ∗ exclMonAt tid r ∗ R ∗
             ((⌜rb4.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb4.x1]) ∗ ▷ Φ rb4.x1) ∨
              (⌜rb4.x0 = 0#64⌝ ∗ spscConsumer γ popped)))) =
      iprop(((⌜PreservesCalleeRegs rb rb4⌝ -∗ regsOwnAt tid rb4 -∗ exclMonAt tid r -∗ R -∗
              ((⌜rb4.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb4.x1]) ∗ ▷ Φ rb4.x1) ∨
               (⌜rb4.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
              wpModeStop m prog stop tid E rb.x30) ∗
             ⌜PreservesCalleeRegs rb rb4⌝) ∗
            regsOwnAt tid rb4 ∗ exclMonAt tid r ∗ R ∗
            ((⌜rb4.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb4.x1]) ∗ ▷ Φ rb4.x1) ∨
             (⌜rb4.x0 = 0#64⌝ ∗ spscConsumer γ popped))))).trans ?_
    refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
    exact BI.wand_elim .rfl

/-- Lock-free, wait-free `spsc_try_pop` (`spscTryPopWords k`), mode-polymorphic over
    `m : WpMode` (both `.tot` and `.div`) and arbitrary (possibly non-timeless) `Φ`,
    delivering `▷ Φ rb'.x1` on success. -/
public theorem spsc_try_pop_later {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr popPc : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {popped : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = ringAddr) :
    iprop(codeWords popPc (spscTryPopWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗
          (∀ (rb' : MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ ▷ Φ rb'.x1) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E popPc := by
  let K : MtIPropFor Extra := iprop(∀ (rb' : MachineRegs) (r' : ExclRes),
    ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
    ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ ▷ Φ rb'.x1) ∨
     (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
    wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords popPc (spscTryPopWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ K) ⊢
      wpModeStop m prog stop tid E popPc
  unfold isSpscRing
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords popPc (spscTryPopWords k) ∗
          (⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
            ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
           inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ K) =
    iprop(⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
           ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
          codeWords popPc (spscTryPopWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ K))).trans ?_
  refine pure_elim_sep_l fun ⟨hγaddr, hk1, hk16, hring, _⟩ => ?_
  have hcw0 : codeWords (Extra := Extra) popPc (spscTryPopWords k) ⊢ codeWord popPc 0xb9400402#32 := by
    simpa using codeWords_lookup (Extra := Extra) (pc := popPc) (ws := spscTryPopWords k)
      (addr := popPc) 0 rfl (by simp)
  have hdecLdr : Arm64.decode 0xb9400402#32 = some (.ldr .W32 .W32 false .x2 (.Offset .x0 4#64)) := by
    decide +kernel
  unfold spscConsumer; rw [hγaddr]
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords popPc (spscTryPopWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ∗ K) =
    iprop(codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗ K)))).trans ?_
  refine spsc_step_ldr32_cw hcw0 halign hdecLdr (by decide) (by rw [readReg64_x0, hx0]) ?_
  let rb1 := rb.writeReg64 .x2 ((BitVec.ofNat 32 popped.length).zeroExtend 64)
  have hpres1 : PreservesCalleeRegs rb rb1 :=
    preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl)))
  have hx0_1 : rb1.readReg64 .x0 = ringAddr := by
    simpa [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr] using hx0
  have hx2_1 : rb1.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
    simp [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr]
  have hKlift : K ⊢ iprop(∀ (rb' : MachineRegs) (r' : ExclRes),
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ iprop(emp) -∗
      ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ ▷ Φ rb'.x1) ∨
       (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
      wpModeStop m prog stop tid E rb.x30) := by
    refine BI.forall_intro fun rb' => BI.forall_intro fun r' => ?_
    refine ((BI.forall_elim rb').trans (BI.forall_elim r')).trans ?_
    refine BI.wand_intro_left (BI.wand_elim_right.trans ?_)
    refine BI.wand_intro_left (BI.wand_elim_right.trans ?_)
    refine BI.wand_intro_left (BI.wand_elim_right.trans ?_)
    refine BI.wand_intro_left (BI.emp_sep.mp.trans ?_)
    exact .rfl
  refine (BI.sep_emp.mpr).trans ?_
  refine (entails_of_ac (by unfold spscConsumer; rw [hγaddr]; ac_rfl :
    iprop((codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗
           (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
            ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗ K)) ∗
          emp) =
    iprop(codeWords popPc (spscTryPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗
          emp ∗ K))).trans ?_
  refine (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right hKlift))))))).trans ?_
  exact spsc_try_pop_after_ldr (R := iprop(emp)) halign hsub hk1 hk16 hring hγaddr hpres1 hx0_1 hx2_1

/-- Mode-polymorphic `spsc_try_pop` for timeless payload ownership (`[∀ v, Timeless (Φ v)]`),
    delivering `Φ rb'.x1` directly (without `▷`) in both `.tot` and `.div`. -/
public theorem spsc_try_pop_timeless {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr popPc : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (Φ v)]
    {popped : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = ringAddr) :
    iprop(codeWords popPc (spscTryPopWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗
          (∀ (rb' : MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E popPc := by
  refine (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right ?_)))))).trans
    (spsc_try_pop_later halign hsub hx0)
  refine BI.forall_intro fun rb' => BI.forall_intro fun r' => ?_
  refine ((BI.forall_elim rb').trans (BI.forall_elim r')).trans ?_
  refine BI.wand_intro_left (BI.wand_elim_right.trans ?_)
  refine BI.wand_intro_left (BI.wand_elim_right.trans ?_)
  refine BI.wand_intro_left (BI.wand_elim_right.trans ?_)
  refine BI.wand_intro_left ?_
  refine ((BI.sep_or_right (PROP := MtIPropFor Extra)).mp).trans (BI.or_elim ?_ ?_)
  · refine wpModeStop_fupd_step
      (A := iprop(▷ Φ rb'.x1)) (B := Φ rb'.x1)
      (R := iprop(⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗
        (((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
          (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗ wpModeStop m prog stop tid E rb.x30)))
      (MtIris.fupd_timeless (E := E)) (entails_of_ac (by ac_rfl)) ?_
    refine (entails_of_ac (by ac_rfl :
      iprop(Φ rb'.x1 ∗ ⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗
        (((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
          (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗ wpModeStop m prog stop tid E rb.x30)) =
      iprop((((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
              (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗ wpModeStop m prog stop tid E rb.x30) ∗
            (⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1)))).trans ?_
    exact (BI.sep_mono_right BI.or_intro_l).trans (BI.wand_elim .rfl)
  · exact (BI.sep_mono_left BI.or_intro_r).trans BI.wand_elim_right

/-- Mode-polymorphic `spsc_try_pop` for arbitrary (possibly non-timeless) `Φ`, spending one
    supplied later credit `£ 1` to strip `▷` from `Φ rb'.x1` in both `.tot` and `.div`. -/
public theorem spsc_try_pop_lc {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr popPc : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {popped : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = ringAddr) :
    iprop(codeWords popPc (spscTryPopWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗
          (£ 1 : MtIPropFor Extra) ∗
          (∀ (rb' : MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E popPc := by
  have hlc : iprop((£ 1 : MtIPropFor Extra) ∗
      (∀ (rb' : MachineRegs) (r' : ExclRes),
        ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
        ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
         (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
        wpModeStop m prog stop tid E rb.x30)) ⊢
      iprop(∀ (rb' : MachineRegs) (r' : ExclRes),
        ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
        ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ ▷ Φ rb'.x1) ∨
         (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
        wpModeStop m prog stop tid E rb.x30) := by
    refine BI.forall_intro fun rb' => BI.forall_intro fun r' => ?_
    let Post : MtIPropFor Extra :=
      iprop(((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
            wpModeStop m prog stop tid E rb.x30)
    refine (BI.sep_mono_right ((BI.forall_elim rb').trans (BI.forall_elim r'))).trans ?_
    refine BI.wand_intro_left ?_
    refine (entails_of_ac (by ac_rfl :
      iprop(⌜PreservesCalleeRegs rb rb'⌝ ∗ (£ 1 : MtIPropFor Extra) ∗
        (⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ Post)) =
      iprop((£ 1 : MtIPropFor Extra) ∗
        ((⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ Post) ∗
         ⌜PreservesCalleeRegs rb rb'⌝)))).trans ?_
    refine (BI.sep_mono_right (BI.wand_elim .rfl)).trans ?_
    refine BI.wand_intro_left ?_
    refine (entails_of_ac (by ac_rfl :
      iprop(regsOwnAt tid rb' ∗ (£ 1 : MtIPropFor Extra) ∗
        (regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ Post)) =
      iprop((£ 1 : MtIPropFor Extra) ∗
        ((regsOwnAt tid rb' -∗ exclMonAt tid r' -∗ Post) ∗ regsOwnAt tid rb')))).trans ?_
    refine (BI.sep_mono_right (BI.wand_elim .rfl)).trans ?_
    refine BI.wand_intro_left ?_
    refine (entails_of_ac (by ac_rfl :
      iprop(exclMonAt tid r' ∗ (£ 1 : MtIPropFor Extra) ∗ (exclMonAt tid r' -∗ Post)) =
      iprop((£ 1 : MtIPropFor Extra) ∗ ((exclMonAt tid r' -∗ Post) ∗ exclMonAt tid r')))).trans ?_
    refine (BI.sep_mono_right (BI.wand_elim .rfl)).trans ?_
    refine BI.wand_intro_left ?_
    refine ((BI.sep_or_right (PROP := MtIPropFor Extra)).mp).trans (BI.or_elim ?_ ?_)
    · refine wpModeStop_fupd_step
        (A := iprop((£ 1 : MtIPropFor Extra) ∗ ▷ Φ rb'.x1)) (B := Φ rb'.x1)
        (R := iprop(⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Post))
        (lc_elim_later_entails E (Φ rb'.x1)) (entails_of_ac (by ac_rfl)) ?_
      refine (entails_of_ac (by ac_rfl :
        iprop(Φ rb'.x1 ∗ ⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Post) =
        iprop(Post ∗ (⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1)))).trans ?_
      exact (BI.sep_mono_right BI.or_intro_l).trans (BI.wand_elim .rfl)
    · refine (entails_of_ac (by ac_rfl :
        iprop((⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped) ∗ (£ 1 : MtIPropFor Extra) ∗ Post) =
        iprop((Post ∗ (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) ∗
              (£ 1 : MtIPropFor Extra)))).trans ?_
      exact BI.sep_elim_left.trans ((BI.sep_mono_right BI.or_intro_r).trans (BI.wand_elim .rfl))
  refine (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right hlc)))))).trans ?_
  exact spsc_try_pop_later halign hsub hx0

/-- Lock-free `spsc_try_pop` (`spscTryPopWords k`) in `.div` (`wpStop`) for arbitrary
    (possibly non-timeless) `Φ` with ZERO extra preconditions: mints `£ 1` on the initial
    `LDR W2, [X0, #4]` step and strips `▷` from `Φ rb'.x1` automatically. -/
public theorem spsc_try_pop {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr popPc : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {popped : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = ringAddr) :
    iprop(codeWords popPc (spscTryPopWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗
          (∀ (rb' : MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E popPc := by
  let K : MtIPropFor Extra := iprop(∀ (rb' : MachineRegs) (r' : ExclRes),
    ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
    ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
     (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
    wpStop prog stop tid E rb.x30)
  change iprop(codeWords popPc (spscTryPopWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ K) ⊢
      wpStop prog stop tid E popPc
  unfold isSpscRing
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords popPc (spscTryPopWords k) ∗
          (⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
            ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
           inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ K) =
    iprop(⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
           ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
          codeWords popPc (spscTryPopWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ K))).trans ?_
  refine pure_elim_sep_l fun ⟨hγaddr, hk1, hk16, hring, _⟩ => ?_
  have hcw0 : codeWords (Extra := Extra) popPc (spscTryPopWords k) ⊢ codeWord popPc 0xb9400402#32 := by
    simpa using codeWords_lookup (Extra := Extra) (pc := popPc) (ws := spscTryPopWords k)
      (addr := popPc) 0 rfl (by simp)
  have hdecLdr : Arm64.decode 0xb9400402#32 = some (.ldr .W32 .W32 false .x2 (.Offset .x0 4#64)) := by
    decide +kernel
  have hldr := wpOneStep_ldr32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := popPc) (ea := ringAddr + 4#64)
    (off := 4#64) (word := 0xb9400402#32) (v := BitVec.ofNat 32 popped.length)
    (rn := .x0) (rt := .x2) (dq := .own Qp.threeQuarters) (rb := rb)
    halign hdecLdr (by decide) (by rw [readReg64_x0, hx0])
  rw [writeReg_W32_zeroExtend64] at hldr
  unfold spscConsumer; rw [hγaddr]
  refine wpStop_step_run_lc
    (R := iprop(codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗
                inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
                ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗ K))
    hldr ?_ ?_
  · refine (entails_of_ac (by ac_rfl :
      iprop(codeWords popPc (spscTryPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            (ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗
             ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ∗ K) =
      iprop(codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗
            regsOwnAt tid rb ∗
            ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗
            inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
            ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗ K))).trans ?_
    refine (BI.sep_mono (dup_pers.trans (BI.sep_mono_left hcw0))
      (BI.sep_mono_left dup_pers)).trans ?_
    exact entails_of_ac (by ac_rfl)
  let rb1 := rb.writeReg64 .x2 ((BitVec.ofNat 32 popped.length).zeroExtend 64)
  have hpres1 : PreservesCalleeRegs rb rb1 :=
    preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl)))
  have hx0_1 : rb1.readReg64 .x0 = ringAddr := by
    simpa [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr] using hx0
  have hx2_1 : rb1.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
    simp [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
      MachineRegs.writeGpr]
  have hKlift : K ⊢ iprop(∀ (rb' : MachineRegs) (r' : ExclRes),
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
      (£ 1 : MtIPropFor Extra) -∗
      ((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ ▷ Φ rb'.x1) ∨
       (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗
      wpModeStop .div prog stop tid E rb.x30) := by
    refine BI.forall_intro fun rb' => BI.forall_intro fun r' => ?_
    refine ((BI.forall_elim rb').trans (BI.forall_elim r')).trans ?_
    refine BI.wand_intro_left (BI.wand_elim_right.trans ?_)
    refine BI.wand_intro_left (BI.wand_elim_right.trans ?_)
    refine BI.wand_intro_left (BI.wand_elim_right.trans ?_)
    refine BI.wand_intro_left (BI.wand_intro_left ?_)
    refine ((BI.sep_or_right (PROP := MtIPropFor Extra)).mp).trans (BI.or_elim ?_ ?_)
    · refine wpModeStop_fupd_step
        (A := iprop((£ 1 : MtIPropFor Extra) ∗ ▷ Φ rb'.x1)) (B := Φ rb'.x1)
        (R := iprop(⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗
          (((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
            (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗ wpStop prog stop tid E rb.x30)))
        (lc_elim_later_entails E (Φ rb'.x1)) (entails_of_ac (by ac_rfl)) ?_
      refine (entails_of_ac (by ac_rfl :
        iprop(Φ rb'.x1 ∗ ⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗
          (((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
            (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗ wpStop prog stop tid E rb.x30)) =
        iprop((((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
                (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗ wpStop prog stop tid E rb.x30) ∗
              (⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1)))).trans ?_
      rw [wpModeStop_div]
      exact (BI.sep_mono_right BI.or_intro_l).trans (BI.wand_elim .rfl)
    · refine (entails_of_ac (by ac_rfl :
        iprop((⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped) ∗ (£ 1 : MtIPropFor Extra) ∗
          (((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
            (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗ wpStop prog stop tid E rb.x30)) =
        iprop(((((⌜rb'.x0 = 1#64⌝ ∗ spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1) ∨
                 (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) -∗ wpStop prog stop tid E rb.x30) ∗
               (⌜rb'.x0 = 0#64⌝ ∗ spscConsumer γ popped)) ∗
              (£ 1 : MtIPropFor Extra)))).trans ?_
      rw [wpModeStop_div]
      exact BI.sep_elim_left.trans ((BI.sep_mono_right BI.or_intro_r).trans (BI.wand_elim .rfl))
  refine (entails_of_ac (by unfold spscConsumer; rw [hγaddr]; ac_rfl :
    iprop((£ 1 : MtIPropFor Extra) ∗
          (regsOwnAt tid rb1 ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ∗
          codeWords popPc (spscTryPopWords k) ∗ erasedTrace ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
          ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗ K) =
    iprop(codeWords popPc (spscTryPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗
          (£ 1 : MtIPropFor Extra) ∗ K))).trans ?_
  refine (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right hKlift))))))).trans ?_
  rw [← wpModeStop_div]
  exact spsc_try_pop_after_ldr (m := .div) (R := iprop((£ 1 : MtIPropFor Extra)))
    halign hsub hk1 hk16 hring hγaddr hpres1 hx0_1 hx2_1

/-! ### Blocking / Spinning Lock-Free Operations (`spsc_push` & `spsc_pop`) -/

/-- Spinning lock-free `spsc_push` (`spscPushWords k`) in `.div` (`wpStop`), proved by Löb
    induction for arbitrary (possibly non-timeless) `Φ`: loops until a slot is free, writes
    `val`, publishes `head + 1` via `STLR`, and returns to `rb.x30`. -/
public theorem spsc_push {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr pushPc val : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {pushed : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (halign : pushPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = ringAddr) (hx1 : rb.x1 = val) :
    iprop(codeWords pushPc (spscPushWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          spscProducer γ pushed ∗ Φ val ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            spscProducer γ (pushed ++ [val]) -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E pushPc := by
  let K : MtIPropFor Extra := iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
    regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spscProducer γ (pushed ++ [val]) -∗
    wpStop prog stop tid E rb.x30)
  change iprop(codeWords pushPc (spscPushWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscProducer γ pushed ∗ Φ val ∗ K) ⊢
      wpStop prog stop tid E pushPc
  unfold isSpscRing
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords pushPc (spscPushWords k) ∗
          (⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
            ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
           inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscProducer γ pushed ∗ Φ val ∗ K) =
    iprop(⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
           ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
          codeWords pushPc (spscPushWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscProducer γ pushed ∗ Φ val ∗ K))).trans ?_
  refine pure_elim_sep_l fun ⟨hγaddr, hk1, hk16, hring, _⟩ => ?_
  have hcw : ∀ i w, (spscPushWords k)[i]? = some w →
      codeWords (Extra := Extra) pushPc (spscPushWords k) ⊢
        codeWord (pushPc + BitVec.ofNat 64 (4 * i)) w :=
    fun i w h => codeWords_lookup i h rfl
  have hcw0 : codeWords (Extra := Extra) pushPc (spscPushWords k) ⊢ codeWord pushPc 0xb9400002#32 := by
    simpa using hcw 0 0xb9400002#32 rfl
  have hdecLdr : Arm64.decode 0xb9400002#32 = some (.ldr .W32 .W32 false .x2 (.Offset .x0 0#64)) := by
    decide +kernel
  unfold spscProducer; rw [hγaddr]
  rw [← wpModeStop_div]
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords pushPc (spscPushWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (ghostVar (Extra := Extra) γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
           ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length)) ∗ Φ val ∗ K) =
    iprop(codeWords pushPc (spscPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           ghostVar γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
           Φ val ∗ K)))).trans ?_
  refine spsc_step_ldr32_cw (m := .div) hcw0 halign hdecLdr (by decide) (by simp [readReg64_x0, hx0]) ?_
  let rb1 := rb.writeReg64 .x2 ((BitVec.ofNat 32 pushed.length).zeroExtend 64)
  have hpres1 : PreservesCalleeRegs rb rb1 :=
    preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl)))
  let rb2 := rb1.writeReg64 .x7 (ringAddr + 4#64)
  have hpres2 : PreservesCalleeRegs rb rb2 :=
    hpres1.trans (preservesCalleeRegs_writeReg64_caller
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  have hev1 : evalPureWord? (pushPc + 4#64) 0x91001007#32 rb1 = some (pushPc + 8#64, rb2) := by
    rw [evalPureWord_add_x7_x0_4]
    have hx0_1 : rb1.readReg64 .x0 = ringAddr := by
      simpa [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
        MachineRegs.writeGpr] using hx0
    rw [hx0_1]; simp [rb2, BitVec.add_assoc]
  refine spsc_step_pure_cw (m := .div) (hcw 1 0x91001007#32 rfl) (mod4_add halign (by decide)) hev1 ?_
  -- Löb induction on the spin loop at `pushPc + 8#64`
  let LoopP : MtIPropFor Extra := iprop(∀ rbL : MachineRegs,
    ⌜PreservesCalleeRegs rb rbL ∧ rbL.readReg64 .x0 = ringAddr ∧ rbL.readReg64 .x1 = val ∧
     rbL.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 ∧
     rbL.readReg64 .x7 = ringAddr + 4#64⌝ -∗
    codeWords pushPc (spscPushWords k) -∗ inv N.mask (spscRingInv ringAddr k γ Φ) -∗
    erasedTrace -∗ regsOwnAt tid rbL -∗ exclMonAt tid r -∗ spscProducer γ pushed -∗ Φ val -∗ K -∗
    wpStop prog stop tid E (pushPc + 8#64))
  have hLoop : (iprop(emp) : MtIPropFor Extra) ⊢ LoopP := by
    refine loeb_intro ?_
    refine BI.forall_intro fun rbL => BI.wand_intro_left ?_
    refine pure_elim_sep_l fun ⟨hpresL, hx0L, hx1L, hx2L, hx7L⟩ => ?_
    refine BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left
      (BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left ?_)))))))
    refine (entails_of_ac (by ac_rfl :
      iprop(K ∗ Φ val ∗ spscProducer γ pushed ∗ exclMonAt tid r ∗ regsOwnAt tid rbL ∗
            erasedTrace ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
            codeWords pushPc (spscPushWords k) ∗ ▷ LoopP) =
      iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
            codeWords pushPc (spscPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rbL ∗
            spscProducer γ pushed ∗
            (▷ LoopP ∗ exclMonAt tid r ∗ Φ val ∗ K)))).trans ?_
    refine (BI.sep_mono dup_pers
      (BI.sep_mono_left (dup_pers.trans (BI.sep_mono_left (hcw 2 0x88dffce3#32 rfl))))).trans ?_
    refine (entails_of_ac (by ac_rfl :
      iprop((inv N.mask (spscRingInv ringAddr k γ Φ) ∗ inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
            (codeWord (pushPc + 8#64) 0x88dffce3#32 ∗ codeWords pushPc (spscPushWords k)) ∗
            erasedTrace ∗ regsOwnAt tid rbL ∗ spscProducer γ pushed ∗
            (▷ LoopP ∗ exclMonAt tid r ∗ Φ val ∗ K)) =
      iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
            codeWord (pushPc + 8#64) 0x88dffce3#32 ∗ erasedTrace ∗ regsOwnAt tid rbL ∗
            spscProducer γ pushed ∗
            (codeWords pushPc (spscPushWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
             ▷ LoopP ∗ exclMonAt tid r ∗ Φ val ∗ K)))).trans ?_
    rw [← wpModeStop_div]
    refine spsc_step_prod_ldar_tail (m := .div) (mod4_add halign (by decide)) hsub hring hx7L ?_ ?_
    · -- Non-full: commit and RET
      intro tail hle hlt
      refine wpModeStop_congr_pc (pc2 := pushPc + 12#64) (by simp [BitVec.add_assoc]) ?_
      let rb3 := rbL.writeReg64 .x3 ((BitVec.ofNat 32 tail).zeroExtend 64)
      have hpres3 : PreservesCalleeRegs rb rb3 :=
        hpresL.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      let rb4 := rb3.writeReg64 .x4 ((BitVec.ofNat 32 (pushed.length - tail)).zeroExtend 64)
      have hpres4 : PreservesCalleeRegs rb rb4 :=
        hpres3.trans (preservesCalleeRegs_writeReg64_caller
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hev3 : evalPureWord? (pushPc + 12#64) 0x4b030044#32 rb3 = some (pushPc + 16#64, rb4) := by
        rw [evalPureWord_sub_w4_w2_w3]
        have hx2_3 : rb3.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 := by
          simpa [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr] using hx2L
        have hx3_3 : rb3.readReg64 .x3 = (BitVec.ofNat 32 tail).zeroExtend 64 := by
          simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        rw [hx2_3, hx3_3, truncate32_zeroExtend64, truncate32_zeroExtend64,
          spsc_diff32_eq hk16 hle (Nat.le_of_lt hlt)]
        simp [rb4, BitVec.add_assoc]
      refine (entails_of_ac (by ac_rfl :
        iprop(erasedTrace ∗ regsOwnAt tid rb3 ∗ spscProdMid γ pushed ∗
              (∃ old : BitVec 64,
                ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
              (codeWords pushPc (spscPushWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
               ▷ LoopP ∗ exclMonAt tid r ∗ Φ val ∗ K)) =
        iprop((codeWords pushPc (spscPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
               (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscProdMid γ pushed ∗
                (∃ old : BitVec 64,
                  ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
                Φ val ∗ K)) ∗ ▷ LoopP))).trans ?_
      refine BI.sep_elim_left.trans ?_
      refine spsc_step_pure_cw (m := .div) (hcw 3 0x4b030044#32 rfl)
        (mod4_add halign (by decide)) hev3 ?_
      let rb5 := rb4.writeReg64 .x4 0#64
      have hpres5 : PreservesCalleeRegs rb rb5 :=
        hpres4.trans (preservesCalleeRegs_writeReg64_caller
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hev4 : evalPureWord? (pushPc + 16#64) (spscLsrWord k) rb4 = some (pushPc + 20#64, rb5) := by
        rw [evalPureWord_lsr hk1 hk16]
        have hx4_4 : (rb4.readReg64 .x4).truncate 32 = BitVec.ofNat 32 (pushed.length - tail) := by
          simp [rb4, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        rw [hx4_4, (spsc_lsr_zero_iff hk1 hk16 (Nat.le_of_lt hlt)).mpr hlt]
        simp [rb5, BitVec.add_assoc, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 by decide]
      refine spsc_step_pure_cw (m := .div) (hcw 4 (spscLsrWord k) rfl)
        (mod4_add halign (by decide)) hev4 ?_
      have hev5 : evalPureWord? (pushPc + 20#64) 0x35ffffa4#32 rb5 = some (pushPc + 24#64, rb5) := by
        rw [evalPureWord_cbnz_w4_back]
        have hx4_5 : (rb5.readReg64 .x4).truncate 32 = 0#32 := by
          simp [rb5, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        rw [hx4_5]; simp [BitVec.add_assoc]
      refine spsc_step_pure_cw (m := .div) (hcw 5 0x35ffffa4#32 rfl)
        (mod4_add halign (by decide)) hev5 ?_
      have hx0_5 : rb5.readReg64 .x0 = ringAddr := by
        simpa [rb5, rb4, rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr] using hx0L
      have hx1_5 : rb5.readReg64 .x1 = val := by
        simpa [rb5, rb4, rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr] using hx1L
      have hx2_5 : rb5.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 := by
        simpa [rb5, rb4, rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr] using hx2L
      refine (entails_of_ac (by ac_rfl :
        iprop(codeWords pushPc (spscPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb5 ∗
              (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscProdMid γ pushed ∗
               (∃ old : BitVec 64,
                 ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
               Φ val ∗ K)) =
        iprop(codeWords pushPc (spscPushWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
              erasedTrace ∗ regsOwnAt tid rb5 ∗ exclMonAt tid r ∗ spscProdMid γ pushed ∗
              (∃ old : BitVec 64,
                ptsTo64 (spscSlotAddr ringAddr (pushed.length % 2 ^ k)) (.own 1) old) ∗
              Φ val ∗ K))).trans ?_
      refine spsc_push_commit (m := .div) (pc6 := pushPc + 24#64) (mod4_add halign (by decide))
        hsub hk1 hk16 hring hγaddr hx0_5 hx1_5 hx2_5
        (hcw 6 (spscUbfxWord k) rfl)
        (by simpa [BitVec.add_assoc] using hcw 7 0x91002006#32 rfl)
        (by simpa [BitVec.add_assoc] using hcw 8 0x8b050cc6#32 rfl)
        (by simpa [BitVec.add_assoc] using hcw 9 0xf90000c1#32 rfl)
        (by simpa [BitVec.add_assoc] using hcw 10 0x11000442#32 rfl)
        (by simpa [BitVec.add_assoc] using hcw 11 0x889ffc02#32 rfl) ?_
      intro rb6 hpres56
      refine wpModeStop_congr_pc (pc2 := pushPc + 48#64) (by simp [BitVec.add_assoc]) ?_
      have hpres6 : PreservesCalleeRegs rb rb6 := hpres5.trans hpres56
      have hev12 : evalPureWord? (pushPc + 48#64) 0xd65f03c0#32 rb6 = some (rb.x30, rb6) := by
        rw [evalPureWord_ret, readReg64_x30, hpres6.x30_eq]
      refine spsc_step_pure_cw (m := .div) (hcw 12 0xd65f03c0#32 rfl)
        (mod4_add halign (by decide)) hev12 ?_
      rw [wpModeStop_div]
      refine (entails_of_ac (by ac_rfl :
        iprop(codeWords pushPc (spscPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
              exclMonAt tid none ∗ spscProducer γ (pushed ++ [val]) ∗ K) =
        iprop((K ∗ regsOwnAt tid rb6 ∗ exclMonAt tid none ∗ spscProducer γ (pushed ++ [val])) ∗
              (codeWords pushPc (spscPushWords k) ∗ erasedTrace)))).trans ?_
      refine BI.sep_elim_left.trans ?_
      refine (BI.sep_mono_left (BI.forall_elim rb6)).trans ?_
      refine (pure_intro_sep hpres6 .rfl).trans ?_
      refine (entails_of_ac (by ac_rfl :
        iprop(⌜PreservesCalleeRegs rb rb6⌝ ∗
              ((⌜PreservesCalleeRegs rb rb6⌝ -∗ regsOwnAt tid rb6 -∗ exclMonAt tid none -∗
                spscProducer γ (pushed ++ [val]) -∗ wpStop prog stop tid E rb.x30) ∗
               regsOwnAt tid rb6 ∗ exclMonAt tid none ∗ spscProducer γ (pushed ++ [val]))) =
        iprop(((⌜PreservesCalleeRegs rb rb6⌝ -∗ regsOwnAt tid rb6 -∗ exclMonAt tid none -∗
                spscProducer γ (pushed ++ [val]) -∗ wpStop prog stop tid E rb.x30) ∗
               ⌜PreservesCalleeRegs rb rb6⌝) ∗
              regsOwnAt tid rb6 ∗ exclMonAt tid none ∗ spscProducer γ (pushed ++ [val])))).trans ?_
      refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      exact BI.wand_elim .rfl
    · -- Full: strip `▷ LoopP → LoopP` on `SUB`, then branch back to `pushPc + 8#64`
      intro tail hle heqFull
      rw [wpModeStop_div]
      refine wpStop_congr_pc (pc2 := pushPc + 12#64) (by simp [BitVec.add_assoc]) ?_
      let rb3 := rbL.writeReg64 .x3 ((BitVec.ofNat 32 tail).zeroExtend 64)
      have hpres3 : PreservesCalleeRegs rb rb3 :=
        hpresL.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      let rb4 := rb3.writeReg64 .x4 ((BitVec.ofNat 32 (pushed.length - tail)).zeroExtend 64)
      have hpres4 : PreservesCalleeRegs rb rb4 :=
        hpres3.trans (preservesCalleeRegs_writeReg64_caller
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hev3 : evalPureWord? (pushPc + 12#64) 0x4b030044#32 rb3 = some (pushPc + 16#64, rb4) := by
        rw [evalPureWord_sub_w4_w2_w3]
        have hx2_3 : rb3.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 := by
          simpa [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr] using hx2L
        have hx3_3 : rb3.readReg64 .x3 = (BitVec.ofNat 32 tail).zeroExtend 64 := by
          simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        rw [hx2_3, hx3_3, truncate32_zeroExtend64, truncate32_zeroExtend64,
          spsc_diff32_eq hk16 hle (Nat.le_of_eq heqFull)]
        simp [rb4, BitVec.add_assoc]
      refine (entails_of_ac (by ac_rfl :
        iprop(erasedTrace ∗ regsOwnAt tid rb3 ∗ spscProducer γ pushed ∗
              (codeWords pushPc (spscPushWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
               ▷ LoopP ∗ exclMonAt tid r ∗ Φ val ∗ K)) =
        iprop(codeWords pushPc (spscPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗ ▷ LoopP ∗
              (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
               spscProducer γ pushed ∗ Φ val ∗ K)))).trans ?_
      refine spsc_step_pure_cw_later (hcw 3 0x4b030044#32 rfl)
        (mod4_add halign (by decide)) hev3 ?_
      refine BI.sep_elim_right.trans ?_
      let lsrVal := (BitVec.ofNat 32 (pushed.length - tail)) >>> k
      have hlsrNe : lsrVal ≠ 0#32 := by
        intro hz
        have := (spsc_lsr_zero_iff hk1 hk16 (Nat.le_of_eq heqFull)).mp hz
        omega
      let rb5 := rb4.writeReg64 .x4 (lsrVal.zeroExtend 64)
      have hpres5 : PreservesCalleeRegs rb rb5 :=
        hpres4.trans (preservesCalleeRegs_writeReg64_caller
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hev4 : evalPureWord? (pushPc + 16#64) (spscLsrWord k) rb4 = some (pushPc + 20#64, rb5) := by
        rw [evalPureWord_lsr hk1 hk16]
        have hx4_4 : (rb4.readReg64 .x4).truncate 32 = BitVec.ofNat 32 (pushed.length - tail) := by
          simp [rb4, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        rw [hx4_4]; simp [rb5, lsrVal, BitVec.add_assoc]
      rw [← wpModeStop_div]
      refine spsc_step_pure_cw (m := .div) (hcw 4 (spscLsrWord k) rfl)
        (mod4_add halign (by decide)) hev4 ?_
      have hev5 : evalPureWord? (pushPc + 20#64) 0x35ffffa4#32 rb5 = some (pushPc + 8#64, rb5) := by
        rw [evalPureWord_cbnz_w4_back]
        have hx4_5 : (rb5.readReg64 .x4).truncate 32 = lsrVal := by
          simp [rb5, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        rw [hx4_5]; simp [hlsrNe, BitVec.add_assoc]
      refine spsc_step_pure_cw (m := .div) (hcw 5 0x35ffffa4#32 rfl)
        (mod4_add halign (by decide)) hev5 ?_
      rw [wpModeStop_div]
      have hInv5 : PreservesCalleeRegs rb rb5 ∧ rb5.readReg64 .x0 = ringAddr ∧
          rb5.readReg64 .x1 = val ∧
          rb5.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 ∧
          rb5.readReg64 .x7 = ringAddr + 4#64 :=
        ⟨hpres5,
         by simpa [rb5, rb4, rb3, MachineRegs.readReg64, MachineRegs.writeReg64,
           MachineRegs.readGpr, MachineRegs.writeGpr] using hx0L,
         by simpa [rb5, rb4, rb3, MachineRegs.readReg64, MachineRegs.writeReg64,
           MachineRegs.readGpr, MachineRegs.writeGpr] using hx1L,
         by simpa [rb5, rb4, rb3, MachineRegs.readReg64, MachineRegs.writeReg64,
           MachineRegs.readGpr, MachineRegs.writeGpr] using hx2L,
         by simpa [rb5, rb4, rb3, MachineRegs.readReg64, MachineRegs.writeReg64,
           MachineRegs.readGpr, MachineRegs.writeGpr] using hx7L⟩
      refine (pure_intro_sep hInv5 .rfl).trans ?_
      refine (entails_of_ac (by ac_rfl :
        iprop(⌜_⌝ ∗ codeWords pushPc (spscPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb5 ∗ LoopP ∗
              (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
               spscProducer γ pushed ∗ Φ val ∗ K)) =
        iprop((LoopP ∗ ⌜_⌝) ∗ codeWords pushPc (spscPushWords k) ∗
              inv N.mask (spscRingInv ringAddr k γ Φ) ∗ erasedTrace ∗ regsOwnAt tid rb5 ∗
              exclMonAt tid r ∗ spscProducer γ pushed ∗ Φ val ∗ K))).trans ?_
      refine (BI.sep_mono_left ((BI.sep_mono_left (BI.forall_elim (PROP := MtIPropFor Extra) rb5)).trans (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      exact BI.wand_elim .rfl
  -- Instantiate `hLoop` with initial loop registers `rb2`
  have hInv2 : PreservesCalleeRegs rb rb2 ∧ rb2.readReg64 .x0 = ringAddr ∧
      rb2.readReg64 .x1 = val ∧
      rb2.readReg64 .x2 = (BitVec.ofNat 32 pushed.length).zeroExtend 64 ∧
      rb2.readReg64 .x7 = ringAddr + 4#64 :=
    ⟨hpres2,
     by simpa [rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
       MachineRegs.writeGpr] using hx0,
     by simpa [rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
       MachineRegs.writeGpr] using hx1,
     by simp [rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
       MachineRegs.writeGpr],
     by simp [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
       MachineRegs.writeGpr]⟩
  refine (BI.emp_sep.mpr.trans (BI.sep_mono_left hLoop)).trans ?_
  refine (pure_intro_sep hInv2 .rfl).trans ?_
  refine (entails_of_ac (by unfold spscProducer; rw [hγaddr]; ac_rfl :
    iprop(⌜_⌝ ∗ LoopP ∗ codeWords pushPc (spscPushWords k) ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
          ptsTo32 ringAddr (.own Qp.threeQuarters) (BitVec.ofNat 32 pushed.length) ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           ghostVar (Extra := Extra) γ.pushed (.own Qp.threeQuarters) (pushed, (none : Option (BitVec 64))) ∗
           Φ val ∗ K)) =
    iprop((LoopP ∗ ⌜_⌝) ∗ codeWords pushPc (spscPushWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
          exclMonAt tid r ∗ spscProducer γ pushed ∗ Φ val ∗ K))).trans ?_
  refine (BI.sep_mono_left ((BI.sep_mono_left (BI.forall_elim (PROP := MtIPropFor Extra) rb2)).trans (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  rw [wpModeStop_div]
  exact BI.wand_elim .rfl

/-- Spinning lock-free `spsc_pop` (`spscPopWords k`) in `.div` (`wpStop`), proved by Löb
    induction for arbitrary (possibly non-timeless) `Φ`: loops until non-empty, reads `x1`,
    publishes `tail + 1` via `STLR`, strips `▷` from `Φ rb'.x1` via a minted `£ 1`, and
    returns to `rb.x30`. -/
public theorem spsc_pop {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr popPc : BitVec 64} {k : Nat}
    {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra}
    {popped : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = ringAddr) :
    iprop(codeWords popPc (spscPopWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            spscConsumer γ (popped ++ [rb'.x1]) -∗ Φ rb'.x1 -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E popPc := by
  let K : MtIPropFor Extra := iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
    regsOwnAt tid rb' -∗ exclMonAt tid none -∗
    spscConsumer γ (popped ++ [rb'.x1]) -∗ Φ rb'.x1 -∗
    wpStop prog stop tid E rb.x30)
  change iprop(codeWords popPc (spscPopWords k) ∗
          isSpscRing N ringAddr k γ Φ ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ K) ⊢
      wpStop prog stop tid E popPc
  unfold isSpscRing
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords popPc (spscPopWords k) ∗
          (⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
            ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
           inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ K) =
    iprop(⌜γ.ringAddr = ringAddr ∧ 1 ≤ k ∧ k ≤ 16 ∧ ringAddr.toNat % 8 = 0 ∧
           ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT⌝ ∗
          codeWords popPc (spscPopWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ K))).trans ?_
  refine pure_elim_sep_l fun ⟨hγaddr, hk1, hk16, hring, _⟩ => ?_
  have hcw : ∀ i w, (spscPopWords k)[i]? = some w →
      codeWords (Extra := Extra) popPc (spscPopWords k) ⊢
        codeWord (popPc + BitVec.ofNat 64 (4 * i)) w :=
    fun i w h => codeWords_lookup i h rfl
  have hcw0 : codeWords (Extra := Extra) popPc (spscPopWords k) ⊢ codeWord popPc 0xb9400402#32 := by
    simpa using hcw 0 0xb9400402#32 rfl
  have hdecLdr : Arm64.decode 0xb9400402#32 = some (.ldr .W32 .W32 false .x2 (.Offset .x0 4#64)) := by
    decide +kernel
  unfold spscConsumer; rw [hγaddr]
  rw [← wpModeStop_div]
  refine (entails_of_ac (by ac_rfl :
    iprop(codeWords popPc (spscPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗
           ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length)) ∗ K) =
    iprop(codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           ghostVar γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗ K)))).trans ?_
  refine spsc_step_ldr32_cw (m := .div) hcw0 halign hdecLdr (by decide) (by rw [readReg64_x0, hx0]) ?_
  let rb1 := rb.writeReg64 .x2 ((BitVec.ofNat 32 popped.length).zeroExtend 64)
  have hpres1 : PreservesCalleeRegs rb rb1 :=
    preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl)))
  -- Löb induction on the spin loop at `popPc + 4#64`
  let LoopP : MtIPropFor Extra := iprop(∀ rbL : MachineRegs,
    ⌜PreservesCalleeRegs rb rbL ∧ rbL.readReg64 .x0 = ringAddr ∧
     rbL.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64⌝ -∗
    codeWords popPc (spscPopWords k) -∗ inv N.mask (spscRingInv ringAddr k γ Φ) -∗
    erasedTrace -∗ regsOwnAt tid rbL -∗ exclMonAt tid r -∗ spscConsumer γ popped -∗ K -∗
    wpStop prog stop tid E (popPc + 4#64))
  have hLoop : (iprop(emp) : MtIPropFor Extra) ⊢ LoopP := by
    refine loeb_intro ?_
    refine BI.forall_intro fun rbL => BI.wand_intro_left ?_
    refine pure_elim_sep_l fun ⟨hpresL, hx0L, hx2L⟩ => ?_
    refine BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left
      (BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left ?_))))))
    refine (entails_of_ac (by ac_rfl :
      iprop(K ∗ spscConsumer γ popped ∗ exclMonAt tid r ∗ regsOwnAt tid rbL ∗
            erasedTrace ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
            codeWords popPc (spscPopWords k) ∗ ▷ LoopP) =
      iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
            codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rbL ∗
            spscConsumer γ popped ∗
            (▷ LoopP ∗ exclMonAt tid r ∗ K)))).trans ?_
    refine (BI.sep_mono dup_pers
      (BI.sep_mono_left (dup_pers.trans (BI.sep_mono_left (hcw 1 0x88dffc03#32 rfl))))).trans ?_
    refine (entails_of_ac (by ac_rfl :
      iprop((inv N.mask (spscRingInv ringAddr k γ Φ) ∗ inv N.mask (spscRingInv ringAddr k γ Φ)) ∗
            (codeWord (popPc + 4#64) 0x88dffc03#32 ∗ codeWords popPc (spscPopWords k)) ∗
            erasedTrace ∗ regsOwnAt tid rbL ∗ spscConsumer γ popped ∗
            (▷ LoopP ∗ exclMonAt tid r ∗ K)) =
      iprop(inv N.mask (spscRingInv ringAddr k γ Φ) ∗
            codeWord (popPc + 4#64) 0x88dffc03#32 ∗ erasedTrace ∗ regsOwnAt tid rbL ∗
            spscConsumer γ popped ∗
            (codeWords popPc (spscPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
             ▷ LoopP ∗ exclMonAt tid r ∗ K)))).trans ?_
    rw [← wpModeStop_div]
    refine spsc_step_cons_ldar_head (m := .div) (mod4_add halign (by decide)) hsub hring hx0L ?_ ?_
    · -- Non-empty: mint `£ 1` on `SUB`, commit, strip `▷` from `Φ v`, and RET
      intro head hlt hCap v
      rw [wpModeStop_div]
      refine wpStop_congr_pc (pc2 := popPc + 8#64) (by simp [BitVec.add_assoc]) ?_
      let rb2 := rbL.writeReg64 .x3 ((BitVec.ofNat 32 head).zeroExtend 64)
      have hpres2 : PreservesCalleeRegs rb rb2 :=
        hpresL.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      let rb3 := rb2.writeReg64 .x4 ((BitVec.ofNat 32 (head - popped.length)).zeroExtend 64)
      have hpres3 : PreservesCalleeRegs rb rb3 :=
        hpres2.trans (preservesCalleeRegs_writeReg64_caller
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hev2 : evalPureWord? (popPc + 8#64) 0x4b020064#32 rb2 = some (popPc + 12#64, rb3) := by
        rw [evalPureWord_sub_w4_w3_w2]
        have hx3_2 : rb2.readReg64 .x3 = (BitVec.ofNat 32 head).zeroExtend 64 := by
          simp [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        have hx2_2 : rb2.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
          simpa [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr] using hx2L
        rw [hx3_2, hx2_2, truncate32_zeroExtend64, truncate32_zeroExtend64,
          spsc_diff32_eq hk16 (Nat.le_of_lt hlt) hCap]
        simp [rb3, BitVec.add_assoc]
      refine (entails_of_ac (by ac_rfl :
        iprop(erasedTrace ∗ regsOwnAt tid rb2 ∗ spscConsMid γ popped v ∗
              ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗
              (codeWords popPc (spscPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
               ▷ LoopP ∗ exclMonAt tid r ∗ K)) =
        iprop(codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗ ▷ LoopP ∗
              (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscConsMid γ popped v ∗
               ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ K)))).trans ?_
      refine spsc_step_pure_cw_later (hcw 2 0x4b020064#32 rfl)
        (mod4_add halign (by decide)) hev2 ?_
      -- Drop `LoopP`, keep minted `£ 1`!
      refine (entails_of_ac (by ac_rfl :
        iprop((£ 1 : MtIPropFor Extra) ∗ codeWords popPc (spscPopWords k) ∗ erasedTrace ∗
              regsOwnAt tid rb3 ∗ LoopP ∗
              (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscConsMid γ popped v ∗
               ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗ K)) =
        iprop((codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
               (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscConsMid γ popped v ∗
                ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗
                (£ 1 : MtIPropFor Extra) ∗ K)) ∗ LoopP))).trans ?_
      refine BI.sep_elim_left.trans ?_
      have hdiffNe : BitVec.ofNat 32 (head - popped.length) ≠ 0#32 := by
        intro hz
        have h1 := congrArg BitVec.toNat hz
        have hlt32 : head - popped.length < 2 ^ 32 :=
          Nat.lt_of_le_of_lt hCap (Nat.lt_of_le_of_lt (cap_le_65536 hk16) (by omega))
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at h1
        omega
      have hev3 : evalPureWord? (popPc + 12#64) 0x34ffffc4#32 rb3 = some (popPc + 16#64, rb3) := by
        rw [evalPureWord_cbz_w4_back]
        have hx4_3 : (rb3.readReg64 .x4).truncate 32 = BitVec.ofNat 32 (head - popped.length) := by
          simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        rw [hx4_3]; simp [hdiffNe, BitVec.add_assoc]
      rw [← wpModeStop_div]
      refine spsc_step_pure_cw (m := .div) (hcw 3 0x34ffffc4#32 rfl)
        (mod4_add halign (by decide)) hev3 ?_
      have hx0_3 : rb3.readReg64 .x0 = ringAddr := by
        simpa [rb3, rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr] using hx0L
      have hx2_3 : rb3.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
        simpa [rb3, rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
          MachineRegs.writeGpr] using hx2L
      refine (entails_of_ac (by ac_rfl :
        iprop(codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
              (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗ spscConsMid γ popped v ∗
               ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗
               (£ 1 : MtIPropFor Extra) ∗ K)) =
        iprop(codeWords popPc (spscPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
              erasedTrace ∗ regsOwnAt tid rb3 ∗ exclMonAt tid r ∗ spscConsMid γ popped v ∗
              ptsTo64 (spscSlotAddr ringAddr (popped.length % 2 ^ k)) (.own 1) v ∗
              ((£ 1 : MtIPropFor Extra) ∗ K)))).trans ?_
      refine spsc_pop_commit (m := .div) (pc4 := popPc + 16#64) (mod4_add halign (by decide))
        hsub hk1 hk16 hring hγaddr hx0_3 hx2_3
        (hcw 4 (spscUbfxWord k) rfl)
        (by simpa [BitVec.add_assoc] using hcw 5 0x91002006#32 rfl)
        (by simpa [BitVec.add_assoc] using hcw 6 0x8b050cc6#32 rfl)
        (by simpa [BitVec.add_assoc] using hcw 7 0xf94000c1#32 rfl)
        (by simpa [BitVec.add_assoc] using hcw 8 0x11000442#32 rfl)
        (by simpa [BitVec.add_assoc] using hcw 9 0x91001007#32 rfl)
        (by simpa [BitVec.add_assoc] using hcw 10 0x889ffce2#32 rfl) ?_
      intro rb4 hpres34 hx1_4
      refine wpModeStop_congr_pc (pc2 := popPc + 44#64) (by simp [BitVec.add_assoc]) ?_
      have hpres4 : PreservesCalleeRegs rb rb4 := hpres3.trans hpres34
      have hev11 : evalPureWord? (popPc + 44#64) 0xd65f03c0#32 rb4 = some (rb.x30, rb4) := by
        rw [evalPureWord_ret, readReg64_x30, hpres4.x30_eq]
      refine spsc_step_pure_cw (m := .div) (hcw 11 0xd65f03c0#32 rfl)
        (mod4_add halign (by decide)) hev11 ?_
      rw [wpModeStop_div]
      refine wpStop_fupd_step
        (A := iprop((£ 1 : MtIPropFor Extra) ∗ ▷ Φ v)) (B := Φ v)
        (R := iprop(codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb4 ∗
                    exclMonAt tid none ∗ spscConsumer γ (popped ++ [v]) ∗ K))
        (lc_elim_later_entails E (Φ v)) (entails_of_ac (by ac_rfl)) ?_
      refine (entails_of_ac (by ac_rfl :
        iprop(Φ v ∗ codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb4 ∗
              exclMonAt tid none ∗ spscConsumer γ (popped ++ [v]) ∗ K) =
        iprop((K ∗ regsOwnAt tid rb4 ∗ exclMonAt tid none ∗
               spscConsumer γ (popped ++ [v]) ∗ Φ v) ∗
              (codeWords popPc (spscPopWords k) ∗ erasedTrace)))).trans ?_
      refine BI.sep_elim_left.trans ?_
      refine (BI.sep_mono_left (BI.forall_elim rb4)).trans ?_
      rw [hx1_4]
      refine (pure_intro_sep hpres4 .rfl).trans ?_
      refine (entails_of_ac (by ac_rfl :
        iprop(⌜PreservesCalleeRegs rb rb4⌝ ∗
              ((⌜PreservesCalleeRegs rb rb4⌝ -∗ regsOwnAt tid rb4 -∗ exclMonAt tid none -∗
                spscConsumer γ (popped ++ [v]) -∗ Φ v -∗ wpStop prog stop tid E rb.x30) ∗
               regsOwnAt tid rb4 ∗ exclMonAt tid none ∗ spscConsumer γ (popped ++ [v]) ∗ Φ v)) =
        iprop(((⌜PreservesCalleeRegs rb rb4⌝ -∗ regsOwnAt tid rb4 -∗ exclMonAt tid none -∗
                spscConsumer γ (popped ++ [v]) -∗ Φ v -∗ wpStop prog stop tid E rb.x30) ∗
               ⌜PreservesCalleeRegs rb rb4⌝) ∗
              regsOwnAt tid rb4 ∗ exclMonAt tid none ∗ spscConsumer γ (popped ++ [v]) ∗ Φ v))).trans ?_
      refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      exact BI.wand_elim .rfl
    · -- Empty: strip `▷ LoopP → LoopP` on `SUB`, then branch back to `popPc + 4#64`
      rw [wpModeStop_div]
      refine wpStop_congr_pc (pc2 := popPc + 8#64) (by simp [BitVec.add_assoc]) ?_
      let rb2 := rbL.writeReg64 .x3 ((BitVec.ofNat 32 popped.length).zeroExtend 64)
      have hpres2 : PreservesCalleeRegs rb rb2 :=
        hpresL.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      let rb3 := rb2.writeReg64 .x4 0#64
      have hpres3 : PreservesCalleeRegs rb rb3 :=
        hpres2.trans (preservesCalleeRegs_writeReg64_caller
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hev2 : evalPureWord? (popPc + 8#64) 0x4b020064#32 rb2 = some (popPc + 12#64, rb3) := by
        rw [evalPureWord_sub_w4_w3_w2]
        have hx3_2 : rb2.readReg64 .x3 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
          simp [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        have hx2_2 : rb2.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 := by
          simpa [rb2, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr] using hx2L
        rw [hx3_2, hx2_2, truncate32_zeroExtend64, BitVec.sub_self]
        simp [rb3, BitVec.add_assoc, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 by decide]
      refine (entails_of_ac (by ac_rfl :
        iprop(erasedTrace ∗ regsOwnAt tid rb2 ∗ spscConsumer γ popped ∗
              (codeWords popPc (spscPopWords k) ∗ inv N.mask (spscRingInv ringAddr k γ Φ) ∗
               ▷ LoopP ∗ exclMonAt tid r ∗ K)) =
        iprop(codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗ ▷ LoopP ∗
              (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
               spscConsumer γ popped ∗ K)))).trans ?_
      refine spsc_step_pure_cw_later (hcw 2 0x4b020064#32 rfl)
        (mod4_add halign (by decide)) hev2 ?_
      refine BI.sep_elim_right.trans ?_
      have hev3 : evalPureWord? (popPc + 12#64) 0x34ffffc4#32 rb3 = some (popPc + 4#64, rb3) := by
        rw [evalPureWord_cbz_w4_back]
        have hx4_3 : (rb3.readReg64 .x4).truncate 32 = 0#32 := by
          simp [rb3, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
            MachineRegs.writeGpr]
        rw [hx4_3]; simp [BitVec.add_assoc]
      rw [← wpModeStop_div]
      refine spsc_step_pure_cw (m := .div) (hcw 3 0x34ffffc4#32 rfl)
        (mod4_add halign (by decide)) hev3 ?_
      have hInv3 : PreservesCalleeRegs rb rb3 ∧ rb3.readReg64 .x0 = ringAddr ∧
          rb3.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 :=
        ⟨hpres3,
         by simpa [rb3, rb2, MachineRegs.readReg64, MachineRegs.writeReg64,
           MachineRegs.readGpr, MachineRegs.writeGpr] using hx0L,
         by simpa [rb3, rb2, MachineRegs.readReg64, MachineRegs.writeReg64,
           MachineRegs.readGpr, MachineRegs.writeGpr] using hx2L⟩
      rw [wpModeStop_div]
      refine (pure_intro_sep hInv3 .rfl).trans ?_
      refine (entails_of_ac (by ac_rfl :
        iprop(⌜_⌝ ∗ codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗ LoopP ∗
              (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
               spscConsumer γ popped ∗ K)) =
        iprop((LoopP ∗ ⌜_⌝) ∗ codeWords popPc (spscPopWords k) ∗
              inv N.mask (spscRingInv ringAddr k γ Φ) ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
              exclMonAt tid r ∗ spscConsumer γ popped ∗ K))).trans ?_
      refine (BI.sep_mono_left ((BI.sep_mono_left (BI.forall_elim (PROP := MtIPropFor Extra) rb3)).trans (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
      exact BI.wand_elim .rfl
  -- Instantiate `hLoop` with initial loop registers `rb1`
  have hInv1 : PreservesCalleeRegs rb rb1 ∧ rb1.readReg64 .x0 = ringAddr ∧
      rb1.readReg64 .x2 = (BitVec.ofNat 32 popped.length).zeroExtend 64 :=
    ⟨hpres1,
     by simpa [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
       MachineRegs.writeGpr] using hx0,
     by simp [rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
       MachineRegs.writeGpr]⟩
  refine (BI.emp_sep.mpr.trans (BI.sep_mono_left hLoop)).trans ?_
  refine (pure_intro_sep hInv1 .rfl).trans ?_
  refine (entails_of_ac (by unfold spscConsumer; rw [hγaddr]; ac_rfl :
    iprop(⌜_⌝ ∗ LoopP ∗ codeWords popPc (spscPopWords k) ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
          ptsTo32 (ringAddr + 4#64) (.own Qp.threeQuarters) (BitVec.ofNat 32 popped.length) ∗
          (inv N.mask (spscRingInv ringAddr k γ Φ) ∗ exclMonAt tid r ∗
           ghostVar (Extra := Extra) γ.popped (.own Qp.threeQuarters) (popped, (none : Option (BitVec 64))) ∗ K)) =
    iprop((LoopP ∗ ⌜_⌝) ∗ codeWords popPc (spscPopWords k) ∗
          inv N.mask (spscRingInv ringAddr k γ Φ) ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
          exclMonAt tid r ∗ spscConsumer γ popped ∗ K))).trans ?_
  refine (BI.sep_mono_left ((BI.sep_mono_left (BI.forall_elim (PROP := MtIPropFor Extra) rb1)).trans (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  refine (BI.sep_assoc.mpr.trans (BI.sep_mono_left (BI.wand_elim .rfl))).trans ?_
  rw [wpModeStop_div]
  exact BI.wand_elim .rfl

end Operations

end ProofLib.Arm64.Concurrent.Lib
