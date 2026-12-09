/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute

/-!
# Stripped-Execute Avoidance & Trampoline Soundness (`StripExecAvoid`)

Image-free operational-semantics bridge for proving `¬ CliReachesSampleNttStuck` (and
`¬ CliReachesSampleNttStuckKeygen`) alongside `ProcessExitsWith` directly on an unpatched
`Program.pureMem` ELF execution, with zero TCB edits:

1. `stripExecMem bad m` downgrades `Perm.rx` to `Perm.ro` on bytes satisfying `bad a` while
   preserving every byte value, `LinuxVmMeta`, readability, writability, mapping status, and
   `Perm.frozen` bit.
2. `stripExec_runsTo_sound`: if `ProcessRunsTo Program.pureMem (stripExecState bad s0) onExit`
   holds (with `oom := fun _ => False`) and `NoWeirdExec s0.mem`, then:
   - `∃ out, ProcessExitsWith Program.pureMem s0 out ∧ onExit out`, and
   - every reachable `.Running` state `u` (`Steps Program.pureMem s0 u`) avoids fetching any
     byte in `bad` (`∀ k < 4, bad (u.pc + k) = false`) and preserves `NoWeirdExec u.mem` and
     `ProcessRunsTo Program.pureMem (stripExecState bad u) onExit`.
3. `not_reaches_mov_trampoline`: any register-only `mov` (`logicalShift .X64 .ORR`) + `b target`
   trampoline whose immutable `Perm.rx` bytes live in `s0.mem` and jump to `bad target = true`
   is unreachable in `Steps Program.pureMem s0 u`.
4. `stripExecElfImage`: splits page-aligned `[lo, hi)` out of `Perm.rx` segments of `img` as
   `Perm.ro`, proving `WellFormed` and `(stripExecElfImage lo hi img).loadState inputs =
   .ok (stripExecState (inRange lo hi) s0)`.
5. `binaryRefinementRefuted_of_send_abort_stdout_ne_nil`: 1-call `send` `SIGABRT` + non-empty
   `stdout` + `¬ CliReachesSampleNttStuck` → `BinaryRefinementRefuted bytes`.
-/

set_option autoImplicit false

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1b.StripExecAvoid

open Arm64
open Arm64.Process (
  ElfImage ProcessInputs ProcessOutcome ProcessExitsWith ProcessRunsTo
  ProcessTerminatedOutcome parseProgramHeader parseProgramHeaders parseSymtab
  listReadU16LE listReadU32LE listReadU64LE
  insertRegionSorted regionAlignedValid regionsDisjointAndAligned entryInExecRegion
  buildInitialStack initFsState
)
open CryptoVerification.E2E (UnreachedPqxdhPrimitives)
open CryptoVerification.SignalSession (
  CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen Inputs Outcome OutcomeMatchesProcess
  PqParty PqxdhPartyInSpecDomain cliProcessInputs cliRun maxPlaintextBytes
  pqSendInputs realPEParams
)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
  cliRun_eq_none_of_exitsWith_unmatched
)

/-! ## 1. Stripping Execute Permission on a Bad Address Set -/

/-- Half-open virtual-address window `[lo, hi)`. -/
def inRange (lo hi : Nat) (a : BitVec 64) : Bool :=
  decide (lo ≤ a.toNat ∧ a.toNat < hi)

/-- Downgrade `Perm.rx` to `Perm.ro`, leaving every other architectural permission unchanged. -/
def stripExecPerm (p : Perm) : Perm :=
  if p == Perm.rx then Perm.ro else p

/-- Apply `stripExecPerm` to the memory cell at `a` when `bad a = true`. -/
def stripExecCell (bad : BitVec 64 → Bool) (a : BitVec 64)
    (c : Option (Option (Perm × LinuxVmMeta) × BitVec 8)) :
    Option (Option (Perm × LinuxVmMeta) × BitVec 8) :=
  if bad a then
    match c with
    | some (some (p, v), b) => some (some (stripExecPerm p, v), b)
    | other => other
  else c

/-- Memory obtained from `m` by downgrading `Perm.rx` to `Perm.ro` on `bad`. -/
def stripExecMem (bad : BitVec 64 → Bool) (m : Memory) : Memory :=
  ⟨fun a => stripExecCell bad a (m.cells a)⟩

/-- Machine state obtained from `s` by applying `stripExecMem bad` to `s.mem`. -/
def stripExecState (bad : BitVec 64 → Bool) (s : State) : State :=
  { s with mem := stripExecMem bad s.mem }

/-- Every executable byte in `m` has `Perm.rx` (no execute-only or W+X bytes). -/
def NoWeirdExec (m : Memory) : Prop :=
  ∀ a, (m.perm a).x = true → m.perm a = some Perm.rx

private theorem stripExecPerm_r (p : Perm) : (stripExecPerm p).r = p.r := by
  cases p with | mk r w x => cases r <;> cases w <;> cases x <;> rfl

private theorem stripExecPerm_w (p : Perm) : (stripExecPerm p).w = p.w := by
  cases p with | mk r w x => cases r <;> cases w <;> cases x <;> rfl

private theorem stripExecPerm_frozen (p : Perm) : (stripExecPerm p).frozen = p.frozen := by
  cases p with | mk r w x => cases r <;> cases w <;> cases x <;> rfl

private theorem stripExecPerm_w_and_not_x (p : Perm) :
    ((stripExecPerm p).w && !(stripExecPerm p).x) = (p.w && !p.x) := by
  cases p with | mk r w x => cases r <;> cases w <;> cases x <;> rfl

private theorem stripExecPerm_eq_rw (p : Perm) :
    (stripExecPerm p == Perm.rw) = (p == Perm.rw) := by
  cases p with | mk r w x => cases r <;> cases w <;> cases x <;> rfl

private theorem stripExecPerm_of_not_frozen {p : Perm} (h : p.frozen = false) :
    stripExecPerm p = p := by
  cases p with | mk r w x => cases r <;> cases w <;> cases x <;> simp_all [Perm.frozen, stripExecPerm, Perm.rx]

private theorem stripExecPerm_x_imp {p : Perm} (h : (stripExecPerm p).x = true) :
    p.x = true ∧ p ≠ Perm.rx := by
  cases p with | mk r w x => cases r <;> cases w <;> cases x <;> simp_all [stripExecPerm, Perm.rx, Perm.ro]

theorem stripExecMem_perm (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).perm a =
      if bad a then (m.perm a).map stripExecPerm else m.perm a := by
  unfold stripExecMem stripExecCell Mem.perm; dsimp only
  cases hb : bad a
  · simp
  · simp only [↓reduceIte]
    cases hc : m.cells a with
    | none => simp
    | some kv =>
      rcases kv with ⟨pv, b⟩
      cases pv with
      | none => simp
      | some pv' => rcases pv' with ⟨p, v⟩; simp

theorem stripExecMem_perm_r (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a).r = (m.perm a).r := by
  rw [stripExecMem_perm]
  cases bad a <;> cases m.perm a <;> simp [stripExecPerm_r]

theorem stripExecMem_perm_w (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a).w = (m.perm a).w := by
  rw [stripExecMem_perm]
  cases bad a <;> cases m.perm a <;> simp [stripExecPerm_w]

theorem stripExecMem_perm_mapped (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a).mapped = (m.perm a).mapped := by
  rw [stripExecMem_perm]
  cases bad a <;> cases m.perm a <;> simp

theorem stripExecMem_perm_frozen (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a).frozen = (m.perm a).frozen := by
  rw [stripExecMem_perm]
  cases bad a <;> cases m.perm a <;> simp [stripExecPerm_frozen]

theorem stripExecMem_perm_w_not_x (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (((stripExecMem bad m).perm a).w && !((stripExecMem bad m).perm a).x) =
      ((m.perm a).w && !(m.perm a).x) := by
  rw [stripExecMem_perm]
  cases bad a <;> cases m.perm a <;> simp [stripExecPerm_w_and_not_x]

theorem stripExecMem_perm_eq_rw (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a == some Perm.rw) = (m.perm a == some Perm.rw) := by
  rw [stripExecMem_perm]
  cases bad a <;> cases m.perm a <;> simp [stripExecPerm_eq_rw]

theorem stripExecMem_read8 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read8 a = m.read8 a := by
  unfold stripExecMem stripExecCell Mem.read8; dsimp only
  cases hb : bad a
  · simp
  · simp only [↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some kv => rcases kv with ⟨pv, b⟩; cases pv <;> rfl

theorem stripExecMem_vmMeta (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).vmMeta a = m.vmMeta a := by
  unfold stripExecMem stripExecCell Mem.vmMeta; dsimp only
  cases hb : bad a
  · simp
  · simp only [↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some kv => rcases kv with ⟨pv, b⟩; cases pv <;> rfl

theorem stripExecMem_metaReadable (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).metaReadable a = m.metaReadable a := by
  unfold stripExecMem stripExecCell Mem.metaReadable; dsimp only
  cases hb : bad a
  · simp
  · simp only [↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some kv => rcases kv with ⟨pv, b⟩; cases pv <;> rfl

theorem stripExecMem_isLazyFree (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).isLazyFree a = m.isLazyFree a := by
  unfold stripExecMem stripExecCell Mem.isLazyFree; dsimp only
  cases hb : bad a
  · simp
  · simp only [↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some kv => rcases kv with ⟨pv, b⟩; cases pv <;> rfl

theorem stripExecMem_isAnon (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).isAnon a = m.isAnon a := by
  unfold stripExecMem stripExecCell Mem.isAnon; dsimp only
  cases hb : bad a
  · simp
  · simp only [↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some kv => rcases kv with ⟨pv, b⟩; cases pv <;> rfl

theorem stripExecMem_allPerm_congr {bad : BitVec 64 → Bool} {m : Memory}
    {p : Option Perm → Bool} (hp : ∀ a, p ((stripExecMem bad m).perm a) = p (m.perm a)) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).allPerm p addr n = m.allPerm p addr n
  | _, 0 => rfl
  | addr, n + 1 => by
    simp only [Mem.allPerm, hp addr, stripExecMem_allPerm_congr hp (addr + 1#64) n]

theorem stripExecMem_countPerm_congr {bad : BitVec 64 → Bool} {m : Memory}
    {p : Option Perm → Bool} (hp : ∀ a, p ((stripExecMem bad m).perm a) = p (m.perm a)) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).countPerm p addr n = m.countPerm p addr n
  | _, 0 => rfl
  | addr, n + 1 => by
    simp only [Mem.countPerm, hp addr, stripExecMem_countPerm_congr hp (addr + 1#64) n]

theorem stripExecMem_allMetaReadable (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).allMetaReadable addr n = m.allMetaReadable addr n
  | _, 0 => rfl
  | addr, n + 1 => by
    simp only [Mem.allMetaReadable, stripExecMem_metaReadable,
      stripExecMem_allMetaReadable bad m (addr + 1#64) n]

theorem stripExecMem_allAnon (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).allAnon addr n = m.allAnon addr n
  | _, 0 => rfl
  | addr, n + 1 => by
    simp only [Mem.allAnon, stripExecMem_isAnon, stripExecMem_allAnon bad m (addr + 1#64) n]

@[local simp] theorem stripExecMem_canRead (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).canRead addr n = m.canRead addr n := by
  unfold Mem.canRead
  rw [stripExecMem_allPerm_congr (stripExecMem_perm_r bad m), stripExecMem_allMetaReadable]

@[local simp] theorem stripExecMem_canWrite (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).canWrite addr n = m.canWrite addr n :=
  stripExecMem_allPerm_congr (stripExecMem_perm_w_not_x bad m) addr n

@[local simp] theorem stripExecMem_canMap (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).canMap addr n = m.canMap addr n :=
  stripExecMem_allPerm_congr (fun a => congrArg (!·) (stripExecMem_perm_mapped bad m a)) addr n

@[local simp] theorem stripExecMem_countRw (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).countRw addr n = m.countRw addr n :=
  stripExecMem_countPerm_congr (stripExecMem_perm_eq_rw bad m) addr n

@[local simp] theorem stripExecMem_allPerm_r (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).allPerm (·.r) addr n = m.allPerm (·.r) addr n :=
  stripExecMem_allPerm_congr (stripExecMem_perm_r bad m) addr n

@[local simp] theorem stripExecMem_allPerm_mapped (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).allPerm (·.mapped) addr n = m.allPerm (·.mapped) addr n :=
  stripExecMem_allPerm_congr (stripExecMem_perm_mapped bad m) addr n

@[local simp] theorem stripExecMem_allPerm_notFrozen (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).allPerm (fun p => !p.frozen) addr n =
      m.allPerm (fun p => !p.frozen) addr n :=
  stripExecMem_allPerm_congr (fun a => congrArg (!·) (stripExecMem_perm_frozen bad m a)) addr n

@[local simp] theorem stripExecMem_allPerm_rw (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).allPerm (· == some Perm.rw) addr n =
      m.allPerm (· == some Perm.rw) addr n :=
  stripExecMem_allPerm_congr (stripExecMem_perm_eq_rw bad m) addr n

@[local simp] theorem stripExecMem_read16 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read16 a = m.read16 a := by
  simp [Mem.read16, stripExecMem_read8]

@[local simp] theorem stripExecMem_read32 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read32 a = m.read32 a := by
  simp [Mem.read32, stripExecMem_read8]

@[local simp] theorem stripExecMem_read64 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read64 a = m.read64 a := by
  simp [Mem.read64, stripExecMem_read8]

@[local simp] theorem stripExecMem_read128 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read128 a = m.read128 a := by
  simp [Mem.read128, stripExecMem_read64]

@[local simp] theorem stripExecMem_readSized (bad : BitVec 64 → Bool) (m : Memory)
    (sz : MemWidth) (signed : Bool) (a : BitVec 64) :
    (stripExecMem bad m).readSized sz signed a = m.readSized sz signed a := by
  cases sz <;> simp [Mem.readSized, stripExecMem_read8]

@[local simp] theorem stripExecMem_readSimdSized (bad : BitVec 64 → Bool) (m : Memory)
    (sz : SimdMemSize) (a : BitVec 64) :
    (stripExecMem bad m).readSimdSized sz a = m.readSimdSized sz a := by
  cases sz <;> simp [Mem.readSimdSized, stripExecMem_read8]

@[local simp] theorem stripExecMem_readBytes (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (base : BitVec 64) (n : Nat),
      (stripExecMem bad m).readBytes base n = m.readBytes base n
  | _, 0 => rfl
  | base, n + 1 => by
    simp only [Mem.readBytes, stripExecMem_read8, stripExecMem_readBytes bad m (base + 1#64) n]

@[local simp] theorem stripExecMem_write8 (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (val : BitVec 8) :
    (stripExecMem bad m).write8 addr val = stripExecMem bad (m.write8 addr val) := by
  ext a
  unfold Mem.write8 stripExecMem stripExecCell
  dsimp only
  by_cases ha : a = addr
  · subst ha; simp only [↓reduceIte]
    cases hb : bad a
    · simp
    · cases hc : m.cells a with
      | none => simp
      | some kv =>
        rcases kv with ⟨pv, b⟩
        cases pv with
        | none => simp
        | some pv' => rcases pv' with ⟨p, v⟩; simp
  · simp [ha]

@[local simp] theorem stripExecMem_write16 (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (val : BitVec 16) :
    (stripExecMem bad m).write16 addr val = stripExecMem bad (m.write16 addr val) := by
  simp [Mem.write16]

@[local simp] theorem stripExecMem_write32 (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (val : BitVec 32) :
    (stripExecMem bad m).write32 addr val = stripExecMem bad (m.write32 addr val) := by
  simp [Mem.write32]

@[local simp] theorem stripExecMem_write64 (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (val : BitVec 64) :
    (stripExecMem bad m).write64 addr val = stripExecMem bad (m.write64 addr val) := by
  simp [Mem.write64]

@[local simp] theorem stripExecMem_write128 (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (val : BitVec 128) :
    (stripExecMem bad m).write128 addr val = stripExecMem bad (m.write128 addr val) := by
  simp [Mem.write128]

@[local simp] theorem stripExecMem_writeSized (bad : BitVec 64 → Bool) (m : Memory)
    (sz : MemWidth) (addr : BitVec 64) (val : BitVec 64) :
    (stripExecMem bad m).writeSized sz addr val = stripExecMem bad (m.writeSized sz addr val) := by
  cases sz <;> simp [Mem.writeSized]

@[local simp] theorem stripExecMem_writeSimdSized (bad : BitVec 64 → Bool) (m : Memory)
    (sz : SimdMemSize) (addr : BitVec 64) (val : BitVec 128) :
    (stripExecMem bad m).writeSimdSized sz addr val =
      stripExecMem bad (m.writeSimdSized sz addr val) := by
  cases sz <;> simp [Mem.writeSimdSized]

@[local simp] theorem stripExecMem_writeBytes (bad : BitVec 64 → Bool) :
    ∀ (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)),
      (stripExecMem bad m).writeBytes base bs = stripExecMem bad (m.writeBytes base bs)
  | _, _, [] => rfl
  | m, base, b :: rest => by
    simp only [Mem.writeBytes, stripExecMem_write8, stripExecMem_writeBytes bad _ (base + 1#64) rest]

@[local simp] theorem stripExecMem_mapZero (bad : BitVec 64 → Bool) (m : Memory)
    (base : BitVec 64) (len : Nat) :
    (stripExecMem bad m).mapZero base len = stripExecMem bad (m.mapZero base len) := by
  conv => lhs; unfold Mem.mapZero
  conv => rhs; unfold stripExecMem Mem.mapZero
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_mapped]
  by_cases hc : (decide ((a - base).toNat < len) && !(m.perm a).mapped) = true
  · simp only [hc, ↓reduceIte, stripExecCell]
    cases hb : bad a <;> simp [stripExecPerm, Perm.rw, Perm.rx]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

@[local simp] theorem stripExecMem_unmapNonFrozen (bad : BitVec 64 → Bool) (m : Memory)
    (base : BitVec 64) (len : Nat) :
    (stripExecMem bad m).unmapNonFrozen base len =
      stripExecMem bad (m.unmapNonFrozen base len) := by
  conv => lhs; unfold Mem.unmapNonFrozen
  conv => rhs; unfold stripExecMem Mem.unmapNonFrozen
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_frozen]
  by_cases h : (decide ((a - base).toNat < len) && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte, stripExecCell]; cases hb : bad a <;> rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

@[local simp] theorem stripExecMem_setPermNonFrozen (bad : BitVec 64 → Bool) (m : Memory)
    (base : BitVec 64) (len : Nat) (p : Perm) (hp : p ≠ Perm.rx) :
    (stripExecMem bad m).setPermNonFrozen base len p =
      stripExecMem bad (m.setPermNonFrozen base len p) := by
  conv => lhs; unfold Mem.setPermNonFrozen
  conv => rhs; unfold stripExecMem Mem.setPermNonFrozen
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_mapped, stripExecMem_perm_frozen,
    stripExecMem_isLazyFree, stripExecMem_isAnon, stripExecMem_read8]
  by_cases h :
      (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte, stripExecCell, stripExecPerm]
    have hne : (p == Perm.rx) = false := beq_false_of_ne hp
    cases hb : bad a <;> simp [hne]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

@[local simp] theorem stripExecMem_zeroNonFrozen (bad : BitVec 64 → Bool) (m : Memory)
    (base : BitVec 64) (len : Nat) :
    (stripExecMem bad m).zeroNonFrozen base len =
      stripExecMem bad (m.zeroNonFrozen base len) := by
  conv => lhs; unfold Mem.zeroNonFrozen
  conv => rhs; unfold stripExecMem Mem.zeroNonFrozen
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_mapped, stripExecMem_perm_frozen, stripExecMem_isAnon]
  by_cases h :
      (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hnf : (m.perm a).frozen = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
    simp only [h, ↓reduceIte, stripExecCell]
    rw [stripExecMem_perm]
    cases hb : bad a
    · rfl
    · simp only [↓reduceIte]
      cases hm : m.perm a with
      | none => rfl
      | some q =>
        rw [hm] at hnf
        simp [stripExecPerm_of_not_frozen hnf]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

@[local simp] theorem stripExecMem_madvFreeNonFrozen (bad : BitVec 64 → Bool) (m : Memory)
    (base : BitVec 64) (len : Nat) :
    (stripExecMem bad m).madvFreeNonFrozen base len =
      stripExecMem bad (m.madvFreeNonFrozen base len) := by
  conv => lhs; unfold Mem.madvFreeNonFrozen
  conv => rhs; unfold stripExecMem Mem.madvFreeNonFrozen
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_mapped, stripExecMem_perm_frozen,
    stripExecMem_isAnon, stripExecMem_read8]
  by_cases h :
      (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hnf : (m.perm a).frozen = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
    simp only [h, ↓reduceIte, stripExecCell]
    rw [stripExecMem_perm]
    cases hb : bad a
    · rfl
    · simp only [↓reduceIte]
      cases hm : m.perm a with
      | none => rfl
      | some q =>
        rw [hm] at hnf
        simp [stripExecPerm_of_not_frozen hnf]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

@[local simp] theorem stripExecMem_remapRw (bad : BitVec 64 → Bool) (m : Memory)
    (oldBase : BitVec 64) (oldSize : Nat) (newBase : BitVec 64) (newSize : Nat) :
    (stripExecMem bad m).remapRw oldBase oldSize newBase newSize =
      stripExecMem bad (m.remapRw oldBase oldSize newBase newSize) := by
  conv => lhs; unfold Mem.remapRw
  conv => rhs; unfold stripExecMem Mem.remapRw
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_frozen, stripExecMem_read8,
    stripExecMem_isLazyFree, stripExecMem_isAnon]
  by_cases hf : (m.perm a).frozen = true
  · simp only [hf]; rfl
  · simp only [hf]
    by_cases hnew : (a - newBase).toNat < newSize
    · simp only [hnew, ↓reduceIte, stripExecCell]
      cases hb : bad a <;> simp [stripExecPerm, Perm.rw, Perm.rx]
    · simp only [hnew, ↓reduceIte]
      by_cases hold : (a - oldBase).toNat < oldSize
      · simp only [hold, ↓reduceIte, stripExecCell]; cases hb : bad a <;> rfl
      · simp only [hold, ↓reduceIte]; rfl

@[local simp] theorem stripExecState_mem (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).mem = stripExecMem bad s.mem := rfl

@[local simp] theorem stripExecState_readReg64 (bad : BitVec 64 → Bool) (s : State) (r : Reg) :
    (stripExecState bad s).readReg64 r = s.readReg64 r := rfl

@[local simp] theorem stripExecState_readReg32 (bad : BitVec 64 → Bool) (s : State) (r : Reg) :
    (stripExecState bad s).readReg32 r = s.readReg32 r := rfl

@[local simp] theorem stripExecState_readReg (bad : BitVec 64 → Bool) (s : State)
    (w : RegWidth) (r : Reg) :
    (stripExecState bad s).readReg w r = s.readReg w r := rfl

@[local simp] theorem stripExecState_readVReg128 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) :
    (stripExecState bad s).readVReg128 r = s.readVReg128 r := rfl

@[local simp] private theorem stripExecState_readVReg128_fn (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).readVReg128 = s.readVReg128 := rfl

@[local simp] theorem stripExecState_readVReg64 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) :
    (stripExecState bad s).readVReg64 r = s.readVReg64 r := rfl

@[local simp] theorem stripExecState_readVReg32 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) :
    (stripExecState bad s).readVReg32 r = s.readVReg32 r := rfl

@[local simp] theorem stripExecState_evalAddrMode (bad : BitVec 64 → Bool) (s : State)
    (addr : AddrMode) :
    evalAddrMode (stripExecState bad s) addr = evalAddrMode s addr := by
  cases addr <;> rfl

@[local simp] theorem stripExecState_writeReg64 (bad : BitVec 64 → Bool) (s : State)
    (r : Reg) (v : BitVec 64) :
    (stripExecState bad s).writeReg64 r v = stripExecState bad (s.writeReg64 r v) := rfl

@[local simp] theorem stripExecState_writeReg32 (bad : BitVec 64 → Bool) (s : State)
    (r : Reg) (v : BitVec 32) :
    (stripExecState bad s).writeReg32 r v = stripExecState bad (s.writeReg32 r v) := rfl

@[local simp] theorem stripExecState_writeReg (bad : BitVec 64 → Bool) (s : State)
    (w : Width) (r : Reg) (v : BitVec 64) :
    (stripExecState bad s).writeReg w r v = stripExecState bad (s.writeReg w r v) := rfl

@[local simp] theorem stripExecState_writeVReg128 (bad : BitVec 64 → Bool) (s : State)
    (r : BitVec 5) (v : BitVec 128) :
    (stripExecState bad s).writeVReg128 r v = stripExecState bad (s.writeVReg128 r v) := rfl

@[local simp] theorem stripExecState_writeVReg64 (bad : BitVec 64 → Bool) (s : State)
    (r : BitVec 5) (v : BitVec 64) :
    (stripExecState bad s).writeVReg64 r v = stripExecState bad (s.writeVReg64 r v) := rfl

@[local simp] theorem stripExecState_writeVReg32 (bad : BitVec 64 → Bool) (s : State)
    (r : BitVec 5) (v : BitVec 32) :
    (stripExecState bad s).writeVReg32 r v = stripExecState bad (s.writeVReg32 r v) := rfl

@[local simp] theorem stripExecState_advancePC (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).advancePC = stripExecState bad s.advancePC := rfl

@[local simp] theorem stripExecState_setPC (bad : BitVec 64 → Bool) (s : State) (pc : BitVec 64) :
    (stripExecState bad s).setPC pc = stripExecState bad (s.setPC pc) := rfl

@[local simp] theorem stripExecState_setPState (bad : BitVec 64 → Bool) (s : State) (ps : PState) :
    (stripExecState bad s).setPState ps = stripExecState bad (s.setPState ps) := rfl

@[local simp] theorem stripExecState_setFpsr (bad : BitVec 64 → Bool) (s : State) (f : BitVec 32) :
    (stripExecState bad s).setFpsr f = stripExecState bad (s.setFpsr f) := rfl

@[local simp] theorem stripExecState_orFpsr (bad : BitVec 64 → Bool) (s : State) (f : BitVec 32) :
    (stripExecState bad s).orFpsr f = stripExecState bad (s.orFpsr f) := rfl

@[local simp] theorem stripExecState_setDit (bad : BitVec 64 → Bool) (s : State) (d : Bool) :
    (stripExecState bad s).setDit d = stripExecState bad (s.setDit d) := rfl

@[local simp] theorem stripExecState_setStatus (bad : BitVec 64 → Bool) (s : State)
    (st : ExecStatus) :
    (stripExecState bad s).setStatus st = stripExecState bad (s.setStatus st) := rfl

@[local simp] theorem stripExecState_stepExclOracle (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).stepExclOracle = stripExecState bad s.stepExclOracle := rfl

@[local simp] theorem stripExecState_setMem (bad : BitVec 64 → Bool) (s : State) (m : Memory) :
    (stripExecState bad s).setMem (stripExecMem bad m) = stripExecState bad (s.setMem m) := rfl

@[local simp] theorem stripExecState_simdStoreRegs (bad : BitVec 64 → Bool) (sz : SimdMemSize)
    (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory),
      simdStoreRegs sz rd k vt ea (stripExecMem bad m) =
        stripExecMem bad (simdStoreRegs sz rd k vt ea m)
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, m => by
    simp only [simdStoreRegs, stripExecMem_writeSimdSized,
      stripExecState_simdStoreRegs bad sz rd k]

@[local simp] theorem stripExecState_simdLoadRegs (bad : BitVec 64 → Bool) (sz : SimdMemSize) :
    ∀ (m : Memory) (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      simdLoadRegs sz (stripExecMem bad m) k vt ea (stripExecState bad s) =
        stripExecState bad (simdLoadRegs sz m k vt ea s)
  | _, 0, _, _, _ => rfl
  | m, k + 1, vt, ea, s => by
    simp only [simdLoadRegs, stripExecMem_readSimdSized, stripExecState_writeVReg128,
      stripExecState_simdLoadRegs bad sz m k]

@[local simp] theorem stripExecState_applySimdResult (bad : BitVec 64 → Bool) (s : State)
    (rd : BitVec 5) (r : Except String (BitVec 128)) :
    applySimdResult (stripExecState bad s) rd r = stripExecState bad (applySimdResult s rd r) := by
  cases r <;> rfl

@[local simp] theorem stripExecState_applySimdSatResult (bad : BitVec 64 → Bool) (s : State)
    (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    applySimdSatResult (stripExecState bad s) rd r f =
      stripExecState bad (applySimdSatResult s rd r f) := by
  cases r <;> cases f <;> rfl

@[local simp] theorem stripExecState_wrapSvcState (bad : BitVec 64 → Bool) (s sRaw : State) :
    wrapSvcState (stripExecState bad s) (stripExecState bad sRaw) =
      stripExecState bad (wrapSvcState s sRaw) := by
  unfold wrapSvcState
  cases s; cases sRaw; dsimp only [stripExecState]
  congr 1
  conv => rhs; unfold stripExecMem
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_frozen]
  split <;> rfl

@[local simp] private theorem stripExecState_regs (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).regs = s.regs := rfl

@[local simp] private theorem stripExecState_vregs (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).vregs = s.vregs := rfl

@[local simp] private theorem stripExecState_sp (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).sp = s.sp := rfl

@[local simp] private theorem stripExecState_pc (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).pc = s.pc := rfl

@[local simp] private theorem stripExecState_pstate (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).pstate = s.pstate := rfl

@[local simp] private theorem stripExecState_tpidrEl0 (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).tpidrEl0 = s.tpidrEl0 := rfl

@[local simp] private theorem stripExecState_fpsr (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).fpsr = s.fpsr := rfl

@[local simp] private theorem stripExecState_dit (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).dit = s.dit := rfl

@[local simp] private theorem stripExecState_exclFails (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).exclFails = s.exclFails := rfl

@[local simp] private theorem stripExecState_status (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).status = s.status := rfl

@[local simp] private theorem stripExecState_os (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).os = s.os := rfl

@[local simp] private theorem stripExecState_fs (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).fs = s.fs := rfl

@[local simp] private theorem stripExecState_physMemAvail (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).physMemAvail = s.physMemAvail := rfl

@[local simp] private theorem stripExecState_brk (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).brk = s.brk := rfl

@[local simp] private theorem stripExecState_brkStart (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).brkStart = s.brkStart := rfl

@[local simp] private theorem stripExecState_sigMask (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).sigMask = s.sigMask := rfl

@[local simp] private theorem stripExecState_sigPending (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).sigPending = s.sigPending := rfl

@[local simp] private theorem stripExecState_sigActions (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).sigActions = s.sigActions := rfl

@[local simp] private theorem stripExecState_getSigAction (bad : BitVec 64 → Bool) (s : State)
    (sig : BitVec 32) :
    (stripExecState bad s).getSigAction sig = s.getSigAction sig := rfl

@[local simp] private theorem stripExecState_sigAltStack (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).sigAltStack = s.sigAltStack := rfl

@[local simp] private theorem stripExecState_trace (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).trace = s.trace := rfl

@[local simp] private theorem stripExecState_mk (bad : BitVec 64 → Bool)
    (regs vregs sp pc pstate mem tpidrEl0 fpsr dit exclFails status os) :
    (CpuState.mk regs vregs sp pc pstate (stripExecMem bad mem) tpidrEl0 fpsr dit exclFails status os : State) =
      stripExecState bad (CpuState.mk regs vregs sp pc pstate mem tpidrEl0 fpsr dit exclFails status os) := rfl

private noncomputable def canonIte {α : Type*} (c : Prop) (t e : α) : α :=
  @ite α c (Classical.propDecidable c) t e

private theorem ite_eq_canonIte {α : Type*} (c : Prop) {d : Decidable c} (t e : α) :
    @ite α c d t e = canonIte c t e := by
  unfold canonIte; cases d <;> cases Classical.propDecidable c <;> first | rfl | contradiction

private noncomputable def canonDecide (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

private theorem decide_eq_canonDecide (p : Prop) {d : Decidable p} :
    @decide p d = canonDecide p := by
  unfold canonDecide; cases d <;> cases Classical.propDecidable p <;> first | rfl | contradiction

private theorem canonIte_fst {α β : Type*} (c : Prop) (t e : α × β) :
    (canonIte c t e).1 = canonIte c t.1 e.1 := by
  unfold canonIte; cases Classical.propDecidable c <;> rfl

private theorem canonIte_snd {α β : Type*} (c : Prop) (t e : α × β) :
    (canonIte c t e).2 = canonIte c t.2 e.2 := by
  unfold canonIte; cases Classical.propDecidable c <;> rfl

private theorem stripExecMem_canonIte (bad : BitVec 64 → Bool) (c : Prop) (t e : Memory) :
    canonIte c (stripExecMem bad t) (stripExecMem bad e) =
      stripExecMem bad (canonIte c t e) := by
  unfold canonIte; cases Classical.propDecidable c <;> rfl

private theorem stripExecState_canonIte (bad : BitVec 64 → Bool) (c : Prop) (t e : State) :
    canonIte c (stripExecState bad t) (stripExecState bad e) =
      stripExecState bad (canonIte c t e) := by
  unfold canonIte; cases Classical.propDecidable c <;> rfl

@[local simp] private theorem stripExecState_ite (bad : BitVec 64 → Bool) (c : Prop) {inst : Decidable c}
    (a b : State) :
    (@ite State c inst (stripExecState bad a) (stripExecState bad b)) =
      stripExecState bad (@ite State c inst a b) := by
  cases inst <;> rfl

@[local simp] private theorem stripExecState_checkRegSPAligned (bad : BitVec 64 → Bool) (s : State)
    (r : Reg) : checkRegSPAligned (stripExecState bad s) r = checkRegSPAligned s r := rfl

@[local simp] private theorem stripExecState_checkAddrSPAligned (bad : BitVec 64 → Bool) (s : State)
    (addr : AddrMode) : checkAddrSPAligned (stripExecState bad s) addr = checkAddrSPAligned s addr := by
  cases addr <;> rfl

@[local simp] private theorem stripExecState_exclWillFail (bad : BitVec 64 → Bool) (s : State) :
    (stripExecState bad s).exclWillFail = s.exclWillFail := rfl

/-! ## 2. Instruction & Syscall Commutation, `NoWeirdExec`, & Immutable `Perm.rx` Cells -/

private theorem execLdr_stripExec (bad : BitVec 64 → Bool) (w : Width) (sz : MemWidth)
    (signed : Bool) (rt : Reg) (addr : AddrMode) (s : State) :
    execLdr w sz signed rt addr (stripExecState bad s) =
      stripExecState bad (execLdr w sz signed rt addr s) := by
  unfold execLdr; dsimp only
  simp only [stripExecState_checkAddrSPAligned, stripExecState_evalAddrMode, stripExecMem_canRead,
    stripExecMem_readSized, stripExecState_mem, stripExecState_setStatus]
  cases (evalAddrMode s addr).2 with
  | none => simp only [stripExecState_writeReg, stripExecState_advancePC, stripExecState_ite]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [stripExecState_writeReg64, stripExecState_writeReg, stripExecState_advancePC,
      stripExecState_ite]

private theorem execStr_stripExec (bad : BitVec 64 → Bool) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (s : State) :
    execStr sz rt addr (stripExecState bad s) =
      stripExecState bad (execStr sz rt addr s) := by
  unfold execStr; dsimp only
  simp only [stripExecState_checkAddrSPAligned, stripExecState_evalAddrMode, stripExecMem_canWrite,
    stripExecMem_writeSized, stripExecState_readReg64, stripExecState_mem, stripExecState_setStatus,
    stripExecState_setMem]
  cases (evalAddrMode s addr).2 with
  | none => simp only [stripExecState_advancePC, stripExecState_ite]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [stripExecState_writeReg64, stripExecState_advancePC, stripExecState_ite]

private theorem execLdp_stripExec (bad : BitVec 64 → Bool) (w : Width) (signed : Bool)
    (rt1 rt2 : Reg) (addr : AddrMode) (s : State) :
    execLdp w signed rt1 rt2 addr (stripExecState bad s) =
      stripExecState bad (execLdp w signed rt1 rt2 addr s) := by
  unfold execLdp; dsimp only
  simp only [stripExecState_checkAddrSPAligned, stripExecState_evalAddrMode, stripExecMem_canRead,
    stripExecMem_readSized, stripExecState_mem, stripExecState_setStatus]
  cases (evalAddrMode s addr).2 with
  | none => simp only [stripExecState_writeReg, stripExecState_advancePC, stripExecState_ite]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [stripExecState_writeReg64, stripExecState_writeReg, stripExecState_advancePC,
      stripExecState_ite]

private theorem execStp_stripExec (bad : BitVec 64 → Bool) (w : Width)
    (rt1 rt2 : Reg) (addr : AddrMode) (s : State) :
    execStp w rt1 rt2 addr (stripExecState bad s) =
      stripExecState bad (execStp w rt1 rt2 addr s) := by
  unfold execStp; dsimp only
  simp only [stripExecState_checkAddrSPAligned, stripExecState_evalAddrMode, stripExecMem_canWrite,
    stripExecMem_writeSized, stripExecState_readReg64, stripExecState_mem, stripExecState_setStatus,
    stripExecState_setMem]
  cases (evalAddrMode s addr).2 with
  | none => simp only [stripExecState_advancePC, stripExecState_ite]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [stripExecState_writeReg64, stripExecState_advancePC, stripExecState_ite]

private theorem execLdrLit_stripExec (bad : BitVec 64 → Bool) (w : Width) (sz : MemWidth)
    (signed : Bool) (rt : Reg) (off : BitVec 64) (s : State) :
    execLdrLit w sz signed rt off (stripExecState bad s) =
      stripExecState bad (execLdrLit w sz signed rt off s) := by
  unfold execLdrLit; dsimp only
  simp only [stripExecState_mem, stripExecState_pc, stripExecMem_canRead, stripExecMem_readSized,
    stripExecState_setStatus, stripExecState_writeReg, stripExecState_advancePC, stripExecState_ite]

private theorem execAddSubImm_stripExec (bad : BitVec 64 → Bool) (w op rd rn imm12 shift12) (s : State) :
    execAddSubImm w op rd rn imm12 shift12 (stripExecState bad s) =
      stripExecState bad (execAddSubImm w op rd rn imm12 shift12 s) := by
  unfold execAddSubImm; dsimp only
  simp only [stripExecState_readReg, stripExecState_writeReg, stripExecState_setPState]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem execAddSubExt_stripExec (bad : BitVec 64 → Bool) (w op rd rn rm ext amt) (s : State) :
    execAddSubExt w op rd rn rm ext amt (stripExecState bad s) =
      stripExecState bad (execAddSubExt w op rd rn rm ext amt s) := by
  unfold execAddSubExt; dsimp only
  simp only [stripExecState_readReg, stripExecState_readReg64, stripExecState_writeReg,
    stripExecState_setPState]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem execAddSubShift_stripExec (bad : BitVec 64 → Bool) (w op rd rn rm sh amt) (s : State) :
    execAddSubShift w op rd rn rm sh amt (stripExecState bad s) =
      stripExecState bad (execAddSubShift w op rd rn rm sh amt s) := by
  unfold execAddSubShift; dsimp only
  simp only [stripExecState_readReg, stripExecState_writeReg, stripExecState_setPState]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem execAddSubCarry_stripExec (bad : BitVec 64 → Bool) (w op rd rn rm) (s : State) :
    execAddSubCarry w op rd rn rm (stripExecState bad s) =
      stripExecState bad (execAddSubCarry w op rd rn rm s) := by
  unfold execAddSubCarry; dsimp only
  simp only [stripExecState_readReg, stripExecState_pstate, stripExecState_writeReg,
    stripExecState_setPState]
  cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;> rfl

private theorem execLogicalImm_stripExec (bad : BitVec 64 → Bool) (w op rd rn mask) (s : State) :
    execLogicalImm w op rd rn mask (stripExecState bad s) =
      stripExecState bad (execLogicalImm w op rd rn mask s) := by
  unfold execLogicalImm; dsimp only
  simp only [stripExecState_readReg, stripExecState_pstate, stripExecState_writeReg,
    stripExecState_setPState]
  cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;> rfl

private theorem execLogicalShift_stripExec (bad : BitVec 64 → Bool) (w op rd rn rm sh amt) (s : State) :
    execLogicalShift w op rd rn rm sh amt (stripExecState bad s) =
      stripExecState bad (execLogicalShift w op rd rn rm sh amt s) := by
  unfold execLogicalShift; dsimp only
  simp only [stripExecState_readReg, stripExecState_pstate, stripExecState_writeReg,
    stripExecState_setPState]
  cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 <;> rfl

private theorem execCondCompare_stripExec (bad : BitVec 64 → Bool) (w isSub isImm rn imm rm nzcv cond) (s : State) :
    execCondCompare w isSub isImm rn imm rm nzcv cond (stripExecState bad s) =
      stripExecState bad (execCondCompare w isSub isImm rn imm rm nzcv cond s) := by
  unfold execCondCompare; dsimp only
  simp only [stripExecState_readReg, stripExecState_pstate, stripExecState_setPState]
  by_cases hc : ConditionHolds cond s.pstate = true
  · simp only [hc, ↓reduceIte]
    cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem execMoveWide_stripExec (bad : BitVec 64 → Bool) (w op rd imm16 hw) (s : State) :
    execMoveWide w op rd imm16 hw (stripExecState bad s) =
      stripExecState bad (execMoveWide w op rd imm16 hw s) := by
  unfold execMoveWide; cases op <;> rfl

private theorem execBitfield_stripExec (bad : BitVec 64 → Bool) (w op rd rn immr imms) (s : State) :
    execBitfield w op rd rn immr imms (stripExecState bad s) =
      stripExecState bad (execBitfield w op rd rn immr imms s) := by
  unfold execBitfield; rfl

private theorem execCondSelect_stripExec (bad : BitVec 64 → Bool) (w op rd rn rm cond) (s : State) :
    execCondSelect w op rd rn rm cond (stripExecState bad s) =
      stripExecState bad (execCondSelect w op rd rn rm cond s) := by
  unfold execCondSelect; rfl

private theorem execDataProc1_stripExec (bad : BitVec 64 → Bool) (w op rd rn) (s : State) :
    execDataProc1 w op rd rn (stripExecState bad s) =
      stripExecState bad (execDataProc1 w op rd rn s) := by
  unfold execDataProc1; rfl

private theorem execDataProc2_stripExec (bad : BitVec 64 → Bool) (w op rd rn rm) (s : State) :
    execDataProc2 w op rd rn rm (stripExecState bad s) =
      stripExecState bad (execDataProc2 w op rd rn rm s) := by
  unfold execDataProc2; rfl

private theorem execDataProc3_stripExec (bad : BitVec 64 → Bool) (w op rd rn rm ra) (s : State) :
    execDataProc3 w op rd rn rm ra (stripExecState bad s) =
      stripExecState bad (execDataProc3 w op rd rn rm ra s) := by
  unfold execDataProc3; rfl

/-- Every pure AArch64 instruction commutes unconditionally with `stripExecState bad`. -/
theorem execInstPure_stripExec (bad : BitVec 64 → Bool) (inst : Instr) (s : State) :
    execInstPure inst (stripExecState bad s) = stripExecState bad (execInstPure inst s) := by
  cases inst with
  | ldr w sz signed rt addr => exact execLdr_stripExec bad w sz signed rt addr s
  | ldrLit w signed rt offset => exact execLdrLit_stripExec bad w _ signed rt offset s
  | str sz rt addr => exact execStr_stripExec bad sz rt addr s
  | ldp w signed rt1 rt2 addr => exact execLdp_stripExec bad w signed rt1 rt2 addr s
  | stp w rt1 rt2 addr => exact execStp_stripExec bad w rt1 rt2 addr s
  | ldnp sz rn rt rt2 offset => exact execLdp_stripExec bad _ false rt rt2 (.Offset rn offset) s
  | stnp sz rn rt rt2 offset => exact execStp_stripExec bad _ rt rt2 (.Offset rn offset) s
  | addSubImm w op rd rn imm12 shift12 => exact execAddSubImm_stripExec bad w op rd rn imm12 shift12 s
  | addSubExt w op rd rn rm ext amt => exact execAddSubExt_stripExec bad w op rd rn rm ext amt s
  | addSubShift w op rd rn rm sh amt => exact execAddSubShift_stripExec bad w op rd rn rm sh amt s
  | addSubCarry w op rd rn rm => exact execAddSubCarry_stripExec bad w op rd rn rm s
  | logicalImm w op rd rn mask => exact execLogicalImm_stripExec bad w op rd rn mask s
  | logicalShift w op rd rn rm sh amt => exact execLogicalShift_stripExec bad w op rd rn rm sh amt s
  | condCompareReg w isSub rn rm nzcv cond => exact execCondCompare_stripExec bad w isSub false rn 0#64 rm nzcv cond s
  | condCompareImm w isSub rn imm5 nzcv cond => exact execCondCompare_stripExec bad w isSub true rn _ .xzr nzcv cond s
  | moveWide w op rd imm16 hw => exact execMoveWide_stripExec bad w op rd imm16 hw s
  | bitfield w op rd rn immr imms => exact execBitfield_stripExec bad w op rd rn immr imms s
  | condSelect w op rd rn rm cond => exact execCondSelect_stripExec bad w op rd rn rm cond s
  | dataProc1 w op rd rn => exact execDataProc1_stripExec bad w op rd rn s
  | dataProc2 w op rd rn rm => exact execDataProc2_stripExec bad w op rd rn rm s
  | dataProc3 w op rd rn rm ra => exact execDataProc3_stripExec bad w op rd rn rm ra s
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    simp only [stripExecState_checkAddrSPAligned, stripExecState_evalAddrMode, stripExecMem_canRead,
      stripExecMem_readSimdSized, stripExecState_mem, stripExecState_setStatus]
    cases (evalAddrMode s addr).2 with
    | none => simp only [stripExecState_writeVReg128, stripExecState_advancePC, stripExecState_ite]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [stripExecState_writeReg64, stripExecState_writeVReg128, stripExecState_advancePC,
        stripExecState_ite]
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    simp only [stripExecState_checkAddrSPAligned, stripExecState_evalAddrMode, stripExecMem_canWrite,
      stripExecMem_writeSimdSized, stripExecState_readVReg128, stripExecState_mem,
      stripExecState_setStatus, stripExecState_setMem]
    cases (evalAddrMode s addr).2 with
    | none => simp only [stripExecState_advancePC, stripExecState_ite]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [stripExecState_writeReg64, stripExecState_advancePC, stripExecState_ite]
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure]
    simp only [stripExecState_checkAddrSPAligned, stripExecState_evalAddrMode, stripExecMem_canRead,
      stripExecMem_readSimdSized, stripExecState_mem, stripExecState_setStatus]
    cases (evalAddrMode s addr).2 with
    | none => simp only [stripExecState_writeVReg128, stripExecState_advancePC, stripExecState_ite]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [stripExecState_writeReg64, stripExecState_writeVReg128, stripExecState_advancePC,
        stripExecState_ite]
  | strSimd sz vt addr =>
    dsimp only [execInstPure]
    simp only [stripExecState_checkAddrSPAligned, stripExecState_evalAddrMode, stripExecMem_canWrite,
      stripExecMem_writeSimdSized, stripExecState_readVReg128, stripExecState_mem,
      stripExecState_setStatus, stripExecState_setMem]
    cases (evalAddrMode s addr).2 with
    | none => simp only [stripExecState_advancePC, stripExecState_ite]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [stripExecState_writeReg64, stripExecState_advancePC, stripExecState_ite]
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [execInstPure]
    by_cases h0 : (opcode == 0b00011#5) = true
    · simp only [h0, ↓reduceIte]
      have hsize : size = 0#2 ∨ size = 1#2 ∨ size = 2#2 ∨ size = 3#2 := by revert size; decide
      cases u with
      | false =>
        rcases hsize with rfl | rfl | rfl | rfl <;>
          (dsimp; simp only [↓ite_eq_canonIte])
      | true =>
        rcases hsize with rfl | rfl | rfl | rfl
        · dsimp; simp only [↓ite_eq_canonIte]
        · dsimp; simp only [↓ite_eq_canonIte]
        · dsimp
          cases evalSimdThreeSameExt q true 2#2 opcode (s.readVReg128 rd) (s.readVReg128 rn)
              (s.readVReg128 rm) <;>
            cases evalSimdThreeSameExtSatFlags q true 2#2 opcode (s.readVReg128 rn)
              (s.readVReg128 rm) <;> rfl
        · dsimp
          cases evalSimdThreeSameExt q true 3#2 opcode (s.readVReg128 rd) (s.readVReg128 rn)
              (s.readVReg128 rm) <;>
            cases evalSimdThreeSameExtSatFlags q true 3#2 opcode (s.readVReg128 rn)
              (s.readVReg128 rm) <;> rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      simp only [stripExecState_readVReg128, stripExecState_writeVReg128,
        stripExecState_advancePC, stripExecState_applySimdSatResult,
        ↓ite_eq_canonIte, stripExecState_canonIte]
  | _ =>
    dsimp only [execInstPure]
    simp only [stripExecState_regs, stripExecState_vregs, stripExecState_sp, stripExecState_pc,
      stripExecState_pstate, stripExecState_mem, stripExecState_tpidrEl0, stripExecState_fpsr,
      stripExecState_dit, stripExecState_exclFails, stripExecState_status, stripExecState_os,
      stripExecState_checkRegSPAligned, stripExecState_exclWillFail,
      stripExecState_readReg64, stripExecState_readReg32, stripExecState_readReg,
      stripExecState_readVReg128, stripExecState_readVReg128_fn, stripExecState_readVReg64,
      stripExecState_readVReg32,
      stripExecMem_canRead, stripExecMem_canWrite,
      stripExecMem_readSized, stripExecMem_readSimdSized,
      stripExecMem_write8, stripExecMem_write16, stripExecMem_write32, stripExecMem_write64,
      stripExecMem_writeSized, stripExecMem_writeSimdSized,
      stripExecState_simdStoreRegs, stripExecState_simdLoadRegs,
      stripExecState_writeReg64, stripExecState_writeReg32, stripExecState_writeReg,
      stripExecState_writeVReg128, stripExecState_writeVReg64, stripExecState_writeVReg32,
      stripExecState_advancePC, stripExecState_setPC, stripExecState_setPState,
      stripExecState_setFpsr, stripExecState_orFpsr, stripExecState_setDit,
      stripExecState_setStatus, stripExecState_stepExclOracle, stripExecState_setMem,
      stripExecState_mk, stripExecState_applySimdResult, stripExecState_applySimdSatResult,
      ↓ite_eq_canonIte, ↓decide_eq_canonDecide, canonIte_fst, canonIte_snd,
      stripExecMem_canonIte, stripExecState_canonIte]

/-! ### `Perm` & Non-Writable Cell Preservation across `execInstPure` -/

private theorem perm_write8_eq (m : Memory) (addr : BitVec 64) (val : BitVec 8) (a : BitVec 64) :
    (m.write8 addr val).perm a = m.perm a := by
  unfold Mem.write8 Mem.perm
  by_cases h : a = addr
  · subst h; simp only [↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some kv => rcases kv with ⟨pv, b⟩; cases pv <;> rfl
  · simp [h]

private theorem perm_write16_eq (m : Memory) (addr : BitVec 64) (v : BitVec 16) (a : BitVec 64) :
    (m.write16 addr v).perm a = m.perm a := by simp [Mem.write16, perm_write8_eq]

private theorem perm_write32_eq (m : Memory) (addr : BitVec 64) (v : BitVec 32) (a : BitVec 64) :
    (m.write32 addr v).perm a = m.perm a := by simp [Mem.write32, perm_write8_eq]

private theorem perm_write64_eq (m : Memory) (addr : BitVec 64) (v : BitVec 64) (a : BitVec 64) :
    (m.write64 addr v).perm a = m.perm a := by simp [Mem.write64, perm_write8_eq]

private theorem perm_write128_eq (m : Memory) (addr : BitVec 64) (v : BitVec 128) (a : BitVec 64) :
    (m.write128 addr v).perm a = m.perm a := by simp [Mem.write128, perm_write64_eq]

private theorem perm_writeSized_eq (m : Memory) (sz : MemWidth) (addr : BitVec 64) (v : BitVec 64)
    (a : BitVec 64) :
    (m.writeSized sz addr v).perm a = m.perm a := by
  cases sz <;> simp [Mem.writeSized, perm_write8_eq, perm_write16_eq, perm_write32_eq, perm_write64_eq]

private theorem perm_writeSimdSized_eq (m : Memory) (sz : SimdMemSize) (addr : BitVec 64)
    (v : BitVec 128) (a : BitVec 64) :
    (m.writeSimdSized sz addr v).perm a = m.perm a := by
  cases sz <;>
    simp [Mem.writeSimdSized, perm_write8_eq, perm_write16_eq, perm_write32_eq,
      perm_write64_eq, perm_write128_eq]

private theorem perm_simdStoreRegs_eq (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory) (a : BitVec 64),
      (simdStoreRegs sz rd k vt ea m).perm a = m.perm a
  | 0, _, _, _, _ => rfl
  | k + 1, vt, ea, m, a => by
    simp only [simdStoreRegs, perm_simdStoreRegs_eq sz rd k, perm_writeSimdSized_eq]

private theorem perm_writeBytes_eq :
    ∀ (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64),
      (m.writeBytes base bs).perm a = m.perm a
  | _, _, [], _ => rfl
  | m, base, _ :: rest, a => by
    simp only [Mem.writeBytes, perm_writeBytes_eq _ (base + 1#64) rest a, perm_write8_eq]

private theorem allPerm_pointwise {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} :
    ∀ {n : Nat}, m.allPerm p addr n = true →
      ∀ i, i < n → p (m.perm (addr + BitVec.ofNat 64 i)) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, 0, _ => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    simpa using h.1
  | n + 1, h, i + 1, hi => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    have ih := allPerm_pointwise h.2 i (Nat.lt_of_succ_lt_succ hi)
    have haddr : (addr + 1#64) + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by
      bv_omega
    rwa [haddr] at ih

private theorem cells_write8_of_not_w {m : Memory} {addr a : BitVec 64} {val : BitVec 8}
    (hw : (m.perm addr).w = true) (hnw : (m.perm a).w = false) :
    (m.write8 addr val).cells a = m.cells a := by
  have hne : a ≠ addr := by intro heq; subst heq; rw [hw] at hnw; cases hnw
  unfold Mem.write8; simp [hne]

private theorem canWrite_perm_w {m : Memory} {addr : BitVec 64} {n i : Nat}
    (hw : m.canWrite addr n = true) (hi : i < n) :
    (m.perm (addr + BitVec.ofNat 64 i)).w = true := by
  have hp := allPerm_pointwise hw i hi
  simp only [Bool.and_eq_true] at hp
  exact hp.1

private theorem cells_write_n_of_canWrite {m : Memory} {addr a : BitVec 64} {n : Nat}
    (hw : m.canWrite addr n = true) (hnw : (m.perm a).w = false) :
    ∀ {i : Nat} (_hi : i < n) (val : BitVec 8),
      (m.write8 (addr + BitVec.ofNat 64 i) val).cells a = m.cells a := fun hi _ =>
  cells_write8_of_not_w (canWrite_perm_w hw hi) hnw

private theorem cells_write16_of_canWrite {m : Memory} {addr a : BitVec 64} {val : BitVec 16}
    (hw : m.canWrite addr 2 = true) (hnw : (m.perm a).w = false) :
    (m.write16 addr val).cells a = m.cells a := by
  unfold Mem.write16
  have hw0 := canWrite_perm_w hw (i := 0) (by decide)
  have hw1 := canWrite_perm_w hw (i := 1) (by decide)
  rw [cells_write8_of_not_w (by rw [perm_write8_eq]; exact hw1) (by rw [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w hw0 hnw]

private theorem cells_write32_of_canWrite {m : Memory} {addr a : BitVec 64} {val : BitVec 32}
    (hw : m.canWrite addr 4 = true) (hnw : (m.perm a).w = false) :
    (m.write32 addr val).cells a = m.cells a := by
  unfold Mem.write32
  have hw0 := canWrite_perm_w hw (i := 0) (by decide)
  have hw1 := canWrite_perm_w hw (i := 1) (by decide)
  have hw2 := canWrite_perm_w hw (i := 2) (by decide)
  have hw3 := canWrite_perm_w hw (i := 3) (by decide)
  rw [cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hw3) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hw2) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hw1) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w hw0 hnw]

private theorem cells_write64_of_canWrite {m : Memory} {addr a : BitVec 64} {val : BitVec 64}
    (hw : m.canWrite addr 8 = true) (hnw : (m.perm a).w = false) :
    (m.write64 addr val).cells a = m.cells a := by
  unfold Mem.write64
  have hwi : ∀ i < 8, (m.perm (addr + BitVec.ofNat 64 i)).w = true := fun i hi => canWrite_perm_w hw hi
  rw [cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hwi 7 (by decide)) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hwi 6 (by decide)) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hwi 5 (by decide)) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hwi 4 (by decide)) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hwi 3 (by decide)) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hwi 2 (by decide)) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w (by simp only [perm_write8_eq]; exact hwi 1 (by decide)) (by simp only [perm_write8_eq]; exact hnw),
      cells_write8_of_not_w (hwi 0 (by decide)) hnw]

private theorem canWrite_sub {m : Memory} {addr : BitVec 64} {n off k : Nat}
    (hw : m.canWrite addr n = true) (hle : off + k ≤ n) :
    m.canWrite (addr + BitVec.ofNat 64 off) k = true := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    have htail := ih (off := off + 1) (by omega)
    unfold Mem.canWrite at hw htail ⊢
    unfold Mem.allPerm
    have h0 := allPerm_pointwise hw off (by omega)
    have heq : (addr + BitVec.ofNat 64 off) + 1#64 = addr + BitVec.ofNat 64 (off + 1) := by bv_omega
    rw [heq, Bool.and_eq_true]; exact ⟨h0, htail⟩

private theorem cells_write128_of_canWrite {m : Memory} {addr a : BitVec 64} {val : BitVec 128}
    (hw : m.canWrite addr 16 = true) (hnw : (m.perm a).w = false) :
    (m.write128 addr val).cells a = m.cells a := by
  unfold Mem.write128
  have hw0 : m.canWrite addr 8 = true := by
    simpa using canWrite_sub hw (off := 0) (k := 8) (by decide)
  have hw8 : (m.write64 addr (val.extractLsb' 0 64)).canWrite (addr + 8#64) 8 = true := by
    have h := canWrite_sub hw (off := 8) (k := 8) (by decide)
    have hcong : ∀ (b : BitVec 64) (n : Nat),
        (m.write64 addr (val.extractLsb' 0 64)).canWrite b n = m.canWrite b n := fun b n => by
      induction n generalizing b with
      | zero => rfl
      | succ n ih =>
        unfold Mem.canWrite at ih ⊢; unfold Mem.allPerm
        rw [perm_write64_eq, ih]
    rw [hcong]; exact h
  rw [cells_write64_of_canWrite hw8 (by rw [perm_write64_eq]; exact hnw),
      cells_write64_of_canWrite hw0 hnw]

private theorem cells_writeSized_of_canWrite {m : Memory} {sz : MemWidth} {addr a : BitVec 64}
    {val : BitVec 64} (hw : m.canWrite addr sz.bytes = true) (hnw : (m.perm a).w = false) :
    (m.writeSized sz addr val).cells a = m.cells a := by
  cases sz with
  | B8 => exact cells_write8_of_not_w (by simpa using canWrite_perm_w hw (i := 0) (by decide)) hnw
  | H16 => exact cells_write16_of_canWrite hw hnw
  | W32 => exact cells_write32_of_canWrite hw hnw
  | X64 => exact cells_write64_of_canWrite hw hnw

private theorem cells_writeSimdSized_of_canWrite {m : Memory} {sz : SimdMemSize}
    {addr a : BitVec 64} {val : BitVec 128}
    (hw : m.canWrite addr sz.bytes = true) (hnw : (m.perm a).w = false) :
    (m.writeSimdSized sz addr val).cells a = m.cells a := by
  cases sz with
  | B8 => exact cells_write8_of_not_w (by simpa using canWrite_perm_w hw (i := 0) (by decide)) hnw
  | H16 => exact cells_write16_of_canWrite hw hnw
  | S32 => exact cells_write32_of_canWrite hw hnw
  | D64 => exact cells_write64_of_canWrite hw hnw
  | Q128 => exact cells_write128_of_canWrite hw hnw

private theorem canWrite_writeSimdSized_eq (m : Memory) (sz : SimdMemSize) (addr : BitVec 64)
    (v : BitVec 128) (b : BitVec 64) (n : Nat) :
    (m.writeSimdSized sz addr v).canWrite b n = m.canWrite b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    unfold Mem.canWrite at ih ⊢; unfold Mem.allPerm
    rw [perm_writeSimdSized_eq, ih]

private theorem canWrite_writeSized_eq (m : Memory) (sz : MemWidth) (addr : BitVec 64)
    (v : BitVec 64) (b : BitVec 64) (n : Nat) :
    (m.writeSized sz addr v).canWrite b n = m.canWrite b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    unfold Mem.canWrite at ih ⊢; unfold Mem.allPerm
    rw [perm_writeSized_eq, ih]

private theorem cells_simdStoreRegs_of_canWrite (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea a : BitVec 64) (m : Memory),
      m.canWrite ea (k * sz.bytes) = true → (m.perm a).w = false →
      (simdStoreRegs sz rd k vt ea m).cells a = m.cells a
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, vt, ea, a, m, hw, hnw => by
    unfold simdStoreRegs
    have hmul : sz.bytes + k * sz.bytes = (k + 1) * sz.bytes := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hw0 : m.canWrite ea sz.bytes = true := by
      simpa using canWrite_sub hw (off := 0) (k := sz.bytes) (by omega)
    have hwk : (m.writeSimdSized sz ea (rd vt)).canWrite
        (ea + BitVec.ofNat 64 sz.bytes) (k * sz.bytes) = true := by
      rw [canWrite_writeSimdSized_eq]
      exact canWrite_sub hw (off := sz.bytes) (k := k * sz.bytes) (by omega)
    rw [cells_simdStoreRegs_of_canWrite sz rd k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) a _
          hwk (by rw [perm_writeSimdSized_eq]; exact hnw),
        cells_writeSimdSized_of_canWrite hw0 hnw]

@[local simp] private theorem simdLoadRegs_mem_eq (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m k vt ea s).mem = s.mem
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, s => by
    simp only [simdLoadRegs, simdLoadRegs_mem_eq sz m k]; rfl

@[local simp] private theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := rfl
@[local simp] private theorem writeReg32_mem (s : State) (r : Reg) (v : BitVec 32) : (s.writeReg32 r v).mem = s.mem := rfl
@[local simp] private theorem writeReg_mem (s : State) (w : Width) (r : Reg) (v : BitVec 64) : (s.writeReg w r v).mem = s.mem := rfl
@[local simp] private theorem writeVReg128_mem (s : State) (r : BitVec 5) (v : BitVec 128) : (s.writeVReg128 r v).mem = s.mem := rfl
@[local simp] private theorem writeVReg64_mem (s : State) (r : BitVec 5) (v : BitVec 64) : (s.writeVReg64 r v).mem = s.mem := rfl
@[local simp] private theorem writeVReg32_mem (s : State) (r : BitVec 5) (v : BitVec 32) : (s.writeVReg32 r v).mem = s.mem := rfl
@[local simp] private theorem advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl
@[local simp] private theorem setPC_mem (s : State) (p : BitVec 64) : (s.setPC p).mem = s.mem := rfl
@[local simp] private theorem setPState_mem (s : State) (p : PState) : (s.setPState p).mem = s.mem := rfl
@[local simp] private theorem setFpsr_mem (s : State) (f : BitVec 32) : (s.setFpsr f).mem = s.mem := rfl
@[local simp] private theorem orFpsr_mem (s : State) (f : BitVec 32) : (s.orFpsr f).mem = s.mem := rfl
@[local simp] private theorem setDit_mem (s : State) (d : Bool) : (s.setDit d).mem = s.mem := rfl
@[local simp] private theorem setStatus_mem (s : State) (st : ExecStatus) : (s.setStatus st).mem = s.mem := rfl
@[local simp] private theorem stepExclOracle_mem (s : State) : s.stepExclOracle.mem = s.mem := rfl
@[local simp] private theorem setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[local simp] private theorem setFs_mem (s : State) (fs : FsState) : (s.setFs fs).mem = s.mem := rfl
@[local simp] private theorem appendTrace_mem (s : State) (evs : List TraceEvent) : (s.appendTrace evs).mem = s.mem := rfl
@[local simp] private theorem setBrk_mem (s : State) (b : BitVec 64) : (s.setBrk b).mem = s.mem := rfl
@[local simp] private theorem setPhysMemAvail_mem (s : State) (n : Nat) : (s.setPhysMemAvail n).mem = s.mem := rfl
@[local simp] private theorem setSigMask_mem (s : State) (m : BitVec 64) : (s.setSigMask m).mem = s.mem := rfl
@[local simp] private theorem setSigPending_mem (s : State) (m : BitVec 64) : (s.setSigPending m).mem = s.mem := rfl
@[local simp] private theorem setSigAction_mem (s : State) (sig : BitVec 32) (sa : SigAction) :
    (s.setSigAction sig sa).mem = s.mem := rfl
@[local simp] private theorem setSigAltStack_mem (s : State) (sas : SigAltStack) :
    (s.setSigAltStack sas).mem = s.mem := rfl
@[local simp] private theorem applySimdResult_mem (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).mem = s.mem := by cases r <;> rfl
@[local simp] private theorem applySimdSatResult_mem (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    (applySimdSatResult s rd r f).mem = s.mem := by cases r <;> cases f <;> rfl
@[local simp] private theorem match_wb_mem (wb : Option (Reg × BitVec 64)) (s : State) :
    (match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s).mem = s.mem := by
  cases wb with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
@[local simp] private theorem ite_mem (c : Prop) {inst : Decidable c} (a b : State) :
    (@ite State c inst a b).mem = @ite Memory c inst a.mem b.mem := by cases inst <;> rfl

private theorem eq_true_of_not_bang {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b
  · exfalso; exact h rfl
  · rfl

set_option maxHeartbeats 1200000 in
private theorem execInstPure_mem_perm_and_not_w (inst : Instr) (s : State) (a : BitVec 64) :
    (execInstPure inst s).mem.perm a = s.mem.perm a ∧
    ((s.mem.perm a).w = false → (execInstPure inst s).mem.cells a = s.mem.cells a) := by
  have hid : ∀ {s' : State}, s'.mem = s.mem →
      s'.mem.perm a = s.mem.perm a ∧ ((s.mem.perm a).w = false → s'.mem.cells a = s.mem.cells a) :=
    fun h => ⟨by rw [h], fun _ => by rw [h]⟩
  have hstp : ∀ (w : Width) (rt1 rt2 : Reg) (addr : AddrMode),
      (execStp w rt1 rt2 addr s).mem.perm a = s.mem.perm a ∧
      ((s.mem.perm a).w = false → (execStp w rt1 rt2 addr s).mem.cells a = s.mem.cells a) := by
    intro w rt1 rt2 addr
    unfold execStp; dsimp only
    split
    · exact hid rfl
    · cases w <;> (
        dsimp only
        split
        · exact hid rfl
        · rename_i hw
          have hw' := eq_true_of_not_bang hw
          simp only [Bool.and_eq_true] at hw'
          cases (evalAddrMode s addr).2 with
          | none =>
            dsimp only; simp only [advancePC_mem, setMem_mem]
            exact ⟨by simp [perm_writeSized_eq], fun hnw =>
              (cells_writeSized_of_canWrite (by rw [canWrite_writeSized_eq]; exact hw'.2)
                (by rw [perm_writeSized_eq]; exact hnw)).trans
                (cells_writeSized_of_canWrite hw'.1 hnw)⟩
          | some p =>
            rcases p with ⟨_, _⟩; dsimp only; simp only [advancePC_mem, writeReg64_mem, setMem_mem]
            exact ⟨by simp [perm_writeSized_eq], fun hnw =>
              (cells_writeSized_of_canWrite (by rw [canWrite_writeSized_eq]; exact hw'.2)
                (by rw [perm_writeSized_eq]; exact hnw)).trans
                (cells_writeSized_of_canWrite hw'.1 hnw)⟩)
  cases inst with
  | str sz rt addr =>
    dsimp only [execInstPure]; unfold execStr; dsimp only
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · rename_i hw
        have hw' := eq_true_of_not_bang hw
        cases (evalAddrMode s addr).2 with
        | none => exact ⟨perm_writeSized_eq _ _ _ _ _, fun hnw => cells_writeSized_of_canWrite hw' hnw⟩
        | some p =>
          rcases p with ⟨_, _⟩
          exact ⟨perm_writeSized_eq _ _ _ _ _, fun hnw => cells_writeSized_of_canWrite hw' hnw⟩
  | stp w rt1 rt2 addr => exact hstp w rt1 rt2 addr
  | stnp sz rn rt rt2 offset => exact hstp (match sz with | .X64 => .W64 | _ => .W32) rt rt2 (.Offset rn offset)
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · cases isLoad
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact hid rfl
          · rename_i hw
            have hw' := eq_true_of_not_bang hw
            exact ⟨perm_writeSized_eq _ _ _ _ _, fun hnw => cells_writeSized_of_canWrite hw' hnw⟩
        · exact hid (by simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem, writeReg_mem, ite_self])
  | stxr sz _ rs rn rt =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · split
        · exact hid rfl
        · rename_i hw
          have hw' := eq_true_of_not_bang hw
          split
          · exact hid rfl
          · exact ⟨perm_writeSized_eq _ _ _ _ _, fun hnw => cells_writeSized_of_canWrite hw' hnw⟩
  | strSimd sz vt addr =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · rename_i hw
        have hw' := eq_true_of_not_bang hw
        cases (evalAddrMode s addr).2 with
        | none => exact ⟨perm_writeSimdSized_eq _ _ _ _ _, fun hnw => cells_writeSimdSized_of_canWrite hw' hnw⟩
        | some p =>
          rcases p with ⟨_, _⟩
          exact ⟨perm_writeSimdSized_eq _ _ _ _ _, fun hnw => cells_writeSimdSized_of_canWrite hw' hnw⟩
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · cases sz <;> (
        dsimp only
        split
        · exact hid rfl
        · rename_i hw
          have hw' := eq_true_of_not_bang hw
          simp only [Bool.and_eq_true] at hw'
          cases (evalAddrMode s addr).2 with
          | none =>
            dsimp only; simp only [advancePC_mem, setMem_mem]
            exact ⟨by simp [perm_writeSimdSized_eq], fun hnw =>
              (cells_writeSimdSized_of_canWrite (by rw [canWrite_writeSimdSized_eq]; exact hw'.2)
                (by rw [perm_writeSimdSized_eq]; exact hnw)).trans
                (cells_writeSimdSized_of_canWrite hw'.1 hnw)⟩
          | some p =>
            rcases p with ⟨_, _⟩; dsimp only; simp only [advancePC_mem, writeReg64_mem, setMem_mem]
            exact ⟨by simp [perm_writeSimdSized_eq], fun hnw =>
              (cells_writeSimdSized_of_canWrite (by rw [canWrite_writeSimdSized_eq]; exact hw'.2)
                (by rw [perm_writeSimdSized_eq]; exact hnw)).trans
                (cells_writeSimdSized_of_canWrite hw'.1 hnw)⟩)
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · by_cases h0 : (opcode.extractLsb' 1 2 == 0#2) = true
        · simp only [h0, ↓reduceIte]
          split
          · exact hid rfl
          · rename_i hw
            have hw' := eq_true_of_not_bang hw
            exact ⟨perm_write8_eq _ _ _ _, fun hnw =>
              cells_write8_of_not_w (by simpa using canWrite_perm_w hw' (i := 0) (by decide)) hnw⟩
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : (opcode.extractLsb' 1 2 == 1#2) = true
          · simp only [h1, ↓reduceIte]
            split
            · exact hid rfl
            · rename_i hw
              have hw' := eq_true_of_not_bang hw
              exact ⟨perm_write16_eq _ _ _ _, fun hnw => cells_write16_of_canWrite hw' hnw⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (size.extractLsb' 0 1 == 0#1) = true
            · simp only [h2, ↓reduceIte]
              split
              · exact hid rfl
              · rename_i hw
                have hw' := eq_true_of_not_bang hw
                exact ⟨perm_write32_eq _ _ _ _, fun hnw => cells_write32_of_canWrite hw' hnw⟩
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              split
              · exact hid rfl
              · rename_i hw
                have hw' := eq_true_of_not_bang hw
                exact ⟨perm_write64_eq _ _ _ _, fun hnw => cells_write64_of_canWrite hw' hnw⟩
  | stxp sz _ rs rn rt rt2 =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · split
        · exact hid rfl
        · rename_i hw
          have hw' := eq_true_of_not_bang hw
          split
          · exact hid rfl
          · have hw1 : s.mem.canWrite (s.readReg64 rn) sz.bytes = true := by
              cases sz <;> simpa using canWrite_sub hw' (off := 0) (k := _) (by decide)
            have hw2 : (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).canWrite
                (s.readReg64 rn + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
              rw [canWrite_writeSized_eq]
              cases sz <;> exact canWrite_sub hw' (off := _) (k := _) (by decide)
            exact ⟨by simp [perm_writeSized_eq], fun hnw =>
              (cells_writeSized_of_canWrite hw2 (by rw [perm_writeSized_eq]; exact hnw)).trans
                (cells_writeSized_of_canWrite hw1 hnw)⟩
  | cas sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · split
        · exact hid rfl
        · rename_i hw
          have hw' := eq_true_of_not_bang hw
          simp only [Bool.and_eq_true] at hw'
          simp only [advancePC_mem, writeReg_mem, ite_mem, setMem_mem]
          cases sz <;> (
            dsimp only
            split
            · exact ⟨perm_writeSized_eq _ _ _ _ _, fun hnw => cells_writeSized_of_canWrite hw'.2 hnw⟩
            · exact hid rfl)
  | casp sz _ _ rs rs2 rn rt rt2 =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · split
        · exact hid rfl
        · rename_i hw
          have hw' := eq_true_of_not_bang hw
          simp only [Bool.and_eq_true] at hw'
          have hw1 : s.mem.canWrite (s.readReg64 rn) sz.bytes = true := by
            cases sz <;> simpa using canWrite_sub hw'.2 (off := 0) (k := _) (by decide)
          have hw2 : (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).canWrite
              (s.readReg64 rn + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
            rw [canWrite_writeSized_eq]
            cases sz <;> exact canWrite_sub hw'.2 (off := _) (k := _) (by decide)
          simp only [advancePC_mem, writeReg_mem, ite_mem, setMem_mem]
          cases sz <;> (
            dsimp only
            split
            · exact ⟨by simp [perm_writeSized_eq], fun hnw =>
                (cells_writeSized_of_canWrite hw2 (by rw [perm_writeSized_eq]; exact hnw)).trans
                  (cells_writeSized_of_canWrite hw1 hnw)⟩
            · exact hid rfl)
  | atomicRmw op sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · split
        · exact hid rfl
        · rename_i hw
          have hw' := eq_true_of_not_bang hw
          simp only [Bool.and_eq_true] at hw'
          exact ⟨perm_writeSized_eq _ _ _ _ _, fun hnw => cells_writeSized_of_canWrite hw'.2 hnw⟩
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · split
        · split
          · exact hid rfl
          · rename_i hw
            have hw' := eq_true_of_not_bang hw
            exact ⟨perm_writeSized_eq _ _ _ _ _, fun hnw => cells_writeSized_of_canWrite hw' hnw⟩
        · exact hid (by simp only [ite_mem, setStatus_mem, advancePC_mem, writeReg_mem, ite_self])
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · rename_i hw
        have hw' := eq_true_of_not_bang hw
        simp only [Bool.and_eq_true] at hw'
        exact ⟨by simp [perm_writeSimdSized_eq], fun hnw =>
          (cells_writeSimdSized_of_canWrite (by rw [canWrite_writeSimdSized_eq]; exact hw'.2)
            (by rw [perm_writeSimdSized_eq]; exact hnw)).trans
            (cells_writeSimdSized_of_canWrite hw'.1 hnw)⟩
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · cases isLoad
        · simp only [Bool.false_eq_true, ↓reduceIte]
          set msz : MemWidth :=
            if (opcode.extractLsb' 1 2 == 0#2) = true then MemWidth.B8
            else if (opcode.extractLsb' 1 2 == 1#2) = true then MemWidth.H16
            else if (size.extractLsb' 0 1 == 0#1) = true then MemWidth.W32
            else MemWidth.X64
          split
          · exact hid rfl
          · rename_i hw
            have hw' := eq_true_of_not_bang hw
            simp only [ite_mem, advancePC_mem, writeReg64_mem, setMem_mem, ite_self]
            exact ⟨perm_writeSized_eq _ _ _ _ _, fun hnw => cells_writeSized_of_canWrite hw' hnw⟩
        · exact hid (by simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem,
            writeReg64_mem, writeVReg128_mem, ite_self])
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · split
      · exact hid rfl
      · cases isLoad
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact hid rfl
          · rename_i hval _ hw
            have hw' := eq_true_of_not_bang hw
            have hselem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
              have h1 : ((!validSimdLdStSingle scale sBit size) || !(selem == 2 || selem == 3 || selem == 4)) = false :=
                Bool.eq_false_iff.mpr hval
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at h1
              rcases h1.2 with (h | h) | h <;> simp [h]
            set msz := simdLdStSingleWidth scale size
            have hw0 : s.mem.canWrite (s.readReg64 rn) msz.bytes = true := by
              simpa using canWrite_sub hw' (off := 0) (k := msz.bytes)
                (by rcases hselem with rfl | rfl | rfl <;> omega)
            have hw1 : s.mem.canWrite (s.readReg64 rn + BitVec.ofNat 64 msz.bytes) msz.bytes = true :=
              canWrite_sub hw' (off := msz.bytes) (k := msz.bytes)
                (by rcases hselem with rfl | rfl | rfl <;> omega)
            simp only [ite_mem, advancePC_mem, writeReg64_mem, setMem_mem, ite_self]
            rcases hselem with rfl | rfl | rfl
            · simp only [show ¬(2 ≥ 3) by decide, show ¬(2 ≥ 4) by decide, ↓reduceIte]
              exact ⟨by simp [perm_writeSized_eq], fun hnw =>
                (cells_writeSized_of_canWrite (by rw [canWrite_writeSized_eq]; exact hw1)
                  (by rw [perm_writeSized_eq]; exact hnw)).trans
                  (cells_writeSized_of_canWrite hw0 hnw)⟩
            · simp only [show (3 ≥ 3) by decide, show ¬(3 ≥ 4) by decide, ↓reduceIte]
              have hw2 : s.mem.canWrite
                  (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
                have h := canWrite_sub hw' (off := msz.bytes + msz.bytes) (k := msz.bytes) (by omega)
                rwa [show s.readReg64 rn + BitVec.ofNat 64 (msz.bytes + msz.bytes) =
                  s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes by bv_omega] at h
              exact ⟨by simp [perm_writeSized_eq], fun hnw => by
                rw [cells_writeSized_of_canWrite (by simp only [canWrite_writeSized_eq]; exact hw2)
                      (by simp only [perm_writeSized_eq]; exact hnw),
                    cells_writeSized_of_canWrite (by rw [canWrite_writeSized_eq]; exact hw1)
                      (by rw [perm_writeSized_eq]; exact hnw),
                    cells_writeSized_of_canWrite hw0 hnw]⟩
            · simp only [show (4 ≥ 3) by decide, show (4 ≥ 4) by decide, ↓reduceIte]
              have hw2 : s.mem.canWrite
                  (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
                have h := canWrite_sub hw' (off := msz.bytes + msz.bytes) (k := msz.bytes) (by omega)
                rwa [show s.readReg64 rn + BitVec.ofNat 64 (msz.bytes + msz.bytes) =
                  s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes by bv_omega] at h
              have hw3 : s.mem.canWrite
                  (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)
                  msz.bytes = true := by
                have h := canWrite_sub hw' (off := msz.bytes + msz.bytes + msz.bytes) (k := msz.bytes) (by omega)
                rwa [show s.readReg64 rn + BitVec.ofNat 64 (msz.bytes + msz.bytes + msz.bytes) =
                  s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes +
                    BitVec.ofNat 64 msz.bytes by bv_omega] at h
              exact ⟨by simp [perm_writeSized_eq], fun hnw => by
                rw [cells_writeSized_of_canWrite (by simp only [canWrite_writeSized_eq]; exact hw3)
                      (by simp only [perm_writeSized_eq]; exact hnw),
                    cells_writeSized_of_canWrite (by simp only [canWrite_writeSized_eq]; exact hw2)
                      (by simp only [perm_writeSized_eq]; exact hnw),
                    cells_writeSized_of_canWrite (by rw [canWrite_writeSized_eq]; exact hw1)
                      (by rw [perm_writeSized_eq]; exact hnw),
                    cells_writeSized_of_canWrite hw0 hnw]⟩
        · exact hid (by simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem,
            writeReg64_mem, writeVReg128_mem, ite_self])
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · exact hid rfl
        · rename_i hw
          have hw' := eq_true_of_not_bang hw
          simp only [ite_mem, advancePC_mem, writeReg64_mem, setMem_mem, ite_self]
          exact ⟨perm_simdStoreRegs_eq _ _ _ _ _ _ _,
            fun hnw => cells_simdStoreRegs_of_canWrite _ _ _ _ _ _ _ hw' hnw⟩
      · exact hid (by simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem,
          writeReg64_mem, simdLoadRegs_mem_eq, ite_self])
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure]
    cases isLoad
    · by_cases h1 : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4)) = true
      · simp only [h1, ↓reduceIte]; exact ⟨trivial, fun _ => trivial⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!checkRegSPAligned s rn) = true
        · simp only [h2, ↓reduceIte]; exact hid rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases hw : (!s.mem.canWrite (s.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes)) = true
          · simp only [hw, ↓reduceIte]; exact hid rfl
          · simp only [hw, Bool.false_eq_true, ↓reduceIte]
            have hw' := eq_true_of_not_bang hw
            simp only [ite_mem, advancePC_mem, writeReg64_mem, setMem_mem, ite_self]
            exact ⟨perm_simdStoreRegs_eq _ _ _ _ _ _ _,
              fun hnw => cells_simdStoreRegs_of_canWrite _ _ _ _ _ _ _ hw' hnw⟩
    · exact hid (by
        simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem,
          writeReg64_mem, writeVReg128_mem, ite_self])
  | dcZva rt =>
    dsimp only [execInstPure]
    split
    · exact hid rfl
    · rename_i hw
      have hw' := eq_true_of_not_bang hw
      have hw'' : s.mem.canWrite (s.readReg64 rt &&& ~~~63#64) (4 * SimdMemSize.Q128.bytes) = true :=
        (congrArg (fun n => s.mem.canWrite (s.readReg64 rt &&& ~~~63#64) n = true)
          (by decide : 64 = 4 * SimdMemSize.Q128.bytes)).mp hw'
      simp only [advancePC_mem, setMem_mem]
      exact ⟨perm_simdStoreRegs_eq _ _ _ _ _ _ _,
        fun hnw => cells_simdStoreRegs_of_canWrite .Q128 _ 4 0#5 _ a s.mem hw'' hnw⟩
  | addSubImm _ _ _ _ _ _ => exact hid (by dsimp only [execInstPure, execAddSubImm]; cases (evalAddSub _ _ _ _ _).2 <;> rfl)
  | addSubExt _ _ _ _ _ _ _ => exact hid (by dsimp only [execInstPure, execAddSubExt]; cases (evalAddSub _ _ _ _ _).2 <;> rfl)
  | addSubShift _ _ _ _ _ _ _ => exact hid (by dsimp only [execInstPure, execAddSubShift]; cases (evalAddSub _ _ _ _ _).2 <;> rfl)
  | addSubCarry _ _ _ _ _ => exact hid (by dsimp only [execInstPure, execAddSubCarry]; cases (evalAddSub _ _ _ _ _).2 <;> rfl)
  | logicalImm _ _ _ _ _ => exact hid (by dsimp only [execInstPure, execLogicalImm]; cases (evalLogical _ _ _ _ _).2 <;> rfl)
  | logicalShift _ _ _ _ _ _ _ => exact hid (by dsimp only [execInstPure, execLogicalShift]; cases (evalLogical _ _ _ _ _).2 <;> rfl)
  | condCompareReg _ _ _ _ _ cond =>
    exact hid (by
      dsimp only [execInstPure, execCondCompare]
      by_cases hc : ConditionHolds cond s.pstate = true
      · simp only [hc, ↓reduceIte]; cases (evalAddSub _ _ _ _ _).2 <;> rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl)
  | condCompareImm _ _ _ _ _ cond =>
    exact hid (by
      dsimp only [execInstPure, execCondCompare]
      by_cases hc : ConditionHolds cond s.pstate = true
      · simp only [hc, ↓reduceIte]; cases (evalAddSub _ _ _ _ _).2 <;> rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl)
  | ldr _ _ _ _ addr =>
    exact hid (by
      dsimp only [execInstPure, execLdr]
      cases (evalAddrMode s addr).2 with
      | none => simp only [ite_mem, setStatus_mem, writeReg_mem, advancePC_mem, ite_self]
      | some p =>
        rcases p with ⟨_, _⟩
        simp only [ite_mem, setStatus_mem, writeReg64_mem, writeReg_mem, advancePC_mem, ite_self])
  | ldp _ _ _ _ addr =>
    exact hid (by
      dsimp only [execInstPure, execLdp]
      cases (evalAddrMode s addr).2 with
      | none => simp only [ite_mem, setStatus_mem, writeReg_mem, advancePC_mem, ite_self]
      | some p =>
        rcases p with ⟨_, _⟩
        simp only [ite_mem, setStatus_mem, writeReg64_mem, writeReg_mem, advancePC_mem, ite_self])
  | ldnp _ rn _ _ offset =>
    exact hid (by
      dsimp only [execInstPure, execLdp]
      cases (evalAddrMode s (.Offset rn offset)).2 with
      | none => simp only [ite_mem, setStatus_mem, writeReg_mem, advancePC_mem, ite_self]
      | some p =>
        rcases p with ⟨_, _⟩
        simp only [ite_mem, setStatus_mem, writeReg64_mem, writeReg_mem, advancePC_mem, ite_self])
  | ldrSimd _ _ addr =>
    exact hid (by
      dsimp only [execInstPure]
      cases (evalAddrMode s addr).2 with
      | none => simp only [ite_mem, setStatus_mem, writeVReg128_mem, advancePC_mem, ite_self]
      | some p =>
        rcases p with ⟨_, _⟩
        simp only [ite_mem, setStatus_mem, writeReg64_mem, writeVReg128_mem, advancePC_mem, ite_self])
  | ldpSimd _ _ _ addr =>
    exact hid (by
      dsimp only [execInstPure]
      cases (evalAddrMode s addr).2 with
      | none => simp only [ite_mem, setStatus_mem, writeVReg128_mem, advancePC_mem, ite_self]
      | some p =>
        rcases p with ⟨_, _⟩
        simp only [ite_mem, setStatus_mem, writeReg64_mem, writeVReg128_mem, advancePC_mem, ite_self])
  | simdThreeSame q u size rm opcode rn rd =>
    refine hid ?_
    dsimp only [execInstPure]
    by_cases h0 : (opcode == 0b00011#5) = true
    · simp only [h0, ↓reduceIte]
      have hsize : size = 0#2 ∨ size = 1#2 ∨ size = 2#2 ∨ size = 3#2 := by revert size; decide
      cases u with
      | false => rcases hsize with rfl | rfl | rfl | rfl <;> rfl
      | true =>
        rcases hsize with rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · dsimp
          cases evalSimdThreeSameExt q true 2#2 opcode (s.readVReg128 rd) (s.readVReg128 rn)
              (s.readVReg128 rm) <;>
            cases evalSimdThreeSameExtSatFlags q true 2#2 opcode (s.readVReg128 rn)
              (s.readVReg128 rm) <;> rfl
        · dsimp
          cases evalSimdThreeSameExt q true 3#2 opcode (s.readVReg128 rd) (s.readVReg128 rn)
              (s.readVReg128 rm) <;>
            cases evalSimdThreeSameExtSatFlags q true 3#2 opcode (s.readVReg128 rn)
              (s.readVReg128 rm) <;> rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, ite_mem, advancePC_mem,
        writeVReg128_mem, applySimdSatResult_mem, ite_self]
  | _ =>
    refine hid ?_
    dsimp only [execInstPure, execLdrLit, execMoveWide, execBitfield,
      execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    simp only [ite_mem, writeReg64_mem, writeReg32_mem, writeReg_mem,
      writeVReg128_mem, writeVReg64_mem, writeVReg32_mem, advancePC_mem, setPC_mem, setPState_mem,
      setFpsr_mem, orFpsr_mem, setDit_mem, setStatus_mem,
      applySimdResult_mem, applySimdSatResult_mem, ite_self]

/-! ### Syscall Commutation with `stripExecState` and `NoWeirdExec` Preservation -/

private theorem readCStringAux_stripExec (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (ptr : BitVec 64) (fuel : Nat) (acc : List Char),
      readCStringAux (stripExecMem bad m) ptr fuel acc = readCStringAux m ptr fuel acc
  | _, 0, _ => rfl
  | ptr, fuel + 1, acc => by
    unfold readCStringAux
    simp only [stripExecMem_perm_r, stripExecMem_canRead, stripExecMem_read8]
    repeat (first | rfl | split)
    exact readCStringAux_stripExec bad m (ptr + 1#64) fuel _

private theorem readIovecs_stripExec (bad : BitVec 64 → Bool) (s : State) :
    ∀ (k : Nat) (vec : BitVec 64),
      readIovecs (stripExecState bad s) vec k =
        match readIovecs s vec k with
        | .error e => .error (stripExecState bad e)
        | .ok segs => .ok segs
  | 0, _ => rfl
  | k + 1, vec => by
    unfold readIovecs
    simp only [stripExecState_mem, stripExecMem_allPerm_r, stripExecMem_canRead,
      stripExecMem_read64, stripExecState_writeReg64, stripExecState_setStatus,
      stripExecState_advancePC]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [readIovecs_stripExec bad s k (vec + 16#64)]
          cases readIovecs s (vec + 16#64) k <;> rfl

private theorem execIovLoop_stripExec (bad : BitVec 64 → Bool) {step : State → State}
    (hstep : ∀ q, step (stripExecState bad q) = stripExecState bad (step q))
    (s0 : State) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (s : State) (acc : Nat),
      execIovLoop step (stripExecState bad s0) (stripExecState bad s) acc segs =
        stripExecState bad (execIovLoop step s0 s acc segs)
  | [], _, _ => rfl
  | (base, len) :: rest, s, acc => by
    unfold execIovLoop; dsimp only
    simp only [stripExecState_regs, stripExecState_vregs, stripExecState_sp, stripExecState_pc,
      stripExecState_pstate, stripExecState_mem, stripExecState_tpidrEl0, stripExecState_fpsr,
      stripExecState_dit, stripExecState_exclFails, stripExecState_status, stripExecState_os,
      stripExecState_mk, stripExecState_writeReg64, hstep]
    generalize step _ = s'
    cases hst : s'.status with
    | Running =>
      dsimp only
      simp only [stripExecState_readReg64, stripExecState_advancePC,
        stripExecState_setStatus, ↓ite_eq_canonIte, stripExecState_canonIte]
      by_cases h1 : (s'.readReg64 Reg.x0).slt 0#64 = true
      · simp only [canonIte, h1, ↓reduceIte]
      · simp only [canonIte, h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (s'.readReg64 Reg.x0).toNat < len.toNat
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          exact execIovLoop_stripExec bad hstep s0 rest s' _
    | _ => rfl

@[local simp] private theorem stripExecState_setFs (bad : BitVec 64 → Bool) (s : State) (fs : FsState) :
    (stripExecState bad s).setFs fs = stripExecState bad (s.setFs fs) := rfl

@[local simp] private theorem stripExecState_setBrk (bad : BitVec 64 → Bool) (s : State) (b : BitVec 64) :
    (stripExecState bad s).setBrk b = stripExecState bad (s.setBrk b) := rfl

@[local simp] private theorem stripExecState_setPhysMemAvail (bad : BitVec 64 → Bool) (s : State) (n : Nat) :
    (stripExecState bad s).setPhysMemAvail n = stripExecState bad (s.setPhysMemAvail n) := rfl

@[local simp] private theorem stripExecState_appendTrace (bad : BitVec 64 → Bool) (s : State)
    (evs : List TraceEvent) :
    (stripExecState bad s).appendTrace evs = stripExecState bad (s.appendTrace evs) := rfl

@[local simp] private theorem stripExecState_setSigMask (bad : BitVec 64 → Bool) (s : State) (m : BitVec 64) :
    (stripExecState bad s).setSigMask m = stripExecState bad (s.setSigMask m) := rfl

@[local simp] private theorem stripExecState_setSigPending (bad : BitVec 64 → Bool) (s : State) (m : BitVec 64) :
    (stripExecState bad s).setSigPending m = stripExecState bad (s.setSigPending m) := rfl

@[local simp] private theorem stripExecState_setSigAction (bad : BitVec 64 → Bool) (s : State)
    (sig : BitVec 32) (sa : SigAction) :
    (stripExecState bad s).setSigAction sig sa = stripExecState bad (s.setSigAction sig sa) := rfl

@[local simp] private theorem stripExecState_setSigAltStack (bad : BitVec 64 → Bool) (s : State)
    (sas : SigAltStack) :
    (stripExecState bad s).setSigAltStack sas = stripExecState bad (s.setSigAltStack sas) := rfl

private theorem execReadCommon_stripExec (bad : BitVec 64 → Bool) (s : State) (usePos : Bool) :
    execReadCommon (stripExecState bad s) usePos = stripExecState bad (execReadCommon s usePos) := by
  unfold execReadCommon; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem, stripExecState_fs,
    stripExecState_readReg64, stripExecState_readReg32, stripExecMem_canWrite,
    stripExecMem_writeBytes, stripExecState_setMem, stripExecState_setFs,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC,
    stripExecState_canonIte]
  cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) <;>
    simp only [stripExecState_canonIte]

private theorem execRead_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execRead (stripExecState bad s) = stripExecState bad (execRead s) :=
  execReadCommon_stripExec bad s false

private theorem execPread64_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execPread64 (stripExecState bad s) = stripExecState bad (execPread64 s) :=
  execReadCommon_stripExec bad s true

private theorem execWrite_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execWrite (stripExecState bad s) = stripExecState bad (execWrite s) := by
  unfold execWrite; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem, stripExecState_fs,
    stripExecState_readReg64, stripExecState_readReg32, stripExecMem_canRead,
    stripExecMem_readBytes, stripExecMem_allPerm_r, stripExecState_setFs,
    stripExecState_appendTrace, stripExecState_writeReg64, stripExecState_setStatus,
    stripExecState_advancePC, stripExecState_canonIte]
  cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) <;>
    simp only [stripExecState_canonIte]

private theorem execRwvCommon_stripExec (bad : BitVec 64 → Bool) {step : State → State}
    (hstep : ∀ q, step (stripExecState bad q) = stripExecState bad (step q))
    (isRead : Bool) (s : State) :
    execRwvCommon step isRead (stripExecState bad s) =
      stripExecState bad (execRwvCommon step isRead s) := by
  unfold execRwvCommon; dsimp only
  have hprobe :
      step (((stripExecState bad s).writeReg64 Reg.x1 0#64).writeReg64 Reg.x2 0#64) =
        stripExecState bad (step ((s.writeReg64 Reg.x1 0#64).writeReg64 Reg.x2 0#64)) := by
    simp only [stripExecState_writeReg64, hstep]
  rw [hprobe]
  generalize step ((s.writeReg64 Reg.x1 0#64).writeReg64 Reg.x2 0#64) = p
  simp only [stripExecState_status]
  cases p.status with
  | Running =>
    dsimp only
    simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_readReg64,
      stripExecState_readReg32, stripExecState_fs, stripExecState_writeReg64,
      stripExecState_setStatus, stripExecState_advancePC, readIovecs_stripExec]
    cases readIovecs s (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat with
    | error e => simp only [stripExecState_canonIte]
    | ok segs =>
      dsimp only
      rw [execIovLoop_stripExec bad hstep s segs s 0]
      simp only [stripExecState_canonIte]
  | _ => rfl

private theorem execReadv_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execReadv (stripExecState bad s) = stripExecState bad (execReadv s) :=
  execRwvCommon_stripExec bad (execRead_stripExec bad) true s

private theorem execWritev_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execWritev (stripExecState bad s) = stripExecState bad (execWritev s) :=
  execRwvCommon_stripExec bad (execWrite_stripExec bad) false s

private theorem execExit_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execExit (stripExecState bad s) = stripExecState bad (execExit s) := rfl

private theorem execFcntl_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execFcntl (stripExecState bad s) = stripExecState bad (execFcntl s) := by
  unfold execFcntl withOpenFd; dsimp only
  simp only [↓ite_eq_canonIte, stripExecState_fs, stripExecState_readReg64,
    stripExecState_readReg32, stripExecState_setFs, stripExecState_writeReg64,
    stripExecState_setStatus, stripExecState_advancePC, stripExecState_canonIte]
  cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) <;>
    simp only [stripExecState_canonIte]

private theorem execClose_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execClose (stripExecState bad s) = stripExecState bad (execClose s) := by
  unfold execClose withOpenFd; dsimp only
  simp only [↓ite_eq_canonIte, stripExecState_fs, stripExecState_readReg32,
    stripExecState_setFs, stripExecState_writeReg64, stripExecState_setStatus,
    stripExecState_advancePC, stripExecState_canonIte]
  cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) <;>
    simp only [stripExecState_canonIte]

private theorem stripExecState_ite_dec (bad : BitVec 64 → Bool) {c : Prop}
    {d1 d2 : Decidable c} (a b : State) :
    @ite State c d1 (stripExecState bad a) (stripExecState bad b) =
    stripExecState bad (@ite State c d2 a b) := by
  cases d1 with
  | isTrue h1 => cases d2 with | isTrue _ => rfl | isFalse h2 => exact absurd h1 h2
  | isFalse h1 => cases d2 with | isTrue h2 => exact absurd h2 h1 | isFalse _ => rfl

private theorem execLseek_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execLseek (stripExecState bad s) = stripExecState bad (execLseek s) := by
  unfold execLseek withOpenFd; dsimp only
  simp only [stripExecState_fs, stripExecState_readReg64, stripExecState_readReg32]
  by_cases hneg : (s.readReg32 Reg.x0).slt 0#32 = true
  · simp only [hneg, ↓reduceIte]; rfl
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) with
    | none =>
      dsimp only
      by_cases hlt : BitVec.zeroExtend 64 (s.readReg32 Reg.x0) < 3#64 <;>
        (simp only [hlt, ↓reduceIte]; rfl)
    | some fd =>
      dsimp only
      by_cases hk : (fd.kind != FdKind.localFile) = true
      · simp only [hk, ↓reduceIte]; rfl
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        by_cases hdh : (s.readReg32 Reg.x2 == 3#32 || s.readReg32 Reg.x2 == 4#32) = true
        · simp only [hdh, ↓reduceIte, stripExecState_writeReg64, stripExecState_setStatus,
            stripExecState_advancePC]
          exact stripExecState_ite_dec bad _ _
        · simp only [hdh, Bool.false_eq_true, ↓reduceIte]
          have hsome : ∀ (base : Int),
              (if (decide (base + (s.readReg64 Reg.x1).toInt < 0) ||
                  decide (base + (s.readReg64 Reg.x1).toInt ≥ 2 ^ 63)) = true then
                ((stripExecState bad s).writeReg64 Reg.x0 (-EINVAL)).advancePC
              else if decide (base + (s.readReg64 Reg.x1).toInt ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = true then
                (stripExecState bad s).setStatus (.Exception "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE")
              else
                (((stripExecState bad s).setFs (s.fs.setFd (BitVec.zeroExtend 64 (s.readReg32 Reg.x0))
                  (some { fd with offset := (base + (s.readReg64 Reg.x1).toInt).toNat }))).writeReg64
                  Reg.x0 (BitVec.ofNat 64 (base + (s.readReg64 Reg.x1).toInt).toNat)).advancePC) =
              stripExecState bad (if (decide (base + (s.readReg64 Reg.x1).toInt < 0) ||
                  decide (base + (s.readReg64 Reg.x1).toInt ≥ 2 ^ 63)) = true then
                (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
              else if decide (base + (s.readReg64 Reg.x1).toInt ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = true then
                s.setStatus (.Exception "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE")
              else
                ((s.setFs (s.fs.setFd (BitVec.zeroExtend 64 (s.readReg32 Reg.x0))
                  (some { fd with offset := (base + (s.readReg64 Reg.x1).toInt).toNat }))).writeReg64
                  Reg.x0 (BitVec.ofNat 64 (base + (s.readReg64 Reg.x1).toInt).toNat)).advancePC) := by
            intro base
            by_cases hb1 : (decide (base + (s.readReg64 Reg.x1).toInt < 0) ||
                decide (base + (s.readReg64 Reg.x1).toInt ≥ 2 ^ 63)) = true
            · simp only [hb1, ↓reduceIte]; rfl
            · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
              by_cases hb2 : decide (base + (s.readReg64 Reg.x1).toInt ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = true <;>
                (simp only [hb2, Bool.false_eq_true, ↓reduceIte]; rfl)
          by_cases hw0 : (s.readReg32 Reg.x2 == 0#32) = true
          · simp only [hw0, ↓reduceIte]; exact hsome 0
          · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
            by_cases hw1 : (s.readReg32 Reg.x2 == 1#32) = true
            · simp only [hw1, ↓reduceIte]; exact hsome (Int.ofNat fd.offset)
            · simp only [hw1, Bool.false_eq_true, ↓reduceIte]
              by_cases hw2 : (s.readReg32 Reg.x2 == 2#32) = true
              · simp only [hw2, ↓reduceIte]; exact hsome _
              · simp only [hw2, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem applyOpenVerdict_stripExec (bad : BitVec 64 → Bool) (s : State) (v : OpenVerdict) :
    applyOpenVerdict (stripExecState bad s) v = stripExecState bad (applyOpenVerdict s v) := by
  cases v with
  | opened fd fs' ch => cases ch <;> rfl
  | errno _ => rfl
  | trap _ => rfl

private theorem execOpenat_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execOpenat (stripExecState bad s) = stripExecState bad (execOpenat s) := by
  unfold execOpenat readCString; dsimp only
  simp only [stripExecState_mem, stripExecState_fs, readCStringAux_stripExec,
    stripExecState_readReg64, stripExecState_readReg32]
  cases checkOpenFlags (s.readReg32 Reg.x2) with
  | some v => exact applyOpenVerdict_stripExec bad s v
  | none =>
    cases readCStringAux s.mem (s.readReg64 Reg.x1) PATH_MAX [] with
    | trap _ => rfl
    | errno _ => cases s.fs.allocFd <;> rfl
    | ok _ => exact applyOpenVerdict_stripExec bad s _

private theorem execFstat_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execFstat (stripExecState bad s) = stripExecState bad (execFstat s) := by
  unfold execFstat withOpenFd; dsimp only
  simp only [↓ite_eq_canonIte, stripExecState_mem, stripExecState_fs,
    stripExecState_readReg64, stripExecState_readReg32, stripExecMem_canWrite,
    stripExecMem_writeBytes, stripExecState_setMem, stripExecState_writeReg64,
    stripExecState_setStatus, stripExecState_advancePC, stripExecState_canonIte]
  cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) <;>
    simp only [stripExecState_canonIte]

private theorem execIoctl_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execIoctl (stripExecState bad s) = stripExecState bad (execIoctl s) := by
  unfold execIoctl withOpenFd; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem, stripExecState_fs,
    stripExecState_readReg64, stripExecState_readReg32, stripExecMem_canWrite,
    stripExecMem_writeBytes, stripExecState_setMem, stripExecState_setFs,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC,
    stripExecState_canonIte]
  cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) <;>
    simp only [stripExecState_canonIte]

private theorem evalPpollEntries_stripExec (bad : BitVec 64 → Bool) (fs : FsState) (ufds : BitVec 64) :
    ∀ (rem idx count : Nat) (m : Memory),
      evalPpollEntries fs (stripExecMem bad m) ufds rem idx count =
        (evalPpollEntries fs m ufds rem idx count).map fun (m', c) => (stripExecMem bad m', c)
  | 0, _, _, _ => rfl
  | rem + 1, idx, count, m => by
    unfold evalPpollEntries
    simp only [stripExecMem_read32, stripExecMem_read16]
    split
    · rfl
    · split
      · simp only [stripExecMem_write16, evalPpollEntries_stripExec bad fs ufds rem]
      · split
        · simp only [stripExecMem_write16, evalPpollEntries_stripExec bad fs ufds rem]
        · rfl

private theorem allPpollReventsWritable_stripExec (bad : BitVec 64 → Bool) (m : Memory)
    (ufds : BitVec 64) (nfds : Nat) :
    allPpollReventsWritable (stripExecMem bad m) ufds nfds =
      allPpollReventsWritable m ufds nfds := by
  unfold allPpollReventsWritable; simp only [stripExecMem_canWrite]

private theorem anyPpollReventsWritable_stripExec (bad : BitVec 64 → Bool) (m : Memory)
    (ufds : BitVec 64) (nfds : Nat) :
    anyPpollReventsWritable (stripExecMem bad m) ufds nfds =
      anyPpollReventsWritable m ufds nfds := by
  unfold anyPpollReventsWritable; simp only [stripExecMem_canWrite]

private theorem execPpoll_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execPpoll (stripExecState bad s) = stripExecState bad (execPpoll s) := by
  unfold execPpoll; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem, stripExecState_fs,
    stripExecState_readReg64, stripExecState_readReg32, stripExecMem_allPerm_r,
    stripExecMem_canRead, stripExecMem_read64, evalPpollEntries_stripExec,
    allPpollReventsWritable_stripExec, anyPpollReventsWritable_stripExec,
    stripExecState_writeReg64, stripExecState_setStatus,
    stripExecState_advancePC, stripExecState_canonIte]
  cases evalPpollEntries s.fs s.mem (s.readReg64 Reg.x0) (s.readReg32 Reg.x1).toNat 0 0 with
  | none => simp only [Option.map_none, stripExecState_canonIte]
  | some mc =>
    rcases mc with ⟨m', c⟩
    simp only [Option.map_some, stripExecState_setMem, stripExecState_writeReg64,
      stripExecState_advancePC, stripExecState_canonIte]

private theorem execBrk_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execBrk (stripExecState bad s) = stripExecState bad (execBrk s) := by
  unfold execBrk; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem, stripExecState_brk,
    stripExecState_brkStart, stripExecState_physMemAvail, stripExecState_readReg64,
    stripExecMem_canMap, stripExecMem_allPerm_notFrozen, stripExecMem_countRw,
    stripExecMem_unmapNonFrozen, stripExecMem_mapZero, stripExecState_setMem,
    stripExecState_setBrk, stripExecState_setPhysMemAvail, stripExecState_writeReg64,
    stripExecState_setStatus, stripExecState_advancePC, stripExecState_canonIte]

private theorem execMunmap_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execMunmap (stripExecState bad s) = stripExecState bad (execMunmap s) := by
  unfold execMunmap; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem,
    stripExecState_physMemAvail, stripExecState_readReg64, stripExecMem_allPerm_notFrozen,
    stripExecMem_countRw, stripExecMem_unmapNonFrozen, stripExecState_setMem,
    stripExecState_setPhysMemAvail, stripExecState_writeReg64, stripExecState_setStatus,
    stripExecState_advancePC, stripExecState_canonIte]

private theorem execMadvise_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execMadvise (stripExecState bad s) = stripExecState bad (execMadvise s) := by
  unfold execMadvise; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem,
    stripExecState_readReg64, stripExecState_readReg32, stripExecMem_allPerm_notFrozen,
    stripExecMem_allPerm_mapped, stripExecMem_canMap, stripExecMem_allAnon,
    stripExecMem_zeroNonFrozen, stripExecMem_madvFreeNonFrozen, stripExecState_setMem,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC,
    stripExecState_canonIte]

private theorem stripExecMem_allPerm_rx_imp (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).allPerm (· == some Perm.rx) addr n = true →
      m.allPerm (· == some Perm.rx) addr n = true
  | _, 0, _ => rfl
  | addr, n + 1, h => by
    simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at h ⊢
    refine ⟨?_, stripExecMem_allPerm_rx_imp bad m (addr + 1#64) n h.2⟩
    have h1 := h.1
    rw [stripExecMem_perm] at h1
    cases hb : bad addr
    · simpa [hb] using h1
    · simp only [hb, ↓reduceIte] at h1
      cases hm : m.perm addr with
      | none => simp [hm] at h1
      | some p =>
        rw [hm] at h1; simp only [Option.map_some, Option.some.injEq] at h1
        cases p with | mk r w x => cases r <;> cases w <;> cases x <;>
          simp [stripExecPerm, Perm.rx, Perm.ro] at h1

set_option maxRecDepth 4096 in
private theorem execMprotect_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execMprotect (stripExecState bad s) = stripExecState bad (execMprotect s) ∨
    (execMprotect (stripExecState bad s)).status =
      .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory" := by
  unfold execMprotect; dsimp only
  have hpn : Perm.protNone ≠ Perm.rx := by decide
  have hpw : Perm.rw ≠ Perm.rx := by decide
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem,
    stripExecState_physMemAvail, stripExecState_readReg64, stripExecMem_canMap,
    stripExecMem_allPerm_mapped, stripExecMem_allPerm_notFrozen, stripExecMem_countRw,
    stripExecMem_setPermNonFrozen bad _ _ _ _ hpn, stripExecMem_setPermNonFrozen bad _ _ _ _ hpw,
    stripExecState_setMem, stripExecState_setPhysMemAvail, stripExecState_writeReg64,
    stripExecState_setStatus, stripExecState_advancePC, stripExecState_canonIte]
  unfold canonIte
  by_cases h1 : (s.readReg64 Reg.x2 != MMAP_PROT_NONE && s.readReg64 Reg.x2 != MMAP_PROT_RW &&
      s.readReg64 Reg.x2 != MMAP_PROT_RX) = true
  · left; simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0) = true
    · left; simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : ((s.readReg64 Reg.x1).toNat == 0) = true
      · left; simp only [h3, ↓reduceIte]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (!canonDecide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
            !canonDecide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
              pageAlignUp (s.readReg64 Reg.x1).toNat < 2 ^ 64)) = true
        · left; simp only [h4, ↓reduceIte]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (!canonDecide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
              pageAlignUp (s.readReg64 Reg.x1).toNat ≤ 2 ^ 48)) = true
          · left; simp only [h5, ↓reduceIte]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (s.readReg64 Reg.x2 == MMAP_PROT_RX) = true
            · simp only [h6, ↓reduceIte]
              cases hsrx : (stripExecMem bad s.mem).allPerm (· == some Perm.rx)
                  (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hcm : s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0))
                    (pageAlignUp (s.readReg64 Reg.x1).toNat) = true
                · simp only [hcm, ↓reduceIte]
                  cases hmr : s.mem.allPerm (· == some Perm.rx)
                      (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat)
                  · left; simp only [Bool.false_eq_true, ↓reduceIte]
                  · exfalso
                    have hlen : (s.readReg64 Reg.x1).toNat ≠ 0 := by simpa using h3
                    have h0 : 0 < pageAlignUp (s.readReg64 Reg.x1).toNat := by
                      unfold pageAlignUp PAGE_SIZE; omega
                    have hp1 := allPerm_pointwise hcm 0 h0
                    have hp2 := allPerm_pointwise hmr 0 h0
                    simp only [beq_iff_eq] at hp2
                    rw [hp2] at hp1; cases hp1
                · simp only [hcm, Bool.false_eq_true, ↓reduceIte]
                  by_cases hmap : (!s.mem.allPerm (·.mapped) (untaggedAddr (s.readReg64 Reg.x0))
                      (pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
                  · simp only [hmap, ↓reduceIte]
                    cases hmr : s.mem.allPerm (· == some Perm.rx)
                        (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat)
                    · left; simp only [Bool.false_eq_true, ↓reduceIte]
                    · exfalso
                      have hnot : s.mem.allPerm (·.mapped) (untaggedAddr (s.readReg64 Reg.x0))
                          (pageAlignUp (s.readReg64 Reg.x1).toNat) = false := by simpa using hmap
                      have hall : ∀ (a : BitVec 64) (n : Nat),
                          s.mem.allPerm (· == some Perm.rx) a n = true →
                          s.mem.allPerm (·.mapped) a n = true := fun a n => by
                        induction n generalizing a with
                        | zero => intro _; rfl
                        | succ k ih =>
                          simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq]
                          rintro ⟨ha, hk⟩; exact ⟨by rw [ha]; rfl, ih _ hk⟩
                      rw [hall _ _ hmr] at hnot; cases hnot
                  · right; simp only [hmap, Bool.false_eq_true, ↓reduceIte]; rfl
              · left
                have hmr := stripExecMem_allPerm_rx_imp bad s.mem _ _ hsrx
                simp only [hmr, ↓reduceIte]
            · left; simp only [h6, Bool.false_eq_true, ↓reduceIte]

private theorem execSendSpecific_stripExec (bad : BitVec 64 → Bool) (s : State)
    (tgid? : Option (BitVec 32)) (tid sig : BitVec 32) (name : String) :
    execSendSpecific (stripExecState bad s) tgid? tid sig name =
      stripExecState bad (execSendSpecific s tgid? tid sig name) := by
  unfold execSendSpecific; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_sigMask,
    stripExecState_sigPending, stripExecState_getSigAction, stripExecState_setSigPending,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC,
    stripExecState_canonIte]

private theorem execTkill_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execTkill (stripExecState bad s) = stripExecState bad (execTkill s) :=
  execSendSpecific_stripExec bad s none _ _ "tkill"

private theorem execTgkill_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execTgkill (stripExecState bad s) = stripExecState bad (execTgkill s) :=
  execSendSpecific_stripExec bad s (some _) _ _ "tgkill"

private theorem execSigaltstack_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execSigaltstack (stripExecState bad s) = stripExecState bad (execSigaltstack s) := by
  unfold execSigaltstack; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem, stripExecState_sp,
    stripExecState_sigAltStack, stripExecState_readReg64, stripExecMem_read64, stripExecMem_read32,
    stripExecMem_allPerm_r, stripExecMem_canRead, stripExecMem_canWrite, stripExecMem_writeBytes,
    stripExecState_setSigAltStack, stripExecState_setMem, stripExecState_writeReg64,
    stripExecState_setStatus, stripExecState_advancePC, stripExecState_canonIte]

private theorem execRtSigaction_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execRtSigaction (stripExecState bad s) = stripExecState bad (execRtSigaction s) := by
  unfold execRtSigaction; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem,
    stripExecState_getSigAction, stripExecState_sigPending,
    stripExecState_readReg64, stripExecState_readReg32, stripExecMem_read64,
    stripExecMem_allPerm_r, stripExecMem_canRead, stripExecMem_canWrite, stripExecMem_writeBytes,
    stripExecState_setSigAction, stripExecState_setSigPending, stripExecState_setMem,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC,
    stripExecState_canonIte]

private theorem execRtSigprocmask_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execRtSigprocmask (stripExecState bad s) = stripExecState bad (execRtSigprocmask s) := by
  unfold execRtSigprocmask; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem, stripExecState_sigMask,
    stripExecState_sigPending, stripExecState_getSigAction, stripExecState_readReg64,
    stripExecState_readReg32, stripExecMem_read64, stripExecMem_allPerm_r, stripExecMem_canRead,
    stripExecMem_canWrite, stripExecMem_writeBytes, stripExecState_setSigMask,
    stripExecState_setSigPending, stripExecState_setMem, stripExecState_writeReg64,
    stripExecState_setStatus, stripExecState_advancePC, stripExecState_canonIte]

private theorem execSetTidAddress_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execSetTidAddress (stripExecState bad s) = stripExecState bad (execSetTidAddress s) := rfl

private theorem execGetpid_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execGetpid (stripExecState bad s) = stripExecState bad (execGetpid s) := rfl

private theorem execFutex_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execFutex (stripExecState bad s) = stripExecState bad (execFutex s) := by
  unfold execFutex; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_mem,
    stripExecState_readReg64, stripExecState_readReg32, stripExecMem_canWrite,
    stripExecMem_allPerm_r, stripExecState_writeReg64, stripExecState_setStatus,
    stripExecState_advancePC, stripExecState_canonIte]

private theorem execMmapAt_stripExec (bad : BitVec 64 → Bool) (s : State)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64) (baseMem : Memory) (reclaimed : Nat) :
    execMmapAt (stripExecState bad s) base size prot (stripExecMem bad baseMem) reclaimed =
      stripExecState bad (execMmapAt s base size prot baseMem reclaimed) := by
  unfold execMmapAt; dsimp only
  have hpn : Perm.protNone ≠ Perm.rx := by decide
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_physMemAvail,
    stripExecMem_mapZero, stripExecMem_setPermNonFrozen bad _ _ _ _ hpn, stripExecState_setMem,
    stripExecState_setPhysMemAvail, stripExecState_writeReg64, stripExecState_setStatus,
    stripExecState_advancePC, stripExecState_canonIte]

private theorem validMmapAddr_stripExec (bad : BitVec 64 → Bool) (m : Memory)
    (base : BitVec 64) (size : Nat) :
    ValidMmapAddr (stripExecMem bad m) base size ↔ ValidMmapAddr m base size := by
  unfold ValidMmapAddr; simp only [stripExecMem_canMap]

private theorem ite_prop_fwd {c : Prop} {inst : Decidable c} {A B A' B' : Prop}
    (h1 : A → A') (h2 : B → B') (h : @ite Prop c inst A B) :
    @ite Prop c inst A' B' := by
  cases inst with
  | isTrue _ => exact h1 h
  | isFalse _ => exact h2 h

private theorem ite_prop_bwd {bad : BitVec 64 → Bool} {sRaw' : State} {c : Prop} {inst : Decidable c}
    {A B : State → Prop} {A' B' : Prop}
    (h1 : A' → ∃ x, A x ∧ sRaw' = stripExecState bad x)
    (h2 : B' → ∃ x, B x ∧ sRaw' = stripExecState bad x)
    (h : @ite Prop c inst A' B') :
    ∃ x, (@ite Prop c inst (A x) (B x)) ∧ sRaw' = stripExecState bad x := by
  cases inst with
  | isTrue _ => exact h1 h
  | isFalse _ => exact h2 h

private theorem or_prop_bwd {bad : BitVec 64 → Bool} {sRaw' : State}
    {A B : State → Prop} {A' B' : Prop}
    (h1 : A' → ∃ x, A x ∧ sRaw' = stripExecState bad x)
    (h2 : B' → ∃ x, B x ∧ sRaw' = stripExecState bad x)
    (h : A' ∨ B') :
    ∃ x, (A x ∨ B x) ∧ sRaw' = stripExecState bad x := by
  rcases h with h | h
  · rcases h1 h with ⟨x, hx, he⟩; exact ⟨x, Or.inl hx, he⟩
  · rcases h2 h with ⟨x, hx, he⟩; exact ⟨x, Or.inr hx, he⟩

private theorem execMmapRel_stripExec_fwd (bad : BitVec 64 → Bool) {s sRaw : State}
    (h : execMmapRel s sRaw) :
    execMmapRel (stripExecState bad s) (stripExecState bad sRaw) := by
  unfold execMmapRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_readReg64, stripExecMem_allPerm_notFrozen,
    stripExecMem_countRw, stripExecMem_unmapNonFrozen, stripExecState_setStatus,
    stripExecState_writeReg64, stripExecState_advancePC, execMmapAt_stripExec,
    validMmapAddr_stripExec]
  refine ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd
    (ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h]) (fun h => by rw [h])))
    (fun h => by
      rcases h with ⟨base, hv, rfl⟩ | ⟨hno, rfl⟩
      · exact Or.inl ⟨base, hv, rfl⟩
      · exact Or.inr ⟨hno, rfl⟩))) h

private theorem execMmapRel_stripExec_bwd (bad : BitVec 64 → Bool) {s sRaw' : State}
    (h : execMmapRel (stripExecState bad s) sRaw') :
    ∃ sRaw, execMmapRel s sRaw ∧ sRaw' = stripExecState bad sRaw := by
  unfold execMmapRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_readReg64, stripExecMem_allPerm_notFrozen,
    stripExecMem_countRw, stripExecMem_unmapNonFrozen, stripExecState_setStatus,
    stripExecState_writeReg64, stripExecState_advancePC, execMmapAt_stripExec,
    validMmapAddr_stripExec] at h
  refine ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd
    (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (fun h => ⟨_, rfl, h⟩)))
    (fun h => by
      rcases h with ⟨base, hv, rfl⟩ | ⟨hno, rfl⟩
      · exact ⟨_, Or.inl ⟨base, hv, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨hno, rfl⟩, rfl⟩))) h

private theorem execMremapRel_stripExec_fwd (bad : BitVec 64 → Bool) {s sRaw : State}
    (h : execMremapRel s sRaw) :
    execMremapRel (stripExecState bad s) (stripExecState bad sRaw) := by
  unfold execMremapRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_physMemAvail, stripExecState_readReg64,
    stripExecMem_canMap, stripExecMem_allPerm_notFrozen, stripExecMem_allPerm_rw,
    stripExecMem_allAnon, stripExecMem_unmapNonFrozen, stripExecMem_remapRw,
    validMmapAddr_stripExec, stripExecState_setMem, stripExecState_setPhysMemAvail,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC]
  refine ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd
    (fun h => by rw [h]) (fun h => by
      rcases h with rfl | h
      · exact Or.inl rfl
      · right
        refine ite_prop_fwd
          (ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h])
            (ite_prop_fwd (fun h => by rw [h]) (fun h => by rw [h]))))
          (ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h])
            (ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h]) (fun h => by
              rcases h with rfl | h
              · exact Or.inl rfl
              · right
                refine ite_prop_fwd
                  (ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h])
                    (ite_prop_fwd (fun h => by rw [h]) (fun h => by rw [h]))))
                  (fun h => by
                    rcases h with ⟨nb, hv, rfl⟩ | ⟨hno, rfl⟩
                    · refine Or.inl ⟨nb, hv, ?_⟩
                      by_cases hc : pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                          s.physMemAvail + pageAlignUp (s.readReg64 Reg.x1).toNat
                      · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
                    · exact Or.inr ⟨hno, rfl⟩) h))))) h))) h

private theorem execMremapRel_stripExec_bwd (bad : BitVec 64 → Bool) {s sRaw' : State}
    (h : execMremapRel (stripExecState bad s) sRaw') :
    ∃ sRaw, execMremapRel s sRaw ∧ sRaw' = stripExecState bad sRaw := by
  unfold execMremapRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_physMemAvail, stripExecState_readReg64,
    stripExecMem_canMap, stripExecMem_allPerm_notFrozen, stripExecMem_allPerm_rw,
    stripExecMem_allAnon, stripExecMem_unmapNonFrozen, stripExecMem_remapRw,
    validMmapAddr_stripExec, stripExecState_setMem, stripExecState_setPhysMemAvail,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC] at h
  refine ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd
    (fun h => ⟨_, rfl, h⟩)
    (or_prop_bwd (fun h => ⟨_, rfl, h⟩)
      (ite_prop_bwd
        (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd (fun h => ⟨_, rfl, h⟩)
          (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (fun h => ⟨_, rfl, h⟩))))
        (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd (fun h => ⟨_, rfl, h⟩)
          (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd (fun h => ⟨_, rfl, h⟩)
            (or_prop_bwd (fun h => ⟨_, rfl, h⟩)
              (ite_prop_bwd
                (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd (fun h => ⟨_, rfl, h⟩)
                  (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (fun h => ⟨_, rfl, h⟩))))
                (fun h => by
                  rcases h with ⟨nb, hv, rfl⟩ | ⟨hno, rfl⟩
                  · refine ⟨_, Or.inl ⟨nb, hv, rfl⟩, ?_⟩
                    by_cases hc : pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                        s.physMemAvail + pageAlignUp (s.readReg64 Reg.x1).toNat
                    · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
                  · exact ⟨_, Or.inr ⟨hno, rfl⟩, rfl⟩))))))))))) h

private theorem execClockGettimeRel_stripExec_fwd (bad : BitVec 64 → Bool) {s sRaw : State}
    (h : execClockGettimeRel s sRaw) :
    execClockGettimeRel (stripExecState bad s) (stripExecState bad sRaw) := by
  unfold execClockGettimeRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_readReg64, stripExecState_readReg32,
    stripExecMem_canWrite, stripExecMem_writeBytes, stripExecState_setMem,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC]
  refine ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h])
    (fun ⟨ts, heq⟩ => ⟨ts, by rw [heq]⟩)) h

private theorem execClockGettimeRel_stripExec_bwd (bad : BitVec 64 → Bool) {s sRaw' : State}
    (h : execClockGettimeRel (stripExecState bad s) sRaw') :
    ∃ sRaw, execClockGettimeRel s sRaw ∧ sRaw' = stripExecState bad sRaw := by
  unfold execClockGettimeRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_readReg64, stripExecState_readReg32,
    stripExecMem_canWrite, stripExecMem_writeBytes, stripExecState_setMem,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC] at h
  refine ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd (fun h => ⟨_, rfl, h⟩)
    (fun ⟨ts, heq⟩ => ⟨_, ⟨ts, rfl⟩, heq⟩)) h

private theorem execGetrandomRel_stripExec_fwd (bad : BitVec 64 → Bool) {s sRaw : State}
    (h : execGetrandomRel s sRaw) :
    execGetrandomRel (stripExecState bad s) (stripExecState bad sRaw) := by
  unfold execGetrandomRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_readReg64, stripExecState_readReg32,
    stripExecMem_canWrite, stripExecMem_writeBytes, stripExecState_setMem,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC]
  refine ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd
    (ite_prop_fwd (fun h => by rw [h]) (fun h => by rw [h]))
    (ite_prop_fwd (ite_prop_fwd (fun h => by rw [h]) (fun h => by rw [h]))
      (fun ⟨bs, hlen, heq⟩ => ⟨bs, hlen, by rw [heq]⟩)))) h

private theorem execGetrandomRel_stripExec_bwd (bad : BitVec 64 → Bool) {s sRaw' : State}
    (h : execGetrandomRel (stripExecState bad s) sRaw') :
    ∃ sRaw, execGetrandomRel s sRaw ∧ sRaw' = stripExecState bad sRaw := by
  unfold execGetrandomRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_readReg64, stripExecState_readReg32,
    stripExecMem_canWrite, stripExecMem_writeBytes, stripExecState_setMem,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC] at h
  refine ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (ite_prop_bwd
    (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (fun h => ⟨_, rfl, h⟩))
    (ite_prop_bwd (ite_prop_bwd (fun h => ⟨_, rfl, h⟩) (fun h => ⟨_, rfl, h⟩))
      (fun ⟨bs, hlen, heq⟩ => ⟨_, ⟨bs, hlen, rfl⟩, heq⟩)))) h

private theorem execSchedGetaffinityRel_stripExec_fwd (bad : BitVec 64 → Bool) {s sRaw : State}
    (h : execSchedGetaffinityRel s sRaw) :
    execSchedGetaffinityRel (stripExecState bad s) (stripExecState bad sRaw) := by
  unfold execSchedGetaffinityRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_readReg64, stripExecState_readReg32,
    stripExecMem_canWrite, stripExecMem_writeBytes, stripExecState_setMem,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC]
  refine ite_prop_fwd (fun h => by rw [h]) (fun ⟨nr, h1, h2, h⟩ => ⟨nr, h1, h2, ?_⟩) h
  refine ite_prop_fwd (fun h => by rw [h]) (fun h => by
    rcases h with rfl | h
    · exact Or.inl rfl
    · right
      refine ite_prop_fwd (fun h => by rw [h]) (ite_prop_fwd (fun h => by rw [h]) (fun h => by
        rcases h with rfl | h
        · exact Or.inl rfl
        · right
          exact ite_prop_fwd (ite_prop_fwd (fun h => by rw [h]) (fun h => by rw [h]))
            (fun ⟨words, heq⟩ => ⟨words, by rw [heq]⟩) h)) h) h

private theorem eq_prop_bwd {bad : BitVec 64 → Bool} {sRaw' x : State}
    (h : sRaw' = stripExecState bad x) :
    ∃ sRaw, sRaw = x ∧ sRaw' = stripExecState bad sRaw :=
  ⟨x, rfl, h⟩

private theorem ite_pos_any {c : Prop} {d : Decidable c} {P Q : Prop} (hc : c) (hp : P) :
    @ite Prop c d P Q := by
  cases d with | isTrue _ => exact hp | isFalse h => exact absurd hc h

private theorem ite_neg_any {c : Prop} {d : Decidable c} {P Q : Prop} (hc : ¬c) (hq : Q) :
    @ite Prop c d P Q := by
  cases d with | isTrue h => exact absurd h hc | isFalse _ => exact hq

private theorem execSchedGetaffinityRel_stripExec_bwd (bad : BitVec 64 → Bool) {s sRaw' : State}
    (h : execSchedGetaffinityRel (stripExecState bad s) sRaw') :
    ∃ sRaw, execSchedGetaffinityRel s sRaw ∧ sRaw' = stripExecState bad sRaw := by
  unfold execSchedGetaffinityRel at h ⊢; dsimp only at h ⊢
  simp only [stripExecState_mem, stripExecState_readReg64, stripExecState_readReg32,
    stripExecMem_canWrite, stripExecMem_writeBytes, stripExecState_setMem,
    stripExecState_writeReg64, stripExecState_setStatus, stripExecState_advancePC] at h
  by_cases hbadlen : (s.readReg32 Reg.x1 * 8#32 == 0#32 || s.readReg32 Reg.x1 &&& 7#32 != 0#32) = true
  · simp only [hbadlen, ↓reduceIte] at h ⊢
    exact ⟨_, rfl, h⟩
  · simp only [hbadlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases h with ⟨nr, h1, h2, h⟩
    split at h
    · rename_i hlen
      exact ⟨_, ⟨nr, h1, h2, ite_pos_any hlen rfl⟩, h⟩
    · rename_i hlen
      rcases h with h | h
      · exact ⟨_, ⟨nr, h1, h2, ite_neg_any hlen (Or.inl rfl)⟩, h⟩
      · split at h
        · rename_i hpneg
          exact ⟨_, ⟨nr, h1, h2, ite_neg_any hlen (Or.inr (ite_pos_any hpneg rfl))⟩, h⟩
        · rename_i hpneg
          split at h
          · rename_i hpid
            exact ⟨_, ⟨nr, h1, h2, ite_neg_any hlen (Or.inr (ite_neg_any hpneg (ite_pos_any hpid rfl)))⟩, h⟩
          · rename_i hpid
            rcases h with h | h
            · exact ⟨_, ⟨nr, h1, h2,
                ite_neg_any hlen (Or.inr (ite_neg_any hpneg (ite_neg_any hpid (Or.inl rfl))))⟩, h⟩
            · split at h
              · rename_i hw
                split at h
                · rename_i hw1
                  exact ⟨_, ⟨nr, h1, h2,
                    ite_neg_any hlen (Or.inr (ite_neg_any hpneg (ite_neg_any hpid
                      (Or.inr (ite_pos_any hw (ite_pos_any hw1 rfl))))))⟩, h⟩
                · rename_i hw1
                  exact ⟨_, ⟨nr, h1, h2,
                    ite_neg_any hlen (Or.inr (ite_neg_any hpneg (ite_neg_any hpid
                      (Or.inr (ite_pos_any hw (ite_neg_any hw1 rfl))))))⟩, h⟩
              · rename_i hw
                rcases h with ⟨words, heq⟩
                exact ⟨_, ⟨nr, h1, h2,
                  ite_neg_any hlen (Or.inr (ite_neg_any hpneg (ite_neg_any hpid
                    (Or.inr (ite_neg_any hw ⟨words, rfl⟩)))))⟩, heq⟩

private theorem ofFn_stripExec_fwd (bad : BitVec 64 → Bool) {f : State → State}
    (hf : ∀ q, f (stripExecState bad q) = stripExecState bad (f q)) {s sRaw : State}
    (h : SvcRel.ofFn f s sRaw) :
    SvcRel.ofFn f (stripExecState bad s) (stripExecState bad sRaw) := by
  unfold SvcRel.ofFn at h ⊢; rw [h, hf]

private theorem ofFn_stripExec_bwd (bad : BitVec 64 → Bool) {f : State → State}
    (hf : ∀ q, f (stripExecState bad q) = stripExecState bad (f q)) {s sRaw' : State}
    (h : SvcRel.ofFn f (stripExecState bad s) sRaw') :
    ∃ sRaw, SvcRel.ofFn f s sRaw ∧ sRaw' = stripExecState bad sRaw :=
  ⟨f s, rfl, by rw [h, hf]⟩

private theorem dispatch_fwd (bad : BitVec 64 → Bool) (table : List (BitVec 64 × Syscall.SyscallRel))
    {s sRaw : State}
    (hall : ∀ e ∈ table,
      e.2 s sRaw →
        e.2 (stripExecState bad s) (stripExecState bad sRaw) ∨
        ∃ sRaw', e.2 (stripExecState bad s) sRaw' ∧
          sRaw'.status = .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory")
    (h : Syscall.dispatch table s sRaw) :
    Syscall.dispatch table (stripExecState bad s) (stripExecState bad sRaw) ∨
    ∃ sRaw', Syscall.dispatch table (stripExecState bad s) sRaw' ∧
      sRaw'.status = .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory" := by
  unfold Syscall.dispatch at h ⊢
  rw [stripExecState_readReg64]
  cases hf : table.find? (·.1 == s.readReg64 Reg.x8) with
  | none =>
    rw [hf] at h
    exact Or.inl (by rw [h]; rfl)
  | some p =>
    rw [hf] at h
    exact hall p (List.mem_of_find?_eq_some hf) h

private theorem dispatch_bwd (bad : BitVec 64 → Bool) (table : List (BitVec 64 × Syscall.SyscallRel))
    {s sRaw' : State}
    (hall : ∀ e ∈ table,
      e.2 (stripExecState bad s) sRaw' →
        ∃ sRaw, e.2 s sRaw ∧ sRaw' = stripExecState bad sRaw)
    (h : Syscall.dispatch table (stripExecState bad s) sRaw') :
    ∃ sRaw, Syscall.dispatch table s sRaw ∧ sRaw' = stripExecState bad sRaw := by
  unfold Syscall.dispatch at h ⊢
  rw [stripExecState_readReg64] at h
  cases hf : table.find? (·.1 == s.readReg64 Reg.x8) with
  | none =>
    rw [hf] at h
    exact ⟨s.setStatus (.Exception "unmodeled syscall (svc)"), rfl, h⟩
  | some p =>
    rw [hf] at h
    exact hall p (List.mem_of_find?_eq_some hf) h

private theorem dispatch_noWeirdExec (table : List (BitVec 64 × Syscall.SyscallRel))
    {s sRaw : State} (hnw : NoWeirdExec s.mem)
    (hall : ∀ e ∈ table, e.2 s sRaw → NoWeirdExec sRaw.mem)
    (h : Syscall.dispatch table s sRaw) :
    NoWeirdExec sRaw.mem := by
  unfold Syscall.dispatch at h
  cases hf : table.find? (·.1 == s.readReg64 Reg.x8) with
  | none =>
    rw [hf] at h; rw [h]; exact hnw
  | some p =>
    rw [hf] at h
    exact hall p (List.mem_of_find?_eq_some hf) h

/-- Forward simulation of `Syscall.standard` under `stripExecState bad`: every real syscall
    transition either simulates directly on the stripped state or witnesses a stripped-state
    `mprotect(PROT_READ|PROT_EXEC)` `.Exception` transition. -/
private theorem standard_stripExec_fwd (bad : BitVec 64 → Bool) {s sRaw : State}
    (h : Syscall.standard s sRaw) :
    Syscall.standard (stripExecState bad s) (stripExecState bad sRaw) ∨
    ∃ sRaw', Syscall.standard (stripExecState bad s) sRaw' ∧
      sRaw'.status = .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory" := by
  refine dispatch_fwd bad Syscall.standardTable (fun e he h => ?_) h
  simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable, Syscall.timeTable,
    Syscall.randomTable, Syscall.miscTable, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (ofFn_stripExec_fwd bad (execRead_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execWrite_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execReadv_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execWritev_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execExit_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execExit_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execFcntl_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execIoctl_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execOpenat_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execClose_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execLseek_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execPread64_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execFstat_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execPpoll_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execBrk_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execMunmap_stripExec bad) h)
  · exact Or.inl (execMremapRel_stripExec_fwd bad h)
  · exact Or.inl (execMmapRel_stripExec_fwd bad h)
  · dsimp only at h ⊢
    rcases execMprotect_stripExec bad s with heq | hex
    · exact Or.inl (by unfold SvcRel.ofFn at h ⊢; rw [h, heq])
    · exact Or.inr ⟨execMprotect (stripExecState bad s), rfl, hex⟩
  · exact Or.inl (ofFn_stripExec_fwd bad (execMadvise_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execTkill_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execTgkill_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execSigaltstack_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execRtSigaction_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execRtSigprocmask_stripExec bad) h)
  · exact Or.inl (execClockGettimeRel_stripExec_fwd bad h)
  · exact Or.inl (execGetrandomRel_stripExec_fwd bad h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execSetTidAddress_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execFutex_stripExec bad) h)
  · exact Or.inl (execSchedGetaffinityRel_stripExec_fwd bad h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execGetpid_stripExec bad) h)
  · exact Or.inl (ofFn_stripExec_fwd bad (execGetpid_stripExec bad) h)

/-- Backward lift of a non-exception stripped `Syscall.standard` transition to a matching real
    `Syscall.standard` transition. -/
private theorem standard_stripExec_bwd (bad : BitVec 64 → Bool) {s sRaw' : State}
    (h : Syscall.standard (stripExecState bad s) sRaw')
    (hnotEx : ∀ msg, sRaw'.status ≠ .Exception msg) :
    ∃ sRaw, Syscall.standard s sRaw ∧ sRaw' = stripExecState bad sRaw := by
  refine dispatch_bwd bad Syscall.standardTable (fun e he h => ?_) h
  simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable, Syscall.timeTable,
    Syscall.randomTable, Syscall.miscTable, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ofFn_stripExec_bwd bad (execRead_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execWrite_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execReadv_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execWritev_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execExit_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execExit_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execFcntl_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execIoctl_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execOpenat_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execClose_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execLseek_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execPread64_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execFstat_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execPpoll_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execBrk_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execMunmap_stripExec bad) h
  · exact execMremapRel_stripExec_bwd bad h
  · exact execMmapRel_stripExec_bwd bad h
  · dsimp only at h ⊢
    rcases execMprotect_stripExec bad s with heq | hex
    · exact ⟨execMprotect s, rfl, by unfold SvcRel.ofFn at h; rw [h, heq]⟩
    · unfold SvcRel.ofFn at h; rw [h] at hnotEx; exact absurd hex (hnotEx _)
  · exact ofFn_stripExec_bwd bad (execMadvise_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execTkill_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execTgkill_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execSigaltstack_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execRtSigaction_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execRtSigprocmask_stripExec bad) h
  · exact execClockGettimeRel_stripExec_bwd bad h
  · exact execGetrandomRel_stripExec_bwd bad h
  · exact ofFn_stripExec_bwd bad (execSetTidAddress_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execFutex_stripExec bad) h
  · exact execSchedGetaffinityRel_stripExec_bwd bad h
  · exact ofFn_stripExec_bwd bad (execGetpid_stripExec bad) h
  · exact ofFn_stripExec_bwd bad (execGetpid_stripExec bad) h

/-! ### `NoWeirdExec` Preservation across `Syscall.standard` and `Step Program.pureMem` -/

private theorem noWeirdExec_of_perm_eq {m m' : Memory} (h : ∀ a, m'.perm a = m.perm a)
    (hnw : NoWeirdExec m) : NoWeirdExec m' :=
  fun a hx => by rw [h a] at hx ⊢; exact hnw a hx

private theorem noWeirdExec_mapZero {m : Memory} (base : BitVec 64) (len : Nat)
    (hnw : NoWeirdExec m) : NoWeirdExec (m.mapZero base len) := by
  intro a hx
  by_cases h : (decide ((a - base).toNat < len) && !(m.perm a).mapped) = true
  · have hp : (m.mapZero base len).perm a = some Perm.rw := by
      unfold Mem.perm Mem.mapZero; dsimp only; simp only [h, ↓reduceIte]
    rw [hp] at hx; cases hx
  · have hp : (m.mapZero base len).perm a = m.perm a := by
      unfold Mem.perm Mem.mapZero; dsimp only; simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hp] at hx ⊢; exact hnw a hx

private theorem noWeirdExec_unmapNonFrozen {m : Memory} (base : BitVec 64) (len : Nat)
    (hnw : NoWeirdExec m) : NoWeirdExec (m.unmapNonFrozen base len) := by
  intro a hx
  by_cases h : (decide ((a - base).toNat < len) && !(m.perm a).frozen) = true
  · have hp : (m.unmapNonFrozen base len).perm a = none := by
      unfold Mem.perm Mem.unmapNonFrozen; dsimp only; simp only [h, ↓reduceIte]
    rw [hp] at hx; cases hx
  · have hp : (m.unmapNonFrozen base len).perm a = m.perm a := by
      unfold Mem.perm Mem.unmapNonFrozen; dsimp only; simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hp] at hx ⊢; exact hnw a hx

private theorem noWeirdExec_setPermNonFrozen {m : Memory} (base : BitVec 64) (len : Nat)
    {p : Perm} (hpx : p.x = false) (hnw : NoWeirdExec m) :
    NoWeirdExec (m.setPermNonFrozen base len p) := by
  intro a hx
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hp : (m.setPermNonFrozen base len p).perm a = some p := by
      unfold Mem.perm Mem.setPermNonFrozen; dsimp only; simp only [h, ↓reduceIte]
    rw [hp] at hx; simp [hpx] at hx
  · have hp : (m.setPermNonFrozen base len p).perm a = m.perm a := by
      unfold Mem.perm Mem.setPermNonFrozen; dsimp only; simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hp] at hx ⊢; exact hnw a hx

private theorem noWeirdExec_zeroNonFrozen {m : Memory} (base : BitVec 64) (len : Nat)
    (hnw : NoWeirdExec m) : NoWeirdExec (m.zeroNonFrozen base len) := by
  refine noWeirdExec_of_perm_eq (fun a => ?_) hnw
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · conv => lhs; unfold Mem.perm Mem.zeroNonFrozen; dsimp only; simp only [h, ↓reduceIte]
    cases m.perm a <;> rfl
  · unfold Mem.perm Mem.zeroNonFrozen; dsimp only; simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem noWeirdExec_madvFreeNonFrozen {m : Memory} (base : BitVec 64) (len : Nat)
    (hnw : NoWeirdExec m) : NoWeirdExec (m.madvFreeNonFrozen base len) := by
  refine noWeirdExec_of_perm_eq (fun a => ?_) hnw
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · conv => lhs; unfold Mem.perm Mem.madvFreeNonFrozen; dsimp only; simp only [h, ↓reduceIte]
    cases m.perm a <;> rfl
  · unfold Mem.perm Mem.madvFreeNonFrozen; dsimp only; simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem noWeirdExec_remapRw {m : Memory} (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) (hnw : NoWeirdExec m) :
    NoWeirdExec (m.remapRw oldBase oldSize newBase newSize) := by
  intro a hx
  by_cases hf : (m.perm a).frozen = true
  · have hp : (m.remapRw oldBase oldSize newBase newSize).perm a = m.perm a := by
      unfold Mem.perm Mem.remapRw; dsimp only; simp only [hf, ↓reduceIte]
    rw [hp] at hx ⊢; exact hnw a hx
  · by_cases hnew : (a - newBase).toNat < newSize
    · have hp : (m.remapRw oldBase oldSize newBase newSize).perm a = some Perm.rw := by
        unfold Mem.perm Mem.remapRw; dsimp only; simp only [hf, Bool.false_eq_true, hnew, ↓reduceIte]
      rw [hp] at hx; cases hx
    · by_cases hold : (a - oldBase).toNat < oldSize
      · have hp : (m.remapRw oldBase oldSize newBase newSize).perm a = none := by
          unfold Mem.perm Mem.remapRw; dsimp only; simp only [hf, Bool.false_eq_true, hnew, hold, ↓reduceIte]
        rw [hp] at hx; cases hx
      · have hp : (m.remapRw oldBase oldSize newBase newSize).perm a = m.perm a := by
          unfold Mem.perm Mem.remapRw; dsimp only; simp only [hf, Bool.false_eq_true, hnew, hold, ↓reduceIte]
        rw [hp] at hx ⊢; exact hnw a hx

private theorem evalPpollEntries_perm_eq (fs : FsState) (ufds : BitVec 64) :
    ∀ (rem idx count : Nat) (m m' : Memory) (c : Nat),
      evalPpollEntries fs m ufds rem idx count = some (m', c) →
      ∀ a, m'.perm a = m.perm a
  | 0, _, _, _, _, _, h, a => by cases h; rfl
  | rem + 1, idx, count, m, m', c, h, a => by
    unfold evalPpollEntries at h; dsimp only at h
    split at h
    · cases h
    · cases hfd : fs.fds ((m.read32 (ufds + BitVec.ofNat 64 (idx * 8))).zeroExtend 64) with
      | none =>
        rw [hfd] at h
        have ih := evalPpollEntries_perm_eq fs ufds rem _ _ _ m' c h a
        rw [ih, perm_write16_eq]
      | some desc =>
        rw [hfd] at h
        by_cases hk : (desc.kind == FdKind.stdio || desc.kind == FdKind.localFile) = true
        · simp only [hk, ↓reduceIte] at h
          have ih := evalPpollEntries_perm_eq fs ufds rem _ _ _ m' c h a
          rw [ih, perm_write16_eq]
        · simp only [hk] at h; cases h

private theorem execIovLoop_preserves_noWeirdExec {step : State → State}
    (hstep : ∀ q, NoWeirdExec q.mem → NoWeirdExec (step q).mem) (s0 : State) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (s : State) (acc : Nat),
      NoWeirdExec s.mem → NoWeirdExec (execIovLoop step s0 s acc segs).mem
  | [], _, _, hnw => hnw
  | (base, len) :: rest, s, acc, hnw => by
    unfold execIovLoop; dsimp only
    have hnw1 : NoWeirdExec (step (({ s with regs := s0.regs, pc := s0.pc }.writeReg64 Reg.x1 base).writeReg64 Reg.x2 len)).mem :=
      hstep _ hnw
    generalize step _ = s' at hnw1 ⊢
    cases s'.status with
    | Running =>
      dsimp only
      simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, ite_self]
      by_cases h1 : (s'.readReg64 Reg.x0).slt 0#64 = true
      · simp only [h1, ↓reduceIte]; exact hnw1
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (s'.readReg64 Reg.x0).toNat < len.toNat
        · simp only [h2, ↓reduceIte]; exact hnw1
        · simp only [h2, ↓reduceIte]
          exact execIovLoop_preserves_noWeirdExec hstep s0 rest s' _ hnw1
    | _ => exact hnw1

private theorem execReadCommon_noWeirdExec (s : State) (usePos : Bool) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execReadCommon s usePos).mem := by
  unfold execReadCommon; dsimp only
  cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) with
  | none =>
    simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, ite_self]
    exact hnw
  | some desc =>
    simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setFs_mem, setMem_mem, ite_self]
    repeat (first | exact hnw | exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw | split)

private theorem execWrite_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execWrite s).mem := by
  unfold execWrite; dsimp only
  cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) <;>
    (simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setFs_mem,
      appendTrace_mem, ite_self]; exact hnw)

private theorem readIovecs_error_mem (s : State) :
    ∀ (k : Nat) (v : BitVec 64) (e : State), readIovecs s v k = .error e → e.mem = s.mem
  | 0, _, _, h => by cases h
  | k + 1, v, e, h => by
    unfold readIovecs at h; dsimp only at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases hrec : readIovecs s (v + 16#64) k with
          | error e' => rw [hrec] at h; cases h; exact readIovecs_error_mem s k _ _ hrec
          | ok _ => rw [hrec] at h; cases h

private theorem execRwvCommon_noWeirdExec {step : State → State}
    (hstep : ∀ q, NoWeirdExec q.mem → NoWeirdExec (step q).mem) (isRead : Bool) (s : State)
    (hnw : NoWeirdExec s.mem) : NoWeirdExec (execRwvCommon step isRead s).mem := by
  unfold execRwvCommon; dsimp only
  cases (step ((s.writeReg64 Reg.x1 0#64).writeReg64 Reg.x2 0#64)).status with
  | Running =>
    dsimp only
    cases hread : readIovecs s (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat with
    | error e =>
      simp only [ite_mem, advancePC_mem, writeReg64_mem,
        readIovecs_error_mem s _ _ _ hread, ite_self]
      exact hnw
    | ok segs =>
      simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem]
      repeat (first | exact hnw | exact execIovLoop_preserves_noWeirdExec hstep s segs s 0 hnw | split)
  | _ => exact hnw

private theorem execMmapAt_noWeirdExec (s : State) (base : BitVec 64) (size : Nat)
    (prot : BitVec 64) (baseMem : Memory) (reclaimed : Nat)
    (hnw : NoWeirdExec s.mem) (hnwB : NoWeirdExec baseMem) :
    NoWeirdExec (execMmapAt s base size prot baseMem reclaimed).mem := by
  unfold execMmapAt; dsimp only
  split
  · have h : NoWeirdExec ((baseMem.mapZero base size).setPermNonFrozen base size Perm.protNone) :=
      noWeirdExec_setPermNonFrozen base size rfl (noWeirdExec_mapZero base size hnwB)
    split <;> exact h
  · split
    · exact hnw
    · exact noWeirdExec_mapZero base size hnwB

private theorem applyOpenVerdict_mem (s : State) (v : OpenVerdict) :
    (applyOpenVerdict s v).mem = s.mem := by
  cases v with
  | opened _ _ ch => cases ch <;> rfl
  | errno _ => rfl
  | trap _ => rfl

private theorem execOpenat_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execOpenat s).mem := by
  unfold execOpenat; dsimp only
  cases checkOpenFlags (s.readReg32 Reg.x2) with
  | some v => rw [applyOpenVerdict_mem]; exact hnw
  | none =>
    cases readCString s.mem (s.readReg64 Reg.x1) with
    | ok rawPath => rw [applyOpenVerdict_mem]; exact hnw
    | errno _ => cases s.fs.allocFd <;> exact hnw
    | trap _ => exact hnw

private theorem noWeirdExec_ite {c : Prop} [Decidable c] {m1 m2 : Memory}
    (h1 : NoWeirdExec m1) (h2 : NoWeirdExec m2) : NoWeirdExec (if c then m1 else m2) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem ite_prop_elim {c : Prop} [Decidable c] {P Q R : Prop}
    (h : if c then P else Q) (h1 : P → R) (h2 : Q → R) : R := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact h1 h
  · simp only [hc, ↓reduceIte] at h; exact h2 h

private theorem execFstat_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execFstat s).mem := by
  unfold execFstat withOpenFd; dsimp only
  simp only [ite_mem, advancePC_mem, writeReg64_mem]
  by_cases hneg : (s.readReg32 Reg.x0).slt 0#32 = true
  · simp only [hneg, ↓reduceIte]; exact hnw
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    cases s.fs.fds (BitVec.zeroExtend 64 (s.readReg32 Reg.x0)) with
    | none =>
      dsimp only
      simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, ite_self]
      exact hnw
    | some desc =>
      dsimp only
      simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setMem_mem]
      exact noWeirdExec_ite hnw
        (noWeirdExec_ite hnw (noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw))

private theorem noWeirdExec_state_ite {c : Prop} [Decidable c] {s1 s2 : State}
    (h1 : NoWeirdExec s1.mem) (h2 : NoWeirdExec s2.mem) :
    NoWeirdExec (if c then s1 else s2).mem := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem execPpoll_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execPpoll s).mem := by
  unfold execPpoll; dsimp only
  refine noWeirdExec_state_ite hnw (noWeirdExec_state_ite hnw (noWeirdExec_state_ite hnw
    (noWeirdExec_state_ite hnw (noWeirdExec_state_ite hnw (noWeirdExec_state_ite hnw
    (noWeirdExec_state_ite hnw (noWeirdExec_state_ite hnw
    (noWeirdExec_state_ite (noWeirdExec_state_ite hnw hnw)
    (noWeirdExec_state_ite hnw (noWeirdExec_state_ite hnw ?_))))))))))
  cases hpp : evalPpollEntries s.fs s.mem (s.readReg64 Reg.x0) (s.readReg32 Reg.x1).toNat 0 0 with
  | none => exact hnw
  | some p =>
    rcases p with ⟨m', count⟩
    dsimp only
    exact noWeirdExec_state_ite (noWeirdExec_state_ite hnw hnw)
      (noWeirdExec_of_perm_eq (evalPpollEntries_perm_eq _ _ _ _ _ _ _ _ hpp) hnw)

private theorem execBrk_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execBrk s).mem := by
  unfold execBrk; dsimp only
  simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setBrk_mem,
    setPhysMemAvail_mem, setMem_mem]
  repeat (first | apply noWeirdExec_ite | exact hnw | exact noWeirdExec_unmapNonFrozen _ _ hnw |
    exact noWeirdExec_mapZero _ _ hnw)

private theorem execMunmap_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execMunmap s).mem := by
  unfold execMunmap; dsimp only
  simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem,
    setPhysMemAvail_mem, setMem_mem]
  repeat (first | apply noWeirdExec_ite | exact hnw | exact noWeirdExec_unmapNonFrozen _ _ hnw)

private theorem execMremapRel_noWeirdExec {s sRaw : State}
    (h : execMremapRel s sRaw) (hnw : NoWeirdExec s.mem) : NoWeirdExec sRaw.mem := by
  unfold execMremapRel at h; dsimp only at h
  have hret : ∀ (x : State), x.mem = s.mem → sRaw = x → NoWeirdExec sRaw.mem :=
    fun _ hx heq => by rw [heq, hx]; exact hnw
  exact ite_prop_elim h (hret _ rfl) fun h =>
    ite_prop_elim h (hret _ rfl) fun h =>
    ite_prop_elim h (hret _ rfl) fun h =>
    h.elim (hret _ rfl) fun h =>
    ite_prop_elim h
      (fun h => ite_prop_elim h (hret _ rfl) fun h =>
        ite_prop_elim h (hret _ rfl) fun h =>
        ite_prop_elim h (hret _ rfl) (hret _ rfl))
      (fun h => ite_prop_elim h (hret _ rfl) fun h =>
        ite_prop_elim h (hret _ rfl) fun h =>
        ite_prop_elim h (hret _ rfl) fun h =>
        ite_prop_elim h (hret _ rfl) fun h =>
        h.elim (hret _ rfl) fun h =>
        ite_prop_elim h
          (fun h => ite_prop_elim h
            (fun heq => by rw [heq]; exact noWeirdExec_remapRw _ _ _ _ hnw) fun h =>
            ite_prop_elim h (hret _ rfl) fun h =>
            ite_prop_elim h (hret _ rfl)
              (fun heq => by rw [heq]; exact noWeirdExec_remapRw _ _ _ _ hnw))
          (fun h => h.elim
            (fun ⟨_, _, heq⟩ => by
              rw [heq]
              simp only [ite_mem, advancePC_mem, writeReg64_mem, setPhysMemAvail_mem,
                setMem_mem, setStatus_mem]
              exact noWeirdExec_ite hnw (noWeirdExec_remapRw _ _ _ _ hnw))
            (fun ⟨_, heq⟩ => by rw [heq]; exact hnw)))

private theorem execMmapRel_noWeirdExec {s sRaw : State}
    (h : execMmapRel s sRaw) (hnw : NoWeirdExec s.mem) : NoWeirdExec sRaw.mem := by
  unfold execMmapRel at h; dsimp only at h
  repeat (first
    | (rw [h]; exact hnw)
    | (rw [h]; exact execMmapAt_noWeirdExec s _ _ _ _ _ hnw (noWeirdExec_unmapNonFrozen _ _ hnw))
    | (cases h with
        | inl h1 => rcases h1 with ⟨_, _, rfl⟩; exact execMmapAt_noWeirdExec s _ _ _ _ _ hnw hnw
        | inr h2 => rcases h2 with ⟨_, rfl⟩; exact hnw)
    | (split at h))

private theorem execMprotect_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execMprotect s).mem := by
  unfold execMprotect; dsimp only
  simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setMem_mem, ite_self]
  repeat (first | exact hnw | exact noWeirdExec_setPermNonFrozen _ _ rfl hnw | apply noWeirdExec_ite)

private theorem execMadvise_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execMadvise s).mem := by
  unfold execMadvise; dsimp only
  simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setMem_mem, ite_self]
  repeat (first | exact hnw | exact noWeirdExec_zeroNonFrozen _ _ hnw |
    exact noWeirdExec_madvFreeNonFrozen _ _ hnw | apply noWeirdExec_ite)

private theorem execRtSigaction_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execRtSigaction s).mem := by
  unfold execRtSigaction; dsimp only
  simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setSigAction_mem,
    setSigPending_mem, setMem_mem, ite_self]
  repeat (first | exact hnw | exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw | apply noWeirdExec_ite)

private theorem execRtSigprocmask_noWeirdExec (s : State) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec (execRtSigprocmask s).mem := by
  unfold execRtSigprocmask; dsimp only
  simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setSigMask_mem,
    setSigPending_mem, setMem_mem, ite_self]
  repeat (first | exact hnw | exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw | apply noWeirdExec_ite)

private theorem standard_preserves_noWeirdExec {s sRaw : State}
    (h : Syscall.standard s sRaw) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec sRaw.mem := by
  refine dispatch_noWeirdExec Syscall.standardTable hnw (fun e he h => ?_) h
  have hof : ∀ {f : State → State}, (NoWeirdExec (f s).mem) → SvcRel.ofFn f s sRaw →
      NoWeirdExec sRaw.mem := fun hf heq => by unfold SvcRel.ofFn at heq; rw [heq]; exact hf
  simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable, Syscall.timeTable,
    Syscall.randomTable, Syscall.miscTable, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hof (execReadCommon_noWeirdExec s false hnw) h
  · exact hof (execWrite_noWeirdExec s hnw) h
  · exact hof (execRwvCommon_noWeirdExec (fun q => execReadCommon_noWeirdExec q false) true s hnw) h
  · exact hof (execRwvCommon_noWeirdExec execWrite_noWeirdExec false s hnw) h
  · exact hof hnw h
  · exact hof hnw h
  · exact hof (by unfold execFcntl withOpenFd; dsimp only; repeat (first | exact hnw | split)) h
  · exact hof (by unfold execIoctl withOpenFd; dsimp only; repeat (first | exact hnw | exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw | split)) h
  · exact hof (execOpenat_noWeirdExec s hnw) h
  · exact hof (by unfold execClose withOpenFd; dsimp only; repeat (first | exact hnw | split)) h
  · exact hof (by unfold execLseek withOpenFd; dsimp only; repeat (first | exact hnw | split)) h
  · exact hof (execReadCommon_noWeirdExec s true hnw) h
  · exact hof (execFstat_noWeirdExec s hnw) h
  · exact hof (execPpoll_noWeirdExec s hnw) h
  · exact hof (execBrk_noWeirdExec s hnw) h
  · exact hof (execMunmap_noWeirdExec s hnw) h
  · exact execMremapRel_noWeirdExec h hnw
  · exact execMmapRel_noWeirdExec h hnw
  · exact hof (execMprotect_noWeirdExec s hnw) h
  · exact hof (execMadvise_noWeirdExec s hnw) h
  · exact hof (by unfold execTkill execSendSpecific; dsimp only; simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setSigPending_mem, ite_self]; exact hnw) h
  · exact hof (by unfold execTgkill execSendSpecific; dsimp only; simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setSigPending_mem, ite_self]; exact hnw) h
  · exact hof (by unfold execSigaltstack; dsimp only; simp only [ite_mem, advancePC_mem, writeReg64_mem, setStatus_mem, setSigAltStack_mem, setMem_mem, ite_self]; repeat (first | exact hnw | exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw | apply noWeirdExec_ite)) h
  · exact hof (execRtSigaction_noWeirdExec s hnw) h
  · exact hof (execRtSigprocmask_noWeirdExec s hnw) h
  · dsimp only at h; unfold execClockGettimeRel at h; dsimp only at h
    split at h
    · rw [h]; exact hnw
    · split at h
      · rw [h]; exact hnw
      · rcases h with ⟨_, rfl⟩; exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw
  · dsimp only at h; unfold execGetrandomRel at h; dsimp only at h
    split at h
    · rw [h]; exact hnw
    · split at h
      · rw [h]; exact hnw
      · split at h
        · split at h <;> (rw [h]; exact hnw)
        · split at h
          · split at h <;> (rw [h]; exact hnw)
          · rcases h with ⟨_, _, rfl⟩; exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw
  · exact hof hnw h
  · exact hof (by unfold execFutex; dsimp only; repeat (first | exact hnw | split)) h
  · dsimp only at h; unfold execSchedGetaffinityRel at h; dsimp only at h
    split at h
    · rw [h]; exact hnw
    · rcases h with ⟨_, _, _, h⟩
      split at h
      · rw [h]; exact hnw
      · rcases h with rfl | h
        · exact hnw
        · split at h
          · rw [h]; exact hnw
          · split at h
            · rw [h]; exact hnw
            · rcases h with rfl | h
              · exact hnw
              · split at h
                · split at h <;> (rw [h]; exact hnw)
                · rcases h with ⟨_, rfl⟩; exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw
  · exact hof hnw h
  · exact hof hnw h

private theorem wrapSvcState_noWeirdExec {s sRaw : State}
    (hnw : NoWeirdExec s.mem) (hnwRaw : NoWeirdExec sRaw.mem) :
    NoWeirdExec (wrapSvcState s sRaw).mem := by
  intro a hx
  by_cases hf : (s.mem.perm a).frozen = true
  · have hp : (wrapSvcState s sRaw).mem.perm a = s.mem.perm a := by
      unfold Mem.perm wrapSvcState; dsimp only; simp [hf]
    rw [hp] at hx ⊢; exact hnw a hx
  · have hp : (wrapSvcState s sRaw).mem.perm a = sRaw.mem.perm a := by
      unfold Mem.perm wrapSvcState; dsimp only; simp [hf]
    rw [hp] at hx ⊢; exact hnwRaw a hx

/-- Every `Step Program.pureMem` transition preserves any `Perm.rx` cell verbatim. -/
theorem step_preserves_rx_cell {s s' : State} {a : BitVec 64}
    (hstep : Step Program.pureMem s s') (hrx : s.mem.perm a = some Perm.rx) :
    s'.mem.cells a = s.mem.cells a := by
  cases hstep with
  | exec _ _ _ =>
    exact (execInstPure_mem_perm_and_not_w _ s a).2 (by rw [hrx]; rfl)
  | exec_svc _ _ hsvc =>
    rcases hsvc with ⟨sRaw, _, rfl⟩
    unfold wrapSvcState; dsimp only
    have hfr : (s.mem.perm a).frozen = true := by rw [hrx]; rfl
    simp [hfr]
  | halt_unmapped _ _ => rfl

/-- Every `Steps Program.pureMem` execution preserves any `Perm.rx` cell verbatim. -/
theorem steps_preserves_rx_cell {s s' : State} {a : BitVec 64}
    (hsteps : Steps Program.pureMem s s') (hrx : s.mem.perm a = some Perm.rx) :
    s'.mem.cells a = s.mem.cells a := by
  induction hsteps with
  | refl _ => rfl
  | @step _ s2 _ h1 _ ih =>
    have hc1 := step_preserves_rx_cell h1 hrx
    have hrx2 : s2.mem.perm a = some Perm.rx := by unfold Mem.perm; rw [hc1]; exact hrx
    exact (ih hrx2).trans hc1

/-! ## 3. Stripped-Execute Soundness (`stripExec_runsTo_sound`) -/

private theorem stripExecMem_canExec_imp {bad : BitVec 64 → Bool} {m : Memory}
    (hnw : NoWeirdExec m) :
    ∀ (pc : BitVec 64) (n : Nat),
      (stripExecMem bad m).canExec pc n = true →
      m.canExec pc n = true ∧ ∀ k < n, bad (pc + BitVec.ofNat 64 k) = false := by
  intro pc n hce
  unfold Mem.canExec at hce ⊢
  have hpt : ∀ k < n, (m.perm (pc + BitVec.ofNat 64 k)).x = true ∧
      bad (pc + BitVec.ofNat 64 k) = false := by
    intro k hk
    have hkx := allPerm_pointwise hce k hk
    rw [stripExecMem_perm] at hkx
    cases hb : bad (pc + BitVec.ofNat 64 k)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hkx
      exact ⟨hkx, rfl⟩
    · simp only [hb, ↓reduceIte] at hkx
      cases hm : m.perm (pc + BitVec.ofNat 64 k) with
      | none => simp [hm] at hkx
      | some p =>
        rw [hm] at hkx; simp only [Option.map_some] at hkx
        obtain ⟨hpx, hne⟩ := stripExecPerm_x_imp hkx
        have hrx := hnw (pc + BitVec.ofNat 64 k) (by rw [hm]; exact hpx)
        rw [hm] at hrx
        exact absurd (Option.some.inj hrx) hne
  have hallm : ∀ (base : BitVec 64) (k : Nat),
      (∀ i < k, (m.perm (base + BitVec.ofNat 64 i)).x = true) →
      m.allPerm (·.x) base k = true := fun base k => by
    induction k generalizing base with
    | zero => intro _; rfl
    | succ k ih =>
      intro hi
      simp only [Mem.allPerm, Bool.and_eq_true]
      refine ⟨by simpa using hi 0 (Nat.zero_lt_succ k), ih (base + 1#64) fun i hlt => ?_⟩
      have heq : (base + 1#64) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by bv_omega
      rw [heq]; exact hi (i + 1) (Nat.succ_lt_succ hlt)
  exact ⟨hallm pc n (fun k hk => (hpt k hk).1), fun k hk => (hpt k hk).2⟩

private theorem fetchMem_of_stripExec {bad : BitVec 64 → Bool} {m : Memory}
    (hnw : NoWeirdExec m) {pc : BitVec 64} {inst : Instr}
    (h : Program.pureMem.fetchMem (stripExecMem bad m) pc = some inst) :
    Program.pureMem.fetchMem m pc = some inst ∧ ∀ k < 4, bad (pc + BitVec.ofNat 64 k) = false := by
  unfold CpuProgram.fetchMem at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hmod hce
      simp only [Bool.not_eq_true'] at hce
      have hceT : (stripExecMem bad m).canExec pc 4 = true := by
        cases hc : (stripExecMem bad m).canExec pc 4
        · rw [hc] at hce; exact absurd rfl hce
        · rfl
      obtain ⟨hceM, havoid⟩ := stripExecMem_canExec_imp hnw pc 4 hceT
      rw [stripExecMem_read32] at h
      simp only [hmod, ↓reduceIte, hceM, Bool.not_true, Bool.false_eq_true]
      exact ⟨h, havoid⟩

private theorem processTerminatedOutcome_stripExec (bad : BitVec 64 → Bool) (s : State)
    (out : ProcessOutcome) :
    ProcessTerminatedOutcome (stripExecState bad s) out ↔ ProcessTerminatedOutcome s out := by
  rfl

private theorem not_stepReachesTrace_halted {onExit : ProcessOutcome → Prop}
    {s : State} {tr : List Effect}
    (h : StepReachesTrace Program.pureMem
      (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr)
    (hst : s.status = .Halted) : False := by
  cases h with
  | here hd =>
    rcases hd with ⟨_, (⟨_, h1, _⟩ | ⟨_, h1, _⟩), _⟩ | ⟨_, hf⟩
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; cases h1
    · exact hf
  | step hrun _ _ => rw [hst] at hrun; cases hrun

private theorem not_stepReachesTrace_exception {onExit : ProcessOutcome → Prop}
    {s : State} {tr : List Effect} {msg : String}
    (h : StepReachesTrace Program.pureMem
      (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr)
    (hst : s.status = .Exception msg) : False := by
  cases h with
  | here hd =>
    rcases hd with ⟨_, (⟨_, h1, _⟩ | ⟨_, h1, _⟩), _⟩ | ⟨_, hf⟩
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; cases h1
    · exact hf
  | step hrun _ _ => rw [hst] at hrun; cases hrun

private theorem step_running {s s' : State} (h : Step Program.pureMem s s') :
    s.status = .Running := by
  cases h <;> assumption

private theorem stripExec_stepReachesTrace_aux (bad : BitVec 64 → Bool)
    (onExit : ProcessOutcome → Prop) :
    ∀ {s' : State} {tr : List Effect},
      StepReachesTrace Program.pureMem
        (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
          (sf.status = .OutOfMemory ∧ False)) s' tr →
      ∀ s : State, s' = stripExecState bad s → NoWeirdExec s.mem →
        (∃ out, ProcessExitsWith Program.pureMem s out ∧ onExit out) ∧
        (∀ u, Steps Program.pureMem s u → u.status = .Running →
          NoWeirdExec u.mem ∧
          (∀ k < 4, bad (u.pc + BitVec.ofNat 64 k) = false)) := by
  intro s' tr hreach
  induction hreach with
  | here hdone =>
    intro s hs' _
    subst hs'
    rcases hdone with ⟨out, hterm', honExit, _⟩ | ⟨_, hf⟩
    · have hterm : ProcessTerminatedOutcome s out :=
        (processTerminatedOutcome_stripExec bad s out).mp hterm'
      have hnotRun : s.status ≠ .Running := by
        rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> simp [hst]
      refine ⟨⟨out, ⟨s, Steps.refl s, hterm⟩, honExit⟩, ?_⟩
      intro u hsteps huRun
      cases hsteps with
      | refl _ => exact absurd huRun hnotRun
      | step h1 _ => exact absurd (step_running h1) hnotRun
    · exact False.elim hf
  | step hrun' hprog' hnext ih =>
    intro s hs' hnw
    subst hs'
    have hrun : s.status = .Running := hrun'
    cases hf' : Program.pureMem.fetchMem (stripExecState bad s).mem (stripExecState bad s).pc with
    | none =>
      exact False.elim (not_stepReachesTrace_halted
        (hnext _ (Step.halt_unmapped hrun' hf')) rfl)
    | some inst =>
      obtain ⟨hfetch, havoid_s⟩ := fetchMem_of_stripExec hnw hf'
      simp only [stripExecState_pc] at hfetch havoid_s
      by_cases hsvc_inst : inst = .system false 0#16
      · subst hsvc_inst
        refine ⟨?_, ?_⟩
        · obtain ⟨u', hstep'⟩ := hprog'
          cases hstep' with
          | exec _ hf2 hne =>
            rw [hf'] at hf2; cases hf2; exact absurd rfl hne
          | halt_unmapped _ hf2 =>
            rw [hf'] at hf2; cases hf2
          | exec_svc _ _ heval' =>
            rcases heval' with ⟨sRaw', hstd', rfl⟩
            have hnotEx : ∀ msg, sRaw'.status ≠ .Exception msg := by
              intro msg hst
              exact not_stepReachesTrace_exception
                (hnext _ (Step.exec_svc hrun' hf' ⟨sRaw', hstd', rfl⟩)) hst
            obtain ⟨sRaw, hstd, rfl⟩ := standard_stripExec_bwd bad hstd' hnotEx
            have hstep : Step Program.pureMem s (wrapSvcState s sRaw) :=
              Step.exec_svc hrun hfetch ⟨sRaw, hstd, rfl⟩
            have hnwNext : NoWeirdExec (wrapSvcState s sRaw).mem :=
              wrapSvcState_noWeirdExec hnw (standard_preserves_noWeirdExec hstd hnw)
            obtain ⟨⟨out, ⟨sf, hsteps, hterm⟩, honExit⟩, _⟩ :=
              ih _ (Step.exec_svc hrun' hf' ⟨stripExecState bad sRaw, hstd', rfl⟩)
                (wrapSvcState s sRaw) (stripExecState_wrapSvcState bad s sRaw) hnwNext
            exact ⟨out, ⟨sf, Steps.step hstep hsteps, hterm⟩, honExit⟩
        · intro u hsteps huRun
          cases hsteps with
          | refl _ => exact ⟨hnw, havoid_s⟩
          | step h1 h2 =>
            cases h1 with
            | exec _ hf2 hne =>
              rw [hfetch] at hf2; cases hf2; exact absurd rfl hne
            | halt_unmapped _ hf2 =>
              rw [hfetch] at hf2; cases hf2
            | exec_svc _ _ heval =>
              rcases heval with ⟨sRaw, hstd, rfl⟩
              rcases standard_stripExec_fwd bad hstd with hstd' | ⟨sRaw', hstd', hex⟩
              · have hstep' : Step Program.pureMem (stripExecState bad s)
                    (wrapSvcState (stripExecState bad s) (stripExecState bad sRaw)) :=
                  Step.exec_svc hrun' hf' ⟨stripExecState bad sRaw, hstd', rfl⟩
                have hnwNext : NoWeirdExec (wrapSvcState s sRaw).mem :=
                  wrapSvcState_noWeirdExec hnw (standard_preserves_noWeirdExec hstd hnw)
                exact (ih _ hstep' (wrapSvcState s sRaw)
                  (stripExecState_wrapSvcState bad s sRaw) hnwNext).2 u h2 huRun
              · exact False.elim (not_stepReachesTrace_exception
                  (hnext _ (Step.exec_svc hrun' hf' ⟨sRaw', hstd', rfl⟩)) hex)
      · have hstep' : Step Program.pureMem (stripExecState bad s)
            (execInstPure inst (stripExecState bad s)) :=
          Step.exec hrun' hf' hsvc_inst
        have hstep : Step Program.pureMem s (execInstPure inst s) :=
          Step.exec hrun hfetch hsvc_inst
        have hnwNext : NoWeirdExec (execInstPure inst s).mem :=
          noWeirdExec_of_perm_eq (fun a => (execInstPure_mem_perm_and_not_w inst s a).1) hnw
        obtain ⟨⟨out, ⟨sf, hsteps, hterm⟩, honExit⟩, hall⟩ :=
          ih _ hstep' (execInstPure inst s) (execInstPure_stripExec bad inst s) hnwNext
        refine ⟨⟨out, ⟨sf, Steps.step hstep hsteps, hterm⟩, honExit⟩, ?_⟩
        intro u hsteps_u huRun
        cases hsteps_u with
        | refl _ => exact ⟨hnw, havoid_s⟩
        | step h1 h2 =>
          cases h1 with
          | exec _ hf2 _ =>
            rw [hfetch] at hf2
            have heq := Option.some.inj hf2
            subst heq
            exact hall u h2 huRun
          | exec_svc _ hf2 _ =>
            rw [hfetch] at hf2; exact absurd (Option.some.inj hf2) hsvc_inst
          | halt_unmapped _ hf2 =>
            rw [hfetch] at hf2; cases hf2

/-- **Main Stripped-Execute Soundness Theorem:** if `stripExecState bad s0` terminates cleanly
    under `ProcessRunsTo Program.pureMem` with `onExit` (zero OOM) and `NoWeirdExec s0.mem`, then:
    1. the real unpatched state `s0` exits with some `out` satisfying `onExit out`, and
    2. every reachable `.Running` state `u` (`Steps Program.pureMem s0 u`) avoids fetching any byte
       in `bad` (`∀ k < 4, bad (u.pc + k) = false`). -/
theorem stripExec_runsTo_sound {bad : BitVec 64 → Bool} {s0 : State}
    {onExit : ProcessOutcome → Prop}
    (hnw : NoWeirdExec s0.mem)
    (hruns : ProcessRunsTo Program.pureMem (stripExecState bad s0) onExit (fun _ => False)) :
    (∃ out, ProcessExitsWith Program.pureMem s0 out ∧ onExit out) ∧
    (∀ u, Steps Program.pureMem s0 u → u.status = .Running →
      NoWeirdExec u.mem ∧ ∀ k < 4, bad (u.pc + BitVec.ofNat 64 k) = false) :=
  stripExec_stepReachesTrace_aux bad onExit hruns s0 rfl hnw

/-! ## 4. Unreachability of `MOV* + B target` Trampolines into `bad` -/

private theorem steps_trans {prog : Program} {s1 s2 s3 : State}
    (h1 : Steps prog s1 s2) (h2 : Steps prog s2 s3) : Steps prog s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact Steps.step hs (ih h2)

/-- A 4-byte `Perm.rx` word at 4-byte aligned `pc` in `m` with value `w` fetches as `decode w`. -/
def RxWordAt (m : Memory) (pc : BitVec 64) (w : BitVec 32) : Prop :=
  pc.toNat % 4 = 0 ∧
  (∀ k < 4, m.perm (pc + BitVec.ofNat 64 k) = some Perm.rx) ∧
  m.read32 pc = w

private theorem rxWordAt_of_steps {s0 u : State} {pc : BitVec 64} {w : BitVec 32}
    (hsteps : Steps Program.pureMem s0 u) (hrx : RxWordAt s0.mem pc w) :
    RxWordAt u.mem pc w := by
  obtain ⟨hal, hbytes, hw⟩ := hrx
  have hcell : ∀ k < 4, u.mem.cells (pc + BitVec.ofNat 64 k) = s0.mem.cells (pc + BitVec.ofNat 64 k) :=
    fun k hk => steps_preserves_rx_cell hsteps (hbytes k hk)
  refine ⟨hal, fun k hk => ?_, ?_⟩
  · unfold Mem.perm; rw [hcell k hk]; exact hbytes k hk
  · have hr8 : ∀ k < 4, u.mem.read8 (pc + BitVec.ofNat 64 k) = s0.mem.read8 (pc + BitVec.ofNat 64 k) :=
      fun k hk => by unfold Mem.read8; rw [hcell k hk]
    have h0 : u.mem.read8 pc = s0.mem.read8 pc := by simpa using hr8 0 (by decide)
    have h1 := hr8 1 (by decide)
    have h2 := hr8 2 (by decide)
    have h3 := hr8 3 (by decide)
    simpa [Mem.read32, h0, h1, h2, h3] using hw

private theorem fetchMem_of_rxWordAt {m : Memory} {pc : BitVec 64} {w : BitVec 32}
    (hrx : RxWordAt m pc w) :
    Program.pureMem.fetchMem m pc = decode w := by
  obtain ⟨hal, hbytes, hw⟩ := hrx
  unfold CpuProgram.fetchMem
  have hce : m.canExec pc 4 = true := by
    unfold Mem.canExec
    have b0 : m.perm pc = some Perm.rx := by simpa using hbytes 0 (by decide)
    have b1 : m.perm (pc + 1#64) = some Perm.rx := hbytes 1 (by decide)
    have b2 : m.perm (pc + 1#64 + 1#64) = some Perm.rx := by
      rw [show pc + 1#64 + 1#64 = pc + BitVec.ofNat 64 2 by bv_omega]; exact hbytes 2 (by decide)
    have b3 : m.perm (pc + 1#64 + 1#64 + 1#64) = some Perm.rx := by
      rw [show pc + 1#64 + 1#64 + 1#64 = pc + BitVec.ofNat 64 3 by bv_omega]; exact hbytes 3 (by decide)
    simp only [Mem.allPerm, b0, b1, b2, b3]; rfl
  simp [hal, hce, hw]

/-- A pure register-to-register `MOV Xd, Xm` (`ORR Xd, XZR, Xm`) word steps `u` to a `.Running`
    state with unchanged memory and `pc + 4`. -/
private theorem step_of_mov_word {u : State} {w : BitVec 32} {rd rm : Reg}
    (hrun : u.status = .Running)
    (hrx : RxWordAt u.mem u.pc w)
    (hdec : decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    ∃ u', Step Program.pureMem u u' ∧ u'.status = .Running ∧ u'.pc = u.pc + 4#64 ∧ u'.mem = u.mem := by
  have hf : Program.pureMem.fetchMem u.mem u.pc =
      some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) :=
    (fetchMem_of_rxWordAt hrx).trans hdec
  have hne : Instr.logicalShift .W64 .ORR rd .xzr rm .LSL 0 ≠ .system false 0#16 := by intro h; cases h
  refine ⟨execInstPure (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) u,
    Step.exec hrun hf hne, ?_, ?_, ?_⟩
  · dsimp only [execInstPure, execLogicalShift, evalLogical]
    simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
  · dsimp only [execInstPure, execLogicalShift, evalLogical]
    simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
  · dsimp only [execInstPure, execLogicalShift, evalLogical]
    simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]

/-- An unconditional `B imm26` word steps `u` to a `.Running` state at `u.pc + imm26`. -/
private theorem step_of_b_word {u : State} {w : BitVec 32} {imm26 : BitVec 64}
    (hrun : u.status = .Running)
    (hrx : RxWordAt u.mem u.pc w)
    (hdec : decode w = some (.b imm26)) :
    ∃ u', Step Program.pureMem u u' ∧ u'.status = .Running ∧ u'.pc = u.pc + imm26 := by
  have hf : Program.pureMem.fetchMem u.mem u.pc = some (.b imm26) :=
    (fetchMem_of_rxWordAt hrx).trans hdec
  have hne : Instr.b imm26 ≠ .system false 0#16 := by intro h; cases h
  refine ⟨execInstPure (.b imm26) u, Step.exec hrun hf hne, ?_, ?_⟩
  · dsimp only [execInstPure, CpuState.setPC]; exact hrun
  · rfl

/-- Predicate checking that `w` decodes to a register-only 64-bit `MOV Xd, Xm` (`ORR Xd, XZR, Xm`). -/
def isMovXWord (w : BitVec 32) : Bool :=
  match decode w with
  | some (.logicalShift .W64 .ORR _ rn _ .LSL 0) => rn == .xzr
  | _ => false

/-- Predicate checking that `w` decodes to `B imm26` jumping from `pc` to `target`. -/
def isBranchToWord (pc target : BitVec 64) (w : BitVec 32) : Bool :=
  match decode w with
  | some (.b imm26) => pc + imm26 == target
  | _ => false

/-- Multi-step execution through a `MOV* + B target` trampoline residing in immutable `Perm.rx`
    memory: reaches a `.Running` state with `pc = target`. -/
theorem steps_of_mov_trampoline {s0 u : State} {entry target : BitVec 64}
    {movWords : List (BitVec 32)} {bWord : BitVec 32}
    (hreach : Steps Program.pureMem s0 u) (hrun : u.status = .Running) (hpc : u.pc = entry)
    (hmovs : ∀ i (hi : i < movWords.length),
      RxWordAt s0.mem (entry + BitVec.ofNat 64 (4 * i)) movWords[i] ∧ isMovXWord movWords[i] = true)
    (hb : RxWordAt s0.mem (entry + BitVec.ofNat 64 (4 * movWords.length)) bWord ∧
      isBranchToWord (entry + BitVec.ofNat 64 (4 * movWords.length)) target bWord = true) :
    ∃ v, Steps Program.pureMem s0 v ∧ v.status = .Running ∧ v.pc = target := by
  have hwalk : ∀ (k : Nat), k ≤ movWords.length →
      ∃ uk, Steps Program.pureMem s0 uk ∧ uk.status = .Running ∧
        uk.pc = entry + BitVec.ofNat 64 (4 * k) := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨u, hreach, hrun, ?_⟩; simpa using hpc
    | succ k ih =>
      intro hle
      obtain ⟨uk, hsk, hruk, hpck⟩ := ih (Nat.le_of_succ_le hle)
      have hlt : k < movWords.length := Nat.lt_of_succ_le hle
      obtain ⟨hrx0, hmov⟩ := hmovs k hlt
      have hrx := rxWordAt_of_steps hsk hrx0
      rw [← hpck] at hrx
      unfold isMovXWord at hmov
      cases hdec : decode movWords[k] with
      | none => rw [hdec] at hmov; cases hmov
      | some inst =>
        rw [hdec] at hmov
        cases inst with
        | logicalShift w op rd rn rm sh amt =>
          cases w
          · cases hmov
          · cases op <;> try cases hmov
            cases sh <;> try cases hmov
            cases amt with
            | succ _ => cases hmov
            | zero =>
              have hrn : rn = Reg.xzr := by
                cases rn with
                | xzr => rfl
                | gpr _ => cases hmov
                | sp => cases hmov
              subst hrn
              obtain ⟨uk', hstep, hruk', hpck', _⟩ := step_of_mov_word hruk hrx hdec
              refine ⟨uk', steps_trans hsk (Steps.step hstep (Steps.refl _)), hruk', ?_⟩
              rw [hpck', hpck]; bv_omega
        | _ => cases hmov
  obtain ⟨uEnd, hsEnd, hruEnd, hpcEnd⟩ := hwalk movWords.length (Nat.le_refl _)
  have hrxB := rxWordAt_of_steps hsEnd hb.1
  rw [← hpcEnd] at hrxB
  have hbr := hb.2
  unfold isBranchToWord at hbr
  cases hdecB : decode bWord with
  | none => rw [hdecB] at hbr; cases hbr
  | some inst =>
    rw [hdecB] at hbr
    cases inst with
    | b imm26 =>
      simp only [beq_iff_eq] at hbr
      obtain ⟨v, hstepB, hrv, hpcv⟩ := step_of_b_word hruEnd hrxB hdecB
      refine ⟨v, steps_trans hsEnd (Steps.step hstepB (Steps.refl _)), hrv, ?_⟩
      rw [hpcv, hpcEnd, hbr]
    | _ => cases hbr

/-- If every reachable `.Running` state avoids `bad` and `bad target = true`, then no reachable
    `.Running` state can ever land on `entry` of a `MOV* + B target` trampoline. -/
theorem not_reaches_mov_trampoline {bad : BitVec 64 → Bool} {s0 u : State}
    {entry target : BitVec 64} {movWords : List (BitVec 32)} {bWord : BitVec 32}
    (havoid : ∀ v, Steps Program.pureMem s0 v → v.status = .Running →
      ∀ k < 4, bad (v.pc + BitVec.ofNat 64 k) = false)
    (hbad : bad target = true)
    (hmovs : ∀ i (hi : i < movWords.length),
      RxWordAt s0.mem (entry + BitVec.ofNat 64 (4 * i)) movWords[i] ∧ isMovXWord movWords[i] = true)
    (hb : RxWordAt s0.mem (entry + BitVec.ofNat 64 (4 * movWords.length)) bWord ∧
      isBranchToWord (entry + BitVec.ofNat 64 (4 * movWords.length)) target bWord = true)
    (hreach : Steps Program.pureMem s0 u) (hrun : u.status = .Running) (hpc : u.pc = entry) :
    False := by
  obtain ⟨v, hsv, hrv, hpcv⟩ := steps_of_mov_trampoline hreach hrun hpc hmovs hb
  have hf := havoid v hsv hrv 0 (by decide)
  rw [BitVec.add_zero, hpcv, hbad] at hf
  cases hf

/-! ## 5. `stripExecElfImage`, `WellFormed`, `loadState`, & `NoWeirdExec` from ELF Headers -/

/-- Slice region `r` to sub-interval `[off, off + len)` with permission `p`. -/
def sliceRegion (r : Snapshot.Region) (off len : Nat) (p : Perm) : Snapshot.Region :=
  { start      := BitVec.ofNat 64 (r.start.toNat + off)
    perm       := p
    bytes      := (r.bytes.drop off).take len
    nonAnonLen := r.nonAnonLen - off }

/-- Split a single `Snapshot.Region` against page-aligned `[lo, hi)`: if `r.perm = Perm.rx` and
    `r` overlaps `[lo, hi)`, downgrade the overlap to `Perm.ro` and retain any non-empty `Perm.rx`
    prefix/suffix. -/
def splitRegionForStrip (lo hi : Nat) (r : Snapshot.Region) : List Snapshot.Region :=
  let rStart := r.start.toNat
  let rEnd := rStart + r.bytes.length
  let cutLo := max rStart lo
  let cutHi := min rEnd hi
  if r.perm == Perm.rx && decide (cutLo < cutHi) then
    let preLen := cutLo - rStart
    let midLen := cutHi - cutLo
    let postLen := rEnd - cutHi
    let pre := if preLen > 0 then [sliceRegion r 0 preLen Perm.rx] else []
    let mid := [sliceRegion r preLen midLen Perm.ro]
    let post := if postLen > 0 then [sliceRegion r (preLen + midLen) postLen Perm.rx] else []
    pre ++ mid ++ post
  else
    [r]

/-- `ElfImage` obtained from `img` by downgrading `Perm.rx` segments on `[lo, hi)` to `Perm.ro`. -/
def stripExecElfImage (lo hi : Nat) (img : ElfImage) : ElfImage :=
  { img with segments := img.segments.flatMap (splitRegionForStrip lo hi) }

private theorem sliceRegion_start_toNat {r : Snapshot.Region} {off len : Nat} {p : Perm}
    (hle : r.start.toNat + off + len ≤ 2 ^ 48) :
    (sliceRegion r off len p).start.toNat = r.start.toNat + off := by
  unfold sliceRegion
  have hlt : r.start.toNat + off < 2 ^ 64 := by omega
  exact Nat.mod_eq_of_lt hlt

private theorem sliceRegion_bytes_length {r : Snapshot.Region} {off len : Nat} {p : Perm}
    (hle : off + len ≤ r.bytes.length) :
    (sliceRegion r off len p).bytes.length = len := by
  unfold sliceRegion
  rw [List.length_take, List.length_drop]
  omega

private theorem sliceRegion_alignedValid {r : Snapshot.Region} {off len : Nat} {p : Perm}
    (hvr : regionAlignedValid r = true)
    (hoff : off % Obj.pageSize = 0) (hlen : len > 0 ∧ len % Obj.pageSize = 0)
    (hbound : off + len ≤ r.bytes.length)
    (hp : !(p.w && p.x) = true ∧ (p.r || p.w || p.x) = true) :
    regionAlignedValid (sliceRegion r off len p) = true := by
  unfold regionAlignedValid at hvr ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr ⊢
  have hst := sliceRegion_start_toNat (r := r) (off := off) (len := len) (p := p) (by omega)
  have hbl := sliceRegion_bytes_length (r := r) (off := off) (len := len) (p := p) hbound
  rw [hst, hbl]
  have hpg : Obj.pageSize = 4096 := rfl
  rw [hpg] at hvr hoff hlen ⊢
  refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hlen.1⟩, hlen.2⟩, by omega⟩, hp.1⟩, hp.2⟩

private theorem splitRegionForStrip_ne_nil (lo hi : Nat) (r : Snapshot.Region) :
    splitRegionForStrip lo hi r ≠ [] := by
  unfold splitRegionForStrip
  dsimp only
  split
  · simp
  · simp

private theorem splitRegionForStrip_bounds {lo hi : Nat} {r : Snapshot.Region}
    (hvr : regionAlignedValid r = true) :
    ∀ s ∈ splitRegionForStrip lo hi r,
      r.start.toNat ≤ s.start.toNat ∧
      s.start.toNat + s.bytes.length ≤ r.start.toNat + r.bytes.length := by
  unfold regionAlignedValid at hvr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr
  unfold splitRegionForStrip; dsimp only
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    have hlt := hcond.2
    intro s hs
    simp only [List.mem_append] at hs
    rcases hs with (hpre | hmid) | hpost
    · split at hpre
      · simp only [List.mem_singleton] at hpre; subst hpre
        rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]; omega
      · cases hpre
    · simp only [List.mem_singleton] at hmid; subst hmid
      rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]; omega
    · split at hpost
      · simp only [List.mem_singleton] at hpost; subst hpost
        rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]; omega
      · cases hpost
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem regionsDisjointAndAligned_append {xs ys : List Snapshot.Region}
    (hx : regionsDisjointAndAligned xs = true) (hy : regionsDisjointAndAligned ys = true)
    (hgap : ∀ a b, xs.getLast? = some a → ys.head? = some b →
      a.start.toNat + a.bytes.length ≤ b.start.toNat) :
    regionsDisjointAndAligned (xs ++ ys) = true := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simpa using hx
      | cons y ys' =>
        simp only [List.cons_append, List.nil_append, regionsDisjointAndAligned, Bool.and_eq_true,
          decide_eq_true_eq] at hx ⊢
        exact ⟨⟨hx, hgap x y rfl rfl⟩, hy⟩
    | cons x2 xs' =>
      simp only [List.cons_append, regionsDisjointAndAligned, Bool.and_eq_true,
        decide_eq_true_eq] at hx ⊢
      refine ⟨hx.1, ih hx.2 fun a b ha hb => hgap a b ?_ hb⟩
      simpa using ha

private theorem splitRegionForStrip_disjointAndAligned {lo hi : Nat}
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0)
    {r : Snapshot.Region} (hvr : regionAlignedValid r = true) :
    regionsDisjointAndAligned (splitRegionForStrip lo hi r) = true := by
  have hvr' := hvr
  unfold regionAlignedValid at hvr'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr'
  have hpg : Obj.pageSize = 4096 := rfl
  have hrxP : !(Perm.rx.w && Perm.rx.x) = true ∧ (Perm.rx.r || Perm.rx.w || Perm.rx.x) = true := by
    decide
  have hroP : !(Perm.ro.w && Perm.ro.x) = true ∧ (Perm.ro.r || Perm.ro.w || Perm.ro.x) = true := by
    decide
  unfold splitRegionForStrip; dsimp only
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    have hlt := hcond.2
    have hmodLo : (max r.start.toNat lo - r.start.toNat) % Obj.pageSize = 0 := by
      rw [hpg] at hlo hvr' ⊢
      rcases Nat.le_total r.start.toNat lo with h | h
      · rw [Nat.max_eq_right h]; omega
      · rw [Nat.max_eq_left h]; omega
    have hmodMid : (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo) % Obj.pageSize = 0 := by
      rw [hpg] at hlo hhi hvr' ⊢
      rcases Nat.le_total r.start.toNat lo with h1 | h1 <;>
        rcases Nat.le_total (r.start.toNat + r.bytes.length) hi with h2 | h2
      · rw [Nat.max_eq_right h1, Nat.min_eq_left h2]; omega
      · rw [Nat.max_eq_right h1, Nat.min_eq_right h2]; omega
      · rw [Nat.max_eq_left h1, Nat.min_eq_left h2]; omega
      · rw [Nat.max_eq_left h1, Nat.min_eq_right h2]; omega
    have hmodPost : ((r.start.toNat + r.bytes.length) - min (r.start.toNat + r.bytes.length) hi) % Obj.pageSize = 0 := by
      rw [hpg] at hhi hvr' ⊢
      rcases Nat.le_total (r.start.toNat + r.bytes.length) hi with h2 | h2
      · rw [Nat.min_eq_left h2]; omega
      · rw [Nat.min_eq_right h2]; omega
    have hmodPostOff : ((max r.start.toNat lo - r.start.toNat) +
        (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo)) % Obj.pageSize = 0 := by
      rw [hpg] at hmodLo hmodMid ⊢; omega
    have hvMid : regionAlignedValid (sliceRegion r (max r.start.toNat lo - r.start.toNat)
        (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo) Perm.ro) = true :=
      sliceRegion_alignedValid hvr hmodLo ⟨by omega, hmodMid⟩ (by omega) hroP
    by_cases hpre : max r.start.toNat lo - r.start.toNat > 0 <;>
      by_cases hpost : r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi > 0
    · have hvPre : regionAlignedValid (sliceRegion r 0 (max r.start.toNat lo - r.start.toNat) Perm.rx) = true :=
        sliceRegion_alignedValid hvr (by decide) ⟨hpre, hmodLo⟩ (by omega) hrxP
      have hvPost : regionAlignedValid (sliceRegion r
          ((max r.start.toNat lo - r.start.toNat) +
            (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo))
          (r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi) Perm.rx) = true :=
        sliceRegion_alignedValid hvr hmodPostOff ⟨hpost, hmodPost⟩ (by omega) hrxP
      simp only [hpre, hpost, ↓reduceIte, List.cons_append, List.nil_append,
        regionsDisjointAndAligned, Bool.and_eq_true, decide_eq_true_eq]
      rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega),
          sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega),
          sliceRegion_start_toNat (by omega)]
      exact ⟨⟨hvPre, by omega⟩, ⟨hvMid, by omega⟩, hvPost⟩
    · have hvPre : regionAlignedValid (sliceRegion r 0 (max r.start.toNat lo - r.start.toNat) Perm.rx) = true :=
        sliceRegion_alignedValid hvr (by decide) ⟨hpre, hmodLo⟩ (by omega) hrxP
      simp only [hpre, hpost, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil,
        regionsDisjointAndAligned, Bool.and_eq_true, decide_eq_true_eq]
      rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega),
          sliceRegion_start_toNat (by omega)]
      exact ⟨⟨hvPre, by omega⟩, hvMid⟩
    · have hvPost : regionAlignedValid (sliceRegion r
          ((max r.start.toNat lo - r.start.toNat) +
            (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo))
          (r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi) Perm.rx) = true :=
        sliceRegion_alignedValid hvr hmodPostOff ⟨hpost, hmodPost⟩ (by omega) hrxP
      simp only [hpre, hpost, ↓reduceIte, List.cons_append, List.nil_append,
        regionsDisjointAndAligned, Bool.and_eq_true, decide_eq_true_eq]
      rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega),
          sliceRegion_start_toNat (by omega)]
      exact ⟨⟨hvMid, by omega⟩, hvPost⟩
    · simp only [hpre, hpost, ↓reduceIte, List.nil_append, List.append_nil,
        regionsDisjointAndAligned]
      exact hvMid
  · simpa [regionsDisjointAndAligned] using hvr

private theorem regionsDisjointAndAligned_flatMap_split {lo hi : Nat}
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0) :
    ∀ (rs : List Snapshot.Region),
      regionsDisjointAndAligned rs = true →
      regionsDisjointAndAligned (rs.flatMap (splitRegionForStrip lo hi)) = true
  | [], _ => rfl
  | [r], h => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact splitRegionForStrip_disjointAndAligned hlo hhi h
  | r1 :: r2 :: rest, h => by
    simp only [regionsDisjointAndAligned, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hv1, hgap⟩, htail⟩ := h
    have hv2 : regionAlignedValid r2 = true := by
      cases rest with
      | nil => exact htail
      | cons _ _ =>
        simp only [regionsDisjointAndAligned, Bool.and_eq_true] at htail; exact htail.1.1
    rw [List.flatMap_cons]
    refine regionsDisjointAndAligned_append
      (splitRegionForStrip_disjointAndAligned hlo hhi hv1)
      (regionsDisjointAndAligned_flatMap_split hlo hhi (r2 :: rest) htail) ?_
    intro a b ha hb
    have ha_mem : a ∈ splitRegionForStrip lo hi r1 := List.mem_of_getLast? ha
    have hb_mem : b ∈ splitRegionForStrip lo hi r2 := by
      rw [List.flatMap_cons] at hb
      have hne := splitRegionForStrip_ne_nil lo hi r2
      cases hsp : splitRegionForStrip lo hi r2 with
      | nil => exact absurd hsp hne
      | cons hd tl =>
        rw [hsp, List.cons_append] at hb; cases hb; simp
    have hba := (splitRegionForStrip_bounds hv1 a ha_mem).2
    have hbb := (splitRegionForStrip_bounds hv2 b hb_mem).1
    omega

private theorem regionAlignedValid_of_mem {rs : List Snapshot.Region}
    (h : regionsDisjointAndAligned rs = true) {r : Snapshot.Region} (hr : r ∈ rs) :
    regionAlignedValid r = true := by
  induction rs with
  | nil => cases hr
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hr; subst hr; exact h
    | cons y ys =>
      simp only [regionsDisjointAndAligned, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact h.1.1
      · exact ih h.2 hr'

/-- `stripExecElfImage lo hi img` remains `WellFormed` whenever `lo`/`hi` are page-aligned and
    `img.entry` lies outside `[lo, hi)`. -/
theorem stripExecElfImage_wellFormed {lo hi : Nat} {img : ElfImage}
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0)
    (hwf : img.WellFormed = true) (hentry : inRange lo hi img.entry = false) :
    (stripExecElfImage lo hi img).WellFormed = true := by
  unfold ElfImage.WellFormed at hwf ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hwf ⊢
  obtain ⟨⟨⟨⟨⟨hne, hphent⟩, hdisj⟩, hexec⟩, hbrkMod⟩, hbrkAll⟩ := hwf
  refine ⟨⟨⟨⟨⟨?_, hphent⟩, ?_⟩, ?_⟩, hbrkMod⟩, ?_⟩
  · cases hseg : img.segments with
    | nil => rw [hseg] at hne; cases hne
    | cons r rs =>
      simp only [stripExecElfImage, hseg, List.flatMap_cons, List.isEmpty_eq_false_iff,
        ne_eq, List.append_eq_nil_iff, not_and]
      intro h0; exact absurd h0 (splitRegionForStrip_ne_nil lo hi r)
  · exact regionsDisjointAndAligned_flatMap_split hlo hhi img.segments hdisj
  · unfold entryInExecRegion at hexec ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hexec ⊢
    obtain ⟨heMod, r, hrMem, ⟨⟨hrx, hle1⟩, hle2⟩⟩ := hexec
    refine ⟨heMod, ?_⟩
    have hvr := regionAlignedValid_of_mem hdisj hrMem
    have hvr' := hvr
    unfold regionAlignedValid at hvr'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr'
    have hnotIn : ¬(lo ≤ img.entry.toNat ∧ img.entry.toNat < hi) := by
      unfold inRange at hentry; simpa using hentry
    unfold stripExecElfImage; dsimp only
    by_cases hsp : (r.perm == Perm.rx &&
        decide (max r.start.toNat lo < min (r.start.toNat + r.bytes.length) hi)) = true
    · have hcutLt : max r.start.toNat lo < min (r.start.toNat + r.bytes.length) hi := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp; exact hsp.2
      by_cases hltLo : img.entry.toNat < lo
      · have hprePos : max r.start.toNat lo - r.start.toNat > 0 := by omega
        have he4 : img.entry.toNat + 4 ≤ lo := by
          unfold Obj.pageSize at hlo; omega
        refine ⟨sliceRegion r 0 (max r.start.toNat lo - r.start.toNat) Perm.rx, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨r, hrMem, ?_⟩
          unfold splitRegionForStrip; dsimp only
          simp only [hsp, hprePos, ↓reduceIte, List.cons_append, List.nil_append]
          exact List.mem_cons_self
        · rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]
          exact ⟨⟨rfl, by omega⟩, by omega⟩
      · have hgeHi : hi ≤ img.entry.toNat := by omega
        have hpostPos : r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi > 0 := by
          omega
        refine ⟨sliceRegion r
            ((max r.start.toNat lo - r.start.toNat) +
              (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo))
            (r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi) Perm.rx, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨r, hrMem, ?_⟩
          unfold splitRegionForStrip; dsimp only
          simp only [hsp, hpostPos, ↓reduceIte]
          exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
        · rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]
          exact ⟨⟨rfl, by omega⟩, by omega⟩
    · refine ⟨r, List.mem_flatMap.mpr ⟨r, hrMem, ?_⟩, ⟨⟨hrx, hle1⟩, hle2⟩⟩
      unfold splitRegionForStrip; dsimp only
      simp only [hsp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
  · simp only [List.all_eq_true, decide_eq_true_eq] at hbrkAll ⊢
    intro s hs
    obtain ⟨r, hrMem, hsMem⟩ := List.mem_flatMap.mp hs
    have hvr := regionAlignedValid_of_mem hdisj hrMem
    have hsb := (splitRegionForStrip_bounds hvr s hsMem).2
    have hrb := hbrkAll r hrMem
    dsimp only [stripExecElfImage]
    omega

private theorem findSome?_append {α β : Type} (f : α → Option β) (xs ys : List α) :
    (xs ++ ys).findSome? f = match xs.findSome? f with | some v => some v | none => ys.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases f x with
    | some v => rfl
    | none => exact ih

private theorem loadCellAt_append (xs ys : List Snapshot.Region) (a : BitVec 64) :
    Snapshot.loadCellAt (xs ++ ys) a =
      match Snapshot.loadCellAt xs a with | some v => some v | none => Snapshot.loadCellAt ys a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold Snapshot.loadCellAt at ih ⊢
    simp only [List.cons_append, List.findSome?_cons]
    by_cases h : (a - x.start).toNat < x.bytes.length <;> simp only [h, ↓reduceDIte]
    exact ih

private theorem loadCellAt_region_eq {r : Snapshot.Region} (hvr : regionAlignedValid r = true)
    (lo hi : Nat) (a : BitVec 64) :
    Snapshot.loadCellAt (splitRegionForStrip lo hi r) a =
      Option.map (fun kv => match stripExecCell (inRange lo hi) a (some kv) with
        | some kv' => kv' | none => kv) (Snapshot.loadCellAt [r] a) := by
  have hvr' := hvr
  unfold regionAlignedValid at hvr'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr'
  have hdiff : ∀ (st len : Nat) (hbound : st + len ≤ 2 ^ 48),
      (a - BitVec.ofNat 64 st).toNat < len ↔ st ≤ a.toNat ∧ a.toNat < st + len := by
    intro st len hbound
    have hst64 : (BitVec.ofNat 64 st).toNat = st := Nat.mod_eq_of_lt (by omega)
    constructor
    · intro hlt
      by_cases hge : st ≤ a.toNat
      · have hsub : (a - BitVec.ofNat 64 st).toNat = a.toNat - st := by
          rw [BitVec.toNat_sub, hst64]; omega
        rw [hsub] at hlt; omega
      · exfalso
        have hsub : (a - BitVec.ofNat 64 st).toNat = 2 ^ 64 - st + a.toNat := by
          rw [BitVec.toNat_sub, hst64]; omega
        rw [hsub] at hlt; omega
    · rintro ⟨h1, h2⟩
      have hsub : (a - BitVec.ofNat 64 st).toNat = a.toNat - st := by
        rw [BitVec.toNat_sub, hst64]; omega
      rw [hsub]; omega
  have hdiffR : (a - r.start).toNat < r.bytes.length ↔
      r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length := by
    simpa [BitVec.ofNat_toNat] using hdiff r.start.toNat r.bytes.length (by omega)
  have hcellSlice : ∀ (off len : Nat) (p : Perm) (hb : off + len ≤ r.bytes.length),
      Snapshot.loadCellAt [sliceRegion r off len p] a =
        if h : r.start.toNat + off ≤ a.toNat ∧ a.toNat < r.start.toNat + off + len then
          let i := a.toNat - r.start.toNat
          have hi : i < r.bytes.length := by omega
          some (some (p, { lazyFree := false, anon := if i < r.nonAnonLen then false else true }),
                r.bytes[i])
        else none := by
    intro off len p hb
    unfold Snapshot.loadCellAt; simp only [List.findSome?_cons, List.findSome?_nil]
    have hbl := sliceRegion_bytes_length (r := r) (off := off) (len := len) (p := p) hb
    have hst := sliceRegion_start_toNat (r := r) (off := off) (len := len) (p := p) (by omega)
    have hiff : (a - (sliceRegion r off len p).start).toNat < (sliceRegion r off len p).bytes.length ↔
        r.start.toNat + off ≤ a.toNat ∧ a.toNat < r.start.toNat + off + len := by
      rw [hbl]; exact hdiff (r.start.toNat + off) len (by omega)
    by_cases h : r.start.toNat + off ≤ a.toNat ∧ a.toNat < r.start.toNat + off + len
    · have h' : (a - (sliceRegion r off len p).start).toNat < (sliceRegion r off len p).bytes.length :=
        hiff.mpr h
      simp only [h, h', ↓reduceDIte]
      have hsub : (a - (sliceRegion r off len p).start).toNat = a.toNat - (r.start.toNat + off) := by
        rw [BitVec.toNat_sub, hst]; omega
      have hidx : (sliceRegion r off len p).bytes[(a - (sliceRegion r off len p).start).toNat]'h' =
          r.bytes[a.toNat - r.start.toNat]'(by omega) := by
        have h1 : (sliceRegion r off len p).bytes[(a - (sliceRegion r off len p).start).toNat]'h' =
            (sliceRegion r off len p).bytes[a.toNat - (r.start.toNat + off)]'(by omega) := by
          congr 1
        rw [h1]
        unfold sliceRegion
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hanon : (if (a - (sliceRegion r off len p).start).toNat < (sliceRegion r off len p).nonAnonLen
          then false else true) =
          (if a.toNat - r.start.toNat < r.nonAnonLen then false else true) := by
        rw [hsub]
        unfold sliceRegion; dsimp only
        by_cases hna : a.toNat - r.start.toNat < r.nonAnonLen
        · have h1 : a.toNat - (r.start.toNat + off) < r.nonAnonLen - off := by omega
          simp only [hna, h1, ↓reduceIte]
        · have h1 : ¬(a.toNat - (r.start.toNat + off) < r.nonAnonLen - off) := by omega
          simp only [hna, h1, ↓reduceIte]
      simp only [hidx, hanon]
      rfl
    · have h' : ¬((a - (sliceRegion r off len p).start).toNat < (sliceRegion r off len p).bytes.length) :=
        fun hc => h (hiff.mp hc)
      simp only [h, h', ↓reduceDIte]
  unfold splitRegionForStrip; dsimp only
  split
  · rename_i hsp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsp
    obtain ⟨hrx, hcut⟩ := hsp
    rw [loadCellAt_append, loadCellAt_append]
    have hpre : Snapshot.loadCellAt (if max r.start.toNat lo - r.start.toNat > 0 then
          [sliceRegion r 0 (max r.start.toNat lo - r.start.toNat) Perm.rx] else []) a =
        if h : r.start.toNat ≤ a.toNat ∧ a.toNat < max r.start.toNat lo then
          let vm : LinuxVmMeta := { lazyFree := false, anon := if a.toNat - r.start.toNat < r.nonAnonLen then false else true }
          some (some (Perm.rx, vm), r.bytes[a.toNat - r.start.toNat]'(by omega))
        else none := by
      split
      · simpa using hcellSlice 0 (max r.start.toNat lo - r.start.toNat) Perm.rx (by omega)
      · split
        · omega
        · rfl
    have hmid := hcellSlice (max r.start.toNat lo - r.start.toNat)
      (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo) Perm.ro (by omega)
    have hpost : Snapshot.loadCellAt (if r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi > 0 then
          [sliceRegion r ((max r.start.toNat lo - r.start.toNat) +
            (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo))
            (r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi) Perm.rx] else []) a =
        if h : min (r.start.toNat + r.bytes.length) hi ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length then
          let vm : LinuxVmMeta := { lazyFree := false, anon := if a.toNat - r.start.toNat < r.nonAnonLen then false else true }
          some (some (Perm.rx, vm), r.bytes[a.toNat - r.start.toNat]'(by omega))
        else none := by
      split
      · have hc := hcellSlice ((max r.start.toNat lo - r.start.toNat) +
            (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo))
          (r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi) Perm.rx (by omega)
        have he1 : r.start.toNat + ((max r.start.toNat lo - r.start.toNat) +
            (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo)) =
            min (r.start.toNat + r.bytes.length) hi := by omega
        have he2 : r.start.toNat + ((max r.start.toNat lo - r.start.toNat) +
            (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo)) +
            (r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi) =
            r.start.toNat + r.bytes.length := by omega
        simpa [he1, he2] using hc
      · split
        · omega
        · rfl
    rw [hpre, hmid, hpost]
    have hsr : Snapshot.loadCellAt [r] a =
        if h : r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length then
          let vm : LinuxVmMeta := { lazyFree := false, anon := if a.toNat - r.start.toNat < r.nonAnonLen then false else true }
          some (some (Perm.rx, vm), r.bytes[a.toNat - r.start.toNat]'(by omega))
        else none := by
      unfold Snapshot.loadCellAt; simp only [List.findSome?_cons, List.findSome?_nil]
      by_cases h : r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length
      · have h' := hdiffR.mpr h
        have hsub : (a - r.start).toNat = a.toNat - r.start.toNat := by
          rw [BitVec.toNat_sub]; omega
        simp only [h, h', ↓reduceDIte]
        simp only [hrx, hsub]
        rfl
      · have h' : ¬((a - r.start).toNat < r.bytes.length) := fun hc => h (hdiffR.mp hc)
        simp only [h, h', ↓reduceDIte]
    rw [hsr]
    by_cases haR : r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length
    · by_cases haIn : lo ≤ a.toNat ∧ a.toNat < hi
      · have h1 : ¬(r.start.toNat ≤ a.toNat ∧ a.toNat < max r.start.toNat lo) := by omega
        have h2 : r.start.toNat + (max r.start.toNat lo - r.start.toNat) ≤ a.toNat ∧
            a.toNat < r.start.toNat + (max r.start.toNat lo - r.start.toNat) +
              (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo) := by omega
        have hbadT : inRange lo hi a = true := by unfold inRange; simp [haIn]
        rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left haR]
        simp only [Option.map_some, hbadT, stripExecCell, stripExecPerm, beq_self_eq_true, ↓reduceIte]
      · have hbadF : inRange lo hi a = false := by unfold inRange; simp [haIn]
        by_cases hlt : a.toNat < lo
        · have h1 : r.start.toNat ≤ a.toNat ∧ a.toNat < max r.start.toNat lo := by omega
          rw [dite_eq_left h1, dite_eq_left haR]
          simp only [Option.map_some, hbadF, stripExecCell, Bool.false_eq_true, ↓reduceIte]
        · have h1 : ¬(r.start.toNat ≤ a.toNat ∧ a.toNat < max r.start.toNat lo) := by omega
          have h2 : ¬(r.start.toNat + (max r.start.toNat lo - r.start.toNat) ≤ a.toNat ∧
              a.toNat < r.start.toNat + (max r.start.toNat lo - r.start.toNat) +
                (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo)) := by omega
          have h3 : min (r.start.toNat + r.bytes.length) hi ≤ a.toNat ∧
              a.toNat < r.start.toNat + r.bytes.length := by omega
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, dite_eq_left haR]
          simp only [Option.map_some, hbadF, stripExecCell, Bool.false_eq_true, ↓reduceIte]
    · have h1 : ¬(r.start.toNat ≤ a.toNat ∧ a.toNat < max r.start.toNat lo) := by omega
      have h2 : ¬(r.start.toNat + (max r.start.toNat lo - r.start.toNat) ≤ a.toNat ∧
          a.toNat < r.start.toNat + (max r.start.toNat lo - r.start.toNat) +
            (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo)) := by omega
      have h3 : ¬(min (r.start.toNat + r.bytes.length) hi ≤ a.toNat ∧
          a.toNat < r.start.toNat + r.bytes.length) := by omega
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right haR]; rfl
  · rename_i hnot
    unfold Snapshot.loadCellAt; simp only [List.findSome?_cons, List.findSome?_nil]
    by_cases h : (a - r.start).toNat < r.bytes.length
    · simp only [h, ↓reduceDIte, Option.map_some, stripExecCell, stripExecPerm]
      have haR := hdiffR.mp h
      cases hrx : (r.perm == Perm.rx)
      · cases inRange lo hi a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [hrx, Bool.true_and, decide_eq_true_eq] at hnot
        have hbadF : inRange lo hi a = false := by unfold inRange; simp; omega
        simp only [hbadF, Bool.false_eq_true, ↓reduceIte]
    · simp only [h, ↓reduceDIte, Option.map_none]

private theorem loadCellAt_flatMap_split (lo hi : Nat) (a : BitVec 64) :
    ∀ (rs : List Snapshot.Region),
      regionsDisjointAndAligned rs = true →
      Snapshot.loadCellAt (rs.flatMap (splitRegionForStrip lo hi)) a =
        stripExecCell (inRange lo hi) a (Snapshot.loadCellAt rs a)
  | [], _ => by simp [Snapshot.loadCellAt, stripExecCell]
  | r :: rs, hdisj => by
    have hvr : regionAlignedValid r = true := regionAlignedValid_of_mem hdisj (by simp)
    have htail : regionsDisjointAndAligned rs = true := by
      cases rs with
      | nil => rfl
      | cons _ _ => simp only [regionsDisjointAndAligned, Bool.and_eq_true] at hdisj; exact hdisj.2
    rw [List.flatMap_cons, loadCellAt_append, loadCellAt_region_eq hvr lo hi a,
        loadCellAt_flatMap_split lo hi a rs htail]
    have hcons : Snapshot.loadCellAt (r :: rs) a =
        match Snapshot.loadCellAt [r] a with | some v => some v | none => Snapshot.loadCellAt rs a := by
      simpa using loadCellAt_append [r] rs a
    rw [hcons]
    cases Snapshot.loadCellAt [r] a with
    | none => rfl
    | some kv =>
      simp only [Option.map_some]
      cases hst : stripExecCell (inRange lo hi) a (some kv) with
      | some kv' => rfl
      | none =>
        unfold stripExecCell at hst
        split at hst <;> cases kv with | mk pv b => cases pv <;> cases hst

private theorem except_ite_err_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {k : Except α β}
    {v : β} (h : (if c then Except.error e else k) = Except.ok v) : ¬c ∧ k = Except.ok v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem buildInitialStack_perm {img : ElfImage} {inputs : ProcessInputs}
    {sp : BitVec 64} {stackReg : Snapshot.Region}
    (hstack : buildInitialStack img inputs = .ok (sp, stackReg)) :
    stackReg.perm = Perm.rw := by
  unfold buildInitialStack at hstack
  dsimp only [bind, Except.bind, pure, Except.pure] at hstack
  have h1 := (except_ite_err_ok hstack).2
  have h2 := (except_ite_err_ok h1).2
  have h3 := (except_ite_err_ok h2).2
  have h4 := (except_ite_err_ok h3).2
  have h5 := (except_ite_err_ok h4).2
  have h6 := (except_ite_err_ok h5).2
  have h7 := (except_ite_err_ok h6).2
  have h8 := (except_ite_err_ok h7).2
  have h9 := (except_ite_err_ok h8).2
  cases h9; rfl

/-- Loading `stripExecElfImage lo hi img` yields `stripExecState (inRange lo hi) s0`. -/
theorem stripExecElfImage_loadState {lo hi : Nat} {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0)
    (hentry : inRange lo hi img.entry = false)
    (hload : img.loadState inputs = .ok s0) :
    (stripExecElfImage lo hi img).loadState inputs = .ok (stripExecState (inRange lo hi) s0) := by
  unfold ElfImage.loadState at hload ⊢
  dsimp only [bind, Except.bind, pure, Except.pure] at hload ⊢
  obtain ⟨hwfN, hload⟩ := except_ite_err_ok hload
  have hwf : img.WellFormed = true := by simpa using hwfN
  have hwf' := stripExecElfImage_wellFormed hlo hhi hwf hentry
  have hdisj : regionsDisjointAndAligned img.segments = true := by
    unfold ElfImage.WellFormed at hwf; simp only [Bool.and_eq_true] at hwf; exact hwf.1.1.1.2
  simp only [hwf', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hdirs, hload⟩ := except_ite_err_ok hload
  simp only [hdirs, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hfiles, hload⟩ := except_ite_err_ok hload
  simp only [hfiles, Bool.false_eq_true, ↓reduceIte]
  have hbs : buildInitialStack (stripExecElfImage lo hi img) inputs =
      buildInitialStack img inputs := rfl
  rw [hbs]
  cases hstack : buildInitialStack img inputs with
  | error e => rw [hstack] at hload; cases hload
  | ok pr =>
    rcases pr with ⟨sp, stackReg⟩
    rw [hstack] at hload
    cases hload
    have hstackPerm := buildInitialStack_perm hstack
    have hmemEq :
        (⟨Snapshot.loadCellAt ((stripExecElfImage lo hi img).segments ++ [stackReg])⟩ : Memory) =
        stripExecMem (inRange lo hi) ⟨Snapshot.loadCellAt (img.segments ++ [stackReg])⟩ := by
      ext a
      simp only [stripExecElfImage, stripExecMem, loadCellAt_append,
        loadCellAt_flatMap_split lo hi a img.segments hdisj]
      cases hc : Snapshot.loadCellAt img.segments a with
      | some kv =>
        cases hst : stripExecCell (inRange lo hi) a (some kv) with
        | some kv' => rfl
        | none =>
          unfold stripExecCell at hst
          split at hst <;> cases kv with | mk pv b => cases pv <;> cases hst
      | none =>
        have hstNone : stripExecCell (inRange lo hi) a none = none := by
          unfold stripExecCell; split <;> rfl
        rw [hstNone]
        unfold Snapshot.loadCellAt; simp only [List.findSome?_cons, List.findSome?_nil]
        by_cases hstR : (a - stackReg.start).toNat < stackReg.bytes.length
        · simp only [hstR, ↓reduceDIte, stripExecCell, stripExecPerm, hstackPerm]
          have hne : (Perm.rw == Perm.rx) = false := rfl
          cases inRange lo hi a <;> simp only [hne, Bool.false_eq_true, ↓reduceIte]
        · simp only [hstR, ↓reduceDIte, hstNone]
    simp only [hmemEq, stripExecMem_mapZero]
    rfl

/-! ### Computable `NoWeirdExec` Certificate on ELF Program Headers -/

/-- Decidable check on the raw ELF program header table `phTable` (`ePhnum` 56-byte entries):
    every `PT_LOAD` (`p_type = 1`) header with `PF_X` (`(p_flags &&& 1) != 0`) also has `PF_R`
    (`(p_flags &&& 4) != 0`). Combined with `parseProgramHeader`'s W+X rejection, this certifies
    that every executable region in `img.segments` has `Perm.rx`. -/
def checkPhdrsExecAreRx : Nat → List (BitVec 8) → Bool
  | 0, _ => true
  | n + 1, ph =>
    let pType := listReadU32LE ph 0
    let pFlags := listReadU32LE ph 4
    let ok := !(pType == 1 && (pFlags &&& 1) != 0) || ((pFlags &&& 4) != 0)
    ok && checkPhdrsExecAreRx n (ph.drop 56)

private theorem insertRegionSorted_mem {r x : Snapshot.Region} {xs : List Snapshot.Region} :
    x ∈ insertRegionSorted r xs → x = r ∨ x ∈ xs := by
  induction xs with
  | nil => intro h; simp only [insertRegionSorted, List.mem_singleton] at h; exact Or.inl h
  | cons q qs ih =>
    unfold insertRegionSorted
    split
    · intro h
      rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'
    · intro h
      rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr (List.mem_cons_self)
      · rcases ih h' with rfl | h''
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem q h'')

private theorem parseProgramHeader_execAreRx {bytes ph : List (BitVec 8)}
    {fileSize ePhoff ePhBytes accMaxEnd maxEnd' : Nat}
    {accRegs regs' : List Snapshot.Region} {accPhdr phdr' : BitVec 64}
    (hok : (!(listReadU32LE ph 0 == 1 && (listReadU32LE ph 4 &&& 1) != 0) ||
            ((listReadU32LE ph 4 &&& 4) != 0)) = true)
    (hacc : ∀ r ∈ accRegs, r.perm.x = true → r.perm = Perm.rx)
    (hparse : parseProgramHeader bytes fileSize ph ePhoff ePhBytes accRegs accPhdr accMaxEnd =
      .ok (regs', phdr', maxEnd')) :
    ∀ r ∈ regs', r.perm.x = true → r.perm = Perm.rx := by
  unfold parseProgramHeader at hparse
  dsimp only [bind, Except.bind, pure, Except.pure] at hparse
  by_cases hc0 : (listReadU32LE ph 0 == 0) = true
  · simp only [hc0, ↓reduceIte] at hparse; cases hparse; exact hacc
  simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hparse
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  by_cases hc6 : (listReadU32LE ph 0 == 6) = true
  · simp only [hc6, ↓reduceIte] at hparse; cases hparse; exact hacc
  simp only [hc6, Bool.false_eq_true, ↓reduceIte] at hparse
  by_cases hcStack : (listReadU32LE ph 0 == 0x6474e551) = true
  · simp only [hcStack, ↓reduceIte] at hparse
    have hparse := (except_ite_err_ok hparse).2
    cases hparse; exact hacc
  simp only [hcStack, Bool.false_eq_true, ↓reduceIte] at hparse
  by_cases hcOther : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 || listReadU32LE ph 0 == 0x70000002) = true
  · simp only [hcOther, ↓reduceIte] at hparse; cases hparse; exact hacc
  simp only [hcOther, Bool.false_eq_true, ↓reduceIte] at hparse
  by_cases hp1 : (listReadU32LE ph 0 == 1) = true
  · simp only [hp1, ↓reduceIte] at hparse
    by_cases hmz : (listReadU64LE ph 40 == 0) = true
    · simp only [hmz, ↓reduceIte] at hparse; cases hparse; exact hacc
    simp only [hmz, Bool.false_eq_true, ↓reduceIte] at hparse
    have hparse := (except_ite_err_ok hparse).2
    have hparse := (except_ite_err_ok hparse).2
    have hparse := (except_ite_err_ok hparse).2
    have hparse := (except_ite_err_ok hparse).2
    obtain ⟨hnotwx, hparse⟩ := except_ite_err_ok hparse
    have hparse := (except_ite_err_ok hparse).2
    have hparse := (except_ite_err_ok hparse).2
    have hparse := (except_ite_err_ok hparse).2
    cases hparse
    intro r hr hrx
    rcases insertRegionSorted_mem hr with rfl | hmem
    · have hpx : ((listReadU32LE ph 4 &&& 1) != 0) = true := hrx
      have hpr : ((listReadU32LE ph 4 &&& 4) != 0) = true := by
        simp only [hp1, hpx, Bool.true_and, Bool.not_true, Bool.false_or] at hok
        exact hok
      have hpw : ((listReadU32LE ph 4 &&& 2) != 0) = false := by
        simp only [Bool.and_eq_true, not_and] at hnotwx
        cases hw : ((listReadU32LE ph 4 &&& 2) != 0)
        · rfl
        · exact absurd hpx (hnotwx hw)
      change ({ r := (listReadU32LE ph 4 &&& 4) != 0,
                w := (listReadU32LE ph 4 &&& 2) != 0,
                x := (listReadU32LE ph 4 &&& 1) != 0 } : Perm) = Perm.rx
      rw [hpr, hpw, hpx]; rfl
    · exact hacc r hmem hrx
  · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hparse; cases hparse

private theorem parseProgramHeaders_execAreRx {bytes : List (BitVec 8)}
    {fileSize ePhoff ePhBytes : Nat} :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs' : List Snapshot.Region)
      (accPhdr phdr' : BitVec 64) (accMaxEnd maxEnd' : Nat),
      checkPhdrsExecAreRx n phTable = true →
      (∀ r ∈ accRegs, r.perm.x = true → r.perm = Perm.rx) →
      parseProgramHeaders bytes fileSize ePhoff ePhBytes n phTable accRegs accPhdr accMaxEnd =
        .ok (regs', phdr', maxEnd') →
      ∀ r ∈ regs', r.perm.x = true → r.perm = Perm.rx
  | 0, _, _, _, _, _, _, _, _, hacc, hp => by cases hp; exact hacc
  | n + 1, phTable, accRegs, regs', accPhdr, phdr', accMaxEnd, maxEnd', hchk, hacc, hp => by
    unfold checkPhdrsExecAreRx at hchk
    simp only [Bool.and_eq_true] at hchk
    unfold parseProgramHeaders at hp
    dsimp only [bind, Except.bind] at hp
    cases h1 : parseProgramHeader bytes fileSize phTable ePhoff ePhBytes accRegs accPhdr accMaxEnd with
    | error e => rw [h1] at hp; cases hp
    | ok res =>
      rcases res with ⟨regs1, phdr1, mx1⟩
      rw [h1] at hp
      have hacc1 := parseProgramHeader_execAreRx hchk.1 hacc h1
      exact parseProgramHeaders_execAreRx n (phTable.drop 56) regs1 regs' phdr1 phdr' mx1 maxEnd'
        hchk.2 hacc1 hp

/-- If `ElfImage.parse bytes = .ok img` and `checkPhdrsExecAreRx ePhnum (bytes.drop ePhoff) = true`,
    then every executable segment in `img.segments` has `Perm.rx`. -/
theorem parse_execAreRx {bytes : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse bytes = .ok img)
    (hchk : checkPhdrsExecAreRx (listReadU16LE bytes 56) (bytes.drop (listReadU64LE bytes 32)) = true) :
    ∀ r ∈ img.segments, r.perm.x = true → r.perm = Perm.rx := by
  unfold ElfImage.parse at hparse
  dsimp only [bind, Except.bind, pure, Except.pure] at hparse
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  cases hph : parseProgramHeaders bytes bytes.length (listReadU64LE bytes 32)
      (listReadU16LE bytes 56 * 56) (listReadU16LE bytes 56)
      (bytes.drop (listReadU64LE bytes 32)) [] 0#64 0 with
  | error e => rw [hph] at hparse; cases hparse
  | ok res =>
    rcases res with ⟨regs, phdr, mx⟩
    rw [hph] at hparse
    cases hsym : parseSymtab bytes bytes.length (listReadU64LE bytes 40)
        (listReadU16LE bytes 58) (listReadU16LE bytes 60) with
    | error e => rw [hsym] at hparse; cases hparse
    | ok syms =>
      rw [hsym] at hparse
      have hparse := (except_ite_err_ok hparse).2
      cases hparse
      exact parseProgramHeaders_execAreRx _ _ [] regs 0#64 phdr 0 mx hchk (by simp) hph

/-- Any `s0` loaded by `img.loadState inputs = .ok s0` from an image whose executable segments all
    have `Perm.rx` satisfies `NoWeirdExec s0.mem`. -/
theorem loadState_noWeirdExec {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hseg : ∀ r ∈ img.segments, r.perm.x = true → r.perm = Perm.rx)
    (hload : img.loadState inputs = .ok s0) :
    NoWeirdExec s0.mem := by
  unfold ElfImage.loadState at hload
  dsimp only [bind, Except.bind, pure, Except.pure] at hload
  have hload := (except_ite_err_ok hload).2
  have hload := (except_ite_err_ok hload).2
  have hload := (except_ite_err_ok hload).2
  cases hstack : buildInitialStack img inputs with
  | error e => rw [hstack] at hload; cases hload
  | ok pr =>
    rcases pr with ⟨sp, stackReg⟩
    rw [hstack] at hload
    cases hload
    have hstackPerm := buildInitialStack_perm hstack
    refine noWeirdExec_mapZero _ _ ?_
    intro a hx
    have hrec : ∀ (rs : List Snapshot.Region),
        (∀ r ∈ rs, r.perm.x = true → r.perm = Perm.rx) →
        (Mem.perm ⟨Snapshot.loadCellAt rs⟩ a).x = true →
        Mem.perm ⟨Snapshot.loadCellAt rs⟩ a = some Perm.rx := by
      intro rs
      induction rs with
      | nil => intro _ h; simp [Mem.perm, Snapshot.loadCellAt] at h
      | cons r rs ih =>
        intro hall h
        unfold Mem.perm Snapshot.loadCellAt at h ⊢
        simp only [List.findSome?_cons] at h ⊢
        by_cases hr : (a - r.start).toNat < r.bytes.length
        · simp only [hr, ↓reduceDIte] at h ⊢
          exact congrArg some (hall r List.mem_cons_self h)
        · simp only [hr, ↓reduceDIte] at h ⊢
          exact ih (fun r' hr' => hall r' (List.mem_cons_of_mem r hr')) h
    exact hrec (img.segments ++ [stackReg]) (fun r hr hrx => by
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hseg r hr hrx
      · rw [hstackPerm] at hrx; cases hrx) hx

/-! ## 6. 1-Call `SIGABRT` + Non-Empty `stdout` Refutation (`BinaryRefinementRefuted`) -/

/-- No CLI `Outcome` matches a process outcome that terminated by signal (`out.signal = some _`)
    with non-empty `stdout` (`out.stdout ≠ []`). -/
theorem not_outcomeMatchesProcess_of_signal_stdout_ne_nil {out : ProcessOutcome} {sig : Nat}
    (hsig : out.signal = some sig) (hout : out.stdout ≠ []) (o : Outcome) :
    ¬ OutcomeMatchesProcess o out := by
  intro hm
  cases o with
  | exited _ _ _ =>
    have hnone := hm.1
    rw [hsig] at hnone; cases hnone
  | aborted =>
    exact hout hm.2.2.1

/-- 1-call `send` `SIGABRT` + non-empty `stdout` + `¬ CliReachesSampleNttStuck` refutation of
    `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_send_abort_stdout_ne_nil {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (m : List (BitVec 8)) (hm : m.length ≤ maxPlaintextBytes)
    (r : List.Vector (BitVec 8) 64) {s0 : State} {out : ProcessOutcome} {sig : Nat}
    (hload : elf.loadState (cliProcessInputs (pqSendInputs realPEParams st m r)) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = some sig) (hout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuck elf (pqSendInputs realPEParams st m r)) :
    BinaryRefinementRefuted bytes := by
  have hNone : cliRun elf (pqSendInputs realPEParams st m r) = none :=
    cliRun_eq_none_of_exitsWith_unmatched hload hexit
      (not_outcomeMatchesProcess_of_signal_stdout_ne_nil hsig hout)
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  let dummyX : UnreachedPqxdhPrimitives :=
    { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
      scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
      isValidDhTriple := fun _ _ _ => false }
  have hSpec := (hCorr dummyX).1
  have hmLt : m.length < 2 ^ 32 := by
    have hmax : maxPlaintextBytes < 2 ^ 32 := by decide
    omega
  have hSend := (hSpec st hDom).2.1 m r hmLt
  rcases hSend with ⟨o', hRun', _⟩ | ⟨_, hStuck⟩
  · rw [hNone] at hRun'; cases hRun'
  · exact hNoStuck hStuck

end BugInjection.Proofs.Computational.Tier1b.StripExecAvoid
