/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64

/-!
# Stripped-Execute Avoidance & Trampoline Soundness (`StripExecAvoid`)

Image-free operational-semantics bridge for proving `¬ CliReachesSampleNttStuck` alongside
`ProcessRunsTo` / `ProcessExitsWith` directly on an unpatched `Program.pureMem` ELF execution:

1. `stripExecMem bad m` downgrades `Perm.rx` to `Perm.ro` on bytes satisfying `bad a` while
   preserving every byte value, `LinuxVmMeta`, readability, writability, mapping status, and
   `Perm.frozen` bit.
2. `stripExec_runsTo_inv` / `stripExec_runsTo_sound`: if `ProcessRunsTo Program.pureMem
   (stripExecState bad s0) onExit (fun _ => False)` holds and `Inv s0.mem` holds for any
   step-invariant `Inv` implying `NoWeirdExecOn bad`, then `ProcessRunsTo Program.pureMem s0
   onExit (fun _ => False)` holds and every reachable `.Running` state avoids fetching any byte
   in `bad`.
3. `not_reaches_mov_trampoline`: any immutable `Perm.rx` `MOV* + B target` trampoline jumping
   into `bad` is unreachable in `Steps Program.pureMem s0 u`.
4. `stripExecElfImage`: splits page-aligned `[lo, hi)` out of `Perm.rx` segments of `img` as
   `Perm.ro`, proving `WellFormed` and `(stripExecElfImage lo hi img).loadState inputs =
   .ok (stripExecState (inRange lo hi) s0)`.
-/

set_option autoImplicit false

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1b.StripExecAvoid

open Arm64
open Arm64.Process (
  ElfImage MtState MtSteps MtStepReachesTrace
  ProcessInputs ProcessOutcome ProcessExitsWith ProcessRunsTo
  ProcessTerminatedOutcome SingleProcessRunsTo SingleProcessTerminatedOutcome
  parseProgramHeader parseProgramHeaders parseSymtab
  listReadU16LE listReadU32LE listReadU64LE
  insertRegionSorted regionAlignedValid regionsDisjointAndAligned entryInExecRegion
  buildInitialStack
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

/-- Restricted `NoWeirdExec` needed only on bytes with `bad a = true`. -/
def NoWeirdExecOn (bad : BitVec 64 → Bool) (m : Memory) : Prop :=
  ∀ a, bad a = true → (m.perm a).x = true → m.perm a = some Perm.rx

/-- Every byte in `bad` is frozen (`Perm.rx` or `Perm.ro`, hence cannot be `mmap`ped or
    one-way `mprotect`-frozen from `Perm.rw` to `Perm.rx`). -/
def BadFrozen (bad : BitVec 64 → Bool) (m : Memory) : Prop :=
  ∀ a, bad a = true → (m.perm a).frozen = true

private theorem stripExecPerm_props (p : Perm) :
    (stripExecPerm p).r = p.r ∧
    (stripExecPerm p).w = p.w ∧
    (stripExecPerm p).frozen = p.frozen ∧
    ((stripExecPerm p).w && !(stripExecPerm p).x) = (p.w && !p.x) ∧
    (stripExecPerm p == Perm.rw) = (p == Perm.rw) := by
  cases p with | mk r w x => cases r <;> cases w <;> cases x <;> decide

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
  cases bad a
  · rfl
  · simp only [↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some kv => rcases kv with ⟨pv, b⟩; cases pv with | none => rfl | some pv' => rcases pv' with ⟨p, v⟩; rfl

private theorem stripExecMem_perm_lift {α : Type} (f : Option Perm → α)
    (hf : ∀ p : Perm, f (some (stripExecPerm p)) = f (some p))
    (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    f ((stripExecMem bad m).perm a) = f (m.perm a) := by
  rw [stripExecMem_perm]
  cases bad a <;> cases m.perm a <;> simp [hf]

local macro "strip_cell_eq" d:ident bad:ident m:ident a:ident : tactic =>
  `(tactic| (
    unfold $d stripExecMem stripExecCell; dsimp only
    cases $bad $a
    · rfl
    · simp only [↓reduceIte]
      cases ($m).cells $a with
      | none => rfl
      | some kv => rcases kv with ⟨pv, b⟩; cases pv with
        | none => rfl
        | some pv' => rcases pv' with ⟨p, v⟩; rfl))

@[local simp] theorem stripExecMem_perm_r (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a).r = (m.perm a).r :=
  stripExecMem_perm_lift (·.r) (fun p => (stripExecPerm_props p).1) bad m a

@[local simp] theorem stripExecMem_perm_w (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a).w = (m.perm a).w :=
  stripExecMem_perm_lift (·.w) (fun p => (stripExecPerm_props p).2.1) bad m a

@[local simp] theorem stripExecMem_perm_mapped (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a).mapped = (m.perm a).mapped :=
  stripExecMem_perm_lift (·.mapped) (fun _ => rfl) bad m a

@[local simp] theorem stripExecMem_perm_frozen (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a).frozen = (m.perm a).frozen :=
  stripExecMem_perm_lift (·.frozen) (fun p => (stripExecPerm_props p).2.2.1) bad m a

theorem stripExecMem_perm_w_not_x (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (((stripExecMem bad m).perm a).w && !((stripExecMem bad m).perm a).x) =
      ((m.perm a).w && !(m.perm a).x) :=
  stripExecMem_perm_lift (fun o => o.w && !o.x) (fun p => (stripExecPerm_props p).2.2.2.1) bad m a

theorem stripExecMem_perm_eq_rw (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    ((stripExecMem bad m).perm a == some Perm.rw) = (m.perm a == some Perm.rw) :=
  stripExecMem_perm_lift (· == some Perm.rw)
    (fun p => by cases p with | mk r w x => cases r <;> cases w <;> cases x <;> decide) bad m a

@[local simp] theorem stripExecMem_read8 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read8 a = m.read8 a := by strip_cell_eq Mem.read8 bad m a

theorem stripExecMem_vmMeta (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).vmMeta a = m.vmMeta a := by strip_cell_eq Mem.vmMeta bad m a

theorem stripExecMem_metaReadable (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).metaReadable a = m.metaReadable a := by strip_cell_eq Mem.metaReadable bad m a

@[local simp] theorem stripExecMem_isLazyFree (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).isLazyFree a = m.isLazyFree a := by strip_cell_eq Mem.isLazyFree bad m a

@[local simp] theorem stripExecMem_isAnon (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).isAnon a = m.isAnon a := by strip_cell_eq Mem.isAnon bad m a

theorem stripExecMem_allPerm_congr {bad : BitVec 64 → Bool} {m : Memory}
    {p : Option Perm → Bool} (hp : ∀ a, p ((stripExecMem bad m).perm a) = p (m.perm a)) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).allPerm p addr n = m.allPerm p addr n
  | _, 0 => rfl
  | addr, n + 1 => by simp only [Mem.allPerm, hp addr, stripExecMem_allPerm_congr hp (addr + 1#64) n]

theorem stripExecMem_countPerm_congr {bad : BitVec 64 → Bool} {m : Memory}
    {p : Option Perm → Bool} (hp : ∀ a, p ((stripExecMem bad m).perm a) = p (m.perm a)) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).countPerm p addr n = m.countPerm p addr n
  | _, 0 => rfl
  | addr, n + 1 => by simp only [Mem.countPerm, hp addr, stripExecMem_countPerm_congr hp (addr + 1#64) n]

theorem stripExecMem_allMetaReadable (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).allMetaReadable addr n = m.allMetaReadable addr n
  | _, 0 => rfl
  | addr, n + 1 => by
    simp only [Mem.allMetaReadable, stripExecMem_metaReadable,
      stripExecMem_allMetaReadable bad m (addr + 1#64) n]

@[local simp] theorem stripExecMem_allAnon (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).allAnon addr n = m.allAnon addr n
  | _, 0 => rfl
  | addr, n + 1 => by
    simp only [Mem.allAnon, stripExecMem_isAnon, stripExecMem_allAnon bad m (addr + 1#64) n]

@[local simp] theorem stripExecMem_canRead (bad : BitVec 64 → Bool) (m : Memory) (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).canRead addr n = m.canRead addr n := by
  unfold Mem.canRead
  rw [stripExecMem_allPerm_congr (stripExecMem_perm_r bad m), stripExecMem_allMetaReadable]

@[local simp] theorem stripExecMem_canWrite (bad : BitVec 64 → Bool) (m : Memory) (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).canWrite addr n = m.canWrite addr n :=
  stripExecMem_allPerm_congr (stripExecMem_perm_w_not_x bad m) addr n

@[local simp] theorem stripExecMem_canMap (bad : BitVec 64 → Bool) (m : Memory) (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).canMap addr n = m.canMap addr n :=
  stripExecMem_allPerm_congr (fun a => congrArg (!·) (stripExecMem_perm_mapped bad m a)) addr n

@[local simp] theorem stripExecMem_countRw (bad : BitVec 64 → Bool) (m : Memory) (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).countRw addr n = m.countRw addr n :=
  stripExecMem_countPerm_congr (stripExecMem_perm_eq_rw bad m) addr n

@[local simp] theorem stripExecMem_countPerm_mapped (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).countPerm (·.mapped) addr n = m.countPerm (·.mapped) addr n :=
  stripExecMem_countPerm_congr (stripExecMem_perm_mapped bad m) addr n

@[local simp] theorem stripExecMem_countDataRw (bad : BitVec 64 → Bool) (m : Memory)
    (isStack : BitVec 64 → Bool) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).countDataRw isStack addr n = m.countDataRw isStack addr n
  | _, 0 => rfl
  | addr, n + 1 => by
    unfold AsmCore.Mem.countDataRw
    rw [stripExecMem_countDataRw bad m isStack (addr + 1#64) n, stripExecMem_perm]
    cases bad addr <;> cases m.perm addr with
    | none => rfl
    | some p => cases p with | mk r w x => cases r <;> cases w <;> cases x <;> rfl

@[local simp] theorem stripExecMem_countDataMapped (bad : BitVec 64 → Bool) (m : Memory)
    (isStack : BitVec 64 → Bool) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).countDataMapped isStack addr n = m.countDataMapped isStack addr n
  | _, 0 => rfl
  | addr, n + 1 => by
    unfold AsmCore.Mem.countDataMapped
    rw [stripExecMem_perm_mapped, stripExecMem_countDataMapped bad m isStack (addr + 1#64) n]

@[local simp] theorem stripExecMem_allPerm_r (bad : BitVec 64 → Bool) (m : Memory) (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).allPerm (·.r) addr n = m.allPerm (·.r) addr n :=
  stripExecMem_allPerm_congr (stripExecMem_perm_r bad m) addr n

@[local simp] theorem stripExecMem_allPerm_mapped (bad : BitVec 64 → Bool) (m : Memory) (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).allPerm (·.mapped) addr n = m.allPerm (·.mapped) addr n :=
  stripExecMem_allPerm_congr (stripExecMem_perm_mapped bad m) addr n

@[local simp] theorem stripExecMem_allPerm_notFrozen (bad : BitVec 64 → Bool) (m : Memory) (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).allPerm (fun p => !p.frozen) addr n =
      m.allPerm (fun p => !p.frozen) addr n :=
  stripExecMem_allPerm_congr (fun a => congrArg (!·) (stripExecMem_perm_frozen bad m a)) addr n

@[local simp] theorem stripExecMem_allPerm_rw (bad : BitVec 64 → Bool) (m : Memory) (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).allPerm (· == some Perm.rw) addr n =
      m.allPerm (· == some Perm.rw) addr n :=
  stripExecMem_allPerm_congr (stripExecMem_perm_eq_rw bad m) addr n

@[local simp] theorem stripExecMem_allPerm_w (bad : BitVec 64 → Bool) (m : Memory) (addr : BitVec 64) (n : Nat) :
    (stripExecMem bad m).allPerm (·.w) addr n = m.allPerm (·.w) addr n :=
  stripExecMem_allPerm_congr (stripExecMem_perm_w bad m) addr n

@[local simp] theorem stripExecMem_touchesUnfaultedStack (bad : BitVec 64 → Bool)
    (os : LinuxOsState) (m : Memory) (base : BitVec 64) (len : Nat) :
    os.touchesUnfaultedStack (stripExecMem bad m) base len =
      os.touchesUnfaultedStack m base len := by
  unfold AsmCore.LinuxOsState.touchesUnfaultedStack
  simp only [stripExecMem_perm_eq_rw]

@[local simp] theorem stripExecMem_read16 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read16 a = m.read16 a := by simp [Mem.read16]

@[local simp] theorem stripExecMem_read32 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read32 a = m.read32 a := by simp [Mem.read32]

@[local simp] theorem stripExecMem_read64 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read64 a = m.read64 a := by simp [Mem.read64]

@[local simp] theorem stripExecMem_read128 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (stripExecMem bad m).read128 a = m.read128 a := by simp [Mem.read128]

@[local simp] theorem stripExecMem_readSized (bad : BitVec 64 → Bool) (m : Memory)
    (sz : MemWidth) (signed : Bool) (a : BitVec 64) :
    (stripExecMem bad m).readSized sz signed a = m.readSized sz signed a := by
  cases sz <;> simp [Mem.readSized]

@[local simp] theorem stripExecMem_readSimdSized (bad : BitVec 64 → Bool) (m : Memory)
    (sz : SimdMemSize) (a : BitVec 64) :
    (stripExecMem bad m).readSimdSized sz a = m.readSimdSized sz a := by
  cases sz <;> simp [Mem.readSimdSized]

@[local simp] theorem stripExecMem_readBytes (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (base : BitVec 64) (n : Nat), (stripExecMem bad m).readBytes base n = m.readBytes base n
  | _, 0 => rfl
  | base, n + 1 => by simp only [Mem.readBytes, stripExecMem_read8, stripExecMem_readBytes bad m (base + 1#64) n]

@[local simp] theorem stripExecMem_write8 (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (val : BitVec 8) :
    (stripExecMem bad m).write8 addr val = stripExecMem bad (m.write8 addr val) := by
  ext a; unfold Mem.write8 stripExecMem stripExecCell; dsimp only
  by_cases ha : a = addr
  · subst ha; simp only [↓reduceIte]
    cases bad a
    · rfl
    · simp only [↓reduceIte]
      cases m.cells a with
      | none => rfl
      | some kv => rcases kv with ⟨pv, b⟩; cases pv with | none => rfl | some pv' => rcases pv' with ⟨p, v⟩; rfl
  · simp [ha]

@[local simp] theorem stripExecMem_write16 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) (v : BitVec 16) :
    (stripExecMem bad m).write16 a v = stripExecMem bad (m.write16 a v) := by simp [Mem.write16]

@[local simp] theorem stripExecMem_write32 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (stripExecMem bad m).write32 a v = stripExecMem bad (m.write32 a v) := by simp [Mem.write32]

@[local simp] theorem stripExecMem_write64 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) (v : BitVec 64) :
    (stripExecMem bad m).write64 a v = stripExecMem bad (m.write64 a v) := by simp [Mem.write64]

@[local simp] theorem stripExecMem_write128 (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) (v : BitVec 128) :
    (stripExecMem bad m).write128 a v = stripExecMem bad (m.write128 a v) := by simp [Mem.write128]

@[local simp] theorem stripExecMem_writeSized (bad : BitVec 64 → Bool) (m : Memory)
    (sz : MemWidth) (a : BitVec 64) (v : BitVec 64) :
    (stripExecMem bad m).writeSized sz a v = stripExecMem bad (m.writeSized sz a v) := by
  cases sz <;> simp [Mem.writeSized]

@[local simp] theorem stripExecMem_writeSimdSized (bad : BitVec 64 → Bool) (m : Memory)
    (sz : SimdMemSize) (a : BitVec 64) (v : BitVec 128) :
    (stripExecMem bad m).writeSimdSized sz a v = stripExecMem bad (m.writeSimdSized sz a v) := by
  cases sz <;> simp [Mem.writeSimdSized]

@[local simp] theorem stripExecMem_writeBytes (bad : BitVec 64 → Bool) :
    ∀ (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)),
      (stripExecMem bad m).writeBytes base bs = stripExecMem bad (m.writeBytes base bs)
  | _, _, [] => rfl
  | m, base, b :: rest => by
    simp only [Mem.writeBytes, stripExecMem_write8, stripExecMem_writeBytes bad _ (base + 1#64) rest]

@[local simp] theorem stripExecMem_mapZero (bad : BitVec 64 → Bool) (m : Memory) (base : BitVec 64) (len : Nat) :
    (stripExecMem bad m).mapZero base len = stripExecMem bad (m.mapZero base len) := by
  conv => lhs; unfold Mem.mapZero
  conv => rhs; unfold stripExecMem Mem.mapZero
  congr 1; funext a; dsimp only; simp only [stripExecMem_perm_mapped]
  by_cases hc : (decide ((a - base).toNat < len) && !(m.perm a).mapped) = true
  · simp only [hc, ↓reduceIte, stripExecCell]; cases bad a <;> simp [stripExecPerm, Perm.rw, Perm.rx]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

@[local simp] theorem stripExecMem_unmapNonFrozen (bad : BitVec 64 → Bool) (m : Memory) (base : BitVec 64) (len : Nat) :
    (stripExecMem bad m).unmapNonFrozen base len = stripExecMem bad (m.unmapNonFrozen base len) := by
  conv => lhs; unfold Mem.unmapNonFrozen
  conv => rhs; unfold stripExecMem Mem.unmapNonFrozen
  congr 1; funext a; dsimp only; simp only [stripExecMem_perm_frozen]
  by_cases h : (decide ((a - base).toNat < len) && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte, stripExecCell]; cases bad a <;> rfl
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
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte, stripExecCell, stripExecPerm]
    have hne : (p == Perm.rx) = false := beq_false_of_ne hp
    cases bad a <;> simp [hne]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem stripExecMem_setPermNonFrozen_of_disj (bad : BitVec 64 → Bool) (m : Memory)
    (base : BitVec 64) (len : Nat) (p : Perm)
    (hdisj : ∀ a, (a - base).toNat < len → bad a = false) :
    (stripExecMem bad m).setPermNonFrozen base len p =
      stripExecMem bad (m.setPermNonFrozen base len p) := by
  conv => lhs; unfold Mem.setPermNonFrozen
  conv => rhs; unfold stripExecMem Mem.setPermNonFrozen
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_mapped, stripExecMem_perm_frozen,
    stripExecMem_isLazyFree, stripExecMem_isAnon, stripExecMem_read8]
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hlt : (a - base).toNat < len := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
    simp only [h, ↓reduceIte, stripExecCell, hdisj a hlt, Bool.false_eq_true]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem stripExecCell_nonFrozen_eq (bad : BitVec 64 → Bool) {m : Memory} {a : BitVec 64}
    (hnf : (m.perm a).frozen = false) (v : LinuxVmMeta) (b : BitVec 8) :
    some (Option.map (fun p => (p, v)) ((stripExecMem bad m).perm a), b) =
      stripExecCell bad a (some (Option.map (fun p => (p, v)) (m.perm a), b)) := by
  rw [stripExecMem_perm]; unfold stripExecCell
  cases bad a
  · rfl
  · simp only [↓reduceIte]
    cases hm : m.perm a with
    | none => rfl
    | some q => rw [hm] at hnf; simp [stripExecPerm_of_not_frozen hnf]

@[local simp] theorem stripExecMem_zeroNonFrozen (bad : BitVec 64 → Bool) (m : Memory) (base : BitVec 64) (len : Nat) :
    (stripExecMem bad m).zeroNonFrozen base len = stripExecMem bad (m.zeroNonFrozen base len) := by
  conv => lhs; unfold Mem.zeroNonFrozen
  conv => rhs; unfold stripExecMem Mem.zeroNonFrozen
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_mapped, stripExecMem_perm_frozen, stripExecMem_isAnon]
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hnf : (m.perm a).frozen = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
    simp only [h, ↓reduceIte]; exact stripExecCell_nonFrozen_eq bad hnf _ _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

@[local simp] theorem stripExecMem_madvFreeNonFrozen (bad : BitVec 64 → Bool) (m : Memory) (base : BitVec 64) (len : Nat) :
    (stripExecMem bad m).madvFreeNonFrozen base len = stripExecMem bad (m.madvFreeNonFrozen base len) := by
  conv => lhs; unfold Mem.madvFreeNonFrozen
  conv => rhs; unfold stripExecMem Mem.madvFreeNonFrozen
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_mapped, stripExecMem_perm_frozen, stripExecMem_isAnon, stripExecMem_read8]
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hnf : (m.perm a).frozen = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
    simp only [h, ↓reduceIte]; exact stripExecCell_nonFrozen_eq bad hnf _ _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

@[local simp] theorem stripExecMem_remapRw (bad : BitVec 64 → Bool) (m : Memory)
    (oldBase : BitVec 64) (oldSize : Nat) (newBase : BitVec 64) (newSize : Nat) :
    (stripExecMem bad m).remapRw oldBase oldSize newBase newSize =
      stripExecMem bad (m.remapRw oldBase oldSize newBase newSize) := by
  conv => lhs; unfold Mem.remapRw
  conv => rhs; unfold stripExecMem Mem.remapRw
  congr 1; funext a; dsimp only
  simp only [stripExecMem_perm_frozen, stripExecMem_read8, stripExecMem_isLazyFree, stripExecMem_isAnon]
  by_cases hf : (m.perm a).frozen = true
  · simp only [hf]; rfl
  · simp only [hf]
    by_cases hnew : (a - newBase).toNat < newSize
    · simp only [hnew, ↓reduceIte, stripExecCell]; cases bad a <;> simp [stripExecPerm, Perm.rw, Perm.rx]
    · simp only [hnew, ↓reduceIte]
      by_cases hold : (a - oldBase).toNat < oldSize
      · simp only [hold, ↓reduceIte, stripExecCell]; cases bad a <;> rfl
      · simp only [hold, ↓reduceIte]; rfl

@[local simp] theorem stripExecState_mem (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).mem = stripExecMem bad s.mem := rfl
@[local simp] theorem stripExecState_readReg64 (bad : BitVec 64 → Bool) (s : State) (r : Reg) : (stripExecState bad s).readReg64 r = s.readReg64 r := rfl
@[local simp] theorem stripExecState_readReg32 (bad : BitVec 64 → Bool) (s : State) (r : Reg) : (stripExecState bad s).readReg32 r = s.readReg32 r := rfl
@[local simp] theorem stripExecState_readReg (bad : BitVec 64 → Bool) (s : State) (w : RegWidth) (r : Reg) : (stripExecState bad s).readReg w r = s.readReg w r := rfl
@[local simp] theorem stripExecState_readVReg128 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) : (stripExecState bad s).readVReg128 r = s.readVReg128 r := rfl
@[local simp] private theorem stripExecState_readVReg128_fn (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).readVReg128 = s.readVReg128 := rfl
@[local simp] theorem stripExecState_readVReg64 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) : (stripExecState bad s).readVReg64 r = s.readVReg64 r := rfl
@[local simp] theorem stripExecState_readVReg32 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) : (stripExecState bad s).readVReg32 r = s.readVReg32 r := rfl
@[local simp] theorem stripExecState_readVReg16 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) : (stripExecState bad s).readVReg16 r = s.readVReg16 r := rfl
@[local simp] theorem stripExecState_evalAddrMode (bad : BitVec 64 → Bool) (s : State) (addr : AddrMode) : evalAddrMode (stripExecState bad s) addr = evalAddrMode s addr := by cases addr <;> rfl
@[local simp] theorem stripExecState_writeReg64 (bad : BitVec 64 → Bool) (s : State) (r : Reg) (v : BitVec 64) : (stripExecState bad s).writeReg64 r v = stripExecState bad (s.writeReg64 r v) := rfl
@[local simp] theorem stripExecState_writeReg32 (bad : BitVec 64 → Bool) (s : State) (r : Reg) (v : BitVec 32) : (stripExecState bad s).writeReg32 r v = stripExecState bad (s.writeReg32 r v) := rfl
@[local simp] theorem stripExecState_writeReg (bad : BitVec 64 → Bool) (s : State) (w : Width) (r : Reg) (v : BitVec 64) : (stripExecState bad s).writeReg w r v = stripExecState bad (s.writeReg w r v) := rfl
@[local simp] theorem stripExecState_writeVReg128 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) (v : BitVec 128) : (stripExecState bad s).writeVReg128 r v = stripExecState bad (s.writeVReg128 r v) := rfl
@[local simp] theorem stripExecState_writeVReg64 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) (v : BitVec 64) : (stripExecState bad s).writeVReg64 r v = stripExecState bad (s.writeVReg64 r v) := rfl
@[local simp] theorem stripExecState_writeVReg32 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) (v : BitVec 32) : (stripExecState bad s).writeVReg32 r v = stripExecState bad (s.writeVReg32 r v) := rfl
@[local simp] theorem stripExecState_writeVReg16 (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) (v : BitVec 16) : (stripExecState bad s).writeVReg16 r v = stripExecState bad (s.writeVReg16 r v) := rfl
@[local simp] private theorem stripExecState_spAligned (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).spAligned = s.spAligned := rfl
@[local simp] private theorem stripExecState_readZReg (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) : (stripExecState bad s).readZReg r = s.readZReg r := rfl
@[local simp] private theorem stripExecState_writeZReg (bad : BitVec 64 → Bool) (s : State) (r : BitVec 5) (v : BitVec 2048) : (stripExecState bad s).writeZReg r v = stripExecState bad (s.writeZReg r v) := rfl
@[local simp] private theorem stripExecState_readPReg (bad : BitVec 64 → Bool) (s : State) (r : BitVec 4) : (stripExecState bad s).readPReg r = s.readPReg r := rfl
@[local simp] private theorem stripExecState_writePReg (bad : BitVec 64 → Bool) (s : State) (r : BitVec 4) (v : BitVec 256) : (stripExecState bad s).writePReg r v = stripExecState bad (s.writePReg r v) := rfl
@[local simp] private theorem stripExecState_readFfr (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).readFfr = s.readFfr := rfl
@[local simp] private theorem stripExecState_writeFfr (bad : BitVec 64 → Bool) (s : State) (v : BitVec 256) : (stripExecState bad s).writeFfr v = stripExecState bad (s.writeFfr v) := rfl
@[local simp] theorem stripExecState_advancePC (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).advancePC = stripExecState bad s.advancePC := rfl
@[local simp] theorem stripExecState_setPC (bad : BitVec 64 → Bool) (s : State) (pc : BitVec 64) : (stripExecState bad s).setPC pc = stripExecState bad (s.setPC pc) := rfl
@[local simp] theorem stripExecState_setPState (bad : BitVec 64 → Bool) (s : State) (ps : PState) : (stripExecState bad s).setPState ps = stripExecState bad (s.setPState ps) := rfl
@[local simp] theorem stripExecState_setFpsr (bad : BitVec 64 → Bool) (s : State) (f : BitVec 32) : (stripExecState bad s).setFpsr f = stripExecState bad (s.setFpsr f) := rfl
@[local simp] theorem stripExecState_orFpsr (bad : BitVec 64 → Bool) (s : State) (f : BitVec 32) : (stripExecState bad s).orFpsr f = stripExecState bad (s.orFpsr f) := rfl
@[local simp] theorem stripExecState_setFpcr (bad : BitVec 64 → Bool) (s : State) (f : BitVec 32) : (stripExecState bad s).setFpcr f = stripExecState bad (s.setFpcr f) := rfl
@[local simp] theorem stripExecState_untagDataAddr (bad : BitVec 64 → Bool) (s : State) (addr : BitVec 64) : (stripExecState bad s).untagDataAddr addr = s.untagDataAddr addr := rfl
@[local simp] theorem stripExecState_untagDataAddr_fn (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).untagDataAddr = s.untagDataAddr := rfl
@[local simp] theorem stripExecState_setDit (bad : BitVec 64 → Bool) (s : State) (d : Bool) : (stripExecState bad s).setDit d = stripExecState bad (s.setDit d) := rfl
@[local simp] theorem stripExecState_setStatus (bad : BitVec 64 → Bool) (s : State) (st : ExecStatus) : (stripExecState bad s).setStatus st = stripExecState bad (s.setStatus st) := rfl
@[local simp] theorem stripExecState_stepExclOracle (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).stepExclOracle = stripExecState bad s.stepExclOracle := rfl
@[local simp] theorem stripExecState_setMem (bad : BitVec 64 → Bool) (s : State) (m : Memory) : (stripExecState bad s).setMem (stripExecMem bad m) = stripExecState bad (s.setMem m) := rfl
@[local simp] private theorem stripExecState_storeMem (bad : BitVec 64 → Bool) (s : State) (m : Memory) : (stripExecState bad s).storeMem (stripExecMem bad m) = stripExecState bad (s.storeMem m) := rfl
@[local simp] private theorem stripExecState_setExclMon (bad : BitVec 64 → Bool) (s : State) (mon : Option ExclMonitor) : (stripExecState bad s).setExclMon mon = stripExecState bad (s.setExclMon mon) := rfl
@[local simp] private theorem stripExecState_clearExclMon (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).clearExclMon = stripExecState bad s.clearExclMon := rfl
@[local simp] private theorem stripExecState_regs (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).regs = s.regs := rfl
@[local simp] private theorem stripExecState_vregs (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).vregs = s.vregs := rfl
@[local simp] private theorem stripExecState_sp (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).sp = s.sp := rfl
@[local simp] private theorem stripExecState_pc (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).pc = s.pc := rfl
@[local simp] private theorem stripExecState_pstate (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).pstate = s.pstate := rfl
@[local simp] private theorem stripExecState_tpidrEl0 (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).tpidrEl0 = s.tpidrEl0 := rfl
@[local simp] private theorem stripExecState_fpsr (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).fpsr = s.fpsr := rfl
@[local simp] private theorem stripExecState_fpcr (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).fpcr = s.fpcr := rfl
@[local simp] private theorem stripExecState_tbi0 (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).tbi0 = s.tbi0 := rfl
@[local simp] private theorem stripExecState_dit (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).dit = s.dit := rfl
@[local simp] private theorem stripExecState_exclFails (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).exclFails = s.exclFails := rfl
@[local simp] private theorem stripExecState_exclMon (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).exclMon = s.exclMon := rfl
@[local simp] private theorem stripExecState_cpu (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).cpu = s.cpu := rfl
@[local simp] private theorem stripExecState_zvaGranule (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).zvaGranule = s.zvaGranule := rfl
@[local simp] private theorem stripExecState_cacheLine (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).cacheLine = s.cacheLine := rfl
@[local simp] private theorem stripExecState_sve (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).sve = s.sve := rfl
@[local simp] private theorem stripExecState_icache (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).icache = s.icache := rfl
@[local simp] theorem stripExecState_allIcacheSynced (bad : BitVec 64 → Bool) (s : State) (addr : BitVec 64) :
    ∀ n, (stripExecState bad s).allIcacheSynced addr n = s.allIcacheSynced addr n
  | 0 => rfl
  | n + 1 => by simp only [CpuState.allIcacheSynced, stripExecState_icache, stripExecState_allIcacheSynced bad s _ n]
@[local simp] private theorem stripExecState_dcCvauLine (bad : BitVec 64 → Bool) (s : State) (ea : BitVec 64) : (stripExecState bad s).dcCvauLine ea = stripExecState bad (s.dcCvauLine ea) := rfl
@[local simp] private theorem stripExecState_icIvauLine (bad : BitVec 64 → Bool) (s : State) (ea : BitVec 64) : (stripExecState bad s).icIvauLine ea = stripExecState bad (s.icIvauLine ea) := rfl
@[local simp] private theorem stripExecState_dsbIcache (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).dsbIcache = stripExecState bad s.dsbIcache := rfl
@[local simp] private theorem stripExecState_isbIcache (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).isbIcache = stripExecState bad s.isbIcache := rfl
@[local simp] private theorem stripExecState_dirtyIcacheRange (bad : BitVec 64 → Bool) (s : State) (base : BitVec 64) (len : Nat) : (stripExecState bad s).dirtyIcacheRange base len = stripExecState bad (s.dirtyIcacheRange base len) := rfl
@[local simp] private theorem stripExecState_status (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).status = s.status := rfl
@[local simp] private theorem stripExecState_os (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).os = s.os := rfl
@[local simp] private theorem stripExecState_checkRegSPAligned (bad : BitVec 64 → Bool) (s : State) (r : Reg) : checkRegSPAligned (stripExecState bad s) r = checkRegSPAligned s r := rfl
@[local simp] private theorem stripExecState_checkAddrSPAligned (bad : BitVec 64 → Bool) (s : State) (addr : AddrMode) : checkAddrSPAligned (stripExecState bad s) addr = checkAddrSPAligned s addr := by cases addr <;> rfl
@[local simp] private theorem stripExecState_exclWillFail (bad : BitVec 64 → Bool) (s : State) : (stripExecState bad s).exclWillFail = s.exclWillFail := rfl

@[local simp] private theorem stripExecState_mk (bad : BitVec 64 → Bool)
    (regs vregs sp pc pstate mem tpidrEl0 fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os) :
    (CpuState.mk regs vregs sp pc pstate (stripExecMem bad mem) tpidrEl0 fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os : State) =
      stripExecState bad (CpuState.mk regs vregs sp pc pstate mem tpidrEl0 fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os) := rfl

@[local simp] theorem stripExecState_simdCanReadElems (bad : BitVec 64 → Bool) (s : State) (elemBytes : Nat) :
    ∀ (k : Nat) (rawEa : BitVec 64),
      simdCanReadElems (stripExecState bad s) rawEa elemBytes k = simdCanReadElems s rawEa elemBytes k
  | 0, _ => rfl
  | k + 1, rawEa => by
    simp only [simdCanReadElems, stripExecState_mem, stripExecState_untagDataAddr, stripExecMem_canRead,
      stripExecState_simdCanReadElems bad s elemBytes k]

@[local simp] theorem stripExecState_simdCanWriteElems (bad : BitVec 64 → Bool) (s : State) (elemBytes : Nat) :
    ∀ (k : Nat) (rawEa : BitVec 64),
      simdCanWriteElems (stripExecState bad s) rawEa elemBytes k = simdCanWriteElems s rawEa elemBytes k
  | 0, _ => rfl
  | k + 1, rawEa => by
    simp only [simdCanWriteElems, stripExecState_mem, stripExecState_untagDataAddr, stripExecMem_canWrite,
      stripExecState_simdCanWriteElems bad s elemBytes k]

@[local simp] theorem stripExecState_simdStoreRegsUntag (bad : BitVec 64 → Bool) (untag : BitVec 64 → BitVec 64)
    (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (rawEa : BitVec 64) (m : Memory),
      simdStoreRegsUntag untag sz rd k vt rawEa (stripExecMem bad m) =
        stripExecMem bad (simdStoreRegsUntag untag sz rd k vt rawEa m)
  | 0, _, _, _ => rfl
  | k + 1, vt, rawEa, m => by
    simp only [simdStoreRegsUntag, stripExecMem_writeSimdSized, stripExecState_simdStoreRegsUntag bad untag sz rd k]

@[local simp] theorem stripExecState_simdLoadRegsUntag (bad : BitVec 64 → Bool) (untag : BitVec 64 → BitVec 64)
    (sz : SimdMemSize) :
    ∀ (m : Memory) (k : Nat) (vt : BitVec 5) (rawEa : BitVec 64) (s : State),
      simdLoadRegsUntag untag sz (stripExecMem bad m) k vt rawEa (stripExecState bad s) =
        stripExecState bad (simdLoadRegsUntag untag sz m k vt rawEa s)
  | _, 0, _, _, _ => rfl
  | m, k + 1, vt, rawEa, s => by
    simp only [simdLoadRegsUntag, stripExecMem_readSimdSized, stripExecState_writeVReg128,
      stripExecState_simdLoadRegsUntag bad untag sz m k]

@[local simp] theorem stripExecState_simdStoreRegs (bad : BitVec 64 → Bool) (sz : SimdMemSize)
    (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory),
      simdStoreRegs sz rd k vt ea (stripExecMem bad m) =
        stripExecMem bad (simdStoreRegs sz rd k vt ea m)
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, m => by
    simp only [simdStoreRegs, stripExecMem_writeSimdSized, stripExecState_simdStoreRegs bad sz rd k]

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
  unfold wrapSvcState; cases s; cases sRaw; dsimp only [stripExecState]
  congr 1
  · conv => rhs; unfold stripExecMem
    congr 1; funext a; dsimp only; simp only [stripExecMem_perm_frozen]; split <;> rfl
  · funext a; simp only [stripExecMem_perm_frozen]

private noncomputable def canonIte {α : Type} (c : Prop) (t e : α) : α :=
  @ite α c (Classical.propDecidable c) t e

private theorem ite_eq_canonIte {α : Type} (c : Prop) {d : Decidable c} (t e : α) :
    @ite α c d t e = canonIte c t e := by
  unfold canonIte; cases d <;> cases Classical.propDecidable c <;> first | rfl | contradiction

private noncomputable def canonDecide (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

private theorem decide_eq_canonDecide (p : Prop) {d : Decidable p} :
    @decide p d = canonDecide p := by
  unfold canonDecide; cases d <;> cases Classical.propDecidable p <;> first | rfl | contradiction

@[local simp] private theorem canonIte_fst {α β : Type} (c : Prop) (t e : α × β) :
    (canonIte c t e).1 = canonIte c t.1 e.1 := by unfold canonIte; cases Classical.propDecidable c <;> rfl

@[local simp] private theorem canonIte_snd {α β : Type} (c : Prop) (t e : α × β) :
    (canonIte c t e).2 = canonIte c t.2 e.2 := by unfold canonIte; cases Classical.propDecidable c <;> rfl

@[local simp] private theorem stripExecMem_canonIte (bad : BitVec 64 → Bool) (c : Prop) (t e : Memory) :
    canonIte c (stripExecMem bad t) (stripExecMem bad e) = stripExecMem bad (canonIte c t e) := by
  unfold canonIte; cases Classical.propDecidable c <;> rfl

@[local simp] private theorem stripExecState_canonIte (bad : BitVec 64 → Bool) (c : Prop) (t e : State) :
    canonIte c (stripExecState bad t) (stripExecState bad e) = stripExecState bad (canonIte c t e) := by
  unfold canonIte; cases Classical.propDecidable c <;> rfl

/-! ## 2. Instruction & Syscall Commutation, `NoWeirdExec`, & Immutable `Perm.rx` Cells -/

local macro "strip_inst_simp" : tactic =>
  `(tactic| simp only [stripExecState_regs, stripExecState_vregs, stripExecState_sp, stripExecState_pc,
    stripExecState_pstate, stripExecState_mem, stripExecState_tpidrEl0, stripExecState_fpsr,
    stripExecState_dit, stripExecState_exclFails, stripExecState_exclMon, stripExecState_cpu,
    stripExecState_zvaGranule, stripExecState_cacheLine, stripExecState_sve, stripExecState_icache,
    stripExecState_dcCvauLine, stripExecState_icIvauLine, stripExecState_dsbIcache,
    stripExecState_isbIcache, stripExecState_status, stripExecState_os,
    stripExecState_checkRegSPAligned, stripExecState_checkAddrSPAligned,
    stripExecState_evalAddrMode, stripExecState_exclWillFail,
    stripExecState_readReg64, stripExecState_readReg32, stripExecState_readReg,
    stripExecState_readVReg128, stripExecState_readVReg128_fn, stripExecState_readVReg64,
    stripExecState_readVReg32, stripExecState_readVReg16, stripExecMem_canRead, stripExecMem_canWrite,
    stripExecMem_readSized, stripExecMem_readSimdSized,
    stripExecMem_write8, stripExecMem_write16, stripExecMem_write32, stripExecMem_write64,
    stripExecMem_writeSized, stripExecMem_writeSimdSized,
    stripExecState_simdStoreRegs, stripExecState_simdLoadRegs,
    stripExecState_simdCanReadElems, stripExecState_simdCanWriteElems,
    stripExecState_simdStoreRegsUntag, stripExecState_simdLoadRegsUntag,
    stripExecState_writeReg64, stripExecState_writeReg32, stripExecState_writeReg,
    stripExecState_writeVReg128, stripExecState_writeVReg64, stripExecState_writeVReg32,
    stripExecState_writeVReg16,
    stripExecState_advancePC, stripExecState_setPC, stripExecState_setPState,
    stripExecState_setFpsr, stripExecState_orFpsr, stripExecState_setFpcr,
    stripExecState_untagDataAddr, stripExecState_untagDataAddr_fn,
    stripExecState_fpcr, stripExecState_tbi0, stripExecState_setDit,
    stripExecState_setStatus, stripExecState_stepExclOracle, stripExecState_setMem,
    stripExecState_storeMem, stripExecState_setExclMon, stripExecState_clearExclMon,
    stripExecState_mk, stripExecState_applySimdResult, stripExecState_applySimdSatResult,
    ↓ite_eq_canonIte, ↓decide_eq_canonDecide, canonIte_fst, canonIte_snd,
    stripExecMem_canonIte, stripExecState_canonIte])

@[local simp] private theorem stripExecMem_readMemElem (bad : BitVec 64 → Bool) (m : Memory)
    (msz : SveElemSize) (signed : Bool) (addr : BitVec 64) :
    Sve.readMemElem (stripExecMem bad m) msz signed addr = Sve.readMemElem m msz signed addr := by
  cases msz <;> simp [Sve.readMemElem]

@[local simp] private theorem stripExecMem_writeMemElem (bad : BitVec 64 → Bool) (m : Memory)
    (msz : SveElemSize) (addr : BitVec 64) (val : BitVec 64) :
    Sve.writeMemElem (stripExecMem bad m) msz addr val =
      stripExecMem bad (Sve.writeMemElem m msz addr val) := by
  cases msz <;> simp [Sve.writeMemElem]

private theorem stripExecMem_readMemZ_go (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (acc : BitVec 2048),
      Sve.readMemZ.go (stripExecMem bad m) rem i curAddr acc = Sve.readMemZ.go m rem i curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by unfold Sve.readMemZ.go; rw [stripExecMem_read8, stripExecMem_readMemZ_go bad m k]

@[local simp] private theorem stripExecMem_readMemZ (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (nBytes : Nat) :
    Sve.readMemZ (stripExecMem bad m) addr nBytes = Sve.readMemZ m addr nBytes :=
  stripExecMem_readMemZ_go bad m nBytes 0 addr 0#2048

private theorem stripExecMem_writeMemZ_go (bad : BitVec 64 → Bool) (zVal : BitVec 2048) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.writeMemZ.go zVal rem i curAddr (stripExecMem bad curMem) =
        stripExecMem bad (Sve.writeMemZ.go zVal rem i curAddr curMem)
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by unfold Sve.writeMemZ.go; dsimp only; rw [stripExecMem_write8, stripExecMem_writeMemZ_go bad zVal k]

@[local simp] private theorem stripExecMem_writeMemZ (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (zVal : BitVec 2048) (nBytes : Nat) :
    Sve.writeMemZ (stripExecMem bad m) addr zVal nBytes =
      stripExecMem bad (Sve.writeMemZ m addr zVal nBytes) :=
  stripExecMem_writeMemZ_go bad zVal nBytes 0 addr m

private theorem stripExecMem_readMemP_go (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (acc : BitVec 256),
      Sve.readMemP.go (stripExecMem bad m) rem i curAddr acc = Sve.readMemP.go m rem i curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by unfold Sve.readMemP.go; rw [stripExecMem_read8, stripExecMem_readMemP_go bad m k]

@[local simp] private theorem stripExecMem_readMemP (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (nBytes : Nat) :
    Sve.readMemP (stripExecMem bad m) addr nBytes = Sve.readMemP m addr nBytes :=
  stripExecMem_readMemP_go bad m nBytes 0 addr 0#256

private theorem stripExecMem_writeMemP_go (bad : BitVec 64 → Bool) (pVal : BitVec 256) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.writeMemP.go pVal rem i curAddr (stripExecMem bad curMem) =
        stripExecMem bad (Sve.writeMemP.go pVal rem i curAddr curMem)
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by unfold Sve.writeMemP.go; dsimp only; rw [stripExecMem_write8, stripExecMem_writeMemP_go bad pVal k]

@[local simp] private theorem stripExecMem_writeMemP (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (pVal : BitVec 256) (nBytes : Nat) :
    Sve.writeMemP (stripExecMem bad m) addr pVal nBytes =
      stripExecMem bad (Sve.writeMemP m addr pVal nBytes) :=
  stripExecMem_writeMemP_go bad pVal nBytes 0 addr m

private theorem execLd1Normal_go_stripExec (bad : BitVec 64 → Bool)
    (es msz : SveElemSize) (signed : Bool) (s : State) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 2048),
      Sve.execLd1Normal.go es msz signed (stripExecState bad s) pgVal step rem e curAddr acc =
        Sve.execLd1Normal.go es msz signed s pgVal step rem e curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by
    unfold Sve.execLd1Normal.go
    simp only [stripExecState_mem, stripExecState_untagDataAddr, stripExecMem_canRead, stripExecMem_readMemElem,
      execLd1Normal_go_stripExec bad es msz signed s pgVal step k]

@[local simp] private theorem execLd1_stripExec (bad : BitVec 64 → Bool) (kind : SveLoadKind)
    (es msz : SveElemSize) (signed : Bool) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    Sve.execLd1 kind es msz signed pg zt addr (stripExecState bad s) =
      stripExecState bad (Sve.execLd1 kind es msz signed pg zt addr s) := by
  cases kind with
  | firstFault | nonFault => rfl
  | normal | nonTemporal =>
    unfold Sve.execLd1 Sve.execLd1Normal; dsimp only
    simp only [stripExecState_sve, stripExecState_readPReg,
      execLd1Normal_go_stripExec bad es msz signed s]
    cases Sve.execLd1Normal.go es msz signed s (s.readPReg (pg.zeroExtend 4))
        (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr 0#2048 <;> rfl

private theorem execSt1_go_stripExec (bad : BitVec 64 → Bool) (es msz : SveElemSize)
    (s : State) (pgVal : BitVec 256) (srcVal : BitVec 2048) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execSt1.go es msz (stripExecState bad s) pgVal srcVal step rem e curAddr (stripExecMem bad curMem) =
        (Sve.execSt1.go es msz s pgVal srcVal step rem e curAddr curMem).map (stripExecMem bad)
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by
    unfold Sve.execSt1.go; simp only [stripExecState_untagDataAddr, stripExecMem_canWrite, stripExecMem_writeMemElem]
    repeat (first | rfl | exact execSt1_go_stripExec bad es msz s pgVal srcVal step k _ _ _ | split)

@[local simp] private theorem execSt1_stripExec (bad : BitVec 64 → Bool) (es msz : SveElemSize)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) :
    Sve.execSt1 es msz pg zt addr (stripExecState bad s) =
      stripExecState bad (Sve.execSt1 es msz pg zt addr s) := by
  unfold Sve.execSt1; dsimp only
  simp only [stripExecState_sve, stripExecState_readPReg, stripExecState_readZReg,
    stripExecState_mem, execSt1_go_stripExec]
  cases Sve.execSt1.go es msz s (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

private theorem execLd1rq_goQuad_stripExec (bad : BitVec 64 → Bool)
    (es : SveElemSize) (s : State) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 128),
      Sve.execLd1rq.goQuad es (stripExecState bad s) pgVal step rem e curAddr acc =
        Sve.execLd1rq.goQuad es s pgVal step rem e curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by
    unfold Sve.execLd1rq.goQuad
    simp only [stripExecState_mem, stripExecState_untagDataAddr, stripExecMem_canRead, stripExecMem_readMemElem,
      execLd1rq_goQuad_stripExec bad es s pgVal step k]

@[local simp] private theorem execLd1rq_stripExec (bad : BitVec 64 → Bool) (es : SveElemSize)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) :
    Sve.execLd1rq es pg zt addr (stripExecState bad s) =
      stripExecState bad (Sve.execLd1rq es pg zt addr s) := by
  unfold Sve.execLd1rq; dsimp only
  simp only [stripExecState_sve, stripExecState_readPReg, execLd1rq_goQuad_stripExec bad es s]
  cases Sve.execLd1rq.goQuad es s (s.readPReg (pg.zeroExtend 4)) (BitVec.ofNat 64 es.bytes)
      (16 / es.bytes) 0 addr 0#128 <;> rfl

private theorem execLdN_goLane_stripExec (bad : BitVec 64 → Bool)
    (nreg : Nat) (es : SveElemSize) (addr : BitVec 64) (s : State) (pgVal : BitVec 256) (r : Nat) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execLdN.goLane nreg es addr (stripExecState bad s) pgVal r rem e acc =
        Sve.execLdN.goLane nreg es addr s pgVal r rem e acc
  | 0, _, _ => rfl
  | k + 1, _, _ => by
    unfold Sve.execLdN.goLane
    simp only [stripExecState_mem, stripExecState_untagDataAddr, stripExecMem_canRead, stripExecMem_readMemElem,
      execLdN_goLane_stripExec bad nreg es addr s pgVal r k]

private theorem execLdN_goRegs_stripExec (bad : BitVec 64 → Bool) (zt : BitVec 5)
    (load1 load2 : Nat → Option (BitVec 2048)) (hload : ∀ r, load1 r = load2 r) :
    ∀ (rem r : Nat) (cur : State),
      Sve.execLdN.goRegs zt load1 rem r (stripExecState bad cur) =
        (Sve.execLdN.goRegs zt load2 rem r cur).map (stripExecState bad)
  | 0, _, _ => rfl
  | k + 1, r, cur => by
    unfold Sve.execLdN.goRegs; rw [hload r]
    cases load2 r with
    | none => rfl
    | some _ => dsimp only; rw [stripExecState_writeZReg]; exact execLdN_goRegs_stripExec bad zt load1 load2 hload k (r + 1) _

@[local simp] private theorem execLdN_stripExec (bad : BitVec 64 → Bool) (nreg : Nat) (es : SveElemSize)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) :
    Sve.execLdN nreg es pg zt addr (stripExecState bad s) =
      stripExecState bad (Sve.execLdN nreg es pg zt addr s) := by
  unfold Sve.execLdN; dsimp only; simp only [stripExecState_sve, stripExecState_readPReg]
  rw [execLdN_goRegs_stripExec bad zt _ _ (fun r => execLdN_goLane_stripExec bad nreg es addr s _ r _ 0 0#2048)]
  cases Sve.execLdN.goRegs zt _ nreg 0 s <;> rfl

private theorem execStN_goReg_stripExec (bad : BitVec 64 → Bool) (es : SveElemSize)
    (zt : BitVec 5) (s : State) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remR r e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execStN.goReg es zt (stripExecState bad s) pgVal step remR r e curAddr (stripExecMem bad curMem) =
        (Sve.execStN.goReg es zt s pgVal step remR r e curAddr curMem).map (fun p => (stripExecMem bad p.1, p.2))
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, _, _ => by
    unfold Sve.execStN.goReg
    simp only [stripExecState_untagDataAddr, stripExecMem_canWrite, stripExecState_readZReg, stripExecMem_writeMemElem]
    repeat (first | rfl | exact execStN_goReg_stripExec bad es zt s pgVal step k _ _ _ _ | split)

private theorem execStN_goLane_stripExec (bad : BitVec 64 → Bool) (nreg : Nat) (es : SveElemSize)
    (zt : BitVec 5) (s : State) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execStN.goLane nreg es zt (stripExecState bad s) pgVal step remE e curAddr (stripExecMem bad curMem) =
        (Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr curMem).map (stripExecMem bad)
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, curMem => by
    unfold Sve.execStN.goLane; rw [execStN_goReg_stripExec]
    cases Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr curMem with
    | none => rfl
    | some p => exact execStN_goLane_stripExec bad nreg es zt s pgVal step k (e + 1) p.2 p.1

@[local simp] private theorem execStN_stripExec (bad : BitVec 64 → Bool) (nreg : Nat) (es : SveElemSize)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) :
    Sve.execStN nreg es pg zt addr (stripExecState bad s) =
      stripExecState bad (Sve.execStN nreg es pg zt addr s) := by
  unfold Sve.execStN; dsimp only
  simp only [stripExecState_sve, stripExecState_readPReg, stripExecState_mem, execStN_goLane_stripExec]
  cases Sve.execStN.goLane nreg es zt s (s.readPReg (pg.zeroExtend 4)) (BitVec.ofNat 64 es.bytes)
      (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

@[local simp] private theorem goGatherSV_stripExec (bad : BitVec 64 → Bool) (s : State)
    (msz : SveElemSize) (signed offSigned offIs64 : Bool) (es : SveElemSize)
    (pgVal : BitVec 256) (base : BitVec 64) (zmVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execMemOrCtrl?.goGatherSV (stripExecState bad s) msz signed offSigned offIs64 es pgVal
          base zmVal scale rem e acc =
        Sve.execMemOrCtrl?.goGatherSV s msz signed offSigned offIs64 es pgVal base zmVal scale rem e acc
  | 0, _, _ => rfl
  | k + 1, _, _ => by
    unfold Sve.execMemOrCtrl?.goGatherSV
    simp only [stripExecState_mem, stripExecState_untagDataAddr, stripExecMem_canRead, stripExecMem_readMemElem,
      goGatherSV_stripExec bad s msz signed offSigned offIs64 es pgVal base zmVal scale k]

@[local simp] private theorem goGatherVI_stripExec (bad : BitVec 64 → Bool) (s : State)
    (is64 : Bool) (msz : SveElemSize) (signed : Bool) (es : SveElemSize)
    (pgVal : BitVec 256) (znVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execMemOrCtrl?.goGatherVI (stripExecState bad s) is64 msz signed es pgVal znVal immOff rem e acc =
        Sve.execMemOrCtrl?.goGatherVI s is64 msz signed es pgVal znVal immOff rem e acc
  | 0, _, _ => rfl
  | k + 1, _, _ => by
    unfold Sve.execMemOrCtrl?.goGatherVI
    simp only [stripExecState_mem, stripExecState_untagDataAddr, stripExecMem_canRead, stripExecMem_readMemElem,
      goGatherVI_stripExec bad s is64 msz signed es pgVal znVal immOff k]

@[local simp] private theorem goScatterSV_stripExec (bad : BitVec 64 → Bool) (s : State)
    (msz : SveElemSize) (offSigned offIs64 : Bool) (es : SveElemSize)
    (pgVal : BitVec 256) (base : BitVec 64) (zmVal ztVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (curMem : Memory),
      Sve.execMemOrCtrl?.goScatterSV (stripExecState bad s) msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e
          (stripExecMem bad curMem) =
        (Sve.execMemOrCtrl?.goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e
          curMem).map (stripExecMem bad)
  | 0, _, _ => rfl
  | k + 1, e, curMem => by
    unfold Sve.execMemOrCtrl?.goScatterSV; dsimp only
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte, stripExecState_untagDataAddr, stripExecMem_canWrite, stripExecMem_writeMemElem]
      generalize s.untagDataAddr (base + (if offIs64 = true then Sve.getZLane64 zmVal e es.bits
        else if offSigned = true then BitVec.signExtend 64 (BitVec.truncate 32 (Sve.getZLane64 zmVal e es.bits))
        else BitVec.zeroExtend 64 (BitVec.truncate 32 (Sve.getZLane64 zmVal e es.bits))) <<< scale) = addr
      split
      · rfl
      · exact goScatterSV_stripExec bad s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) _
    · simp only [hact, Bool.false_eq_true, ↓reduceIte]
      exact goScatterSV_stripExec bad s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) curMem

@[local simp] private theorem goScatterVI_stripExec (bad : BitVec 64 → Bool) (s : State)
    (is64 : Bool) (msz es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (curMem : Memory),
      Sve.execMemOrCtrl?.goScatterVI (stripExecState bad s) is64 msz es pgVal znVal ztVal immOff rem e (stripExecMem bad curMem) =
        (Sve.execMemOrCtrl?.goScatterVI s is64 msz es pgVal znVal ztVal immOff rem e curMem).map
          (stripExecMem bad)
  | 0, _, _ => rfl
  | k + 1, e, curMem => by
    unfold Sve.execMemOrCtrl?.goScatterVI; dsimp only
    by_cases hact : Sve.activePredElem pgVal e es.bytes = true
    · simp only [hact, ↓reduceIte, stripExecState_untagDataAddr, stripExecMem_canWrite, stripExecMem_writeMemElem]
      generalize s.untagDataAddr ((if is64 = true then Sve.getZLane64 znVal e 64
        else BitVec.zeroExtend 64 (BitVec.truncate 32 (Sve.getZLane64 znVal e 32))) + immOff) = addr
      split
      · rfl
      · exact goScatterVI_stripExec bad s is64 msz es pgVal znVal ztVal immOff k (e + 1) _
    · simp only [hact, Bool.false_eq_true, ↓reduceIte]
      exact goScatterVI_stripExec bad s is64 msz es pgVal znVal ztVal immOff k (e + 1) curMem

private theorem execSveInst_stripExec (bad : BitVec 64 → Bool) (op : SveInstr) (s : State) :
    execSveInst op (stripExecState bad s) = stripExecState bad (execSveInst op s) := by
  have hmc : Sve.execMemOrCtrl? op (stripExecState bad s) =
      (Sve.execMemOrCtrl? op s).map (stripExecState bad) := by
    cases op
    case ld1Imm kind _ _ _ _ _ _ _ | ld1Reg kind _ _ _ _ _ _ _ =>
      cases kind <;> (
        dsimp only [Sve.execMemOrCtrl?]
        simp only [stripExecState_spAligned, stripExecState_readReg64, stripExecState_sve,
          execLd1_stripExec, stripExecState_setStatus]
        repeat (first | rfl | split))
    case st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [stripExecState_spAligned, stripExecState_readReg64, stripExecState_sve,
        stripExecState_readPReg, stripExecState_readZReg, stripExecState_mem,
        goScatterSV_stripExec, stripExecState_setStatus]
      split
      · rfl
      · cases Sve.execMemOrCtrl?.goScatterSV s _ _ _ _ _ _ _ _ _ _ 0 s.mem <;> rfl
    case st1ScatterVecImm _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [stripExecState_sve, stripExecState_readPReg, stripExecState_readZReg,
        stripExecState_mem, goScatterVI_stripExec]
      cases Sve.execMemOrCtrl?.goScatterVI s _ _ _ _ _ _ _ _ 0 s.mem <;> rfl
    all_goals
      dsimp only [Sve.execMemOrCtrl?]
      try simp only [stripExecState_spAligned, stripExecState_readReg64, stripExecState_sve,
        stripExecState_mem, stripExecState_untagDataAddr, stripExecMem_canRead, stripExecMem_canWrite,
        stripExecMem_readMemElem, stripExecMem_readMemZ, stripExecMem_writeMemZ,
        stripExecMem_readMemP, stripExecMem_writeMemP, stripExecState_readZReg,
        stripExecState_readPReg, stripExecState_readFfr, stripExecState_writeReg64,
        stripExecState_writeZReg, stripExecState_writePReg, stripExecState_writeFfr,
        stripExecState_storeMem, stripExecState_setPState, stripExecState_setStatus,
        stripExecState_advancePC, execSt1_stripExec, execLd1rq_stripExec,
        execLdN_stripExec, execStN_stripExec, goGatherSV_stripExec, goGatherVI_stripExec]
      repeat (first | rfl | split)
  have har : Sve.execArith? op (stripExecState bad s) =
      (Sve.execArith? op s).map (stripExecState bad) := by
    cases op <;> (
      dsimp only [Sve.execArith?]
      try simp only [stripExecState_sve, stripExecState_readReg64, stripExecState_readVReg64,
        stripExecState_readZReg, stripExecState_readPReg, stripExecState_writeReg64,
        stripExecState_writeVReg64, stripExecState_writeZReg, stripExecState_writePReg,
        stripExecState_setPState, stripExecState_advancePC]
      repeat (first | rfl | split))
  have hfp : Sve.execFp? op (stripExecState bad s) =
      (Sve.execFp? op s).map (stripExecState bad) := by
    unfold Sve.execFp?
    simp only [stripExecState_fpcr]
    by_cases hfpcr : (Sve.isFpControlOp op && s.fpcr != 0#32) = true
    · simp only [hfpcr, ↓reduceIte, stripExecState_setStatus, Option.map_some]
    · simp only [hfpcr, Bool.false_eq_true, ↓reduceIte]
      cases op <;> (
        try simp only [stripExecState_sve, stripExecState_readZReg, stripExecState_readPReg,
          stripExecState_writeZReg, stripExecState_writePReg, stripExecState_orFpsr,
          stripExecState_setStatus, stripExecState_advancePC]
        repeat (first | rfl | split))
  unfold execSveInst; simp only [stripExecState_cpu, stripExecState_setStatus]
  by_cases h1 : (!s.cpu.sve) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (op.isSve2 && !s.cpu.sve2) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      rw [hmc, har, hfp]
      cases Sve.execMemOrCtrl? op s with
      | some _ => rfl
      | none =>
        cases Sve.execArith? op s with
        | some _ => rfl
        | none =>
          cases Sve.execFp? op s <;> rfl

set_option maxHeartbeats 600000 in
/-- Every pure AArch64 instruction commutes unconditionally with `stripExecState bad`. -/
theorem execInstPure_stripExec (bad : BitVec 64 → Bool) (inst : Instr) (s : State) :
    execInstPure inst (stripExecState bad s) = stripExecState bad (execInstPure inst s) := by
  cases inst with
  | sve op => exact execSveInst_stripExec bad op s
  | moveWide _ op _ _ _ => dsimp only [execInstPure, execMoveWide]; cases op <;> rfl
  | addSubImm _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _ | addSubShift _ _ _ _ _ _ _
  | addSubCarry _ _ _ _ _ | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _ =>
    dsimp only [execInstPure, execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry, execCondCompare]
    simp only [stripExecState_readReg, stripExecState_readReg64,
      stripExecState_pstate, ↓ite_eq_canonIte]
    cases (evalAddSub _ _ _ _ _).2 <;> strip_inst_simp
  | logicalImm _ _ _ _ _ | logicalShift _ _ _ _ _ _ _ =>
    dsimp only [execInstPure, execLogicalImm, execLogicalShift]
    simp only [stripExecState_readReg, stripExecState_pstate]
    cases (evalLogical _ _ _ _ _).2 <;> strip_inst_simp
  | ldr _ _ _ _ addr | str _ _ addr | ldp _ _ _ _ addr | stp _ _ _ addr
  | ldrSimd _ _ addr | strSimd _ _ addr | ldpSimd _ _ _ addr | stpSimd _ _ _ addr =>
    dsimp only [execInstPure, execLdr, execStr, execLdp, execStp]
    simp only [stripExecState_evalAddrMode]
    rcases (evalAddrMode s addr).snd with _ | ⟨_, _⟩ <;> strip_inst_simp
  | ldnp _ _ _ _ _ | stnp _ _ _ _ _ =>
    dsimp only [execInstPure, execLdp, execStp, evalAddrMode]; strip_inst_simp
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [execInstPure]
    by_cases h0 : (opcode == 0b00011#5) = true
    · simp only [h0, ↓reduceIte]
      have hsize : size = 0#2 ∨ size = 1#2 ∨ size = 2#2 ∨ size = 3#2 := by revert size; decide
      cases u with
      | false => rcases hsize with rfl | rfl | rfl | rfl <;> (dsimp; simp only [↓ite_eq_canonIte])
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
  | stxr _ _ _ _ _ | stxp _ _ _ _ _ _ =>
    dsimp only [execInstPure]
    simp only [stripExecState_exclMon]
    cases s.exclMon <;> strip_inst_simp
  | simdElem _ =>
    dsimp only [execInstPure]
    simp only [stripExecState_cpu, stripExecState_fpcr, stripExecState_readVReg128,
      stripExecState_setStatus, stripExecState_applySimdSatResult,
      ↓ite_eq_canonIte, stripExecState_canonIte]
    split <;> rfl
  | _ =>
    dsimp only [execInstPure, execLdrLit,
      execBitfield, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    strip_inst_simp

/-! ### `Perm` & Non-Writable Cell Preservation across `execInstPure` -/

private def MemSafe (m m' : Memory) (a : BitVec 64) : Prop :=
  m'.perm a = m.perm a ∧ ((m.perm a).w = false → m'.cells a = m.cells a)

private theorem MemSafe.of_eq {m m' : Memory} {a : BitVec 64} (h : m' = m) : MemSafe m m' a :=
  ⟨by rw [h], fun _ => by rw [h]⟩

private theorem MemSafe.trans {m1 m2 m3 : Memory} {a : BitVec 64}
    (h1 : MemSafe m1 m2 a) (h2 : MemSafe m2 m3 a) : MemSafe m1 m3 a :=
  ⟨h2.1.trans h1.1, fun hnw => (h2.2 (by rw [h1.1]; exact hnw)).trans (h1.2 hnw)⟩

private theorem perm_write8_eq (m : Memory) (addr : BitVec 64) (val : BitVec 8) (a : BitVec 64) :
    (m.write8 addr val).perm a = m.perm a := by
  unfold Mem.write8 Mem.perm
  by_cases h : a = addr
  · subst h; simp only [↓reduceIte]
    cases m.cells a with | none => rfl | some kv => rcases kv with ⟨pv, _⟩; cases pv <;> rfl
  · simp [h]

private theorem perm_writeSized_eq (m : Memory) (sz : MemWidth) (addr : BitVec 64) (v : BitVec 64) (a : BitVec 64) :
    (m.writeSized sz addr v).perm a = m.perm a := by
  cases sz <;> simp [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64, perm_write8_eq]

private theorem perm_writeSimdSized_eq (m : Memory) (sz : SimdMemSize) (addr : BitVec 64) (v : BitVec 128) (a : BitVec 64) :
    (m.writeSimdSized sz addr v).perm a = m.perm a := by
  cases sz <;> simp [Mem.writeSimdSized, Mem.write16, Mem.write32, Mem.write64, Mem.write128, perm_write8_eq]

private theorem perm_writeBytes_eq :
    ∀ (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64),
      (m.writeBytes base bs).perm a = m.perm a
  | _, _, [], _ => rfl
  | _, base, _ :: rest, a => by simp only [Mem.writeBytes, perm_writeBytes_eq _ (base + 1#64) rest a, perm_write8_eq]

private theorem allPerm_pointwise {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} :
    ∀ {n : Nat}, m.allPerm p addr n = true →
      ∀ i, i < n → p (m.perm (addr + BitVec.ofNat 64 i)) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, h, 0, _ => by simp only [Mem.allPerm, Bool.and_eq_true] at h; simpa using h.1
  | n + 1, h, i + 1, hi => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    have ih := allPerm_pointwise h.2 i (Nat.lt_of_succ_lt_succ hi)
    rwa [show (addr + 1#64) + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) by bv_omega] at ih

private theorem canWrite_perm_w {m : Memory} {addr : BitVec 64} {n i : Nat}
    (hw : m.canWrite addr n = true) (hi : i < n) :
    (m.perm (addr + BitVec.ofNat 64 i)).w = true :=
  (Bool.and_eq_true _ _ |>.mp (allPerm_pointwise hw i hi)).1

private theorem canWrite_sub {m : Memory} {addr : BitVec 64} {n off k : Nat}
    (hw : m.canWrite addr n = true) (hle : off + k ≤ n) :
    m.canWrite (addr + BitVec.ofNat 64 off) k = true := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canWrite at hw ⊢; unfold Mem.allPerm
    rw [show (addr + BitVec.ofNat 64 off) + 1#64 = addr + BitVec.ofNat 64 (off + 1) by bv_omega,
      Bool.and_eq_true]
    exact ⟨allPerm_pointwise hw off (by omega), ih (off := off + 1) (by omega)⟩

private theorem canWrite_of_perm_eq {m m' : Memory} (hp : ∀ a, m'.perm a = m.perm a) :
    ∀ (b : BitVec 64) (n : Nat), m'.canWrite b n = m.canWrite b n
  | _, 0 => rfl
  | b, n + 1 => by
    unfold Mem.canWrite Mem.allPerm
    rw [hp b]
    exact congrArg _ (canWrite_of_perm_eq hp (b + 1#64) n)

private theorem memSafe_write8 {m : Memory} {addr a : BitVec 64} {val : BitVec 8}
    (hw : (m.perm addr).w = true) : MemSafe m (m.write8 addr val) a := by
  refine ⟨perm_write8_eq m addr val a, fun hnw => ?_⟩
  have hne : a ≠ addr := by rintro rfl; rw [hw] at hnw; cases hnw
  unfold Mem.write8; simp [hne]

private theorem memSafe_write16 {m : Memory} {addr a : BitVec 64} {val : BitVec 16}
    (hw : m.canWrite addr 2 = true) : MemSafe m (m.write16 addr val) a :=
  (memSafe_write8 (by simpa using canWrite_perm_w hw (i := 0) (by decide))).trans
    (memSafe_write8 (by rw [perm_write8_eq]; exact canWrite_perm_w hw (i := 1) (by decide)))

private theorem memSafe_write32 {m : Memory} {addr a : BitVec 64} {val : BitVec 32}
    (hw : m.canWrite addr 4 = true) : MemSafe m (m.write32 addr val) a := by
  have hi : ∀ i < 4, (m.perm (addr + BitVec.ofNat 64 i)).w = true := fun i h => canWrite_perm_w hw h
  exact ((memSafe_write8 (by simpa using hi 0 (by decide))).trans
    (memSafe_write8 (by simp only [perm_write8_eq]; exact hi 1 (by decide)))).trans
    ((memSafe_write8 (by simp only [perm_write8_eq]; exact hi 2 (by decide))).trans
    (memSafe_write8 (by simp only [perm_write8_eq]; exact hi 3 (by decide))))

private theorem memSafe_write64 {m : Memory} {addr a : BitVec 64} {val : BitVec 64}
    (hw : m.canWrite addr 8 = true) : MemSafe m (m.write64 addr val) a := by
  have hi : ∀ i < 8, (m.perm (addr + BitVec.ofNat 64 i)).w = true := fun i h => canWrite_perm_w hw h
  have step : ∀ k (hk : k < 8) m' v, (∀ x, m'.perm x = m.perm x) →
      MemSafe m' (m'.write8 (addr + BitVec.ofNat 64 k) v) a := fun k hk m' v hp =>
    memSafe_write8 (by rw [hp]; exact hi k hk)
  unfold Mem.write64
  refine (((memSafe_write8 (by simpa using hi 0 (by decide))).trans
    (step 1 (by decide) _ _ (fun _ => perm_write8_eq _ _ _ _))).trans
    ((step 2 (by decide) _ _ (fun _ => by simp only [perm_write8_eq])).trans
    (step 3 (by decide) _ _ (fun _ => by simp only [perm_write8_eq])))).trans
    (((step 4 (by decide) _ _ (fun _ => by simp only [perm_write8_eq])).trans
    (step 5 (by decide) _ _ (fun _ => by simp only [perm_write8_eq]))).trans
    ((step 6 (by decide) _ _ (fun _ => by simp only [perm_write8_eq])).trans
    (step 7 (by decide) _ _ (fun _ => by simp only [perm_write8_eq]))))

private theorem memSafe_writeSized {m : Memory} {sz : MemWidth} {addr a : BitVec 64} {val : BitVec 64}
    (hw : m.canWrite addr sz.bytes = true) : MemSafe m (m.writeSized sz addr val) a := by
  cases sz with
  | B8 => exact memSafe_write8 (by simpa using canWrite_perm_w hw (i := 0) (by decide))
  | H16 => exact memSafe_write16 hw
  | W32 => exact memSafe_write32 hw
  | X64 => exact memSafe_write64 hw

private theorem memSafe_writeSimdSized {m : Memory} {sz : SimdMemSize} {addr a : BitVec 64} {val : BitVec 128}
    (hw : m.canWrite addr sz.bytes = true) : MemSafe m (m.writeSimdSized sz addr val) a := by
  cases sz with
  | B8 => exact memSafe_write8 (by simpa using canWrite_perm_w hw (i := 0) (by decide))
  | H16 => exact memSafe_write16 hw
  | S32 => exact memSafe_write32 hw
  | D64 => exact memSafe_write64 hw
  | Q128 =>
    have hw0 : m.canWrite addr 8 = true := by simpa using canWrite_sub hw (off := 0) (k := 8) (by decide)
    have hw8 : (m.write64 addr (val.extractLsb' 0 64)).canWrite (addr + 8#64) 8 = true := by
      rw [canWrite_of_perm_eq (m := m) (fun x => by simp only [Mem.write64, perm_write8_eq])]
      exact canWrite_sub hw (off := 8) (k := 8) (by decide)
    exact (memSafe_write64 hw0).trans (memSafe_write64 hw8)

private theorem memSafe_simdStoreRegs (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea a : BitVec 64) (m : Memory),
      m.canWrite ea (k * sz.bytes) = true → MemSafe m (simdStoreRegs sz rd k vt ea m) a
  | 0, _, _, _, _, _ => MemSafe.of_eq rfl
  | k + 1, vt, ea, a, m, hw => by
    unfold simdStoreRegs
    have hmul : sz.bytes + k * sz.bytes = (k + 1) * sz.bytes := by rw [Nat.succ_mul, Nat.add_comm]
    have hw0 : m.canWrite ea sz.bytes = true := by simpa using canWrite_sub hw (off := 0) (k := sz.bytes) (by omega)
    have hwk : (m.writeSimdSized sz ea (rd vt)).canWrite (ea + BitVec.ofNat 64 sz.bytes) (k * sz.bytes) = true := by
      rw [canWrite_of_perm_eq (perm_writeSimdSized_eq m sz ea _)]
      exact canWrite_sub hw (off := sz.bytes) (k := k * sz.bytes) (by omega)
    exact (memSafe_writeSimdSized hw0).trans (memSafe_simdStoreRegs sz rd k _ _ a _ hwk)

@[local simp] private theorem simdLoadRegs_mem_eq (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State), (simdLoadRegs sz m k vt ea s).mem = s.mem
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by simp only [simdLoadRegs, simdLoadRegs_mem_eq sz m k]; rfl

private theorem simdCanWriteElems_of_perm_eq {s : State} {m' : Memory} (hp : ∀ x, m'.perm x = s.mem.perm x)
    (elemBytes : Nat) :
    ∀ (k : Nat) (rawEa : BitVec 64),
      simdCanWriteElems s rawEa elemBytes k = true →
      simdCanWriteElems (s.setMem m') rawEa elemBytes k = true
  | 0, _, _ => rfl
  | k + 1, rawEa, hw => by
    simp only [simdCanWriteElems, Bool.and_eq_true] at hw ⊢
    refine ⟨?_, simdCanWriteElems_of_perm_eq hp elemBytes k _ hw.2⟩
    simpa [CpuState.setMem, CpuState.untagDataAddr, canWrite_of_perm_eq hp] using hw.1

private theorem memSafe_simdStoreRegsUntag (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (rawEa a : BitVec 64) (s : State),
      simdCanWriteElems s rawEa sz.bytes k = true →
      MemSafe s.mem (simdStoreRegsUntag s.untagDataAddr sz rd k vt rawEa s.mem) a
  | 0, _, _, _, _, _ => MemSafe.of_eq rfl
  | k + 1, vt, rawEa, a, s, hw => by
    unfold simdStoreRegsUntag
    simp only [simdCanWriteElems, Bool.and_eq_true] at hw
    have hp : ∀ x, (s.mem.writeSimdSized sz (s.untagDataAddr rawEa) (rd vt)).perm x = s.mem.perm x :=
      perm_writeSimdSized_eq s.mem sz (s.untagDataAddr rawEa) (rd vt)
    have hwk := simdCanWriteElems_of_perm_eq hp sz.bytes k (rawEa + BitVec.ofNat 64 sz.bytes) hw.2
    have hrest := memSafe_simdStoreRegsUntag sz rd k (vt + 1#5) (rawEa + BitVec.ofNat 64 sz.bytes) a
      (s.setMem (s.mem.writeSimdSized sz (s.untagDataAddr rawEa) (rd vt))) hwk
    exact (memSafe_writeSimdSized hw.1).trans hrest

@[local simp] private theorem simdLoadRegsUntag_mem_eq (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (rawEa : BitVec 64) (s : State), (simdLoadRegsUntag untag sz m k vt rawEa s).mem = s.mem
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by simp only [simdLoadRegsUntag, simdLoadRegsUntag_mem_eq untag sz m k]; rfl

@[local simp] private theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := rfl
@[local simp] private theorem writeReg32_mem (s : State) (r : Reg) (v : BitVec 32) : (s.writeReg32 r v).mem = s.mem := rfl
@[local simp] private theorem writeReg_mem (s : State) (w : Width) (r : Reg) (v : BitVec 64) : (s.writeReg w r v).mem = s.mem := rfl
@[local simp] private theorem writeVReg128_mem (s : State) (r : BitVec 5) (v : BitVec 128) : (s.writeVReg128 r v).mem = s.mem := rfl
@[local simp] private theorem writeVReg64_mem (s : State) (r : BitVec 5) (v : BitVec 64) : (s.writeVReg64 r v).mem = s.mem := rfl
@[local simp] private theorem writeVReg32_mem (s : State) (r : BitVec 5) (v : BitVec 32) : (s.writeVReg32 r v).mem = s.mem := rfl
@[local simp] private theorem writeVReg16_mem (s : State) (r : BitVec 5) (v : BitVec 16) : (s.writeVReg16 r v).mem = s.mem := rfl
@[local simp] private theorem advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl
@[local simp] private theorem setPC_mem (s : State) (p : BitVec 64) : (s.setPC p).mem = s.mem := rfl
@[local simp] private theorem setPState_mem (s : State) (p : PState) : (s.setPState p).mem = s.mem := rfl
@[local simp] private theorem setFpsr_mem (s : State) (f : BitVec 32) : (s.setFpsr f).mem = s.mem := rfl
@[local simp] private theorem orFpsr_mem (s : State) (f : BitVec 32) : (s.orFpsr f).mem = s.mem := rfl
@[local simp] private theorem setFpcr_mem (s : State) (f : BitVec 32) : (s.setFpcr f).mem = s.mem := rfl
@[local simp] private theorem setDit_mem (s : State) (d : Bool) : (s.setDit d).mem = s.mem := rfl
@[local simp] private theorem setStatus_mem (s : State) (st : ExecStatus) : (s.setStatus st).mem = s.mem := rfl
@[local simp] private theorem setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[local simp] private theorem storeMem_mem (s : State) (m : Memory) : (s.storeMem m).mem = m := rfl
@[local simp] private theorem setExclMon_mem (s : State) (mon : Option ExclMonitor) : (s.setExclMon mon).mem = s.mem := rfl
@[local simp] private theorem clearExclMon_mem (s : State) : s.clearExclMon.mem = s.mem := rfl
@[local simp] private theorem applySimdResult_mem (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) : (applySimdResult s rd r).mem = s.mem := by cases r <;> rfl
@[local simp] private theorem applySimdSatResult_mem (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32)) : (applySimdSatResult s rd r f).mem = s.mem := by cases r <;> cases f <;> rfl
@[local simp] private theorem ite_mem (c : Prop) {inst : Decidable c} (a b : State) :
    (@ite State c inst a b).mem = @ite Memory c inst a.mem b.mem := by cases inst <;> rfl

private theorem eq_true_of_not_bang {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem memSafe_writeSized2 {m : Memory} {sz : MemWidth} {a1 a2 a : BitVec 64} {v1 v2 : BitVec 64}
    (hw1 : m.canWrite a1 sz.bytes = true) (hw2 : m.canWrite a2 sz.bytes = true) :
    MemSafe m ((m.writeSized sz a1 v1).writeSized sz a2 v2) a :=
  (memSafe_writeSized hw1).trans (memSafe_writeSized (by rw [canWrite_of_perm_eq (perm_writeSized_eq m sz a1 v1)]; exact hw2))

private theorem memSafe_writeSimdSized2 {m : Memory} {sz : SimdMemSize} {a1 a2 a : BitVec 64} {v1 v2 : BitVec 128}
    (hw1 : m.canWrite a1 sz.bytes = true) (hw2 : m.canWrite a2 sz.bytes = true) :
    MemSafe m ((m.writeSimdSized sz a1 v1).writeSimdSized sz a2 v2) a :=
  (memSafe_writeSimdSized hw1).trans (memSafe_writeSimdSized (by rw [canWrite_of_perm_eq (perm_writeSimdSized_eq m sz a1 v1)]; exact hw2))

private theorem execStp_memSafe (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) (s : State) (a : BitVec 64) :
    MemSafe s.mem (execStp w rt1 rt2 addr s).mem a := by
  unfold execStp; dsimp only
  split
  · exact MemSafe.of_eq rfl
  · cases w <;> (
      dsimp only; split
      · exact MemSafe.of_eq rfl
      · rename_i hw; have hw' := Bool.and_eq_true _ _ |>.mp (eq_true_of_not_bang hw)
        rcases (evalAddrMode s addr).snd with _ | ⟨_, _⟩ <;>
          (simp only [advancePC_mem, writeReg64_mem, storeMem_mem]; exact memSafe_writeSized2 hw'.1 hw'.2))

private theorem simdLdStSingle_memSafe (isLoad q postIdx : Bool) (selem : Nat) (rm : VReg)
    (scale : BitVec 2) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : BitVec 5) (s : State) (a : BitVec 64) :
    MemSafe s.mem (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s).mem a := by
  dsimp only [execInstPure]
  split
  · exact MemSafe.of_eq rfl
  · split
    · exact MemSafe.of_eq rfl
    · cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · exact MemSafe.of_eq rfl
        · rename_i hval _ hw
          have hw' := eq_true_of_not_bang hw
          have hselem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
            have h1 := Bool.eq_false_iff.mpr hval
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at h1
            rcases h1.2 with (h | h) | h <;> simp [h]
          let msz := simdLdStSingleWidth scale size
          have hstep : ∀ {m' : Memory} {addr : BitVec 64} {v : BitVec 64},
              (∀ x, m'.perm x = s.mem.perm x) → s.mem.canWrite addr msz.bytes = true →
              MemSafe m' (m'.writeSized msz addr v) a := fun hp hcw =>
            memSafe_writeSized (by rw [canWrite_of_perm_eq hp]; exact hcw)
          simp only [ite_mem, advancePC_mem, writeReg64_mem, storeMem_mem, ite_self]
          rcases hselem with rfl | rfl | rfl
          · simp only [simdCanWriteElems, Bool.and_eq_true] at hw'
            simp only [show ¬(2 ≥ 3) by decide, show ¬(2 ≥ 4) by decide, ↓reduceIte]
            exact memSafe_writeSized2 hw'.1 hw'.2.1
          · simp only [simdCanWriteElems, Bool.and_eq_true] at hw'
            simp only [show (3 ≥ 3) by decide, show ¬(3 ≥ 4) by decide, ↓reduceIte]
            exact (memSafe_writeSized2 hw'.1 hw'.2.1).trans
              (hstep (fun _ => by simp only [perm_writeSized_eq]) hw'.2.2.1)
          · simp only [simdCanWriteElems, Bool.and_eq_true] at hw'
            simp only [show (4 ≥ 3) by decide, show (4 ≥ 4) by decide, ↓reduceIte]
            exact ((memSafe_writeSized2 hw'.1 hw'.2.1).trans
              (hstep (fun _ => by simp only [perm_writeSized_eq]) hw'.2.2.1)).trans
              (hstep (fun _ => by simp only [perm_writeSized_eq]) hw'.2.2.2.1)
      · exact MemSafe.of_eq (by simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem, writeReg64_mem, writeVReg128_mem, ite_self])

private theorem memSafe_writeMemElem {m : Memory} {msz : SveElemSize} {addr a : BitVec 64} {val : BitVec 64}
    (hw : m.canWrite addr msz.bytes = true) : MemSafe m (Sve.writeMemElem m msz addr val) a := by
  cases msz with
  | B8  => exact memSafe_write8 (by simpa using canWrite_perm_w hw (i := 0) (by decide))
  | H16 => exact memSafe_write16 hw
  | S32 => exact memSafe_write32 hw
  | D64 => exact memSafe_write64 hw

private theorem memSafe_writeMemZ_go (zVal : BitVec 2048) (a : BitVec 64) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      curMem.canWrite curAddr rem = true →
      MemSafe curMem (Sve.writeMemZ.go zVal rem i curAddr curMem) a
  | 0, _, _, _, _ => MemSafe.of_eq rfl
  | k + 1, i, curAddr, curMem, hw => by
    unfold Sve.writeMemZ.go
    have hw0 : (curMem.perm curAddr).w = true := by simpa using canWrite_perm_w hw (i := 0) (by omega)
    have hwk : (curMem.write8 curAddr (zVal.extractLsb' (i * 8) 8)).canWrite (curAddr + 1#64) k = true := by
      rw [canWrite_of_perm_eq (perm_write8_eq curMem curAddr _)]
      exact canWrite_sub hw (off := 1) (k := k) (by omega)
    exact (memSafe_write8 hw0).trans (memSafe_writeMemZ_go zVal a k (i + 1) (curAddr + 1#64) _ hwk)

private theorem memSafe_writeMemP_go (pVal : BitVec 256) (a : BitVec 64) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      curMem.canWrite curAddr rem = true →
      MemSafe curMem (Sve.writeMemP.go pVal rem i curAddr curMem) a
  | 0, _, _, _, _ => MemSafe.of_eq rfl
  | k + 1, i, curAddr, curMem, hw => by
    unfold Sve.writeMemP.go
    have hw0 : (curMem.perm curAddr).w = true := by simpa using canWrite_perm_w hw (i := 0) (by omega)
    have hwk : (curMem.write8 curAddr (pVal.extractLsb' (i * 8) 8)).canWrite (curAddr + 1#64) k = true := by
      rw [canWrite_of_perm_eq (perm_write8_eq curMem curAddr _)]
      exact canWrite_sub hw (off := 1) (k := k) (by omega)
    exact (memSafe_write8 hw0).trans (memSafe_writeMemP_go pVal a k (i + 1) (curAddr + 1#64) _ hwk)

private theorem memSafe_execSt1_go (es msz : SveElemSize) (s : State) (pgVal : BitVec 256)
    (srcVal : BitVec 2048) (step a : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (curMem m' : Memory),
      Sve.execSt1.go es msz s pgVal srcVal step rem e curAddr curMem = some m' →
      MemSafe curMem m' a
  | 0, _, _, _, _, h => by cases h; exact MemSafe.of_eq rfl
  | k + 1, e, curAddr, curMem, m', h => by
    unfold Sve.execSt1.go at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i hcw
        exact (memSafe_writeMemElem (eq_true_of_not_bang hcw)).trans
          (memSafe_execSt1_go es msz s pgVal srcVal step a k _ _ _ _ h)
    · exact memSafe_execSt1_go es msz s pgVal srcVal step a k _ _ _ _ h

private theorem memSafe_execStN_goReg (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step a : BitVec 64) :
    ∀ (remR r e : Nat) (curAddr : BitVec 64) (curMem m' : Memory) (nextAddr : BitVec 64),
      Sve.execStN.goReg es zt s pgVal step remR r e curAddr curMem = some (m', nextAddr) →
      MemSafe curMem m' a
  | 0, _, _, _, _, _, _, h => by cases h; exact MemSafe.of_eq rfl
  | k + 1, r, e, curAddr, curMem, m', nextAddr, h => by
    unfold Sve.execStN.goReg at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i hcw
        exact (memSafe_writeMemElem (eq_true_of_not_bang hcw)).trans
          (memSafe_execStN_goReg es zt s pgVal step a k _ _ _ _ _ _ h)
    · exact memSafe_execStN_goReg es zt s pgVal step a k _ _ _ _ _ _ h

private theorem memSafe_execStN_goLane (nreg : Nat) (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step a : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (curMem m' : Memory),
      Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr curMem = some m' →
      MemSafe curMem m' a
  | 0, _, _, _, _, h => by cases h; exact MemSafe.of_eq rfl
  | k + 1, e, curAddr, curMem, m', h => by
    unfold Sve.execStN.goLane at h
    cases hg : Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr curMem with
    | none => rw [hg] at h; cases h
    | some p =>
      rw [hg] at h
      exact (memSafe_execStN_goReg es zt s pgVal step a nreg 0 e curAddr curMem p.1 p.2 hg).trans
        (memSafe_execStN_goLane nreg es zt s pgVal step a k _ _ _ _ h)

private theorem memSafe_goScatterSV (s : State) (msz : SveElemSize) (offSigned offIs64 : Bool)
    (es : SveElemSize) (pgVal : BitVec 256) (base : BitVec 64) (zmVal ztVal : BitVec 2048)
    (scale : Nat) (a : BitVec 64) :
    ∀ (rem e : Nat) (curMem m' : Memory),
      Sve.execMemOrCtrl?.goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e curMem = .ok m' →
      MemSafe curMem m' a
  | 0, _, _, _, h => by cases h; exact MemSafe.of_eq rfl
  | k + 1, e, curMem, _, h => by
    unfold Sve.execMemOrCtrl?.goScatterSV at h; dsimp only at h
    split at h
    · generalize s.untagDataAddr (base + (if offIs64 = true then Sve.getZLane64 zmVal e es.bits
        else if offSigned = true then BitVec.signExtend 64 (BitVec.truncate 32 (Sve.getZLane64 zmVal e es.bits))
        else BitVec.zeroExtend 64 (BitVec.truncate 32 (Sve.getZLane64 zmVal e es.bits))) <<< scale) = addr at h
      split at h
      · cases h
      · rename_i hcw
        exact (memSafe_writeMemElem (eq_true_of_not_bang hcw)).trans
          (memSafe_goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale a k _ _ _ h)
    · exact memSafe_goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale a k _ _ _ h

private theorem memSafe_goScatterVI (s : State) (is64 : Bool) (msz es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff a : BitVec 64) :
    ∀ (rem e : Nat) (curMem m' : Memory),
      Sve.execMemOrCtrl?.goScatterVI s is64 msz es pgVal znVal ztVal immOff rem e curMem = .ok m' →
      MemSafe curMem m' a
  | 0, _, _, _, h => by cases h; exact MemSafe.of_eq rfl
  | k + 1, e, curMem, _, h => by
    unfold Sve.execMemOrCtrl?.goScatterVI at h; dsimp only at h
    split at h
    · generalize s.untagDataAddr ((if is64 = true then Sve.getZLane64 znVal e 64
        else BitVec.zeroExtend 64 (BitVec.truncate 32 (Sve.getZLane64 znVal e 32))) + immOff) = addr at h
      split at h
      · cases h
      · rename_i hcw
        exact (memSafe_writeMemElem (eq_true_of_not_bang hcw)).trans
          (memSafe_goScatterVI s is64 msz es pgVal znVal ztVal immOff a k _ _ _ h)
    · exact memSafe_goScatterVI s is64 msz es pgVal znVal ztVal immOff a k _ _ _ h

private theorem execLdN_goRegs_mem (zt : BitVec 5) (loadReg : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (st st' : State),
      Sve.execLdN.goRegs zt loadReg rem r st = some st' → st'.mem = st.mem
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, r, st, st', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadReg r with
    | none => simp [hl] at h
    | some _ => simp only [hl] at h; exact (execLdN_goRegs_mem zt loadReg k (r + 1) _ st' h).trans rfl

private theorem execSveInst_memSafe (op : SveInstr) (s : State) (a : BitVec 64) :
    MemSafe s.mem (execSveInst op s).mem a := by
  have hmc : ∀ s', Sve.execMemOrCtrl? op s = some s' → MemSafe s.mem s'.mem a := by
    intro s' h; cases op with
    | strZ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; repeat (split at h; · cases h; exact MemSafe.of_eq rfl)
      rename_i hcw; cases h; exact memSafe_writeMemZ_go _ a _ 0 _ s.mem (eq_true_of_not_bang hcw)
    | strP _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; repeat (split at h; · cases h; exact MemSafe.of_eq rfl)
      rename_i hcw; cases h; exact memSafe_writeMemP_go _ a _ 0 _ s.mem (eq_true_of_not_bang hcw)
    | st1Imm _ _ _ _ _ _ _ | st1Reg _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; exact MemSafe.of_eq rfl
      cases h; unfold Sve.execSt1; dsimp only
      cases hg : Sve.execSt1.go _ _ s _ _ _ _ 0 _ s.mem with
      | none => exact MemSafe.of_eq rfl
      | some m' => exact memSafe_execSt1_go _ _ s _ _ _ a _ 0 _ s.mem m' hg
    | stNImm _ _ _ _ _ _ | stNReg _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; exact MemSafe.of_eq rfl
      cases h; unfold Sve.execStN; dsimp only
      cases hg : Sve.execStN.goLane _ _ _ s _ _ _ 0 _ s.mem with
      | none => exact MemSafe.of_eq rfl
      | some m' => exact memSafe_execStN_goLane _ _ _ s _ _ a _ 0 _ s.mem m' hg
    | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; exact MemSafe.of_eq rfl
      cases hg : Sve.execMemOrCtrl?.goScatterSV s _ _ _ _ _ _ _ _ _ _ 0 s.mem with
      | error _ => rw [hg] at h; cases h; exact MemSafe.of_eq rfl
      | ok m' => rw [hg] at h; cases h; exact memSafe_goScatterSV s _ _ _ _ _ _ _ _ _ a _ 0 s.mem m' hg
    | st1ScatterVecImm _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      cases hg : Sve.execMemOrCtrl?.goScatterVI s _ _ _ _ _ _ _ _ 0 s.mem with
      | error _ => rw [hg] at h; cases h; exact MemSafe.of_eq rfl
      | ok m' => rw [hg] at h; cases h; exact memSafe_goScatterVI s _ _ _ _ _ _ _ a _ 0 s.mem m' hg
    | ld1Imm kind _ _ _ _ _ _ _ | ld1Reg kind _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      cases kind with
      | firstFault | nonFault => cases h; exact MemSafe.of_eq rfl
      | normal | nonTemporal =>
        dsimp only at h; split at h; · cases h; exact MemSafe.of_eq rfl
        cases h; refine MemSafe.of_eq ?_; unfold Sve.execLd1 Sve.execLd1Normal; dsimp only
        repeat (first | rfl | split)
    | ld1rqImm _ _ _ _ _ | ld1rqReg _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; exact MemSafe.of_eq rfl
      cases h; refine MemSafe.of_eq ?_; unfold Sve.execLd1rq; dsimp only; split <;> rfl
    | ldNImm _ _ _ _ _ _ | ldNReg _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; exact MemSafe.of_eq rfl
      cases h; refine MemSafe.of_eq ?_; unfold Sve.execLdN; dsimp only
      cases hg : Sve.execLdN.goRegs _ _ _ 0 s with
      | none => rfl | some st => exact execLdN_goRegs_mem _ _ _ 0 s st hg
    | _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; refine MemSafe.of_eq ?_
      repeat (first | (cases h <;> first | rfl | (split <;> rfl)) | split at h)
  have har : ∀ s', Sve.execArith? op s = some s' → s'.mem = s.mem := fun s' h => by
    cases op <;> (dsimp only [Sve.execArith?] at h; repeat (first | (cases h <;> first | rfl | (split <;> rfl)) | split at h))
  have hfp : ∀ s', Sve.execFp? op s = some s' → s'.mem = s.mem := fun s' h => by
    cases op <;> (dsimp only [Sve.execFp?] at h; repeat (first | (cases h <;> first | rfl | (split <;> rfl)) | split at h))
  unfold execSveInst
  split
  · exact MemSafe.of_eq rfl
  · split
    · exact MemSafe.of_eq rfl
    · cases h1 : Sve.execMemOrCtrl? op s with
      | some s' => exact hmc s' h1
      | none =>
        cases h2 : Sve.execArith? op s with
        | some s' => exact MemSafe.of_eq (har s' h2)
        | none =>
          cases h3 : Sve.execFp? op s with
          | some s' => exact MemSafe.of_eq (hfp s' h3)
          | none => exact MemSafe.of_eq rfl

local macro "memsafe_guard" : tactic =>
  `(tactic| repeat (split; · exact MemSafe.of_eq rfl))

private theorem execInstPure_mem_perm_and_not_w (inst : Instr) (s : State) (a : BitVec 64) :
    MemSafe s.mem (execInstPure inst s).mem a := by
  cases inst with
  | sve op => exact execSveInst_memSafe op s a
  | str sz rt addr =>
    dsimp only [execInstPure, execStr]; memsafe_guard; rename_i hw
    rcases (evalAddrMode s addr).snd with _ | ⟨_, _⟩ <;>
      (simp only [advancePC_mem, writeReg64_mem, storeMem_mem]; exact memSafe_writeSized (eq_true_of_not_bang hw))
  | stp w rt1 rt2 addr => exact execStp_memSafe w rt1 rt2 addr s a
  | stnp sz rn rt rt2 offset => exact execStp_memSafe (match sz with | .X64 => .W64 | _ => .W32) rt rt2 (.Offset rn offset) s a
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure]; memsafe_guard; cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]; memsafe_guard; rename_i hw
      exact memSafe_writeSized (eq_true_of_not_bang hw)
    · exact MemSafe.of_eq (by simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem, writeReg_mem, ite_self])
  | stxr sz _ rs rn rt =>
    dsimp only [execInstPure]
    split; · exact MemSafe.of_eq rfl
    split; · exact MemSafe.of_eq rfl
    split; · exact MemSafe.of_eq rfl
    rename_i hw
    cases s.exclMon with
    | none => exact MemSafe.of_eq rfl
    | some _ =>
      dsimp only; memsafe_guard
      exact memSafe_writeSized (eq_true_of_not_bang hw)
  | strSimd sz vt addr =>
    dsimp only [execInstPure]; memsafe_guard; rename_i hw
    rcases (evalAddrMode s addr).snd with _ | ⟨_, _⟩ <;>
      (simp only [advancePC_mem, writeReg64_mem, storeMem_mem]; exact memSafe_writeSimdSized (eq_true_of_not_bang hw))
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]; memsafe_guard; cases sz <;> (
      dsimp only; memsafe_guard; rename_i hw; have hw' := Bool.and_eq_true _ _ |>.mp (eq_true_of_not_bang hw)
      rcases (evalAddrMode s addr).snd with _ | ⟨_, _⟩ <;>
        (simp only [advancePC_mem, writeReg64_mem, storeMem_mem]; exact memSafe_writeSimdSized2 hw'.1 hw'.2))
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure]; memsafe_guard; split
    · memsafe_guard; rename_i hw; exact memSafe_write8 (by simpa using canWrite_perm_w (eq_true_of_not_bang hw) (i := 0) (by decide))
    · split
      · memsafe_guard; rename_i hw; exact memSafe_write16 (eq_true_of_not_bang hw)
      · split
        · memsafe_guard; rename_i hw; exact memSafe_write32 (eq_true_of_not_bang hw)
        · memsafe_guard; rename_i hw; exact memSafe_write64 (eq_true_of_not_bang hw)
  | stxp sz _ rs rn rt rt2 =>
    dsimp only [execInstPure]
    split; · exact MemSafe.of_eq rfl
    split; · exact MemSafe.of_eq rfl
    split; · exact MemSafe.of_eq rfl
    rename_i hw
    cases s.exclMon with
    | none => exact MemSafe.of_eq rfl
    | some _ =>
      dsimp only; memsafe_guard
      have hw' := eq_true_of_not_bang hw
      exact memSafe_writeSized2
        (by cases sz <;> simpa using canWrite_sub hw' (off := 0) (k := _) (by decide))
        (by cases sz <;> exact canWrite_sub hw' (off := _) (k := _) (by decide))
  | cas sz _ _ rs rn rt =>
    dsimp only [execInstPure]; memsafe_guard; rename_i hw
    have hw' := Bool.and_eq_true _ _ |>.mp (eq_true_of_not_bang hw)
    simp only [advancePC_mem, writeReg_mem, ite_mem, storeMem_mem, clearExclMon_mem]
    cases sz <;> (
      dsimp only; split
      · exact memSafe_writeSized hw'.2
      · exact MemSafe.of_eq rfl)
  | casp sz _ _ rs rs2 rn rt rt2 =>
    dsimp only [execInstPure]; memsafe_guard; rename_i hw
    have hw' := Bool.and_eq_true _ _ |>.mp (eq_true_of_not_bang hw)
    simp only [advancePC_mem, writeReg_mem, ite_mem, storeMem_mem, clearExclMon_mem]
    cases sz <;> (
      dsimp only; split
      · exact memSafe_writeSized2 (by simpa using canWrite_sub hw'.2 (off := 0) (k := _) (by decide))
          (canWrite_sub hw'.2 (off := _) (k := _) (by decide))
      · exact MemSafe.of_eq rfl)
  | atomicRmw op sz _ _ rs rn rt =>
    dsimp only [execInstPure]; memsafe_guard; rename_i hw
    exact memSafe_writeSized (Bool.and_eq_true _ _ |>.mp (eq_true_of_not_bang hw)).2
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure]; memsafe_guard; split
    · memsafe_guard; rename_i hw; exact memSafe_writeSized (eq_true_of_not_bang hw)
    · exact MemSafe.of_eq (by simp only [ite_mem, setStatus_mem, advancePC_mem, writeReg_mem, ite_self])
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure]; memsafe_guard; rename_i hw
    have hw' := Bool.and_eq_true _ _ |>.mp (eq_true_of_not_bang hw)
    exact memSafe_writeSimdSized2 hw'.1 hw'.2
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [execInstPure]; memsafe_guard; cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let msz : MemWidth :=
        if (opcode.extractLsb' 1 2 == 0#2) = true then .B8
        else if (opcode.extractLsb' 1 2 == 1#2) = true then .H16
        else if (size.extractLsb' 0 1 == 0#1) = true then .W32 else .X64
      by_cases hw : (!s.mem.canWrite (s.untagDataAddr (s.readReg64 rn)) msz.bytes) = true
      · simp only [msz, hw, ↓reduceIte]; exact MemSafe.of_eq rfl
      · simp only [msz, hw, Bool.false_eq_true, ↓reduceIte, ite_mem, advancePC_mem, writeReg64_mem, storeMem_mem, ite_self]
        exact memSafe_writeSized (eq_true_of_not_bang hw)
    · exact MemSafe.of_eq (by simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem, writeReg64_mem, writeVReg128_mem, ite_self])
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    exact simdLdStSingle_memSafe isLoad q postIdx selem rm scale sBit size rn vt s a
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure]; memsafe_guard; cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]; memsafe_guard; rename_i hw
      simp only [ite_mem, advancePC_mem, writeReg64_mem, storeMem_mem, ite_self]
      exact memSafe_simdStoreRegsUntag _ _ _ _ _ a _ (eq_true_of_not_bang hw)
    · exact MemSafe.of_eq (by simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem, writeReg64_mem, simdLoadRegsUntag_mem_eq, ite_self])
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure]; cases isLoad
    · by_cases h1 : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4)) = true
      · simp only [h1, ↓reduceIte]; exact MemSafe.of_eq rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]; memsafe_guard; rename_i hw
        simp only [ite_mem, advancePC_mem, writeReg64_mem, storeMem_mem, ite_self]
        exact memSafe_simdStoreRegsUntag _ _ _ _ _ a _ (eq_true_of_not_bang hw)
    · exact MemSafe.of_eq (by simp only [↓reduceIte, ite_mem, setStatus_mem, advancePC_mem, writeReg64_mem, writeVReg128_mem, ite_self])
  | dcZva rt =>
    dsimp only [execInstPure]; memsafe_guard; rename_i hw
    have hbytes : s.zvaGranule.bytes = s.zvaGranule.quads * SimdMemSize.Q128.bytes := by
      cases s.zvaGranule <;> rfl
    have hw'' : s.mem.canWrite (s.untagDataAddr (s.readReg64 rt) &&& s.zvaGranule.alignMask)
        (s.zvaGranule.quads * SimdMemSize.Q128.bytes) = true :=
      hbytes ▸ eq_true_of_not_bang hw
    simp only [advancePC_mem, storeMem_mem]; exact memSafe_simdStoreRegs .Q128 _ _ 0#5 _ a _ hw''
  | simdElem _ =>
    refine MemSafe.of_eq ?_; dsimp only [execInstPure]
    split
    · rfl
    · simp only [ite_mem, setStatus_mem, applySimdSatResult_mem, ite_self]
  | simdThreeSame q u size rm opcode rn rd =>
    refine MemSafe.of_eq ?_; dsimp only [execInstPure]
    by_cases h0 : (opcode == 0b00011#5) = true
    · simp only [h0, ↓reduceIte]
      have hsize : size = 0#2 ∨ size = 1#2 ∨ size = 2#2 ∨ size = 3#2 := by revert size; decide
      cases u with
      | false => rcases hsize with rfl | rfl | rfl | rfl <;> rfl
      | true =>
        rcases hsize with rfl | rfl | rfl | rfl <;> try rfl
        all_goals (dsimp; cases evalSimdThreeSameExt q true _ opcode (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm) <;>
          cases evalSimdThreeSameExtSatFlags q true _ opcode (s.readVReg128 rn) (s.readVReg128 rm) <;> rfl)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, ite_mem, advancePC_mem,
        writeVReg128_mem, applySimdSatResult_mem, ite_self]
  | addSubImm _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _ | addSubShift _ _ _ _ _ _ _
  | addSubCarry _ _ _ _ _ | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _ =>
    refine MemSafe.of_eq ?_
    dsimp only [execInstPure, execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry, execCondCompare]
    cases (evalAddSub _ _ _ _ _).2 <;> simp only [ite_mem, advancePC_mem, writeReg_mem, setPState_mem, ite_self]
  | logicalImm _ _ _ _ _ | logicalShift _ _ _ _ _ _ _ =>
    refine MemSafe.of_eq ?_
    dsimp only [execInstPure, execLogicalImm, execLogicalShift]
    cases (evalLogical _ _ _ _ _).2 <;> simp only [advancePC_mem, writeReg_mem, setPState_mem]
  | ldr _ _ _ _ addr | ldp _ _ _ _ addr | ldrSimd _ _ addr | ldpSimd _ _ _ addr =>
    refine MemSafe.of_eq ?_
    dsimp only [execInstPure, execLdr, execLdp]
    rcases (evalAddrMode s addr).snd with _ | ⟨_, _⟩ <;>
      simp only [ite_mem, advancePC_mem, writeReg64_mem, writeReg_mem, writeVReg128_mem, setStatus_mem, ite_self]
  | ldnp _ _ _ _ _ =>
    refine MemSafe.of_eq ?_
    dsimp only [execInstPure, execLdp, evalAddrMode]
    simp only [ite_mem, advancePC_mem, writeReg_mem, setStatus_mem, ite_self]
  | _ =>
    refine MemSafe.of_eq ?_
    dsimp only [execInstPure, execLdrLit,
      execMoveWide, execBitfield, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    simp only [ite_mem, writeReg64_mem, writeReg32_mem, writeReg_mem,
      writeVReg128_mem, writeVReg64_mem, writeVReg32_mem, writeVReg16_mem, advancePC_mem, setPC_mem, setPState_mem,
      setFpsr_mem, orFpsr_mem, setFpcr_mem, setDit_mem, setStatus_mem, setExclMon_mem, clearExclMon_mem,
      show ∀ s ea, (CpuState.dcCvauLine s ea).mem = s.mem from fun _ _ => rfl,
      show ∀ s ea, (CpuState.icIvauLine s ea).mem = s.mem from fun _ _ => rfl,
      show ∀ s, (CpuState.dsbIcache s).mem = s.mem from fun _ => rfl,
      show ∀ s, (CpuState.isbIcache s).mem = s.mem from fun _ => rfl,
      applySimdResult_mem, applySimdSatResult_mem, ite_self]

private theorem execInstCore_eq_det {inst : Instr} (hne : ∀ pn, inst ≠ .sve (.wrffr pn)) (s : State) :
    execInstCore inst s = .det (execInstPure inst s) := by
  cases inst with
  | sve op =>
    cases op with
    | wrffr pn => exact absurd rfl (hne pn)
    | _ => rfl
  | _ => rfl

private theorem execInstCore_memSafe (inst : Instr) {s s' : State}
    (h : (execInstCore inst s).Rel s') (a : BitVec 64) : MemSafe s.mem s'.mem a := by
  by_cases hw : ∃ pn, inst = .sve (.wrffr pn)
  · rcases hw with ⟨pn, rfl⟩
    unfold execInstCore at h; dsimp only at h
    split at h
    · cases h; exact MemSafe.of_eq rfl
    · split at h
      · cases h; exact MemSafe.of_eq rfl
      · rcases h with ⟨_, rfl⟩; exact MemSafe.of_eq rfl
  · rw [execInstCore_eq_det (fun pn heq => hw ⟨pn, heq⟩) s] at h
    cases h; exact execInstPure_mem_perm_and_not_w inst s a

private theorem execInst_memSafe (inst : Instr) {s s' : State}
    (h : (execInst inst s).Rel s') (a : BitVec 64) : MemSafe s.mem s'.mem a := by
  unfold execInst at h
  cases hmp : s.sve.pendingMovprfx with
  | none => rw [hmp] at h; exact execInstCore_memSafe inst h a
  | some mp =>
    rw [hmp] at h; dsimp only at h
    split at h
    · exact execInstCore_memSafe inst h a
    · cases h; exact MemSafe.of_eq rfl

/-! ### Syscall Commutation with `stripExecState` and `NoWeirdExec` Preservation -/

private theorem readCStringAux_stripExec (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (ptr : BitVec 64) (fuel : Nat) (acc : List Char),
      readCStringAux (stripExecMem bad m) ptr fuel acc = readCStringAux m ptr fuel acc
  | _, 0, _ => rfl
  | ptr, fuel + 1, _ => by
    unfold readCStringAux
    simp only [stripExecMem_perm_r, stripExecMem_canRead, stripExecMem_read8]
    repeat (first | rfl | split)
    exact readCStringAux_stripExec bad m (ptr + 1#64) fuel _

@[local simp] private theorem readCString_stripExec (bad : BitVec 64 → Bool) (m : Memory) (ptr : BitVec 64) :
    readCString (stripExecMem bad m) ptr = readCString m ptr :=
  readCStringAux_stripExec bad m ptr PATH_MAX []

private theorem readCBytesAux_stripExec (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (ptr : BitVec 64) (fuel : Nat) (acc : List (BitVec 8)),
      readCBytesAux (stripExecMem bad m) ptr fuel acc = readCBytesAux m ptr fuel acc
  | _, 0, _ => rfl
  | ptr, fuel + 1, _ => by
    unfold readCBytesAux
    simp only [stripExecMem_perm_r, stripExecMem_canRead, stripExecMem_read8]
    repeat (first | rfl | split)
    exact readCBytesAux_stripExec bad m (ptr + 1#64) fuel _

@[local simp] private theorem readCBytes_stripExec (bad : BitVec 64 → Bool) (m : Memory) (ptr : BitVec 64) :
    readCBytes (stripExecMem bad m) ptr = readCBytes m ptr :=
  readCBytesAux_stripExec bad m ptr PATH_MAX []

@[local simp] private theorem readTimespec_stripExec (bad : BitVec 64 → Bool) (m : Memory) (ptr : BitVec 64) :
    readTimespec (stripExecMem bad m) ptr = readTimespec m ptr := by
  unfold readTimespec
  simp only [stripExecMem_allPerm_r, stripExecMem_canRead, stripExecMem_read64]

@[local simp] private theorem allPpollReventsWritable_stripExec (bad : BitVec 64 → Bool)
    (m : Memory) (ufds : BitVec 64) (nfds : Nat) :
    allPpollReventsWritable (stripExecMem bad m) ufds nfds = allPpollReventsWritable m ufds nfds := by
  unfold allPpollReventsWritable; simp only [stripExecMem_canWrite]

@[local simp] private theorem anyPpollReventsWritable_stripExec (bad : BitVec 64 → Bool)
    (m : Memory) (ufds : BitVec 64) (nfds : Nat) :
    anyPpollReventsWritable (stripExecMem bad m) ufds nfds = anyPpollReventsWritable m ufds nfds := by
  unfold anyPpollReventsWritable; simp only [stripExecMem_canWrite]

@[local simp] private theorem writePollRevents_stripExec (bad : BitVec 64 → Bool)
    (m : Memory) (ufds : BitVec 64) (revs : List (BitVec 16)) :
    writePollRevents (stripExecMem bad m) ufds revs = stripExecMem bad (writePollRevents m ufds revs) := by
  induction revs generalizing m ufds with
  | nil => rfl
  | cons rev rest ih => simp only [writePollRevents, stripExecMem_write16, ih]

@[local simp] private theorem validPollRevents_stripExec (bad : BitVec 64 → Bool)
    (fs : FsState) (ufds : BitVec 64) (m : Memory) (revs : List (BitVec 16)) :
    ValidPollRevents fs ufds (stripExecMem bad m) revs ↔ ValidPollRevents fs ufds m revs := by
  induction revs generalizing ufds with
  | nil => exact Iff.rfl
  | cons rev rest ih =>
    unfold ValidPollRevents
    simp only [stripExecMem_read32, stripExecMem_read16, ih]

private def stripExecResult (bad : BitVec 64 → Bool) (r : SyscallResult) : SyscallResult :=
  { r with mem := stripExecMem bad r.mem }

@[local simp] private theorem arm64Args_stripExec (bad : BitVec 64 → Bool) (s : State) :
    arm64Args (stripExecState bad s) = arm64Args s := rfl

@[local simp] private theorem applySyscallResult_stripExec (bad : BitVec 64 → Bool)
    (s : State) (r : SyscallResult) :
    applySyscallResult (stripExecState bad s) (stripExecResult bad r) =
      stripExecState bad (applySyscallResult s r) := rfl

@[local simp] private theorem stripExecResult_mem (bad : BitVec 64 → Bool) (r : SyscallResult) :
    (stripExecResult bad r).mem = stripExecMem bad r.mem := rfl

@[local simp] private theorem stripExecResult_os (bad : BitVec 64 → Bool) (r : SyscallResult) :
    (stripExecResult bad r).os = r.os := rfl

@[local simp] private theorem stripExecResult_status (bad : BitVec 64 → Bool) (r : SyscallResult) :
    (stripExecResult bad r).status = r.status := rfl

@[local simp] private theorem stripExecResult_writeRet (bad : BitVec 64 → Bool) (r : SyscallResult) :
    (stripExecResult bad r).writeRet = r.writeRet := rfl

@[local simp] private theorem stripExecResult_ret (bad : BitVec 64 → Bool) (r : SyscallResult) :
    (stripExecResult bad r).ret = r.ret := rfl

@[local simp] private theorem stripExecResult_retVal (bad : BitVec 64 → Bool)
    (m : Memory) (os : LinuxOsState) (v : BitVec 64) :
    AsmCore.SyscallResult.retVal (stripExecMem bad m) os v =
      stripExecResult bad (AsmCore.SyscallResult.retVal m os v) := rfl

@[local simp] private theorem stripExecResult_trap (bad : BitVec 64 → Bool)
    (m : Memory) (os : LinuxOsState) (msg : String) :
    AsmCore.SyscallResult.trap (stripExecMem bad m) os msg =
      stripExecResult bad (AsmCore.SyscallResult.trap m os msg) := rfl

@[local simp] private theorem stripExecResult_halt (bad : BitVec 64 → Bool)
    (m : Memory) (os : LinuxOsState) (st : ExecStatus) :
    AsmCore.SyscallResult.halt (stripExecMem bad m) os st =
      stripExecResult bad (AsmCore.SyscallResult.halt m os st) := rfl

@[local simp] private theorem stripExecResult_oom (bad : BitVec 64 → Bool)
    (m : Memory) (os : LinuxOsState) :
    AsmCore.SyscallResult.oom (stripExecMem bad m) os =
      stripExecResult bad (AsmCore.SyscallResult.oom m os) := rfl

@[local simp] private theorem stripExecResult_fsizeExceededResult (bad : BitVec 64 → Bool)
    (m : Memory) (os : LinuxOsState) :
    AsmCore.fsizeExceededResult (stripExecMem bad m) os =
      stripExecResult bad (AsmCore.fsizeExceededResult m os) := by
  unfold AsmCore.fsizeExceededResult; dsimp only
  split
  · rfl
  · split <;> rfl

@[local simp] private theorem stripExecResult_mk (bad : BitVec 64 → Bool)
    (m : Memory) (os : LinuxOsState) (st : ExecStatus) (ret : BitVec 64) (wr adv : Bool) :
    ({ mem := stripExecMem bad m, os := os, status := st, ret := ret,
       writeRet := wr, advancePc := adv } : SyscallResult) =
      stripExecResult bad
        { mem := m, os := os, status := st, ret := ret,
          writeRet := wr, advancePc := adv } := rfl

private theorem stripExecResult_ite_congr (bad : BitVec 64 → Bool) {c : Prop} [Decidable c]
    {a b a' b' : SyscallResult}
    (ha : a = stripExecResult bad a') (hb : b = stripExecResult bad b') :
    (if c then a else b) = stripExecResult bad (if c then a' else b') := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

@[local simp] private theorem applyOpenVerdict_asm_stripExec (bad : BitVec 64 → Bool) (m : Memory)
    (os : LinuxOsState) (v : OpenVerdict) :
    AsmCore.applyOpenVerdict (stripExecMem bad m) os v =
      stripExecResult bad (AsmCore.applyOpenVerdict m os v) := by
  cases v with | opened _ _ ch => cases ch <;> rfl | errno _ | trap _ => rfl

@[local simp] private theorem stripExecMem_ite (bad : BitVec 64 → Bool) (c : Prop) [Decidable c]
    (a b : Memory) :
    (if c then stripExecMem bad a else stripExecMem bad b) =
      stripExecMem bad (if c then a else b) := by
  split <;> rfl

@[local simp] private theorem stripExecResult_ite (bad : BitVec 64 → Bool) (c : Prop) [Decidable c]
    (a b : SyscallResult) :
    (if c then stripExecResult bad a else stripExecResult bad b) =
      stripExecResult bad (if c then a else b) := by
  split <;> rfl

@[local simp] private theorem stripExecResult_canonIte (bad : BitVec 64 → Bool) (p : Prop)
    (a b : SyscallResult) :
    canonIte p (stripExecResult bad a) (stripExecResult bad b) =
      stripExecResult bad (canonIte p a b) := by
  unfold canonIte; split <;> rfl

@[local simp] private theorem canonIte_self {α : Type} (p : Prop) (a : α) :
    canonIte p a a = a := by unfold canonIte; split <;> rfl

@[local simp] private theorem match_canonIte_option {α β : Type} (p : Prop) (x y : Option α)
    (a : β) (f : α → β) :
    (match canonIte p x y with | none => a | some v => f v) =
      canonIte p (match x with | none => a | some v => f v)
        (match y with | none => a | some v => f v) := by
  unfold canonIte; by_cases hp : p <;> simp only [hp, ↓reduceIte]

@[local simp] private theorem match_option_option {α γ β : Type} (o : Option γ)
    (x : Option α) (g : γ → Option α) (a : β) (f : α → β) :
    (match (match o with | none => x | some u => g u) with | none => a | some v => f v) =
      match o with
      | none => match x with | none => a | some v => f v
      | some u => match g u with | none => a | some v => f v := by
  cases o <;> rfl

@[local simp] private theorem match_canonIte_except {ε α β : Type} (p : Prop) (x y : Except ε α)
    (f1 : ε → β) (f2 : α → β) :
    (match canonIte p x y with | .error e => f1 e | .ok v => f2 v) =
      canonIte p (match x with | .error e => f1 e | .ok v => f2 v)
        (match y with | .error e => f1 e | .ok v => f2 v) := by
  unfold canonIte; by_cases hp : p <;> simp only [hp, ↓reduceIte]

@[local simp] private theorem match_option_except {ε α γ β : Type} (o : Option γ)
    (x : Except ε α) (g : γ → Except ε α) (f1 : ε → β) (f2 : α → β) :
    (match (match o with | none => x | some u => g u) with | .error e => f1 e | .ok v => f2 v) =
      match o with
      | none => match x with | .error e => f1 e | .ok v => f2 v
      | some u => match g u with | .error e => f1 e | .ok v => f2 v := by
  cases o <;> rfl

@[local simp] private theorem stripExecResult_option {α : Type} (bad : BitVec 64 → Bool)
    (x : Option α) (a : SyscallResult) (f : α → SyscallResult) :
    (match x with | none => stripExecResult bad a | some v => stripExecResult bad (f v)) =
      stripExecResult bad (match x with | none => a | some v => f v) := by
  cases x <;> rfl

@[local simp] private theorem stripExecResult_fsResolve {α : Type} (bad : BitVec 64 → Bool)
    (x : FsResolve α) (f1 : BitVec 64 → SyscallResult) (f2 : String → SyscallResult)
    (f3 : α → SyscallResult) :
    (match x with
      | .errno e => stripExecResult bad (f1 e)
      | .trap msg => stripExecResult bad (f2 msg)
      | .ok v => stripExecResult bad (f3 v)) =
      stripExecResult bad (match x with | .errno e => f1 e | .trap msg => f2 msg | .ok v => f3 v) := by
  cases x <;> rfl

@[local simp] private theorem stripExecResult_except {ε α : Type} (bad : BitVec 64 → Bool)
    (x : Except ε α) (f1 : ε → SyscallResult) (f2 : α → SyscallResult) :
    (match x with | .error e => stripExecResult bad (f1 e) | .ok v => stripExecResult bad (f2 v)) =
      stripExecResult bad (match x with | .error e => f1 e | .ok v => f2 v) := by
  cases x <;> rfl

@[local simp] private theorem stripExecResult_stdioKind (bad : BitVec 64 → Bool)
    (x : AsmCore.StdioKind) (a b c : SyscallResult) :
    (match x with
      | .pipe => stripExecResult bad a
      | .tty => stripExecResult bad b
      | .regFile => stripExecResult bad c) =
      stripExecResult bad (match x with | .pipe => a | .tty => b | .regFile => c) := by
  cases x <;> rfl

@[local simp] private theorem stripExecResult_list {α : Type} (bad : BitVec 64 → Bool)
    (x : List α) (a : SyscallResult) (f : α → List α → SyscallResult) :
    (match x with | [] => stripExecResult bad a | h :: t => stripExecResult bad (f h t)) =
      stripExecResult bad (match x with | [] => a | h :: t => f h t) := by
  cases x <;> rfl

local macro "strip_asm_simp" : tactic =>
  `(tactic| simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide,
    stripExecMem_canRead, stripExecMem_canWrite, stripExecMem_canMap,
    stripExecMem_allPerm_r, stripExecMem_allPerm_mapped, stripExecMem_allPerm_notFrozen,
    stripExecMem_allPerm_rw, stripExecMem_allAnon, stripExecMem_countRw,
    stripExecMem_countPerm_mapped, stripExecMem_countDataRw, stripExecMem_countDataMapped,
    stripExecMem_read16, stripExecMem_read32, stripExecMem_read64, stripExecMem_readBytes,
    stripExecMem_write16, stripExecMem_writeBytes, stripExecMem_ite,
    stripExecMem_mapZero, stripExecMem_unmapNonFrozen, stripExecMem_zeroNonFrozen,
    stripExecMem_madvFreeNonFrozen, stripExecMem_remapRw,
    readCString_stripExec, readCBytes_stripExec, readTimespec_stripExec,
    allPpollReventsWritable_stripExec, anyPpollReventsWritable_stripExec,
    writePollRevents_stripExec, applyOpenVerdict_asm_stripExec,
    stripExecResult_retVal, stripExecResult_trap, stripExecResult_halt, stripExecResult_oom,
    stripExecResult_fsizeExceededResult, stripExecResult_mk, stripExecResult_canonIte,
    match_canonIte_option, match_option_option, match_canonIte_except, match_option_except,
    stripExecResult_option, stripExecResult_fsResolve, stripExecResult_except,
    stripExecResult_stdioKind, stripExecResult_list, canonIte_self])

private theorem stripExecResult_canonIte_congr {bad : BitVec 64 → Bool} {p : Prop}
    {a b a' b' : SyscallResult}
    (ha : a = stripExecResult bad a') (hb : b = stripExecResult bad b') :
    canonIte p a b = stripExecResult bad (canonIte p a' b') := by
  rw [ha, hb, stripExecResult_canonIte]

local macro "strip_asm_solve" : tactic =>
  `(tactic| (try dsimp only; try strip_asm_simp; repeat (first | rfl | (refine stripExecResult_canonIte_congr ?_ ?_) | (split <;> try strip_asm_simp))))

private theorem execHandler_stripExec (bad : BitVec 64 → Bool) (h : SyscallHandler)
    (hh : ∀ abi args m os,
      h abi args (stripExecMem bad m) os = stripExecResult bad (h abi args m os))
    (s : State) :
    applySyscallResult (stripExecState bad s)
      (h arm64Abi (arm64Args (stripExecState bad s)) (stripExecState bad s).mem (stripExecState bad s).os) =
    stripExecState bad (applySyscallResult s (h arm64Abi (arm64Args s) s.mem s.os)) := by
  rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os, hh, applySyscallResult_stripExec]

private theorem readIovecs_stripExec (bad : BitVec 64 → Bool) (m : Memory) (os : LinuxOsState) :
    ∀ (k : Nat) (vec : BitVec 64),
      readIovecs (stripExecMem bad m) os vec k =
        match readIovecs m os vec k with
        | .error e => .error (stripExecResult bad e)
        | .ok segs => .ok segs
  | 0, _ => rfl
  | k + 1, vec => by
    unfold readIovecs
    simp only [stripExecMem_allPerm_r, stripExecMem_canRead, stripExecMem_read64,
      stripExecResult_retVal, stripExecResult_trap]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [readIovecs_stripExec bad m os k (vec + 16#64)]
          cases readIovecs m os (vec + 16#64) k <;> rfl

private theorem execIovLoop_stripExec (bad : BitVec 64 → Bool) {step : SyscallHandler}
    (hstep : ∀ abi args m os,
      step abi args (stripExecMem bad m) os = stripExecResult bad (step abi args m os))
    (abi : SyscallAbi) (args : SyscallArgs) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (m : Memory) (os : LinuxOsState) (acc : Nat),
      execIovLoop step abi args (stripExecMem bad m) os acc segs =
        stripExecResult bad (execIovLoop step abi args m os acc segs)
  | [], _, _, _ => rfl
  | (base, len) :: rest, m, os, acc => by
    unfold execIovLoop; dsimp only
    rw [hstep]
    generalize step abi { args with a1 := base, a2 := len } m os = r
    simp only [stripExecResult_status, stripExecResult_mem, stripExecResult_os, stripExecResult_ret]
    cases r.status with
    | Running =>
      dsimp only
      by_cases h1 : r.ret.slt 0#64 = true
      · simp only [h1, ↓reduceIte]
        by_cases h0 : acc = 0 <;> simp only [h0, ↓reduceIte, stripExecResult_retVal, stripExecResult_trap]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : r.ret.toNat < len.toNat
        · simp only [h2, ↓reduceIte, stripExecResult_retVal]
        · simp only [h2, ↓reduceIte]
          exact execIovLoop_stripExec bad hstep abi args rest r.mem r.os _
    | _ => rfl

private theorem execEventfdRead_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi)
    (buf count fd : BitVec 64) (desc : FdEntry) (efd : EventfdDesc) (m : Memory) (os : LinuxOsState) :
    AsmCore.execEventfdRead abi buf count fd desc efd (stripExecMem bad m) os =
      stripExecResult bad (AsmCore.execEventfdRead abi buf count fd desc efd m os) := by
  unfold AsmCore.execEventfdRead; strip_asm_solve

private theorem execEventfdWrite_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi)
    (buf count fd : BitVec 64) (desc : FdEntry) (efd : EventfdDesc) (m : Memory) (os : LinuxOsState) :
    AsmCore.execEventfdWrite abi buf count fd desc efd (stripExecMem bad m) os =
      stripExecResult bad (AsmCore.execEventfdWrite abi buf count fd desc efd m os) := by
  unfold AsmCore.execEventfdWrite; strip_asm_solve

private theorem readEpollEvent_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi)
    (m : Memory) (ptr : BitVec 64) :
    AsmCore.readEpollEvent abi (stripExecMem bad m) ptr = AsmCore.readEpollEvent abi m ptr := by
  unfold AsmCore.readEpollEvent
  simp only [stripExecMem_allPerm_r, stripExecMem_canRead, stripExecMem_read32, stripExecMem_read64]

private theorem writeEpollEvent_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi)
    (m : Memory) (ptr : BitVec 64) (ev : AsmCore.EpollEvent) :
    AsmCore.writeEpollEvent abi (stripExecMem bad m) ptr ev =
      stripExecMem bad (AsmCore.writeEpollEvent abi m ptr ev) := by
  unfold AsmCore.writeEpollEvent
  simp only [stripExecMem_write32, stripExecMem_write64]

private theorem writeEpollEvents_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi) :
    ∀ (evs : List AsmCore.EpollEvent) (m : Memory) (ptr : BitVec 64),
      AsmCore.writeEpollEvents abi (stripExecMem bad m) ptr evs =
        stripExecMem bad (AsmCore.writeEpollEvents abi m ptr evs)
  | [], _, _ => rfl
  | ev :: rest, m, ptr => by
    unfold AsmCore.writeEpollEvents
    rw [writeEpollEvent_stripExec, writeEpollEvents_stripExec]

private theorem allEpollEventsWritable_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi)
    (m : Memory) (ptr : BitVec 64) (n : Nat) :
    AsmCore.allEpollEventsWritable abi (stripExecMem bad m) ptr n =
      AsmCore.allEpollEventsWritable abi m ptr n := by
  unfold AsmCore.allEpollEventsWritable
  simp only [stripExecMem_canWrite]

private theorem readAnonVmaNameAux_stripExec (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (fuel : Nat) (ptr : BitVec 64) (acc : List (BitVec 8)),
      AsmCore.readAnonVmaNameAux (stripExecMem bad m) ptr fuel acc =
        AsmCore.readAnonVmaNameAux m ptr fuel acc
  | 0, _, _ => rfl
  | fuel + 1, ptr, acc => by
    unfold AsmCore.readAnonVmaNameAux
    simp only [stripExecMem_allPerm_r, stripExecMem_canRead, stripExecMem_read8,
      readAnonVmaNameAux_stripExec]

private theorem execRead_asm_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi)
    (args : SyscallArgs) (m : Memory) (os : LinuxOsState) :
    AsmCore.execRead abi args (stripExecMem bad m) os =
      stripExecResult bad (AsmCore.execRead abi args m os) := by
  unfold AsmCore.execRead; dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    cases desc.kind with
    | eventfd efd =>
      dsimp only
      simp only [show (FdKind.eventfd efd == FdKind.oPath) = false from rfl,
        show (FdKind.eventfd efd == FdKind.localDir) = false from rfl,
        show (FdKind.eventfd efd == FdKind.localFile) = false from rfl,
        show (FdKind.eventfd efd == FdKind.memfd) = false from rfl,
        show (FdKind.eventfd efd == FdKind.stdio) = false from rfl,
        Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte, execEventfdRead_stripExec]
    | _ =>
      cases os.fs.stdinQueue <;> strip_asm_simp

private theorem execWriteCommon_asm_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi)
    (args : SyscallArgs) (m : Memory) (os : LinuxOsState) (usePos : Bool) :
    AsmCore.execWriteCommon abi args (stripExecMem bad m) os usePos =
      stripExecResult bad (AsmCore.execWriteCommon abi args m os usePos) := by
  unfold AsmCore.execWriteCommon; dsimp only
  cases os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno _ | trap _ => strip_asm_simp
  | ok p =>
    rcases p with ⟨fd32, slot, ofd⟩; dsimp only
    generalize AsmCore.FdEntry.ofSlotOfd slot ofd = desc
    cases desc.kind with
    | oPath =>
      simp only [show (FdKind.oPath == FdKind.oPath) = true from rfl, ↓reduceIte]
      strip_asm_simp
    | stdio =>
      simp only [show (FdKind.stdio == FdKind.oPath) = false from rfl,
        show (FdKind.stdio == FdKind.stdio) = true from rfl, Bool.false_eq_true, ↓reduceIte]
      cases os.fs.stdioKindOfSlot fd32 slot ofd <;> cases os.fs.stdioOutputStream? fd32 slot <;> strip_asm_simp
    | socket s =>
      dsimp only
      simp only [show (FdKind.socket s == FdKind.oPath) = false from rfl,
        show (FdKind.socket s == FdKind.stdio) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      strip_asm_simp
    | pipeEnd pid pe =>
      dsimp only
      simp only [show (FdKind.pipeEnd pid pe == FdKind.oPath) = false from rfl,
        show (FdKind.pipeEnd pid pe == FdKind.stdio) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      strip_asm_simp
    | localDir =>
      dsimp only
      simp only [show (FdKind.localDir == FdKind.oPath) = false from rfl,
        show (FdKind.localDir == FdKind.stdio) = false from rfl,
        show (FdKind.localDir == FdKind.localDir) = true from rfl, Bool.false_eq_true, ↓reduceIte]
      strip_asm_simp
    | devUrandom =>
      dsimp only
      simp only [show (FdKind.devUrandom == FdKind.oPath) = false from rfl,
        show (FdKind.devUrandom == FdKind.stdio) = false from rfl,
        show (FdKind.devUrandom == FdKind.localDir) = false from rfl,
        show (FdKind.devUrandom == FdKind.devUrandom) = true from rfl, Bool.false_eq_true, ↓reduceIte]
      strip_asm_simp
    | eventfd efd =>
      dsimp only
      simp only [show (FdKind.eventfd efd == FdKind.oPath) = false from rfl,
        show (FdKind.eventfd efd == FdKind.stdio) = false from rfl,
        show (FdKind.eventfd efd == FdKind.localDir) = false from rfl,
        show (FdKind.eventfd efd == FdKind.devUrandom) = false from rfl,
        show (FdKind.eventfd efd == FdKind.localFile) = false from rfl,
        show (FdKind.eventfd efd == FdKind.memfd) = false from rfl,
        Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        execEventfdWrite_stripExec, stripExecResult_retVal, stripExecResult_trap, stripExecResult_ite]
    | epoll ep =>
      dsimp only
      simp only [show (FdKind.epoll ep == FdKind.oPath) = false from rfl,
        show (FdKind.epoll ep == FdKind.stdio) = false from rfl,
        show (FdKind.epoll ep == FdKind.localDir) = false from rfl,
        show (FdKind.epoll ep == FdKind.devUrandom) = false from rfl,
        show (FdKind.epoll ep == FdKind.localFile) = false from rfl,
        show (FdKind.epoll ep == FdKind.memfd) = false from rfl,
        Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      strip_asm_simp
    | custom c =>
      dsimp only
      simp only [show (FdKind.custom c == FdKind.oPath) = false from rfl,
        show (FdKind.custom c == FdKind.stdio) = false from rfl,
        show (FdKind.custom c == FdKind.localDir) = false from rfl,
        show (FdKind.custom c == FdKind.devUrandom) = false from rfl,
        show (FdKind.custom c == FdKind.localFile) = false from rfl,
        show (FdKind.custom c == FdKind.memfd) = false from rfl,
        Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      strip_asm_simp
    | localFile =>
      dsimp only
      simp only [show (FdKind.localFile == FdKind.oPath) = false from rfl,
        show (FdKind.localFile == FdKind.stdio) = false from rfl,
        show (FdKind.localFile == FdKind.localDir) = false from rfl,
        show (FdKind.localFile == FdKind.devUrandom) = false from rfl,
        show (FdKind.localFile == FdKind.localFile) = true from rfl,
        Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases os.rlimits.rlimFsize with
      | none => strip_asm_simp
      | some lim =>
        cases os.fs.tree.inodes desc.ino with
        | none =>
          by_cases hlim : (if desc.append = true then 0 else if usePos = true then args.a3.toNat else desc.offset) ≥ lim
          · simp only [hlim, decide_true, ↓reduceIte]; strip_asm_simp
          · simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte]; strip_asm_simp
        | some inode =>
          by_cases hlim : (if desc.append = true then inode.content.size else if usePos = true then args.a3.toNat else desc.offset) ≥ lim
          · simp only [hlim, decide_true, ↓reduceIte]; strip_asm_simp
          · simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte]; strip_asm_simp
    | memfd =>
      dsimp only
      simp only [show (FdKind.memfd == FdKind.oPath) = false from rfl,
        show (FdKind.memfd == FdKind.stdio) = false from rfl,
        show (FdKind.memfd == FdKind.localDir) = false from rfl,
        show (FdKind.memfd == FdKind.devUrandom) = false from rfl,
        show (FdKind.memfd == FdKind.localFile) = false from rfl,
        show (FdKind.memfd == FdKind.memfd) = true from rfl,
        Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases os.rlimits.rlimFsize with
      | none => strip_asm_simp
      | some lim =>
        cases os.fs.tree.inodes desc.ino with
        | none =>
          by_cases hlim : (if desc.append = true then 0 else if usePos = true then args.a3.toNat else desc.offset) ≥ lim
          · simp only [hlim, decide_true, ↓reduceIte]; strip_asm_simp
          · simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte]; strip_asm_simp
        | some inode =>
          by_cases hlim : (if desc.append = true then inode.content.size else if usePos = true then args.a3.toNat else desc.offset) ≥ lim
          · simp only [hlim, decide_true, ↓reduceIte]; strip_asm_simp
          · simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte]; strip_asm_simp

private theorem execRwvCommon_stripExec (bad : BitVec 64 → Bool) {step : SyscallHandler}
    (hstep : ∀ abi args m os,
      step abi args (stripExecMem bad m) os = stripExecResult bad (step abi args m os))
    (isRead : Bool) (abi : SyscallAbi) (args : SyscallArgs) (m : Memory) (os : LinuxOsState) :
    execRwvCommon step isRead abi args (stripExecMem bad m) os =
      stripExecResult bad (execRwvCommon step isRead abi args m os) := by
  unfold execRwvCommon; dsimp only
  refine stripExecResult_ite_congr bad ?_ ?_
  · simp only [↓ite_eq_canonIte, stripExecResult_retVal,
      stripExecResult_trap, readIovecs_stripExec]
    cases readIovecs m os args.a1 (args.a2.truncate 32).toNat <;>
      simp only [stripExecResult_canonIte]
  · rw [hstep]
    generalize step abi { args with a1 := 0#64, a2 := 0#64 } m os = p
    simp only [stripExecResult_status, stripExecResult_ret]
    cases p.status with
    | Running =>
      dsimp only; simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecResult_retVal,
        stripExecResult_trap, readIovecs_stripExec]
      cases readIovecs m os args.a1 (args.a2.truncate 32).toNat with
      | error _ => simp only [stripExecResult_canonIte]
      | ok _ =>
        dsimp only
        cases os.fs.lookupFd (args.a0.truncate 32) with
        | errno _ | trap _ => simp only [stripExecResult_canonIte]
        | ok _ =>
          cases os.rlimits.rlimFsize <;>
            simp only [execIovLoop_stripExec bad hstep, stripExecResult_fsizeExceededResult,
              stripExecResult_canonIte]
    | _ => rfl

private theorem execLseek_stripExec (bad : BitVec 64 → Bool) (s : State) :
    execLseek (stripExecState bad s) = stripExecState bad (execLseek s) := by
  refine execHandler_stripExec bad AsmCore.execLseek ?_ s
  intro abi args m os; unfold AsmCore.execLseek; strip_asm_solve

private theorem evalPpollEntries_stripExec (bad : BitVec 64 → Bool) (fs : FsState) (ufds : BitVec 64) :
    ∀ (rem idx count : Nat) (m : Memory),
      evalPpollEntries fs (stripExecMem bad m) ufds rem idx count =
        (evalPpollEntries fs m ufds rem idx count).map fun (m', c) => (stripExecMem bad m', c)
  | 0, _, _, _ => rfl
  | rem + 1, _, _, _ => by
    unfold evalPpollEntries; simp only [stripExecMem_read32, stripExecMem_read16]
    repeat (first | rfl | simp only [stripExecMem_write16, evalPpollEntries_stripExec bad fs ufds rem] | split)

private theorem stripExecMem_allPerm_rx_imp (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).allPerm (· == some Perm.rx) addr n = true →
      m.allPerm (· == some Perm.rx) addr n = true
  | _, 0, _ => rfl
  | addr, n + 1, h => by
    simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at h ⊢
    refine ⟨?_, stripExecMem_allPerm_rx_imp bad m (addr + 1#64) n h.2⟩
    have h1 := h.1; rw [stripExecMem_perm] at h1
    cases hb : bad addr
    · simpa [hb] using h1
    · simp only [hb, ↓reduceIte] at h1
      cases hm : m.perm addr with
      | none => simp [hm] at h1
      | some p =>
        rw [hm] at h1; simp only [Option.map_some, Option.some.injEq] at h1
        cases p with | mk r w x => cases r <;> cases w <;> cases x <;> simp [stripExecPerm, Perm.rx, Perm.ro] at h1

private theorem stripExecMem_allPerm_ro_of_ro (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (addr : BitVec 64) (n : Nat),
      m.allPerm (· == some Perm.ro) addr n = true →
      (stripExecMem bad m).allPerm (· == some Perm.ro) addr n = true
  | _, 0, _ => rfl
  | addr, n + 1, h => by
    simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at h ⊢
    refine ⟨?_, stripExecMem_allPerm_ro_of_ro bad m (addr + 1#64) n h.2⟩
    rw [stripExecMem_perm, h.1]; cases bad addr <;> rfl

private theorem allPerm_ro_stripExec_imp_mapped_and_frozen (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (addr : BitVec 64) (n : Nat),
      (stripExecMem bad m).allPerm (· == some Perm.ro) addr n = true →
      m.allPerm (·.mapped) addr n = true ∧
      (∀ k < n, (m.perm (addr + BitVec.ofNat 64 k)).frozen = true)
  | _, 0, _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | addr, n + 1, h => by
    simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at h ⊢
    have h0 : (m.perm addr).mapped = true ∧ (m.perm addr).frozen = true := by
      have h1 := h.1; rw [stripExecMem_perm] at h1
      cases hb : bad addr
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1; rw [h1]; exact ⟨rfl, rfl⟩
      · simp only [hb, ↓reduceIte] at h1
        cases hm : m.perm addr with
        | none => simp [hm] at h1
        | some p =>
          rw [hm] at h1; simp only [Option.map_some, Option.some.injEq] at h1
          cases p with | mk r w x => cases r <;> cases w <;> cases x <;> simp [stripExecPerm, Perm.rx, Perm.ro] at h1 <;> exact ⟨rfl, rfl⟩
    obtain ⟨hmap, hfr⟩ := allPerm_ro_stripExec_imp_mapped_and_frozen bad m (addr + 1#64) n h.2
    refine ⟨⟨h0.1, hmap⟩, fun k hk => ?_⟩
    cases k with
    | zero => simpa using h0.2
    | succ k' =>
      rw [show addr + BitVec.ofNat 64 (k' + 1) = (addr + 1#64) + BitVec.ofNat 64 k' by bv_omega]
      exact hfr k' (Nat.lt_of_succ_lt_succ hk)

private theorem stripExecMem_mappedPagePrefixAux (bad : BitVec 64 → Bool) (m : Memory) :
    ∀ (pages : Nat) (addr : BitVec 64),
      AsmCore.mappedPagePrefixAux (stripExecMem bad m) addr pages =
        AsmCore.mappedPagePrefixAux m addr pages
  | 0, _ => rfl
  | pages + 1, addr => by
    unfold AsmCore.mappedPagePrefixAux
    rw [stripExecMem_allPerm_mapped, stripExecMem_mappedPagePrefixAux bad m pages]

private theorem stripExecMem_mappedPagePrefix (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (size : Nat) :
    AsmCore.mappedPagePrefix (stripExecMem bad m) addr size =
      AsmCore.mappedPagePrefix m addr size :=
  stripExecMem_mappedPagePrefixAux bad m (size / PAGE_SIZE) addr

set_option maxRecDepth 4096 in
private theorem execMprotectMapped_asm_stripExec (bad : BitVec 64 → Bool)
    (prot : BitVec 64) (m : Memory) (os : LinuxOsState) (addr : BitVec 64)
    (span : Nat) (retCode : BitVec 64)
    (hbf : BadFrozen bad m) (h0 : 0 < span) :
    AsmCore.execMprotectMapped prot (stripExecMem bad m) os addr span retCode =
      stripExecResult bad (AsmCore.execMprotectMapped prot m os addr span retCode) ∨
    (AsmCore.execMprotectMapped prot (stripExecMem bad m) os addr span retCode).status =
      .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory" ∨
    (AsmCore.execMprotectMapped prot m os addr span retCode).status =
      .Exception "mprotect on frozen memory" := by
  unfold AsmCore.execMprotectMapped; dsimp only
  have hpn : Perm.protNone ≠ Perm.rx := by decide
  have hpr : Perm.ro ≠ Perm.rx := by decide
  have hpw : Perm.rw ≠ Perm.rx := by decide
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide,
    stripExecMem_allPerm_notFrozen, stripExecMem_allPerm_rw,
    stripExecMem_allMetaReadable, stripExecMem_countRw,
    stripExecMem_countDataRw, stripExecMem_countDataMapped,
    stripExecMem_setPermNonFrozen bad _ _ _ _ hpn, stripExecMem_setPermNonFrozen bad _ _ _ _ hpr,
    stripExecMem_setPermNonFrozen bad _ _ _ _ hpw,
    stripExecResult_retVal, stripExecResult_trap, stripExecResult_oom, stripExecResult_canonIte]
  unfold canonIte
  by_cases h6 : (prot == MMAP_PROT_RX) = true
  · simp only [h6, ↓reduceIte]
    cases hsrx : (stripExecMem bad m).allPerm (· == some Perm.rx) addr span
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrw : m.allPerm (· == some Perm.rw) addr span = true
      · simp only [hrw, ↓reduceIte]
        cases hmr : m.allPerm (· == some Perm.rx) addr span
        · left
          have hdisj : ∀ a, (a - addr).toNat < span → bad a = false := by
            intro a hlt
            have hp := beq_iff_eq.mp (allPerm_pointwise hrw (a - addr).toNat hlt)
            have hadd : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
              have : BitVec.ofNat 64 (a - addr).toNat = a - addr := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
              rw [this]; bv_omega
            rw [hadd] at hp
            cases hba : bad a with
            | false => rfl
            | true =>
              have hfr := hbf a hba
              rw [hp] at hfr; cases hfr
          simp only [Bool.false_eq_true, ↓reduceIte,
            stripExecMem_setPermNonFrozen_of_disj bad m _ _ Perm.rx hdisj,
            stripExecResult_retVal]
          split <;> rfl
        · exfalso
          have hp1 := beq_iff_eq.mp (allPerm_pointwise hrw 0 h0)
          have hp2 := beq_iff_eq.mp (allPerm_pointwise hmr 0 h0)
          rw [hp1] at hp2; cases hp2
      · right; left; simp only [hrw, Bool.false_eq_true, ↓reduceIte]; rfl
    · left; simp only [stripExecMem_allPerm_rx_imp bad m _ _ hsrx, ↓reduceIte]
  · simp only [h6, Bool.false_eq_true, ↓reduceIte]
    by_cases h7 : (prot == MMAP_PROT_READ) = true
    · simp only [h7, ↓reduceIte]
      cases hmro : m.allPerm (· == some Perm.ro) addr span
      · cases hsro : (stripExecMem bad m).allPerm (· == some Perm.ro) addr span
        · left; simp only [Bool.false_eq_true, ↓reduceIte]
        · right; right
          obtain ⟨_, hfr⟩ := allPerm_ro_stripExec_imp_mapped_and_frozen bad m _ _ hsro
          have hnfF : m.allPerm (fun p => !p.frozen) addr span = false := by
            cases hnf : m.allPerm (fun p => !p.frozen) addr span
            · rfl
            · exfalso
              have hp1 := allPerm_pointwise hnf 0 h0
              have hp2 := hfr 0 h0
              rw [hp2] at hp1; cases hp1
          simp only [hnfF, Bool.false_eq_true, ↓reduceIte]; rfl
      · left; simp only [stripExecMem_allPerm_ro_of_ro bad m _ _ hmro, ↓reduceIte]
    · left; simp only [h7, Bool.false_eq_true, ↓reduceIte]

set_option maxRecDepth 4096 in
private theorem execMprotect_asm_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi)
    (args : SyscallArgs) (m : Memory) (os : LinuxOsState)
    (hbf : BadFrozen bad m) :
    AsmCore.execMprotect abi args (stripExecMem bad m) os =
      stripExecResult bad (AsmCore.execMprotect abi args m os) ∨
    (AsmCore.execMprotect abi args (stripExecMem bad m) os).status =
      .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory" ∨
    (AsmCore.execMprotect abi args m os).status =
      .Exception "mprotect on frozen memory" := by
  unfold AsmCore.execMprotect; dsimp only
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecMem_canMap,
    stripExecMem_allPerm_mapped, stripExecMem_touchesUnfaultedStack,
    stripExecMem_mappedPagePrefix,
    stripExecResult_retVal, stripExecResult_trap]
  unfold canonIte
  by_cases h1 : (args.a2 != MMAP_PROT_NONE && args.a2 != MMAP_PROT_READ && args.a2 != MMAP_PROT_RW && args.a2 != MMAP_PROT_RX) = true
  · left; simp only [h1, ↓reduceIte]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : ((abi.untagAddr args.a0).toNat % PAGE_SIZE != 0) = true
  · left; simp only [h2, ↓reduceIte]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (args.a1.toNat == 0) = true
  · left; simp only [h3, ↓reduceIte]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : (!canonDecide (args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !canonDecide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat < 2 ^ 64)) = true
  · left; simp only [h4, ↓reduceIte]
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : (!canonDecide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat ≤ abi.userVaLimit.toNat)) = true
  · left; simp only [h5, ↓reduceIte]
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  by_cases h5b : os.touchesUnfaultedStack m (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) = true
  · left; simp only [h5b, ↓reduceIte]
  simp only [h5b, Bool.false_eq_true, ↓reduceIte]
  by_cases hmap : m.allPerm (·.mapped) (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) = true
  · simp only [hmap, ↓reduceIte]
    have hlen : args.a1.toNat ≠ 0 := by simpa using h3
    have h0 : 0 < pageAlignUp args.a1.toNat := by unfold pageAlignUp PAGE_SIZE; omega
    exact execMprotectMapped_asm_stripExec bad args.a2 m os (abi.untagAddr args.a0)
      (pageAlignUp args.a1.toNat) 0#64 hbf h0
  simp only [hmap, Bool.false_eq_true, ↓reduceIte]
  by_cases hcm : m.canMap (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) = true
  · left; simp only [hcm, ↓reduceIte]
  simp only [hcm, Bool.false_eq_true, ↓reduceIte]
  by_cases hpart : (!m.canMap (abi.untagAddr args.a0 + BitVec.ofNat 64 (AsmCore.mappedPagePrefix m (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat))) PAGE_SIZE) = true
  · left; simp only [hpart, ↓reduceIte]
  simp only [hpart, Bool.false_eq_true, ↓reduceIte]
  by_cases hpref : (AsmCore.mappedPagePrefix m (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) == 0) = true
  · left; simp only [hpref, ↓reduceIte]
  simp only [hpref, Bool.false_eq_true, ↓reduceIte]
  have h0 : 0 < AsmCore.mappedPagePrefix m (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) := by
    have hne : AsmCore.mappedPagePrefix m (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) ≠ 0 := by
      simpa using hpref
    omega
  exact execMprotectMapped_asm_stripExec bad args.a2 m os (abi.untagAddr args.a0)
    (AsmCore.mappedPagePrefix m (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat)) (-ENOMEM) hbf h0

private theorem execMprotectDirtySpan_stripExec (bad : BitVec 64 → Bool) (s : State)
    (sr : SyscallResult) :
    execMprotectDirtySpan (stripExecState bad s) (stripExecResult bad sr) =
      execMprotectDirtySpan s sr := by
  unfold execMprotectDirtySpan
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecState_readReg64,
    stripExecState_mem, stripExecResult_writeRet, stripExecResult_ret,
    stripExecMem_allPerm_rw, stripExecMem_mappedPagePrefix]

private theorem execMprotect_stripExec (bad : BitVec 64 → Bool) (s : State)
    (hbf : BadFrozen bad s.mem) :
    execMprotect (stripExecState bad s) = stripExecState bad (execMprotect s) ∨
    (execMprotect (stripExecState bad s)).status =
      .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory" ∨
    (execMprotect s).status =
      .Exception "mprotect on frozen memory" := by
  unfold execMprotect
  dsimp only [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  have hst : ∀ (opt : Option (BitVec 64 × Nat)) (st : State),
      (match opt with | some (addr, span) => st.dirtyIcacheRange addr span | none => st).status = st.status :=
    fun opt _ => by cases opt <;> rfl
  have hst_apply : ∀ (st : State) (sr : SyscallResult) (msg : String),
      sr.status = .Exception msg → (applySyscallResult st sr).status = .Exception msg :=
    fun _ sr _ hsr => by unfold applySyscallResult; dsimp only; rw [hsr]
  rcases execMprotect_asm_stripExec bad arm64Abi (arm64Args s) s.mem s.os hbf with h | h | h
  · left
    rw [h, execMprotectDirtySpan_stripExec, applySyscallResult_stripExec]
    cases execMprotectDirtySpan s (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os) <;> rfl
  · right; left; exact (hst _ _).trans (hst_apply _ _ _ h)
  · right; right; exact (hst _ _).trans (hst_apply _ _ _ h)

private theorem execMmapAt_asm_stripExec (bad : BitVec 64 → Bool) (m : Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64) (baseMem : Memory)
    (reclaimed oldMapped oldData : Nat) :
    AsmCore.execMmapAt (stripExecMem bad m) os base size prot (stripExecMem bad baseMem)
        reclaimed oldMapped oldData =
      stripExecResult bad (AsmCore.execMmapAt m os base size prot baseMem reclaimed oldMapped oldData) := by
  unfold AsmCore.execMmapAt; dsimp only
  have hpn : Perm.protNone ≠ Perm.rx := by decide
  have hpr : Perm.ro ≠ Perm.rx := by decide
  simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecMem_mapZero,
    stripExecMem_setPermNonFrozen bad _ _ _ _ hpn, stripExecMem_setPermNonFrozen bad _ _ _ _ hpr,
    stripExecResult_retVal, stripExecResult_oom, stripExecResult_canonIte]

private theorem validMmapAddr_asm_stripExec (bad : BitVec 64 → Bool) (vaLimit : Nat) (m : Memory)
    (base : BitVec 64) (size : Nat) :
    AsmCore.ValidMmapAddr vaLimit (stripExecMem bad m) base size ↔
      AsmCore.ValidMmapAddr vaLimit m base size := by
  unfold AsmCore.ValidMmapAddr; simp only [stripExecMem_canMap]

/-- Bidirectional simulation predicate for a relational syscall `R`. -/
private def RelSim (bad : BitVec 64 → Bool) (R : Syscall.SyscallRel) : Prop :=
  ∀ s sRaw', R (stripExecState bad s) sRaw' ↔ ∃ sRaw, R s sRaw ∧ sRaw' = stripExecState bad sRaw

private theorem relSim_ofFn {bad : BitVec 64 → Bool} {f : State → State}
    (hf : ∀ q, f (stripExecState bad q) = stripExecState bad (f q)) :
    RelSim bad (SvcRel.ofFn f) := fun s sRaw' =>
  ⟨fun h => ⟨f s, rfl, by unfold SvcRel.ofFn at h; rw [h, hf]⟩,
   fun ⟨_, h, heq⟩ => by unfold SvcRel.ofFn at h ⊢; rw [heq, h, hf]⟩

private theorem relSim_eq {bad : BitVec 64 → Bool} {sRaw' x : State} :
    (sRaw' = stripExecState bad x) ↔ ∃ sRaw, sRaw = x ∧ sRaw' = stripExecState bad sRaw :=
  ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, h, heq⟩ => h ▸ heq⟩

private theorem relSim_ite {bad : BitVec 64 → Bool} {sRaw' : State} {c : Prop} {d1 d2 : Decidable c}
    {A' B' : Prop} {A B : State → Prop}
    (h1 : A' ↔ ∃ sRaw, A sRaw ∧ sRaw' = stripExecState bad sRaw)
    (h2 : B' ↔ ∃ sRaw, B sRaw ∧ sRaw' = stripExecState bad sRaw) :
    (@ite Prop c d1 A' B') ↔ ∃ sRaw, (@ite Prop c d2 (A sRaw) (B sRaw)) ∧ sRaw' = stripExecState bad sRaw := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem relSim_or {bad : BitVec 64 → Bool} {sRaw' : State} {A' B' : Prop} {A B : State → Prop}
    (h1 : A' ↔ ∃ sRaw, A sRaw ∧ sRaw' = stripExecState bad sRaw)
    (h2 : B' ↔ ∃ sRaw, B sRaw ∧ sRaw' = stripExecState bad sRaw) :
    (A' ∨ B') ↔ ∃ sRaw, (A sRaw ∨ B sRaw) ∧ sRaw' = stripExecState bad sRaw :=
  ⟨fun h => h.elim (fun ha => let ⟨s, h, e⟩ := h1.mp ha; ⟨s, .inl h, e⟩)
      (fun hb => let ⟨s, h, e⟩ := h2.mp hb; ⟨s, .inr h, e⟩),
   fun ⟨s, h, e⟩ => h.elim (fun ha => .inl (h1.mpr ⟨s, ha, e⟩)) (fun hb => .inr (h2.mpr ⟨s, hb, e⟩))⟩

private theorem relSim_exists {bad : BitVec 64 → Bool} {α : Type} {sRaw' : State}
    {P' : α → Prop} {P : α → State → Prop}
    (h : ∀ x, P' x ↔ ∃ sRaw, P x sRaw ∧ sRaw' = stripExecState bad sRaw) :
    (∃ x, P' x) ↔ ∃ sRaw, (∃ x, P x sRaw) ∧ sRaw' = stripExecState bad sRaw :=
  ⟨fun ⟨x, hx⟩ => let ⟨s, hp, e⟩ := (h x).mp hx; ⟨s, ⟨x, hp⟩, e⟩,
   fun ⟨s, ⟨x, hp⟩, e⟩ => ⟨x, (h x).mpr ⟨s, hp, e⟩⟩⟩

private theorem relSim_and_left {bad : BitVec 64 → Bool} {sRaw' : State} {Q P' : Prop} {P : State → Prop}
    (h : P' ↔ ∃ sRaw, P sRaw ∧ sRaw' = stripExecState bad sRaw) :
    (Q ∧ P') ↔ ∃ sRaw, (Q ∧ P sRaw) ∧ sRaw' = stripExecState bad sRaw :=
  ⟨fun ⟨hq, hp⟩ => let ⟨s, hps, e⟩ := h.mp hp; ⟨s, ⟨hq, hps⟩, e⟩,
   fun ⟨s, ⟨hq, hps⟩, e⟩ => ⟨hq, h.mpr ⟨s, hps, e⟩⟩⟩

local macro "relSim_solve" : tactic =>
  `(tactic| repeat (first
    | exact relSim_eq | refine relSim_ite ?_ ?_ | refine relSim_or ?_ ?_
    | refine relSim_exists fun _ => ?_ | refine relSim_and_left ?_))

local macro "relSim_rw_simple" f1:ident f2:ident : tactic =>
  `(tactic| (exact Or.inl (fun s sRaw' => by
    unfold $f1 $f2; dsimp only
    simp only [stripExecState_mem, stripExecState_os, stripExecMem_canWrite, stripExecMem_writeBytes,
      stripExecResult_retVal, stripExecResult_trap, applySyscallResult_stripExec]
    relSim_solve)))

local macro "relSim_simp" : tactic =>
  `(tactic| simp only [stripExecState_mem, stripExecState_os, arm64Args_stripExec,
    stripExecMem_canRead, stripExecMem_canWrite, stripExecMem_allPerm_r,
    stripExecMem_read16, stripExecMem_read32, stripExecMem_read64, stripExecMem_readBytes,
    stripExecMem_write16, stripExecMem_writeBytes, stripExecMem_ite,
    readCString_stripExec, readTimespec_stripExec,
    allPpollReventsWritable_stripExec, anyPpollReventsWritable_stripExec,
    writePollRevents_stripExec, validPollRevents_stripExec,
    stripExecResult_retVal, stripExecResult_trap, stripExecResult_halt, stripExecResult_ite,
    applySyscallResult_stripExec])

private theorem relSim_ofFn_asm {bad : BitVec 64 → Bool} {fn : AsmCore.SyscallHandler}
    (hf : ∀ abi args m os,
      fn abi args (stripExecMem bad m) os = stripExecResult bad (fn abi args m os)) :
    RelSim bad (liftRel (AsmCore.SyscallHandlerRel.ofFn fn)) := fun s sRaw' => by
  unfold liftRel AsmCore.SyscallHandlerRel.ofFn; dsimp only
  rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os, hf, applySyscallResult_stripExec]
  exact relSim_eq

local macro "strip_ofFn_asm" fn:ident : tactic =>
  `(tactic| (exact Or.inl (relSim_ofFn_asm fun abi args m os => by unfold $fn; strip_asm_solve)))

private theorem execDevUrandomReadRel_stripExec (bad : BitVec 64 → Bool)
    (abi : SyscallAbi) (buf count : BitVec 64) (pos : Nat) (acc : FdAccessMode)
    (s sRaw' : State) :
    AsmCore.execDevUrandomReadRel abi buf count pos acc (stripExecMem bad s.mem) s.os
        (fun r => sRaw' = applySyscallResult (stripExecState bad s) r) ↔
      ∃ sRaw, AsmCore.execDevUrandomReadRel abi buf count pos acc s.mem s.os
        (fun r => sRaw = applySyscallResult s r) ∧ sRaw' = stripExecState bad sRaw := by
  unfold AsmCore.execDevUrandomReadRel; dsimp only; relSim_simp; relSim_solve

private theorem execReadRel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execReadRel := by
  intro s sRaw'
  unfold execReadRel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execReadRel; dsimp only
  cases s.os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ =>
    dsimp only
    rw [execRead_asm_stripExec, applySyscallResult_stripExec]
    exact relSim_eq
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    refine relSim_ite (execDevUrandomReadRel_stripExec bad arm64Abi args.a1 args.a2 0 desc.accMode s sRaw') ?_
    rw [execRead_asm_stripExec, applySyscallResult_stripExec]
    exact relSim_eq

private theorem execPread64Rel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execPread64Rel := by
  intro s sRaw'
  unfold execPread64Rel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execPread64Rel; dsimp only; relSim_simp
  refine relSim_ite relSim_eq ?_
  cases s.os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact relSim_eq
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    refine relSim_ite relSim_eq (relSim_ite relSim_eq (relSim_ite ?_ ?_))
    · cases s.os.fs.stdioKindOf fd desc <;> dsimp only <;> relSim_solve
    · refine relSim_ite (by relSim_solve)
        (relSim_ite (execDevUrandomReadRel_stripExec bad arm64Abi args.a1 args.a2 args.a3.toNat desc.accMode s sRaw')
          (relSim_ite relSim_eq (relSim_ite relSim_eq (relSim_ite relSim_eq (relSim_ite relSim_eq ?_)))))
      cases s.os.fs.tree.inodes desc.ino with
      | none => dsimp only; relSim_solve
      | some inode => cases inode with | mk _ content => cases content <;> (try dsimp only) <;> relSim_solve

private theorem execGetdents64Rel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execGetdents64Rel := by
  intro s sRaw'
  unfold execGetdents64Rel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execGetdents64Rel; dsimp only; relSim_simp
  cases s.os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact relSim_eq
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    cases desc.kind with
    | localDir =>
      dsimp only
      cases s.os.fs.tree.pathOf desc.ino with
      | none => exact relSim_eq
      | some dirPath =>
        dsimp only
        cases desc.dirSnapshot with
        | none => dsimp only; relSim_solve
        | some snap => cases snap <;> dsimp only <;> relSim_solve
    | _ => exact relSim_eq

private theorem execReadlinkatRel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execReadlinkatRel := by
  intro s sRaw'
  unfold execReadlinkatRel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execReadlinkatRel; dsimp only; relSim_simp
  refine relSim_ite relSim_eq ?_
  cases readCString s.mem args.a1 with
  | errno _ | trap _ => exact relSim_eq
  | ok rawPath =>
    dsimp only
    cases resolveAtPath s.os.fs (args.a0.truncate 32) rawPath (followLast := false) (allowEmpty := true) with
    | errno _ | trap _ => exact relSim_eq
    | ok res =>
      rcases res with ⟨_, _, target?⟩
      cases target? with
      | none => exact relSim_eq
      | some targetIno =>
        dsimp only
        cases s.os.fs.tree.inodes targetIno with
        | none => exact relSim_eq
        | some inode => cases inode with | mk _ content => cases content <;> (try dsimp only) <;> relSim_solve

private theorem execPpollRel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execPpollRel := by
  intro s sRaw'
  unfold execPpollRel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execPpollRel; dsimp only; relSim_simp
  have hpp := evalPpollEntries_stripExec bad s.os.fs args.a0 (args.a1.truncate 32).toNat 0 0 s.mem
  rw [hpp]
  cases evalPpollEntries s.os.fs s.mem args.a0 (args.a1.truncate 32).toNat 0 0 with
  | none =>
    simp only [Option.map_none]
    refine relSim_ite (by relSim_solve) ?_
    cases readTimespec s.mem args.a2 with
    | errno _ | trap _ => exact relSim_eq
    | ok ts => dsimp only; relSim_solve
  | some mc =>
    rcases mc with ⟨m', count⟩
    simp only [Option.map_some, stripExecResult_retVal, applySyscallResult_stripExec]
    refine relSim_ite (by relSim_solve) ?_
    cases readTimespec s.mem args.a2 with
    | errno _ | trap _ => exact relSim_eq
    | ok ts => dsimp only; relSim_solve

private theorem execConnectRel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execConnectRel := by
  intro s sRaw'
  unfold execConnectRel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execConnectRel; dsimp only; relSim_simp
  cases s.os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact relSim_eq
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    refine relSim_ite relSim_eq (relSim_ite relSim_eq (relSim_ite relSim_eq ?_))
    cases desc.kind with
    | socket sock =>
      dsimp only
      cases sock with
      | unix _ => exact relSim_eq
      | inet st sockState =>
        dsimp only
        refine relSim_ite relSim_eq (relSim_ite relSim_eq ?_)
        cases st <;> cases sockState <;> dsimp only <;>
          try exact relSim_eq
        all_goals
          refine relSim_ite relSim_eq ?_
          cases decodeSockaddrIn? (s.mem.readBytes args.a1 16) <;> dsimp only <;> relSim_solve
    | _ => exact relSim_eq

private theorem execSendtoRel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execSendtoRel := by
  intro s sRaw'
  unfold execSendtoRel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execSendtoRel; dsimp only; relSim_simp
  refine relSim_ite relSim_eq ?_
  cases s.os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact relSim_eq
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    cases desc.kind with
    | socket sock =>
      dsimp only
      refine relSim_ite relSim_eq (relSim_ite relSim_eq (relSim_ite relSim_eq (relSim_ite relSim_eq ?_)))
      cases sock with
      | unix st =>
        dsimp only; relSim_solve
      | inet st sockState =>
        cases st <;> cases sockState <;> (try dsimp only) <;>
          try (relSim_solve; done)
        all_goals
          refine relSim_ite relSim_eq (relSim_ite (relSim_ite relSim_eq ?_) ?_)
          · cases decodeSockaddrInOrUnspec? (s.mem.readBytes args.a4 16) <;> (try dsimp only) <;> relSim_solve
          · relSim_solve
    | _ => exact relSim_eq

private theorem execRecvfromRel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execRecvfromRel := by
  intro s sRaw'
  unfold execRecvfromRel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execRecvfromRel; dsimp only; relSim_simp
  refine relSim_ite relSim_eq ?_
  cases s.os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact relSim_eq
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    cases desc.kind with
    | socket sock =>
      dsimp only
      refine relSim_ite relSim_eq ?_
      cases sock with
      | unix st => dsimp only; relSim_solve
      | inet st sockState =>
        cases st <;> cases sockState <;> (try dsimp only) <;>
          (try simp only [stripExecMem_writeBytes, stripExecResult_retVal, applySyscallResult_stripExec]) <;>
          relSim_solve
    | _ => exact relSim_eq

private theorem execGetsockoptRel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execGetsockoptRel := by
  intro s sRaw'
  unfold execGetsockoptRel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execGetsockoptRel; dsimp only; relSim_simp
  cases s.os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact relSim_eq
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    cases desc.kind with
    | socket sock =>
      cases sock with
      | unix _ => dsimp only; relSim_solve
      | inet _ sockState => cases sockState <;> dsimp only <;> relSim_solve
    | _ => exact relSim_eq

private theorem execShutdownRel_stripExec (bad : BitVec 64 → Bool) : RelSim bad execShutdownRel := by
  intro s sRaw'
  unfold execShutdownRel; rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  unfold AsmCore.execShutdownRel; dsimp only; relSim_simp
  cases s.os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact relSim_eq
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    cases desc.kind with
    | socket sock =>
      dsimp only; refine relSim_ite relSim_eq ?_
      cases sock with
      | unix _ => exact relSim_eq
      | inet st sockState => cases st <;> cases sockState <;> (try dsimp only) <;> relSim_solve
    | _ => exact relSim_eq

private theorem validEpollDelivery_stripExec (bad : BitVec 64 → Bool) (abi : SyscallAbi)
    (eventsPtr : BitVec 64) (outEvents : List AsmCore.EpollEvent) (s sRaw' : State) :
    AsmCore.ValidEpollDelivery abi (stripExecMem bad s.mem) s.os eventsPtr outEvents
        (fun r => sRaw' = applySyscallResult (stripExecState bad s) r) ↔
      ∃ sRaw, AsmCore.ValidEpollDelivery abi s.mem s.os eventsPtr outEvents
        (fun r => sRaw = applySyscallResult s r) ∧ sRaw' = stripExecState bad sRaw := by
  unfold AsmCore.ValidEpollDelivery; dsimp only
  simp only [allEpollEventsWritable_stripExec, writeEpollEvents_stripExec,
    stripExecMem_canWrite, stripExecResult_retVal, stripExecResult_trap,
    applySyscallResult_stripExec]
  relSim_solve

private theorem execEpollPwaitRel_stripExec (bad : BitVec 64 → Bool) :
    RelSim bad (liftRel AsmCore.execEpollPwaitRel) := by
  intro s sRaw'
  unfold liftRel AsmCore.execEpollPwaitRel
  rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  dsimp only; relSim_simp
  refine relSim_ite relSim_eq (relSim_ite (by relSim_solve) ?_)
  cases s.os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact relSim_eq
  | ok p =>
    rcases p with ⟨_, epDesc⟩; dsimp only
    cases epDesc.kind with
    | epoll ep =>
      dsimp only
      refine relSim_ite relSim_eq (relSim_ite relSim_eq (relSim_ite relSim_eq ?_))
      refine relSim_ite ?_ ?_
      · refine relSim_ite ?_ ?_
        · refine relSim_exists fun _ => relSim_and_left (validEpollDelivery_stripExec bad _ _ _ s sRaw')
        · refine relSim_exists fun _ => relSim_and_left (relSim_and_left (validEpollDelivery_stripExec bad _ _ _ s sRaw'))
      · refine relSim_ite ?_ ?_
        · refine relSim_or relSim_eq (relSim_exists fun _ => relSim_and_left (relSim_and_left (validEpollDelivery_stripExec bad _ _ _ s sRaw')))
        · refine relSim_or relSim_eq (relSim_exists fun _ => relSim_and_left (relSim_and_left (relSim_and_left (validEpollDelivery_stripExec bad _ _ _ s sRaw'))))
    | _ => dsimp only; relSim_solve

private theorem eventpollTable_stripExec (bad : BitVec 64 → Bool)
    (e : BitVec 64 × Syscall.SyscallRel) (he : e ∈ Syscall.eventpollTable) :
    RelSim bad e.2 := by
  simp only [Syscall.eventpollTable, AsmCore.Syscall.eventpollTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execEventfd2; dsimp only; split
      · rfl
      · cases os.fs.allocFdFrom 0 <;> rfl
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execEpollCreate1; dsimp only; split
      · rfl
      · cases os.fs.allocFdFrom 0 <;> rfl
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execEpollCtl; dsimp only; simp only [readEpollEvent_stripExec]
      cases (if (args.a1.truncate 32 != AsmCore.EPOLL_CTL_DEL) = true then AsmCore.readEpollEvent abi m args.a3 else .ok {}) with
      | errno _ | trap _ => rfl
      | ok ev =>
        cases os.fs.lookupFd (args.a0.truncate 32) with
        | errno _ | trap _ => rfl
        | ok epP =>
          rcases epP with ⟨epFd, epDesc⟩; dsimp only
          cases epDesc.kind with
          | oPath => rfl
          | _ =>
            cases os.fs.lookupFd (args.a2.truncate 32) with
            | errno _ | trap _ => rfl
            | ok tP =>
              rcases tP with ⟨tFd, tDesc⟩; dsimp only
              cases tDesc.kind <;> dsimp only <;>
                repeat (first | rfl | split)
  · exact execEpollPwaitRel_stripExec bad

private theorem stdioTable_stripExec (bad : BitVec 64 → Bool)
    (e : BitVec 64 × Syscall.SyscallRel) (he : e ∈ Syscall.stdioTable) :
    RelSim bad e.2 := by
  simp only [Syscall.stdioTable, AsmCore.Syscall.stdioTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact execReadRel_stripExec bad
  · exact relSim_ofFn_asm fun abi args m os => execWriteCommon_asm_stripExec bad abi args m os false
  · exact relSim_ofFn_asm fun abi args m os => execRwvCommon_stripExec bad (execRead_asm_stripExec bad) true abi args m os
  · exact relSim_ofFn_asm fun abi args m os => execRwvCommon_stripExec bad
      (fun a b c d => execWriteCommon_asm_stripExec bad a b c d false) false abi args m os
  · exact relSim_ofFn_asm fun _ _ _ _ => rfl
  · exact relSim_ofFn_asm fun _ _ _ _ => rfl

private theorem fileIoOnlyTable_stripExec (bad : BitVec 64 → Bool)
    (e : BitVec 64 × Syscall.SyscallRel) (he : e ∈ Syscall.fileIoOnlyTable) :
    RelSim bad e.2 := by
  simp only [Syscall.fileIoOnlyTable, AsmCore.Syscall.fileIoOnlyTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execFcntl; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execIoctl; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execUnlinkat; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execRenameat AsmCore.execRenameatCommon; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execFtruncate; dsimp only
      cases os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ | trap _ => strip_asm_simp
      | ok p =>
        rcases p with ⟨fd, desc⟩; dsimp only
        cases os.fs.stdioKindOf fd desc <;> cases os.rlimits.rlimFsize with
        | none =>
          cases os.fs.tree.inodes desc.ino with
          | none => strip_asm_simp
          | some inode => cases inode with | mk _ content => cases content <;> strip_asm_simp
        | some lim =>
          by_cases h2 : args.a1.toNat > lim
          · simp only [h2, decide_true, ↓reduceIte]
            cases os.fs.tree.inodes desc.ino with
            | none =>
              by_cases h1 : 0 < args.a1.toNat
              · simp only [h1, decide_true, ↓reduceIte]; strip_asm_simp
              · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; strip_asm_simp
            | some inode =>
              cases inode with
              | mk _ content =>
                by_cases h1 : content.size < args.a1.toNat
                · simp only [h1, decide_true, ↓reduceIte]; cases content <;> strip_asm_simp
                · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; cases content <;> strip_asm_simp
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases os.fs.tree.inodes desc.ino with
            | none => strip_asm_simp
            | some inode => cases inode with | mk _ content => cases content <;> strip_asm_simp
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execFchdir
      cases os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ | trap _ => rfl
      | ok p =>
        rcases p with ⟨_, desc⟩; dsimp only
        cases desc.kind with
        | localDir | oPath =>
          dsimp only
          cases os.fs.tree.inodes desc.ino with
          | none => rfl
          | some inode =>
            dsimp only
            cases checkOwnerPerm inode S_IXUSR with
            | errno _ | trap _ => exact stripExecResult_ite_congr bad rfl rfl
            | ok u => cases u; exact stripExecResult_ite_congr bad rfl rfl
        | _ => rfl
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execOpenat; dsimp only; simp only [readCString_stripExec]
      cases AsmCore.checkOpenFlags abi (args.a2.truncate 32) with
      | some _ => exact applyOpenVerdict_asm_stripExec bad m os _
      | none =>
        cases readCString m args.a1 with
        | trap _ => rfl
        | errno _ => cases os.fs.allocFdFrom 0 <;> rfl
        | ok _ => exact applyOpenVerdict_asm_stripExec bad m os _
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execClose; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execLseek; strip_asm_solve
  · exact execPread64Rel_stripExec bad
  · exact relSim_ofFn_asm fun abi args m os => execWriteCommon_asm_stripExec bad abi args m os true
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execNewfstatat AsmCore.execFstat; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execFstat; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execFsync
      cases os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ | trap _ => rfl
      | ok p =>
        rcases p with ⟨fd, desc⟩; dsimp only
        cases desc.kind with
        | stdio => cases os.fs.stdioKindOf fd desc <;> rfl
        | _ => rfl
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execRenameat2 AsmCore.execRenameatCommon; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execMkdirat; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execSymlinkat; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execFallocate; dsimp only
      cases os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ | trap _ => rfl
      | ok p =>
        rcases p with ⟨fd, desc⟩; dsimp only
        cases os.fs.stdioKindOf fd desc <;> cases os.rlimits.rlimFsize with
        | none =>
          cases os.fs.tree.inodes desc.ino with
          | none => strip_asm_simp
          | some inode => cases inode with | mk _ content => cases content <;> strip_asm_simp
        | some lim =>
          by_cases hlim : args.a2.toNat + args.a3.toNat > lim
          · simp only [hlim, decide_true, ↓reduceIte]
            cases os.fs.tree.inodes desc.ino with
            | none => strip_asm_simp
            | some inode => cases inode with | mk _ content => cases content <;> strip_asm_simp
          · simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases os.fs.tree.inodes desc.ino with
            | none => strip_asm_simp
            | some inode => cases inode with | mk _ content => cases content <;> strip_asm_simp
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execFchmod; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execFchmodat; strip_asm_solve
  · exact execGetdents64Rel_stripExec bad
  · exact execReadlinkatRel_stripExec bad
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execUtimensat; strip_asm_solve
  · exact relSim_ofFn_asm fun _ _ _ _ => rfl
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execStatx; strip_asm_solve
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execOpenat2; dsimp only; simp only [readCString_stripExec]
      cases readCString m args.a1 with
      | trap _ => strip_asm_simp
      | errno _ => cases os.fs.allocFdFrom 0 <;> strip_asm_simp
      | ok _ => strip_asm_simp

private theorem netTable_stripExec (bad : BitVec 64 → Bool)
    (e : BitVec 64 × Syscall.SyscallRel) (he : e ∈ Syscall.netTable) :
    RelSim bad e.2 := by
  simp only [Syscall.netTable, AsmCore.Syscall.netTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact relSim_ofFn_asm fun abi args m os => by
      unfold AsmCore.execSocket; dsimp only
      cases os.fs.allocFdFrom 0 <;> strip_asm_simp
  · exact execConnectRel_stripExec bad
  · exact execSendtoRel_stripExec bad
  · exact execRecvfromRel_stripExec bad
  · exact relSim_ofFn_asm fun abi args m os => by unfold AsmCore.execSetsockopt; strip_asm_solve
  · exact execGetsockoptRel_stripExec bad
  · exact execShutdownRel_stripExec bad

private theorem execMadviseRel_stripExec (bad : BitVec 64 → Bool) :
    RelSim bad (liftRel AsmCore.execMadviseRel) := by
  intro s sRaw'
  unfold liftRel AsmCore.execMadviseRel
  rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  dsimp only
  have hmadv : AsmCore.execMadvise arm64Abi args (stripExecMem bad s.mem) s.os =
      stripExecResult bad (AsmCore.execMadvise arm64Abi args s.mem s.os) := by
    unfold AsmCore.execMadvise; dsimp only
    simp only [stripExecMem_touchesUnfaultedStack, stripExecMem_allPerm_notFrozen,
      stripExecMem_allPerm_mapped, stripExecMem_canMap, stripExecMem_allAnon,
      stripExecMem_zeroNonFrozen, stripExecMem_madvFreeNonFrozen,
      stripExecResult_retVal, stripExecResult_trap, stripExecResult_ite]
  simp only [stripExecMem_touchesUnfaultedStack, stripExecMem_allPerm_notFrozen,
    stripExecMem_allPerm_mapped, stripExecMem_canMap,
    stripExecMem_allPerm_r, stripExecMem_allPerm_w, stripExecMem_allMetaReadable,
    hmadv, stripExecResult_retVal, stripExecResult_trap, applySyscallResult_stripExec]
  relSim_solve

private theorem execPrctlRel_stripExec (bad : BitVec 64 → Bool) :
    RelSim bad (liftRel AsmCore.execPrctlRel) := by
  intro s sRaw'
  unfold liftRel AsmCore.execPrctlRel
  rw [arm64Args_stripExec, stripExecState_mem, stripExecState_os]
  generalize arm64Args s = args
  dsimp only
  simp only [stripExecMem_allPerm_notFrozen, stripExecMem_allPerm_mapped, stripExecMem_canMap,
    stripExecMem_allAnon, readAnonVmaNameAux_stripExec,
    stripExecResult_retVal, stripExecResult_trap, applySyscallResult_stripExec]
  refine relSim_ite relSim_eq (relSim_ite relSim_eq (relSim_ite (by relSim_solve) ?_))
  cases AsmCore.readAnonVmaNameAux s.mem args.a4 AsmCore.ANON_VMA_NAME_MAX_LEN [] <;>
    dsimp only <;> relSim_solve

private theorem allocTable_eq :
    Syscall.allocTable =
      [(SYS_BRK,      liftRel (AsmCore.SyscallHandlerRel.ofFn AsmCore.execBrk)),
       (SYS_MUNMAP,   liftRel (AsmCore.SyscallHandlerRel.ofFn AsmCore.execMunmap)),
       (SYS_MREMAP,   liftRel AsmCore.execMremapRel),
       (SYS_MMAP,     liftRel AsmCore.execMmapRel),
       (SYS_MPROTECT, SvcRel.ofFn execMprotect),
       (SYS_MADVISE,  liftRel AsmCore.execMadviseRel)] := rfl

private theorem standardTable_stripExec (bad : BitVec 64 → Bool)
    (e : BitVec 64 × Syscall.SyscallRel) (he : e ∈ Syscall.standardTable) :
    RelSim bad e.2 ∨ e.2 = SvcRel.ofFn execMprotect := by
  simp only [Syscall.standardTable, List.mem_append, or_assoc] at he
  rcases he with he | he | he | he | he | he | he | he | he | he
  · exact Or.inl (stdioTable_stripExec bad e he)
  · exact Or.inl (fileIoOnlyTable_stripExec bad e he)
  · simp only [Syscall.pollTable, AsmCore.Syscall.pollTable,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; exact Or.inl (execPpollRel_stripExec bad)
  · exact Or.inl (eventpollTable_stripExec bad e he)
  · rw [allocTable_eq] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · strip_ofFn_asm AsmCore.execBrk
    · strip_ofFn_asm AsmCore.execMunmap
    · exact Or.inl fun s sRaw' => by
        unfold liftRel AsmCore.execMremapRel; dsimp only
        simp only [stripExecState_readReg64, stripExecState_mem, stripExecState_os,
          stripExecMem_canMap, stripExecMem_allPerm_notFrozen, stripExecMem_allPerm_rw,
          stripExecMem_allAnon, stripExecMem_unmapNonFrozen, stripExecMem_remapRw,
          stripExecMem_countDataRw, validMmapAddr_asm_stripExec,
          stripExecResult_retVal, stripExecResult_trap, stripExecResult_oom, applySyscallResult_stripExec]
        relSim_solve
        · by_cases hc : pageAlignUp (s.readReg64 Reg.x2).toNat ≤
              s.os.physMemAvail + pageAlignUp (s.readReg64 Reg.x1).toNat <;>
            (simp only [hc, decide_true, decide_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, applySyscallResult_stripExec]; exact relSim_eq)
        · relSim_solve
    · exact Or.inl fun s sRaw' => by
        unfold liftRel AsmCore.execMmapRel; dsimp only
        simp only [stripExecState_mem, stripExecState_os,
          stripExecMem_canMap, stripExecMem_allPerm_notFrozen,
          stripExecMem_countPerm_mapped, stripExecMem_countDataRw, stripExecMem_countRw,
          stripExecMem_unmapNonFrozen, stripExecResult_retVal, stripExecResult_trap,
          stripExecResult_oom, execMmapAt_asm_stripExec, validMmapAddr_asm_stripExec,
          applySyscallResult_stripExec]
        relSim_solve
    · exact Or.inr rfl
    · exact Or.inl (execMadviseRel_stripExec bad)
  · simp only [Syscall.signalsTable, AsmCore.Syscall.signalsTable,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · strip_ofFn_asm AsmCore.execTkill
    · strip_ofFn_asm AsmCore.execTgkill
    · strip_ofFn_asm AsmCore.execSigaltstack
    · strip_ofFn_asm AsmCore.execRtSigaction
    · exact Or.inl (relSim_ofFn_asm fun abi args m os => by
        unfold AsmCore.execRtSigprocmask; dsimp only
        simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide, stripExecMem_read64,
          stripExecMem_allPerm_r, stripExecMem_canRead, stripExecMem_canWrite, stripExecMem_writeBytes]
        have hpair : ∀ (c1 c2 : Prop) (a b : Memory) (x y z : BitVec 64),
            (canonIte c1 (stripExecMem bad a, x) (canonIte c2 (stripExecMem bad a, y) (stripExecMem bad b, z))).1 =
              stripExecMem bad (canonIte c1 (a, x) (canonIte c2 (a, y) (b, z))).1 ∧
            (canonIte c1 (stripExecMem bad a, x) (canonIte c2 (stripExecMem bad a, y) (stripExecMem bad b, z))).2 =
              (canonIte c1 (a, x) (canonIte c2 (a, y) (b, z))).2 := fun c1 c2 _ _ _ _ _ => by
          unfold canonIte; split
          · exact ⟨rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl⟩
        have hp := hpair ((args.a2 == 0#64) = true)
          ((!canonDecide (args.a2.toNat + 8 ≤ abi.userVaLimit.toNat) || !m.canWrite args.a2 8) = true)
          m (m.writeBytes args.a2 (leBytes64 os.sigMask)) 0#64 EFAULT_RET 0#64
        rw [hp.1, hp.2]; simp only [stripExecResult_retVal, stripExecResult_trap, stripExecResult_mk, stripExecResult_canonIte])
  · simp only [Syscall.timeTable, AsmCore.Syscall.timeTable,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    relSim_rw_simple liftRel AsmCore.execClockGettimeRel
  · simp only [Syscall.randomTable, AsmCore.Syscall.randomTable,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    relSim_rw_simple liftRel AsmCore.execGetrandomRel
  · simp only [Syscall.miscTable, AsmCore.Syscall.miscTable,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (relSim_ofFn_asm fun _ _ _ _ => rfl)
    · strip_ofFn_asm AsmCore.execFutex
    · relSim_rw_simple liftRel AsmCore.execSchedGetaffinityRel
    · exact Or.inl (relSim_ofFn_asm fun _ _ _ _ => rfl)
    · exact Or.inl (execPrctlRel_stripExec bad)
    · exact Or.inl (relSim_ofFn_asm fun _ _ _ _ => rfl)
    · exact Or.inl (relSim_ofFn_asm fun _ _ _ _ => rfl)
  · exact Or.inl (netTable_stripExec bad e he)

private theorem standard_stripExec_fwd (bad : BitVec 64 → Bool) {s sRaw : State}
    (h : Syscall.standard s sRaw) (hbf : BadFrozen bad s.mem) :
    Syscall.standard (stripExecState bad s) (stripExecState bad sRaw) ∨
    (∃ sRaw', Syscall.standard (stripExecState bad s) sRaw' ∧
      sRaw'.status = .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory") ∨
    sRaw.status = .Exception "mprotect on frozen memory" := by
  unfold Syscall.standard Syscall.dispatch at h ⊢
  rw [stripExecState_readReg64]
  cases hf : Syscall.standardTable.find? (·.1 == s.readReg64 Reg.x8) with
  | none => rw [hf] at h; exact Or.inl (by rw [h]; rfl)
  | some p =>
    rw [hf] at h; dsimp only at h ⊢
    rcases standardTable_stripExec bad p (List.mem_of_find?_eq_some hf) with hsim | hmp
    · exact Or.inl ((hsim s (stripExecState bad sRaw)).mpr ⟨sRaw, h, rfl⟩)
    · rw [hmp] at h ⊢
      rcases execMprotect_stripExec bad s hbf with heq | hex | hfr
      · exact Or.inl (by unfold SvcRel.ofFn at h ⊢; rw [h, heq])
      · exact Or.inr (Or.inl ⟨execMprotect (stripExecState bad s), rfl, hex⟩)
      · exact Or.inr (Or.inr (by unfold SvcRel.ofFn at h; rw [h]; exact hfr))

/-! ### `NoWeirdExec` Preservation across `Syscall.standard` and `Step Program.pureMem` -/

private theorem noWeirdExec_of_perm_eq {m m' : Memory} (h : ∀ a, m'.perm a = m.perm a)
    (hnw : NoWeirdExec m) : NoWeirdExec m' :=
  fun a hx => by rw [h a] at hx ⊢; exact hnw a hx

private theorem noWeirdExec_ite {c : Prop} [Decidable c] {m1 m2 : Memory}
    (h1 : NoWeirdExec m1) (h2 : NoWeirdExec m2) : NoWeirdExec (if c then m1 else m2) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem noWeirdExec_mapZero {m : Memory} (base : BitVec 64) (len : Nat) (hnw : NoWeirdExec m) :
    NoWeirdExec (m.mapZero base len) := by
  intro a hx; unfold Mem.perm Mem.mapZero at hx ⊢; dsimp only at hx ⊢
  by_cases h : (decide ((a - base).toNat < len) && !(m.perm a).mapped) = true
  · simp only [h, ↓reduceIte] at hx; cases hx
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx ⊢; exact hnw a hx

private theorem noWeirdExec_unmapNonFrozen {m : Memory} (base : BitVec 64) (len : Nat) (hnw : NoWeirdExec m) :
    NoWeirdExec (m.unmapNonFrozen base len) := by
  intro a hx; unfold Mem.perm Mem.unmapNonFrozen at hx ⊢; dsimp only at hx ⊢
  by_cases h : (decide ((a - base).toNat < len) && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte] at hx; cases hx
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx ⊢; exact hnw a hx

private theorem noWeirdExec_setPermNonFrozen {m : Memory} (base : BitVec 64) (len : Nat)
    {p : Perm} (hpx : p.x = false) (hnw : NoWeirdExec m) :
    NoWeirdExec (m.setPermNonFrozen base len p) := by
  intro a hx; unfold Mem.perm Mem.setPermNonFrozen at hx ⊢; dsimp only at hx ⊢
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte, hpx] at hx; cases hx
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx ⊢; exact hnw a hx

private theorem noWeirdExec_setPermNonFrozen_rx {m : Memory} (base : BitVec 64) (len : Nat)
    (hnw : NoWeirdExec m) :
    NoWeirdExec (m.setPermNonFrozen base len Perm.rx) := by
  intro a hx; unfold Mem.perm Mem.setPermNonFrozen at hx ⊢; dsimp only at hx ⊢
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx ⊢; exact hnw a hx

private theorem noWeirdExec_zeroNonFrozen {m : Memory} (base : BitVec 64) (len : Nat) (hnw : NoWeirdExec m) :
    NoWeirdExec (m.zeroNonFrozen base len) :=
  noWeirdExec_of_perm_eq (fun a => by
    conv => lhs; unfold Mem.perm Mem.zeroNonFrozen; dsimp only
    by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
    · simp only [h, ↓reduceIte]; cases m.perm a <;> rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl) hnw

private theorem noWeirdExec_madvFreeNonFrozen {m : Memory} (base : BitVec 64) (len : Nat) (hnw : NoWeirdExec m) :
    NoWeirdExec (m.madvFreeNonFrozen base len) :=
  noWeirdExec_of_perm_eq (fun a => by
    conv => lhs; unfold Mem.perm Mem.madvFreeNonFrozen; dsimp only
    by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
    · simp only [h, ↓reduceIte]; cases m.perm a <;> rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl) hnw

private theorem noWeirdExec_remapRw {m : Memory} (ob : BitVec 64) (os : Nat) (nb : BitVec 64) (ns : Nat)
    (hnw : NoWeirdExec m) : NoWeirdExec (m.remapRw ob os nb ns) := by
  intro a hx; unfold Mem.perm Mem.remapRw at hx ⊢; dsimp only at hx ⊢
  by_cases hf : (m.perm a).frozen = true
  · simp only [hf, ↓reduceIte] at hx ⊢; exact hnw a hx
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    by_cases hnew : (a - nb).toNat < ns
    · simp only [hnew, ↓reduceIte] at hx; cases hx
    · simp only [hnew, ↓reduceIte] at hx ⊢
      by_cases hold : (a - ob).toNat < os
      · simp only [hold, ↓reduceIte] at hx; cases hx
      · simp only [hold, ↓reduceIte] at hx ⊢; exact hnw a hx

private theorem perm_write16_eq (m : Memory) (addr : BitVec 64) (v : BitVec 16) (a : BitVec 64) :
    (m.write16 addr v).perm a = m.perm a := by
  simp [Mem.write16, perm_write8_eq]

private theorem writePollRevents_perm_eq (m : Memory) (ufds : BitVec 64) (revs : List (BitVec 16))
    (a : BitVec 64) : (writePollRevents m ufds revs).perm a = m.perm a := by
  induction revs generalizing m ufds with
  | nil => rfl
  | cons _ _ ih => simp only [writePollRevents, ih, perm_write16_eq]

private theorem evalPpollEntries_perm_eq (fs : FsState) (ufds : BitVec 64) :
    ∀ (rem idx count : Nat) (m m' : Memory) (c : Nat),
      evalPpollEntries fs m ufds rem idx count = some (m', c) → ∀ a, m'.perm a = m.perm a
  | 0, _, _, _, _, _, h, _ => by cases h; rfl
  | rem + 1, _, _, _, _, _, h, a => by
    unfold evalPpollEntries at h; dsimp only at h
    split at h
    · rw [evalPpollEntries_perm_eq fs ufds rem _ _ _ _ _ h a, perm_write16_eq]
    · split at h
      · cases h
      · split at h
        · split at h
          · rw [evalPpollEntries_perm_eq fs ufds rem _ _ _ _ _ h a, perm_write16_eq]
          · cases h
        · split at h
          · rw [evalPpollEntries_perm_eq fs ufds rem _ _ _ _ _ h a, perm_write16_eq]
          · cases h

private theorem noWeirdExec_writeBytes {m : Memory} (addr : BitVec 64) (bs : List (BitVec 8))
    (hnw : NoWeirdExec m) : NoWeirdExec (m.writeBytes addr bs) :=
  noWeirdExec_of_perm_eq (perm_writeBytes_eq m addr bs) hnw

private theorem noWeirdExec_writePollRevents {m : Memory} (ufds : BitVec 64) (revs : List (BitVec 16))
    (hnw : NoWeirdExec m) : NoWeirdExec (writePollRevents m ufds revs) :=
  noWeirdExec_of_perm_eq (writePollRevents_perm_eq m ufds revs) hnw

private theorem writeEpollEvent_perm_eq (abi : SyscallAbi) (m : Memory) (ptr : BitVec 64)
    (ev : AsmCore.EpollEvent) (a : BitVec 64) :
    (AsmCore.writeEpollEvent abi m ptr ev).perm a = m.perm a := by
  unfold AsmCore.writeEpollEvent
  rw [Mem.write64, perm_write8_eq, perm_write8_eq, perm_write8_eq, perm_write8_eq,
      perm_write8_eq, perm_write8_eq, perm_write8_eq, perm_write8_eq,
      Mem.write32, perm_write8_eq, perm_write8_eq, perm_write8_eq, perm_write8_eq]

private theorem writeEpollEvents_perm_eq (abi : SyscallAbi) :
    ∀ (evs : List AsmCore.EpollEvent) (m : Memory) (ptr : BitVec 64) (a : BitVec 64),
      (AsmCore.writeEpollEvents abi m ptr evs).perm a = m.perm a
  | [], _, _, _ => rfl
  | ev :: rest, m, ptr, a => by
    unfold AsmCore.writeEpollEvents
    rw [writeEpollEvents_perm_eq abi rest, writeEpollEvent_perm_eq]

private theorem noWeirdExec_writeEpollEvents {abi : SyscallAbi} {m : Memory}
    (ptr : BitVec 64) (evs : List AsmCore.EpollEvent) (hnw : NoWeirdExec m) :
    NoWeirdExec (AsmCore.writeEpollEvents abi m ptr evs) :=
  noWeirdExec_of_perm_eq (writeEpollEvents_perm_eq abi evs m ptr) hnw

@[local simp] private theorem ite_res_mem (c : Prop) {inst : Decidable c} (a b : SyscallResult) :
    (@ite SyscallResult c inst a b).mem = @ite Memory c inst a.mem b.mem := by cases inst <;> rfl
@[local simp] private theorem canonIte_res_mem (p : Prop) (a b : SyscallResult) :
    (canonIte p a b).mem = canonIte p a.mem b.mem := by unfold canonIte; split <;> rfl
@[local simp] private theorem canonIte_mem_perm (p : Prop) (a b : Memory) (x : BitVec 64) :
    (canonIte p a b).perm x = canonIte p (a.perm x) (b.perm x) := by unfold canonIte; split <;> rfl
@[local simp] private theorem option_res_mem {α : Type} (o : Option α) (a : SyscallResult) (f : α → SyscallResult) :
    (match o with | none => a | some v => f v).mem =
      match o with | none => a.mem | some v => (f v).mem := by cases o <;> rfl
@[local simp] private theorem option_mem_perm {α : Type} (o : Option α) (a : Memory) (f : α → Memory) (x : BitVec 64) :
    (match o with | none => a | some v => f v).perm x =
      match o with | none => a.perm x | some v => (f v).perm x := by cases o <;> rfl
@[local simp] private theorem option_const {α β : Type} (o : Option α) (c : β) :
    (match o with | none => c | some _ => c) = c := by cases o <;> rfl
@[local simp] private theorem fsResolve_res_mem {α : Type} (o : FsResolve α)
    (f1 : BitVec 64 → SyscallResult) (f2 : String → SyscallResult) (f3 : α → SyscallResult) :
    (match o with | .errno e => f1 e | .trap msg => f2 msg | .ok v => f3 v).mem =
      match o with | .errno e => (f1 e).mem | .trap msg => (f2 msg).mem | .ok v => (f3 v).mem := by cases o <;> rfl
@[local simp] private theorem fsResolve_mem_perm {α : Type} (o : FsResolve α)
    (f1 : BitVec 64 → Memory) (f2 : String → Memory) (f3 : α → Memory) (x : BitVec 64) :
    (match o with | .errno e => f1 e | .trap msg => f2 msg | .ok v => f3 v).perm x =
      match o with | .errno e => (f1 e).perm x | .trap msg => (f2 msg).perm x | .ok v => (f3 v).perm x := by cases o <;> rfl
@[local simp] private theorem fsResolve_const {α β : Type} (o : FsResolve α) (c : β) :
    (match o with | .errno _ => c | .trap _ => c | .ok _ => c) = c := by cases o <;> rfl
@[local simp] private theorem except_res_mem {ε α : Type} (o : Except ε α)
    (f1 : ε → SyscallResult) (f2 : α → SyscallResult) :
    (match o with | .error e => f1 e | .ok v => f2 v).mem =
      match o with | .error e => (f1 e).mem | .ok v => (f2 v).mem := by cases o <;> rfl
@[local simp] private theorem except_mem_perm {ε α : Type} (o : Except ε α)
    (f1 : ε → Memory) (f2 : α → Memory) (x : BitVec 64) :
    (match o with | .error e => f1 e | .ok v => f2 v).perm x =
      match o with | .error e => (f1 e).perm x | .ok v => (f2 v).perm x := by cases o <;> rfl
@[local simp] private theorem except_const {ε α β : Type} (o : Except ε α) (c : β) :
    (match o with | .error _ => c | .ok _ => c) = c := by cases o <;> rfl
@[local simp] private theorem stdioKind_res_mem (o : AsmCore.StdioKind) (a b c : SyscallResult) :
    (match o with | .pipe => a | .tty => b | .regFile => c).mem =
      match o with | .pipe => a.mem | .tty => b.mem | .regFile => c.mem := by cases o <;> rfl
@[local simp] private theorem stdioKind_mem_perm (o : AsmCore.StdioKind) (a b c : Memory) (x : BitVec 64) :
    (match o with | .pipe => a | .tty => b | .regFile => c).perm x =
      match o with | .pipe => a.perm x | .tty => b.perm x | .regFile => c.perm x := by cases o <;> rfl
@[local simp] private theorem stdioKind_const {β : Type} (o : AsmCore.StdioKind) (c : β) :
    (match o with | .pipe => c | .tty => c | .regFile => c) = c := by cases o <;> rfl
@[local simp] private theorem list_res_mem {α : Type} (o : List α) (a : SyscallResult) (f : α → List α → SyscallResult) :
    (match o with | [] => a | h :: t => f h t).mem =
      match o with | [] => a.mem | h :: t => (f h t).mem := by cases o <;> rfl
@[local simp] private theorem list_mem_perm {α : Type} (o : List α) (a : Memory) (f : α → List α → Memory) (x : BitVec 64) :
    (match o with | [] => a | h :: t => f h t).perm x =
      match o with | [] => a.perm x | h :: t => (f h t).perm x := by cases o <;> rfl
@[local simp] private theorem list_const {α β : Type} (o : List α) (c : β) :
    (match o with | [] => c | _ :: _ => c) = c := by cases o <;> rfl
@[local simp] private theorem retVal_mem (m : Memory) (os : LinuxOsState) (v : BitVec 64) : (AsmCore.SyscallResult.retVal m os v).mem = m := rfl
@[local simp] private theorem trap_mem (m : Memory) (os : LinuxOsState) (msg : String) : (AsmCore.SyscallResult.trap m os msg).mem = m := rfl
@[local simp] private theorem halt_mem (m : Memory) (os : LinuxOsState) (st : ExecStatus) : (AsmCore.SyscallResult.halt m os st).mem = m := rfl
@[local simp] private theorem oom_mem (m : Memory) (os : LinuxOsState) : (AsmCore.SyscallResult.oom m os).mem = m := rfl
@[local simp] private theorem fsizeExceededResult_mem (m : Memory) (os : LinuxOsState) :
    (AsmCore.fsizeExceededResult m os).mem = m := by
  unfold AsmCore.fsizeExceededResult; dsimp only; split
  · rfl
  · split <;> rfl
@[local simp] private theorem applyOpenVerdict_asm_mem (m : Memory) (os : LinuxOsState) (v : OpenVerdict) :
    (AsmCore.applyOpenVerdict m os v).mem = m := by
  cases v with | opened _ _ ch => cases ch <;> rfl | errno _ | trap _ => rfl

local macro "perm_asm_simp" : tactic =>
  `(tactic| simp only [↓ite_eq_canonIte, ↓decide_eq_canonDecide,
    match_canonIte_option, match_option_option, match_canonIte_except, match_option_except,
    canonIte_res_mem, canonIte_mem_perm, option_res_mem, option_mem_perm,
    fsResolve_res_mem, fsResolve_mem_perm, except_res_mem, except_mem_perm,
    stdioKind_res_mem, stdioKind_mem_perm, list_res_mem, list_mem_perm,
    retVal_mem, trap_mem, halt_mem, oom_mem, fsizeExceededResult_mem,
    applyOpenVerdict_asm_mem, perm_writeBytes_eq, perm_write16_eq, writePollRevents_perm_eq,
    canonIte_self, option_const, fsResolve_const, except_const, stdioKind_const, list_const])

private theorem perm_canonIte_congr {p : Prop} {a b c : Option Perm}
    (ha : a = c) (hb : b = c) : canonIte p a b = c := by
  rw [ha, hb, canonIte_self]

local macro "perm_asm_solve" : tactic =>
  `(tactic| (try dsimp only; try perm_asm_simp; repeat (first | rfl | (refine perm_canonIte_congr ?_ ?_) | (split <;> try perm_asm_simp))))

private theorem execIovLoop_preserves_noWeirdExec {step : SyscallHandler}
    (hstep : ∀ abi args m os, NoWeirdExec m → NoWeirdExec (step abi args m os).mem)
    (abi : SyscallAbi) (args : SyscallArgs) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (m : Memory) (os : LinuxOsState) (acc : Nat),
      NoWeirdExec m → NoWeirdExec (execIovLoop step abi args m os acc segs).mem
  | [], _, _, _, hnw => hnw
  | (base, len) :: rest, m, os, acc, hnw => by
    unfold execIovLoop; dsimp only
    have hnw1 := hstep abi { args with a1 := base, a2 := len } m os hnw
    generalize step abi { args with a1 := base, a2 := len } m os = r at hnw1 ⊢
    cases r.status with
    | Running =>
      dsimp only
      by_cases h1 : r.ret.slt 0#64 = true
      · simp only [h1, ↓reduceIte, ite_res_mem, retVal_mem, trap_mem, ite_self]; exact hnw1
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : r.ret.toNat < len.toNat
        · simp only [h2, ↓reduceIte, retVal_mem]; exact hnw1
        · simp only [h2, ↓reduceIte]; exact execIovLoop_preserves_noWeirdExec hstep abi args rest r.mem r.os _ hnw1
    | _ => exact hnw1

private theorem execEventfdRead_perm_eq (abi : SyscallAbi) (buf count fd : BitVec 64)
    (desc : FdEntry) (efd : EventfdDesc) (m : Memory) (os : LinuxOsState) (a : BitVec 64) :
    (AsmCore.execEventfdRead abi buf count fd desc efd m os).mem.perm a = m.perm a := by
  unfold AsmCore.execEventfdRead; perm_asm_solve

private theorem execEventfdWrite_perm_eq (abi : SyscallAbi) (buf count fd : BitVec 64)
    (desc : FdEntry) (efd : EventfdDesc) (m : Memory) (os : LinuxOsState) (a : BitVec 64) :
    (AsmCore.execEventfdWrite abi buf count fd desc efd m os).mem.perm a = m.perm a := by
  unfold AsmCore.execEventfdWrite; perm_asm_solve

private theorem execRead_asm_noWeirdExec (abi : SyscallAbi) (args : SyscallArgs)
    (m : Memory) (os : LinuxOsState) (hnw : NoWeirdExec m) :
    NoWeirdExec (AsmCore.execRead abi args m os).mem :=
  noWeirdExec_of_perm_eq (fun a => by
    unfold AsmCore.execRead; dsimp only
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨fd, desc⟩; dsimp only
      cases desc.kind with
      | eventfd efd =>
        dsimp only
        simp only [show (FdKind.eventfd efd == FdKind.oPath) = false from rfl,
          show (FdKind.eventfd efd == FdKind.localDir) = false from rfl,
          show (FdKind.eventfd efd == FdKind.localFile) = false from rfl,
          show (FdKind.eventfd efd == FdKind.memfd) = false from rfl,
          show (FdKind.eventfd efd == FdKind.stdio) = false from rfl,
          Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte, execEventfdRead_perm_eq]
      | _ => perm_asm_solve) hnw

private theorem execWriteCommon_asm_noWeirdExec (abi : SyscallAbi) (args : SyscallArgs)
    (m : Memory) (os : LinuxOsState) (usePos : Bool) (hnw : NoWeirdExec m) :
    NoWeirdExec (AsmCore.execWriteCommon abi args m os usePos).mem :=
  noWeirdExec_of_perm_eq (fun a => by
    unfold AsmCore.execWriteCommon; dsimp only
    cases os.fs.lookupFdSlot (args.a0.truncate 32) with
    | errno _ | trap _ => perm_asm_simp
    | ok p =>
      rcases p with ⟨fd32, slot, ofd⟩; dsimp only
      generalize AsmCore.FdEntry.ofSlotOfd slot ofd = desc
      cases desc.kind with
      | eventfd efd =>
        dsimp only
        simp only [show (FdKind.eventfd efd == FdKind.oPath) = false from rfl,
          show (FdKind.eventfd efd == FdKind.stdio) = false from rfl,
          show (FdKind.eventfd efd == FdKind.localDir) = false from rfl,
          show (FdKind.eventfd efd == FdKind.devUrandom) = false from rfl,
          show (FdKind.eventfd efd == FdKind.localFile) = false from rfl,
          show (FdKind.eventfd efd == FdKind.memfd) = false from rfl,
          Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        repeat (first | split | exact execEventfdWrite_perm_eq .. | rfl)
      | _ =>
        cases os.fs.stdioKindOfSlot fd32 slot ofd <;> cases os.fs.stdioOutputStream? fd32 slot <;> cases os.rlimits.rlimFsize with
        | none => perm_asm_simp
        | some lim =>
          cases os.fs.tree.inodes desc.ino with
          | none =>
            by_cases hlim : (if desc.append = true then 0 else if usePos = true then args.a3.toNat else desc.offset) ≥ lim
            · simp only [hlim, decide_true, ↓reduceIte]; perm_asm_simp
            · simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte]; perm_asm_simp
          | some inode =>
            by_cases hlim : (if desc.append = true then inode.content.size else if usePos = true then args.a3.toNat else desc.offset) ≥ lim
            · simp only [hlim, decide_true, ↓reduceIte]; perm_asm_simp
            · simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte]; perm_asm_simp) hnw

private theorem readIovecs_error_mem (m : Memory) (os : LinuxOsState) :
    ∀ (k : Nat) (v : BitVec 64) (e : SyscallResult), readIovecs m os v k = .error e → e.mem = m
  | 0, _, _, h => by cases h
  | k + 1, _, _, h => by
    unfold readIovecs at h; dsimp only at h
    repeat (split at h; · cases h; rfl)
    cases hrec : readIovecs m os (_ + 16#64) k with
    | error _ => rw [hrec] at h; cases h; exact readIovecs_error_mem m os k _ _ hrec
    | ok _ => rw [hrec] at h; cases h

private theorem noWeirdExec_res_ite {c : Prop} [Decidable c] {r1 r2 : SyscallResult}
    (h1 : NoWeirdExec r1.mem) (h2 : NoWeirdExec r2.mem) :
    NoWeirdExec (if c then r1 else r2).mem := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem execRwvCommon_asm_noWeirdExec {step : SyscallHandler}
    (hstep : ∀ abi args m os, NoWeirdExec m → NoWeirdExec (step abi args m os).mem)
    (isRead : Bool) (abi : SyscallAbi) (args : SyscallArgs) (m : Memory) (os : LinuxOsState)
    (hnw : NoWeirdExec m) : NoWeirdExec (execRwvCommon step isRead abi args m os).mem := by
  unfold execRwvCommon; dsimp only
  apply noWeirdExec_res_ite
  · repeat (first | exact hnw | apply noWeirdExec_res_ite)
    cases hread : readIovecs m os args.a1 (args.a2.truncate 32).toNat with
    | error _ => rw [readIovecs_error_mem m os _ _ _ hread]; exact hnw
    | ok _ => repeat (first | exact hnw | apply noWeirdExec_res_ite)
  · cases (step abi { args with a1 := 0#64, a2 := 0#64 } m os).status with
    | Running =>
      dsimp only
      cases hread : readIovecs m os args.a1 (args.a2.truncate 32).toNat with
      | error _ => simp only [ite_res_mem, retVal_mem, readIovecs_error_mem m os _ _ _ hread, ite_self]; exact hnw
      | ok segs =>
        repeat (first | exact hnw | apply noWeirdExec_res_ite)
        cases os.fs.lookupFd (args.a0.truncate 32) with
        | errno _ | trap _ => exact hnw
        | ok _ =>
          dsimp only
          repeat (first | exact hnw | apply noWeirdExec_res_ite)
          · cases os.rlimits.rlimFsize with
            | none => exact execIovLoop_preserves_noWeirdExec hstep abi args segs m os 0 hnw
            | some _ =>
              dsimp only
              exact noWeirdExec_res_ite (by rw [fsizeExceededResult_mem]; exact hnw)
                (execIovLoop_preserves_noWeirdExec hstep abi args _ m os 0 hnw)
          · exact execIovLoop_preserves_noWeirdExec hstep abi args segs m os 0 hnw
    | _ => exact hnw

private theorem execMmapAt_asm_noWeirdExec (m : Memory) (os : LinuxOsState) (base : BitVec 64)
    (size : Nat) (prot : BitVec 64) (baseMem : Memory) (reclaimed oldMapped oldData : Nat)
    (hnw : NoWeirdExec m) (hnwB : NoWeirdExec baseMem) :
    NoWeirdExec (AsmCore.execMmapAt m os base size prot baseMem reclaimed oldMapped oldData).mem := by
  unfold AsmCore.execMmapAt; dsimp only
  repeat (first | exact hnw | exact noWeirdExec_mapZero base size hnwB |
    exact noWeirdExec_setPermNonFrozen base size rfl (noWeirdExec_mapZero base size hnwB) | split)

private theorem ite_elim_imp {c : Prop} [Decidable c] {A B P : Prop}
    (h : if c then A else B) (h1 : A → P) (h2 : B → P) : P := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h; exact h1 h; exact h2 h

local macro "nwe_sys_solve" hnw:ident : tactic =>
  `(tactic| (
    simp only [ite_res_mem, retVal_mem, trap_mem, oom_mem, halt_mem]
    repeat (first
      | apply noWeirdExec_ite
      | with_reducible exact $hnw
      | with_reducible exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) $hnw
      | with_reducible exact noWeirdExec_unmapNonFrozen _ _ $hnw
      | with_reducible exact noWeirdExec_mapZero _ _ $hnw
      | with_reducible exact noWeirdExec_setPermNonFrozen _ _ rfl $hnw
      | with_reducible exact noWeirdExec_zeroNonFrozen _ _ $hnw
      | with_reducible exact noWeirdExec_madvFreeNonFrozen _ _ $hnw)))

private theorem nwe_ofFn {f : State → State} {s sRaw : State}
    (hf : NoWeirdExec (f s).mem) (heq : SvcRel.ofFn f s sRaw) : NoWeirdExec sRaw.mem := by
  unfold SvcRel.ofFn at heq; rw [heq]; exact hf

private theorem nwe_ofFn_asm {fn : AsmCore.SyscallHandler} {s sRaw : State}
    (hf : NoWeirdExec (fn arm64Abi (arm64Args s) s.mem s.os).mem)
    (heq : liftRel (AsmCore.SyscallHandlerRel.ofFn fn) s sRaw) : NoWeirdExec sRaw.mem := by
  unfold liftRel AsmCore.SyscallHandlerRel.ofFn at heq; rw [heq]; exact hf

local macro "nwe_ofFn_perm" fn:ident h:ident hnw:ident : tactic =>
  `(tactic| exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by unfold $fn; perm_asm_solve) $hnw) $h)

private theorem or_elim_nwe {A B P : Prop} (h : A ∨ B) (h1 : A → P) (h2 : B → P) : P := h.elim h1 h2
private theorem exists_elim_nwe {α : Type _} {A : α → Prop} {P : Prop} (h : ∃ x, A x)
    (h1 : ∀ x, A x → P) : P := let ⟨x, hx⟩ := h; h1 x hx
private theorem and_elim_nwe {A B P : Prop} (h : A ∧ B) (h1 : B → P) : P := h1 h.2

local macro "rel_nwe_solve" h:ident hnw:ident : tactic =>
  `(tactic| (have h_rel := $h; repeat (first
      | (rw [h_rel]; exact $hnw)
      | (rw [h_rel]; exact noWeirdExec_writeBytes _ _ $hnw)
      | (rw [h_rel]; exact noWeirdExec_writeBytes _ _ (noWeirdExec_writeBytes _ _ $hnw))
      | (rw [h_rel]; exact noWeirdExec_writePollRevents _ _ $hnw)
      | (rw [h_rel]; exact noWeirdExec_writeBytes _ _ (noWeirdExec_writePollRevents _ _ $hnw))
      | (rw [h_rel]; exact noWeirdExec_ite (noWeirdExec_writeBytes _ _ (noWeirdExec_writeBytes _ _ $hnw)) (noWeirdExec_writeBytes _ _ $hnw))
      | (rw [h_rel]; exact noWeirdExec_ite (noWeirdExec_writeBytes _ _ (noWeirdExec_writeBytes _ _ (noWeirdExec_writeBytes _ _ $hnw))) (noWeirdExec_writeBytes _ _ (noWeirdExec_writeBytes _ _ $hnw)))
      | (refine ite_elim_imp h_rel (fun h_rel => ?_) (fun h_rel => ?_))
      | (refine or_elim_nwe h_rel (fun h_rel => ?_) (fun h_rel => ?_))
      | (refine exists_elim_nwe h_rel (fun _ h_rel => ?_))
      | (refine and_elim_nwe h_rel (fun h_rel => ?_))
      | (split at h_rel))))

private theorem execReadRel_noWeirdExec {s sRaw : State}
    (h : execReadRel s sRaw) (hnw : NoWeirdExec s.mem) : NoWeirdExec sRaw.mem := by
  unfold execReadRel AsmCore.execReadRel at h; dsimp only at h
  cases hfd : s.os.fs.lookupFd ((arm64Args s).a0.truncate 32) with
  | errno _ | trap _ =>
    rw [hfd] at h; dsimp only at h
    rw [h]; exact execRead_asm_noWeirdExec arm64Abi (arm64Args s) s.mem s.os hnw
  | ok p =>
    rcases p with ⟨fd, desc⟩; rw [hfd] at h; dsimp only at h
    by_cases hu : (desc.kind == .devUrandom) = true
    · simp only [hu, ↓reduceIte] at h
      unfold AsmCore.execDevUrandomReadRel at h; dsimp only at h
      rel_nwe_solve h hnw
    · simp only [hu] at h
      rw [h]; exact execRead_asm_noWeirdExec arm64Abi (arm64Args s) s.mem s.os hnw

private theorem standard_nwe_stdio {s sRaw : State} {p : BitVec 64 × Syscall.SyscallRel}
    (he : p ∈ Syscall.stdioTable) (h : p.2 s sRaw) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec sRaw.mem := by
  simp only [Syscall.stdioTable, AsmCore.Syscall.stdioTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact execReadRel_noWeirdExec h hnw
  · exact nwe_ofFn_asm (execWriteCommon_asm_noWeirdExec arm64Abi (arm64Args s) s.mem s.os false hnw) h
  · exact nwe_ofFn_asm (execRwvCommon_asm_noWeirdExec execRead_asm_noWeirdExec true arm64Abi (arm64Args s) s.mem s.os hnw) h
  · exact nwe_ofFn_asm (execRwvCommon_asm_noWeirdExec (fun abi args m os => execWriteCommon_asm_noWeirdExec abi args m os false) false arm64Abi (arm64Args s) s.mem s.os hnw) h
  · exact nwe_ofFn_asm hnw h
  · exact nwe_ofFn_asm hnw h

private theorem standard_nwe_fileIo {s sRaw : State} {p : BitVec 64 × Syscall.SyscallRel}
    (he : p ∈ Syscall.fileIoOnlyTable) (h : p.2 s sRaw) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec sRaw.mem := by
  simp only [Syscall.fileIoOnlyTable, AsmCore.Syscall.fileIoOnlyTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · nwe_ofFn_perm AsmCore.execFcntl h hnw
  · nwe_ofFn_perm AsmCore.execIoctl h hnw
  · nwe_ofFn_perm AsmCore.execUnlinkat h hnw
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by unfold AsmCore.execRenameat AsmCore.execRenameatCommon; perm_asm_solve) hnw) h
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by
      generalize arm64Args s = args
      unfold AsmCore.execFtruncate; dsimp only
      cases s.os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ | trap _ => perm_asm_simp
      | ok p =>
        rcases p with ⟨fd, desc⟩; dsimp only
        cases s.os.fs.stdioKindOf fd desc <;> cases s.os.rlimits.rlimFsize with
        | none =>
          cases s.os.fs.tree.inodes desc.ino with
          | none => perm_asm_simp
          | some inode => cases inode with | mk _ content => cases content <;> perm_asm_simp
        | some lim =>
          by_cases h2 : args.a1.toNat > lim
          · simp only [h2, decide_true, ↓reduceIte]
            cases s.os.fs.tree.inodes desc.ino with
            | none =>
              by_cases h1 : 0 < args.a1.toNat
              · simp only [h1, decide_true, ↓reduceIte]; perm_asm_simp
              · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; perm_asm_simp
            | some inode =>
              cases inode with
              | mk _ content =>
                by_cases h1 : content.size < args.a1.toNat
                · simp only [h1, decide_true, ↓reduceIte]; cases content <;> perm_asm_simp
                · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; cases content <;> perm_asm_simp
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases s.os.fs.tree.inodes desc.ino with
            | none => perm_asm_simp
            | some inode => cases inode with | mk _ content => cases content <;> perm_asm_simp) hnw) h
  · nwe_ofFn_perm AsmCore.execFchdir h hnw
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by
      generalize arm64Args s = args
      unfold AsmCore.execOpenat; dsimp only
      cases AsmCore.checkOpenFlags arm64Abi (args.a2.truncate 32) with
      | some _ => perm_asm_simp
      | none =>
        cases readCString s.mem args.a1 with
        | trap _ => rfl
        | errno _ => cases s.os.fs.allocFdFrom 0 <;> rfl
        | ok _ => perm_asm_simp) hnw) h
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by
      generalize arm64Args s = args
      unfold AsmCore.execClose
      cases s.os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ | trap _ => rfl
      | ok p => rcases p with ⟨fd, desc⟩; dsimp only; cases desc.kind <;> rfl) hnw) h
  · nwe_ofFn_perm AsmCore.execLseek h hnw
  · dsimp only at h; unfold liftRel AsmCore.execPread64Rel AsmCore.execDevUrandomReadRel at h; dsimp only at h
    rel_nwe_solve h hnw
  · exact nwe_ofFn_asm (execWriteCommon_asm_noWeirdExec arm64Abi (arm64Args s) s.mem s.os true hnw) h
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by unfold AsmCore.execNewfstatat AsmCore.execFstat; perm_asm_solve) hnw) h
  · nwe_ofFn_perm AsmCore.execFstat h hnw
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by
      generalize arm64Args s = args
      unfold AsmCore.execFsync
      cases s.os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ | trap _ => rfl
      | ok p =>
        rcases p with ⟨fd, desc⟩; dsimp only
        cases desc.kind with
        | stdio => cases s.os.fs.stdioKindOf fd desc <;> rfl
        | _ => rfl) hnw) h
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by unfold AsmCore.execRenameat2 AsmCore.execRenameatCommon; perm_asm_solve) hnw) h
  · nwe_ofFn_perm AsmCore.execMkdirat h hnw
  · nwe_ofFn_perm AsmCore.execSymlinkat h hnw
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by
      generalize arm64Args s = args
      unfold AsmCore.execFallocate; dsimp only
      cases s.os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ | trap _ => rfl
      | ok p =>
        rcases p with ⟨fd, desc⟩; dsimp only
        cases s.os.fs.stdioKindOf fd desc <;> cases s.os.rlimits.rlimFsize with
        | none =>
          cases s.os.fs.tree.inodes desc.ino with
          | none => perm_asm_simp
          | some inode => cases inode with | mk _ content => cases content <;> perm_asm_simp
        | some lim =>
          by_cases hlim : args.a2.toNat + args.a3.toNat > lim
          · simp only [hlim, decide_true, ↓reduceIte]
            cases s.os.fs.tree.inodes desc.ino with
            | none => perm_asm_simp
            | some inode => cases inode with | mk _ content => cases content <;> perm_asm_simp
          · simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases s.os.fs.tree.inodes desc.ino with
            | none => perm_asm_simp
            | some inode => cases inode with | mk _ content => cases content <;> perm_asm_simp) hnw) h
  · nwe_ofFn_perm AsmCore.execFchmod h hnw
  · nwe_ofFn_perm AsmCore.execFchmodat h hnw
  · dsimp only at h; unfold liftRel AsmCore.execGetdents64Rel at h; dsimp only at h
    rel_nwe_solve h hnw
  · dsimp only at h; unfold liftRel AsmCore.execReadlinkatRel at h; dsimp only at h
    rel_nwe_solve h hnw
  · nwe_ofFn_perm AsmCore.execUtimensat h hnw
  · exact nwe_ofFn_asm hnw h
  · nwe_ofFn_perm AsmCore.execStatx h hnw
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by
      generalize arm64Args s = args
      unfold AsmCore.execOpenat2; dsimp only
      cases readCString s.mem args.a1 with
      | trap _ => perm_asm_simp
      | errno _ => cases s.os.fs.allocFdFrom 0 <;> perm_asm_simp
      | ok _ => perm_asm_simp) hnw) h

private theorem standard_nwe_poll {s sRaw : State} {p : BitVec 64 × Syscall.SyscallRel}
    (he : p ∈ Syscall.pollTable) (h : p.2 s sRaw) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec sRaw.mem := by
  simp only [Syscall.pollTable, AsmCore.Syscall.pollTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
  dsimp only at h; unfold liftRel at h; generalize arm64Args s = args at h
  unfold AsmCore.execPpollRel at h; dsimp only at h
  cases hpp : evalPpollEntries s.os.fs s.mem args.a0 (args.a1.truncate 32).toNat 0 0 with
  | none =>
    simp only [hpp] at h; rel_nwe_solve h hnw
  | some mc =>
    rcases mc with ⟨m', count⟩
    have hnw' : NoWeirdExec m' :=
      noWeirdExec_of_perm_eq (evalPpollEntries_perm_eq _ _ _ _ _ _ _ _ hpp) hnw
    simp only [hpp] at h
    repeat (first
      | (rw [h]; exact hnw)
      | (rw [h]; exact hnw')
      | (rw [h]; exact noWeirdExec_writeBytes _ _ hnw)
      | (rw [h]; exact noWeirdExec_writePollRevents _ _ hnw)
      | (rw [h]; exact noWeirdExec_writeBytes _ _ (noWeirdExec_writePollRevents _ _ hnw))
      | (refine ite_elim_imp h (fun h => ?_) (fun h => ?_))
      | (refine or_elim_nwe h (fun h => ?_) (fun h => ?_))
      | (refine exists_elim_nwe h (fun _ h => ?_))
      | (refine and_elim_nwe h (fun h => ?_))
      | (split at h))

private theorem standard_nwe_eventpoll {s sRaw : State} {p : BitVec 64 × Syscall.SyscallRel}
    (he : p ∈ Syscall.eventpollTable) (h : p.2 s sRaw) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec sRaw.mem := by
  simp only [Syscall.eventpollTable, AsmCore.Syscall.eventpollTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · refine nwe_ofFn_asm ?_ h
    unfold AsmCore.execEventfd2; dsimp only
    split
    · exact hnw
    · cases s.os.fs.allocFdFrom 0 <;> exact hnw
  · refine nwe_ofFn_asm ?_ h
    unfold AsmCore.execEpollCreate1; dsimp only
    split
    · exact hnw
    · cases s.os.fs.allocFdFrom 0 <;> exact hnw
  · exact nwe_ofFn_asm (by
      unfold AsmCore.execEpollCtl; dsimp only
      cases (if ((arm64Args s).a1.truncate 32 != AsmCore.EPOLL_CTL_DEL) = true then AsmCore.readEpollEvent arm64Abi s.mem (arm64Args s).a3 else .ok {}) with
      | errno _ | trap _ => exact hnw
      | ok ev =>
        cases s.os.fs.lookupFd ((arm64Args s).a0.truncate 32) with
        | errno _ | trap _ => exact hnw
        | ok epP =>
          rcases epP with ⟨epFd, epDesc⟩; dsimp only
          cases epDesc.kind with
          | oPath => exact hnw
          | _ =>
            cases s.os.fs.lookupFd ((arm64Args s).a2.truncate 32) with
            | errno _ | trap _ => exact hnw
            | ok tP =>
              rcases tP with ⟨tFd, tDesc⟩; dsimp only
              cases tDesc.kind <;> dsimp only <;> repeat (first | exact hnw | split)) h
  · dsimp only at h; unfold liftRel AsmCore.execEpollPwaitRel AsmCore.ValidEpollDelivery at h; dsimp only at h
    repeat (first
      | (rw [h]; exact hnw)
      | (rw [h]; exact noWeirdExec_writeEpollEvents _ _ hnw)
      | (refine ite_elim_imp h (fun h => ?_) (fun h => ?_))
      | (refine or_elim_nwe h (fun h => ?_) (fun h => ?_))
      | (refine exists_elim_nwe h (fun _ h => ?_))
      | (refine and_elim_nwe h (fun h => ?_))
      | (split at h))

private theorem standard_nwe_net {s sRaw : State} {p : BitVec 64 × Syscall.SyscallRel}
    (he : p ∈ Syscall.netTable) (h : p.2 s sRaw) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec sRaw.mem := by
  simp only [Syscall.netTable, AsmCore.Syscall.netTable,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nwe_ofFn_asm (noWeirdExec_of_perm_eq (fun a => by
      unfold AsmCore.execSocket; dsimp only
      cases s.os.fs.allocFdFrom 0 <;> perm_asm_simp) hnw) h
  · dsimp only at h; unfold liftRel AsmCore.execConnectRel at h; dsimp only at h
    rel_nwe_solve h hnw
  · dsimp only at h; unfold liftRel AsmCore.execSendtoRel at h; dsimp only at h
    repeat (first
      | (rw [h]; dsimp only [applySyscallResult]; nwe_sys_solve hnw)
      | (refine ite_elim_imp h (fun h => ?_) (fun h => ?_))
      | (refine or_elim_nwe h (fun h => ?_) (fun h => ?_))
      | (refine exists_elim_nwe h (fun _ h => ?_))
      | (refine and_elim_nwe h (fun h => ?_))
      | (split at h))
  · dsimp only at h; unfold liftRel AsmCore.execRecvfromRel at h; dsimp only at h
    rel_nwe_solve h hnw
  · nwe_ofFn_perm AsmCore.execSetsockopt h hnw
  · dsimp only at h; unfold liftRel AsmCore.execGetsockoptRel at h; dsimp only at h
    rel_nwe_solve h hnw
  · dsimp only at h; unfold liftRel AsmCore.execShutdownRel at h; dsimp only at h
    rel_nwe_solve h hnw

private theorem execMremapRel_asm_noWeirdExec (abi : SyscallAbi) (args : SyscallArgs)
    (m : Memory) (os : LinuxOsState) {P : Prop} {post : SyscallResult → Prop}
    (h : AsmCore.execMremapRel abi args m os post)
    (hnw : NoWeirdExec m) (hpost : ∀ r, post r → NoWeirdExec r.mem → P) : P := by
  unfold AsmCore.execMremapRel at h
  refine ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
    ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
    ite_elim_imp h (fun h => hpost _ h hnw) fun h => ?_
  rcases h with h | h
  · exact hpost _ h hnw
  · refine ite_elim_imp h (fun h =>
        ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
        ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
        ite_elim_imp h (fun h => hpost _ h hnw) fun h => hpost _ h hnw) fun h =>
      ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
      ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
      ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
      ite_elim_imp h (fun h => hpost _ h hnw) fun h => ?_
    rcases h with h | h
    · exact hpost _ h hnw
    · refine ite_elim_imp h (fun h =>
          ite_elim_imp h (fun h => hpost _ h (noWeirdExec_remapRw _ _ _ _ hnw)) fun h =>
          ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
          ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
          ite_elim_imp h (fun h => hpost _ h hnw) fun h =>
            hpost _ h (noWeirdExec_remapRw _ _ _ _ hnw)) fun h =>
        ite_elim_imp h (fun h => hpost _ h hnw) fun h => ?_
      rcases h with ⟨_, _, h⟩ | ⟨_, h⟩
      · exact hpost _ h (noWeirdExec_res_ite hnw (noWeirdExec_remapRw _ _ _ _ hnw))
      · exact hpost _ h hnw

private theorem standard_nwe_mm {s sRaw : State} {p : BitVec 64 × Syscall.SyscallRel}
    (he : p ∈ Syscall.allocTable) (h : p.2 s sRaw) (hnw : NoWeirdExec s.mem) :
    NoWeirdExec sRaw.mem := by
  rw [allocTable_eq] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact nwe_ofFn_asm (by unfold AsmCore.execBrk; dsimp only; nwe_sys_solve hnw) h
  · exact nwe_ofFn_asm (by unfold AsmCore.execMunmap; dsimp only; nwe_sys_solve hnw) h
  · dsimp only at h
    exact execMremapRel_asm_noWeirdExec arm64Abi (arm64Args s) s.mem s.os h hnw
      fun _ hr hm => by rw [hr]; exact hm
  · dsimp only at h; unfold liftRel AsmCore.execMmapRel at h; dsimp only at h
    repeat (first
      | (rw [h]; exact hnw)
      | (rw [h]; exact execMmapAt_asm_noWeirdExec s.mem s.os _ _ _ _ _ _ _ hnw hnw)
      | (rw [h]; exact execMmapAt_asm_noWeirdExec s.mem s.os _ _ _ _ _ _ _ hnw (noWeirdExec_unmapNonFrozen _ _ hnw))
      | (refine ite_elim_imp h (fun h => ?_) (fun h => ?_))
      | (refine or_elim_nwe h (fun h => ?_) (fun h => ?_))
      | (refine exists_elim_nwe h (fun _ h => ?_))
      | (refine and_elim_nwe h (fun h => ?_))
      | (split at h))
  · exact nwe_ofFn (by
      unfold execMprotect; dsimp only
      have hmapped : ∀ (prot : BitVec 64) (addr : BitVec 64) (span : Nat) (retCode : BitVec 64),
          NoWeirdExec (AsmCore.execMprotectMapped prot s.mem s.os addr span retCode).mem := by
        intro prot addr span retCode
        unfold AsmCore.execMprotectMapped; dsimp only
        repeat (first
          | exact hnw
          | exact noWeirdExec_setPermNonFrozen _ _ rfl hnw
          | exact noWeirdExec_setPermNonFrozen_rx _ _ hnw
          | apply noWeirdExec_res_ite)
      have hres : NoWeirdExec (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os).mem := by
        unfold AsmCore.execMprotect; dsimp only
        repeat (first
          | exact hnw
          | exact hmapped _ _ _ _
          | apply noWeirdExec_res_ite)
      cases execMprotectDirtySpan s (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os) with
      | none => exact hres
      | some _ => exact hres) h
  · dsimp only at h; unfold liftRel AsmCore.execMadviseRel at h; dsimp only at h
    repeat (first
      | (rw [h]; exact hnw)
      | (rw [h]; change NoWeirdExec (AsmCore.execMadvise arm64Abi (arm64Args s) s.mem s.os).mem; unfold AsmCore.execMadvise; dsimp only; nwe_sys_solve hnw)
      | (refine ite_elim_imp h (fun h => ?_) (fun h => ?_))
      | (refine or_elim_nwe h (fun h => ?_) (fun h => ?_))
      | (split at h))

private theorem standard_preserves_noWeirdExec {s sRaw : State}
    (h : Syscall.standard s sRaw) (hnw : NoWeirdExec s.mem) : NoWeirdExec sRaw.mem := by
  unfold Syscall.standard Syscall.dispatch at h
  cases hf : Syscall.standardTable.find? (·.1 == s.readReg64 Reg.x8) with
  | none => rw [hf] at h; rw [h]; exact hnw
  | some p =>
    rw [hf] at h; dsimp only at h; have he := List.mem_of_find?_eq_some hf
    simp only [Syscall.standardTable, List.mem_append, or_assoc] at he
    rcases he with he | he | he | he | he | he | he | he | he | he
    · exact standard_nwe_stdio he h hnw
    · exact standard_nwe_fileIo he h hnw
    · exact standard_nwe_poll he h hnw
    · exact standard_nwe_eventpoll he h hnw
    · exact standard_nwe_mm he h hnw
    · simp only [Syscall.signalsTable, AsmCore.Syscall.signalsTable,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact nwe_ofFn_asm (by unfold AsmCore.execTkill; dsimp only; nwe_sys_solve hnw) h
      · exact nwe_ofFn_asm (by unfold AsmCore.execTgkill; dsimp only; nwe_sys_solve hnw) h
      · exact nwe_ofFn_asm (by unfold AsmCore.execSigaltstack; dsimp only; nwe_sys_solve hnw) h
      · exact nwe_ofFn_asm (by unfold AsmCore.execRtSigaction; dsimp only; nwe_sys_solve hnw) h
      · exact nwe_ofFn_asm (by
          unfold AsmCore.execRtSigprocmask; dsimp only
          repeat (first | exact hnw | apply noWeirdExec_res_ite)
          repeat (first | exact hnw | exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw | split)) h
    · simp only [Syscall.timeTable, AsmCore.Syscall.timeTable,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      dsimp only at h; unfold liftRel AsmCore.execClockGettimeRel at h; dsimp only at h
      repeat (first | (rw [h]; exact hnw) | (rcases h with ⟨_, rfl⟩; exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw) | (split at h))
    · simp only [Syscall.randomTable, AsmCore.Syscall.randomTable,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      dsimp only at h; unfold liftRel AsmCore.execGetrandomRel at h; dsimp only at h
      repeat (first | (rw [h]; exact hnw) | (rcases h with ⟨_, _, rfl⟩; exact noWeirdExec_of_perm_eq (perm_writeBytes_eq _ _ _) hnw) | (split at h))
    · simp only [Syscall.miscTable, AsmCore.Syscall.miscTable,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nwe_ofFn_asm hnw h
      · exact nwe_ofFn_asm (by unfold AsmCore.execFutex; dsimp only; repeat (first | exact hnw | split)) h
      · dsimp only at h; unfold liftRel AsmCore.execSchedGetaffinityRel at h; dsimp only at h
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
      · exact nwe_ofFn_asm hnw h
      · dsimp only at h; unfold liftRel AsmCore.execPrctlRel at h; dsimp only at h
        rel_nwe_solve h hnw
      · exact nwe_ofFn_asm hnw h
      · exact nwe_ofFn_asm hnw h
    · exact standard_nwe_net he h hnw

private theorem step_preserves_noWeirdExec {s s' : State}
    (hstep : Step Program.pureMem s s') (hnw : NoWeirdExec s.mem) : NoWeirdExec s'.mem := by
  cases hstep with
  | exec _ _ _ hexec => exact noWeirdExec_of_perm_eq (fun a => (execInst_memSafe _ hexec a).1) hnw
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hstd, _, _, rfl⟩
    have hnwRaw := standard_preserves_noWeirdExec hstd hnw
    intro a hx; unfold Mem.perm wrapSvcState at hx ⊢; dsimp only at hx ⊢
    by_cases hf : (s.mem.perm a).frozen = true
    · simp only [hf, ↓reduceIte] at hx ⊢; exact hnw a hx
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hx ⊢; exact hnwRaw a hx
  | exec_svc_movprfx _ _ _ => exact hnw
  | halt_unmapped _ _ => exact hnw

/-- Every `Step Program.pureMem` transition preserves any `Perm.rx` cell verbatim. -/
theorem step_preserves_rx_cell {s s' : State} {a : BitVec 64}
    (hstep : Step Program.pureMem s s') (hrx : s.mem.perm a = some Perm.rx) :
    s'.mem.cells a = s.mem.cells a := by
  cases hstep with
  | exec _ _ _ hexec => exact (execInst_memSafe _ hexec a).2 (by rw [hrx]; rfl)
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨_, _, _, _, _, rfl⟩; unfold wrapSvcState; dsimp only
    have hfr : (s.mem.perm a).frozen = true := by rw [hrx]; rfl
    simp [hfr]
  | exec_svc_movprfx _ _ _ => rfl
  | halt_unmapped _ _ => rfl

/-- Every `Steps Program.pureMem` execution preserves any `Perm.rx` cell verbatim. -/
theorem steps_preserves_rx_cell {s s' : State} {a : BitVec 64}
    (hsteps : Steps Program.pureMem s s') (hrx : s.mem.perm a = some Perm.rx) :
    s'.mem.cells a = s.mem.cells a := by
  induction hsteps with
  | refl _ => rfl
  | @step _ s2 _ h1 _ ih =>
    have hc1 := step_preserves_rx_cell h1 hrx
    exact (ih (by unfold Mem.perm; rw [hc1]; exact hrx)).trans hc1

/-- Every `Step Program.pureMem` transition preserves `BadFrozen bad`. -/
theorem step_preserves_badFrozen {bad : BitVec 64 → Bool} {s s' : State}
    (hstep : Step Program.pureMem s s') (hbf : BadFrozen bad s.mem) :
    BadFrozen bad s'.mem := by
  intro a hbad
  have hfr : (s.mem.perm a).frozen = true := hbf a hbad
  cases hstep with
  | exec _ _ _ hexec =>
    rw [(execInst_memSafe _ hexec a).1]
    exact hfr
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨_, _, _, _, _, rfl⟩
    unfold Mem.perm wrapSvcState; dsimp only
    simp only [hfr, ↓reduceIte]
    exact hfr
  | exec_svc_movprfx _ _ _ => exact hfr
  | halt_unmapped _ _ => exact hfr

private theorem execLdN_goRegs_icache (zt : BitVec 5) (res : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (cur st : State),
      Sve.execLdN.goRegs zt res rem r cur = some st → st.icache = cur.icache
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, r, cur, st, h => by
    unfold Sve.execLdN.goRegs at h
    cases hres : res r with
    | none => rw [hres] at h; cases h
    | some val =>
      rw [hres] at h; dsimp only at h
      exact execLdN_goRegs_icache zt res k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) val) st h

private theorem execSveInst_icache (op : SveInstr) (s : State) :
    (execSveInst op s).icache = s.icache := by
  have hmc : ∀ s', Sve.execMemOrCtrl? op s = some s' → s'.icache = s.icache := fun s' h => by
    cases op with
    | st1Imm _ _ _ _ _ _ _ | st1Reg _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; rfl
      cases h; unfold Sve.execSt1; dsimp only
      cases Sve.execSt1.go _ _ s _ _ _ _ 0 _ s.mem <;> rfl
    | stNImm _ _ _ _ _ _ | stNReg _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; rfl
      cases h; unfold Sve.execStN; dsimp only
      cases Sve.execStN.goLane _ _ _ s _ _ _ 0 _ s.mem <;> rfl
    | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; rfl
      cases hg : Sve.execMemOrCtrl?.goScatterSV s _ _ _ _ _ _ _ _ _ _ 0 s.mem <;>
        (rw [hg] at h; cases h; rfl)
    | st1ScatterVecImm _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      cases hg : Sve.execMemOrCtrl?.goScatterVI s _ _ _ _ _ _ _ _ 0 s.mem <;>
        (rw [hg] at h; cases h; rfl)
    | ld1Imm kind _ _ _ _ _ _ _ | ld1Reg kind _ _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      cases kind with
      | firstFault | nonFault => cases h; rfl
      | normal | nonTemporal =>
        dsimp only at h; split at h; · cases h; rfl
        cases h; unfold Sve.execLd1 Sve.execLd1Normal; dsimp only
        repeat (first | rfl | split)
    | ld1rqImm _ _ _ _ _ | ld1rqReg _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; rfl
      cases h; unfold Sve.execLd1rq; dsimp only; split <;> rfl
    | ldNImm _ _ _ _ _ _ | ldNReg _ _ _ _ _ _ =>
      dsimp only [Sve.execMemOrCtrl?] at h; split at h; · cases h; rfl
      cases h; unfold Sve.execLdN; dsimp only
      cases hg : Sve.execLdN.goRegs _ _ _ 0 s with
      | none => rfl | some st => exact execLdN_goRegs_icache _ _ _ 0 s st hg
    | _ =>
      dsimp only [Sve.execMemOrCtrl?] at h
      repeat (first | (cases h <;> first | rfl | (split <;> rfl)) | split at h)
  have har : ∀ s', Sve.execArith? op s = some s' → s'.icache = s.icache := fun s' h => by
    cases op <;> (dsimp only [Sve.execArith?] at h; repeat (first | (cases h <;> first | rfl | (split <;> rfl)) | split at h))
  have hfp : ∀ s', Sve.execFp? op s = some s' → s'.icache = s.icache := fun s' h => by
    cases op <;> (dsimp only [Sve.execFp?] at h; repeat (first | (cases h <;> first | rfl | (split <;> rfl)) | split at h))
  unfold execSveInst
  split
  · rfl
  · split
    · rfl
    · cases h1 : Sve.execMemOrCtrl? op s with
      | some s' => exact hmc s' h1
      | none =>
        cases h2 : Sve.execArith? op s with
        | some s' => exact har s' h2
        | none =>
          cases h3 : Sve.execFp? op s with
          | some s' => exact hfp s' h3
          | none => rfl

private theorem simdLoadRegsUntag_icache (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegsUntag untag sz m k vt ea s).icache = s.icache
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, s => by simp only [simdLoadRegsUntag, simdLoadRegsUntag_icache untag sz m k]; rfl

private theorem execInstPure_icache_synced (inst : Instr) {s : State} {a : BitVec 64}
    (hic : s.icache a = .synced) :
    (execInstPure inst s).icache a = .synced := by
  have h_ite : ∀ (c : Prop) [Decidable c] (s1 s2 : State),
      (if c then s1 else s2).icache = if c then s1.icache else s2.icache := fun c _ _ _ => by
    by_cases h : c <;> simp [h]
  have h_simdRes : ∀ (st : State) (rd : BitVec 5) (r : Except String (BitVec 128)),
      (applySimdResult st rd r).icache = st.icache := fun _ _ r => by cases r <;> rfl
  have h_simdSat : ∀ (st : State) (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32)),
      (applySimdSatResult st rd r f).icache = st.icache := fun _ _ r f => by cases r <;> cases f <;> rfl
  have h_eq : ∀ {st : State}, st.icache = s.icache → st.icache a = .synced := fun h => by rw [h]; exact hic
  cases inst with
  | sve op => exact h_eq (execSveInst_icache op s)
  | barrier crm op2 =>
    dsimp only [execInstPure]
    split
    · exact hic
    · split
      · simp [CpuState.advancePC, CpuState.dsbIcache, hic, ICacheState.onDsb]
      · split
        · simp [CpuState.advancePC, CpuState.isbIcache, hic, ICacheState.onIsb]
        · exact hic
  | dcCvau rt =>
    dsimp only [execInstPure]
    split
    · exact hic
    · dsimp only [CpuState.advancePC, CpuState.dcCvauLine]; split <;> simp [hic, ICacheState.onDcCvau]
  | icIvau rt =>
    dsimp only [execInstPure]
    split
    · exact hic
    · dsimp only [CpuState.advancePC, CpuState.icIvauLine]; split <;> simp [hic, ICacheState.onIcIvau]
  | simdThreeSame q u size rm opcode rn rd =>
    refine h_eq ?_; dsimp only [execInstPure]
    by_cases h0 : (opcode == 0b00011#5) = true
    · simp only [h0, ↓reduceIte]
      have hsize : size = 0#2 ∨ size = 1#2 ∨ size = 2#2 ∨ size = 3#2 := by revert size; decide
      cases u with
      | false => rcases hsize with rfl | rfl | rfl | rfl <;> rfl
      | true =>
        rcases hsize with rfl | rfl | rfl | rfl <;> try rfl
        all_goals (dsimp; cases evalSimdThreeSameExt q true _ opcode (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm) <;>
          cases evalSimdThreeSameExtSatFlags q true _ opcode (s.readVReg128 rn) (s.readVReg128 rm) <;> rfl)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, h_ite, h_simdSat,
        show ∀ st, (CpuState.advancePC st).icache = st.icache from fun _ => rfl,
        show ∀ st r v, (CpuState.writeVReg128 st r v).icache = st.icache from fun _ _ _ => rfl,
        ite_self]
  | addSubImm _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _ | addSubShift _ _ _ _ _ _ _
  | addSubCarry _ _ _ _ _ | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _ =>
    refine h_eq ?_
    dsimp only [execInstPure, execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry, execCondCompare]
    cases (evalAddSub _ _ _ _ _).2 <;>
      simp only [h_ite, show ∀ st, (CpuState.advancePC st).icache = st.icache from fun _ => rfl,
        show ∀ st w r v, (CpuState.writeReg st w r v).icache = st.icache from fun _ _ _ _ => rfl,
        show ∀ st p, (CpuState.setPState st p).icache = st.icache from fun _ _ => rfl, ite_self]
  | logicalImm _ _ _ _ _ | logicalShift _ _ _ _ _ _ _ =>
    refine h_eq ?_
    dsimp only [execInstPure, execLogicalImm, execLogicalShift]
    cases (evalLogical _ _ _ _ _).2 <;> rfl
  | ldr _ _ _ _ addr | str _ _ addr | ldp _ _ _ _ addr | stp _ _ _ addr
  | ldrSimd _ _ addr | strSimd _ _ addr | ldpSimd _ _ _ addr | stpSimd _ _ _ addr =>
    refine h_eq ?_
    dsimp only [execInstPure, execLdr, execStr, execLdp, execStp]
    rcases (evalAddrMode s addr).snd with _ | ⟨_, _⟩ <;>
      simp only [h_ite,
        show ∀ st, (CpuState.advancePC st).icache = st.icache from fun _ => rfl,
        show ∀ st r v, (CpuState.writeReg64 st r v).icache = st.icache from fun _ _ _ => rfl,
        show ∀ st w r v, (CpuState.writeReg st w r v).icache = st.icache from fun _ _ _ _ => rfl,
        show ∀ st r v, (CpuState.writeVReg128 st r v).icache = st.icache from fun _ _ _ => rfl,
        show ∀ st m, (CpuState.storeMem st m).icache = st.icache from fun _ _ => rfl,
        show ∀ st x, (CpuState.setStatus st x).icache = st.icache from fun _ _ => rfl, ite_self]
  | ldnp _ _ _ _ _ | stnp _ _ _ _ _ =>
    refine h_eq ?_
    dsimp only [execInstPure, execLdp, execStp, evalAddrMode]
    simp only [h_ite,
      show ∀ st, (CpuState.advancePC st).icache = st.icache from fun _ => rfl,
      show ∀ st w r v, (CpuState.writeReg st w r v).icache = st.icache from fun _ _ _ _ => rfl,
      show ∀ st m, (CpuState.storeMem st m).icache = st.icache from fun _ _ => rfl,
      show ∀ st x, (CpuState.setStatus st x).icache = st.icache from fun _ _ => rfl, ite_self]
  | stxr _ _ _ _ _ | stxp _ _ _ _ _ _ =>
    refine h_eq ?_; dsimp only [execInstPure]
    cases s.exclMon <;>
      simp only [h_ite,
        show ∀ st, (CpuState.advancePC st).icache = st.icache from fun _ => rfl,
        show ∀ st w r v, (CpuState.writeReg st w r v).icache = st.icache from fun _ _ _ _ => rfl,
        show ∀ st m, (CpuState.storeMem st m).icache = st.icache from fun _ _ => rfl,
        show ∀ st, (CpuState.clearExclMon st).icache = st.icache from fun _ => rfl,
        show ∀ st, (CpuState.stepExclOracle st).icache = st.icache from fun _ => rfl,
        show ∀ st x, (CpuState.setStatus st x).icache = st.icache from fun _ _ => rfl, ite_self]
  | simdElem _ =>
    refine h_eq ?_; dsimp only [execInstPure]
    split
    · rfl
    · simp only [h_ite, h_simdSat,
        show ∀ st x, (CpuState.setStatus st x).icache = st.icache from fun _ _ => rfl, ite_self]
  | _ =>
    refine h_eq ?_
    dsimp only [execInstPure, execLdrLit,
      execMoveWide, execBitfield, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    simp only [h_ite, h_simdRes, h_simdSat, simdLoadRegsUntag_icache,
      show ∀ st r v, (CpuState.writeReg64 st r v).icache = st.icache from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeReg32 st r v).icache = st.icache from fun _ _ _ => rfl,
      show ∀ st w r v, (CpuState.writeReg st w r v).icache = st.icache from fun _ _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg128 st r v).icache = st.icache from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg64 st r v).icache = st.icache from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg32 st r v).icache = st.icache from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg16 st r v).icache = st.icache from fun _ _ _ => rfl,
      show ∀ st, (CpuState.advancePC st).icache = st.icache from fun _ => rfl,
      show ∀ st p, (CpuState.setPC st p).icache = st.icache from fun _ _ => rfl,
      show ∀ st p, (CpuState.setPState st p).icache = st.icache from fun _ _ => rfl,
      show ∀ st f, (CpuState.setFpsr st f).icache = st.icache from fun _ _ => rfl,
      show ∀ st f, (CpuState.orFpsr st f).icache = st.icache from fun _ _ => rfl,
      show ∀ st f, (CpuState.setFpcr st f).icache = st.icache from fun _ _ => rfl,
      show ∀ st d, (CpuState.setDit st d).icache = st.icache from fun _ _ => rfl,
      show ∀ st m, (CpuState.storeMem st m).icache = st.icache from fun _ _ => rfl,
      show ∀ st mon, (CpuState.setExclMon st mon).icache = st.icache from fun _ _ => rfl,
      show ∀ st, (CpuState.clearExclMon st).icache = st.icache from fun _ => rfl,
      show ∀ st x, (CpuState.setStatus st x).icache = st.icache from fun _ _ => rfl,
      ite_self]

private theorem execInstCore_icache_synced (inst : Instr) {s s' : State} {a : BitVec 64}
    (h : (execInstCore inst s).Rel s') (hic : s.icache a = .synced) : s'.icache a = .synced := by
  by_cases hw : ∃ pn, inst = .sve (.wrffr pn)
  · rcases hw with ⟨pn, rfl⟩
    unfold execInstCore at h; dsimp only at h
    split at h
    · cases h; exact hic
    · split at h
      · cases h; exact hic
      · rcases h with ⟨_, rfl⟩; exact hic
  · rw [execInstCore_eq_det (fun pn heq => hw ⟨pn, heq⟩) s] at h
    cases h; exact execInstPure_icache_synced inst hic

private theorem execInst_icache_synced (inst : Instr) {s s' : State} {a : BitVec 64}
    (h : (execInst inst s).Rel s') (hic : s.icache a = .synced) : s'.icache a = .synced := by
  unfold execInst at h
  cases hmp : s.sve.pendingMovprfx with
  | none => rw [hmp] at h; exact execInstCore_icache_synced inst h hic
  | some mp =>
    rw [hmp] at h; dsimp only at h
    split at h
    · exact execInstCore_icache_synced inst h hic
    · cases h; exact hic

/-- Every `Step Program.pureMem` transition preserves `icache a = .synced` on any `Perm.rx` byte. -/
theorem step_preserves_rx_icache {s s' : State} {a : BitVec 64}
    (hstep : Step Program.pureMem s s') (hrx : s.mem.perm a = some Perm.rx)
    (hic : s.icache a = .synced) :
    s'.icache a = .synced := by
  cases hstep with
  | exec _ _ _ hexec => exact execInst_icache_synced _ hexec hic
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨_, _, _, _, _, rfl⟩
    unfold wrapSvcState; dsimp only
    have hfr : (s.mem.perm a).frozen = true := by rw [hrx]; rfl
    simp [hfr, hic]
  | exec_svc_movprfx _ _ _ => exact hic
  | halt_unmapped _ _ => exact hic

/-- Every `Steps Program.pureMem` execution preserves `icache a = .synced` on any `Perm.rx` byte. -/
theorem steps_preserves_rx_icache {s s' : State} {a : BitVec 64}
    (hsteps : Steps Program.pureMem s s') (hrx : s.mem.perm a = some Perm.rx)
    (hic : s.icache a = .synced) :
    s'.icache a = .synced := by
  induction hsteps with
  | refl _ => exact hic
  | @step _ s2 _ h1 _ ih =>
    have hc1 := step_preserves_rx_cell h1 hrx
    have hic1 := step_preserves_rx_icache h1 hrx hic
    exact ih (by unfold Mem.perm; rw [hc1]; exact hrx) hic1

/-! ## 3. Stripped-Execute Soundness (`stripExec_runsTo_inv`, `stripExec_runsTo_sound`) -/

private theorem stripExecMem_canExec_imp {bad : BitVec 64 → Bool} {m : Memory}
    (hnw : NoWeirdExecOn bad m) (pc : BitVec 64) (n : Nat)
    (hce : (stripExecMem bad m).canExec pc n = true) :
    m.canExec pc n = true ∧ ∀ k < n, bad (pc + BitVec.ofNat 64 k) = false := by
  unfold Mem.canExec at hce ⊢
  have hpt : ∀ k < n, (m.perm (pc + BitVec.ofNat 64 k)).x = true ∧ bad (pc + BitVec.ofNat 64 k) = false := by
    intro k hk
    have hkx := allPerm_pointwise hce k hk
    rw [stripExecMem_perm] at hkx
    cases hb : bad (pc + BitVec.ofNat 64 k)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hkx; exact ⟨hkx, rfl⟩
    · simp only [hb, ↓reduceIte] at hkx
      cases hm : m.perm (pc + BitVec.ofNat 64 k) with
      | none => simp [hm] at hkx
      | some p =>
        rw [hm] at hkx; simp only [Option.map_some] at hkx
        obtain ⟨hpx, hne⟩ := stripExecPerm_x_imp hkx
        have hrx := hnw (pc + BitVec.ofNat 64 k) hb (by rw [hm]; exact hpx)
        rw [hm] at hrx; exact absurd (Option.some.inj hrx) hne
  have hallm : ∀ (base : BitVec 64) (k : Nat), (∀ i < k, (m.perm (base + BitVec.ofNat 64 i)).x = true) →
      m.allPerm (·.x) base k = true := fun base k => by
    induction k generalizing base with
    | zero => intro _; rfl
    | succ k ih =>
      intro hi; simp only [Mem.allPerm, Bool.and_eq_true]
      refine ⟨by simpa using hi 0 (Nat.zero_lt_succ k), ih (base + 1#64) fun i hlt => ?_⟩
      rw [show (base + 1#64) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) by bv_omega]
      exact hi (i + 1) (Nat.succ_lt_succ hlt)
  exact ⟨hallm pc n (fun k hk => (hpt k hk).1), fun k hk => (hpt k hk).2⟩

private theorem fetchMem_of_stripExec {bad : BitVec 64 → Bool} {m : Memory}
    (hnw : NoWeirdExecOn bad m) {pc : BitVec 64} {inst : Instr}
    (h : Program.pureMem.fetchMem (stripExecMem bad m) pc = some inst) :
    Program.pureMem.fetchMem m pc = some inst ∧ ∀ k < 4, bad (pc + BitVec.ofNat 64 k) = false := by
  unfold CpuProgram.fetchMem at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hmod hce
      have hceT : (stripExecMem bad m).canExec pc 4 = true := eq_true_of_not_bang hce
      obtain ⟨hceM, havoid⟩ := stripExecMem_canExec_imp hnw pc 4 hceT
      rw [stripExecMem_read32] at h
      simp only [hmod, ↓reduceIte, hceM, Bool.not_true, Bool.false_eq_true]
      exact ⟨h, havoid⟩

private theorem fetchState_of_stripExec {bad : BitVec 64 → Bool} {s : State}
    (hnw : NoWeirdExecOn bad s.mem) {inst : Instr}
    (h : Program.pureMem.fetchState (stripExecState bad s) = some inst) :
    Program.pureMem.fetchState s = some inst ∧ ∀ k < 4, bad (s.pc + BitVec.ofNat 64 k) = false := by
  unfold CpuProgram.fetchState at h ⊢
  simp only [stripExecState_allIcacheSynced, stripExecState_pc, stripExecState_mem] at h
  split at h
  · cases h
  · rename_i hs
    simp only [hs]
    exact fetchMem_of_stripExec hnw h

private theorem not_stepReachesTrace_of_bad_status {onExit : ProcessOutcome → Prop}
    {s : State} {tr : List Effect}
    (h : StepReachesTrace Program.pureMem
      (fun sf _ => (∃ out, SingleProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr)
    (hbad : s.status = .Halted ∨ ∃ msg, s.status = .Exception msg) : False := by
  cases h with
  | here hd =>
    rcases hd with ⟨_, (⟨_, h1, _⟩ | ⟨_, h1, _⟩), _⟩ | ⟨_, hf⟩
    · dsimp only [Process.singleArm64Machine] at h1; rcases hbad with hb | ⟨_, hb⟩ <;> rw [hb] at h1 <;> cases h1
    · dsimp only [Process.singleArm64Machine] at h1; rcases hbad with hb | ⟨_, hb⟩ <;> rw [hb] at h1 <;> cases h1
    · exact hf
  | step hrun _ _ => rcases hbad with hb | ⟨_, hb⟩ <;> rw [hb] at hrun <;> cases hrun

private theorem execInstCore_stripExec (bad : BitVec 64 → Bool) (inst : Instr) {s s' : State}
    (h : (execInstCore inst s).Rel s') :
    (execInstCore inst (stripExecState bad s)).Rel (stripExecState bad s') := by
  by_cases hw : ∃ pn, inst = .sve (.wrffr pn)
  · rcases hw with ⟨pn, rfl⟩
    unfold execInstCore at h ⊢; dsimp only at h ⊢
    simp only [stripExecState_cpu, stripExecState_readPReg]
    by_cases h1 : (!s.cpu.sve) = true
    · simp only [h1, ↓reduceIte] at h ⊢; cases h; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : Sve.isMonotonicPred (s.readPReg pn) = true
      · simp only [h2, ↓reduceIte] at h ⊢; cases h; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases h with ⟨ffr', rfl⟩
        exact ⟨ffr', rfl⟩
  · have hne : ∀ pn, inst ≠ .sve (.wrffr pn) := fun pn heq => hw ⟨pn, heq⟩
    rw [execInstCore_eq_det hne s] at h
    rw [execInstCore_eq_det hne (stripExecState bad s)]
    cases h
    exact (execInstPure_stripExec bad inst s).symm

private theorem execInst_stripExec (bad : BitVec 64 → Bool) (inst : Instr) {s s' : State}
    (h : (execInst inst s).Rel s') :
    (execInst inst (stripExecState bad s)).Rel (stripExecState bad s') := by
  unfold execInst at h ⊢
  simp only [stripExecState_sve]
  cases hmp : s.sve.pendingMovprfx with
  | none => rw [hmp] at h; exact execInstCore_stripExec bad inst h
  | some mp =>
    rw [hmp] at h; dsimp only at h ⊢
    split at h
    · rename_i hv; simp only [hv, ↓reduceIte]
      exact execInstCore_stripExec bad inst h
    · rename_i hv; simp only [hv, Bool.false_eq_true, ↓reduceIte]
      cases h; rfl

private theorem stripExec_stepReachesTrace_avoid (bad : BitVec 64 → Bool)
    (onExit : ProcessOutcome → Prop) (Inv : Memory → Prop)
    (hinv_nwe : ∀ m, Inv m → NoWeirdExecOn bad m)
    (hinv_step : ∀ s s', Step Program.pureMem s s' → Inv s.mem → Inv s'.mem) :
    ∀ {s' : State} {tr0 : List Effect},
      StepReachesTrace Program.pureMem
        (fun sf _ => (∃ out, SingleProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
          (sf.status = .OutOfMemory ∧ False)) s' tr0 →
      ∀ s : State, s' = stripExecState bad s → Inv s.mem → BadFrozen bad s.mem →
        ∀ u, Steps Program.pureMem s u → u.status = .Running →
          Inv u.mem ∧ ∀ k < 4, bad (u.pc + BitVec.ofNat 64 k) = false := by
  intro s' tr0 hreach
  induction hreach with
  | here hdone =>
    intro s hs' _ _ u hsteps huRun
    subst hs'
    rcases hdone with ⟨out, hterm, _, _⟩ | ⟨_, hf⟩
    · have hnotRun : s.status ≠ .Running := by
        rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;>
          (dsimp only [Process.singleArm64Machine] at hst; simp [stripExecState_status] at hst; simp [hst])
      cases hsteps with
      | refl _ => exact absurd huRun hnotRun
      | step h1 _ => exact absurd (by cases h1 <;> assumption) hnotRun
    · exact False.elim hf
  | step hrun' _ hnext ih =>
    intro s hs' hinv hbf u hsteps huRun
    subst hs'
    cases hf' : Program.pureMem.fetchState (stripExecState bad s) with
    | none =>
      exact False.elim (not_stepReachesTrace_of_bad_status
        (hnext _ (Step.halt_unmapped hrun' hf')) (Or.inl rfl))
    | some inst =>
      obtain ⟨hfetch, havoid_s⟩ := fetchState_of_stripExec (hinv_nwe s.mem hinv) hf'
      cases hsteps with
      | refl _ => exact ⟨hinv, havoid_s⟩
      | step h1 h2 =>
        rename_i s1
        cases h1 with
        | exec hrun hf2 hne hexec =>
          rw [hfetch] at hf2; cases hf2
          exact ih _ (Step.exec hrun' hf' hne (execInst_stripExec bad _ hexec)) _ rfl
            (hinv_step s _ (Step.exec hrun hfetch hne hexec) hinv)
            (step_preserves_badFrozen (Step.exec hrun hfetch hne hexec) hbf) u h2 huRun
        | halt_unmapped _ hf2 => rw [hfetch] at hf2; cases hf2
        | exec_svc hrun hf2 hmp heval =>
          rw [hfetch] at hf2; cases hf2
          rcases heval with ⟨sRaw, sve', hstd, hvl, hmp', rfl⟩
          rcases standard_stripExec_fwd bad hstd hbf with hstd' | ⟨sRaw', hstd', hex⟩ | hfr
          · exact ih _ (Step.exec_svc hrun' hf' hmp ⟨stripExecState bad sRaw, sve', hstd', hvl, hmp', rfl⟩)
              _ (by rw [stripExecState_wrapSvcState bad s sRaw]; rfl)
              (hinv_step s _ (Step.exec_svc hrun hfetch hmp ⟨sRaw, sve', hstd, hvl, hmp', rfl⟩) hinv)
              (step_preserves_badFrozen (Step.exec_svc hrun hfetch hmp ⟨sRaw, sve', hstd, hvl, hmp', rfl⟩) hbf)
              u h2 huRun
          · exact False.elim (not_stepReachesTrace_of_bad_status
              (hnext _ (Step.exec_svc hrun' hf' hmp ⟨sRaw', sve', hstd', hvl, hmp', rfl⟩)) (Or.inr ⟨_, hex⟩))
          · have hnotRun1 : ({ wrapSvcState s sRaw with sve := sve' } : State).status ≠ .Running := by
              unfold wrapSvcState; dsimp only; rw [hfr]; intro hc; cases hc
            cases h2 with
            | refl _ => exact absurd huRun hnotRun1
            | step h2a _ => exact absurd (by cases h2a <;> assumption) hnotRun1
        | exec_svc_movprfx hrun hf2 hmp =>
          rw [hfetch] at hf2; cases hf2
          exact False.elim (not_stepReachesTrace_of_bad_status
            (hnext _ (Step.exec_svc_movprfx hrun' hf' hmp)) (Or.inr ⟨_, rfl⟩))

/-- General single-threaded stripped-execute avoidance theorem: if `stripExecState bad s0`
    terminates cleanly under `SingleProcessRunsTo` (zero OOM) and `Inv s0.mem` holds for any
    step-invariant `Inv` implying `NoWeirdExecOn bad` with `BadFrozen bad s0.mem`, then every
    reachable `.Running` state `u` of `s0` satisfies `Inv u.mem` and avoids fetching any byte in
    `bad`. -/
theorem stripExec_avoid_inv {bad : BitVec 64 → Bool} {s0 : State}
    {onExit : ProcessOutcome → Prop} {Inv : Memory → Prop}
    (hinv_nwe : ∀ m, Inv m → NoWeirdExecOn bad m)
    (hinv_step : ∀ s s', Step Program.pureMem s s' → Inv s.mem → Inv s'.mem)
    (hinv0 : Inv s0.mem)
    (hruns : SingleProcessRunsTo Program.pureMem (stripExecState bad s0) onExit (fun _ => False))
    (hbad_frozen : BadFrozen bad s0.mem := by with_reducible assumption) :
    ∀ u, Steps Program.pureMem s0 u → u.status = .Running →
      Inv u.mem ∧ ∀ k < 4, bad (u.pc + BitVec.ofNat 64 k) = false :=
  stripExec_stepReachesTrace_avoid bad onExit Inv hinv_nwe hinv_step hruns s0 rfl hinv0 hbad_frozen

/-- Extract a terminating `ProcessExitsWith` witness from a zero-OOM `ProcessRunsTo` derivation. -/
theorem exitsWith_of_processRunsTo {ms : MtState} {onExit : ProcessOutcome → Prop}
    (h : ProcessRunsTo Program.pureMem ms onExit (fun _ => False)) :
    ∃ out, ProcessExitsWith Program.pureMem ms out ∧ onExit out := by
  have aux : ∀ {ms : MtState} {tr : List Effect},
      MtStepReachesTrace Program.pureMem
        (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
          (sf.procStatus = .OutOfMemory ∧ False)) ms tr →
      ∃ out, ProcessExitsWith Program.pureMem ms out ∧ onExit out := by
    intro ms tr hr
    induction hr with
    | here hd =>
      rcases hd with ⟨out, ht, ho, _⟩ | ⟨_, hf⟩
      · exact ⟨out, ⟨_, AsmCore.Process.MtSteps.refl _, ht⟩, ho⟩
      · exact False.elim hf
    | step _ hprog _ ih =>
      obtain ⟨tid, ms', hs⟩ := hprog
      obtain ⟨out, ⟨sf, hst, ht⟩, ho⟩ := ih tid ms' hs
      exact ⟨out, ⟨sf, AsmCore.Process.MtSteps.step ⟨tid, hs⟩ hst, ht⟩, ho⟩
  exact aux h

/-- **Main Stripped-Execute Avoidance Theorem:** if `stripExecState bad s0` terminates cleanly
    under `SingleProcessRunsTo` with `onExit` (zero OOM) and `NoWeirdExec s0.mem`, then every
    single-threaded reachable `.Running` state `u` of `s0` satisfies `NoWeirdExec u.mem` and
    avoids fetching any byte in `bad`. -/
theorem stripExec_avoid_sound {bad : BitVec 64 → Bool} {s0 : State}
    {onExit : ProcessOutcome → Prop}
    (hnw : NoWeirdExec s0.mem)
    (hruns_s : SingleProcessRunsTo Program.pureMem (stripExecState bad s0) onExit (fun _ => False))
    (hbad_frozen : BadFrozen bad s0.mem := by with_reducible assumption) :
    ∀ u, Steps Program.pureMem s0 u → u.status = .Running →
      NoWeirdExec u.mem ∧ ∀ k < 4, bad (u.pc + BitVec.ofNat 64 k) = false :=
  stripExec_avoid_inv (Inv := NoWeirdExec) (fun _ h a _ hx => h a hx)
    (fun _ _ hs h => step_preserves_noWeirdExec hs h) hnw hruns_s hbad_frozen

/-! ## 4. Unreachability of `MOV* + B target` Trampolines into `bad` -/

theorem steps_trans {prog : Program} {s1 s2 s3 : State}
    (h1 : Steps prog s1 s2) (h2 : Steps prog s2 s3) : Steps prog s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact Steps.step hs (ih h2)

/-- A 4-byte `Perm.rx` word at 4-byte aligned `pc` in `m` with value `w` fetches as `decode w`. -/
def RxWordAt (m : Memory) (pc : BitVec 64) (w : BitVec 32) : Prop :=
  pc.toNat % 4 = 0 ∧
  (∀ k < 4, m.perm (pc + BitVec.ofNat 64 k) = some Perm.rx) ∧
  m.read32 pc = w

theorem rxWordAt_of_steps {s0 u : State} {pc : BitVec 64} {w : BitVec 32}
    (hsteps : Steps Program.pureMem s0 u) (hrx : RxWordAt s0.mem pc w) :
    RxWordAt u.mem pc w := by
  obtain ⟨hal, hbytes, hw⟩ := hrx
  have hcell : ∀ k < 4, u.mem.cells (pc + BitVec.ofNat 64 k) = s0.mem.cells (pc + BitVec.ofNat 64 k) :=
    fun k hk => steps_preserves_rx_cell hsteps (hbytes k hk)
  refine ⟨hal, fun k hk => by unfold Mem.perm; rw [hcell k hk]; exact hbytes k hk, ?_⟩
  have hr8 : ∀ k < 4, u.mem.read8 (pc + BitVec.ofNat 64 k) = s0.mem.read8 (pc + BitVec.ofNat 64 k) :=
    fun k hk => by unfold Mem.read8; rw [hcell k hk]
  simpa [Mem.read32, show u.mem.read8 pc = s0.mem.read8 pc by simpa using hr8 0 (by decide),
    hr8 1 (by decide), hr8 2 (by decide), hr8 3 (by decide)] using hw

private theorem fetchMem_of_rxWordAt {m : Memory} {pc : BitVec 64} {w : BitVec 32}
    (hrx : RxWordAt m pc w) : Program.pureMem.fetchMem m pc = decode w := by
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

private theorem fetchState_of_rxWordAt {s : State} {w : BitVec 32}
    (hrx : RxWordAt s.mem s.pc w) (hic : s.allIcacheSynced s.pc 4 = true) :
    Program.pureMem.fetchState s = decode w := by
  unfold CpuProgram.fetchState
  simp only [hic, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact fetchMem_of_rxWordAt hrx

private theorem allIcacheSynced_of_rxWordAt_steps {s0 u : State} {pc : BitVec 64} {w : BitVec 32}
    (hsteps : Steps Program.pureMem s0 u) (hrx : RxWordAt s0.mem pc w)
    (hic : ∀ a, s0.icache a = .synced) :
    u.allIcacheSynced pc 4 = true := by
  have hbyte : ∀ k < 4, u.icache (pc + BitVec.ofNat 64 k) = .synced := fun k hk =>
    steps_preserves_rx_icache hsteps (hrx.2.1 k hk) (hic _)
  have b0 : u.icache pc = .synced := by simpa using hbyte 0 (by decide)
  have b1 : u.icache (pc + 1#64) = .synced := hbyte 1 (by decide)
  have b2 : u.icache (pc + 2#64) = .synced := hbyte 2 (by decide)
  have b3 : u.icache (pc + 3#64) = .synced := hbyte 3 (by decide)
  simp [CpuState.allIcacheSynced, b0, b1, b2, b3]

private theorem simdLoadRegsUntag_cpu (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegsUntag untag sz m k vt ea s).cpu = s.cpu
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, s => by simp only [simdLoadRegsUntag, simdLoadRegsUntag_cpu untag sz m k]; rfl

private theorem simdLoadRegsUntag_pendingMovprfx (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegsUntag untag sz m k vt ea s).sve.pendingMovprfx = s.sve.pendingMovprfx
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, s => by simp only [simdLoadRegsUntag, simdLoadRegsUntag_pendingMovprfx untag sz m k]; rfl

private theorem execInstPure_cpu (inst : Instr) {s : State} (hnosve : s.cpu.sve = false) :
    (execInstPure inst s).cpu = s.cpu := by
  have h_ite : ∀ (c : Prop) [Decidable c] (s1 s2 : State),
      (if c then s1 else s2).cpu = if c then s1.cpu else s2.cpu := fun c _ _ _ => by
    by_cases h : c <;> simp [h]
  have h_simdRes : ∀ (st : State) (rd : BitVec 5) (r : Except String (BitVec 128)),
      (applySimdResult st rd r).cpu = st.cpu := fun _ _ r => by cases r <;> rfl
  have h_simdSat : ∀ (st : State) (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32)),
      (applySimdSatResult st rd r f).cpu = st.cpu := fun _ _ r f => by cases r <;> cases f <;> rfl
  cases inst with
  | sve op => simp [execInstPure, execSveInst, hnosve, CpuState.setStatus]
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [execInstPure]
    by_cases h0 : (opcode == 0b00011#5) = true
    · simp only [h0, ↓reduceIte]
      have hsize : size = 0#2 ∨ size = 1#2 ∨ size = 2#2 ∨ size = 3#2 := by revert size; decide
      cases u with
      | false => rcases hsize with rfl | rfl | rfl | rfl <;> rfl
      | true =>
        rcases hsize with rfl | rfl | rfl | rfl <;> try rfl
        all_goals (dsimp; cases evalSimdThreeSameExt q true _ opcode (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm) <;>
          cases evalSimdThreeSameExtSatFlags q true _ opcode (s.readVReg128 rn) (s.readVReg128 rm) <;> rfl)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, h_ite, h_simdSat,
        show ∀ st, (CpuState.advancePC st).cpu = st.cpu from fun _ => rfl,
        show ∀ st r v, (CpuState.writeVReg128 st r v).cpu = st.cpu from fun _ _ _ => rfl,
        ite_self]
  | addSubImm _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _ | addSubShift _ _ _ _ _ _ _
  | addSubCarry _ _ _ _ _ | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _ =>
    dsimp only [execInstPure, execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry, execCondCompare]
    cases (evalAddSub _ _ _ _ _).2 <;>
      simp only [h_ite, show ∀ st, (CpuState.advancePC st).cpu = st.cpu from fun _ => rfl,
        show ∀ st w r v, (CpuState.writeReg st w r v).cpu = st.cpu from fun _ _ _ _ => rfl,
        show ∀ st p, (CpuState.setPState st p).cpu = st.cpu from fun _ _ => rfl, ite_self]
  | logicalImm _ _ _ _ _ | logicalShift _ _ _ _ _ _ _ =>
    dsimp only [execInstPure, execLogicalImm, execLogicalShift]
    cases (evalLogical _ _ _ _ _).2 <;> rfl
  | ldr _ _ _ _ addr | str _ _ addr | ldp _ _ _ _ addr | stp _ _ _ addr
  | ldrSimd _ _ addr | strSimd _ _ addr | ldpSimd _ _ _ addr | stpSimd _ _ _ addr =>
    dsimp only [execInstPure, execLdr, execStr, execLdp, execStp]
    rcases (evalAddrMode s addr).snd with _ | ⟨_, _⟩ <;>
      simp only [h_ite,
        show ∀ st, (CpuState.advancePC st).cpu = st.cpu from fun _ => rfl,
        show ∀ st r v, (CpuState.writeReg64 st r v).cpu = st.cpu from fun _ _ _ => rfl,
        show ∀ st w r v, (CpuState.writeReg st w r v).cpu = st.cpu from fun _ _ _ _ => rfl,
        show ∀ st r v, (CpuState.writeVReg128 st r v).cpu = st.cpu from fun _ _ _ => rfl,
        show ∀ st m, (CpuState.storeMem st m).cpu = st.cpu from fun _ _ => rfl,
        show ∀ st x, (CpuState.setStatus st x).cpu = st.cpu from fun _ _ => rfl, ite_self]
  | ldnp _ _ _ _ _ | stnp _ _ _ _ _ =>
    dsimp only [execInstPure, execLdp, execStp, evalAddrMode]
    simp only [h_ite,
      show ∀ st, (CpuState.advancePC st).cpu = st.cpu from fun _ => rfl,
      show ∀ st w r v, (CpuState.writeReg st w r v).cpu = st.cpu from fun _ _ _ _ => rfl,
      show ∀ st m, (CpuState.storeMem st m).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st x, (CpuState.setStatus st x).cpu = st.cpu from fun _ _ => rfl, ite_self]
  | stxr _ _ _ _ _ | stxp _ _ _ _ _ _ =>
    dsimp only [execInstPure]
    cases s.exclMon <;>
      simp only [h_ite,
        show ∀ st, (CpuState.advancePC st).cpu = st.cpu from fun _ => rfl,
        show ∀ st w r v, (CpuState.writeReg st w r v).cpu = st.cpu from fun _ _ _ _ => rfl,
        show ∀ st m, (CpuState.storeMem st m).cpu = st.cpu from fun _ _ => rfl,
        show ∀ st, (CpuState.clearExclMon st).cpu = st.cpu from fun _ => rfl,
        show ∀ st, (CpuState.stepExclOracle st).cpu = st.cpu from fun _ => rfl,
        show ∀ st x, (CpuState.setStatus st x).cpu = st.cpu from fun _ _ => rfl, ite_self]
  | simdElem _ =>
    dsimp only [execInstPure]
    split
    · rfl
    · simp only [h_ite, h_simdSat,
        show ∀ st x, (CpuState.setStatus st x).cpu = st.cpu from fun _ _ => rfl, ite_self]
  | _ =>
    dsimp only [execInstPure, execLdrLit,
      execMoveWide, execBitfield, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    simp only [h_ite, h_simdRes, h_simdSat, simdLoadRegsUntag_cpu,
      show ∀ st r v, (CpuState.writeReg64 st r v).cpu = st.cpu from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeReg32 st r v).cpu = st.cpu from fun _ _ _ => rfl,
      show ∀ st w r v, (CpuState.writeReg st w r v).cpu = st.cpu from fun _ _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg128 st r v).cpu = st.cpu from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg64 st r v).cpu = st.cpu from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg32 st r v).cpu = st.cpu from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg16 st r v).cpu = st.cpu from fun _ _ _ => rfl,
      show ∀ st, (CpuState.advancePC st).cpu = st.cpu from fun _ => rfl,
      show ∀ st p, (CpuState.setPC st p).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st p, (CpuState.setPState st p).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st f, (CpuState.setFpsr st f).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st f, (CpuState.orFpsr st f).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st f, (CpuState.setFpcr st f).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st d, (CpuState.setDit st d).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st m, (CpuState.storeMem st m).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st mon, (CpuState.setExclMon st mon).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st, (CpuState.clearExclMon st).cpu = st.cpu from fun _ => rfl,
      show ∀ st ea, (CpuState.dcCvauLine st ea).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st ea, (CpuState.icIvauLine st ea).cpu = st.cpu from fun _ _ => rfl,
      show ∀ st, (CpuState.dsbIcache st).cpu = st.cpu from fun _ => rfl,
      show ∀ st, (CpuState.isbIcache st).cpu = st.cpu from fun _ => rfl,
      show ∀ st x, (CpuState.setStatus st x).cpu = st.cpu from fun _ _ => rfl,
      ite_self]

private theorem execInstPure_pendingMovprfx (inst : Instr) {s : State} (hnosve : s.cpu.sve = false) :
    (execInstPure inst s).sve.pendingMovprfx = s.sve.pendingMovprfx := by
  have h_ite : ∀ (c : Prop) [Decidable c] (s1 s2 : State),
      (if c then s1 else s2).sve.pendingMovprfx = if c then s1.sve.pendingMovprfx else s2.sve.pendingMovprfx :=
    fun c _ _ _ => by by_cases h : c <;> simp [h]
  have h_simdRes : ∀ (st : State) (rd : BitVec 5) (r : Except String (BitVec 128)),
      (applySimdResult st rd r).sve.pendingMovprfx = st.sve.pendingMovprfx := fun _ _ r => by cases r <;> rfl
  have h_simdSat : ∀ (st : State) (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32)),
      (applySimdSatResult st rd r f).sve.pendingMovprfx = st.sve.pendingMovprfx :=
    fun _ _ r f => by cases r <;> cases f <;> rfl
  cases inst with
  | sve op => simp [execInstPure, execSveInst, hnosve, CpuState.setStatus]
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [execInstPure]
    by_cases h0 : (opcode == 0b00011#5) = true
    · simp only [h0, ↓reduceIte]
      have hsize : size = 0#2 ∨ size = 1#2 ∨ size = 2#2 ∨ size = 3#2 := by revert size; decide
      cases u with
      | false => rcases hsize with rfl | rfl | rfl | rfl <;> rfl
      | true =>
        rcases hsize with rfl | rfl | rfl | rfl <;> try rfl
        all_goals (dsimp; cases evalSimdThreeSameExt q true _ opcode (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm) <;>
          cases evalSimdThreeSameExtSatFlags q true _ opcode (s.readVReg128 rn) (s.readVReg128 rm) <;> rfl)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, h_ite, h_simdSat,
        show ∀ st, (CpuState.advancePC st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
        show ∀ st r v, (CpuState.writeVReg128 st r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ => rfl,
        ite_self]
  | addSubImm _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _ | addSubShift _ _ _ _ _ _ _
  | addSubCarry _ _ _ _ _ | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _ =>
    dsimp only [execInstPure, execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry, execCondCompare]
    cases (evalAddSub _ _ _ _ _).2 <;>
      simp only [h_ite, show ∀ st, (CpuState.advancePC st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
        show ∀ st w r v, (CpuState.writeReg st w r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ _ => rfl,
        show ∀ st p, (CpuState.setPState st p).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl, ite_self]
  | logicalImm _ _ _ _ _ | logicalShift _ _ _ _ _ _ _ =>
    dsimp only [execInstPure, execLogicalImm, execLogicalShift]
    cases (evalLogical _ _ _ _ _).2 <;> rfl
  | ldr _ _ _ _ addr | str _ _ addr | ldp _ _ _ _ addr | stp _ _ _ addr
  | ldrSimd _ _ addr | strSimd _ _ addr | ldpSimd _ _ _ addr | stpSimd _ _ _ addr =>
    dsimp only [execInstPure, execLdr, execStr, execLdp, execStp]
    rcases (evalAddrMode s addr).snd with _ | ⟨_, _⟩ <;>
      simp only [h_ite,
        show ∀ st, (CpuState.advancePC st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
        show ∀ st r v, (CpuState.writeReg64 st r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ => rfl,
        show ∀ st w r v, (CpuState.writeReg st w r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ _ => rfl,
        show ∀ st r v, (CpuState.writeVReg128 st r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ => rfl,
        show ∀ st m, (CpuState.storeMem st m).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
        show ∀ st x, (CpuState.setStatus st x).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl, ite_self]
  | ldnp _ _ _ _ _ | stnp _ _ _ _ _ =>
    dsimp only [execInstPure, execLdp, execStp, evalAddrMode]
    simp only [h_ite,
      show ∀ st, (CpuState.advancePC st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
      show ∀ st w r v, (CpuState.writeReg st w r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ _ => rfl,
      show ∀ st m, (CpuState.storeMem st m).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st x, (CpuState.setStatus st x).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl, ite_self]
  | stxr _ _ _ _ _ | stxp _ _ _ _ _ _ =>
    dsimp only [execInstPure]
    cases s.exclMon <;>
      simp only [h_ite,
        show ∀ st, (CpuState.advancePC st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
        show ∀ st w r v, (CpuState.writeReg st w r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ _ => rfl,
        show ∀ st m, (CpuState.storeMem st m).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
        show ∀ st, (CpuState.clearExclMon st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
        show ∀ st, (CpuState.stepExclOracle st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
        show ∀ st x, (CpuState.setStatus st x).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl, ite_self]
  | simdElem _ =>
    dsimp only [execInstPure]
    split
    · rfl
    · simp only [h_ite, h_simdSat,
        show ∀ st x, (CpuState.setStatus st x).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl, ite_self]
  | _ =>
    dsimp only [execInstPure, execLdrLit,
      execMoveWide, execBitfield, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    simp only [h_ite, h_simdRes, h_simdSat, simdLoadRegsUntag_pendingMovprfx,
      show ∀ st r v, (CpuState.writeReg64 st r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeReg32 st r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ => rfl,
      show ∀ st w r v, (CpuState.writeReg st w r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg128 st r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg64 st r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg32 st r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ => rfl,
      show ∀ st r v, (CpuState.writeVReg16 st r v).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ _ => rfl,
      show ∀ st, (CpuState.advancePC st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
      show ∀ st p, (CpuState.setPC st p).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st p, (CpuState.setPState st p).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st f, (CpuState.setFpsr st f).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st f, (CpuState.orFpsr st f).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st f, (CpuState.setFpcr st f).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st d, (CpuState.setDit st d).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st m, (CpuState.storeMem st m).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st mon, (CpuState.setExclMon st mon).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st, (CpuState.clearExclMon st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
      show ∀ st ea, (CpuState.dcCvauLine st ea).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st ea, (CpuState.icIvauLine st ea).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      show ∀ st, (CpuState.dsbIcache st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
      show ∀ st, (CpuState.isbIcache st).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ => rfl,
      show ∀ st x, (CpuState.setStatus st x).sve.pendingMovprfx = st.sve.pendingMovprfx from fun _ _ => rfl,
      ite_self]

private theorem step_preserves_noSve_mp {s s' : State}
    (hstep : Step Program.pureMem s s')
    (hmp : s.sve.pendingMovprfx = none) (hnosve : s.cpu.sve = false) :
    s'.sve.pendingMovprfx = none ∧ s'.cpu.sve = false := by
  cases hstep with
  | exec _ _ _ hexec =>
    rename_i inst _ _ _
    unfold execInst at hexec; rw [hmp] at hexec; dsimp only at hexec
    by_cases hw : ∃ pn, inst = .sve (.wrffr pn)
    · rcases hw with ⟨pn, rfl⟩
      unfold execInstCore at hexec
      simp only [hnosve, Bool.not_false, ↓reduceIte, ExecResult.Rel] at hexec
      cases hexec; exact ⟨hmp, hnosve⟩
    · rw [execInstCore_eq_det (fun pn heq => hw ⟨pn, heq⟩) s] at hexec; cases hexec
      exact ⟨(execInstPure_pendingMovprfx inst hnosve).trans hmp,
        by rw [execInstPure_cpu inst hnosve]; exact hnosve⟩
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨_, _, _, _, hmp', rfl⟩
    exact ⟨hmp', hnosve⟩
  | exec_svc_movprfx _ _ hmp' => rw [hmp] at hmp'; cases hmp'
  | halt_unmapped _ _ => exact ⟨hmp, hnosve⟩

theorem steps_preserves_pendingMovprfx_none {s0 u : State}
    (hsteps : Steps Program.pureMem s0 u)
    (hmp : s0.sve.pendingMovprfx = none) (hnosve : s0.cpu.sve = false) :
    u.sve.pendingMovprfx = none := by
  induction hsteps with
  | refl _ => exact hmp
  | step h1 _ ih =>
    obtain ⟨hmp', hnosve'⟩ := step_preserves_noSve_mp h1 hmp hnosve
    exact ih hmp' hnosve'

theorem step_of_mov_word {u : State} {w : BitVec 32} {rd rm : Reg}
    (hrun : u.status = .Running) (hrx : RxWordAt u.mem u.pc w)
    (hdec : decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hic : u.allIcacheSynced u.pc 4 = true := by first | rfl | (with_reducible assumption))
    (hmp : u.sve.pendingMovprfx = none := by first | rfl | (with_reducible assumption)) :
    ∃ u', Step Program.pureMem u u' ∧ u'.status = .Running ∧ u'.pc = u.pc + 4#64 ∧ u'.mem = u.mem := by
  have hf := (fetchState_of_rxWordAt hrx hic).trans hdec
  refine ⟨execInstPure (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) u,
    Step.exec hrun hf (by intro h; cases h) (by simp [execInst, execInstCore, hmp, ExecResult.Rel]), ?_, ?_, ?_⟩ <;>
    (dsimp only [execInstPure, execLogicalShift, evalLogical]
     simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun])

theorem step_of_b_word {u : State} {w : BitVec 32} {imm26 : BitVec 64}
    (hrun : u.status = .Running) (hrx : RxWordAt u.mem u.pc w)
    (hdec : decode w = some (.b imm26))
    (hic : u.allIcacheSynced u.pc 4 = true := by first | rfl | (with_reducible assumption))
    (hmp : u.sve.pendingMovprfx = none := by first | rfl | (with_reducible assumption)) :
    ∃ u', Step Program.pureMem u u' ∧ u'.status = .Running ∧ u'.pc = u.pc + imm26 :=
  ⟨execInstPure (.b imm26) u,
    Step.exec hrun ((fetchState_of_rxWordAt hrx hic).trans hdec) (by intro h; cases h)
      (by simp [execInst, execInstCore, hmp, ExecResult.Rel]),
    hrun, rfl⟩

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

theorem steps_of_mov_trampoline {s0 u : State} {entry target : BitVec 64}
    {movWords : List (BitVec 32)} {bWord : BitVec 32}
    (hreach : Steps Program.pureMem s0 u) (hrun : u.status = .Running) (hpc : u.pc = entry)
    (hmovs : ∀ i (hi : i < movWords.length),
      RxWordAt s0.mem (entry + BitVec.ofNat 64 (4 * i)) movWords[i] ∧ isMovXWord movWords[i] = true)
    (hb : RxWordAt s0.mem (entry + BitVec.ofNat 64 (4 * movWords.length)) bWord ∧
      isBranchToWord (entry + BitVec.ofNat 64 (4 * movWords.length)) target bWord = true)
    (hicache : ∀ a, s0.icache a = .synced := by
      first
      | (intro _; rfl)
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_icache_of_eq; (with_reducible assumption); rfl)
      | (intro a; exact congrFun (by with_reducible assumption) a))
    (hmp : u.sve.pendingMovprfx = none ∨ (s0.sve.pendingMovprfx = none ∧ s0.cpu.sve = false) := by
      first
      | exact Or.inl rfl
      | exact Or.inl (by with_reducible assumption)
      | exact Or.inr ⟨by apply _root_.AtomSep.loadState_pendingMovprfx; (with_reducible assumption),
          by rw [_root_.AtomSep.loadState_cpu (by with_reducible assumption)]; rfl⟩
      | exact Or.inr ⟨by with_reducible assumption, by with_reducible assumption⟩) :
    ∃ v, Steps Program.pureMem s0 v ∧ v.status = .Running ∧ v.pc = target := by
  have hmp_u : u.sve.pendingMovprfx = none :=
    hmp.elim id (fun ⟨h0, hns⟩ => steps_preserves_pendingMovprfx_none hreach h0 hns)
  have hwalk : ∀ k ≤ movWords.length,
      ∃ uk, Steps Program.pureMem s0 uk ∧ uk.status = .Running ∧
        uk.pc = entry + BitVec.ofNat 64 (4 * k) ∧ uk.sve.pendingMovprfx = none := by
    intro k; induction k with
    | zero => intro _; exact ⟨u, hreach, hrun, by simpa using hpc, hmp_u⟩
    | succ k ih =>
      intro hle
      obtain ⟨uk, hsk, hruk, hpck, hmpk⟩ := ih (Nat.le_of_succ_le hle)
      obtain ⟨hrx0, hmov⟩ := hmovs k (Nat.lt_of_succ_le hle)
      have hrx := hpck ▸ rxWordAt_of_steps hsk hrx0
      have hic := hpck ▸ allIcacheSynced_of_rxWordAt_steps hsk hrx0 hicache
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
              have hrn : rn = .xzr := by cases rn <;> first | rfl | cases hmov
              subst hrn
              have hf := (fetchState_of_rxWordAt hrx hic).trans hdec
              have hstep : Step Program.pureMem uk (execInstPure (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) uk) :=
                Step.exec hruk hf (by intro h; cases h) (by simp [execInst, execInstCore, hmpk, ExecResult.Rel])
              refine ⟨execInstPure (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) uk,
                steps_trans hsk (Steps.step hstep (Steps.refl _)), ?_, ?_, ?_⟩
              · dsimp only [execInstPure, execLogicalShift, evalLogical]
                simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hruk]
              · dsimp only [execInstPure, execLogicalShift, evalLogical]
                simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpck]; bv_omega
              · dsimp only [execInstPure, execLogicalShift, evalLogical]
                simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hmpk]
        | _ => cases hmov
  obtain ⟨uEnd, hsEnd, hruEnd, hpcEnd, hmpEnd⟩ := hwalk movWords.length (Nat.le_refl _)
  have hrxB := hpcEnd ▸ rxWordAt_of_steps hsEnd hb.1
  have hicB := hpcEnd ▸ allIcacheSynced_of_rxWordAt_steps hsEnd hb.1 hicache
  have hbr := hb.2; unfold isBranchToWord at hbr
  cases hdecB : decode bWord with
  | none => rw [hdecB] at hbr; cases hbr
  | some inst =>
    rw [hdecB] at hbr
    cases inst with
    | b imm26 =>
      simp only [beq_iff_eq] at hbr
      obtain ⟨v, hstepB, hrv, hpcv⟩ := step_of_b_word hruEnd hrxB hdecB hicB hmpEnd
      exact ⟨v, steps_trans hsEnd (Steps.step hstepB (Steps.refl _)), hrv, by rw [hpcv, hpcEnd, hbr]⟩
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
    (hreach : Steps Program.pureMem s0 u) (hrun : u.status = .Running) (hpc : u.pc = entry)
    (hicache : ∀ a, s0.icache a = .synced := by
      first
      | (intro _; rfl)
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_icache_of_eq; (with_reducible assumption); rfl)
      | (intro a; exact congrFun (by with_reducible assumption) a))
    (hmp : u.sve.pendingMovprfx = none ∨ (s0.sve.pendingMovprfx = none ∧ s0.cpu.sve = false) := by
      first
      | exact Or.inl rfl
      | exact Or.inl (by with_reducible assumption)
      | exact Or.inr ⟨by apply _root_.AtomSep.loadState_pendingMovprfx; (with_reducible assumption),
          by rw [_root_.AtomSep.loadState_cpu (by with_reducible assumption)]; rfl⟩
      | exact Or.inr ⟨by with_reducible assumption, by with_reducible assumption⟩) :
    False := by
  obtain ⟨v, hsv, hrv, hpcv⟩ := steps_of_mov_trampoline hreach hrun hpc hmovs hb hicache hmp
  have hf := havoid v hsv hrv 0 (by decide)
  rw [BitVec.add_zero, hpcv, hbad] at hf; cases hf

/-! ## 5. `stripExecElfImage`, `WellFormed`, `loadState`, & `NoWeirdExec` from ELF Headers -/

/-- Slice region `r` to sub-interval `[off, off + len)` with permission `p`. -/
def sliceRegion (r : Snapshot.Region) (off len : Nat) (p : Perm) : Snapshot.Region :=
  { start := BitVec.ofNat 64 (r.start.toNat + off)
    perm := p
    bytes := (r.bytes.drop off).take len
    nonAnonLen := r.nonAnonLen - off }

/-- Split a single `Snapshot.Region` against `[lo, hi)`: if `r.perm = Perm.rx` and `r` overlaps
    `[lo, hi)`, downgrade the overlap to `Perm.ro` and retain any non-empty `Perm.rx` prefix/suffix. -/
def splitRegionForStrip (lo hi : Nat) (r : Snapshot.Region) : List Snapshot.Region :=
  let rStart := r.start.toNat
  let rEnd := rStart + r.bytes.length
  let cutLo := max rStart lo
  let cutHi := min rEnd hi
  if r.perm == Perm.rx && decide (cutLo < cutHi) then
    let preLen := cutLo - rStart
    let midLen := cutHi - cutLo
    let postLen := rEnd - cutHi
    (if preLen > 0 then [sliceRegion r 0 preLen Perm.rx] else []) ++
      [sliceRegion r preLen midLen Perm.ro] ++
      (if postLen > 0 then [sliceRegion r (preLen + midLen) postLen Perm.rx] else [])
  else [r]

/-- `ElfImage` obtained from `img` by downgrading `Perm.rx` segments on `[lo, hi)` to `Perm.ro`. -/
def stripExecElfImage (lo hi : Nat) (img : ElfImage) : ElfImage :=
  { img with segments := img.segments.flatMap (splitRegionForStrip lo hi) }

private theorem sliceRegion_start_toNat {r : Snapshot.Region} {off len : Nat} {p : Perm}
    (hle : r.start.toNat + off + len ≤ 2 ^ 48) :
    (sliceRegion r off len p).start.toNat = r.start.toNat + off :=
  Nat.mod_eq_of_lt (by omega)

private theorem sliceRegion_bytes_length {r : Snapshot.Region} {off len : Nat} {p : Perm}
    (hle : off + len ≤ r.bytes.length) :
    (sliceRegion r off len p).bytes.length = len := by
  unfold sliceRegion; rw [List.length_take, List.length_drop]; omega

private theorem sliceRegion_alignedValid {r : Snapshot.Region} {off len : Nat} {p : Perm}
    (hvr : regionAlignedValid r = true)
    (hoff : off % Obj.pageSize = 0) (hlen : len > 0 ∧ len % Obj.pageSize = 0)
    (hbound : off + len ≤ r.bytes.length)
    (hp : !(p.w && p.x) = true ∧ (p.r || p.w || p.x) = true) :
    regionAlignedValid (sliceRegion r off len p) = true := by
  unfold regionAlignedValid Arm64.Process.regionAlignedValidFor at hvr ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr ⊢
  have hv : Arm64.Process.arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := by decide
  rw [hv] at hvr ⊢
  rw [sliceRegion_start_toNat (len := len) (by omega), sliceRegion_bytes_length hbound]
  have hpg : Obj.pageSize = 4096 := rfl
  rw [hpg] at hvr hoff hlen ⊢
  refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hlen.1⟩, hlen.2⟩, by omega⟩, hp.1⟩, hp.2⟩

private theorem splitRegionForStrip_ne_nil (lo hi : Nat) (r : Snapshot.Region) :
    splitRegionForStrip lo hi r ≠ [] := by
  unfold splitRegionForStrip; dsimp only; split <;> simp

private theorem splitRegionForStrip_bounds {lo hi : Nat} {r : Snapshot.Region}
    (hvr : regionAlignedValid r = true) :
    ∀ s ∈ splitRegionForStrip lo hi r,
      r.start.toNat ≤ s.start.toNat ∧
      s.start.toNat + s.bytes.length ≤ r.start.toNat + r.bytes.length := by
  unfold regionAlignedValid Arm64.Process.regionAlignedValidFor at hvr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr
  have hv : Arm64.Process.arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := by decide
  rw [hv] at hvr
  unfold splitRegionForStrip; dsimp only; split
  · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    intro s hs; simp only [List.mem_append] at hs
    rcases hs with (h | h) | h
    · split at h
      · simp at h; subst h; rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]; omega
      · cases h
    · simp at h; subst h; rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]; omega
    · split at h
      · simp at h; subst h; rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]; omega
      · cases h
  · intro s hs; simp at hs; subst hs; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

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
        simp only [List.cons_append, List.nil_append, regionsDisjointAndAligned,
          Arm64.Process.regionsDisjointAndAlignedFor, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        exact ⟨⟨hx, hgap x y rfl rfl⟩, hy⟩
    | cons x2 xs' =>
      simp only [List.cons_append, regionsDisjointAndAligned,
        Arm64.Process.regionsDisjointAndAlignedFor, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
      exact ⟨hx.1, ih hx.2 fun a b ha hb => hgap a b (by simpa using ha) hb⟩

private theorem splitRegionForStrip_disjointAndAligned {lo hi : Nat}
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0)
    {r : Snapshot.Region} (hvr : regionAlignedValid r = true) :
    regionsDisjointAndAligned (splitRegionForStrip lo hi r) = true := by
  have hvr' := hvr
  unfold regionAlignedValid Arm64.Process.regionAlignedValidFor at hvr'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr'
  have hv : Arm64.Process.arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := by decide
  rw [hv] at hvr'
  have hpg : Obj.pageSize = 4096 := rfl
  have hrxP : !(Perm.rx.w && Perm.rx.x) = true ∧ (Perm.rx.r || Perm.rx.w || Perm.rx.x) = true := by decide
  have hroP : !(Perm.ro.w && Perm.ro.x) = true ∧ (Perm.ro.r || Perm.ro.w || Perm.ro.x) = true := by decide
  unfold splitRegionForStrip; dsimp only; split
  · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    have hlt := hcond.2
    have hmodLo : (max r.start.toNat lo - r.start.toNat) % Obj.pageSize = 0 := by
      rw [hpg] at hlo hvr' ⊢; rcases Nat.le_total r.start.toNat lo with h | h <;> simp [Nat.max_eq_right, Nat.max_eq_left, h] <;> omega
    have hmodMid : (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo) % Obj.pageSize = 0 := by
      rw [hpg] at hlo hhi hvr' ⊢
      rcases Nat.le_total r.start.toNat lo with h1 | h1 <;> rcases Nat.le_total (r.start.toNat + r.bytes.length) hi with h2 | h2 <;>
        simp [Nat.max_eq_right, Nat.max_eq_left, Nat.min_eq_left, Nat.min_eq_right, h1, h2] <;> omega
    have hmodPost : ((r.start.toNat + r.bytes.length) - min (r.start.toNat + r.bytes.length) hi) % Obj.pageSize = 0 := by
      rw [hpg] at hhi hvr' ⊢; rcases Nat.le_total (r.start.toNat + r.bytes.length) hi with h2 | h2 <;>
        simp [Nat.min_eq_left, Nat.min_eq_right, h2] <;> omega
    have hmodPostOff : ((max r.start.toNat lo - r.start.toNat) +
        (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo)) % Obj.pageSize = 0 := by
      rw [hpg] at hmodLo hmodMid ⊢; omega
    have hvMid := sliceRegion_alignedValid hvr hmodLo ⟨by omega, hmodMid⟩ (by omega) hroP
    by_cases hpre : max r.start.toNat lo - r.start.toNat > 0 <;>
      by_cases hpost : r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi > 0 <;>
      simp only [hpre, hpost, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil,
        regionsDisjointAndAligned, Arm64.Process.regionsDisjointAndAlignedFor,
        Bool.and_eq_true, decide_eq_true_eq]
    · rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega),
          sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega), sliceRegion_start_toNat (by omega)]
      exact ⟨⟨sliceRegion_alignedValid hvr (by decide) ⟨hpre, hmodLo⟩ (by omega) hrxP, by omega⟩,
        ⟨hvMid, by omega⟩, sliceRegion_alignedValid hvr hmodPostOff ⟨hpost, hmodPost⟩ (by omega) hrxP⟩
    · rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega), sliceRegion_start_toNat (by omega)]
      exact ⟨⟨sliceRegion_alignedValid hvr (by decide) ⟨hpre, hmodLo⟩ (by omega) hrxP, by omega⟩, hvMid⟩
    · rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega), sliceRegion_start_toNat (by omega)]
      exact ⟨⟨hvMid, by omega⟩, sliceRegion_alignedValid hvr hmodPostOff ⟨hpost, hmodPost⟩ (by omega) hrxP⟩
    · exact hvMid
  · simpa [regionsDisjointAndAligned, Arm64.Process.regionsDisjointAndAlignedFor] using hvr

theorem regionAlignedValid_of_mem {rs : List Snapshot.Region}
    (h : regionsDisjointAndAligned rs = true) {r : Snapshot.Region} (hr : r ∈ rs) :
    regionAlignedValid r = true := by
  induction rs with
  | nil => cases hr
  | cons x xs ih =>
    cases xs with
    | nil => simp only [List.mem_singleton] at hr; subst hr; exact h
    | cons _ _ =>
      simp only [regionsDisjointAndAligned, Arm64.Process.regionsDisjointAndAlignedFor,
        Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact h.1.1
      · exact ih h.2 hr'

private theorem regionsDisjointAndAligned_flatMap_split {lo hi : Nat}
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0) :
    ∀ (rs : List Snapshot.Region),
      regionsDisjointAndAligned rs = true →
      regionsDisjointAndAligned (rs.flatMap (splitRegionForStrip lo hi)) = true
  | [], _ => rfl
  | [r], h => by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact splitRegionForStrip_disjointAndAligned hlo hhi h
  | r1 :: r2 :: rest, h => by
    simp only [regionsDisjointAndAligned, Arm64.Process.regionsDisjointAndAlignedFor,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hv1, hgap⟩, htail⟩ := h
    have hv2 := regionAlignedValid_of_mem htail List.mem_cons_self
    rw [List.flatMap_cons]
    refine regionsDisjointAndAligned_append (splitRegionForStrip_disjointAndAligned hlo hhi hv1)
      (regionsDisjointAndAligned_flatMap_split hlo hhi (r2 :: rest) htail) fun a b ha hb => ?_
    have ha_mem := List.mem_of_getLast? ha
    have hb_mem : b ∈ splitRegionForStrip lo hi r2 := by
      rw [List.flatMap_cons] at hb
      cases hsp : splitRegionForStrip lo hi r2 with
      | nil => exact absurd hsp (splitRegionForStrip_ne_nil lo hi r2)
      | cons hd tl => rw [hsp, List.cons_append] at hb; cases hb; simp
    have hba := (splitRegionForStrip_bounds hv1 a ha_mem).2
    have hbb := (splitRegionForStrip_bounds hv2 b hb_mem).1
    omega

/-- `stripExecElfImage lo hi img` remains `WellFormed` whenever `lo`/`hi` are page-aligned and
    `img.entry` lies outside `[lo, hi)`. -/
theorem stripExecElfImage_wellFormed {lo hi : Nat} {img : ElfImage}
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0)
    (hwf : img.WellFormed = true) (hentry : inRange lo hi img.entry = false) :
    (stripExecElfImage lo hi img).WellFormed = true := by
  unfold ElfImage.WellFormed ElfImage.WellFormedFor at hwf ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hwf ⊢
  obtain ⟨⟨⟨⟨⟨hne, hphent⟩, hdisj⟩, hexec⟩, hbrkMod⟩, hbrkAll⟩ := hwf
  refine ⟨⟨⟨⟨⟨?_, hphent⟩, regionsDisjointAndAligned_flatMap_split hlo hhi img.segments hdisj⟩, ?_⟩, hbrkMod⟩, ?_⟩
  · cases hseg : img.segments with
    | nil => rw [hseg] at hne; cases hne
    | cons r rs =>
      simp only [stripExecElfImage, hseg, List.flatMap_cons, List.isEmpty_eq_false_iff,
        ne_eq, List.append_eq_nil_iff, not_and]
      intro h0; exact absurd h0 (splitRegionForStrip_ne_nil lo hi r)
  · unfold Arm64.Process.entryInExecRegionFor Arm64.Process.arm64ElfCfg at hexec ⊢
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hexec ⊢
    obtain ⟨heMod, r, hrMem, ⟨⟨hrx, hle1⟩, hle2⟩⟩ := hexec
    refine ⟨heMod, ?_⟩
    have hvr := regionAlignedValid_of_mem hdisj hrMem
    have hvr' := hvr
    unfold regionAlignedValid Arm64.Process.regionAlignedValidFor at hvr'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr'
    have hv : Arm64.Process.arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := by decide
    rw [hv] at hvr'
    have hnotIn : ¬(lo ≤ img.entry.toNat ∧ img.entry.toNat < hi) := by unfold inRange at hentry; simpa using hentry
    unfold stripExecElfImage; dsimp only
    by_cases hsp : (r.perm == Perm.rx && decide (max r.start.toNat lo < min (r.start.toNat + r.bytes.length) hi)) = true
    · have hcutLt : max r.start.toNat lo < min (r.start.toNat + r.bytes.length) hi :=
        (Bool.and_eq_true _ _ |>.mp hsp).2 |> of_decide_eq_true
      by_cases hltLo : img.entry.toNat < lo
      · have hprePos : max r.start.toNat lo - r.start.toNat > 0 := by omega
        have he4 : img.entry.toNat + 4 ≤ lo := by
          have hmod4 : img.entry.toNat % 4 = 0 := by simpa using heMod
          unfold Obj.pageSize at hlo; omega
        refine ⟨sliceRegion r 0 (max r.start.toNat lo - r.start.toNat) Perm.rx,
          List.mem_flatMap.mpr ⟨r, hrMem, by unfold splitRegionForStrip; simp [hsp, hprePos]⟩, ?_⟩
        rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]
        exact ⟨⟨rfl, by omega⟩, by omega⟩
      · have hpostPos : r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi > 0 := by omega
        refine ⟨sliceRegion r
            ((max r.start.toNat lo - r.start.toNat) + (min (r.start.toNat + r.bytes.length) hi - max r.start.toNat lo))
            (r.start.toNat + r.bytes.length - min (r.start.toNat + r.bytes.length) hi) Perm.rx,
          List.mem_flatMap.mpr ⟨r, hrMem, by unfold splitRegionForStrip; simp [hsp, hpostPos]⟩, ?_⟩
        rw [sliceRegion_start_toNat (by omega), sliceRegion_bytes_length (by omega)]
        exact ⟨⟨rfl, by omega⟩, by omega⟩
    · refine ⟨r, List.mem_flatMap.mpr ⟨r, hrMem, by unfold splitRegionForStrip; simp [hsp]⟩, ⟨⟨hrx, hle1⟩, hle2⟩⟩
  · simp only [List.all_eq_true, decide_eq_true_eq] at hbrkAll ⊢
    intro s hs; obtain ⟨r, hrMem, hsMem⟩ := List.mem_flatMap.mp hs
    have hsb := (splitRegionForStrip_bounds (regionAlignedValid_of_mem hdisj hrMem) s hsMem).2
    have hrb := hbrkAll r hrMem
    dsimp only [stripExecElfImage]; omega

theorem loadCellAt_append (xs ys : List Snapshot.Region) (a : BitVec 64) :
    Snapshot.loadCellAt (xs ++ ys) a =
      match Snapshot.loadCellAt xs a with | some v => some v | none => Snapshot.loadCellAt ys a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold Snapshot.loadCellAt at ih ⊢; simp only [List.cons_append, List.findSome?_cons]
    by_cases h : (a - x.start).toNat < x.bytes.length <;> simp only [h, ↓reduceDIte]; exact ih

private theorem loadCellAt_region_eq {r : Snapshot.Region} (hvr : regionAlignedValid r = true)
    (lo hi : Nat) (a : BitVec 64) :
    Snapshot.loadCellAt (splitRegionForStrip lo hi r) a =
      Option.map (fun kv => match stripExecCell (inRange lo hi) a (some kv) with
        | some kv' => kv' | none => kv) (Snapshot.loadCellAt [r] a) := by
  have hvr' := hvr
  unfold regionAlignedValid Arm64.Process.regionAlignedValidFor at hvr'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr'
  have hv : Arm64.Process.arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := by decide
  rw [hv] at hvr'
  have hdiff : ∀ (st len : Nat), st + len ≤ 2 ^ 48 →
      ((a - BitVec.ofNat 64 st).toNat < len ↔ st ≤ a.toNat ∧ a.toNat < st + len) := fun st len hbound => by
    have hst64 : (BitVec.ofNat 64 st).toNat = st := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, hst64]; omega
  have hdiffR : (a - r.start).toNat < r.bytes.length ↔ r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length := by
    simpa [BitVec.ofNat_toNat] using hdiff r.start.toNat r.bytes.length (by omega)
  have hcellSlice : ∀ (off len : Nat) (p : Perm) (_ : off + len ≤ r.bytes.length),
      Snapshot.loadCellAt [sliceRegion r off len p] a =
        if h : r.start.toNat + off ≤ a.toNat ∧ a.toNat < r.start.toNat + off + len then
          some (some (p, { lazyFree := false, anon := if a.toNat - r.start.toNat < r.nonAnonLen then false else true }),
                r.bytes[a.toNat - r.start.toNat]'(by omega))
        else none := fun off len p hb => by
    unfold Snapshot.loadCellAt; simp only [List.findSome?_cons, List.findSome?_nil]
    have hbl := sliceRegion_bytes_length (r := r) (off := off) (len := len) (p := p) hb
    have hst := sliceRegion_start_toNat (r := r) (off := off) (len := len) (p := p) (by omega)
    have hiff : (a - (sliceRegion r off len p).start).toNat < (sliceRegion r off len p).bytes.length ↔
        r.start.toNat + off ≤ a.toNat ∧ a.toNat < r.start.toNat + off + len := by
      rw [hbl]; exact hdiff (r.start.toNat + off) len (by omega)
    by_cases h : r.start.toNat + off ≤ a.toNat ∧ a.toNat < r.start.toNat + off + len
    · have h' := hiff.mpr h; simp only [h, h', ↓reduceDIte]
      have hsub : (a - (sliceRegion r off len p).start).toNat = a.toNat - (r.start.toNat + off) := by
        rw [BitVec.toNat_sub, hst]; omega
      have hidx : (sliceRegion r off len p).bytes[(a - (sliceRegion r off len p).start).toNat]'h' =
          r.bytes[a.toNat - r.start.toNat]'(by omega) := by
        have h1 : (sliceRegion r off len p).bytes[(a - (sliceRegion r off len p).start).toNat]'h' =
            (sliceRegion r off len p).bytes[a.toNat - (r.start.toNat + off)]'(by omega) := by congr 1
        rw [h1]; unfold sliceRegion; simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
      have hanon : (if (a - (sliceRegion r off len p).start).toNat < (sliceRegion r off len p).nonAnonLen then false else true) =
          (if a.toNat - r.start.toNat < r.nonAnonLen then false else true) := by
        rw [hsub]; unfold sliceRegion; dsimp only
        by_cases hna : a.toNat - r.start.toNat < r.nonAnonLen <;>
          simp [hna, show (a.toNat - (r.start.toNat + off) < r.nonAnonLen - off) ↔ (a.toNat - r.start.toNat < r.nonAnonLen) by omega]
      simp only [hidx, hanon]; rfl
    · have h' : ¬((a - (sliceRegion r off len p).start).toNat < (sliceRegion r off len p).bytes.length) :=
        fun hc => h (hiff.mp hc)
      simp only [h, h', ↓reduceDIte]
  unfold splitRegionForStrip; dsimp only; split
  · rename_i hsp; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsp
    obtain ⟨hrx, hcut⟩ := hsp
    rw [loadCellAt_append, loadCellAt_append]
    have hcondSlice : ∀ (off len : Nat) (p : Perm) (hb : off + len ≤ r.bytes.length),
        Snapshot.loadCellAt (if len > 0 then [sliceRegion r off len p] else []) a =
          if h : r.start.toNat + off ≤ a.toNat ∧ a.toNat < r.start.toNat + off + len then
            some (some (p, { lazyFree := false, anon := if a.toNat - r.start.toNat < r.nonAnonLen then false else true }),
                  r.bytes[a.toNat - r.start.toNat]'(by omega))
          else none := fun off len p hb => by
      split
      · exact hcellSlice off len p hb
      · split
        · omega
        · rfl
    rw [hcondSlice 0 _ Perm.rx (by omega), hcellSlice _ _ Perm.ro (by omega), hcondSlice _ _ Perm.rx (by omega)]
    have hsr : Snapshot.loadCellAt [r] a =
        if h : r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length then
          some (some (Perm.rx, { lazyFree := false, anon := if a.toNat - r.start.toNat < r.nonAnonLen then false else true }),
                r.bytes[a.toNat - r.start.toNat]'(by omega))
        else none := by
      unfold Snapshot.loadCellAt; simp only [List.findSome?_cons, List.findSome?_nil]
      by_cases h : r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length
      · have h' := hdiffR.mpr h
        have hsub : (a - r.start).toNat = a.toNat - r.start.toNat := by rw [BitVec.toNat_sub]; omega
        simp only [h, h', ↓reduceDIte]; simp only [hrx, hsub]; rfl
      · simp only [h, show ¬((a - r.start).toNat < r.bytes.length) from fun hc => h (hdiffR.mp hc), ↓reduceDIte]
    rw [hsr]
    by_cases haR : r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length
    · by_cases haIn : lo ≤ a.toNat ∧ a.toNat < hi
      · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left haR]
        simp only [Option.map_some, show inRange lo hi a = true by unfold inRange; simp [haIn],
          stripExecCell, stripExecPerm, beq_self_eq_true, ↓reduceIte]
      · have hbadF : inRange lo hi a = false := by unfold inRange; simp [haIn]
        by_cases hlt : a.toNat < lo
        · rw [dite_eq_left (by omega), dite_eq_left haR]
          simp only [Option.map_some, hbadF, stripExecCell, Bool.false_eq_true, ↓reduceIte]
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left haR]
          simp only [Option.map_some, hbadF, stripExecCell, Bool.false_eq_true, ↓reduceIte]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right haR]; rfl
  · rename_i hnot
    unfold Snapshot.loadCellAt; simp only [List.findSome?_cons, List.findSome?_nil]
    by_cases h : (a - r.start).toNat < r.bytes.length
    · simp only [h, ↓reduceDIte, Option.map_some, stripExecCell, stripExecPerm]
      have haR := hdiffR.mp h
      cases hrx : (r.perm == Perm.rx)
      · cases inRange lo hi a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [hrx, Bool.true_and, decide_eq_true_eq] at hnot
        simp only [show inRange lo hi a = false by unfold inRange; simp; omega, Bool.false_eq_true, ↓reduceIte]
    · simp only [h, ↓reduceDIte, Option.map_none]

private theorem loadCellAt_flatMap_split (lo hi : Nat) (a : BitVec 64) :
    ∀ (rs : List Snapshot.Region),
      regionsDisjointAndAligned rs = true →
      Snapshot.loadCellAt (rs.flatMap (splitRegionForStrip lo hi)) a =
        stripExecCell (inRange lo hi) a (Snapshot.loadCellAt rs a)
  | [], _ => by simp [Snapshot.loadCellAt, stripExecCell]
  | r :: rs, hdisj => by
    have hvr := regionAlignedValid_of_mem hdisj List.mem_cons_self
    have htail : regionsDisjointAndAligned rs = true := by
      cases rs with
      | nil => rfl
      | cons _ _ =>
        simp only [regionsDisjointAndAligned, Arm64.Process.regionsDisjointAndAlignedFor,
          Bool.and_eq_true] at hdisj; exact hdisj.2
    rw [List.flatMap_cons, loadCellAt_append, loadCellAt_region_eq hvr lo hi a,
        loadCellAt_flatMap_split lo hi a rs htail,
        show Snapshot.loadCellAt (r :: rs) a = match Snapshot.loadCellAt [r] a with | some v => some v | none => Snapshot.loadCellAt rs a by simpa using loadCellAt_append [r] rs a]
    cases Snapshot.loadCellAt [r] a with
    | none => rfl
    | some kv =>
      simp only [Option.map_some]
      cases hst : stripExecCell (inRange lo hi) a (some kv) with
      | some _ => rfl
      | none => unfold stripExecCell at hst; split at hst <;> rcases kv with ⟨pv, _⟩ <;> cases pv <;> cases hst

theorem except_ite_err_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {k : Except α β}
    {v : β} (h : (if c then Except.error e else k) = Except.ok v) : ¬c ∧ k = Except.ok v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem buildInitialStack_perm {img : ElfImage} {inputs : ProcessInputs}
    {sp : BitVec 64} {stackReg : Snapshot.Region}
    (hstack : buildInitialStack img inputs = .ok (sp, stackReg)) :
    stackReg.perm = Perm.rw := by
  unfold buildInitialStack Arm64.Process.buildInitialStackFor at hstack
  dsimp only [bind, Except.bind, pure, Except.pure] at hstack
  repeat (replace hstack := (except_ite_err_ok hstack).2)
  cases hstack; rfl

private theorem foldl_bytes_splitRegionForStrip (lo hi : Nat) (r : Snapshot.Region) (acc : Nat) :
    (splitRegionForStrip lo hi r).foldl (fun a x => a + x.bytes.length) acc =
      acc + r.bytes.length := by
  unfold splitRegionForStrip; dsimp only
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have := hcond.2
    split <;> split <;> simp only [sliceRegion, List.append_nil, List.nil_append,
      List.cons_append, List.foldl_cons, List.foldl_nil, List.length_take,
      List.length_drop] <;> omega
  · simp only [List.foldl_cons, List.foldl_nil]

private theorem foldl_bytes_flatMap_split (lo hi : Nat) (rs : List Snapshot.Region) (acc : Nat) :
    (rs.flatMap (splitRegionForStrip lo hi)).foldl (fun a x => a + x.bytes.length) acc =
      rs.foldl (fun a x => a + x.bytes.length) acc := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons,
      foldl_bytes_splitRegionForStrip]
    exact ih _

private theorem foldl_dataBytes_splitRegionForStrip (lo hi : Nat) (r : Snapshot.Region) (acc : Nat) :
    (splitRegionForStrip lo hi r).foldl (fun a x => if x.perm.w then a + x.bytes.length else a) acc =
      if r.perm.w then acc + r.bytes.length else acc := by
  unfold splitRegionForStrip; dsimp only
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rw [hcond.1]
    split <;> split <;> simp only [sliceRegion, Perm.rx, Perm.ro, List.append_nil,
      List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [List.foldl_cons, List.foldl_nil]

private theorem foldl_dataBytes_flatMap_split (lo hi : Nat) (rs : List Snapshot.Region) (acc : Nat) :
    (rs.flatMap (splitRegionForStrip lo hi)).foldl
        (fun a x => if x.perm.w then a + x.bytes.length else a) acc =
      rs.foldl (fun a x => if x.perm.w then a + x.bytes.length else a) acc := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons,
      foldl_dataBytes_splitRegionForStrip]
    exact ih _

/-- Loading `stripExecElfImage lo hi img` (given `WellFormed`) yields `stripExecState (inRange lo hi) s0`. -/
theorem stripExecElfImage_loadState_of_wf {lo hi : Nat} {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State} (hload : img.loadState inputs = .ok s0)
    (hwf' : (stripExecElfImage lo hi img).WellFormed = true) :
    (stripExecElfImage lo hi img).loadState inputs = .ok (stripExecState (inRange lo hi) s0) := by
  unfold ElfImage.loadState at hload ⊢
  dsimp only [bind, Except.bind, pure, Except.pure] at hload ⊢
  obtain ⟨hwfN, hload⟩ := except_ite_err_ok hload
  have hwf : img.WellFormed = true := by simpa using hwfN
  have hdisj : regionsDisjointAndAligned img.segments = true := by
    unfold ElfImage.WellFormed ElfImage.WellFormedFor at hwf
    simp only [Bool.and_eq_true] at hwf; exact hwf.1.1.1.2
  simp only [hwf', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hdirs, hload⟩ := except_ite_err_ok hload
  simp only [hdirs, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hfiles, hload⟩ := except_ite_err_ok hload
  simp only [hfiles, Bool.false_eq_true, ↓reduceIte]
  have hbs : buildInitialStack (stripExecElfImage lo hi img) inputs = buildInitialStack img inputs := rfl
  rw [hbs]
  cases hstack : buildInitialStack img inputs with
  | error _ => rw [hstack] at hload; cases hload
  | ok pr =>
    rcases pr with ⟨sp, stackReg⟩; rw [hstack] at hload
    have hptB : (stripExecElfImage lo hi img).segments.foldl (fun acc r => acc + r.bytes.length) 0 =
        img.segments.foldl (fun acc r => acc + r.bytes.length) 0 :=
      foldl_bytes_flatMap_split lo hi img.segments 0
    have hptD : (stripExecElfImage lo hi img).segments.foldl
          (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0 =
        img.segments.foldl (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0 :=
      foldl_dataBytes_flatMap_split lo hi img.segments 0
    simp only [hptB, hptD]
    obtain ⟨hras, hload⟩ := except_ite_err_ok hload
    simp only [hras, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hrdata, hload⟩ := except_ite_err_ok hload
    simp only [hrdata, Bool.false_eq_true, ↓reduceIte]
    cases hload
    have hstackPerm := buildInitialStack_perm hstack
    have hmemEq :
        (⟨Snapshot.loadCellAt ((stripExecElfImage lo hi img).segments ++ [stackReg])⟩ : Memory) =
        stripExecMem (inRange lo hi) ⟨Snapshot.loadCellAt (img.segments ++ [stackReg])⟩ := by
      ext a
      simp only [stripExecElfImage, stripExecMem, loadCellAt_append,
        loadCellAt_flatMap_split lo hi a img.segments hdisj]
      cases Snapshot.loadCellAt img.segments a with
      | some kv =>
        cases hst : stripExecCell (inRange lo hi) a (some kv) with
        | some _ => rfl
        | none => unfold stripExecCell at hst; split at hst <;> rcases kv with ⟨pv, _⟩ <;> cases pv <;> cases hst
      | none =>
        have hstNone : stripExecCell (inRange lo hi) a none = none := by unfold stripExecCell; split <;> rfl
        rw [hstNone]; unfold Snapshot.loadCellAt; simp only [List.findSome?_cons, List.findSome?_nil]
        by_cases hstR : (a - stackReg.start).toNat < stackReg.bytes.length
        · simp only [hstR, ↓reduceDIte, stripExecCell, stripExecPerm, hstackPerm]
          cases inRange lo hi a <;> simp only [show (Perm.rw == Perm.rx) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        · simp only [hstR, ↓reduceDIte, hstNone]
    simp only [hmemEq, stripExecMem_mapZero]; rfl

/-- Loading `stripExecElfImage lo hi img` yields `stripExecState (inRange lo hi) s0`. -/
theorem stripExecElfImage_loadState {lo hi : Nat} {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0)
    (hentry : inRange lo hi img.entry = false)
    (hload : img.loadState inputs = .ok s0) :
    (stripExecElfImage lo hi img).loadState inputs = .ok (stripExecState (inRange lo hi) s0) := by
  have hwf : img.WellFormed = true := by
    unfold ElfImage.loadState at hload; dsimp only at hload
    exact by simpa using (except_ite_err_ok hload).1
  exact stripExecElfImage_loadState_of_wf hload (stripExecElfImage_wellFormed hlo hhi hwf hentry)

/-! ### Computable `NoWeirdExec` Certificate on ELF Program Headers -/

/-- Decidable check on raw ELF program header table `phTable`: every `PT_LOAD` header with
    `PF_X` also has `PF_R`. -/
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
    unfold insertRegionSorted; split <;> intro h <;> rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr List.mem_cons_self
    · rcases ih h' with rfl | h''
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem q h'')

private theorem parseProgramHeader_execAreRx {bytes ph : List (BitVec 8)}
    {fileSize ePhoff ePhBytes accMaxEnd maxEnd' : Nat}
    {accRegs regs' : List Snapshot.Region} {accPhdr phdr' : BitVec 64}
    (hok : (!(listReadU32LE ph 0 == 1 && (listReadU32LE ph 4 &&& 1) != 0) || ((listReadU32LE ph 4 &&& 4) != 0)) = true)
    (hacc : ∀ r ∈ accRegs, r.perm.x = true → r.perm = Perm.rx)
    (hparse : parseProgramHeader bytes fileSize ph ePhoff ePhBytes accRegs accPhdr accMaxEnd = .ok (regs', phdr', maxEnd')) :
    ∀ r ∈ regs', r.perm.x = true → r.perm = Perm.rx := by
  unfold parseProgramHeader Arm64.Process.parseProgramHeaderFor Arm64.Process.arm64ElfCfg at hparse
  dsimp only [bind, Except.bind, pure, Except.pure] at hparse
  by_cases hc0 : (listReadU32LE ph 0 == 0) = true
  · simp only [hc0, ↓reduceIte] at hparse; cases hparse; exact hacc
  simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hparse
  have hparse := (except_ite_err_ok (except_ite_err_ok hparse).2).2
  by_cases hc6 : (listReadU32LE ph 0 == 6) = true
  · simp only [hc6, ↓reduceIte] at hparse; cases hparse; exact hacc
  simp only [hc6, Bool.false_eq_true, ↓reduceIte] at hparse
  by_cases hcStack : (listReadU32LE ph 0 == 0x6474e551) = true
  · simp only [hcStack, ↓reduceIte] at hparse; have hparse := (except_ite_err_ok hparse).2; cases hparse; exact hacc
  simp only [hcStack, Bool.false_eq_true, ↓reduceIte] at hparse
  by_cases hcOther : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 || (true && listReadU32LE ph 0 == 0x70000002)) = true
  · simp only [hcOther, ↓reduceIte] at hparse; cases hparse; exact hacc
  simp only [hcOther, Bool.false_eq_true, ↓reduceIte] at hparse
  by_cases hp1 : (listReadU32LE ph 0 == 1) = true
  · simp only [hp1, ↓reduceIte] at hparse
    by_cases hmz : (listReadU64LE ph 40 == 0) = true
    · simp only [hmz, ↓reduceIte] at hparse; cases hparse
    simp only [hmz, Bool.false_eq_true, ↓reduceIte] at hparse
    have hparse := (except_ite_err_ok (except_ite_err_ok (except_ite_err_ok (except_ite_err_ok hparse).2).2).2).2
    obtain ⟨hnotwx, hparse⟩ := except_ite_err_ok hparse
    have hparse := (except_ite_err_ok (except_ite_err_ok (except_ite_err_ok hparse).2).2).2
    cases hparse
    intro r hr hrx
    rcases insertRegionSorted_mem hr with rfl | hmem
    · have hpx : ((listReadU32LE ph 4 &&& 1) != 0) = true := hrx
      have hpr : ((listReadU32LE ph 4 &&& 4) != 0) = true := by
        simpa only [hp1, hpx, Bool.true_and, Bool.not_true, Bool.false_or] using hok
      have hpw : ((listReadU32LE ph 4 &&& 2) != 0) = false := by
        simp only [Bool.and_eq_true, not_and] at hnotwx
        cases hw : ((listReadU32LE ph 4 &&& 2) != 0)
        · rfl
        · exact absurd hpx (hnotwx hw)
      change ({ r := (listReadU32LE ph 4 &&& 4) != 0, w := (listReadU32LE ph 4 &&& 2) != 0,
                x := (listReadU32LE ph 4 &&& 1) != 0 } : Perm) = Perm.rx
      rw [hpr, hpw, hpx]; rfl
    · exact hacc r hmem hrx
  · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hparse; cases hparse

private theorem parseProgramHeaders_execAreRx {bytes : List (BitVec 8)} {fileSize ePhoff ePhBytes : Nat} :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs' : List Snapshot.Region)
      (accPhdr phdr' : BitVec 64) (accMaxEnd maxEnd' : Nat),
      checkPhdrsExecAreRx n phTable = true →
      (∀ r ∈ accRegs, r.perm.x = true → r.perm = Perm.rx) →
      parseProgramHeaders bytes fileSize ePhoff ePhBytes n phTable accRegs accPhdr accMaxEnd = .ok (regs', phdr', maxEnd') →
      ∀ r ∈ regs', r.perm.x = true → r.perm = Perm.rx
  | 0, _, _, _, _, _, _, _, _, hacc, hp => by cases hp; exact hacc
  | n + 1, phTable, accRegs, regs', accPhdr, phdr', accMaxEnd, maxEnd', hchk, hacc, hp => by
    unfold checkPhdrsExecAreRx at hchk; simp only [Bool.and_eq_true] at hchk
    unfold parseProgramHeaders Arm64.Process.parseProgramHeadersFor at hp
    dsimp only [bind, Except.bind] at hp
    cases h1 : Arm64.Process.parseProgramHeaderFor Arm64.Process.arm64ElfCfg bytes fileSize phTable ePhoff ePhBytes accRegs accPhdr accMaxEnd with
    | error _ => rw [h1] at hp; cases hp
    | ok res =>
      rcases res with ⟨regs1, phdr1, mx1⟩; rw [h1] at hp
      exact parseProgramHeaders_execAreRx n (phTable.drop 56) regs1 regs' phdr1 phdr' mx1 maxEnd'
        hchk.2 (parseProgramHeader_execAreRx hchk.1 hacc h1) hp

/-- If `ElfImage.parse bytes = .ok img` and `checkPhdrsExecAreRx ePhnum (bytes.drop ePhoff) = true`,
    then every executable segment in `img.segments` has `Perm.rx`. -/
theorem parse_execAreRx {bytes : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse bytes = .ok img)
    (hchk : checkPhdrsExecAreRx (listReadU16LE bytes 56) (bytes.drop (listReadU64LE bytes 32)) = true) :
    ∀ r ∈ img.segments, r.perm.x = true → r.perm = Perm.rx := by
  unfold ElfImage.parse ElfImage.parseFor at hparse
  dsimp only [bind, Except.bind, pure, Except.pure] at hparse
  repeat (replace hparse := (except_ite_err_ok hparse).2)
  cases hph : Arm64.Process.parseProgramHeadersFor Arm64.Process.arm64ElfCfg bytes bytes.length (listReadU64LE bytes 32)
      (listReadU16LE bytes 56 * 56) (listReadU16LE bytes 56)
      (bytes.drop (listReadU64LE bytes 32)) [] 0#64 0 with
  | error _ => rw [hph] at hparse; cases hparse
  | ok res =>
    rcases res with ⟨regs, phdr, mx⟩; rw [hph] at hparse
    cases hsym : parseSymtab bytes bytes.length (listReadU64LE bytes 40)
        (listReadU16LE bytes 58) (listReadU16LE bytes 60) with
    | error _ => rw [hsym] at hparse; cases hparse
    | ok _ =>
      rw [hsym] at hparse; have hparse := (except_ite_err_ok hparse).2; cases hparse
      exact parseProgramHeaders_execAreRx _ _ [] regs 0#64 phdr 0 mx hchk (by simp) hph

/-- Any `s0` loaded by `img.loadState inputs = .ok s0` from an image whose executable segments all
    have `Perm.rx` satisfies `NoWeirdExec s0.mem`. -/
theorem loadState_noWeirdExec {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hseg : ∀ r ∈ img.segments, r.perm.x = true → r.perm = Perm.rx)
    (hload : img.loadState inputs = .ok s0) :
    NoWeirdExec s0.mem := by
  unfold ElfImage.loadState at hload; dsimp only [bind, Except.bind, pure, Except.pure] at hload
  repeat (replace hload := (except_ite_err_ok hload).2)
  cases hstack : buildInitialStack img inputs with
  | error _ => rw [hstack] at hload; cases hload
  | ok pr =>
    rcases pr with ⟨_, stackReg⟩; rw [hstack] at hload
    repeat (replace hload := (except_ite_err_ok hload).2)
    cases hload
    have hstackPerm := buildInitialStack_perm hstack
    refine noWeirdExec_mapZero _ _ fun a hx => ?_
    have hrec : ∀ (rs : List Snapshot.Region),
        (∀ r ∈ rs, r.perm.x = true → r.perm = Perm.rx) →
        (Mem.perm ⟨Snapshot.loadCellAt rs⟩ a).x = true →
        Mem.perm ⟨Snapshot.loadCellAt rs⟩ a = some Perm.rx := fun rs => by
      induction rs with
      | nil => intro _ h; simp [Mem.perm, Snapshot.loadCellAt] at h
      | cons r rs ih =>
        intro hall h; unfold Mem.perm Snapshot.loadCellAt at h ⊢; simp only [List.findSome?_cons] at h ⊢
        by_cases hr : (a - r.start).toNat < r.bytes.length
        · simp only [hr, ↓reduceDIte] at h ⊢; exact congrArg some (hall r List.mem_cons_self h)
        · simp only [hr, ↓reduceDIte] at h ⊢; exact ih (fun r' hr' => hall r' (List.mem_cons_of_mem r hr')) h
    exact hrec (img.segments ++ [stackReg]) (fun r hr hrx => by
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hseg r hr hrx
      · rw [hstackPerm] at hrx; cases hrx) hx

end BugInjection.Proofs.Computational.Tier1b.StripExecAvoid
