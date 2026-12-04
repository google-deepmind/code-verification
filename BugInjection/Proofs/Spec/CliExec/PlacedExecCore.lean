/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import BugInjection.Proofs.Spec.CliExec.TreePatch
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemLine
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemMmap
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls

/-!
# Hook-Free `Program.pureMem` `FastState` Executor (`PlacedExecCore`)

Executable `FastState` runner for `libsignal-cli` binaries under hook-free `Program.pureMem`.
Defines `FastProgPlaced` and `PrebuiltElfPlaced` (on-demand cache-line instruction decoding across
the 64-bit address space), `fastEvalInstPlaced` (combining `FastSyscalls`, exclusives, barriers,
and `FastEval.fastEvalInst`), fuel-bounded and `2 ^ k`-step cached chunk runners, ELF header/segment
prebuild validation, and per-call `FastState` initialization and outcome checkers.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore

open Arm64 Arm64.Mem Arm64.Obj Arm64.Process
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess
  cliAbortStderrBanners cliProcessInputs filesOf)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemLine
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.FastFs
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls

export Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (
  fastSetBrk fastSetBrk_agrees fastSetPhysMemAvail fastSetPhysMemAvail_agrees
  fastNextOracle fastNextOracle_agrees fastStepExclOracle fastStepExclOracle_agrees
  fastFileBytes fastFileBytes_eq fastWritePos fastWritePos_eq
  fastFdBytes fastFdBytes_eq fastAllocFd fastAllocFd_eq
  fastAncestorWalkErrno? fastStrictAncestorWalkErrno?
  fastStrictAncestorWalkErrno?_eq fastAncestorWalkErrno?_eq
  FastOpenVerdict fastCheckOpenFlags fastOpenatPure fastApplyOpenVerdict
  fastExecFcntl fastExecOpenat fastExecClose fastExecRead fastExecWrite
  fastExecFstat fastExecFutex fastExecBrk fastExecMunmap fastExecMremap
  fastExecMmap fastExecMprotect fastExecSyscallPlaced)

/-- Legacy inert scalar bundle retained for checkpoint serialization format compatibility. -/
structure MallocngCallAddrs where
  callocAddr     : BitVec 64 := 0#64
  callocSentinel : BitVec 64 := 0#64
  mallocAddr     : BitVec 64 := 0#64
  mallocSentinel : BitVec 64 := 0#64
  freeAddr       : BitVec 64 := 0#64
  freeSentinel   : BitVec 64 := 0#64
  deriving DecidableEq, Repr

/-- Evaluator for `Instr.stxr` (`STXR*`/`STLXR*`) on `FastState`, corresponding to `execInstWithSvc`. -/
def fastExecStxr (sz : MemWidth) (rs rn rt : Reg) (fs : FastState) : Option FastState :=
  if !FastEvalScalar.fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !fs.mem.canWrite ea sz.bytes then
      none
    else
      let val := fs.readReg64 rt
      let fs1 := fastStepExclOracle fs
      if fs.exclFails.headD false then
        some ((fs1.writeReg .W32 rs 1#64).advancePC)
      else
        some (((fs1.setMem (fs.mem.writeSized sz ea val)).writeReg .W32 rs 0#64).advancePC)

theorem fastExecLdxr_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    (heval : FastEvalScalar.fastExecLdarStlr sz true rn rt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.ldxr sz acq rn rt) s) := by
  have h1 := FastEvalScalar.fastExecLdarStlr_sound h svc heval
  simpa only [execInstWithSvc, ↓reduceIte] using h1

theorem fastExecStxr_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    (heval : fastExecStxr sz rs rn rt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.stxr sz rel rs rn rt) s) := by
  unfold fastExecStxr at heval
  rw [FastEvalScalar.fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp [hal] at heval
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.canWrite_eq h.mem] at heval
      cases hcw : s.mem.canWrite (s.readReg64 rn) sz.bytes
      · simp [hcw] at heval
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        rw [h.exclFails, FastState.readReg64_eq h rt] at heval
        have hstep := fastStepExclOracle_agrees h
        have hmem_eq : (fastStepExclOracle fs).mem = fs.mem := by
          simp [fastStepExclOracle]
        have hs_mem : s.stepExclOracle.mem = s.mem := rfl
        cases hex : s.exclFails.headD false
        · have hwf : s.exclWillFail = false := hex
          simp only [hex, hwf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
          subst heval
          rw [← hmem_eq, ← hs_mem]
          exact FastState.advancePC_agrees
            (FastState.writeReg_agrees
              (FastEvalScalar.writeSized_setMem_agrees hstep sz _ _) .W32 rs 0#64)
        · have hwf : s.exclWillFail = true := hex
          simp only [hex, hwf, ↓reduceIte, Option.some.injEq] at heval ⊢
          subst heval
          exact FastState.advancePC_agrees
            (FastState.writeReg_agrees hstep .W32 rs 1#64)

theorem fastExecBarrier_sound {fs : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) (crm : BitVec 4) (op2 : BitVec 3) :
    fs.advancePC.Agrees (execInstWithSvc svc (.barrier crm op2) s) := by
  simp only [execInstWithSvc]
  exact FastState.advancePC_agrees h

def fastEvalInstPlaced (inst : Arm64.Instr) (fs : FastState) : Option FastState :=
  match inst with
  | .system false 0#16 => fastExecSyscallPlaced fs
  | .ldxr sz _acq rn rt => FastEvalScalar.fastExecLdarStlr sz true rn rt fs
  | .stxr sz _rel rs rn rt => fastExecStxr sz rs rn rt fs
  | .barrier _ _ => some fs.advancePC
  | _ => FastEval.fastEvalInst inst fs

/-- Radix-tree depth covering `2 ^ 62` 32-bit instruction words (`2 ^ 64` bytes). -/
def progPlacedDepth : Nat := 62

def progPlacedWordBound : Nat := 2 ^ progPlacedDepth

/-- Pre-decoded action at word index `idx = pc.toNat / 4 < 2 ^ 62` under `Program.pureMem`. -/
inductive StepEntryPlaced where
  | instr (i : Arm64.Instr)
  | unmapped
  deriving Repr

/-- Hook-free `Program.pureMem` program bundle (`addrs` and `hooks` are inert metadata retained for
checkpoint schema compatibility; `lookupStepEntryPlaced` decodes strictly from `rxLines`). -/
structure FastProgPlaced where
  addrs   : MallocngCallAddrs := {}
  hooks   : BinTree String := .empty
  rxLines : BinTree Line64 := .empty
  deriving Repr

/-- Prebuilt ELF memory lines and program table shared across invocations of an ELF binary. -/
structure PrebuiltElfPlaced where
  baseLines : BinTree Line64
  prog      : FastProgPlaced

/-- Decode word `w < 16` (`4 * w .. 4 * w + 3`) of a 64-byte cache line `line`; returns `.instr`
only when all four bytes are executable and non-writable (`x && !w`, hence `Frozen`). -/
def decodeStepFromLinePlaced (line : Line64) (w : Nat) : StepEntryPlaced :=
  match btGet 6 line (4 * w), btGet 6 line (4 * w + 1),
        btGet 6 line (4 * w + 2), btGet 6 line (4 * w + 3) with
  | some (some (p0, _), b0), some (some (p1, _), b1), some (some (p2, _), b2), some (some (p3, _), b3) =>
    if p0.x && !p0.w && p1.x && !p1.w && p2.x && !p2.w && p3.x && !p3.w then
      match Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
      | some inst => .instr inst
      | none => .unmapped
    else .unmapped
  | _, _, _, _ => .unmapped

/-- Resolve word index `idx = pc.toNat / 4 < 2 ^ 62` directly from `fp.rxLines` (`Program.pureMem`). -/
def lookupStepEntryPlaced (fp : FastProgPlaced) (idx : Nat) : StepEntryPlaced :=
  match btGet 58 fp.rxLines (Nat.div idx 16) with
  | some line => decodeStepFromLinePlaced line (Nat.mod idx 16)
  | none => .unmapped

/-- Direct memory-fetching single-step runner. -/
def fastStepMemPlaced (evalF : Arm64.Instr → FastState → Option FastState) (fs : FastState) :
    Option FastState :=
  match fs.status with
  | .Running =>
    if fs.pc.toNat % 4 == 0 && fs.mem.canExec fs.pc 4 then
      match Arm64.decode (fs.mem.read32 fs.pc) with
      | some inst => evalF inst fs
      | none => none
    else none
  | _ => none

abbrev fastStepPlacedSub : FastState → Option FastState :=
  fastStepMemPlaced fastEvalInstPlaced

/-- Execute one step of `fp` from `fs` under instruction evaluator `evalF`. -/
def fastStepPlacedCore (evalF : Arm64.Instr → FastState → Option FastState)
    (fp : FastProgPlaced) (fs : FastState) : Option FastState :=
  match fs.status with
  | .Running =>
    let va := fs.pc.toNat
    if Nat.beq (Nat.mod va 4) 0 && Nat.blt (Nat.div va 4) progPlacedWordBound then
      match lookupStepEntryPlaced fp (Nat.div va 4) with
      | .instr inst => evalF inst fs
      | .unmapped => none
    else
      none
  | _ => none

abbrev fastStepPlaced : FastProgPlaced → FastState → Option FastState :=
  fastStepPlacedCore fastEvalInstPlaced

/-- Run up to `fuel` steps of `fastStepPlacedCore`, returning early once `fs.status ≠ .Running`. -/
def fastRunStepsPlacedCore (evalF : Arm64.Instr → FastState → Option FastState) :
    Nat → FastProgPlaced → FastState → Option FastState
  | 0, _, fs => some fs
  | fuel + 1, fp, fs =>
    match fs.status with
    | .Running =>
      match fastStepPlacedCore evalF fp fs with
      | some fs' => fastRunStepsPlacedCore evalF fuel fp fs'
      | none => none
    | _ => some fs

abbrev fastRunStepsPlaced : Nat → FastProgPlaced → FastState → Option FastState :=
  fastRunStepsPlacedCore fastEvalInstPlaced

/-- Execute up to `2 ^ k` steps of `fastStepPlacedCore` by recursive doubling. -/
def fastRunPow2PlacedCore (evalF : Arm64.Instr → FastState → Option FastState)
    (fp : FastProgPlaced) : Nat → FastState → Option FastState
  | 0, fs =>
    match fs.status with
    | .Running => fastStepPlacedCore evalF fp fs
    | _ => some fs
  | k + 1, fs =>
    match fs.status with
    | .Running =>
      match fastRunPow2PlacedCore evalF fp k fs with
      | some fs' => fastRunPow2PlacedCore evalF fp k fs'
      | none => none
    | _ => some fs

abbrev fastRunPow2Placed : FastProgPlaced → Nat → FastState → Option FastState :=
  fastRunPow2PlacedCore fastEvalInstPlaced

/-- Reflexive-transitive reachability relation generated by fuel-bounded and `2 ^ k`-step chunks. -/
inductive FastReachablePlacedCore (evalF : Arm64.Instr → FastState → Option FastState)
    (fp : FastProgPlaced) : FastState → FastState → Prop where
  | refl (fs : FastState) : FastReachablePlacedCore evalF fp fs fs
  | chunk {fs1 fs2 : FastState} (fuel : Nat)
      (h : fastRunStepsPlacedCore evalF fuel fp fs1 = some fs2) :
      FastReachablePlacedCore evalF fp fs1 fs2
  | pow2 {fs1 fs2 : FastState} (k : Nat)
      (h : fastRunPow2PlacedCore evalF fp k fs1 = some fs2) :
      FastReachablePlacedCore evalF fp fs1 fs2
  | trans {fs1 fs2 fs3 : FastState}
      (h1 : FastReachablePlacedCore evalF fp fs1 fs2)
      (h2 : FastReachablePlacedCore evalF fp fs2 fs3) :
      FastReachablePlacedCore evalF fp fs1 fs3

abbrev FastReachablePlaced : FastProgPlaced → FastState → FastState → Prop :=
  FastReachablePlacedCore fastEvalInstPlaced

/-- Insert `e : StepEntryPlaced` into `ic` after forcing `e` to constructor WHNF. -/
def btSetStepPlaced (ic : BinTree StepEntryPlaced) (idx : Nat) (e : StepEntryPlaced) :
    BinTree StepEntryPlaced :=
  match e with
  | .instr i => btSet progPlacedDepth ic idx (.instr i)
  | .unmapped => btSet progPlacedDepth ic idx .unmapped

private theorem btSetStepPlaced_eq (ic : BinTree StepEntryPlaced) (idx : Nat)
    (e : StepEntryPlaced) :
    btSetStepPlaced ic idx e = btSet progPlacedDepth ic idx e := by
  cases e <;> rfl

/-- Every populated entry in the depth-62 instruction cache `ic` agrees with
`lookupStepEntryPlaced fp`. -/
def ICachePlacedSound (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced) : Prop :=
  ∀ idx < progPlacedWordBound, ∀ e,
    btGet progPlacedDepth ic idx = some e → lookupStepEntryPlaced fp idx = e

theorem icachePlacedSound_empty (fp : FastProgPlaced) : ICachePlacedSound fp .empty := by
  intro _ _ _ h
  rw [btGet_empty] at h
  nomatch h

/-- Single-step runner that consults and populates `ic : BinTree StepEntryPlaced` on demand. -/
def fastStepCachedPlacedCore (evalF : Arm64.Instr → FastState → Option FastState)
    (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced) (fs : FastState) :
    Option (BinTree StepEntryPlaced × FastState) :=
  match fs.status with
  | .Running =>
    let va := fs.pc.toNat
    if Nat.beq (Nat.mod va 4) 0 && Nat.blt (Nat.div va 4) progPlacedWordBound then
      let idx := Nat.div va 4
      match btGet progPlacedDepth ic idx with
      | some (.instr inst) =>
        match evalF inst fs with
        | some fs' => some (ic, fs')
        | none => none
      | some .unmapped => none
      | none =>
        let e := lookupStepEntryPlaced fp idx
        withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
          match e with
          | .instr inst =>
            match evalF inst fs with
            | some fs' => some (ic', fs')
            | none => none
          | .unmapped => none
    else
      none
  | _ => none

theorem fastStepCachedPlacedCore_eq
    {evalF : Arm64.Instr → FastState → Option FastState}
    {fp : FastProgPlaced} {ic ic' : BinTree StepEntryPlaced} {fs fs' : FastState}
    (hic : ICachePlacedSound fp ic)
    (h : fastStepCachedPlacedCore evalF fp ic fs = some (ic', fs')) :
    ICachePlacedSound fp ic' ∧ fastStepPlacedCore evalF fp fs = some fs' := by
  unfold fastStepCachedPlacedCore at h
  unfold fastStepPlacedCore
  revert h; cases fs.status <;> intro h
  · dsimp only at h ⊢
    split at h
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      have hlt : Nat.div fs.pc.toNat 4 < progPlacedWordBound := by
        simp only [Bool.and_eq_true, Nat.blt_eq] at hcond; exact hcond.2
      cases hget : btGet progPlacedDepth ic (Nat.div fs.pc.toNat 4) with
      | some e =>
        rw [hget] at h
        rw [hic _ hlt e hget]
        cases e with
        | instr inst =>
          dsimp only at h ⊢
          cases hev : evalF inst fs <;> rw [hev] at h
          · nomatch h
          · injection h with hp; injection hp with h1 h2; subst h1 h2; exact ⟨hic, rfl⟩
        | unmapped => nomatch h
      | none =>
        rw [hget] at h
        simp only [withForcedBinTree_eq] at h
        have hic_new : ICachePlacedSound fp (btSetStepPlaced ic (Nat.div fs.pc.toNat 4)
            (lookupStepEntryPlaced fp (Nat.div fs.pc.toNat 4))) := by
          intro j hj e' hgj
          rw [btSetStepPlaced_eq] at hgj
          by_cases hjeq : Nat.div fs.pc.toNat 4 = j
          · subst hjeq
            rw [btGet_btSet_same progPlacedDepth _ ic _ hj] at hgj
            injection hgj
          · rw [btGet_btSet_ne progPlacedDepth _ j ic _ hlt hj hjeq] at hgj
            exact hic j hj e' hgj
        cases he : lookupStepEntryPlaced fp (Nat.div fs.pc.toNat 4) with
        | instr inst =>
          rw [he] at h hic_new
          dsimp only at h ⊢
          cases hev : evalF inst fs <;> rw [hev] at h
          · nomatch h
          · injection h with hp; injection hp with h1 h2; subst h1 h2; exact ⟨hic_new, rfl⟩
        | unmapped =>
          rw [he] at h; nomatch h
    · nomatch h
  all_goals nomatch h

def fastRunPow2CachedPlacedCore
    (evalF : Arm64.Instr → FastState → Option FastState) (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → FastState → Option (BinTree StepEntryPlaced × FastState)
  | 0, ic, fs =>
    match fs.status with
    | .Running => fastStepCachedPlacedCore evalF fp ic fs
    | _ => some (ic, fs)
  | k + 1, ic, fs =>
    match fs.status with
    | .Running =>
      match fastRunPow2CachedPlacedCore evalF fp k ic fs with
      | some (ic1, fs1) => fastRunPow2CachedPlacedCore evalF fp k ic1 fs1
      | none => none
    | _ => some (ic, fs)

theorem fastRunPow2CachedPlacedCore_eq
    {evalF : Arm64.Instr → FastState → Option FastState}
    {fp : FastProgPlaced} {k : Nat} {ic ic' : BinTree StepEntryPlaced} {fs fsf : FastState}
    (hic : ICachePlacedSound fp ic)
    (h : fastRunPow2CachedPlacedCore evalF fp k ic fs = some (ic', fsf)) :
    ICachePlacedSound fp ic' ∧ fastRunPow2PlacedCore evalF fp k fs = some fsf := by
  induction k generalizing ic ic' fs fsf with
  | zero =>
    unfold fastRunPow2CachedPlacedCore at h
    unfold fastRunPow2PlacedCore
    revert h; cases fs.status <;> intro h
    · exact fastStepCachedPlacedCore_eq hic h
    all_goals
      dsimp only at h ⊢
      injection h with hp; injection hp with h1 h2; subst h1 h2; exact ⟨hic, rfl⟩
  | succ n ih =>
    unfold fastRunPow2CachedPlacedCore at h
    unfold fastRunPow2PlacedCore
    revert h; cases fs.status <;> intro h
    · dsimp only at h ⊢
      cases hmid : fastRunPow2CachedPlacedCore evalF fp n ic fs with
      | none => rw [hmid] at h; nomatch h
      | some p =>
        rcases p with ⟨ic1, fs1⟩
        rw [hmid] at h
        obtain ⟨hic1, hr1⟩ := ih hic hmid
        obtain ⟨hic2, hr2⟩ := ih hic1 h
        rw [hr1]; exact ⟨hic2, hr2⟩
    all_goals
      dsimp only at h ⊢
      injection h with hp; injection hp with h1 h2; subst h1 h2; exact ⟨hic, rfl⟩

/-- Execute one `2 ^ k`-step chunk with a fresh `.empty` instruction cache. -/
def fastRunChunkCachedPlacedCore
    (evalF : Arm64.Instr → FastState → Option FastState) (fp : FastProgPlaced) (k : Nat)
    (fs : FastState) : Option FastState :=
  match fastRunPow2CachedPlacedCore evalF fp k .empty fs with
  | some (_, fs') => some fs'
  | none => none

theorem fastRunChunkCachedPlacedCore_eq
    {evalF : Arm64.Instr → FastState → Option FastState}
    {fp : FastProgPlaced} {k : Nat} {fs fsf : FastState}
    (h : fastRunChunkCachedPlacedCore evalF fp k fs = some fsf) :
    fastRunPow2PlacedCore evalF fp k fs = some fsf := by
  unfold fastRunChunkCachedPlacedCore at h
  cases hm : fastRunPow2CachedPlacedCore evalF fp k .empty fs with
  | none => rw [hm] at h; nomatch h
  | some p =>
    rcases p with ⟨ic', fs'⟩
    rw [hm] at h; injection h with heq; subst heq
    exact (fastRunPow2CachedPlacedCore_eq (icachePlacedSound_empty fp) hm).2

abbrev fastRunChunkCachedPlaced : FastProgPlaced → Nat → FastState → Option FastState :=
  fastRunChunkCachedPlacedCore fastEvalInstPlaced

theorem fastRunChunkCachedPlaced_eq {fp : FastProgPlaced} {k : Nat} {fs fsf : FastState}
    (h : fastRunChunkCachedPlaced fp k fs = some fsf) :
    fastRunPow2Placed fp k fs = some fsf :=
  fastRunChunkCachedPlacedCore_eq h

def fastListLenLoop {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => RadixMemAux.withForcedNat (Nat.add acc 1) (fastListLenLoop xs)

private theorem fastListLenLoop_eq {α : Type} :
    ∀ (xs : List α) (acc : Nat), fastListLenLoop xs acc = acc + xs.length
  | [], acc => by simp [fastListLenLoop]
  | _ :: xs, acc => by
    simp only [fastListLenLoop, RadixMemAux.withForcedNat_eq, List.length_cons]
    have hadd : Nat.add acc 1 = acc + 1 := rfl
    rw [hadd, fastListLenLoop_eq xs (acc + 1)]
    omega

def fastListLen {α : Type} (xs : List α) : Nat :=
  fastListLenLoop xs 0

theorem fastListLen_eq {α : Type} (xs : List α) : fastListLen xs = xs.length := by
  simpa only [fastListLen, Nat.zero_add] using fastListLenLoop_eq xs 0

def mapRegionsWithLen (rs : List Snapshot.Region) : List (Snapshot.Region × Nat) :=
  rs.map fun r => RadixMemAux.withForcedNat (fastListLen r.bytes) fun len => (r, len)

theorem mapRegionsWithLen_eq (rs : List Snapshot.Region) :
    mapRegionsWithLen rs = rs.map (fun r => (r, r.bytes.length)) := by
  unfold mapRegionsWithLen
  refine List.map_congr_left fun r _ => ?_
  simp only [RadixMemAux.withForcedNat_eq, fastListLen_eq]

def fastRegionAlignedValid (r : Snapshot.Region) (len : Nat) : Bool :=
  r.start.toNat ≥ Obj.pageSize &&
  r.start.toNat % Obj.pageSize == 0 &&
  len > 0 &&
  len % Obj.pageSize == 0 &&
  r.start.toNat + len ≤ 2 ^ 48 &&
  !(r.perm.w && r.perm.x) &&
  (r.perm.r || r.perm.w || r.perm.x)

def fastRegionsDisjointAndAligned : List (Snapshot.Region × Nat) → Bool
  | [] => true
  | [(r, len)] => fastRegionAlignedValid r len
  | (r1, len1) :: (r2, len2) :: rest =>
    fastRegionAlignedValid r1 len1 &&
    r1.start.toNat + len1 ≤ r2.start.toNat &&
    fastRegionsDisjointAndAligned ((r2, len2) :: rest)

theorem fastRegionsDisjointAndAligned_eq (rs : List Snapshot.Region) :
    fastRegionsDisjointAndAligned (rs.map (fun r => (r, r.bytes.length))) =
      regionsDisjointAndAligned rs := by
  match rs with
  | [] => rfl
  | [r] => rfl
  | r1 :: r2 :: rest =>
    have hrec := fastRegionsDisjointAndAligned_eq (r2 :: rest)
    simp only [List.map_cons] at hrec ⊢
    simp only [fastRegionsDisjointAndAligned, regionsDisjointAndAligned, hrec]
    rfl

def fastEntryInExecRegion (entry : BitVec 64) (regsWithLen : List (Snapshot.Region × Nat)) : Bool :=
  entry.toNat % 4 == 0 &&
  regsWithLen.any fun (r, len) =>
    r.perm.x &&
    r.start.toNat ≤ entry.toNat &&
    entry.toNat + 4 ≤ r.start.toNat + len

theorem fastEntryInExecRegion_eq (entry : BitVec 64) (rs : List Snapshot.Region) :
    fastEntryInExecRegion entry (rs.map (fun r => (r, r.bytes.length))) =
      entryInExecRegion entry rs := by
  simp only [fastEntryInExecRegion, entryInExecRegion, List.any_map]; rfl

/-- Validate `elf` (`WellFormed` and non-wrapping `brkStart ≤ 2 ^ 48`). -/
def checkElfPrebuildOkPlaced (elf : ElfImage) (regsWithLen : List (Snapshot.Region × Nat)) : Bool :=
  !elf.segments.isEmpty &&
  elf.phent == 56 &&
  fastRegionsDisjointAndAligned regsWithLen &&
  fastEntryInExecRegion elf.entry regsWithLen &&
  elf.brkStart.toNat % Obj.pageSize == 0 &&
  regsWithLen.all (fun (r, len) => r.start.toNat + len ≤ elf.brkStart.toNat) &&
  elf.brkStart.toNat ≤ 2 ^ 48

theorem checkElfPrebuildOkPlaced_sound {elf : ElfImage}
    (hok : checkElfPrebuildOkPlaced elf (mapRegionsWithLen elf.segments) = true) :
    elf.WellFormed = true ∧
    (∀ r ∈ elf.segments, r.start.toNat + r.bytes.length ≤ elf.brkStart.toNat) ∧
    elf.brkStart.toNat ≤ 2 ^ 48 := by
  unfold checkElfPrebuildOkPlaced at hok
  rw [mapRegionsWithLen_eq, fastRegionsDisjointAndAligned_eq, fastEntryInExecRegion_eq,
      List.all_map] at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hne, hphent⟩, hdisj⟩, hentry⟩, hbrk_align⟩, hseg⟩, hbrk_48⟩
  have hwf : elf.WellFormed = true := by
    unfold ElfImage.WellFormed
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hne, hphent⟩, hdisj⟩, hentry⟩, hbrk_align⟩, hseg⟩
  have hseg' : ∀ r ∈ elf.segments, r.start.toNat + r.bytes.length ≤ elf.brkStart.toNat := by
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hseg r hr)
  exact ⟨hwf, hseg', of_decide_eq_true hbrk_48⟩

/-- Build the initial `FastState` for `pinputs` by overlaying the initial stack region onto
`pb.baseLines`. -/
def initFastStateFromBasePlacedProcess (elf : ElfImage) (pb : PrebuiltElfPlaced)
    (pinputs : ProcessInputs) : Option FastState :=
  if pinputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) then
    none
  else if pinputs.files.any (fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) then
    none
  else
    match buildInitialStack elf pinputs with
    | .error _ => none
    | .ok (sp, stackRegion) =>
      let top := pinputs.init.stackTop.toNat
      let sz := pinputs.init.stackSize
      RadixMemAux.withForcedNat stackRegion.bytes.length fun stackLen =>
        if sz ≤ top then
          let sb := top - sz
          if elf.brkStart.toNat ≤ sb &&
              sb ≤ stackRegion.start.toNat &&
              stackRegion.start.toNat + stackLen ≤ top &&
              top ≤ 2 ^ 60 then
            let stackCells :=
              regionToCells stackRegion.perm stackRegion.nonAnonLen 0 stackRegion.bytes
            withForcedBinTree (setCellsAt pb.baseLines stackRegion.start.toNat stackCells)
              fun lines =>
                let fm : FastMem := { lines := lines, stackBase := sb, stackTop := top }
                some {
                  regs         := FastRegs.empty
                  sp           := sp
                  pc           := elf.entry
                  pstate       := PState.zero
                  mem          := fm
                  tpidrEl0     := 0#64
                  fpsr         := 0#32
                  brkStart     := elf.brkStart
                  brk          := elf.brkStart
                  physMemAvail := pinputs.init.physMemAvail
                  fs           := initFastFs pinputs
                  oracle       := pinputs.init.oracle
                  oracleIdx    := 0
                  exclFails    := pinputs.init.oracle.exclFails
                  trace        := []
                  status       := .Running
                  sigAltStack  := {}
                }
          else none
        else none

def initFastStateFromBasePlaced (elf : ElfImage) (pb : PrebuiltElfPlaced) (inp : Inputs) :
    Option FastState :=
  initFastStateFromBasePlacedProcess elf pb (cliProcessInputs inp)

def isExitedWith (st : ExecStatus) (code : BitVec 64) : Bool :=
  match st with
  | .Exited c => c == code
  | _ => false

def isSignaledWith (st : ExecStatus) (sig : BitVec 7) : Bool :=
  match st with
  | .Signaled s => s == sig
  | _ => false

/-- Check `.Exited expectedCode` termination with expected `stdout` bytes, empty `stderr`,
and filesystem view. -/
def checkFastExited (fs : FastState) (expectedCode : BitVec 64)
    (expectedStdout : List (BitVec 8))
    (expectedFiles : List (String × List (BitVec 8))) : Bool :=
  isExitedWith fs.status expectedCode &&
  ProcessOutcome.traceStreamBytes .stdout fs.trace == expectedStdout &&
  ProcessOutcome.traceStreamBytes .stderr fs.trace == [] &&
  fastFsMatchesFilesOf fs.fs expectedFiles

def checkFastExited0 (fs : FastState) (expectedStdout : List (BitVec 8))
    (expectedFiles : List (String × List (BitVec 8))) : Bool :=
  checkFastExited fs 0#64 expectedStdout expectedFiles

abbrev sigAbrt : BitVec 7 := 6#7

abbrev fastSigAbrt : BitVec 7 := sigAbrt

def checkFastAborted (fs : FastState) : Bool :=
  isSignaledWith fs.status sigAbrt &&
  ProcessOutcome.traceStreamBytes .stdout fs.trace == [] &&
  cliAbortStderrBanners.contains (ProcessOutcome.traceStreamBytes .stderr fs.trace)

theorem checkFastExited_sound
    {fs : FastState} {sf : State} {code : BitVec 64}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (hag : fs.Agrees sf)
    (hchk : checkFastExited fs code expectedStdout expectedFiles = true) :
    sf.status = .Exited code ∧
      OutcomeMatchesProcess
        (.exited (code.toNat % 256) expectedStdout (filesOf expectedFiles))
        (ProcessOutcome.ofState code sf) := by
  unfold checkFastExited at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hexit, hstdout⟩, hstderr⟩, hfiles⟩
  have hst : sf.status = .Exited code := by
    rw [← hag.status]
    cases h : fs.status <;> simp [isExitedWith, h] at hexit
    exact congrArg ExecStatus.Exited hexit
  have hout_eq : ProcessOutcome.traceStreamBytes .stdout sf.trace = expectedStdout := by
    rw [← hag.trace]
    exact eq_of_beq hstdout
  have herr_eq : ProcessOutcome.traceStreamBytes .stderr sf.trace = [] := by
    rw [← hag.trace]
    exact eq_of_beq hstderr
  have hfs_eq : CryptoVerification.SignalSession.fsView sf.fs = filesOf expectedFiles :=
    fastFsMatchesFilesOf_sound hag.fs hfiles
  exact ⟨hst, rfl, rfl, hout_eq, herr_eq, hfs_eq⟩

theorem checkFastExited0_sound
    {fs : FastState} {sf : State}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (hag : fs.Agrees sf)
    (hchk : checkFastExited0 fs expectedStdout expectedFiles = true) :
    sf.status = .Exited 0#64 ∧
      OutcomeMatchesProcess
        (.exited 0 expectedStdout (filesOf expectedFiles))
        (ProcessOutcome.ofState 0#64 sf) :=
  checkFastExited_sound hag hchk

theorem checkFastAborted_sound
    {fs : FastState} {sf : State}
    (hag : fs.Agrees sf)
    (hchk : checkFastAborted fs = true) :
    sf.status = .Signaled sigAbrt ∧
      OutcomeMatchesProcess .aborted (ProcessOutcome.ofSignal sigAbrt sf) := by
  unfold checkFastAborted at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hsig, hstdout⟩, hstderr⟩
  have hst : sf.status = .Signaled sigAbrt := by
    rw [← hag.status]
    cases h : fs.status <;> simp [isSignaledWith, h] at hsig
    exact congrArg ExecStatus.Signaled hsig
  have hout_eq : ProcessOutcome.traceStreamBytes .stdout sf.trace = [] := by
    rw [← hag.trace]
    exact eq_of_beq hstdout
  have herr_mem : ProcessOutcome.traceStreamBytes .stderr sf.trace ∈ cliAbortStderrBanners := by
    rw [← hag.trace]
    exact List.contains_iff_mem.mp hstderr
  exact ⟨hst, rfl, rfl, hout_eq, herr_mem⟩

end Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore
