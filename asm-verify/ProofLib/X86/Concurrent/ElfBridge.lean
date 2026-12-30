/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.Adequacy
public import ProofLib.X86.Process.ElfInit
public import ProofLib.X86.Process.FastElf
public import ProofLib.X86.Process.StaticCarve
import ProofLib.Core.Object.ElfSliceCore
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelCore
import Iris.BI.DerivedLaws

/-!
# Whole-Binary ELF Bridge for Iris-x86-64 SC Concurrency (`ProofLib.X86.Concurrent.ElfBridge`)

- **Layer / Role**: Untrusted x86-64 concurrency infrastructure (`ProofLib.X86:Proof`, zero `Arm64`
  imports, zero Iris in the TCB).
- **Purpose**: Bridges real compiled static x86-64 ELF64 binaries (`X86.Process.parseElf` +
  `X86.Process.loadState`) directly into `ProofLib.X86.Concurrent.Adequacy`:
  1. **Initial multi-threaded fragment & obligations**: `initMtFrag`,
     `x86MtMachineRelProp_initMtFrag`, `ownMtFrag_initMtFrag`, `loadState_vecHi_kmasks`, and
     `loadState_initMtFrag_obligations` discharging all `mt_wp_adequacy_elfPartialRunsTo`
     side conditions in one step.
  2. **One-shot whole-binary ELF adequacy**: `mt_elf_partial_adequacy_loadState_raw`,
     `mt_elf_partial_adequacy_loadState`, and `mt_elf_partial_adequacy_loadState_stack`
     connecting `X86.Process.loadState` directly into `X86.Process.ElfPartialRunsTo`.
  3. **Byte-range, word, & worker-stack splitting**: `ptsToBytes_split_at`,
     `ptsToBytes_replicate_split`, `ptsToBytes_persist`, `ptsToBytes_to_ptsToUninit`,
     32-bit/64-bit little-endian conversions, and `workerStack_split` / `workerStack_split_4096` /
     `workerStack_split_8192`.
  4. **`memPool` carving & ELF `PT_LOAD` / `CodeAtom` / `.bss` / `.rodata` / main-stack helpers**:
     `sepBigMt`, `memPool_disjoint`, `memPool_sub`, `memPool_split_at_bound`,
     `memPool_split_staticRange`, `memPool_range_split`, `memPool_carve_below`,
     `memPool_carve_ranges`, `memPool_carve_above`, `memPool_carve_range_after`,
     `memPool_of_phdrMapsFileSlice_{rx,rw,ro}`, `memPool_carve_codeBytes`,
     `memPool_carve_ptsToBytes`, `memPool_carve_rodata`, `memPool_carve_bss_zero`,
     `memPool_of_checkPhdrSliceCodeAtom`, `memPool_of_fastCheckCodeAtomWithLoads`,
     `memPool_of_phdrBssRange`, `memPool_of_checkPhdrBssDataAtom`,
     `memPool_of_fastCheckBssAtomWithLoads`, `loadState_mainStack_ptsToBytes`, and
     `loadState_mainStack_full_ptsToBytes`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open AsmCore AsmCore.Process X86 X86.Process X86.World X86.ObjLink
open AtomSep (DiscreteVal DataCellUR DataCellRel CodeCellUR LinuxMemFrag LinuxMemRel)
open Iris Iris.BI Iris.ORA Iris.UORA Iris.CMRA

/-! ## 0. Private BI & `loadState` Helpers -/

private theorem entails_of_eq {Extra : ExtraGF} {P Q : X86MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by
  rw [h]

private theorem except_ite_err {ε α : Type} {c : Bool} {e : ε} {k : Except ε α} {v : α}
    (h : (if c = true then Except.error e else k) = Except.ok v) :
    c = false ∧ k = Except.ok v := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, h⟩

private theorem x86_platformBytes_le : x86ElfCfg.platformBytes.length ≤ 8 := by decide

private theorem opt_op_none {α : Type} [CMRA α] (x : Option α) :
    x • (none : Option α) = x := by
  cases x <;> rfl

private theorem opt_none_op {α : Type} [CMRA α] (x : Option α) :
    (none : Option α) • x = x := by
  cases x <;> rfl

private theorem memPool_addr_eq (addr a : BitVec 64) :
    addr + BitVec.ofNat 64 (a - addr).toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem list_replicate_add {α : Type} (n m : Nat) (x : α) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

private theorem loadState_vecHi_kmasks_aux {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : X86.State}
    (hload : loadState img inputs cpu = .ok s0) :
    s0.vecHi = VecHiFile.empty ∧ s0.kmasks = KMaskRegFile.empty := by
  unfold loadState at hload
  cases hwf : imageWellFormed img with
  | false => simp only [hwf, Bool.not_false, ↓reduceIte, bind, Except.bind] at hload; cases hload
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
    cases hd : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) with
    | true => simp only [hd, ↓reduceIte, bind, Except.bind] at hload; cases hload
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hload
      cases hf : inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) with
      | true => simp only [hf, ↓reduceIte, bind, Except.bind] at hload; cases hload
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hload
        cases hst : buildInitialStack img inputs with
        | error _ => simp only [hst, bind, Except.bind] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp0, stackRegion⟩
          simp only [hst, bind, Except.bind] at hload
          obtain ⟨_, hload⟩ := except_ite_err hload
          obtain ⟨_, hload⟩ := except_ite_err hload
          change Except.ok _ = Except.ok s0 at hload
          injection hload with hs0
          subst hs0
          exact ⟨rfl, rfl⟩

/-- Freshly loaded x86-64 process states always start with empty AVX/AVX-512 upper vector
    and opmask register files (`vecHi = empty`, `kmasks = empty`). -/
theorem loadState_vecHi_kmasks {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : X86.State}
    (hload : loadState img inputs cpu = .ok s0) :
    s0.vecHi = VecHiFile.empty ∧ s0.kmasks = KMaskRegFile.empty :=
  loadState_vecHi_kmasks_aux hload

/-! ## 1. Initial Multi-Threaded Machine Fragment (`initMtFrag`) & Adequacy Obligations -/

/-- Complete initial multi-threaded x86-64 machine fragment for a freshly loaded single-threaded
    process state `s`: owns `mainTid`'s architectural registers, `fsBase`, `gsBase`, signal state,
    shared stdio/filesystem resources, and the full initial memory pool
    `fragMemPool s.mem (fun _ => true)`. -/
@[expose] def initMtFrag (s : X86.State) : X86MtMachineFrag :=
  fragRegsAt mainTid (X86Regs.ofState s) •
  (fragFsBaseAt mainTid (.own 1) s.fsBase •
  (fragGsBaseAt mainTid s.gsBase •
  (fragSigAltStackAt mainTid s.os.sigAltStack •
  (fragSigMaskAt mainTid s.os.sigMask •
  (fragSigPendingAt mainTid s.os.sigPending •
  (fragOfLinux (LinuxMemFrag.fragStdin s.os.fs.stdin) •
  (fragOfLinux (LinuxMemFrag.fragStdout (ProcessOutcome.traceStreamBytes .stdout s.os.trace)) •
  (fragOfLinux (LinuxMemFrag.fragStderr (ProcessOutcome.traceStreamBytes .stderr s.os.trace)) •
  (fragOfLinux (LinuxMemFrag.fragFsEntries (.own 1) s.os.fs.entries) •
  fragMemPool s.mem (fun _ => true))))))))))

private theorem initMtFrag_threads (s : X86.State) (tid : Tid) :
    (initMtFrag s).threads tid =
      if tid = mainTid then
        { regs := some (.excl ⟨X86Regs.ofState s⟩)
          fsBase := some (.own 1, toAgree ⟨s.fsBase⟩)
          gsBase := some (.excl ⟨s.gsBase⟩)
          sigAltStack := some (.excl ⟨s.os.sigAltStack⟩)
          sigMask := some (.excl ⟨s.os.sigMask⟩)
          sigPending := some (.excl ⟨s.os.sigPending⟩) }
      else {} := by
  by_cases ht : tid = mainTid
  · subst ht
    simp only [initMtFrag, X86MtMachineFrag.op_threads, fragRegsAt, fragFsBaseAt, fragGsBaseAt,
      fragSigAltStackAt, fragSigMaskAt, fragSigPendingAt, fragAtTid, fragOfLinux, fragMemPool,
      ↓reduceIte]
    apply X86ThreadCpuFrag.ext <;> rfl
  · simp only [initMtFrag, X86MtMachineFrag.op_threads, fragRegsAt, fragFsBaseAt, fragGsBaseAt,
      fragSigAltStackAt, fragSigMaskAt, fragSigPendingAt, fragAtTid, fragOfLinux, fragMemPool,
      ht, ↓reduceIte]
    apply X86ThreadCpuFrag.ext <;> rfl

private theorem initMtFrag_linux (s : X86.State) :
    (initMtFrag s).linux = (X86.World.initWorldFrag s).linux := by
  simp only [initMtFrag, X86.World.initWorldFrag, X86MtMachineFrag.op_linux,
    X86MachineFrag.op_linux, fragRegsAt, fragFsBaseAt, fragGsBaseAt, fragSigAltStackAt,
    fragSigMaskAt, fragSigPendingAt, fragAtTid, fragOfLinux, fragMemPool,
    X86.World.fragRegs, X86.World.fragFsBase, X86.World.fragFsBaseAt, X86.World.fragGsBase,
    X86.World.fragStdin, X86.World.fragStdout, X86.World.fragStderr, X86.World.fragFsEntries,
    X86.World.ofLinux]
  simp only [← LinuxMemFrag.unit_eq, UORA.unit_left_id]

private theorem initMtFrag_sharedLinuxOnly (s : X86.State) :
    SharedLinuxOnly (initMtFrag s).linux := by
  rw [initMtFrag_linux]
  exact ⟨rfl, rfl, rfl⟩

/-- `X86MtMachineRelProp` holds for `(GhostMtState.ofSingle s, initMtFrag s)` whenever `s` satisfies
    user-VA bounds, signal invariants, empty upper vector/opmask files, and standard initial stdio. -/
theorem x86MtMachineRelProp_initMtFrag {s : X86.State}
    (hva : X86UserVaMapped s.mem)
    (hsig : X86SigStateInv s)
    (hvec : s.vecHi = VecHiFile.empty)
    (hkm : s.kmasks = KMaskRegFile.empty)
    (hstdin : s.os.fs.fds 0#64 = some (AtomSep.stdioStdinFd 0))
    (hfd1 : s.os.fs.fds 1#64 = some AtomSep.stdioOutFd := by rfl)
    (hfd2 : s.os.fs.fds 2#64 = some AtomSep.stdioOutFd := by rfl)
    (hstd : s.os.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.os.fs.stdinPos = 0 := by rfl)
    (hq : s.os.fs.stdinQueue = [] := by rfl)
    (hcwd : s.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s.os.fs.umask = 0o022#16 := by rfl)
    (hofd : AtomSep.FsOfdInv s.os.fs := by first | exact AtomSep.fsOfdInv_ofTree _ | exact AtomSep.fsOfdInv_empty) :
    X86MtMachineRelProp (GhostMtState.ofSingle s) (initMtFrag s) := by
  have hworld := X86.World.x86WorldRel_initWorldFrag hva hsig hstdin hfd1 hfd2 hstd hpos hq hcwd humask hofd
  have hmtSig : X86MtSigStateInv (GhostMtState.ofSingle s) := by
    refine ⟨hsig.2.2, fun t ts hts => ?_⟩
    rw [GhostMtState.ofSingle_threads] at hts
    by_cases ht : t = mainTid
    · subst ht; simp only [beq_self_eq_true, ↓reduceIte] at hts
      injection hts with hts_eq; subst hts_eq
      exact ⟨hsig.1, hsig.2.1⟩
    · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hts; cases hts
  refine ⟨hva, hmtSig, fun tid hne => ?_, initMtFrag_sharedLinuxOnly s, ?_⟩
  · rw [initMtFrag_threads] at hne ⊢
    by_cases ht : tid = mainTid
    · subst ht
      simp only [↓reduceIte]
      refine ⟨ThreadState.ofSingle s, by rw [GhostMtState.ofSingle_threads]; simp, ?_⟩
      refine ⟨⟨rfl, hvec, hkm⟩, ⟨DFrac.valid_own_one, rfl⟩, rfl, rfl, rfl, rfl⟩
    · simp only [ht, ↓reduceIte] at hne
      exact absurd rfl hne
  · rw [initMtFrag_linux]
    have hlin := hworld.2.2.2.2.2.2.2
    have hsh : SharedLinuxOnly (X86.World.initWorldFrag s).linux := ⟨rfl, rfl, rfl⟩
    rcases AtomSep.linuxMemRel_of_os_same
        (os' := { (GhostMtState.ofSingle s).toLinuxOsState with
          sigAltStack := s.os.sigAltStack, sigMask := s.os.sigMask, sigPending := s.os.sigPending })
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlin with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, _, h17⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      by rw [hsh.1]; trivial, by rw [hsh.2.1]; trivial, by rw [hsh.2.2]; trivial, h17⟩

/-- Unpack `ownMtFrag (initMtFrag s)` into individual per-thread and shared Iris assertions. -/
theorem ownMtFrag_initMtFrag {Extra : ExtraGF} (s : X86.State) :
    ownMtFrag (Extra := Extra) (initMtFrag s) =
      iprop(regsOwnAt mainTid (X86Regs.ofState s) ∗
            fsBaseOwnAt mainTid (.own 1) s.fsBase ∗
            gsBaseOwnAt mainTid s.gsBase ∗
            sigAltStackOwnAt mainTid s.os.sigAltStack ∗
            sigMaskOwnAt mainTid s.os.sigMask ∗
            sigPendingOwnAt mainTid s.os.sigPending ∗
            stdinOwn s.os.fs.stdin ∗
            stdoutOwn (ProcessOutcome.traceStreamBytes .stdout s.os.trace) ∗
            stderrOwn (ProcessOutcome.traceStreamBytes .stderr s.os.trace) ∗
            fsOwn (.own 1) s.os.fs.entries ∗
            memPool s.mem (fun _ => true)) := by
  rw [initMtFrag]
  simp only [ownMtFrag_op, regsOwnAt_eq, fsBaseOwnAt_eq, gsBaseOwnAt_eq, sigAltStackOwnAt_eq,
    sigMaskOwnAt_eq, sigPendingOwnAt_eq, stdinOwn_eq, stdoutOwn_eq, stderrOwn_eq, fsOwn_eq,
    memPool_eq]

/-- One-shot discharge of all `mt_wp_adequacy_elfPartialRunsTo` machine obligations for a state
    loaded via `X86.Process.loadState img inputs cpu = .ok s0`. -/
theorem loadState_initMtFrag_obligations {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    s0.status = .Running ∧
    s0.cpu = cpu ∧
    s0.rip = img.entry ∧
    s0.vecHi = VecHiFile.empty ∧
    s0.kmasks = KMaskRegFile.empty ∧
    X86UserVaMapped s0.mem ∧
    X86MtSigStateInv (GhostMtState.ofSingle s0) ∧
    X86MtMachineRelProp (GhostMtState.ofSingle s0) (initMtFrag s0) := by
  obtain ⟨_, hrun, hrip, _, _, _, _, hfs, _, hsm, hsp, hrlim, _⟩ :=
    loadState_state_props hvalid hbrk hload
  have hcpu := loadState_cpu_eq hload
  obtain ⟨hvec, hkm⟩ := loadState_vecHi_kmasks hload
  have hva : X86UserVaMapped s0.mem := loadState_userVaMapped hvalid hbrk hload
  have hsig : X86SigStateInv s0 := ⟨by rw [hsp, hsm]; decide, by rw [hsp]; decide, hrlim⟩
  have hrel : X86MtMachineRelProp (GhostMtState.ofSingle s0) (initMtFrag s0) := by
    refine x86MtMachineRelProp_initMtFrag hva hsig hvec hkm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hfs]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; exact AtomSep.initFsState_cwd_core inputs
    · rw [hfs]; exact AtomSep.initFsState_umask_core inputs
    · rw [hfs]; exact AtomSep.fsOfdInv_initFsState inputs
  exact ⟨hrun, hcpu, hrip, hvec, hkm, hva, hrel.2.1, hrel⟩

/-! ## 2. Byte-Range, Word, & Worker-Stack Splitting Helpers -/

/-- Split `ptsToBytes addr dq bs` at any index `k ≤ bs.length` into `bs.take k` and `bs.drop k`. -/
theorem ptsToBytes_split_at {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac)
    (bs : List (BitVec 8)) (k : Nat) (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs =
      iprop(ptsToBytes addr dq (bs.take k) ∗
            ptsToBytes (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hlen_take : (bs.take k).length = k := List.length_take_of_le hk
  have hlen_sum : (bs.take k).length + (bs.drop k).length ≤ 2 ^ 64 := by
    rw [List.length_take, List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [ptsToBytes_append hlen_sum, hlen_take]

/-- Split a replicated byte buffer `List.replicate (n + m) b` into `n` bytes and `m` bytes. -/
theorem ptsToBytes_replicate_split {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac)
    (b : BitVec 8) (n m : Nat) (hlen : n + m ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate (n + m) b) =
      iprop(ptsToBytes addr dq (List.replicate n b) ∗
            ptsToBytes (addr + BitVec.ofNat 64 n) dq (List.replicate m b)) := by
  rw [list_replicate_add, ptsToBytes_append (by simp; omega)]
  simp only [List.length_replicate]

/-- Freeze fractional ownership `ptsToBytes addr (.own q) bs` into persistent read-only
    `ptsToBytes addr .discard bs`. -/
theorem ptsToBytes_persist {Extra : ExtraGF} (addr : BitVec 64) (q : Qp) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr (.own q) bs ⊢ |==> ptsToBytes addr .discard bs := by
  rw [ptsToBytes_eq, ptsToBytes_eq]
  refine ownMtFrag_update fun ms frame hrel => ?_
  have hsh : SharedLinuxOnly ((fragOfLinux (LinuxMemFrag.fragPtsTo addr .discard bs) • frame).linux) :=
    hrel.2.2.2.1
  refine ⟨hrel.1, hrel.2.1,
    fun t htne => hrel.2.2.1 t (by simpa [fragOfLinux] using htne), hsh, ?_⟩
  refine ⟨fun a c hc => ?_, hrel.2.2.2.2.2⟩
  change (LinuxMemFrag.fragPtsTo addr .discard bs).dataMem a • frame.linux.dataMem a = some c at hc
  by_cases hlen : bs.length ≤ 2 ^ 64
  · by_cases hlt : (a - addr).toNat < bs.length
    · have hpre := hrel.2.2.2.2.1 a
        ((LinuxMemFrag.fragPtsTo addr (.own q) bs).dataMem a • frame.linux.dataMem a |>.getD Csum.invalid)
        (by
          change (LinuxMemFrag.fragPtsTo addr (.own q) bs).dataMem a • frame.linux.dataMem a = _
          simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hlt, ↓reduceDIte]
          cases hfa : frame.linux.dataMem a <;> rfl)
      simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hlt, ↓reduceDIte] at hc hpre
      cases hfa : frame.linux.dataMem a with
      | none =>
        rw [hfa, opt_op_none] at hc hpre
        injection hc with hc_eq; subst hc_eq
        obtain ⟨_, b, hag, hnlf, hr8, hperm⟩ := hpre
        refine ⟨trivial, b, hag, hnlf, hr8, ?_⟩
        rw [hperm]; rfl
      | some cf =>
        rw [hfa] at hc hpre
        cases cf with
        | inl _ => cases hpre
        | invalid => cases hpre
        | inr p =>
          rcases p with ⟨dqf, agf⟩
          injection hc with hc_eq; subst hc_eq
          obtain ⟨hdq, b, hag, hnlf, hr8, hperm⟩ := hpre
          refine ⟨Iris.ORA.Discrete.discrete_valid (DFrac.update_discard 0 (some dqf) hdq.validN),
            b, hag, hnlf, hr8, ?_⟩
          cases dqf with
          | own qf => exact hperm
          | discard =>
            change (match ms.shared.mem.perm a with | some p => p.r | none => false) = true
            rw [hperm]; rfl
          | ownDiscard qf => exact hperm
    · simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hlt, ↓reduceDIte, opt_none_op] at hc
      exact hrel.2.2.2.2.1 a c (by
        change (LinuxMemFrag.fragPtsTo addr (.own q) bs).dataMem a • frame.linux.dataMem a = some c
        simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hlt, ↓reduceDIte, opt_none_op]
        exact hc)
  · simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte] at hc
    exact hrel.2.2.2.2.1 a c (by
      change (LinuxMemFrag.fragPtsTo addr (.own q) bs).dataMem a • frame.linux.dataMem a = some c
      simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte]
      exact hc)

/-- Downgrade exclusive `ptsToBytes addr (.own 1) bs` to uninitialized writable
    `ptsToUninit addr bs.length`. -/
theorem ptsToBytes_to_ptsToUninit {Extra : ExtraGF} (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢ |==> ptsToUninit addr bs.length := by
  rw [ptsToBytes_eq, ptsToUninit_eq]
  refine ownMtFrag_update fun ms frame hrel => ?_
  have hsh : SharedLinuxOnly ((fragOfLinux (LinuxMemFrag.fragPtsToUninit addr bs.length) • frame).linux) :=
    hrel.2.2.2.1
  have hlen : bs.length ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have hpre0 := (AtomSep.linuxMemRel_mono_left hrel.2.2.2.2).1 0#64
      (.inr (.discard, AtomSep.badAgreeByte))
      (by simp only [fragOfLinux, LinuxMemFrag.fragPtsTo, hgt, ↓reduceIte, beq_self_eq_true])
    obtain ⟨_, _, hag, _⟩ := hpre0
    exact AtomSep.badAgreeByte_not_valid (hag ▸ Iris.Agree.toAgree_valid)
  refine ⟨hrel.1, hrel.2.1,
    fun t htne => hrel.2.2.1 t (by simpa [fragOfLinux] using htne), hsh, ?_⟩
  refine ⟨fun a c hc => ?_, hrel.2.2.2.2.2⟩
  change (LinuxMemFrag.fragPtsToUninit addr bs.length).dataMem a • frame.linux.dataMem a = some c at hc
  by_cases hlt : (a - addr).toNat < bs.length
  · have hpre := hrel.2.2.2.2.1 a
      ((LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.linux.dataMem a |>.getD Csum.invalid)
      (by
        change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.linux.dataMem a = _
        simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hlt, ↓reduceDIte]
        cases hfa : frame.linux.dataMem a <;> rfl)
    simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hlt, ↓reduceDIte] at hpre
    simp only [LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hlt] at hc
    cases hfa : frame.linux.dataMem a with
    | none =>
      rw [hfa, opt_op_none] at hc hpre
      injection hc with hc_eq; subst hc_eq
      obtain ⟨_, _, _, hnlf, _, hperm⟩ := hpre
      exact ⟨hperm, hnlf⟩
    | some cf =>
      rw [hfa] at hpre
      cases cf with
      | inl _ => cases hpre
      | invalid => cases hpre
      | inr p =>
        rcases p with ⟨dqf, _⟩
        obtain ⟨hdq, _, _, _, _, _⟩ := hpre
        exfalso
        cases dqf with
        | own qf =>
          have hle : (1 : Qp).val + qf.val ≤ 1 := hdq
          have hpos := qf.property
          have h1 : (1 : Qp).val = 1 := rfl
          grind
        | discard =>
          have hlt1 : (1 : Qp).val < 1 := hdq
          have h1 : (1 : Qp).val = 1 := rfl
          grind
        | ownDiscard qf =>
          have hlt1 : (1 : Qp).val + qf.val < 1 := hdq
          have hpos := qf.property
          have h1 : (1 : Qp).val = 1 := rfl
          grind
  · simp only [LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hlt, opt_none_op] at hc
    exact hrel.2.2.2.2.1 a c (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.linux.dataMem a = some c
      simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hlt, ↓reduceDIte, opt_none_op]
      exact hc)

private theorem leBytes32_of_bytes4 (b0 b1 b2 b3 : BitVec 8) :
    AsmCore.leBytes32 (((b3 ++ b2) ++ b1) ++ b0) = [b0, b1, b2, b3] := by
  unfold AsmCore.leBytes32
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, _root_.decide_true,
       Bool.true_and]
     split
     · first | omega | (congr 1; omega)
     · split
       · first | omega | (congr 1; omega)
       · split <;> first | omega | (congr 1; omega))

private theorem leBytes64_of_bytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AsmCore.leBytes64 (((((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) ++ b1) ++ b0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  unfold AsmCore.leBytes64
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, _root_.decide_true,
       Bool.true_and]
     repeat (split; first | omega | (congr 1; omega))
     first | omega | (congr 1; omega))

/-- Convert 4 contiguous bytes `[b0, b1, b2, b3]` into a 32-bit little-endian `ptsTo32`. -/
theorem ptsTo32_of_ptsToBytes4 {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac)
    (b0 b1 b2 b3 : BitVec 8) :
    ptsToBytes (Extra := Extra) addr dq [b0, b1, b2, b3] =
      ptsTo32 addr dq (((b3 ++ b2) ++ b1) ++ b0) := by
  rw [ptsTo32_eq, leBytes32_of_bytes4]

/-- Convert `List.replicate 4 0#8` into `ptsTo32 addr dq 0#32`. -/
theorem ptsTo32_zero_of_ptsToBytes_replicate4 {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate 4 0#8) = ptsTo32 addr dq 0#32 := by
  rw [ptsTo32_eq]; rfl

/-- Convert 8 contiguous bytes `[b0..b7]` into a 64-bit little-endian `ptsTo64`. -/
theorem ptsTo64_of_ptsToBytes8 {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsToBytes (Extra := Extra) addr dq [b0, b1, b2, b3, b4, b5, b6, b7] =
      ptsTo64 addr dq (((((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) ++ b1) ++ b0) := by
  rw [ptsTo64_eq, leBytes64_of_bytes8]

/-- Convert `List.replicate 8 0#8` into `ptsTo64 addr dq 0#64`. -/
theorem ptsTo64_zero_of_ptsToBytes_replicate8 {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate 8 0#8) = ptsTo64 addr dq 0#64 := by
  rw [ptsTo64_eq]; rfl

/-- Peel one leading 32-bit little-endian zero word from a zero-initialized buffer of length `4 + k`. -/
theorem ptsToBytes_split_ptsTo32 {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac)
    (k : Nat) (hlen : 4 + k ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate (4 + k) 0#8) =
      iprop(ptsTo32 addr dq 0#32 ∗
            ptsToBytes (addr + 4#64) dq (List.replicate k 0#8)) := by
  rw [ptsToBytes_replicate_split addr dq 0#8 4 k hlen, ptsTo32_zero_of_ptsToBytes_replicate4]

/-- Peel one leading 64-bit little-endian zero word from a zero-initialized buffer of length `8 + k`. -/
theorem ptsToBytes_split_ptsTo64 {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac)
    (k : Nat) (hlen : 8 + k ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate (8 + k) 0#8) =
      iprop(ptsTo64 addr dq 0#64 ∗
            ptsToBytes (addr + 8#64) dq (List.replicate k 0#8)) := by
  rw [ptsToBytes_replicate_split addr dq 0#8 8 k hlen, ptsTo64_zero_of_ptsToBytes_replicate8]

/-- Split a zero-initialized worker stack buffer
    `ptsToBytes stackBase (.own 1) (List.replicate totalLen 0#8)` into unused lower slack
    `[stackBase, stackBase + (totalLen - frameBytes))` and an active top frame
    `[(stackBase + totalLen) - frameBytes, stackBase + totalLen)` for a cloned thread starting
    at `rsp = stackBase + BitVec.ofNat 64 totalLen`. -/
theorem workerStack_split {Extra : ExtraGF}
    (stackBase : BitVec 64) (totalLen frameBytes : Nat)
    (hfit : frameBytes ≤ totalLen) (hlen : totalLen ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) stackBase (.own 1) (List.replicate totalLen 0#8) =
      iprop(ptsToBytes stackBase (.own 1) (List.replicate (totalLen - frameBytes) 0#8) ∗
            ptsToBytes ((stackBase + BitVec.ofNat 64 totalLen) - BitVec.ofNat 64 frameBytes)
              (.own 1) (List.replicate frameBytes 0#8)) := by
  have hsum : totalLen = (totalLen - frameBytes) + frameBytes := by omega
  have haddr : stackBase + BitVec.ofNat 64 (totalLen - frameBytes) =
      (stackBase + BitVec.ofNat 64 totalLen) - BitVec.ofNat 64 frameBytes := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  conv => lhs; rw [hsum]
  rw [ptsToBytes_replicate_split stackBase (.own 1) 0#8 (totalLen - frameBytes) frameBytes (by omega),
      haddr]

/-- Specialized 4 KiB worker stack splitter (`totalLen = 4096`). -/
theorem workerStack_split_4096 {Extra : ExtraGF}
    (stackBase : BitVec 64) (frameBytes : Nat) (hfit : frameBytes ≤ 4096) :
    ptsToBytes (Extra := Extra) stackBase (.own 1) (List.replicate 4096 0#8) =
      iprop(ptsToBytes stackBase (.own 1) (List.replicate (4096 - frameBytes) 0#8) ∗
            ptsToBytes ((stackBase + 4096#64) - BitVec.ofNat 64 frameBytes)
              (.own 1) (List.replicate frameBytes 0#8)) :=
  workerStack_split stackBase 4096 frameBytes hfit (by decide)

/-- Specialized 8 KiB worker stack splitter (`totalLen = 8192`). -/
theorem workerStack_split_8192 {Extra : ExtraGF}
    (stackBase : BitVec 64) (frameBytes : Nat) (hfit : frameBytes ≤ 8192) :
    ptsToBytes (Extra := Extra) stackBase (.own 1) (List.replicate 8192 0#8) =
      iprop(ptsToBytes stackBase (.own 1) (List.replicate (8192 - frameBytes) 0#8) ∗
            ptsToBytes ((stackBase + 8192#64) - BitVec.ofNat 64 frameBytes)
              (.own 1) (List.replicate frameBytes 0#8)) :=
  workerStack_split stackBase 8192 frameBytes hfit (by decide)

/-! ## 3. `memPool` Carving & ELF `PT_LOAD` / `CodeAtom` / `.bss` / `.rodata` Helpers -/

/-- Right-associated separating conjunction over a list of `X86MtIPropFor Extra` assertions. -/
@[expose] def sepBigMt {Extra : ExtraGF} : List (X86MtIPropFor Extra) → X86MtIPropFor Extra
  | [] => iprop(emp)
  | P :: ps => iprop(P ∗ sepBigMt ps)

@[simp] theorem sepBigMt_nil {Extra : ExtraGF} :
    sepBigMt (Extra := Extra) [] = (iprop(emp) : X86MtIPropFor Extra) := rfl

@[simp] theorem sepBigMt_cons {Extra : ExtraGF} (P : X86MtIPropFor Extra)
    (ps : List (X86MtIPropFor Extra)) :
    sepBigMt (P :: ps) = iprop(P ∗ sepBigMt ps) := rfl

/-- Split `memPool` over disjoint boolean domains `d1` and `d2`. -/
theorem memPool_disjoint {Extra : ExtraGF} (m : X86.Memory) {d1 d2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(d1 a && d2 a) = true) :
    memPool (Extra := Extra) m (fun a => d1 a || d2 a) =
      iprop(memPool m d1 ∗ memPool m d2) := by
  rw [memPool_eq, memPool_eq, memPool_eq, ← ownMtFrag_op]; congr 1
  exact X86MtMachineFrag.ext (funext fun _ => (UORA.unit_left_id).symm)
    (congrArg X86MachineFrag.linux (X86.World.fragMemPool_disjoint m hdisj))

/-- Restrict a `memPool` to any sub-domain `sub ⊆ dom`, discarding the remainder. -/
theorem memPool_sub {Extra : ExtraGF} (m : X86.Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPool (Extra := Extra) m dom ⊢ memPool m sub := by
  rw [memPool_carve m hsub]
  exact Iris.BI.sep_elim_left

/-- Split the full memory pool `fun _ => true` at address boundary `bound`. -/
theorem memPool_split_at_bound {Extra : ExtraGF} (m : X86.Memory) (bound : Nat) :
    memPool (Extra := Extra) m (fun _ => true) =
      iprop(memPool m (fun a => decide (a.toNat < bound)) ∗
            memPool m (fun a => decide (bound ≤ a.toNat))) := by
  have heq : (fun _ : BitVec 64 => true) =
      (fun a => decide (a.toNat < bound) || decide (bound ≤ a.toNat)) := by
    funext a
    by_cases h : a.toNat < bound
    · simp [h]
    · simp [h, Nat.le_of_not_lt h]
  conv => lhs; rw [heq]
  exact memPool_disjoint m fun a => by
    by_cases h : a.toNat < bound
    · simp [h, Nat.not_le_of_lt h]
    · simp [h]

/-- Split a `staticRangeDom lo hi` memory pool at `lo ≤ cut ≤ hi`. -/
theorem memPool_split_staticRange {Extra : ExtraGF} (m : X86.Memory) {lo cut hi : Nat}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true) :
    memPool (Extra := Extra) m (staticRangeDom lo hi) =
      iprop(memPool m (staticRangeDom lo cut) ∗ memPool m (staticRangeDom cut hi)) := by
  have h1 : lo ≤ cut := of_decide_eq_true hle1
  have h2 : cut ≤ hi := of_decide_eq_true hle2
  have heq : staticRangeDom lo hi = (fun a => staticRangeDom lo cut a || staticRangeDom cut hi a) := by
    funext a
    simp only [staticRangeDom]
    by_cases hlo : lo ≤ a.toNat <;> by_cases hcut : a.toNat < cut <;> by_cases hhi : a.toNat < hi <;>
      simp_all <;> omega
  conv => lhs; rw [heq]
  exact memPool_disjoint m fun a => by
    simp only [staticRangeDom]
    by_cases h : a.toNat < cut <;> simp [h] <;> omega

/-- Split a contiguous `addrRangeDom addr (n1 + n2)` memory pool into `[addr, addr+n1)` and
    `[addr+n1, addr+n1+n2)`. -/
theorem memPool_range_split {Extra : ExtraGF} (m : X86.Memory) (addr : BitVec 64)
    {n1 n2 : Nat} (hsum : n1 + n2 ≤ 2 ^ 64) :
    memPool (Extra := Extra) m (addrRangeDom addr (n1 + n2)) =
      iprop(memPool m (addrRangeDom addr n1) ∗
            memPool m (addrRangeDom (addr + BitVec.ofNat 64 n1) n2)) := by
  have hsub_eq : ∀ a : BitVec 64,
      a - (addr + BitVec.ofNat 64 n1) = (a - addr) - BitVec.ofNat 64 n1 := fun a => by bv_omega
  have hdisj : ∀ a : BitVec 64,
      !(addrRangeDom addr n1 a && addrRangeDom (addr + BitVec.ofNat 64 n1) n2 a) = true := by
    intro a
    by_cases h1 : (a - addr).toNat < n1
    · have h2 : ¬ ((a - (addr + BitVec.ofNat 64 n1)).toNat < n2) := by
        rw [hsub_eq a, BitVec.toNat_sub]
        have hd_lt := (a - addr).isLt
        have hn1 : (BitVec.ofNat 64 n1).toNat = n1 % 2 ^ 64 := BitVec.toNat_ofNat ..
        by_cases hlt : n1 < 2 ^ 64
        · rw [Nat.mod_eq_of_lt hlt] at hn1; rw [hn1]; omega
        · have hn1_eq : n1 = 2 ^ 64 := by omega
          have hn2_eq : n2 = 0 := by omega
          omega
      simp only [addrRangeDom, ElfInitWorldCore.addrRangeDomCore, decide_eq_true h1,
        decide_eq_false h2, Bool.and_false, Bool.not_false, Bool.false_eq_true, decide_false]
    · simp only [addrRangeDom, ElfInitWorldCore.addrRangeDomCore, decide_eq_false h1,
        Bool.false_and, Bool.not_false, Bool.false_eq_true, decide_false]
  have hunion : addrRangeDom addr (n1 + n2) =
      (fun a => addrRangeDom addr n1 a || addrRangeDom (addr + BitVec.ofNat 64 n1) n2 a) := by
    funext a
    by_cases h1 : (a - addr).toNat < n1
    · have h12 : (a - addr).toNat < n1 + n2 := by omega
      simp only [addrRangeDom, ElfInitWorldCore.addrRangeDomCore, decide_eq_true h1,
        decide_eq_true h12, Bool.true_or]
    · have hd_lt := (a - addr).isLt
      have hlt_n1 : n1 < 2 ^ 64 := by omega
      have hn1 : (BitVec.ofNat 64 n1).toNat = n1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_n1]
      have hsubNat : (a - (addr + BitVec.ofNat 64 n1)).toNat = (a - addr).toNat - n1 := by
        rw [hsub_eq a, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hn1]; omega)), hn1]
      simp only [addrRangeDom, ElfInitWorldCore.addrRangeDomCore, decide_eq_false h1,
        Bool.false_or, hsubNat]
      by_cases h2 : (a - addr).toNat < n1 + n2
      · rw [decide_eq_true h2, decide_eq_true (by omega)]
      · rw [decide_eq_false h2, decide_eq_false (by omega)]
  conv => lhs; rw [hunion]
  exact memPool_disjoint m hdisj

/-- Carve a single `[base, base + len)` interval from `memPool m (fun a => decide (lo ≤ a.toNat))`
    when `lo ≤ base.toNat` and `base.toNat + len ≤ 2 ^ 64`. -/
theorem memPool_carve_above {Extra : ExtraGF} {m : X86.Memory} {lo : Nat}
    {base : BitVec 64} {len : Nat}
    (hlo : lo ≤ base.toNat) (hhi : base.toNat + len ≤ 2 ^ 64) :
    memPool (Extra := Extra) m (fun a => decide (lo ≤ a.toNat)) ⊢
      memPool m (addrRangeDom base len) := by
  refine memPool_sub m fun a ha => ?_
  have hiff := ElfInitWorldCore.addrRangeDomCore_iff hhi |>.mp ha
  exact decide_eq_true (Nat.le_trans hlo hiff.1)

/-- Carve a single `[base, base + len)` interval from `memPool m dom`, leaving the remaining
    domain intact. -/
theorem memPool_carve_range_after {Extra : ExtraGF} (m : X86.Memory)
    {dom : BitVec 64 → Bool} {base : BitVec 64} {len : Nat}
    (hsub : ∀ a, addrRangeDom base len a = true → dom a = true) :
    memPool (Extra := Extra) m dom =
      iprop(memPool m (addrRangeDom base len) ∗
            memPool m (fun a => dom a && !addrRangeDom base len a)) :=
  memPool_carve m hsub

private theorem memPool_carve_list_aux {Extra : ExtraGF} (m : X86.Memory)
    (bound : Nat) (hbound : bound ≤ 2 ^ 64) :
    ∀ (ivs : List (BitVec 64 × Nat)) (dom : BitVec 64 → Bool),
      (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ bound) →
      (∀ (i j : Nat) (hi : i < ivs.length) (hj : j < ivs.length),
        i ≠ j → AtomSep.ObjLink.IntervalDisjoint (ivs[i]'hi) (ivs[j]'hj)) →
      (∀ iv ∈ ivs, ∀ a, addrRangeDom iv.1 iv.2 a = true → dom a = true) →
      memPool (Extra := Extra) m dom ⊢
        sepBigMt (ivs.map fun iv => memPool m (addrRangeDom iv.1 iv.2))
  | [], _, _, _, _ => Iris.BI.Affine.affine
  | (base, len) :: rest, dom, hfit, hpair, hdom => by
    simp only [List.map_cons, sepBigMt_cons]
    have hsub1 : ∀ a, addrRangeDom base len a = true → dom a = true :=
      hdom (base, len) (List.mem_cons_self ..)
    rw [memPool_carve m hsub1]
    refine Iris.BI.sep_mono .rfl (memPool_carve_list_aux m bound hbound rest _
      (fun iv hiv => hfit iv (List.mem_cons_of_mem _ hiv))
      (fun i j hi hj hne => hpair (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (by omega))
      ?_)
    intro iv hiv a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hdom iv (List.mem_cons_of_mem _ hiv) a ha, ?_⟩
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hiv
    have hdisj := hpair 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, hjeq] at hdisj
    have hfit1 := hfit (base, len) (List.mem_cons_self ..)
    have hfit2 := hfit iv (List.mem_cons_of_mem _ hiv)
    have ha_iv := (ElfInitWorldCore.addrRangeDomCore_iff (Nat.le_trans hfit2 hbound)).mp ha
    by_cases hbase : addrRangeDom base len a = true
    · exfalso
      have ha_b := (ElfInitWorldCore.addrRangeDomCore_iff (Nat.le_trans hfit1 hbound)).mp hbase
      unfold AtomSep.ObjLink.IntervalDisjoint at hdisj
      omega
    · cases h : addrRangeDom base len a <;> simp_all

/-- Batch-carve a pairwise-disjoint list of intervals below `bound` from
    `memPool m (fun a => decide (a.toNat < bound))`. -/
theorem memPool_carve_below {Extra : ExtraGF} {m : X86.Memory}
    {ivs : List (BitVec 64 × Nat)} {bound : Nat}
    (hbound : bound ≤ 2 ^ 64)
    (hdisj : AtomSep.ObjLink.rangesDisjointIn ivs bound = true) :
    memPool (Extra := Extra) m (fun a => decide (a.toNat < bound)) ⊢
      sepBigMt (ivs.map fun iv => memPool m (addrRangeDom iv.1 iv.2)) := by
  obtain ⟨hfit, hpair⟩ := AtomSep.ObjLink.rangesDisjointIn_sound hdisj
  refine memPool_carve_list_aux m bound hbound ivs _ hfit hpair ?_
  intro iv hiv a ha
  have hfit_iv := hfit iv hiv
  have ha_iv := (ElfInitWorldCore.addrRangeDomCore_iff (Nat.le_trans hfit_iv hbound)).mp ha
  exact decide_eq_true (Nat.lt_of_lt_of_le ha_iv.2 hfit_iv)

/-- Batch-carve a pairwise-disjoint list of intervals anywhere in `[0, 2^64)` from
    `memPool m (fun _ => true)`. -/
theorem memPool_carve_ranges {Extra : ExtraGF} {m : X86.Memory}
    {ivs : List (BitVec 64 × Nat)}
    (hdisj : AtomSep.ObjLink.rangesDisjointIn ivs (2 ^ 64) = true) :
    memPool (Extra := Extra) m (fun _ => true) ⊢
      sepBigMt (ivs.map fun (base, len) => memPool m (addrRangeDom base len)) := by
  obtain ⟨hfit, hpair⟩ := AtomSep.ObjLink.rangesDisjointIn_sound hdisj
  exact memPool_carve_list_aux m (2 ^ 64) (Nat.le_refl _) ivs (fun _ => true) hfit hpair
    (fun _ _ _ _ => rfl)

/-- Convert a carved `Perm.rx` memory-pool range into persistent `codeBytes` + `ptsToBytes .discard`. -/
theorem memPool_range_rx {Extra : ExtraGF} (m : X86.Memory) (addr : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool (Extra := Extra) m (addrRangeDom addr bs.length) =
      iprop(codeBytes addr bs ∗ ptsToBytes addr .discard bs) := by
  rw [memPool_eq, codeBytes_eq, ptsToBytes_eq, ← ownMtFrag_op]; congr 1
  exact X86MtMachineFrag.ext (funext fun _ => (UORA.unit_left_id).symm)
    (congrArg X86MachineFrag.linux (X86.World.fragMemPool_range_rx m addr bs hlen hrx))

/-- Convert a carved `Perm.ro` memory-pool range into persistent `ptsToBytes .discard`. -/
theorem memPool_range_ro {Extra : ExtraGF} (m : X86.Memory) (addr : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool (Extra := Extra) m (addrRangeDom addr bs.length) =
      ptsToBytes addr .discard bs := by
  rw [memPool_eq, ptsToBytes_eq]; congr 1
  exact X86MtMachineFrag.ext rfl
    (congrArg X86MachineFrag.linux (X86.World.fragMemPool_range_ro m addr bs hlen hro))

/-- Convert a carved `Perm.rw` memory-pool range into exclusive `ptsToBytes (.own 1)`. -/
theorem memPool_range_rw {Extra : ExtraGF} (m : X86.Memory) (addr : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool (Extra := Extra) m (addrRangeDom addr bs.length) =
      ptsToBytes addr (.own 1) bs := by
  rw [memPool_eq, ptsToBytes_eq]; congr 1
  exact X86MtMachineFrag.ext rfl
    (congrArg X86MachineFrag.linux (X86.World.fragMemPool_range_rw m addr bs hlen hrw))

/-- Convert a carved `Perm.ro` or `Perm.rx` memory-pool range into persistent `ptsToBytes .discard`
    (discarding any code-memory permission if the range lies in a `Perm.rx` segment). -/
theorem memPool_range_ro_or_rx {Extra : ExtraGF} (m : X86.Memory) (addr : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      (m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∨
       m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx) ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool (Extra := Extra) m (addrRangeDom addr bs.length) ⊢
      ptsToBytes addr .discard bs := by
  have hsplit : fragMemPool m (addrRangeDom addr bs.length) =
      fragOfLinux (LinuxMemFrag.fragPtsTo addr .discard bs) •
        fragOfLinux { dataMem := fun _ => none
                      codeMem := (X86.World.fragMemPool m (addrRangeDom addr bs.length)).linux.codeMem
                      os := {} } := by
    apply X86MtMachineFrag.ext (funext fun _ => (UORA.unit_left_id).symm)
    apply LinuxMemFrag.ext
    · funext a
      change (X86.World.fragMemPool m (addrRangeDom addr bs.length)).linux.dataMem a =
        (LinuxMemFrag.fragPtsTo addr .discard bs).dataMem a • (none : Option DataCellUR)
      rw [opt_op_none]
      by_cases hlt : (a - addr).toNat < bs.length
      · have ⟨hp, hlf, hr⟩ := hro (a - addr).toNat hlt
        rw [memPool_addr_eq] at hp hlf hr
        rcases hp with hpro | hprx
        · simp only [X86.World.fragMemPool, X86.World.ofLinux, LinuxMemFrag.fragPtsTo,
            addrRangeDom, ElfInitWorldCore.addrRangeDomCore, hlen, hlt,
            decide_eq_true_eq, ↓reduceIte, ↓reduceDIte, hpro, hlf, hr]
          rfl
        · simp only [X86.World.fragMemPool, X86.World.ofLinux, LinuxMemFrag.fragPtsTo,
            addrRangeDom, ElfInitWorldCore.addrRangeDomCore, hlen, hlt,
            decide_eq_true_eq, ↓reduceIte, ↓reduceDIte, hprx, hlf, hr]
          rfl
      · simp only [X86.World.fragMemPool, X86.World.ofLinux, LinuxMemFrag.fragPtsTo,
          addrRangeDom, ElfInitWorldCore.addrRangeDomCore, hlen, hlt,
          decide_eq_true_eq, ↓reduceIte, ↓reduceDIte]
    · funext a
      change (X86.World.fragMemPool m (addrRangeDom addr bs.length)).linux.codeMem a =
        (none : Option CodeCellUR) • (X86.World.fragMemPool m (addrRangeDom addr bs.length)).linux.codeMem a
      exact (opt_none_op _).symm
    · exact (UORA.unit_left_id).symm
  rw [memPool_eq, ptsToBytes_eq, hsplit, ownMtFrag_op]
  exact Iris.BI.sep_elim_left

/-- Convert a carved RX (`PF_R | PF_X`, non-`PF_W`) ELF `PT_LOAD` file slice into persistent
    `codeBytes vaddr slice ∗ ptsToBytes vaddr .discard slice`. -/
theorem memPool_of_phdrMapsFileSlice_rx {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2 = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom vaddr len) =
      iprop(codeBytes vaddr slice ∗ ptsToBytes vaddr .discard slice) := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    AtomSep.ObjLink.phdrMapsFileSlice_rx_sound_for hparse (elfMemLoaded_of_loadState hload)
      hhdr hslice hphdr
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact memPool_range_rx s0.mem vaddr slice (by omega) fun i hi =>
    let hc := hcells i (hlen_eq ▸ hi)
    ⟨hc.1, hc.2.1, hc.2.2⟩

/-- Carve a read-exec `PT_LOAD` byte range into persistent `codeBytes vaddr slice`. -/
theorem memPool_carve_codeBytes {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2 = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom vaddr len) ⊢
      codeBytes vaddr slice := by
  rw [memPool_of_phdrMapsFileSlice_rx hparse hload hhdr hslice hphdr]
  exact Iris.BI.sep_elim_left

/-- Carve a verified `X86.ObjLink.CodeAtom` proven via `checkPhdrSliceCodeAtom` into persistent
    `codeBytes (pl.atomAddr atom.id) slice ∗ ptsToBytes (pl.atomAddr atom.id) .discard slice`
    together with the pure realization witness `codeAtomRealizesSlice atom pl slice = true`. -/
theorem memPool_of_checkPhdrSliceCodeAtom {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.bytes.length)
    (hcheck : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.bytes.length) ⊢
      iprop(⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
            codeBytes (pl.atomAddr atom.id) slice ∗
            ptsToBytes (pl.atomAddr atom.id) .discard slice) := by
  have hch := Bool.and_eq_true_iff.mp hcheck
  have hphdr := hch.1
  have hreal := hch.2
  obtain ⟨hhdr_len, hphdr_exact⟩ := AtomSep.ObjLink.phdrMapsFileSlice_take_exact_for hphdr
  let nHdr := AsmCore.Process.listReadU16LE hdrBytes 56
  have htake_eq : hdrBytes.take (64 + 56 * nHdr) = elfBytes.take (64 + 56 * nHdr) := by
    have hhdr_len' : (elfBytes.take (64 + 56 * ePhnum)).length ≥ 64 + 56 * nHdr := by
      rw [← hhdr]; exact hhdr_len
    have hle : 64 + 56 * nHdr ≤ 64 + 56 * ePhnum := by
      rw [List.length_take] at hhdr_len'
      omega
    rw [hhdr, List.take_take, Nat.min_eq_left hle]
  have heq := memPool_of_phdrMapsFileSlice_rx (Extra := Extra) hparse hload htake_eq hslice hphdr_exact
  rw [heq]
  exact Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hreal) .rfl)

/-- Fast-path `CodeAtom` carving via `X86.ObjLink.fastCheckCodeAtomWithLoads`. -/
theorem memPool_of_fastCheckCodeAtomWithLoads {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {loads : List FastElfCore.ParsedPtLoad}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.bytes.length)
    (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    (hcheck : fastCheckCodeAtomWithLoads loads fileOff atom pl slice = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.bytes.length) ⊢
      iprop(⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
            codeBytes (pl.atomAddr atom.id) slice ∗
            ptsToBytes (pl.atomAddr atom.id) .discard slice) :=
  memPool_of_checkPhdrSliceCodeAtom hparse hload hhdr hslice
    (fastCheckCodeAtomWithLoads_sound hv hcheck)

/-- Convert a carved RW (`PF_R | PF_W`, non-`PF_X`) ELF `PT_LOAD` file slice into exclusive
    writable `ptsToBytes vaddr (.own 1) slice`. -/
theorem memPool_of_phdrMapsFileSlice_rw {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 6 1 = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom vaddr len) =
      ptsToBytes vaddr (.own 1) slice := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    AtomSep.ObjLink.phdrMapsFileSlice_rw_sound_for hparse (elfMemLoaded_of_loadState hload)
      hhdr hslice hphdr
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact memPool_range_rw s0.mem vaddr slice (by omega) fun i hi =>
    let hc := hcells i (hlen_eq ▸ hi)
    ⟨hc.1, hc.2.1, hc.2.2⟩

/-- Alias for `memPool_of_phdrMapsFileSlice_rw`: carve a writable `.data` byte range out of
    `memPool` into exclusive `ptsToBytes vaddr (.own 1) slice`. -/
theorem memPool_carve_ptsToBytes {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 6 1 = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom vaddr len) ⊢
      ptsToBytes vaddr (.own 1) slice :=
  entails_of_eq (memPool_of_phdrMapsFileSlice_rw hparse hload hhdr hslice hphdr)

/-- Convert a carved RO (`PF_R`, non-`PF_W`, covering both `Perm.ro` and `Perm.rx` segments)
    ELF `PT_LOAD` file slice into persistent read-only `ptsToBytes vaddr .discard slice`. -/
theorem memPool_of_phdrMapsFileSlice_ro {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 4 2 = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom vaddr len) ⊢
      ptsToBytes vaddr .discard slice := by
  obtain ⟨hbrk_le, hlen_eq, _, pFlags, hwant, hforbid, hcells⟩ :=
    AtomSep.ObjLink.phdrMapsFileSlice_sound_for hparse (elfMemLoaded_of_loadState hload)
      hhdr hslice hphdr
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  refine memPool_range_ro_or_rx s0.mem vaddr slice (by omega) fun i hi => ?_
  have hc := hcells i (hlen_eq ▸ hi)
  have hperm_ro_rx : s0.mem.perm (vaddr + BitVec.ofNat 64 i) = some Perm.ro ∨
      s0.mem.perm (vaddr + BitVec.ofNat 64 i) = some Perm.rx := by
    rw [hc.1, hwant, hforbid]
    cases hx : (pFlags &&& 1 != 0)
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact ⟨hperm_ro_rx, hc.2.1, hc.2.2⟩

/-- Alias for `memPool_of_phdrMapsFileSlice_ro`: carve read-only `.rodata` into persistent
    `ptsToBytes vaddr .discard slice`. -/
theorem memPool_carve_rodata {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 4 2 = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom vaddr len) ⊢
      ptsToBytes vaddr .discard slice :=
  memPool_of_phdrMapsFileSlice_ro hparse hload hhdr hslice hphdr

/-- Convert a carved `.bss` range (`anyProgramHeader (phdrEntryMapsBssRange vaddr len)`) into
    exclusive zero-initialized `ptsToBytes vaddr (.own 1) (List.replicate len 0#8)`. -/
theorem memPool_of_phdrBssRange {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes : List (BitVec 8)} {ePhnum len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hhdr_ok : elf64HeaderOk hdrBytes ePhnum = true)
    (hphdr : AtomSep.ObjLink.anyProgramHeader (AtomSep.ObjLink.phdrEntryMapsBssRange vaddr len)
        ePhnum (hdrBytes.drop 64) = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom vaddr len) =
      ptsToBytes vaddr (.own 1) (List.replicate len 0#8) := by
  obtain ⟨hbrk_le, _, hcells⟩ :=
    AtomSep.ObjLink.phdrBssRange_sound_for hparse (elfMemLoaded_of_loadState hload)
      hhdr hhdr_ok hphdr
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  have hrep_len : (List.replicate len 0#8).length = len := List.length_replicate
  conv => lhs; rw [← hrep_len]
  refine memPool_range_rw s0.mem vaddr (List.replicate len 0#8) (by omega) fun i hi => ?_
  have hc := hcells i (hrep_len ▸ hi)
  simp only [List.getElem_replicate]
  exact ⟨hc.1, hc.2.1, hc.2.2⟩

/-- Alias for `memPool_of_phdrBssRange`: carve zero-initialized `.bss` into exclusive
    `ptsToBytes vaddr (.own 1) (List.replicate len 0#8)`. -/
theorem memPool_carve_bss_zero {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes : List (BitVec 8)} {ePhnum len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hhdr_ok : elf64HeaderOk hdrBytes ePhnum = true)
    (hphdr : AtomSep.ObjLink.anyProgramHeader (AtomSep.ObjLink.phdrEntryMapsBssRange vaddr len)
        ePhnum (hdrBytes.drop 64) = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom vaddr len) ⊢
      ptsToBytes vaddr (.own 1) (List.replicate len 0#8) :=
  entails_of_eq (memPool_of_phdrBssRange hparse hload hhdr hhdr_ok hphdr)

/-- Carve a verified `.bss` `ObjDataAtom` (`checkPhdrBssDataAtom`) into exclusive zero-initialized
    `ptsToBytes (pl.atomAddr atom.id) (.own 1) (List.replicate atom.size 0#8)`. -/
theorem memPool_of_checkPhdrBssDataAtom {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hcheck : checkPhdrBssDataAtom hdrBytes atom pl = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) =
      ptsToBytes (pl.atomAddr atom.id) (.own 1) (List.replicate atom.size 0#8) := by
  have h1 := Bool.and_eq_true_iff.mp hcheck
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hhdr_ok := h2.2
  have hphdr := h1.2
  obtain ⟨hbrk_le, _, hcells⟩ :=
    AtomSep.ObjLink.phdrBssRange_sound_for hparse (elfMemLoaded_of_loadState hload)
      hhdr hhdr_ok hphdr
  dsimp only [x86RelocArch] at hbrk_le hcells
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  have hrep_len : (List.replicate atom.size 0#8).length = atom.size := List.length_replicate
  conv => lhs; rw [← hrep_len]
  refine memPool_range_rw s0.mem (pl.atomAddr atom.id) (List.replicate atom.size 0#8) (by omega)
    fun i hi => ?_
  have hc := hcells i (hrep_len ▸ hi)
  simp only [List.getElem_replicate]
  exact ⟨hc.1, hc.2.1, hc.2.2⟩

/-- Fast-path `.bss` `ObjDataAtom` carving via `X86.ObjLink.fastCheckBssAtomWithLoads`. -/
theorem memPool_of_fastCheckBssAtomWithLoads {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List FastElfCore.ParsedPtLoad}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    (hcheck : fastCheckBssAtomWithLoads loads atom pl = true) :
    memPool (Extra := Extra) s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) =
      ptsToBytes (pl.atomAddr atom.id) (.own 1) (List.replicate atom.size 0#8) :=
  memPool_of_checkPhdrBssDataAtom hparse hload hhdr
    (fastCheckBssAtomWithLoads_sound hv hcheck)

/-! ## 4. Main-Thread Stack Extraction & One-Shot ELF Adequacy -/

private theorem loadState_stack_zero_cell {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0)
    {a : BitVec 64}
    (hlo : execveStackBaseNat inputs ≤ a.toNat)
    (hhi : a.toNat < (s0.regs.get .rsp).toNat) :
    s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false ∧ s0.mem.read8 a = 0#8 := by
  obtain ⟨hwf, _, _, hrsp, _, _, _, _, _, _, _, _, hmem⟩ :=
    loadState_state_props hvalid hbrk hload
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩ :=
    ElfInitCore.execve_nat_bounds_for x86_platformBytes_le hvalid
  have htask : x86Assumptions.taskSize < 2 ^ 64 := by decide
  have ha_ge_sbm : STACK_BASE_MIN ≤ a.toNat := Nat.le_trans hb1 hlo
  have ha_lt_sp : a.toNat < (execveInitialSp inputs).toNat := hrsp ▸ hhi
  have hsub_stk : (a - execveStackBase inputs).toNat = a.toNat - execveStackBaseNat inputs := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hb8]; exact hlo)), hb8]
  have hsub_sp : ¬ ((a - execveInitialSp inputs).toNat <
      (execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry).length) := by
    have hflen := ElfInitCore.length_execveFrameBytesFor x86ElfCfg img.phdrVaddr img.phent
      img.phnum img.entry hvalid.2.1.1.random16
    have hfr_le : (execveInitialSp inputs).toNat +
        (execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry).length ≤
          inputs.init.stackTop.toNat := by
      dsimp only [execveInitialSp, execveFrameBytes]
      rw [hb7, hflen]
      omega
    have hwrap := BitVec.toNat_sub a (execveInitialSp inputs)
    omega
  have hload_cell : Snapshot.loadCellAt (img.segments ++
      [{ start := execveInitialSp inputs
         perm  := Perm.rw
         bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }]) a = none := by
    rw [ElfInitCore.loadCellAt_above_brk_for _ hwf hbrk ha_ge_sbm]
    unfold Snapshot.loadCellAt
    simp only [List.findSome?_cons, List.findSome?_nil, hsub_sp, ↓reduceDIte]
  have hlt_sz : (a - execveStackBase inputs).toNat < inputs.init.stackSize := by
    rw [hsub_stk]
    have hsp_le : (execveInitialSp inputs).toNat ≤ inputs.init.stackTop.toNat := by
      dsimp only [execveInitialSp]; rw [hb7]; omega
    omega
  rw [hmem]
  simp only [Mem.perm, Mem.isLazyFree, Mem.read8, Mem.mapZero, hload_cell, hlt_sz,
    _root_.decide_true]
  exact ⟨rfl, rfl, rfl⟩

/-- Carve a zero-initialized main-thread stack frame `[rsp - cap, rsp)` (for any `cap ≤ 0x5fe000`)
    directly out of the upper memory pool
    `memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))`. -/
theorem loadState_mainStack_ptsToBytes {Extra : ExtraGF}
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {cap : Nat}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0)
    (hcap : cap ≤ 0x5fe000) :
    memPool (Extra := Extra) s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
      ptsToBytes (s0.regs.get .rsp - BitVec.ofNat 64 cap) (.own 1) (List.replicate cap 0#8) := by
  obtain ⟨_, _, _, hrsp, _, _, _, _, _, _, _, _, _⟩ := loadState_state_props hvalid hbrk hload
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩ :=
    ElfInitCore.execve_nat_bounds_for x86_platformBytes_le hvalid
  have htask : x86Assumptions.taskSize < 2 ^ 64 := by decide
  let rsp := s0.regs.get .rsp
  let base := rsp - BitVec.ofNat 64 cap
  have hrsp_nat : rsp.toNat = execveInitialSpNat inputs := by
    show (s0.regs.get .rsp).toNat = _; rw [hrsp]; exact hb7
  have hbase_nat : base.toNat = rsp.toNat - cap := by
    have hcap_lt : cap < 2 ^ 64 := by omega
    have hle : (BitVec.ofNat 64 cap).toNat ≤ rsp.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
      dsimp only [execveInitialSpNat] at hrsp_nat
      omega
    rw [show base = rsp - BitVec.ofNat 64 cap from rfl,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
  have hbase_ge_stk : execveStackBaseNat inputs ≤ base.toNat := by
    dsimp only [execveInitialSpNat] at hrsp_nat; omega
  have hbase_ge_sbm : STACK_BASE_MIN ≤ base.toNat := Nat.le_trans hb1 hbase_ge_stk
  have hbase_hi : base.toNat + cap ≤ 2 ^ 64 := by
    dsimp only [execveInitialSpNat] at hrsp_nat; omega
  refine (memPool_carve_above hbase_ge_sbm hbase_hi).trans ?_
  have hrep_len : (List.replicate cap 0#8).length = cap := List.length_replicate
  conv => lhs; rw [← hrep_len]
  refine entails_of_eq (memPool_range_rw s0.mem base (List.replicate cap 0#8) (by omega) fun i hi => ?_)
  rw [hrep_len] at hi
  have ha_nat : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hc := loadState_stack_zero_cell hvalid hbrk hload (a := base + BitVec.ofNat 64 i)
    (by rw [ha_nat]; omega)
    (by rw [ha_nat]; show base.toNat + i < rsp.toNat; dsimp only [execveInitialSpNat] at hrsp_nat; omega)
  simp only [List.getElem_replicate]
  exact hc

/-- Carve the full zero-initialized lower stack `[execveStackBase inputs, execveInitialSp inputs)`
    of length `execveStackCap inputs` out of the upper memory pool. -/
theorem loadState_mainStack_full_ptsToBytes {Extra : ExtraGF}
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    memPool (Extra := Extra) s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
      ptsToBytes (execveStackBase inputs) (.own 1) (List.replicate (execveStackCap inputs) 0#8) := by
  obtain ⟨_, _, _, hrsp, _, _, _, _, _, _, _, _, _⟩ := loadState_state_props hvalid hbrk hload
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩ :=
    ElfInitCore.execve_nat_bounds_for x86_platformBytes_le hvalid
  have htask : x86Assumptions.taskSize < 2 ^ 64 := by decide
  have hcap_eq : execveStackCap inputs = execveInitialSpNat inputs - execveStackBaseNat inputs := by
    unfold execveStackCap ElfInitCore.execveStackCapFor; rw [hb7]
  have hhi : (execveStackBase inputs).toNat + execveStackCap inputs ≤ 2 ^ 64 := by
    rw [hb8, hcap_eq]; dsimp only [execveInitialSpNat]; omega
  refine (memPool_carve_above (by rw [hb8]; exact hb1) hhi).trans ?_
  have hrep_len : (List.replicate (execveStackCap inputs) 0#8).length = execveStackCap inputs :=
    List.length_replicate
  conv => lhs; rw [← hrep_len]
  refine entails_of_eq (memPool_range_rw s0.mem (execveStackBase inputs)
      (List.replicate (execveStackCap inputs) 0#8) (by omega) fun i hi => ?_)
  rw [hrep_len] at hi
  have ha_nat : (execveStackBase inputs + BitVec.ofNat 64 i).toNat =
      execveStackBaseNat inputs + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb8]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hc := loadState_stack_zero_cell hvalid hbrk hload
    (a := execveStackBase inputs + BitVec.ofNat 64 i)
    (by rw [ha_nat]; omega)
    (by rw [ha_nat, hrsp, hb7]; dsimp only [execveInitialSpNat] at hcap_eq; omega)
  simp only [List.getElem_replicate]
  exact hc

/-- Raw one-shot whole-binary adequacy connecting `X86.Process.parseElf` + `loadState` directly
    into `X86.Process.ElfPartialRunsTo`, starting from `singleThread (.own 1) ∗ ownMtFrag (initMtFrag s0)`. -/
theorem mt_elf_partial_adequacy_loadState_raw {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {prog : X86.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List X86.Effect → Prop}
    {always : ProcessInputs → MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (halw0 : ∀ cpu inputs s0, cpuPre cpu → pre inputs → loadState img inputs cpu = .ok s0 →
      always inputs (MtState.ofSingle s0) [])
    (halw_wake : ∀ inputs, pre inputs → AlwaysSpuriousWakePreserved (always inputs))
    (hwp : ∀ cpu inputs s0, cpuPre cpu → pre inputs → loadState img inputs cpu = .ok s0 →
      iprop(singleThread (Extra := Extra) (.own 1) ∗ ownMtFrag (initMtFrag s0)) ⊢
        |={⊤, ⊤}=> wpStop (Extra := Extra) prog
          (termStop (post inputs) (oom inputs) (tracePost inputs))
          mainTid ⊤ img.entry (always inputs) cpuPre) :
    X86.Process.ElfPartialRunsTo elfBytes pre post oom prog tracePost always cpuPre := by
  refine mt_wp_adequacy_elfPartialRunsTo (Extra := Extra) hparse fun cpu hcpu inputs hpre => ?_
  have hv := hvalid inputs hpre
  have hwf : imageWellFormed img = true := (parseElf_props hparse).1
  obtain ⟨s0, hload⟩ := loadState_ok_of_valid hwf hbrk hv cpu
  obtain ⟨hst, hcpu_eq, hrip, hvec, hkm, hva, hsig, hrel⟩ :=
    loadState_initMtFrag_obligations hv hbrk hload
  refine ⟨s0, initMtFrag s0, hload, hst, hcpu_eq, hvec, hkm, hva, hsig, hrel,
    halw0 cpu inputs s0 hcpu hpre hload, halw_wake inputs hpre, ?_⟩
  rw [hrip]
  exact hwp cpu inputs s0 hcpu hpre hload

/-- Ergonomic one-shot whole-binary adequacy connecting `X86.Process.parseElf` + `loadState`
    directly into `X86.Process.ElfPartialRunsTo` (`oom := fun _ _ => False` by default), with
    `initMtFrag s0` automatically unpacked into per-thread registers (`initX86Regs`), `fsBase`/`gsBase`,
    signal state, stdio/FS resources, lower `memPool (< STACK_BASE_MIN)`, and upper stack
    `memPool (≥ STACK_BASE_MIN)`. -/
theorem mt_elf_partial_adequacy_loadState {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {prog : X86.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List X86.Effect → Prop}
    {always : ProcessInputs → MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (halw0 : ∀ cpu inputs s0, cpuPre cpu → pre inputs → loadState img inputs cpu = .ok s0 →
      always inputs (MtState.ofSingle s0) [])
    (halw_wake : ∀ inputs, pre inputs → AlwaysSpuriousWakePreserved (always inputs))
    (hwp : ∀ cpu inputs s0, cpuPre cpu → pre inputs → loadState img inputs cpu = .ok s0 →
      iprop(singleThread (Extra := Extra) (.own 1) ∗
            regsOwnAt mainTid (initX86Regs (s0.regs.get .rsp)) ∗
            fsBaseOwnAt mainTid (.own 1) 0#64 ∗
            gsBaseOwnAt mainTid 0#64 ∗
            sigAltStackOwnAt mainTid {} ∗
            sigMaskOwnAt mainTid 0#64 ∗
            sigPendingOwnAt mainTid 0#64 ∗
            stdinOwn inputs.stdin ∗
            stdoutOwn [] ∗
            stderrOwn [] ∗
            fsOwn (.own 1) (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))) ⊢
        |={⊤, ⊤}=> wpStop (Extra := Extra) prog
          (termStop (post inputs) (oom inputs) (tracePost inputs))
          mainTid ⊤ img.entry (always inputs) cpuPre) :
    X86.Process.ElfPartialRunsTo elfBytes pre post oom prog tracePost always cpuPre := by
  refine mt_elf_partial_adequacy_loadState_raw (Extra := Extra) hparse hbrk hvalid halw0 halw_wake
    fun cpu inputs s0 hcpu hpre hload => ?_
  have hv := hvalid inputs hpre
  obtain ⟨_, _, _, _, hregs, hfs, hgs, hfsState, htr, hsm, hsp, _, _⟩ :=
    loadState_state_props hv hbrk hload
  obtain ⟨_, _, _, _, hsas⟩ := loadState_vm_props hv hbrk hload
  have hin : s0.os.fs.stdin = inputs.stdin := by rw [hfsState]; rfl
  have hout : ProcessOutcome.traceStreamBytes .stdout s0.os.trace = [] := by rw [htr]; rfl
  have herr : ProcessOutcome.traceStreamBytes .stderr s0.os.trace = [] := by rw [htr]; rfl
  have hent : s0.os.fs.entries = (initFsState inputs).entries := by rw [hfsState]
  rw [ownMtFrag_initMtFrag, hregs, hfs, hgs, hsas, hsm, hsp, hin, hout, herr, hent,
    memPool_split_at_bound s0.mem STACK_BASE_MIN]
  exact hwp cpu inputs s0 hcpu hpre hload

/-- One-shot whole-binary adequacy variant for standard `always := fun _ _ _ => True`,
    `oom := fun _ _ => False`, `prog := Program.pureMem`, `tracePost := fun _ _ _ => True`,
    `cpuPre := fun _ => True`, also carving the full zero-initialized main stack
    `[execveStackBase inputs, execveInitialSp inputs)` as
    `ptsToBytes (execveStackBase inputs) (.own 1) (List.replicate (execveStackCap inputs) 0#8)`. -/
theorem mt_elf_partial_adequacy_loadState_stack {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {prog : X86.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List X86.Effect → Prop}
    {always : ProcessInputs → MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (halw0 : ∀ cpu inputs s0, cpuPre cpu → pre inputs → loadState img inputs cpu = .ok s0 →
      always inputs (MtState.ofSingle s0) [])
    (halw_wake : ∀ inputs, pre inputs → AlwaysSpuriousWakePreserved (always inputs))
    (hwp : ∀ cpu inputs s0, cpuPre cpu → pre inputs → loadState img inputs cpu = .ok s0 →
      iprop(singleThread (Extra := Extra) (.own 1) ∗
            regsOwnAt mainTid (initX86Regs (s0.regs.get .rsp)) ∗
            fsBaseOwnAt mainTid (.own 1) 0#64 ∗
            gsBaseOwnAt mainTid 0#64 ∗
            sigAltStackOwnAt mainTid {} ∗
            sigMaskOwnAt mainTid 0#64 ∗
            sigPendingOwnAt mainTid 0#64 ∗
            stdinOwn inputs.stdin ∗
            stdoutOwn [] ∗
            stderrOwn [] ∗
            fsOwn (.own 1) (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            ptsToBytes (execveStackBase inputs) (.own 1) (List.replicate (execveStackCap inputs) 0#8)) ⊢
        |={⊤, ⊤}=> wpStop (Extra := Extra) prog
          (termStop (post inputs) (oom inputs) (tracePost inputs))
          mainTid ⊤ img.entry (always inputs) cpuPre) :
    X86.Process.ElfPartialRunsTo elfBytes pre post oom prog tracePost always cpuPre := by
  refine mt_elf_partial_adequacy_loadState (Extra := Extra) hparse hbrk hvalid halw0 halw_wake
    fun cpu inputs s0 hcpu hpre hload => ?_
  have hstk := loadState_mainStack_full_ptsToBytes (Extra := Extra) (hvalid inputs hpre) hbrk hload
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hstk)))))))))))).trans ?_
  exact hwp cpu inputs s0 hcpu hpre hload

/-- Convenience specialization of `mt_elf_partial_adequacy_loadState_stack` with
    `oom := fun _ _ => False`, `prog := Program.pureMem`, `tracePost := fun _ _ _ => True`,
    `always := fun _ _ _ => True`, and `cpuPre := fun _ => True`. -/
theorem mt_elf_partial_adequacy_pureMem {Extra : ExtraGF}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : parseElf elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hwp : ∀ cpu inputs s0, pre inputs → loadState img inputs cpu = .ok s0 →
      iprop(singleThread (Extra := Extra) (.own 1) ∗
            regsOwnAt mainTid (initX86Regs (s0.regs.get .rsp)) ∗
            fsBaseOwnAt mainTid (.own 1) 0#64 ∗
            gsBaseOwnAt mainTid 0#64 ∗
            sigAltStackOwnAt mainTid {} ∗
            sigMaskOwnAt mainTid 0#64 ∗
            sigPendingOwnAt mainTid 0#64 ∗
            stdinOwn inputs.stdin ∗
            stdoutOwn [] ∗
            stderrOwn [] ∗
            fsOwn (.own 1) (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            ptsToBytes (execveStackBase inputs) (.own 1) (List.replicate (execveStackCap inputs) 0#8)) ⊢
        |={⊤, ⊤}=> wpStop (Extra := Extra) Program.pureMem
          (termStop (post inputs) (fun _ => False) (fun _ _ => True))
          mainTid ⊤ img.entry (fun _ _ => True) (fun _ => True)) :
    X86.Process.ElfPartialRunsTo elfBytes pre post (fun _ _ => False) Program.pureMem
      (fun _ _ _ => True) (fun _ _ _ => True) (fun _ => True) :=
  mt_elf_partial_adequacy_loadState_stack hparse hbrk hvalid
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => alwaysSpuriousWakePreserved_true)
    (fun cpu inputs s0 _ hpre hload => hwp cpu inputs s0 hpre hload)

end X86.Concurrent
