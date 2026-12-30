/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.SyscallArch
public import ProofLib.Arm64.Core.SyscallFsDefs
public import ProofLib.Arm64.Core.ModelSyscalls
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelFileSyscallsCore
import ProofLib.Core.ModelReadvCore

/-!
# Raw AArch64 Directory Read & General Read-Only `openat` Syscall Soundness (`ProofLib.Core.ModelDirOpenSyscalls`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported privately by `ProofLib.Logic.Core`).
- **Purpose**: Proves `RawStepAt4` soundness for `SYS_read` (`63`) and 2-segment `SYS_readv` (`65`) on
  readable `.localDir` descriptors (returning `-EINVAL` on `MAX_LFS_FILESIZE` overflow or `-EISDIR`
  otherwise) and general `AT_FDCWD` read-only `SYS_openat` (`56`) across regular files, directories,
  and all lookup errors (`openatRdonlyLookup`), including `"."`, in-tree `".."`, and
  `pathBytes.length ≥ PATH_MAX`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## 1. `SYS_read` and 2-Segment `SYS_readv` on `.localDir` -/

private theorem execRead_dir_eq {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    (m : Memory) {os : LinuxOsState} {fd : BitVec 64} {desc : FdEntry}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (_hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hsfd : os.fs.fds fd = some desc)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hva : args.a1.toNat + args.a2.toNat ≤ env.abi.userVaLimit.toNat) :
    AsmCore.execRead env.abi args m os =
      AsmCore.SyscallResult.retVal m os
        (if desc.offset + args.a2.toNat > MAX_LFS_FILESIZE then -EINVAL else -EISDIR) := by
  have hnotneg : (args.a0.truncate 32).slt 0#32 = false := by
    have hlt31 : (args.a0.truncate 32).toNat < 2 ^ 31 := by
      have hze : ((args.a0.truncate 32).zeroExtend 64).toNat = (args.a0.truncate 32).toNat := by
        simpa [BitVec.toNat_setWidth] using
          (Nat.mod_eq_of_lt (Nat.lt_trans (args.a0.truncate 32).isLt (by decide : 2 ^ 32 < 2 ^ 64)))
      rw [← hze, hfd]
      simp only [FsState.maxOpenFds] at hfd_lt
      omega
    simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_false_iff_not]
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
    omega
  have hnotva : ¬ (args.a1.toNat + args.a2.toNat > env.abi.userVaLimit.toNat) := by omega
  obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hnotneg (by rwa [hfd])
  unfold AsmCore.execRead FsState.lookupFd
  dsimp only []
  by_cases hlfs : desc.offset + args.a2.toNat > MAX_LFS_FILESIZE
  · simp only [Bool.false_eq_true, ↓reduceIte, hlook, hof, hkind, hread,
      show (FdKind.localDir == FdKind.oPath) = false from rfl,
      show (FdKind.localDir == FdKind.localDir) = true from rfl, Bool.not_true,
      hnotva, decide_false, hlfs, decide_true]
  · simp only [Bool.false_eq_true, ↓reduceIte, hlook, hof, hkind, hread,
      show (FdKind.localDir == FdKind.oPath) = false from rfl,
      show (FdKind.localDir == FdKind.localDir) = true from rfl, Bool.not_true,
      hnotva, hlfs, decide_false]

/-- Generic `LinuxSyscallStep` for `SYS_read` on a readable `.localDir` descriptor. -/
theorem linuxStep_read_dir {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hva : args.a1.toNat + args.a2.toNat ≤ env.cfg.vaLimit) :
    let retVal := if desc.offset + args.a2.toNat > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret fPost => ret = retVal ∧ fPost = LinuxMemFrag.fragFdOwn fd dq desc) := by
  intro retVal
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hsfd : os.fs.fds fd = some desc :=
    (linuxMemRel_fd_eq_of_ne_stdio (by rw [hkind]; intro h; cases h) hrel).2.2
  have hva' : args.a1.toNat + args.a2.toNat ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; exact hva
  rw [execRead_dir_eq (env := env) m hfd hfd_3 hfd_lt hsfd hkind hread hva']
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig,
    LinuxMemFrag.fragFdOwn fd dq desc, fun _ hf => hf, rfl, rfl⟩

/-- AArch64 `RawStepAt4` for `SYS_read` on a readable `.localDir` descriptor. -/
theorem step_sys_read_dir_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hva : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT) :
    let retVal := if desc.offset + rb.x2.toNat > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) (ownFrag (fragFdOwn fd dq desc)))
      (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := retVal })) (ownFrag (fragFdOwn fd dq desc))) := by
  intro retVal
  refine rawStepAt4_of_linuxSyscallStep_eq halign (by rw [ofLinux_fragFdOwn, ownFrag_op]) hnr
    syscall_standard_read_dispatch
    (linuxSyscallStep_execReadRel_of_execRead (fun m os hrel => by
      obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio (by rw [hkind]; intro h; cases h) hrel
      unfold FsState.lookupFd
      by_cases hneg : (rb.x0.truncate 32).slt 0#32 = true
      · simp [arm64ArgsOfRegs, FsState.lookupFdSlot, hneg]
      · have hnotneg : (rb.x0.truncate 32).slt 0#32 = false := Bool.eq_false_iff.mpr hneg
        obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hnotneg (by rwa [hfd])
        simp [arm64ArgsOfRegs, hlook, hof, hkind]; rfl)
      (linuxStep_read_dir (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb) hfd hfd_3 hfd_lt hkind hread hva)) ?_
  rintro ret fPost ⟨rfl, rfl⟩; rw [ofLinux_fragFdOwn, ownFrag_op]; rfl

/-- Generic `LinuxSyscallStep` for 2-segment `SYS_readv` on a readable `.localDir` descriptor. -/
theorem linuxStep_readv2_dir {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fd : BitVec 64} {dqIov dqFd : Iris.DFrac} {desc : FdEntry} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hoff : desc.offset ≤ MAX_LFS_FILESIZE)
    (hvlen : (args.a2.truncate 32).toNat = 2)
    (hvec_va : args.a1.toNat + 32 ≤ env.cfg.vaLimit)
    (htot_pos : 0 < l0 + l1) (htot_max : l0 + l1 ≤ MAX_RW_COUNT)
    (hva0 : b0.toNat + l0 ≤ env.cfg.vaLimit) (hva1 : b1.toNat + l1 ≤ env.cfg.vaLimit) :
    let fPre := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
      LinuxMemFrag.fragFdOwn fd dqFd desc
    let retVal := if desc.offset + (l0 + l1) > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execReadv) args fPre onExit onOom
      (fun ret fPost => ret = retVal ∧ fPost = fPre) := by
  intro fPre retVal
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hsfd : os.fs.fds fd = some desc :=
    (linuxMemRel_fd_eq_of_ne_stdio (by rw [hkind]; intro h; cases h) (linuxMemRel_mono_right hrel)).2.2
  have hl0_le : l0 ≤ MAX_RW_COUNT := by omega
  have hl1_le : l1 ≤ MAX_RW_COUNT := by omega
  have hiov : AsmCore.readIovecs m os args.a1 2 = .ok [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] := by
    simpa using readIovecs_lens_of_linuxMemRel (segs := [(b0, l0), (b1, l1)]) (by simp [UIO_MAXIOV])
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption)
      (linuxMemRel_mono_left hrel)
  have hprobe : AsmCore.execRead env.abi { args with a1 := 0#64, a2 := 0#64 } m os =
      AsmCore.SyscallResult.retVal m os (-EISDIR) := by
    have h := execRead_dir_eq (env := env) (args := { args with a1 := 0#64, a2 := 0#64 })
      m hfd hfd_3 hfd_lt hsfd hkind hread (by simp)
    simpa [Nat.not_lt.mpr hoff] using h
  have hl0_nat : (BitVec.ofNat 64 l0).toNat = l0 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp only [MAX_RW_COUNT] at hl0_le; omega)
  have hl1_nat : (BitVec.ofNat 64 l1).toNat = l1 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp only [MAX_RW_COUNT] at hl1_le; omega)
  have heq : AsmCore.execReadv env.abi args m os = AsmCore.SyscallResult.retVal m os retVal := by
    dsimp only [AsmCore.execReadv, AsmCore.execRwvCommon]; rw [hprobe, hvlen]
    have hnotvec : ¬ (args.a1.toNat + 16 * 2 > env.abi.userVaLimit.toNat) := by rw [env.vaLimit_eq]; omega
    have hnotany : ([(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)].any
        fun p => decide (p.1.toNat + p.2.toNat > env.abi.userVaLimit.toNat)) = false := by
      rw [env.vaLimit_eq]
      simp only [List.any_cons, List.any_nil, hl0_nat, hl1_nat, Bool.or_false, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Nat.not_lt]; exact ⟨hva0, hva1⟩
    have hnotneg : (args.a0.truncate 32).slt 0#32 = false := by
      have hlt31 : (args.a0.truncate 32).toNat < 2 ^ 31 := by
        have hze : ((args.a0.truncate 32).zeroExtend 64).toNat = (args.a0.truncate 32).toNat := by
          simpa [BitVec.toNat_setWidth] using
            (Nat.mod_eq_of_lt (Nat.lt_trans (args.a0.truncate 32).isLt (by decide : 2 ^ 32 < 2 ^ 64)))
        rw [← hze, hfd]; simp only [FsState.maxOpenFds] at hfd_lt; omega
      simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_false_iff_not]
      rw [BitVec.toInt_eq_toNat_of_lt (by omega)]; omega
    obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hnotneg (by rwa [hfd])
    simp only [AsmCore.SyscallResult.retVal, FsState.lookupFd, hlook, hof,
      show ((-EISDIR).slt 0#64 && !(true && (-EISDIR == -EISDIR))) = false by decide,
      show ¬ (2 > UIO_MAXIOV) by decide, show ¬ (2 = 0) by decide, hnotvec, hiov,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hl0_nat, hl1_nat, Nat.add_zero,
      show ¬ (l0 + l1 > MAX_RW_COUNT) by omega, hnotany, show ¬ (l0 + l1 = 0) by omega,
      hkind, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      show (FdKind.localDir == FdKind.localFile) = false from rfl,
      show (FdKind.localDir == FdKind.memfd) = false from rfl,
      show (FdKind.localDir == FdKind.localDir) = true from rfl,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_true]
    by_cases hov : desc.offset + (l0 + l1) > MAX_LFS_FILESIZE
    · simp only [retVal, hov, decide_true, ↓reduceIte]
    · have hl0_ok : ¬ (desc.offset + l0 > MAX_LFS_FILESIZE) := by omega
      have hseg0 : AsmCore.execRead env.abi { args with a1 := b0, a2 := BitVec.ofNat 64 l0 } m os =
          AsmCore.SyscallResult.retVal m os (-EISDIR) := by
        have h := execRead_dir_eq (env := env) (args := { args with a1 := b0, a2 := BitVec.ofNat 64 l0 })
          m hfd hfd_3 hfd_lt hsfd hkind hread (by rw [env.vaLimit_eq]; simp [hl0_nat]; exact hva0)
        simpa [hl0_nat, hl0_ok] using h
      simp only [retVal, hov, decide_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [AsmCore.execIovLoop]; rw [hseg0]
      simp only [AsmCore.SyscallResult.retVal, show (-EISDIR).slt 0#64 = true by decide, ↓reduceIte]
  rw [heq]; exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig, fPre, fun _ hf => hf, rfl, rfl⟩

/-- AArch64 `RawStepAt4` for 2-segment `SYS_readv` on a readable `.localDir` descriptor. -/
theorem step_sys_readv2_dir_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dqIov dqFd : Iris.DFrac} {desc : FdEntry} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hoff : desc.offset ≤ MAX_LFS_FILESIZE)
    (hvlen : (rb.x2.truncate 32).toNat = 2) (hvec_va : rb.x1.toNat + 32 ≤ USER_VA_LIMIT)
    (htot_pos : 0 < l0 + l1) (htot_max : l0 + l1 ≤ MAX_RW_COUNT)
    (hva0 : b0.toNat + l0 ≤ USER_VA_LIMIT) (hva1 : b1.toNat + l1 ≤ USER_VA_LIMIT) :
    let retVal := if desc.offset + (l0 + l1) > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb))
        (Iris.BI.BIBase.sep (ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])))
          (ownFrag (fragFdOwn fd dqFd desc))))
      (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := retVal }))
        (Iris.BI.BIBase.sep (ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])))
          (ownFrag (fragFdOwn fd dqFd desc)))) := by
  intro retVal
  have hdisp := syscall_standard_det_dispatch (nr := SYS_READV) (h := AsmCore.execReadv)
    (hnd := Arm64.execReadv) rfl (fun _ => rfl)
  have hstep := linuxStep_readv2_dir (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (dqIov := dqIov) (dqFd := dqFd) (onExit := fun _ => False) (onOom := fun _ _ => False)
    hfd hfd_3 hfd_lt hkind hread hoff hvlen hvec_va htot_pos htot_max hva0 hva1
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by rw [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragFdOwn, ownFrag_op, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨rfl, rfl⟩; rw [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragFdOwn, ownFrag_op, ownFrag_op]; rfl

/-! ## 2. General Read-Only `SYS_openat` (`AT_FDCWD`, `openatRdonlyLookup`) -/

private theorem readCString_ge_pathMax_of_linuxMemRel {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {ptr : BitVec 64} {dq : Iris.DFrac} {pathBytes : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo ptr dq (pathBytes ++ [0#8])))
    (hnul : 0#8 ∉ pathBytes) (hplen : PATH_MAX ≤ pathBytes.length) :
    AsmCore.readCString m ptr = .errno ENAMETOOLONG := by
  have hbytes := linuxMemRel_ptsTo_bytes hrel
  have aux : ∀ (fuel off : Nat) (acc : List Char), off + fuel ≤ pathBytes.length →
      AsmCore.readCStringAux m (ptr + BitVec.ofNat 64 off) fuel acc = .errno ENAMETOOLONG := by
    intro fuel; induction fuel with
    | zero => intro _ _ _; rfl
    | succ fuel ih =>
      intro off acc hle
      have ⟨hlf, hread, hr⟩ := hbytes off (by simp; omega)
      have hcan : m.canRead (ptr + BitVec.ofNat 64 off) 1 = true := by
        simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_true, hr, Bool.true_and]
        unfold Mem.metaReadable; unfold Mem.isLazyFree at hlf
        cases hc : m.cells (ptr + BitVec.ofNat 64 off) with
        | none => rfl
        | some p =>
          rcases p with ⟨op, b⟩; cases op with | none => rfl | some pv =>
            simp only [hc] at hlf; simpa [VmMeta.readable] using hlf
      have hread' : m.read8 (ptr + BitVec.ofNat 64 off) ≠ 0#8 := by
        rw [hread, List.getElem_append_left (by omega)]
        exact fun h => hnul (by rw [← h]; exact List.getElem_mem _)
      simp only [AsmCore.readCStringAux, hr, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        beq_iff_eq, hread']
      rw [show ptr + BitVec.ofNat 64 off + 1#64 = ptr + BitVec.ofNat 64 (off + 1) by bv_omega]
      exact ih (off + 1) _ (by omega)
  simpa [AsmCore.readCString] using aux PATH_MAX 0 [] (by omega)

private def NotSymlinkOk (tree : FsTree) :
    AsmCore.FsResolve (Option FsPath × Option FsPath × Option InodeId) → Prop
  | .ok (_, _, some ino) =>
    match tree.inodes ino with
    | some inode =>
      match inode.content with
      | .symlink _ | .opaqueSymlink _ => False
      | _ => True
    | none => True
  | _ => True

private theorem ite_congr_pred {α : Type} {P : α → Prop} {c : Bool} {t1 t2 e1 e2 : α}
    (ht : c = true → P t1 → t2 = t1)
    (he : c = false → P e1 → e2 = e1)
    (hp : P (if c then t1 else e1)) :
    (if c then t2 else e2) = (if c then t1 else e1) := by
  cases hc : c with
  | true => simp only [hc, ↓reduceIte] at hp ⊢; exact ht hc hp
  | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact he hc hp

private theorem dite_prop_congr_pred {α : Type} {P : α → Prop} {p : Prop} [Decidable p]
    {t1 t2 e1 e2 : α}
    (ht : p → P t1 → t2 = t1)
    (he : ¬p → P e1 → e2 = e1)
    (hp : P (if p then t1 else e1)) :
    (if p then t2 else e2) = (if p then t1 else e1) := by
  by_cases h : p
  · simp only [h, ↓reduceIte] at hp ⊢; exact ht h hp
  · simp only [h, ↓reduceIte] at hp ⊢; exact he h hp

private theorem resolveAtPath_walkStep_followLast_eq
    {fs : FsState} {scopeRootPath? : Option FsPath} {scopeRootIno : InodeId}
    {followLast beneath inRoot noSymlinks : Bool}
    {onSym1 onSym2 : Option FsPath → InodeId → Bool → Option (List (BitVec 8)) → List String →
      AsmCore.FsResolve (Option FsPath × Option FsPath × Option InodeId)}
    (honSym : ∀ cp ci nd tb r,
      NotSymlinkOk fs.tree (onSym1 cp ci nd tb r) → onSym2 cp ci nd tb r = onSym1 cp ci nd tb r) :
    ∀ curPath? curIno needDir segs,
      NotSymlinkOk fs.tree (AsmCore.resolveAtPath.walkStep fs false beneath inRoot noSymlinks
        scopeRootPath? scopeRootIno onSym1 curPath? curIno needDir segs) →
      AsmCore.resolveAtPath.walkStep fs followLast beneath inRoot noSymlinks
        scopeRootPath? scopeRootIno onSym2 curPath? curIno needDir segs =
      AsmCore.resolveAtPath.walkStep fs false beneath inRoot noSymlinks
        scopeRootPath? scopeRootIno onSym1 curPath? curIno needDir segs := by
  intro curPath? curIno needDir segs
  induction segs generalizing curPath? curIno needDir with
  | nil => intro _; rfl
  | cons seg rest ih =>
    intro hns
    unfold AsmCore.resolveAtPath.walkStep at hns ⊢
    cases hi : fs.tree.inodes curIno with
    | none => rfl
    | some curInode =>
      rw [hi] at hns; simp only [] at hns ⊢
      refine ite_congr_pred (fun _ _ => rfl) (fun _ hns => ?_) hns
      cases hperm : AsmCore.checkOwnerPerm curInode S_IXUSR with
      | errno _ => rfl
      | trap _ => rfl
      | ok _ =>
        rw [hperm] at hns; simp only [] at hns ⊢
        refine dite_prop_congr_pred (fun _ _ => rfl) (fun _ hns => ?_) hns
        refine ite_congr_pred (fun _ hns => ih _ _ _ hns) (fun _ hns => ?_) hns
        refine ite_congr_pred (fun _ hns => ?_) (fun _ hns => ?_) hns
        · cases curPath? with
          | none =>
            simp only [] at hns ⊢
            refine ite_congr_pred (fun _ hns => ?_) (fun _ _ => rfl) hns
            exact ite_congr_pred (fun _ _ => rfl)
              (fun _ hns => ite_congr_pred (fun _ hns => ih _ _ _ hns) (fun _ _ => rfl) hns) hns
          | some curPath =>
            simp only [] at hns ⊢
            refine ite_congr_pred (fun _ hns => ?_) (fun _ hns => ?_) hns
            · exact ite_congr_pred (fun _ _ => rfl)
                (fun _ hns => ite_congr_pred (fun _ hns => ih _ _ _ hns) (fun _ _ => rfl) hns) hns
            · cases hp : fs.tree.lookupName curPath.dropLast with
              | none => rfl
              | some pIno => rw [hp] at hns; simp only [] at hns ⊢; exact ih _ _ _ hns
        · cases curPath? with
          | none => rfl
          | some curPath =>
            simp only [] at hns ⊢
            cases hl : fs.tree.lookupName (curPath ++ [seg]) with
            | none => rfl
            | some nextIno =>
              rw [hl] at hns; simp only [] at hns ⊢
              cases hn : fs.tree.inodes nextIno with
              | none => rfl
              | some inode =>
                rw [hn] at hns; simp only [] at hns ⊢
                cases hc : inode.content with
                | dir =>
                  rw [hc] at hns; simp only [] at hns ⊢
                  exact ite_congr_pred (fun _ _ => rfl) (fun _ hns => ih _ _ _ hns) hns
                | symlink targetBs =>
                  rw [hc] at hns; simp only [] at hns ⊢
                  by_cases hcond : (!rest.isEmpty || needDir) = true
                  · have h1 : (!rest.isEmpty || false || needDir) = true := by
                      cases hre : rest.isEmpty <;> cases needDir <;> simp_all
                    have h2 : (!rest.isEmpty || followLast || needDir) = true := by
                      cases hre : rest.isEmpty <;> cases needDir <;> cases followLast <;> simp_all
                    rw [h1] at hns ⊢; rw [h2]; simp only [↓reduceIte] at hns ⊢
                    exact ite_congr_pred (fun _ _ => rfl) (fun _ hns => honSym _ _ _ _ _ hns) hns
                  · have h1 : (!rest.isEmpty || false || needDir) = false := by
                      cases hre : rest.isEmpty <;> cases needDir <;> simp_all
                    rw [h1] at hns; simp only [Bool.false_eq_true, ↓reduceIte, NotSymlinkOk, hn, hc] at hns
                | opaqueSymlink sz =>
                  rw [hc] at hns; simp only [] at hns ⊢
                  by_cases hcond : (!rest.isEmpty || needDir) = true
                  · have h1 : (!rest.isEmpty || false || needDir) = true := by
                      cases hre : rest.isEmpty <;> cases needDir <;> simp_all
                    have h2 : (!rest.isEmpty || followLast || needDir) = true := by
                      cases hre : rest.isEmpty <;> cases needDir <;> cases followLast <;> simp_all
                    rw [h1] at hns ⊢; rw [h2]; simp only [↓reduceIte] at hns ⊢
                    exact ite_congr_pred (fun _ _ => rfl) (fun _ hns => honSym _ _ _ _ _ hns) hns
                  · have h1 : (!rest.isEmpty || false || needDir) = false := by
                      cases hre : rest.isEmpty <;> cases needDir <;> simp_all
                    rw [h1] at hns; simp only [Bool.false_eq_true, ↓reduceIte, NotSymlinkOk, hn, hc] at hns
                | file _ | opaqueFile _ => rfl

private theorem resolveAtPath_walk_followLast_eq
    {fs : FsState} {scopeRootPath? : Option FsPath} {scopeRootIno : InodeId}
    {followLast beneath inRoot noSymlinks : Bool} :
    ∀ n curPath? curIno needDir segs,
      NotSymlinkOk fs.tree (AsmCore.resolveAtPath.walk fs false beneath inRoot noSymlinks
        scopeRootPath? scopeRootIno n curPath? curIno needDir segs) →
      AsmCore.resolveAtPath.walk fs followLast beneath inRoot noSymlinks
        scopeRootPath? scopeRootIno n curPath? curIno needDir segs =
      AsmCore.resolveAtPath.walk fs false beneath inRoot noSymlinks
        scopeRootPath? scopeRootIno n curPath? curIno needDir segs := by
  intro n
  induction n with
  | zero =>
    intro curPath? curIno needDir segs hns
    exact resolveAtPath_walkStep_followLast_eq (fun _ _ _ _ _ _ => rfl) curPath? curIno needDir segs hns
  | succ n ih =>
    intro curPath? curIno needDir segs hns
    refine resolveAtPath_walkStep_followLast_eq (fun cp ci nd tb r hns' => ?_) curPath? curIno needDir segs hns
    cases tb with
    | none => rfl
    | some targetBs =>
      simp only [] at hns' ⊢
      refine ite_congr_pred (fun _ _ => rfl) (fun _ hns' => ?_) hns'
      refine ite_congr_pred (fun _ hns' => ?_) (fun _ hns' => ih _ _ _ _ hns') hns'
      exact ite_congr_pred (fun _ _ => rfl)
        (fun _ hns' => ite_congr_pred (fun _ hns' => ih _ _ _ _ hns') (fun _ _ => rfl) hns') hns'

private theorem resolveAtPath_followLast_eq {fs : FsState}
    {rawDfd : BitVec 32} {rawPath : String}
    {beneath inRoot noSymlinks noMagiclinks allowEmpty : Bool}
    (hns : NotSymlinkOk fs.tree (AsmCore.resolveAtPath fs rawDfd rawPath false
      beneath inRoot noSymlinks noMagiclinks allowEmpty))
    (followLast : Bool) :
    AsmCore.resolveAtPath fs rawDfd rawPath followLast
      beneath inRoot noSymlinks noMagiclinks allowEmpty =
    AsmCore.resolveAtPath fs rawDfd rawPath false
      beneath inRoot noSymlinks noMagiclinks allowEmpty := by
  unfold AsmCore.resolveAtPath at hns ⊢
  refine ite_congr_pred (fun _ _ => rfl) (fun _ hns => ?_) hns
  refine ite_congr_pred (fun _ hns => ?_) (fun _ hns => ?_) hns
  · rfl
  · cases hdfd : AsmCore.resolveDirFd fs rawDfd with
    | errno _ => rfl
    | trap _ => rfl
    | ok pair =>
      rw [hdfd] at hns; simp only [] at hns ⊢
      refine ite_congr_pred (fun _ _ => rfl) (fun _ hns => ?_) hns
      exact ite_congr_pred
        (fun _ hns => resolveAtPath_walk_followLast_eq MAXSYMLINKS _ _ _ _ hns)
        (fun _ hns => resolveAtPath_walk_followLast_eq MAXSYMLINKS _ _ _ _ hns) hns

private theorem linuxMemRel_alloc_fd_under_stdio {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {fdNat : Nat} {desc : FdEntry} {fStdio rest frame : LinuxMemFrag}
    (hrange : 3 ≤ fdNat ∧ fdNat < FsState.maxOpenFds)
    (hnone : os.fs.fds (BitVec.ofNat 64 fdNat) = none)
    (hrel : LinuxMemRel cfg m os ((fStdio • (LinuxMemFrag.fragFdCredit 1 • rest)) • frame)) :
    LinuxMemRel cfg m (os.setFs (os.fs.setFd (BitVec.ofNat 64 fdNat) (some desc)))
      ((fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fdNat) (.own 1) desc • rest)) • frame) := by
  have hperm : ∀ x : LinuxMemFrag, (fStdio • (x • rest)) • frame = x • (fStdio • (rest • frame)) := by
    intro x
    rw [← Iris.ORA.assoc (x := fStdio), ← Iris.ORA.assoc (x := x),
        Iris.ORA.assoc (x := fStdio) (y := x), Iris.ORA.comm (x := fStdio) (y := x),
        ← Iris.ORA.assoc (x := x)]
  rw [hperm] at hrel ⊢
  exact linuxMemRel_alloc_fd hrange hnone hrel

private theorem bi_pure_sep_intro {PROP : Type} [Iris.BI PROP] [Iris.BI.BIAffine PROP]
    {P Q : PROP} {φ : Prop} (hφ : φ) (hPQ : P ⊢ Q) :
    P ⊢ Iris.BI.BIBase.sep (Iris.BI.BIBase.pure φ) Q :=
  Iris.BI.sep_intro_emp_valid_left (Iris.BI.pure_intro hφ) hPQ

private theorem bv32_and_eq_zero_of_masked {f mask c : BitVec 32}
    (hf : f &&& ~~~mask = 0#32) (hdisj : mask &&& c = 0#32) : f &&& c = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun v => v.getLsbD i) hf
  have h2 := congrArg (fun v => v.getLsbD i) hdisj
  simp [hi] at h1 h2 ⊢
  cases hc : c.getLsbD i <;> cases hm : mask.getLsbD i <;> simp_all

private theorem arm64_openat_rdonly_flags {f : BitVec 32}
    (hflags : f &&& ~~~OPEN_AUX_MASK = 0#32) :
    AsmCore.checkOpenFlags Arm64.arm64Abi f = none ∧
    f &&& 3#32 = 0#32 ∧ f &&& O_CREAT_W32 = 0#32 ∧
    f &&& O_TRUNC_W32 = 0#32 ∧ f &&& Arm64.arm64Abi.oDirectory.truncate 32 = 0#32 ∧
    f &&& O_PATH_W32 = 0#32 := by
  have hrd : f &&& 3#32 = 0#32 := bv32_and_eq_zero_of_masked hflags (by decide)
  have hnc : f &&& O_CREAT_W32 = 0#32 := bv32_and_eq_zero_of_masked hflags (by decide)
  have hnt : f &&& O_TRUNC_W32 = 0#32 := bv32_and_eq_zero_of_masked hflags (by decide)
  have hnd : f &&& Arm64.arm64Abi.oDirectory.truncate 32 = 0#32 :=
    bv32_and_eq_zero_of_masked hflags (by decide)
  have hnp : f &&& O_PATH_W32 = 0#32 := bv32_and_eq_zero_of_masked hflags (by decide)
  have hkn : f &&& ~~~(AsmCore.openatKnownMask Arm64.arm64Abi) = 0#32 :=
    bv32_and_eq_zero_of_masked hflags (by decide)
  refine ⟨?_, hrd, hnc, hnt, hnd, hnp⟩
  simp only [AsmCore.checkOpenFlags, hkn, hnp, hrd, hnc, bne_self_eq_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, show (0#32 == 3#32) = false by decide]

private theorem openatRdonlyLookup_ok_unpack {tree : FsTree}
    {pathBytes : List (BitVec 8)} {res : Option (List (BitVec 8))} {fs : FsState}
    (htree : fs.tree = tree) (hcwd : fs.cwd = rootInodeId)
    (hopen : openatRdonlyLookup tree pathBytes = .ok res) :
    let rawPath := cStringOfBytes pathBytes
    ∃ (pp tp : Option FsPath) (targetIno : InodeId) (inode : FsInode),
      pathBytes.length < PATH_MAX ∧
      (∀ (followLast : Bool),
        AsmCore.resolveAtPath fs AT_FDCWD_W32 rawPath (followLast := followLast) =
          .ok (pp, tp, some targetIno)) ∧
      tree.inodes targetIno = some inode ∧
      inode.hasMode S_IRUSR = true ∧
      (match res with
        | some bs => inode.content = .file bs
        | none => inode.content = .dir) := by
  unfold openatRdonlyLookup at hopen
  have hplen : pathBytes.length < PATH_MAX :=
    Nat.lt_of_not_le fun hge => by simp [hge] at hopen
  have hnotge : ¬ (pathBytes.length ≥ PATH_MAX) := Nat.not_le.mpr hplen
  simp only [hnotge, ↓reduceIte] at hopen
  cases hres : AsmCore.resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
      (cStringOfBytes pathBytes) (followLast := false) with
  | trap msg => rw [hres] at hopen; cases hopen
  | errno err =>
    simp only [hres] at hopen
    split at hopen <;> cases hopen
  | ok triple =>
    rcases triple with ⟨pp, tp, targetIno?⟩
    simp only [hres] at hopen
    cases targetIno? with
    | none => simp at hopen
    | some targetIno =>
      simp only [] at hopen
      cases hin : tree.inodes targetIno with
      | none => simp [hin] at hopen
      | some inode =>
        simp only [hin] at hopen
        have hresolve :
            NotSymlinkOk tree (AsmCore.resolveAtPath (({} : FsState).setTree tree)
              AT_FDCWD_W32 (cStringOfBytes pathBytes) (followLast := false)) →
            ∀ (followLast : Bool),
              AsmCore.resolveAtPath fs AT_FDCWD_W32 (cStringOfBytes pathBytes)
                (followLast := followLast) = .ok (pp, tp, some targetIno) := by
          intro hns followLast
          have hfl := resolveAtPath_followLast_eq hns followLast
          have hflEq : AsmCore.resolveAtPath (({} : FsState).setTree tree)
              AT_FDCWD_W32 (cStringOfBytes pathBytes) (followLast := followLast) =
              .ok (pp, tp, some targetIno) := hfl.trans hres
          rw [resolveAtPath_atFdcwd_congr (fs2 := ({} : FsState).setTree tree) htree hcwd _ _]
          exact hflEq
        cases hc : inode.content with
        | dir =>
          simp only [hc] at hopen
          cases hm : inode.hasMode S_IRUSR with
          | false => simp [hm] at hopen
          | true =>
            simp only [hm, ↓reduceIte, AsmCore.FsResolve.ok.injEq] at hopen
            subst hopen
            exact ⟨pp, tp, targetIno, inode, hplen,
              hresolve (by simp only [hres, NotSymlinkOk, hin, hc]), hin, hm, hc⟩
        | file bs' =>
          simp only [hc] at hopen
          cases hm : inode.hasMode S_IRUSR with
          | false => simp [hm] at hopen
          | true =>
            simp only [hm, ↓reduceIte, AsmCore.FsResolve.ok.injEq] at hopen
            subst hopen
            exact ⟨pp, tp, targetIno, inode, hplen,
              hresolve (by simp only [hres, NotSymlinkOk, hin, hc]), hin, hm, hc⟩
        | opaqueFile _ => simp [hc] at hopen
        | symlink _ | opaqueSymlink _ => simp [hc] at hopen

private theorem linuxStep_openat_rdonly_gen_file_aux {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fStdio : LinuxMemFrag} {dqFs dqPath : Iris.DFrac} {tree : FsTree}
    {pathBytes bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hnoClosed : ∀ m os, LinuxMemRel env.cfg m os fStdio → os.fs.hasClosedFreeStdioSlot = false)
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnodir : args.a2.truncate 32 &&& env.abi.oDirectory.truncate 32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup tree pathBytes = .ok (some bs))
    (hnoPath : args.a2.truncate 32 &&& O_PATH_W32 = 0#32 := by decide) :
    let fRest := LinuxMemFrag.fragFsTree dqFs tree •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (fStdio • (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧
        (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .file bs) ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) := by
  intro fRest
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hnc := hnoClosed m os (linuxMemRel_mono_left hrel)
  have hrelR := linuxMemRel_mono_right hrel
  have ⟨fd, hfdRange, halloc, hfdNone⟩ :=
    linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hrelR)
  have halloc0 : os.fs.allocFdFrom 0 = some (BitVec.ofNat 64 fd) :=
    (allocFdFrom_zero_eq_allocFd_of_noClosed hnc).trans halloc
  have hrelFs := linuxMemRel_mono_left (linuxMemRel_mono_right hrelR)
  have htree : os.fs.tree = tree := (linuxMemRel_fsTree_eq hrelFs).2
  obtain ⟨hcwd, _⟩ := linuxMemRel_fsTree_fsStruct hrelFs
  obtain ⟨pp, tp, targetIno, inode, hplen, hresAll, hinode, hmodeR, hcontent⟩ :=
    openatRdonlyLookup_ok_unpack htree hcwd hopen
  have hrc := readCString_of_linuxMemRel (linuxMemRel_mono_right (linuxMemRel_mono_right hrelR)) hnul hplen
  have hpermOs : AsmCore.checkOwnerPerm inode (S_IRUSR ||| 0#16) = .ok () := by
    simpa only [BitVec.or_zero] using checkOwnerPerm_of_hasMode hmodeR
  let desc : FdEntry :=
    { ino := targetIno, accMode := .rdonly,
      append := (args.a2.truncate 32 &&& O_APPEND_W32) != 0#32,
      cloexec := (args.a2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
      nonblock := (args.a2.truncate 32 &&& O_NONBLOCK_W32) != 0#32,
      offset := 0, kind := .localFile }
  have heq : AsmCore.execOpenat env.abi args m os =
      AsmCore.SyscallResult.retVal m (os.setFs (os.fs.setFd (BitVec.ofNat 64 fd) (some desc)))
        (BitVec.ofNat 64 fd) := by
    have hnu : AsmCore.isDevUrandomPath (cStringOfBytes pathBytes) = false := by
      unfold AsmCore.isDevUrandomPath
      by_cases hl : AsmCore.hasLeadingSlash (cStringOfBytes pathBytes) = true
      · exfalso
        have h := hresAll false
        unfold AsmCore.resolveAtPath at h; simp [hl] at h; split at h <;> cases h
      · simp [hl]
    unfold AsmCore.execOpenat
    dsimp only []
    rw [hdfd, hflags_ok, hrc]
    unfold AsmCore.openatPure
    simp only [hflags_ok, halloc0, hnu, hnoPath, hrdonly, hnocreat, hnotrunc, hnodir,
      beq_self_eq_true, bne_self_eq_false, Bool.not_false, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show (0#64 &&& RESOLVE_NO_MAGICLINKS != 0#64) = false from rfl,
      show (0#64 &&& RESOLVE_NO_SYMLINKS != 0#64) = false from rfl,
      show (0#64 &&& RESOLVE_BENEATH != 0#64) = false from rfl,
      show (0#64 &&& RESOLVE_IN_ROOT != 0#64) = false from rfl,
      show (0#64 &&& RESOLVE_NO_XDEV != 0#64) = false from rfl,
      hresAll _, htree, hinode, hcontent, FdAccessMode.canRead, FdAccessMode.canWrite,
      Bool.or_false, hpermOs, AsmCore.applyOpenVerdict, desc]
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig,
    fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest),
    fun frame hf => linuxMemRel_alloc_fd_under_stdio hfdRange hfdNone hf,
    fd, desc, hfdRange.1, hfdRange.2, rfl, rfl, rfl, ⟨inode, hinode, hcontent⟩, rfl, rfl⟩

private theorem linuxStep_openat_rdonly_gen_dir_aux {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fStdio : LinuxMemFrag} {dqFs dqPath : Iris.DFrac} {tree : FsTree}
    {pathBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hnoClosed : ∀ m os, LinuxMemRel env.cfg m os fStdio → os.fs.hasClosedFreeStdioSlot = false)
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup tree pathBytes = .ok none)
    (hnoPath : args.a2.truncate 32 &&& O_PATH_W32 = 0#32 := by decide) :
    let fRest := LinuxMemFrag.fragFsTree dqFs tree •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (fStdio • (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧
        (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .dir) ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) := by
  intro fRest
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hnc := hnoClosed m os (linuxMemRel_mono_left hrel)
  have hrelR := linuxMemRel_mono_right hrel
  have ⟨fd, hfdRange, halloc, hfdNone⟩ :=
    linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hrelR)
  have halloc0 : os.fs.allocFdFrom 0 = some (BitVec.ofNat 64 fd) :=
    (allocFdFrom_zero_eq_allocFd_of_noClosed hnc).trans halloc
  have hrelFs := linuxMemRel_mono_left (linuxMemRel_mono_right hrelR)
  have htree : os.fs.tree = tree := (linuxMemRel_fsTree_eq hrelFs).2
  obtain ⟨hcwd, _⟩ := linuxMemRel_fsTree_fsStruct hrelFs
  obtain ⟨pp, tp, targetIno, inode, hplen, hresAll, hinode, hmodeR, hcontent⟩ :=
    openatRdonlyLookup_ok_unpack htree hcwd hopen
  have hrc := readCString_of_linuxMemRel (linuxMemRel_mono_right (linuxMemRel_mono_right hrelR)) hnul hplen
  have hpermOs : AsmCore.checkOwnerPerm inode S_IRUSR = .ok () :=
    checkOwnerPerm_of_hasMode hmodeR
  let desc : FdEntry :=
    { ino := targetIno, accMode := .rdonly,
      append := (args.a2.truncate 32 &&& O_APPEND_W32) != 0#32,
      cloexec := (args.a2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
      nonblock := (args.a2.truncate 32 &&& O_NONBLOCK_W32) != 0#32,
      offset := 0, kind := .localDir }
  have heq : AsmCore.execOpenat env.abi args m os =
      AsmCore.SyscallResult.retVal m (os.setFs (os.fs.setFd (BitVec.ofNat 64 fd) (some desc)))
        (BitVec.ofNat 64 fd) := by
    have hnu : AsmCore.isDevUrandomPath (cStringOfBytes pathBytes) = false := by
      unfold AsmCore.isDevUrandomPath
      by_cases hl : AsmCore.hasLeadingSlash (cStringOfBytes pathBytes) = true
      · exfalso
        have h := hresAll false
        unfold AsmCore.resolveAtPath at h; simp [hl] at h; split at h <;> cases h
      · simp [hl]
    unfold AsmCore.execOpenat
    dsimp only []
    rw [hdfd, hflags_ok, hrc]
    unfold AsmCore.openatPure
    simp only [hflags_ok, halloc0, hnu, hnoPath, hrdonly, hnocreat, hnotrunc,
      beq_self_eq_true, bne_self_eq_false, Bool.not_false, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      show (FdAccessMode.rdonly != FdAccessMode.rdonly) = false from rfl,
      show (0#64 &&& RESOLVE_NO_MAGICLINKS != 0#64) = false from rfl,
      show (0#64 &&& RESOLVE_NO_SYMLINKS != 0#64) = false from rfl,
      show (0#64 &&& RESOLVE_BENEATH != 0#64) = false from rfl,
      show (0#64 &&& RESOLVE_IN_ROOT != 0#64) = false from rfl,
      show (0#64 &&& RESOLVE_NO_XDEV != 0#64) = false from rfl,
      hresAll _, htree, hinode, hcontent, hpermOs, AsmCore.applyOpenVerdict, desc]
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig,
    fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest),
    fun frame hf => linuxMemRel_alloc_fd_under_stdio hfdRange hfdNone hf,
    fd, desc, hfdRange.1, hfdRange.2, rfl, rfl, rfl, ⟨inode, hinode, hcontent⟩, rfl, rfl⟩

private theorem linuxStep_openat_rdonly_gen_err_aux {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fStdio : LinuxMemFrag} {dqFs dqPath : Iris.DFrac} {tree : FsTree}
    {pathBytes : List (BitVec 8)} {err : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hnoClosed : ∀ m os, LinuxMemRel env.cfg m os fStdio → os.fs.hasClosedFreeStdioSlot = false)
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup tree pathBytes = .errno err) :
    let fPre := fStdio • (LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragFsTree dqFs tree •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])))
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args fPre onExit onOom
      (fun ret fPost => ret = -err ∧ fPost = fPre) := by
  intro fPre
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hnc := hnoClosed m os (linuxMemRel_mono_left hrel)
  have hrelR := linuxMemRel_mono_right hrel
  have ⟨fd, _, halloc, _⟩ := linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hrelR)
  have halloc0 : os.fs.allocFdFrom 0 = some (BitVec.ofNat 64 fd) :=
    (allocFdFrom_zero_eq_allocFd_of_noClosed hnc).trans halloc
  have hrelFs := linuxMemRel_mono_left (linuxMemRel_mono_right hrelR)
  have htree : os.fs.tree = tree := (linuxMemRel_fsTree_eq hrelFs).2
  obtain ⟨hcwd, _⟩ := linuxMemRel_fsTree_fsStruct hrelFs
  have hrelPath := linuxMemRel_mono_right (linuxMemRel_mono_right hrelR)
  have heq : AsmCore.execOpenat env.abi args m os = AsmCore.SyscallResult.retVal m os (-err) := by
    unfold openatRdonlyLookup at hopen
    by_cases hge : pathBytes.length ≥ PATH_MAX
    · simp only [hge, ↓reduceIte, AsmCore.FsResolve.errno.injEq] at hopen; subst hopen
      unfold AsmCore.execOpenat; dsimp only []
      rw [hflags_ok, readCString_ge_pathMax_of_linuxMemRel hrelPath hnul hge, halloc0]
    · simp only [hge, ↓reduceIte] at hopen
      have hnu : AsmCore.isDevUrandomPath (cStringOfBytes pathBytes) = false := by
        unfold AsmCore.isDevUrandomPath
        by_cases hl : AsmCore.hasLeadingSlash (cStringOfBytes pathBytes) = true
        · exfalso
          by_cases he : cStringOfBytes pathBytes = ""
          · simp [he, AsmCore.hasLeadingSlash] at hl
          · have htr : AsmCore.resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
                (cStringOfBytes pathBytes) (followLast := false) =
                .trap "unmodeled absolute path" := by
              unfold AsmCore.resolveAtPath; simp [hl, he]
            rw [htr] at hopen; cases hopen
        · simp [hl]
      unfold AsmCore.execOpenat; dsimp only []
      rw [hdfd, hflags_ok, readCString_of_linuxMemRel hrelPath hnul (by omega)]
      unfold AsmCore.openatPure
      simp only [hflags_ok, halloc0, hnu, hnocreat, bne_self_eq_false, Bool.and_false, Bool.false_and,
        Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        show (0#64 &&& RESOLVE_NO_MAGICLINKS != 0#64) = false from rfl,
        show (0#64 &&& RESOLVE_NO_SYMLINKS != 0#64) = false from rfl,
        show (0#64 &&& RESOLVE_BENEATH != 0#64) = false from rfl,
        show (0#64 &&& RESOLVE_IN_ROOT != 0#64) = false from rfl,
        show (0#64 &&& RESOLVE_NO_XDEV != 0#64) = false from rfl]
      cases hres : AsmCore.resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
          (cStringOfBytes pathBytes) (followLast := false) with
      | trap msg => rw [hres] at hopen; cases hopen
      | errno e =>
        simp only [hres] at hopen
        by_cases he : (e == EACCES) = true
        · simp [he] at hopen
        · simp only [he, Bool.false_eq_true, ↓reduceIte, AsmCore.FsResolve.errno.injEq] at hopen
          subst hopen
          have hns : NotSymlinkOk tree (AsmCore.resolveAtPath (({} : FsState).setTree tree)
              AT_FDCWD_W32 (cStringOfBytes pathBytes) false) := by
            simp only [hres, NotSymlinkOk]
          have hfl := resolveAtPath_followLast_eq hns
            (!((args.a2.truncate 32 &&& env.abi.oNofollow.truncate 32) != 0#32))
          have hflEq : AsmCore.resolveAtPath (({} : FsState).setTree tree)
              AT_FDCWD_W32 (cStringOfBytes pathBytes)
              (followLast := !((args.a2.truncate 32 &&& env.abi.oNofollow.truncate 32) != 0#32)) =
              .errno e := hfl.trans hres
          have hresOs : AsmCore.resolveAtPath os.fs AT_FDCWD_W32 (cStringOfBytes pathBytes)
              (followLast := !((args.a2.truncate 32 &&& env.abi.oNofollow.truncate 32) != 0#32)) =
              .errno e := by
            rw [resolveAtPath_atFdcwd_congr (fs2 := ({} : FsState).setTree tree) htree hcwd _ _]
            exact hflEq
          rw [hresOs]; rfl
      | ok triple =>
        rcases triple with ⟨pp, tp, targetIno?⟩
        simp only [hres] at hopen
        cases targetIno? with
        | none =>
          simp only [AsmCore.FsResolve.errno.injEq] at hopen; subst hopen
          have hns : NotSymlinkOk tree (AsmCore.resolveAtPath (({} : FsState).setTree tree)
              AT_FDCWD_W32 (cStringOfBytes pathBytes) false) := by
            simp only [hres, NotSymlinkOk]
          have hfl := resolveAtPath_followLast_eq hns
            (!((args.a2.truncate 32 &&& env.abi.oNofollow.truncate 32) != 0#32))
          have hflEq : AsmCore.resolveAtPath (({} : FsState).setTree tree)
              AT_FDCWD_W32 (cStringOfBytes pathBytes)
              (followLast := !((args.a2.truncate 32 &&& env.abi.oNofollow.truncate 32) != 0#32)) =
              .ok (pp, tp, none) := hfl.trans hres
          have hresOs : AsmCore.resolveAtPath os.fs AT_FDCWD_W32 (cStringOfBytes pathBytes)
              (followLast := !((args.a2.truncate 32 &&& env.abi.oNofollow.truncate 32) != 0#32)) =
              .ok (pp, tp, none) := by
            rw [resolveAtPath_atFdcwd_congr (fs2 := ({} : FsState).setTree tree) htree hcwd _ _]
            exact hflEq
          rw [hresOs]; rfl
        | some targetIno =>
          simp only [] at hopen
          cases hin : tree.inodes targetIno with
          | none =>
            simp only [hin, AsmCore.FsResolve.errno.injEq] at hopen; subst hopen
            have hns : NotSymlinkOk tree (AsmCore.resolveAtPath (({} : FsState).setTree tree)
                AT_FDCWD_W32 (cStringOfBytes pathBytes) false) := by
              simp only [hres, NotSymlinkOk, hin]
            have hfl := resolveAtPath_followLast_eq hns
              (!((args.a2.truncate 32 &&& env.abi.oNofollow.truncate 32) != 0#32))
            have hflEq : AsmCore.resolveAtPath (({} : FsState).setTree tree)
                AT_FDCWD_W32 (cStringOfBytes pathBytes)
                (followLast := !((args.a2.truncate 32 &&& env.abi.oNofollow.truncate 32) != 0#32)) =
                .ok (pp, tp, some targetIno) := hfl.trans hres
            have hresOs : AsmCore.resolveAtPath os.fs AT_FDCWD_W32 (cStringOfBytes pathBytes)
                (followLast := !((args.a2.truncate 32 &&& env.abi.oNofollow.truncate 32) != 0#32)) =
                .ok (pp, tp, some targetIno) := by
              rw [resolveAtPath_atFdcwd_congr (fs2 := ({} : FsState).setTree tree) htree hcwd _ _]
              exact hflEq
            rw [hresOs]; dsimp only []; rw [htree, hin]; rfl
          | some inode =>
            simp only [hin] at hopen
            cases hc : inode.content with
            | dir => simp only [hc] at hopen; cases hm : inode.hasMode S_IRUSR <;> simp [hm] at hopen
            | file _ => simp only [hc] at hopen; cases hm : inode.hasMode S_IRUSR <;> simp [hm] at hopen
            | opaqueFile _ | symlink _ | opaqueSymlink _ => simp [hc] at hopen
  rw [heq]; exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig, fPre, fun _ hf => hf, rfl, rfl⟩

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, batch `stdin`) opening a regular file. -/
theorem linuxStep_openat_rdonly_gen_file {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree}
    {pathBytes bs rem : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnodir : args.a2.truncate 32 &&& env.abi.oDirectory.truncate 32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup tree pathBytes = .ok (some bs))
    (hnoPath : args.a2.truncate 32 &&& O_PATH_W32 = 0#32 := by decide) :
    let fRest := LinuxMemFrag.fragFsTree dqFs tree •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧
        (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .file bs) ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) :=
  linuxStep_openat_rdonly_gen_file_aux (fun _ _ h => linuxMemRel_stdin_noClosedStdio h)
    hdfd hflags_ok hrdonly hnocreat hnotrunc hnodir hnul hopen hnoPath

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, batch `stdin`) opening a directory. -/
theorem linuxStep_openat_rdonly_gen_dir {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree}
    {pathBytes rem : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup tree pathBytes = .ok none)
    (hnoPath : args.a2.truncate 32 &&& O_PATH_W32 = 0#32 := by decide) :
    let fRest := LinuxMemFrag.fragFsTree dqFs tree •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧
        (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .dir) ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) :=
  linuxStep_openat_rdonly_gen_dir_aux (fun _ _ h => linuxMemRel_stdin_noClosedStdio h)
    hdfd hflags_ok hrdonly hnocreat hnotrunc hnul hopen hnoPath

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `!O_CREAT`, batch `stdin`) across all lookup errors. -/
theorem linuxStep_openat_rdonly_gen_err {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree}
    {pathBytes rem : List (BitVec 8)} {err : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup tree pathBytes = .errno err) :
    let fPre := LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdCredit 1 •
      (LinuxMemFrag.fragFsTree dqFs tree • LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])))
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args fPre onExit onOom
      (fun ret fPost => ret = -err ∧ fPost = fPre) :=
  linuxStep_openat_rdonly_gen_err_aux (fun _ _ h => linuxMemRel_stdin_noClosedStdio h)
    hdfd hflags_ok hnocreat hnul hopen

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, interactive `stdin` with `closed = 0#3`)
    opening a regular file. -/
theorem linuxStep_openat_rdonly_gen_file_interactive {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree}
    {pathBytes bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnodir : args.a2.truncate 32 &&& env.abi.oDirectory.truncate 32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup tree pathBytes = .ok (some bs))
    (hnoPath : args.a2.truncate 32 &&& O_PATH_W32 = 0#32 := by decide) :
    let fRest := LinuxMemFrag.fragFsTree dqFs tree •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
        (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧
        (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .file bs) ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
          (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) :=
  linuxStep_openat_rdonly_gen_file_aux (fun _ _ h => linuxMemRel_stdinInteractive_noClosedStdio h)
    hdfd hflags_ok hrdonly hnocreat hnotrunc hnodir hnul hopen hnoPath

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, interactive `stdin` with `closed = 0#3`)
    opening a directory. -/
theorem linuxStep_openat_rdonly_gen_dir_interactive {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree}
    {pathBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup tree pathBytes = .ok none)
    (hnoPath : args.a2.truncate 32 &&& O_PATH_W32 = 0#32 := by decide) :
    let fRest := LinuxMemFrag.fragFsTree dqFs tree •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
        (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧
        (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .dir) ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
          (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) :=
  linuxStep_openat_rdonly_gen_dir_aux (fun _ _ h => linuxMemRel_stdinInteractive_noClosedStdio h)
    hdfd hflags_ok hrdonly hnocreat hnotrunc hnul hopen hnoPath

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `!O_CREAT`, interactive `stdin` with `closed = 0#3`)
    across all lookup errors. -/
theorem linuxStep_openat_rdonly_gen_err_interactive {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree}
    {pathBytes : List (BitVec 8)} {err : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup tree pathBytes = .errno err) :
    let fPre := LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
      (LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragFsTree dqFs tree •
        LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])))
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args fPre onExit onOom
      (fun ret fPost => ret = -err ∧ fPost = fPre) :=
  linuxStep_openat_rdonly_gen_err_aux (fun _ _ h => linuxMemRel_stdinInteractive_noClosedStdio h)
    hdfd hflags_ok hnocreat hnul hopen

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, batch `stdin`) opening a regular file. -/
theorem step_sys_openat_rdonly_gen_file_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree} {pathBytes bs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup tree pathBytes = .ok (some bs)) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
        (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
          (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.exists fun fd : Nat => Iris.BI.BIBase.exists fun desc : FdEntry =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure
          (3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧
           (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .file bs)))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }))
          (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
            (Iris.BI.BIBase.sep (ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc))
              (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))) := by
  have ⟨hfok, hrd, hnc, hnt, hnd, hnp⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_file (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (dqFs := dqFs) (dqPath := dqPath) (rem := rem) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hrd hnc hnt hnd hnul hopen hnp
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨fd, desc, h3, hlt, hk, hoff, hcr, hino, rfl, rfl⟩
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro fd)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro desc)
  refine bi_pure_sep_intro ⟨h3, hlt, hk, hoff, hcr, hino⟩ ?_
  simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdOwn, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, batch `stdin`) opening a directory. -/
theorem step_sys_openat_rdonly_gen_dir_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree} {pathBytes rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup tree pathBytes = .ok none) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
        (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
          (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.exists fun fd : Nat => Iris.BI.BIBase.exists fun desc : FdEntry =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure
          (3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧
           (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .dir)))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }))
          (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
            (Iris.BI.BIBase.sep (ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc))
              (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))) := by
  have ⟨hfok, hrd, hnc, hnt, _, hnp⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_dir (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (dqFs := dqFs) (dqPath := dqPath) (rem := rem) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hrd hnc hnt hnul hopen hnp
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨fd, desc, h3, hlt, hk, hoff, hcr, hdir, rfl, rfl⟩
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro fd)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro desc)
  refine bi_pure_sep_intro ⟨h3, hlt, hk, hoff, hcr, hdir⟩ ?_
  simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdOwn, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `!O_CREAT`, batch `stdin`) across all lookup errors. -/
theorem step_sys_openat_rdonly_gen_err_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree} {pathBytes rem : List (BitVec 8)} {err : BitVec 64}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup tree pathBytes = .errno err) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
        (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
          (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := -err }))
        (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8]))))))) := by
  have ⟨hfok, _, hnc, _, _, _⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_err (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (dqFs := dqFs) (dqPath := dqPath) (rem := rem) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hnc hnul hopen
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨rfl, rfl⟩
  simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, interactive `stdin` with `closed = 0#3`)
    opening a regular file. -/
theorem step_sys_openat_rdonly_gen_file_interactive_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree} {pathBytes bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup tree pathBytes = .ok (some bs)) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb))
        (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.exists fun fd : Nat => Iris.BI.BIBase.exists fun desc : FdEntry =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure
          (3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧
           (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .file bs)))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }))
          (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
            (Iris.BI.BIBase.sep (ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc))
              (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))) := by
  have ⟨hfok, hrd, hnc, hnt, hnd, hnp⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_file_interactive (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (allBytes := allBytes)
    (dqFs := dqFs) (dqPath := dqPath) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hrd hnc hnt hnd hnul hopen hnp
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdCredit, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨fd, desc, h3, hlt, hk, hoff, hcr, hino, rfl, rfl⟩
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro fd)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro desc)
  refine bi_pure_sep_intro ⟨h3, hlt, hk, hoff, hcr, hino⟩ ?_
  simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdOwn, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, interactive `stdin` with `closed = 0#3`)
    opening a directory. -/
theorem step_sys_openat_rdonly_gen_dir_interactive_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree} {pathBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup tree pathBytes = .ok none) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb))
        (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.exists fun fd : Nat => Iris.BI.BIBase.exists fun desc : FdEntry =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure
          (3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧
           (∃ inode : FsInode, tree.inodes desc.ino = some inode ∧ inode.content = .dir)))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }))
          (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
            (Iris.BI.BIBase.sep (ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc))
              (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))) := by
  have ⟨hfok, hrd, hnc, hnt, _, hnp⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_dir_interactive (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (allBytes := allBytes)
    (dqFs := dqFs) (dqPath := dqPath) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hrd hnc hnt hnul hopen hnp
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdCredit, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨fd, desc, h3, hlt, hk, hoff, hcr, hdir, rfl, rfl⟩
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro fd)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro desc)
  refine bi_pure_sep_intro ⟨h3, hlt, hk, hoff, hcr, hdir⟩ ?_
  simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdOwn, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `!O_CREAT`, interactive `stdin` with `closed = 0#3`)
    across all lookup errors. -/
theorem step_sys_openat_rdonly_gen_err_interactive_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {tree : FsTree} {pathBytes : List (BitVec 8)} {err : BitVec 64}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup tree pathBytes = .errno err) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb))
        (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := -err }))
        (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsTree dqFs tree)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8]))))))) := by
  have ⟨hfok, _, hnc, _, _, _⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_err_interactive (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (allBytes := allBytes)
    (dqFs := dqFs) (dqPath := dqPath) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hnc hnul hopen
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdCredit, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨rfl, rfl⟩
  simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdCredit, ofLinux_fragFsTree, ofLinux_fragPtsTo, ownFrag_op]; rfl

end AtomSep
