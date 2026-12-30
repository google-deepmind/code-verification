/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Core
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers
import VerifiedLibraries.MuslRust.Generated.OpenDecomp

/-!
# Interactive Musl `open` (`VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Open`)

Placement-generic ProofLib V5 (`MidProg`) proofs for musl `open` (`openAtom` via `OpenDecomp`):
- `openCtx`, `OpenPlacement`
- `open_rdonly_sym_ok` (`O_RDONLY` / `O_RDONLY | O_CLOEXEC` opening an existing regular file)
- `open_rdonly_enoent_sym_ok` (`O_RDONLY` / `O_RDONLY | O_CLOEXEC` missing path returning `-1` with `ErrnoOwn`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Interactive

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4

/-! ## 1. Public Context & Placement -/

public section

/-- Loaded code atoms for musl `open` (`openAtom`, `__syscall_cp`, `__syscall_ret`,
    `___errno_location`). -/
@[expose] def openCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded openAtom pl ∗
  syscallCpCtx pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl

instance instSepPersistentOpenCtx (pl : LinkPlacement) :
    SepPersistent (openCtx pl) := by
  unfold openCtx; infer_instance

/-- Placement hypotheses for musl `open`. -/
@[expose] def OpenPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "open" = pl.atomAddr openAtom.id ∧
  SyscallCpPlacement pl ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id ∧
  pl.veneerAt openAtom.id 0x64 = none ∧
  pl.veneerAt openAtom.id 0x8c = none ∧
  pl.veneerAt syscall_retAtom.id 0x24 = none

end -- public section

/-! ## 2. Shared V5 Lowering & Bit-Level Helpers -/

private theorem open_veneers_loaded {pl : LinkPlacement}
    (hven64 : pl.veneerAt openAtom.id 0x64 = none)
    (hven8c : pl.veneerAt openAtom.id 0x8c = none) :
    openCtx pl ⊢ AtomVeneersLoaded openAtom pl := by
  refine Entails.trans (affine_elim (openCtx pl)) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
  simp only [openAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hven64
  · exact hven8c

private theorem open_lower_l2 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (envCtx : Arm64EnvCtx) (hpl : OpenPlacement pl)
    (hCallCp : ∀ sig spec,
      callConvToCallSig? cc7_1 0 .sysv = some sig →
      envCtx.calls 0 12 spec →
      openCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp") (V4CallSpec.toCallSpec sig spec))
    (hCallRet : ∀ sig spec,
      callConvToCallSig? cc1_1 32 .sysv = some sig →
      envCtx.calls 1 3 spec →
      openCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret") (V4CallSpec.toCallSpec sig spec))
    (hSvcSetfd : ∀ spec,
      envCtx.calls 2 9 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (openCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([Arm64Loc.gpr 8, Arm64Loc.gpr 0, Arm64Loc.gpr 1, Arm64Loc.gpr 2].map
              (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post ([Arm64Loc.gpr 8, Arm64Loc.gpr 0, Arm64Loc.gpr 1, Arm64Loc.gpr 2].map
                (Arm64Loc.readMachineRegs rb)) [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr openAtom.id) (openCtx pl) envCtx
      cc3_1 112 .sysv
      (MuslFrameChunksAbLayout open_hints.frameSize 112 open_hints.chunks) open_l2 := by
  rcases hpl with ⟨_, _, _, _, hven64, hven8c, _⟩
  have hL1 := muslAtomBridge_abiLowerSoundTermTpidrWith onExit openAtom pl (openCtx pl)
    muslCcTable cc3_1 open_hints open_l1 envCtx 32 (fun d => if d.sym == 0 then 0 else 32)
    rfl (fun _ h => h) (sepConj_elim_left _ _) (open_veneers_loaded hven64 hven8c) open_cert1
    (by intro d hd; simp only [open_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> decide)
    (by intro desc calleeCc sig spec hMem hCc hSig hCall
        simp only [open_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · have hCcEq : calleeCc = cc7_1 := by
            have hLk : muslCcTable.lookup 12 = some cc7_1 := rfl
            rw [hLk] at hCc; exact Option.some.inj hCc.symm
          subst hCcEq
          exact ⟨by simp [LinkPlacement.isUndefWeakTarget],
            by simpa [LinkPlacement.resolveTarget] using hCallCp sig spec hSig hCall⟩
        · have hCcEq : calleeCc = cc1_1 := by
            have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl
            rw [hLk] at hCc; exact Option.some.inj hCc.symm
          subst hCcEq
          exact ⟨by simp [LinkPlacement.isUndefWeakTarget],
            by simpa [LinkPlacement.resolveTarget] using hCallRet sig spec hSig hCall⟩)
    (hStackBound := by decide)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rb tp0 hAl
      simp only [open_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      exact hSvcSetfd spec hCall pc0 rb tp0 hAl)
    (hSvcExiting := by
      intro desc _ hMem hEx
      simp only [open_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem; simp at hEx)
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (hAlloc := by decide) (hCtx := Entails.rfl)
    (hRef := L2.checkRaise_sound_term arm64V4Arch .erased (openCtx pl) (instSepPersistentOpenCtx pl)
      open_l1 open_l2 L2.L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) open_cert2)
    (hLower := hL1)

private theorem open_fd_lt_errThreshold {fd : Nat} (hLt : fd < FsState.maxOpenFds) :
    BitVec.ofNat 64 fd < syscallErrThreshold := by
  have hMax : FsState.maxOpenFds = 1024 := rfl
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change fd < (0xfffffffffffff001#64).toNat
  have : (0xfffffffffffff001#64).toNat = 2 ^ 64 - 4095 := by decide
  omega

private theorem open_fd_sxtw_eq {fd : Nat} (hLt : fd < FsState.maxOpenFds) :
    (((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 <<< (32 : Nat)).sshiftRight 32 =
      BitVec.ofNat 64 fd := by
  have hMax : FsState.maxOpenFds = 1024 := rfl
  have hToNat : (BitVec.ofNat 64 fd).toNat = fd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toInt_eq
  have h1 : (((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 <<< (32 : Nat)).toNat = fd * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hToNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : (((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 <<< (32 : Nat)).toInt = ((fd * 2 ^ 32 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, h1]; split <;> omega
  have h3 : (BitVec.ofNat 64 fd).toInt = (fd : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hToNat]; split <;> omega
  rw [BitVec.toInt_sshiftRight, h2, h3,
    show (((fd * 2 ^ 32 : Nat) : Int) >>> (32 : Nat)) = (((fd * 2 ^ 32 : Nat) : Int) / ((2 ^ 32 : Nat) : Int)) by
      simp [Int.shiftRight_eq_div_pow]]
  omega

private theorem open_fd_bit31_zero {fd : Nat} (hLt : fd < FsState.maxOpenFds) :
    ((BitVec.ofNat 64 fd).truncate 32 &&& 0x80000000#32 == 0#32) = true := by
  have hMax : FsState.maxOpenFds = 1024 := rfl
  rw [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
  by_cases h31 : i = 31
  · subst h31
    have hZero : Nat.testBit fd 31 = false := Nat.testBit_lt_two_pow (by omega)
    simp [hZero]
  · have hMask : (2147483648 : Nat).testBit i = false := by
      rw [show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]
      simp [Ne.symm h31]
    simp [hMask]

private theorem call_erased_ret64 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F : SepProp}
    {spec : V4CallSpec SepProp} {argVals : List Val}
    (hCall : envCtx.calls sym cc spec)
    (hArgs : envGetList env argVars = argVals := by rfl)
    (hPre : P ⊢ (spec.pre argVals ∗ F))
    (hPostOther : ∀ rets : List Val, (∀ r : BitVec 64, rets ≠ [.int .w64 r]) →
      spec.post argVals rets ⊢ ⌜False⌝)
    (hCont : ∀ r : BitVec 64, (spec.post argVals [.int .w64 r] ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (.int .w64 r :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab
    (fun o _ => onExit o) (F := F) (spec := spec) hCall ?_ ?_
  · rw [hArgs]; exact hPre
  · intro rets
    rw [hArgs]
    by_cases h1 : ∃ r : BitVec 64, rets = [.int .w64 r]
    · rcases h1 with ⟨r, rfl⟩
      exact hCont r
    · have hOther : ∀ r : BitVec 64, rets ≠ [.int .w64 r] := fun r h => h1 ⟨r, h⟩
      exact Entails.trans (sepConj_mono_left _ (hPostOther rets hOther))
        (pure_sepConj_elim_left False.elim)

/-! ## 3. `open_rdonly_sym_ok` & `open_rdonly_enoent_sym_ok` -/

private def syscallRetOkV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with
    | [.int .w64 r] => ⌜r < syscallErrThreshold⌝
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 r], [.int .w64 ret] => ⌜ret = r⌝
    | _, _ => ⌜False⌝

private def syscallRetFullV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with
    | [.int .w64 _] => ErrnoOwn
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 r], [.int .w64 ret] =>
        ErrnoOwn ∗ ⌜ret = if r < syscallErrThreshold then r else -1#64⌝
    | _, _ => ⌜False⌝

public section

/-- Placement-generic ProofLib V5 proof of `open(path, O_RDONLY [| O_CLOEXEC])` opening an
    existing regular file. -/
theorem open_rdonly_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (dqFs dqPath : Dfrac) (tree : FsTree)
    (pathBytes content rem : List (BitVec 8)) (cloexec : Bool)
    (hpl : OpenPlacement pl) :
    let flagsW32 : BitVec 32 := if cloexec then O_CLOEXEC_W32 else 0#32
    let ino := (tree.lookupName (normalizePath (cStringOfBytes pathBytes))).getD 0
    AbiCallOk onExit (pl.symAddr "open") (openCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x1.truncate 32 = flagsW32 ∧
            0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧
            ValidRelFilePath (cStringOfBytes pathBytes) ∧
            tree.entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content) ∧
            fsResolveTargetIno? (resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
              (cStringOfBytes pathBytes) (followLast := true)) =
              some (tree.lookupName (normalizePath (cStringOfBytes pathBytes))) ∧
            fsTreePathHasMode tree (normalizePath (cStringOfBytes pathBytes)) S_IRUSR = true⌝ ∗
          (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x0 dqPath (pathBytes ++ [0#8]))
        post := fun rb rb' =>
          ∃ₛ fd : Nat,
            ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
            stdinStream rem ∗
            fdOwn (BitVec.ofNat 64 fd) .full
              { ino := ino, accMode := .rdonly, append := false,
                cloexec := cloexec, nonblock := false, offset := 0 } ∗
            fsTreeOwn dqFs tree ∗
            ptsTo rb.x0 dqPath (pathBytes ++ [0#8]) } := by
  intro flagsW32 ino
  let expectedFlags32 : BitVec 32 := flagsW32 ||| 131072#32
  let openPreProp : Prop :=
    0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧
    ValidRelFilePath (cStringOfBytes pathBytes) ∧
    tree.entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content) ∧
    fsResolveTargetIno? (resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
      (cStringOfBytes pathBytes) (followLast := true)) =
      some (tree.lookupName (normalizePath (cStringOfBytes pathBytes))) ∧
    fsTreePathHasMode tree (normalizePath (cStringOfBytes pathBytes)) S_IRUSR = true
  let sccpOpenV4 : V4CallSpec SepProp :=
    { cc := 12
      pre := fun args => match args with
        | [.int .w64 nr, .int .w64 dfd, .int .w64 p, .int .w64 fl, _, _, _] =>
            ⌜nr = SYS_OPENAT ∧ dfd.truncate 32 = AT_FDCWD_W32 ∧
              fl.truncate 32 = expectedFlags32 ∧ openPreProp⌝ ∗
            (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo p dqPath (pathBytes ++ [0#8]))
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [_, _, .int .w64 p, _, _, _, _], [.int .w64 r] =>
            ∃ₛ fd : Nat,
              ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ r = BitVec.ofNat 64 fd⌝ ∗
              stdinStream rem ∗
              fdOwn (BitVec.ofNat 64 fd) .full
                { ino := ino, accMode := .rdonly, append := false,
                  cloexec := cloexec, nonblock := false, offset := 0 } ∗
              fsTreeOwn dqFs tree ∗
              ptsTo p dqPath (pathBytes ++ [0#8])
        | _, _ => ⌜False⌝ }
  let svcSetfdV4 : V4CallSpec SepProp :=
    { cc := 9
      pre := fun args => match args with
        | [.int .w64 nr, .int .w64 fdBv, .int .w64 cmd, .int .w64 arg] =>
            ∃ₛ fd : Nat,
              ⌜nr = SYS_FCNTL ∧ 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧
                fdBv = BitVec.ofNat 64 fd ∧ cmd.truncate 32 = F_SETFD_W32 ∧ arg = 1#64⌝ ∗
              fdOwn (BitVec.ofNat 64 fd) .full
                { ino := ino, accMode := .rdonly, append := false,
                  cloexec := cloexec, nonblock := false, offset := 0 }
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [_, .int .w64 fdBv, _, _], [.int .w64 r] =>
            ⌜r = 0#64⌝ ∗
            fdOwn fdBv .full
              { ino := ino, accMode := .rdonly, append := false,
                cloexec := true, nonblock := false, offset := 0 }
        | _, _ => ⌜False⌝ }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 7
      pre := fun args => match args with
        | [.int .w64 p, .int .w64 fl, .int .w64 _] =>
            ⌜fl.truncate 32 = flagsW32 ∧ openPreProp⌝ ∗
            (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo p dqPath (pathBytes ++ [0#8]))
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.int .w64 p, _, _], [.int .w64 r] =>
            ∃ₛ fd : Nat,
              ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ r = BitVec.ofNat 64 fd⌝ ∗
              stdinStream rem ∗
              fdOwn (BitVec.ofNat 64 fd) .full
                { ino := ino, accMode := .rdonly, append := false,
                  cloexec := cloexec, nonblock := false, offset := 0 } ∗
              fsTreeOwn dqFs tree ∗
              ptsTo p dqPath (pathBytes ++ [0#8])
        | _, _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := fun args => by
    dsimp only [v4Spec]; split <;> exact inferInstance
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun args rets => by
    dsimp only [v4Spec]; split <;> exact inferInstance
  let envCtx : Arm64EnvCtx :=
    (((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 12 sccpOpenV4).withCall 1 3 syscallRetOkV4Spec).withCall 2 9 svcSetfdV4
  have hLower : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr openAtom.id) (openCtx pl) envCtx
      cc3_1 112 .sysv (MuslFrameChunksAbLayout open_hints.frameSize 112 open_hints.chunks) open_l2 := by
    refine open_lower_l2 pl envCtx hpl ?_ ?_ ?_
    · intro sig spec hSig hCall
      rcases hCall with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨_, _, rfl⟩ | hEmpty
      · cases hEq
      · cases hEq
      · have hCpAbi : AbiCallOk onExit (pl.symAddr "__syscall_cp") (openCtx pl)
            { stackNeed := 0
              pre := fun rb =>
                ⌜rb.x0 = SYS_OPENAT ∧ rb.x1.truncate 32 = AT_FDCWD_W32 ∧
                  rb.x3.truncate 32 = expectedFlags32 ∧ openPreProp⌝ ∗
                (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x2 dqPath (pathBytes ++ [0#8]))
              post := fun rb rb' =>
                ∃ₛ fd : Nat,
                  ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
                  stdinStream rem ∗
                  fdOwn (BitVec.ofNat 64 fd) .full
                    { ino := ino, accMode := .rdonly, append := false,
                      cloexec := cloexec, nonblock := false, offset := 0 } ∗
                  fsTreeOwn dqFs tree ∗
                  ptsTo rb.x2 dqPath (pathBytes ++ [0#8]) } := by
          refine AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
            (syscall_cp_generic_sym_ok
              (Q := fun rb r =>
                ∃ₛ fd : Nat,
                  ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ r = BitVec.ofNat 64 fd⌝ ∗
                  stdinStream rem ∗
                  fdOwn (BitVec.ofNat 64 fd) .full
                    { ino := ino, accMode := .rdonly, append := false,
                      cloexec := cloexec, nonblock := false, offset := 0 } ∗
                  fsTreeOwn dqFs tree ∗
                  ptsTo rb.x2 dqPath (pathBytes ++ [0#8]))
              hpl.2.1 fun pc rb rSvc hAl hx8 hx0 hx1 hx2 _ _ _ => ?_)
          refine Reaches.mono_pre
            (P' := ⌜rb.x0 = SYS_OPENAT ∧ rb.x1.truncate 32 = AT_FDCWD_W32 ∧
                rb.x3.truncate 32 = expectedFlags32 ∧ openPreProp⌝ ∗
              (codeAt pc (leBytes32 svc0InstrWord) ∗
                (regsOwn rSvc ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
                  ptsTo rSvc.x1 dqPath (pathBytes ++ [0#8]))))
            ?_ (Reaches.pure_left fun ⟨hnr, hdfd, hfl, hnul, hplen, hpath, hfile, hres, hperm⟩ => ?_)
          · rw [hx1]; sep_perm
          · have hflMask : rSvc.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32 := by
              rw [hx2, hfl]; cases cloexec <;> decide
            have hFollow : (!(rSvc.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32 != 0#32)) = true := by
              rw [hx2, hfl]; cases cloexec <;> decide
            have hCloEq : ((rSvc.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32) = cloexec := by
              rw [hx2, hfl]; cases cloexec <;> decide
            have hNbEq : ((rSvc.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32) = false := by
              rw [hx2, hfl]; cases cloexec <;> decide
            have hStep := Reaches.step_sys_openat_rdonly (onExit := onExit) (pc := pc) (rb := rSvc)
              (dqFs := dqFs) (dqPath := dqPath) (tree := tree) (pathBytes := pathBytes)
              (rem := rem) (content := content) hAl (by rw [hx8, hnr]) (by rw [hx0, hdfd])
              hflMask hnul hplen hpath hfile (by rw [hFollow]; exact hres) hperm
            dsimp +zetaDelta only at hStep
            rw [hCloEq, hNbEq] at hStep
            refine Reaches.conseq (Entails.refl _) (fun pc' => ?_) hStep
            refine sepConj_mono_right _ (sepExists_elim fun fd => ?_)
            refine pure_sepConj_elim_left fun ⟨h3, hLt⟩ => ?_
            refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 fd))
            refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ fd))
            rw [hx1]
            exact pure_sepConj_intro_left ⟨h3, hLt, rfl⟩ (by sep_perm)
        exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 0)
          (fun _ => by dsimp only [sccpOpenV4, readCallConvArgs, cc7_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          (fun _ _ => by dsimp only [sccpOpenV4, readCallConvArgs, readCallConvRets, cc7_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          hCpAbi
      · cases hEmpty
    · intro sig spec hSig hCall
      rcases hCall with ⟨hEq, _, _⟩ | ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩ | hEmpty
      · cases hEq
      · have hRetAbi : AbiCallOk onExit (pl.symAddr "__syscall_ret") (openCtx pl) syscallRetOkSpec :=
          AbiCallOk.mono_ctx
            (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
            (syscall_ret_sym_fast_ok hpl.2.2.1)
        exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 32)
          (fun _ => by dsimp only [syscallRetOkV4Spec, syscallRetOkSpec, readCallConvArgs, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          (fun _ _ => by dsimp only [syscallRetOkV4Spec, syscallRetOkSpec, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          hRetAbi
      · cases hEq
      · cases hEmpty
    · intro spec hCall pc0 rb tp0 hAl
      rcases hCall with ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | hEmpty
      · dsimp only [svcSetfdV4, List.map, Arm64Loc.readMachineRegs]
        refine Reaches.mono_pre
          (P' := ∃ₛ fd : Nat,
            ⌜rb.x8 = SYS_FCNTL ∧ 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧
              rb.x0 = BitVec.ofNat 64 fd ∧ rb.x1.truncate 32 = F_SETFD_W32 ∧ rb.x2 = 1#64⌝ ∗
            (codeAt pc0 (leBytes32 svc0InstrWord) ∗
              (regsOwn rb ∗ fdOwn (BitVec.ofNat 64 fd) .full
                { ino := ino, accMode := .rdonly, append := false,
                  cloexec := cloexec, nonblock := false, offset := 0 })) ∗
            (openCtx pl ∗ tpidrOwn .discarded tp0))
          ?_ (Reaches.exists_left fun fd => Reaches.pure_left fun ⟨hnr, h3, hLt, hfd, hcmd, harg⟩ => ?_)
        · refine Entails.trans
            (Q := (∃ₛ fd : Nat,
              ⌜rb.x8 = SYS_FCNTL ∧ 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧
                rb.x0 = BitVec.ofNat 64 fd ∧ rb.x1.truncate 32 = F_SETFD_W32 ∧ rb.x2 = 1#64⌝ ∗
              fdOwn (BitVec.ofNat 64 fd) .full
                { ino := ino, accMode := .rdonly, append := false,
                  cloexec := cloexec, nonblock := false, offset := 0 }) ∗
              (openCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0))
            (by sep_perm) ?_
          refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
          exact sepExists_mono fun fd => by sep_perm
        · have hMax : FsState.maxOpenFds = 1024 := rfl
          have hFdEq : (rb.x0.truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd := by
            rw [hfd]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hFdPos : 0 < (BitVec.ofNat 64 fd).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          have hFdLt : (BitVec.ofNat 64 fd).toNat < 2 ^ 31 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          let desc0 : FdEntry :=
            { ino := ino, accMode := .rdonly, append := false,
              cloexec := cloexec, nonblock := false, offset := 0 }
          have hStep := Reaches.step_sys_fcntl_setfd (onExit := onExit) (pc := pc0) (rb := rb)
            (fd := BitVec.ofNat 64 fd) (desc := desc0)
            hAl hnr hFdEq hFdPos hFdLt hcmd (Or.inl rfl)
          have hClo : ((rb.x2 &&& 1#64) != 0#64) = true := by rw [harg]; decide
          rw [hClo] at hStep
          dsimp only [desc0] at hStep
          refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
            (Reaches.frame (R := openCtx pl ∗ tpidrOwn .discarded tp0) hStep)
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
          refine Entails.trans
            (Q := tpidrOwn .discarded tp0 ∗
              (regsOwn { rb with x0 := 0#64 } ∗
                fdOwn (BitVec.ofNat 64 fd) .full
                  { ino := ino, accMode := .rdonly, append := false,
                    cloexec := true, nonblock := false, offset := 0 }))
            (by sep_perm)
            (sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ 0#64)))
          have hGpr0 : rb.readGpr 0#5 = BitVec.ofNat 64 fd := hfd
          rw [hGpr0]
          exact sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl)
      · cases hEq
      · cases hEq
      · cases hEmpty
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith hLower (spec := v4Spec) ?_
  · rw [hpl.1]
    refine AbiCallOk.conseq (Nat.le_refl 112) ?_ ?_ hOk
    · intro rb
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, cc3_1, aapcs64CallConv,
        Arm64Loc.readMachineRegs, openPreProp]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
      exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl
    · intro rb rb'
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, readCallConvRets, cc3_1,
        aapcs64CallConv, Arm64Loc.readMachineRegs]
      exact Entails.rfl
  · intro tp args ab _
    dsimp only [v4Spec]; split
    · rename_i p fl mode
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hFl, hPreProp⟩ => ?_
      prog_alloca_split (ab 0) into [40, 8]
      prog_enter
      prog_steps
      prog_branch_false by rw [hFl]; cases cloexec <;> decide
      prog_steps
      prog_branch_true by rw [hFl]; cases cloexec <;> decide
      prog_steps
      let stackFrame : SepProp :=
        ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 mode)) ∗
          ⌜(ab 0).toNat + { size := 48 : AllocaSlot }.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 40 ∗ emp
      refine call_erased_ret64 (spec := sccpOpenV4) (F := stackFrame)
        (argVals := [.int .w64 56#64, .int .w64 0xffffffffffffff9c#64, .int .w64 p,
          .int .w64 ((BitVec.zeroExtend 64 (BitVec.truncate 32 fl ||| 131072#32) <<< (32 : Nat)).sshiftRight 32),
          .int .w64 0#64, .int .w64 0#64, .int .w64 0#64])
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (by simp [envGetList, envGet]) ?_
        (fun rets hne => by
          dsimp only [sccpOpenV4]; split
          · exact False.elim (hne _ rfl)
          · exact Entails.rfl) ?_
      · dsimp only [sccpOpenV4, stackFrame]
        have hFlArg : (((BitVec.zeroExtend 64 (BitVec.truncate 32 fl ||| 131072#32) <<< (32 : Nat)).sshiftRight 32).truncate 32) = expectedFlags32 := by
          rw [hFl]; cases cloexec <;> decide
        exact Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hFlArg, hPreProp⟩ Entails.rfl))
      · intro rv
        dsimp only [sccpOpenV4]
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun fd => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨h3, hLt, hRv⟩ => ?_
        subst hRv
        prog_steps
        have hSxtw : ((BitVec.ofNat 64 fd <<< (32 : Nat)).sshiftRight 32) = BitVec.ofNat 64 fd := by
          have hMax : FsState.maxOpenFds = 1024 := rfl
          have hZext : ((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : fd < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : fd < 2 ^ 64)]
          have h := open_fd_sxtw_eq hLt
          rw [hZext] at h
          exact h
        have hSign0 : (BitVec.ofNat 64 fd &&& 0x80000000#64 != 0#64) = false := by
          have hMax : FsState.maxOpenFds = 1024 := rfl
          rw [bne_eq_false_iff_eq]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
          by_cases h31 : i = 31
          · subst h31; have : Nat.testBit fd 31 = false := Nat.testBit_lt_two_pow (by omega); simp [this]
          · have hMask : (2147483648 : Nat).testBit i = false := by
              rw [show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]; simp [Ne.symm h31]
            simp [hMask]
        prog_branch_false by exact hSign0
        prog_steps
        let retOther : ∀ (rArg : BitVec 64) (rets : List Val), (∀ r : BitVec 64, rets ≠ [.int .w64 r]) →
            syscallRetOkV4Spec.post [.int .w64 rArg] rets ⊢ ⌜False⌝ := fun _ rets hne => by
          dsimp only [syscallRetOkV4Spec]; split
          · exact False.elim (hne _ rfl)
          · exact Entails.rfl
        cases cloexec
        · prog_branch_true by rw [hFl]; decide
          prog_steps
          refine call_erased_ret64 (spec := syscallRetOkV4Spec)
            (argVals := [.int .w64 ((BitVec.ofNat 64 fd <<< (32 : Nat)).sshiftRight 32)])
            (F := stdinStream rem ∗
              fdOwn (BitVec.ofNat 64 fd) .full
                { ino := ino, accMode := .rdonly, append := false,
                  cloexec := false, nonblock := false, offset := 0 } ∗
              fsTreeOwn dqFs tree ∗ ptsTo p dqPath (pathBytes ++ [0#8]) ∗ stackFrame)
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simp [envGetList, envGet]) ?_ (retOther _) ?_
          · dsimp only [syscallRetOkV4Spec]; rw [hSxtw]
            exact pure_sepConj_intro_left (open_fd_lt_errThreshold hLt) (by sep_perm)
          · intro rv2
            dsimp only [syscallRetOkV4Spec]
            refine pure_sepConj_elim_left fun hRv2 => ?_
            rw [hSxtw] at hRv2; subst hRv2
            prog_steps
            dsimp only [stackFrame]
            prog_reclaim
            refine Entails.trans ?_ (sepExists_intro _ fd)
            exact pure_sepConj_intro_left ⟨h3, hLt, rfl⟩ (by sep_perm)
        · prog_branch_false by rw [hFl]; decide
          prog_steps
          refine call_erased_ret64 (spec := svcSetfdV4)
            (argVals := [.int .w64 25#64,
              .int .w64 ((BitVec.ofNat 64 fd <<< (32 : Nat)).sshiftRight 32),
              .int .w64 2#64, .int .w64 1#64])
            (F := stdinStream rem ∗ fsTreeOwn dqFs tree ∗
              ptsTo p dqPath (pathBytes ++ [0#8]) ∗ stackFrame)
            (Or.inl ⟨rfl, rfl, rfl⟩) (by simp [envGetList, envGet]) ?_
            (fun rets hne => by
              dsimp only [svcSetfdV4]; split
              · exact False.elim (hne _ rfl)
              · exact Entails.rfl) ?_
          · dsimp only [svcSetfdV4]; rw [hSxtw]
            refine Entails.trans
              (Q := (⌜(25#64 : BitVec 64) = SYS_FCNTL ∧ 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧
                  BitVec.ofNat 64 fd = BitVec.ofNat 64 fd ∧ (2#64 : BitVec 64).truncate 32 = F_SETFD_W32 ∧
                  (1#64 : BitVec 64) = 1#64⌝ ∗
                fdOwn (BitVec.ofNat 64 fd) .full
                  { ino := ino, accMode := .rdonly, append := false,
                    cloexec := true, nonblock := false, offset := 0 }) ∗
                (stdinStream rem ∗ fsTreeOwn dqFs tree ∗ ptsTo p dqPath (pathBytes ++ [0#8]) ∗ stackFrame))
              (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, h3, hLt, rfl, rfl, rfl⟩ Entails.rfl)))
              (sepConj_mono_left _ (sepExists_intro
                (fun fd' : Nat =>
                  ⌜(25#64 : BitVec 64) = SYS_FCNTL ∧ 3 ≤ fd' ∧ fd' < FsState.maxOpenFds ∧
                    BitVec.ofNat 64 fd = BitVec.ofNat 64 fd' ∧ (2#64 : BitVec 64).truncate 32 = F_SETFD_W32 ∧
                    (1#64 : BitVec 64) = 1#64⌝ ∗
                  fdOwn (BitVec.ofNat 64 fd') .full
                    { ino := ino, accMode := .rdonly, append := false,
                      cloexec := true, nonblock := false, offset := 0 }) fd))
          · intro _
            dsimp only [svcSetfdV4]
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun _ => ?_
            rw [hSxtw]
            prog_steps
            refine call_erased_ret64 (spec := syscallRetOkV4Spec)
              (argVals := [.int .w64 (BitVec.ofNat 64 fd)])
              (F := stdinStream rem ∗
                fdOwn (BitVec.ofNat 64 fd) .full
                  { ino := ino, accMode := .rdonly, append := false,
                    cloexec := true, nonblock := false, offset := 0 } ∗
                fsTreeOwn dqFs tree ∗ ptsTo p dqPath (pathBytes ++ [0#8]) ∗ stackFrame)
              (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simp [envGetList, envGet]) ?_ (retOther _) ?_
            · dsimp only [syscallRetOkV4Spec]
              exact pure_sepConj_intro_left (open_fd_lt_errThreshold hLt) (by sep_perm)
            · intro rv2
              dsimp only [syscallRetOkV4Spec]
              refine pure_sepConj_elim_left fun hRv2 => ?_
              subst hRv2
              prog_steps
              dsimp only [stackFrame]
              prog_reclaim
              refine Entails.trans ?_ (sepExists_intro _ fd)
              exact pure_sepConj_intro_left ⟨h3, hLt, rfl⟩ (by sep_perm)
    · exact pure_sepConj_elim_left False.elim

/-- Placement-generic ProofLib V5 proof of `open(path, O_RDONLY [| O_CLOEXEC])` on a missing
    path (`ENOENT`), returning `-1#64` and preserving `ErrnoOwn`. -/
theorem open_rdonly_enoent_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (dqFs dqPath : Dfrac) (tree : FsTree)
    (pathBytes rem : List (BitVec 8)) (cloexec : Bool)
    (hpl : OpenPlacement pl) :
    let flagsW32 : BitVec 32 := if cloexec then O_CLOEXEC_W32 else 0#32
    AbiCallOk onExit (pl.symAddr "open") (openCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x1.truncate 32 = flagsW32 ∧
            0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧
            ValidRelFilePath (cStringOfBytes pathBytes) ∧
            tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
            fsResolveTargetIno? (resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
              (cStringOfBytes pathBytes) (followLast := true)) = some none⌝ ∗
          ErrnoOwn ∗ (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x0 dqPath (pathBytes ++ [0#8]))
        post := fun rb rb' =>
          ⌜rb'.x0 = -1#64⌝ ∗ ErrnoOwn ∗
          (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x0 dqPath (pathBytes ++ [0#8])) } := by
  intro flagsW32
  let expectedFlags32 : BitVec 32 := flagsW32 ||| 131072#32
  let enoentPreProp : Prop :=
    0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧
    ValidRelFilePath (cStringOfBytes pathBytes) ∧
    tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
    fsResolveTargetIno? (resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
      (cStringOfBytes pathBytes) (followLast := true)) = some none
  let sccpEnoentV4 : V4CallSpec SepProp :=
    { cc := 12
      pre := fun args => match args with
        | [.int .w64 nr, .int .w64 dfd, .int .w64 p, .int .w64 fl, _, _, _] =>
            ⌜nr = SYS_OPENAT ∧ dfd.truncate 32 = AT_FDCWD_W32 ∧
              fl.truncate 32 = expectedFlags32 ∧ enoentPreProp⌝ ∗
            (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo p dqPath (pathBytes ++ [0#8]))
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [_, _, .int .w64 p, _, _, _, _], [.int .w64 r] =>
            ⌜r = -ENOENT⌝ ∗
            (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo p dqPath (pathBytes ++ [0#8]))
        | _, _ => ⌜False⌝ }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 7
      pre := fun args => match args with
        | [.int .w64 p, .int .w64 fl, .int .w64 _] =>
            ⌜fl.truncate 32 = flagsW32 ∧ enoentPreProp⌝ ∗
            ErrnoOwn ∗ (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo p dqPath (pathBytes ++ [0#8]))
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.int .w64 p, _, _], [.int .w64 r] =>
            ⌜r = -1#64⌝ ∗ ErrnoOwn ∗
            (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo p dqPath (pathBytes ++ [0#8]))
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 12 sccpEnoentV4).withCall 1 3 syscallRetFullV4Spec
  have hLower : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr openAtom.id) (openCtx pl) envCtx
      cc3_1 112 .sysv (MuslFrameChunksAbLayout open_hints.frameSize 112 open_hints.chunks) open_l2 := by
    refine open_lower_l2 pl envCtx hpl ?_ ?_ ?_
    · intro sig spec hSig hCall
      rcases hCall with ⟨hEq, _, _⟩ | ⟨_, _, rfl⟩ | hEmpty
      · cases hEq
      · have hCpAbi : AbiCallOk onExit (pl.symAddr "__syscall_cp") (openCtx pl)
            { stackNeed := 0
              pre := fun rb =>
                ⌜rb.x0 = SYS_OPENAT ∧ rb.x1.truncate 32 = AT_FDCWD_W32 ∧
                  rb.x3.truncate 32 = expectedFlags32 ∧ enoentPreProp⌝ ∗
                (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x2 dqPath (pathBytes ++ [0#8]))
              post := fun rb rb' =>
                ⌜rb'.x0 = -ENOENT⌝ ∗
                (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x2 dqPath (pathBytes ++ [0#8])) } := by
          refine AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
            (syscall_cp_generic_sym_ok
              (Q := fun rb r =>
                ⌜r = -ENOENT⌝ ∗
                (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x2 dqPath (pathBytes ++ [0#8])))
              hpl.2.1 fun pc rb rSvc hAl hx8 hx0 hx1 hx2 _ _ _ => ?_)
          refine Reaches.mono_pre
            (P' := ⌜rb.x0 = SYS_OPENAT ∧ rb.x1.truncate 32 = AT_FDCWD_W32 ∧
                rb.x3.truncate 32 = expectedFlags32 ∧ enoentPreProp⌝ ∗
              (codeAt pc (leBytes32 svc0InstrWord) ∗
                (regsOwn rSvc ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
                  ptsTo rSvc.x1 dqPath (pathBytes ++ [0#8]))))
            ?_ (Reaches.pure_left fun ⟨hnr, hdfd, hfl, hnul, hplen, hpath, hmiss, hres⟩ => ?_)
          · rw [hx1]; sep_perm
          · have hFlagsOk : checkOpenFlags (rSvc.x2.truncate 32) = none := by
              rw [hx2, hfl]; cases cloexec <;> decide
            have hNoCreat : rSvc.x2.truncate 32 &&& O_CREAT_W32 = 0#32 := by
              rw [hx2, hfl]; cases cloexec <;> decide
            have hFollow : (!(rSvc.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32 != 0#32)) = true := by
              rw [hx2, hfl]; cases cloexec <;> decide
            have hStep := Reaches.step_sys_openat_enoent (onExit := onExit) (pc := pc) (rb := rSvc)
              (dqFs := dqFs) (dqPath := dqPath) (tree := tree) (pathBytes := pathBytes)
              (rem := rem) hAl (by rw [hx8, hnr]) (by rw [hx0, hdfd])
              hFlagsOk hNoCreat hnul hplen hpath hmiss (by rw [hFollow]; exact hres)
            refine Reaches.conseq (Entails.refl _) (fun pc' => ?_) hStep
            refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ (-ENOENT)))
            rw [hx1]
            exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (by sep_perm))
        exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 0)
          (fun _ => by dsimp only [sccpEnoentV4, readCallConvArgs, cc7_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          (fun _ _ => by dsimp only [sccpEnoentV4, readCallConvArgs, readCallConvRets, cc7_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          hCpAbi
      · cases hEmpty
    · intro sig spec hSig hCall
      rcases hCall with ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩ | hEmpty
      · have hRetAbi : AbiCallOk onExit (pl.symAddr "__syscall_ret") (openCtx pl) syscallRetSpec :=
          AbiCallOk.mono_ctx
            (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
            (syscall_ret_sym_full_ok hpl.2.2.1 hpl.2.2.2.1 hpl.2.2.2.2.2.2)
        exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 32)
          (fun _ => by dsimp only [syscallRetFullV4Spec, syscallRetSpec, readCallConvArgs, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          (fun _ _ => by dsimp only [syscallRetFullV4Spec, syscallRetSpec, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          hRetAbi
      · cases hEq
      · cases hEmpty
    · intro spec hCall _ _ _ _
      rcases hCall with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | hEmpty
      · cases hEq
      · cases hEq
      · cases hEmpty
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre hLower (spec := v4Spec) ?_
  · rw [hpl.1]
    refine AbiCallOk.conseq (Nat.le_refl 112) ?_ ?_ hOk
    · intro rb
      dsimp only [V4CallSpec.toAbiSpecTpidrPre, v4Spec, readCallConvArgs, cc3_1, aapcs64CallConv,
        Arm64Loc.readMachineRegs, enoentPreProp]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
      refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun tp => ?_
      refine Entails.trans (Q := tpidrOwn .discarded tp ∗
        (ErrnoOwn ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x0 dqPath (pathBytes ++ [0#8])))
        (by sep_perm) ?_
      exact sepConj_mono (sepExists_intro _ tp) (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl)
    · intro rb rb'
      dsimp only [V4CallSpec.toAbiSpecTpidrPre, v4Spec, readCallConvArgs, readCallConvRets, cc3_1,
        aapcs64CallConv, Arm64Loc.readMachineRegs]
      exact Entails.rfl
  · intro tp args ab _
    dsimp only [v4Spec]; split
    · rename_i p fl mode
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hFl, hPreProp⟩ => ?_
      prog_alloca_split (ab 0) into [40, 8]
      prog_enter
      prog_steps
      prog_branch_false by rw [hFl]; cases cloexec <;> decide
      prog_steps
      prog_branch_true by rw [hFl]; cases cloexec <;> decide
      prog_steps
      let stackFrame : SepProp :=
        ErrnoOwn ∗ ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 mode)) ∗
          ⌜(ab 0).toNat + { size := 48 : AllocaSlot }.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 40 ∗ emp
      refine call_erased_ret64 (spec := sccpEnoentV4) (F := stackFrame)
        (argVals := [.int .w64 56#64, .int .w64 0xffffffffffffff9c#64, .int .w64 p,
          .int .w64 ((BitVec.zeroExtend 64 (BitVec.truncate 32 fl ||| 131072#32) <<< (32 : Nat)).sshiftRight 32),
          .int .w64 0#64, .int .w64 0#64, .int .w64 0#64])
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simp [envGetList, envGet]) ?_
        (fun rets hne => by
          dsimp only [sccpEnoentV4]; split
          · exact False.elim (hne _ rfl)
          · exact Entails.rfl) ?_
      · dsimp only [sccpEnoentV4, stackFrame]
        have hFlArg : (((BitVec.zeroExtend 64 (BitVec.truncate 32 fl ||| 131072#32) <<< (32 : Nat)).sshiftRight 32).truncate 32) = expectedFlags32 := by
          rw [hFl]; cases cloexec <;> decide
        exact Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hFlArg, hPreProp⟩ Entails.rfl))
      · intro rv
        dsimp only [sccpEnoentV4]
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hRv => ?_
        subst hRv
        prog_steps
        prog_branch_true by decide
        prog_steps
        refine call_erased_ret64 (spec := syscallRetFullV4Spec)
          (argVals := [.int .w64 (-2#64)])
          (F := (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
            ptsTo p dqPath (pathBytes ++ [0#8])) ∗
            ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 mode)) ∗
            ⌜(ab 0).toNat + { size := 48 : AllocaSlot }.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 40 ∗ emp)
          (Or.inl ⟨rfl, rfl, rfl⟩) (by simp [envGetList, envGet]; decide) ?_
          (fun rets hne => by
            dsimp only [syscallRetFullV4Spec]; split
            · exact False.elim (hne _ rfl)
            · exact Entails.rfl) ?_
        · dsimp only [syscallRetFullV4Spec, stackFrame]
          sep_perm
        · intro rv2
          dsimp only [syscallRetFullV4Spec]
          refine Entails.trans
            (Q := ⌜rv2 = if (-2#64 : BitVec 64) < syscallErrThreshold
                then (-2#64 : BitVec 64) else -1#64⌝ ∗
              (ErrnoOwn ∗ (stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
                ptsTo p dqPath (pathBytes ++ [0#8])) ∗
                ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 mode)) ∗
                ⌜(ab 0).toNat + { size := 48 : AllocaSlot }.size ≤ 2 ^ 64⌝ ∗
                ptsToUninit (ab 0) 40 ∗ emp))
            (by sep_perm) (pure_sepConj_elim_left fun hRv2 => ?_)
          have hNeg1 : rv2 = -1#64 := by rw [hRv2]; decide
          subst hNeg1
          prog_steps
          prog_reclaim
          exact pure_sepConj_intro_left rfl (by sep_perm)
    · exact pure_sepConj_elim_left False.elim

end -- public section

end VerifiedLibraries.MuslRust.Interactive
