/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
public import VerifiedLibraries.MuslRust.Proofs.Stdio.StdioHookAtoms
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Pure.Interactive
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Generated.StdioWriteDecomp
import VerifiedLibraries.MuslRust.Generated.StdoutWriteDecomp

/-!
# Musl `__stdio_write` & `__stdout_write` Hooks (`VerifiedLibraries.MuslRust.Proofs.Stdio.StdioHooksWrite`)

Placement-generic ProofLib V5 (`MidProg`) proofs for stock Rust 1.98.1 musl `FILE` write vtable
hooks (`stdioWriteCanonAtom`, `stdoutWriteCanonAtom`) and template-transported `*_codeAtom_sym_ok`
variants for arbitrary matching binary `CodeAtom`s:
- `__stdio_write`: `stdio_write_generic_*`, `stdio_write_stdout_channel_noSp_*`,
  `stdio_write_stdout_channel_*`, `stdio_write_stderr_channel_*`
- `__stdout_write`: `stdout_write_svb_*`, `stdout_write_generic_*`,
  `stdout_write_stdout_tty_channel_*`, `stdout_write_stdout_non_tty_channel_*`
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.StdioHooks

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4 VerifiedLibraries.MuslRust.Interactive

/-! ## 1. Public Contexts & Placement Predicates -/

public section

/-- Persistent code context for musl `__stdio_write` (`atom`) and `__syscall_ret`. -/
@[expose] def stdioWriteCtx (atom : CodeAtom) (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentStdioWriteCtx (atom : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (stdioWriteCtx atom pl) := by unfold stdioWriteCtx; infer_instance

/-- Placement hypotheses for musl `__stdio_write` (`atom`). -/
@[expose] def StdioWritePlacement (atom : CodeAtom) (pl : LinkPlacement) : Prop :=
  pl.symAddr "__stdio_write" = pl.atomAddr atom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧ pl.veneerAt atom.id 0xc0 = none

/-- Persistent code context for musl `__stdout_write` (`atom`) and `__stdio_write` (`writeAtom`). -/
@[expose] def stdoutWriteCtx (atom writeAtom : CodeAtom) (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded atom pl ∗ stdioWriteCtx writeAtom pl

instance instSepPersistentStdoutWriteCtx (atom writeAtom : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (stdoutWriteCtx atom writeAtom pl) := by unfold stdoutWriteCtx; infer_instance

/-- Placement hypotheses for musl `__stdout_write` (`atom`) calling `__stdio_write` (`writeAtom`). -/
@[expose] def StdoutWritePlacement (atom writeAtom : CodeAtom) (pl : LinkPlacement) : Prop :=
  pl.symAddr "__stdout_write" = pl.atomAddr atom.id ∧ StdioWritePlacement writeAtom pl ∧ pl.veneerAt atom.id 0x54 = none

theorem StdoutWritePlacement.stdioWritePlacement {atom writeAtom : CodeAtom} {pl : LinkPlacement}
    (h : StdoutWritePlacement atom writeAtom pl) : StdioWritePlacement writeAtom pl := h.2.1

/-- Generic single-`SYS_writev` `AbiSpec` for musl `__stdio_write`. -/
@[expose] def stdioWriteGenericSpec (dqBufMeta dqFd : Dfrac) (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64)
    (fdW32 : BitVec 32) (Φ : MachineRegs → Prop) (P Q : MachineRegs → SepProp) : AbiSpec where
  stackNeed := 128
  pre := fun rb => ⌜Φ rb ∧ ((wposOld - wbaseOld) + rb.x2) < syscallErrThreshold⌝ ∗
    (ptsToU64 (rb.x0 + 0x20#64) .full wendOld ∗ ptsToU64 (rb.x0 + 0x28#64) .full wposOld ∗
     ptsToU64 (rb.x0 + 0x38#64) .full wbaseOld ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
     ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ P rb)
  post := fun rb rb' => ⌜rb'.x0 = rb.x2⌝ ∗
    (ptsToU64 (rb.x0 + 0x20#64) .full (fBuf + fBufSize) ∗ ptsToU64 (rb.x0 + 0x28#64) .full fBuf ∗
     ptsToU64 (rb.x0 + 0x38#64) .full fBuf ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
     ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ Q rb)

/-- Stack-pointer-independent interactive channel `AbiSpec` for musl `__stdio_write`. -/
@[expose] def stdioWriteChannelNoSpSpec (fdW32 : BitVec 32) (fd64 : BitVec 64) (mask : BitVec 3)
    (tag : BitVec 8 → StdioChannelEvent) (dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac)
    (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64) (bufferedBs newBs : List (BitVec 8))
    (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (allBytes : Option (List (BitVec 8)) := none) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜(closed &&& mask) = 0#3 ∧ desc.kind = .stdio ∧ wposOld - wbaseOld = BitVec.ofNat 64 bufferedBs.length ∧
      rb.x2 = BitVec.ofNat 64 newBs.length ∧ bufferedBs.length + newBs.length ≤ MAX_RW_COUNT ∧
      wbaseOld.toNat + bufferedBs.length ≤ USER_VA_LIMIT ∧ rb.x1.toNat + newBs.length ≤ USER_VA_LIMIT⌝ ∗
    (ptsToU64 (rb.x0 + 0x20#64) .full wendOld ∗ ptsToU64 (rb.x0 + 0x28#64) .full wposOld ∗
     ptsToU64 (rb.x0 + 0x38#64) .full wbaseOld ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
     ptsToU32 (rb.x0 + 0x78#64) dqFdAtom fdW32 ∗ fdOwn fd64 dqFd desc ∗
     stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs ∗
     ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)
  post := fun rb rb' => ⌜rb'.x0 = rb.x2⌝ ∗
    (ptsToU64 (rb.x0 + 0x20#64) .full (fBuf + fBufSize) ∗ ptsToU64 (rb.x0 + 0x28#64) .full fBuf ∗
     ptsToU64 (rb.x0 + 0x38#64) .full fBuf ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
     ptsToU32 (rb.x0 + 0x78#64) dqFdAtom fdW32 ∗ fdOwn fd64 dqFd desc ∗
     stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
     channelTrace (evs ++ (bufferedBs ++ newBs).map tag) ∗ ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)

/-- Interactive channel `AbiSpec` for musl `__stdio_write` (preserving `rb.sp` conjuncts). -/
@[expose] def stdioWriteChannelSpec (fdW32 : BitVec 32) (fd64 : BitVec 64) (mask : BitVec 3)
    (tag : BitVec 8 → StdioChannelEvent) (dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac)
    (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64) (bufferedBs newBs : List (BitVec 8))
    (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (allBytes : Option (List (BitVec 8)) := none) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜(closed &&& mask) = 0#3 ∧ desc.kind = .stdio ∧ wposOld - wbaseOld = BitVec.ofNat 64 bufferedBs.length ∧
      rb.x2 = BitVec.ofNat 64 newBs.length ∧ bufferedBs.length + newBs.length ≤ MAX_RW_COUNT ∧
      wbaseOld.toNat + bufferedBs.length ≤ USER_VA_LIMIT ∧ rb.x1.toNat + newBs.length ≤ USER_VA_LIMIT ∧
      32 ≤ rb.sp.toNat ∧ rb.sp.toNat ≤ USER_VA_LIMIT⌝ ∗
    (ptsToU64 (rb.x0 + 0x20#64) .full wendOld ∗ ptsToU64 (rb.x0 + 0x28#64) .full wposOld ∗
     ptsToU64 (rb.x0 + 0x38#64) .full wbaseOld ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
     ptsToU32 (rb.x0 + 0x78#64) dqFdAtom fdW32 ∗ fdOwn fd64 dqFd desc ∗
     stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs ∗
     ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)
  post := (stdioWriteChannelNoSpSpec fdW32 fd64 mask tag dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
    wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes).post

/-- `F_SVB` (no-`ioctl`) `AbiSpec` for musl `__stdout_write`. -/
@[expose] def stdoutWriteSvbSpec (pl : LinkPlacement) (dqFlags : Dfrac) (flagsW32 : BitVec 32)
    (writeFnOld : BitVec 64) (writeStack : Nat) (Wpre : MachineRegs → SepProp)
    (Wpost : MachineRegs → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 32 + writeStack
  pre := fun rb => ptsToU32 rb.x0 dqFlags flagsW32 ∗ ptsToU64 (rb.x0 + 0x48#64) .full writeFnOld ∗ Wpre rb
  post := fun rb rb' => ptsToU32 rb.x0 dqFlags flagsW32 ∗ ptsToU64 (rb.x0 + 0x48#64) .full (pl.symAddr "__stdio_write") ∗ Wpost rb rb'.x0

/-- Generic `TIOCGWINSZ`-probing `AbiSpec` for musl `__stdout_write`. -/
@[expose] def stdoutWriteGenericSpec (pl : LinkPlacement) (dqFlags dqFd : Dfrac) (flagsW32 fdW32 lbfOld : BitVec 32)
    (writeFnOld ioctlRet : BitVec 64) (writeStack : Nat) (Pio : MachineRegs → SepProp)
    (Wpost : MachineRegs → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 32 + writeStack
  pre := fun rb => ptsToU32 rb.x0 dqFlags flagsW32 ∗ ptsToU64 (rb.x0 + 0x48#64) .full writeFnOld ∗
    ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsToU32 (rb.x0 + 0x90#64) .full lbfOld ∗ Pio rb
  post := fun rb rb' => ptsToU32 rb.x0 dqFlags flagsW32 ∗ ptsToU64 (rb.x0 + 0x48#64) .full (pl.symAddr "__stdio_write") ∗
    ptsToU32 (rb.x0 + 0x90#64) .full (if ioctlRet == 0#64 then lbfOld else 0xffffffff#32) ∗ Wpost rb rb'.x0

/-- Interactive stdout-channel `AbiSpec` for musl `__stdout_write` (both TTY and non-TTY). -/
@[expose] def stdoutWriteChannelSpec (pl : LinkPlacement) (dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac)
    (flagsW32 lbfOld lbfNew : BitVec 32) (writeFnOld wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64)
    (bufferedBs newBs : List (BitVec 8)) (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (evs : List StdioChannelEvent) (allBytes : Option (List (BitVec 8)) := none) : AbiSpec where
  stackNeed := 160
  pre := fun rb =>
    ⌜(closed &&& 2#3) = 0#3 ∧ desc.kind = .stdio ∧ desc.accMode.canRead = false ∧
      wposOld - wbaseOld = BitVec.ofNat 64 bufferedBs.length ∧ rb.x2 = BitVec.ofNat 64 newBs.length ∧
      bufferedBs.length + newBs.length ≤ MAX_RW_COUNT ∧ wbaseOld.toNat + bufferedBs.length ≤ USER_VA_LIMIT ∧
      rb.x1.toNat + newBs.length ≤ USER_VA_LIMIT ∧ 64 ≤ rb.sp.toNat ∧ rb.sp.toNat ≤ USER_VA_LIMIT⌝ ∗
    (ptsToU32 rb.x0 dqFlags flagsW32 ∗ ptsToU64 (rb.x0 + 0x48#64) .full writeFnOld ∗
     ptsToU32 (rb.x0 + 0x78#64) dqFdAtom 1#32 ∗ ptsToU32 (rb.x0 + 0x90#64) .full lbfOld ∗
     ptsToU64 (rb.x0 + 0x20#64) .full wendOld ∗ ptsToU64 (rb.x0 + 0x28#64) .full wposOld ∗
     ptsToU64 (rb.x0 + 0x38#64) .full wbaseOld ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
     fdOwn 1#64 dqFd desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
     channelTrace evs ∗ ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)
  post := fun rb rb' => ⌜rb'.x0 = rb.x2⌝ ∗
    (ptsToU32 rb.x0 dqFlags flagsW32 ∗ ptsToU64 (rb.x0 + 0x48#64) .full (pl.symAddr "__stdio_write") ∗
     ptsToU32 (rb.x0 + 0x78#64) dqFdAtom 1#32 ∗ ptsToU32 (rb.x0 + 0x90#64) .full lbfNew ∗
     ptsToU64 (rb.x0 + 0x20#64) .full (fBuf + fBufSize) ∗ ptsToU64 (rb.x0 + 0x28#64) .full fBuf ∗
     ptsToU64 (rb.x0 + 0x38#64) .full fBuf ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
     fdOwn 1#64 dqFd desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
     channelTrace (evs ++ (bufferedBs ++ newBs).map .stdoutByte) ∗ ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)

end -- public section

/-! ## 2. Private Shared Helpers -/

private theorem sepNoTpidr_ptsToU64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) : SepNoTpidr (ptsToU64 a dq v) := by
  unfold ptsToU64; infer_instance

private theorem sepNoTpidr_ptsToU32 (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) : SepNoTpidr (ptsToU32 a dq v) := by
  unfold ptsToU32; infer_instance

private def syscallRetOkV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 1
    (fun xs => match xs with | [r] => ⌜r < syscallErrThreshold⌝ | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [r], [rv] => ⌜rv = r⌝ | _, _ => ⌜False⌝)

private theorem ptsTo_iovec2_join (base a0 a1 b0 b1 : BitVec 64) :
    (ptsTo base .full (leBytes64 a0) ∗ ptsTo (base + 8#64) .full (leBytes64 a1) ∗
     ptsTo (base + 16#64) .full (leBytes64 b0) ∗ ptsTo (base + 24#64) .full (leBytes64 b1)) =
      ptsTo base .full ((leBytes64 a0 ++ leBytes64 a1) ++ (leBytes64 b0 ++ leBytes64 b1)) := by
  have h1 : (ptsTo base .full (leBytes64 a0) ∗ ptsTo (base + 8#64) .full (leBytes64 a1)) =
      ptsTo base .full (leBytes64 a0 ++ leBytes64 a1) := by
    simpa [leBytes64_len] using (@ptsTo_append base .full (leBytes64 a0) (leBytes64 a1) (by simp)).symm
  have h2 : (ptsTo (base + 16#64) .full (leBytes64 b0) ∗ ptsTo (base + 24#64) .full (leBytes64 b1)) =
      ptsTo (base + 16#64) .full (leBytes64 b0 ++ leBytes64 b1) := by
    have hA : base + 16#64 + 8#64 = base + 24#64 := by bv_omega
    simpa [leBytes64_len, hA] using (@ptsTo_append (base + 16#64) .full (leBytes64 b0) (leBytes64 b1) (by simp)).symm
  have h3 : (ptsTo base .full (leBytes64 a0 ++ leBytes64 a1) ∗
      ptsTo (base + 16#64) .full (leBytes64 b0 ++ leBytes64 b1)) =
      ptsTo base .full ((leBytes64 a0 ++ leBytes64 a1) ++ (leBytes64 b0 ++ leBytes64 b1)) := by
    simpa [leBytes64_len] using
      (@ptsTo_append base .full (leBytes64 a0 ++ leBytes64 a1) (leBytes64 b0 ++ leBytes64 b1) (by simp)).symm
  rw [← h3, ← h1, ← h2]; exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem iovec2_bytes_len (a0 a1 b0 b1 : BitVec 64) :
    ((leBytes64 a0 ++ leBytes64 a1) ++ (leBytes64 b0 ++ leBytes64 b1)).length = 32 := by simp

private theorem iovec2_bytes_ne_nil (a0 a1 b0 b1 : BitVec 64) :
    ((leBytes64 a0 ++ leBytes64 a1) ++ (leBytes64 b0 ++ leBytes64 b1)) ≠ [] := by
  intro h; have hlen := iovec2_bytes_len a0 a1 b0 b1; rw [h] at hlen; simp at hlen

private theorem bit6_test_eq (flagsW32 : BitVec 32) :
    (BitVec.zeroExtend 64 flagsW32 &&& 64#64 != 0#64) = flagsW32.getLsbD 6 := by bv_solve

/-! ## 3. Private V5 `MidProg` Core Proofs for `__stdio_write` -/

private theorem stdioWrite_ab0_ne_zero {ab : AllocaId → BitVec 64}
    (h : MuslFrameChunksAbLayout 96 128 stdioWrite_hints.chunks ab) : ab 0 ≠ 0#64 :=
  h.alloca_ne_zero 0 (by decide) (by decide)

private theorem stdio_write_generic_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {dqBufMeta dqFd : Dfrac}
    {wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64} {fdW32 : BitVec 32}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hCode : ctx ⊢ CodeAtomLoaded stdioWriteCanonAtom pl)
    (hVen : pl.veneerAt stdioWriteCanonAtom.id 0xc0 = none)
    (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb → rSvc.x8 = SYS_WRITEV → rSvc.x0 = fdW32.signExtend 64 →
      rSvc.x1 ≠ 0#64 → rSvc.x1.toNat + 32 ≤ USER_VA_LIMIT → rSvc.x2 = 2#64 →
      let totalLen := (wposOld - wbaseOld) + rb.x2
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗
          ptsTo rSvc.x1 .full ((leBytes64 wbaseOld ++ leBytes64 (wposOld - wbaseOld)) ++
            (leBytes64 rb.x1 ++ leBytes64 rb.x2)) ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := totalLen } ∗
          ptsTo rSvc.x1 .full ((leBytes64 wbaseOld ++ leBytes64 (wposOld - wbaseOld)) ++
            (leBytes64 rb.x1 ++ leBytes64 rb.x2)) ∗ Q rb))) :
    AbiCallOk onExit (pl.atomAddr stdioWriteCanonAtom.id) ctx
      (stdioWriteGenericSpec dqBufMeta dqFd wendOld wposOld wbaseOld fBuf fBufSize fdW32 Φ P Q) := by
  have hVenLoaded : ctx ⊢ AtomVeneersLoaded stdioWriteCanonAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    cases hr with | head => exact hVen | tail _ h => cases h
  rw [AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  let iovBs := (leBytes64 wbaseOld ++ leBytes64 (wposOld - wbaseOld)) ++ (leBytes64 rb0.x1 ++ leBytes64 rb0.x2)
  let totalLen := (wposOld - wbaseOld) + rb0.x2
  let svcV4 : V4CallSpec SepProp := mkV4GprSpec 9 4 1
    (fun xs => match xs with
      | [nr, a0, a1, a2] => ⌜Φ rb0 ∧ nr = SYS_WRITEV ∧ a0 = fdW32.signExtend 64 ∧ a1 ≠ 0#64 ∧ a2 = 2#64⌝ ∗
          ptsTo a1 .full iovBs ∗ P rb0
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [_, _, a1, _], [rv] => ⌜rv = totalLen⌝ ∗ ptsTo a1 .full iovBs ∗ Q rb0 | _, _ => ⌜False⌝)
  let fnPreFn : List (BitVec 64) → SepProp
    | [x0, x1, x2] => ⌜x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2 ∧ Φ rb0 ∧ totalLen < syscallErrThreshold⌝ ∗
        ptsToU64 (rb0.x0 + 0x20#64) .full wendOld ∗ ptsToU64 (rb0.x0 + 0x28#64) .full wposOld ∗
        ptsToU64 (rb0.x0 + 0x38#64) .full wbaseOld ∗
        ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
        ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ P rb0
    | _ => ⌜False⌝
  let fnPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0] => ⌜r0 = rb0.x2⌝ ∗
        ptsToU64 (rb0.x0 + 0x20#64) .full (fBuf + fBufSize) ∗ ptsToU64 (rb0.x0 + 0x28#64) .full fBuf ∗
        ptsToU64 (rb0.x0 + 0x38#64) .full fBuf ∗
        ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
        ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ Q rb0
    | _, _ => ⌜False⌝
  haveI : ∀ xs, SepNoTpidr (fnPreFn xs) := fun xs => by
    haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x20#64) .full wendOld
    haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x28#64) .full wposOld
    haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x38#64) .full wbaseOld
    haveI := sepNoTpidr_ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32
    dsimp only [fnPreFn]; rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> infer_instance
  haveI : ∀ xs rs, SepNoTpidr (fnPostFn xs rs) := fun _ rs => by
    haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x20#64) .full (fBuf + fBufSize)
    haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x28#64) .full fBuf
    haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x38#64) .full fBuf
    haveI := sepNoTpidr_ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32
    dsimp only [fnPostFn]; rcases rs with _ | ⟨_, _ | _⟩ <;> infer_instance
  let fnV4 : V4CallSpec SepProp := mkV4GprSpec 7 3 1 fnPreFn fnPostFn
  let envCtx : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 3 syscallRetOkV4Spec).withCall 1 9 svcV4
  have hL1 := muslAtomBridge_abiLowerSoundTermTpidrWith onExit stdioWriteCanonAtom pl ctx
    muslCcTable cc3_1 stdioWrite_hints stdioWrite_l1 envCtx 32 (fun _ => 32)
    rfl (fun _ h => h) hCode hVenLoaded stdioWrite_cert1
    (by intro d hd; simp only [stdioWrite_hints, List.mem_singleton] at hd; subst hd; exact Nat.le_refl 32)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [stdioWrite_hints, List.mem_singleton] at hMem; subst hMem
      have hCcEq : calleeCc = cc1_1 := by
        have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl; rw [hLk] at hCc; exact Option.some.inj hCc.symm
      subst hCcEq
      rcases hCall with ⟨hSym, _, _⟩ | ⟨_, _, rfl⟩ | hOld
      · cases hSym
      · exact ⟨by simp [LinkPlacement.isUndefWeakTarget], by
          simpa [LinkPlacement.resolveTarget] using abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 32)
            (fun _ => by dsimp only [syscallRetOkV4Spec, mkV4GprSpec, matchGprList, syscallRetOkSpec, readCallConvArgs, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
            (fun _ _ => by dsimp only [syscallRetOkV4Spec, mkV4GprSpec, matchGprList, syscallRetOkSpec, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
            hSyscallRet⟩
      · cases hOld)
    (hStackBound := by decide)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rSvc tp0 hAl
      simp only [stdioWrite_hints, List.mem_singleton] at hMem; subst hMem
      rcases hCall with ⟨_, _, rfl⟩ | ⟨hSym, _, _⟩ | hOld
      · dsimp only [svcV4, mkV4GprSpec, matchGprList, List.map, Arm64Loc.readMachineRegs]
        refine Reaches.mono_pre (P' := ⌜Φ rb0 ∧ rSvc.x8 = SYS_WRITEV ∧ rSvc.x0 = fdW32.signExtend 64 ∧ rSvc.x1 ≠ 0#64 ∧ rSvc.x2 = 2#64⌝ ∗
          (ptsTo rSvc.x1 .full iovBs ∗ (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rSvc ∗ P rb0 ∗ ctx ∗ tpidrOwn .discarded tp0)))
          (by sep_perm) (Reaches.pure_left fun ⟨hPhi, hNr, hA0, hNe, hA2⟩ => ?_)
        refine Reaches_ptsTo_va_bound (iovec2_bytes_ne_nil wbaseOld (wposOld - wbaseOld) rb0.x1 rb0.x2) fun hVa => ?_
        rw [iovec2_bytes_len] at hVa
        refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
          (Reaches.frame (R := ctx ∗ tpidrOwn .discarded tp0) (hsvc pc0 rb0 rSvc hAl hPhi hNr hA0 hNe hVa hA2))
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        refine Entails.trans (by sep_perm) (sepConj_mono_right (tpidrOwn .discarded tp0) (Entails.trans ?_ (sepExists_intro _ totalLen)))
        exact Entails.trans (by sep_perm) (sepConj_mono_right (regsOwn { rSvc with x0 := totalLen })
          (pure_sepConj_intro_left rfl (Entails.trans (by sep_perm) (sepConj_elim_left _ ctx))))
      · cases hSym
      · cases hOld)
    (hSvcExiting := by intro desc _ hMem hEx; simp only [stdioWrite_hints, List.mem_singleton] at hMem; subst hMem; simp at hEx)
  have hLower := Arm64AbiLowerSoundTermTpidrWith.of_refines (hAlloc := by decide) (hCtx := Entails.rfl)
    (hRef := L2.checkRaise_sound_term arm64V4Arch .erased ctx ‹SepPersistent ctx›
      stdioWrite_l1 stdioWrite_l2 L2.L2Hints.default (by intro _ _ h; cases h) (by intro _ _ h; cases h) stdioWrite_cert2)
    (hLower := hL1)
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith hLower (spec := fnV4) fun tp args ab hAlloca => by
    refine matchGprList_sep_elim3
      (Q := fun a => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stdioWrite_l2 ab
        (fun rets => |==> (allocaRes stdioWrite_l2.allocas ab ∗ fnV4.post a rets))
        (fun rets => |==> (allocaRes stdioWrite_l2.allocas ab ∗ fnV4.post a rets))
        (fun out _ => onExit out) a) fun x0 x1 x2 => ?_
    dsimp only [fnPreFn]; rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hPhi, hTot⟩ => ?_; subst hx0; subst hx1; subst hx2
    have hAbNe : ab 0 ≠ 0#64 := stdioWrite_ab0_ne_zero hAlloca
    let fileFrame := ptsToU64 (rb0.x0 + 0x20#64) .full wendOld ∗ ptsToU64 (rb0.x0 + 0x28#64) .full wposOld ∗
      ptsToU64 (rb0.x0 + 0x38#64) .full wbaseOld ∗
      ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
      ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝
    prog_enter; prog_alloca_split (ab 0) into [8, 8, 8, 8]; prog_steps
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (argBvs := [SYS_WRITEV, fdW32.signExtend 64, ab 0, 2#64])
      (hArgs := by simp [envGetList, envGet, SYS_WRITEV]) (hLen := rfl) (F := fileFrame) ?_ ?_
    · dsimp only [Val.encodeLE, Val.as64, fileFrame]
      have hJoin := ptsTo_iovec2_join (ab 0) wbaseOld (wposOld - wbaseOld) rb0.x1 rb0.x2
      refine Entails.trans (Q := (⌜Φ rb0 ∧ SYS_WRITEV = SYS_WRITEV ∧ fdW32.signExtend 64 = fdW32.signExtend 64 ∧
          ab 0 ≠ 0#64 ∧ 2#64 = 2#64⌝ ∗ ((ptsTo (ab 0) .full (leBytes64 wbaseOld) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 (wposOld - wbaseOld)) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 rb0.x1) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 rb0.x2)) ∗ P rb0)) ∗ fileFrame)
        (Entails.trans (Q := ⌜Φ rb0 ∧ SYS_WRITEV = SYS_WRITEV ∧ fdW32.signExtend 64 = fdW32.signExtend 64 ∧
            ab 0 ≠ 0#64 ∧ 2#64 = 2#64⌝ ∗ _)
          (pure_sepConj_intro_left ⟨hPhi, rfl, rfl, hAbNe, rfl⟩ Entails.rfl) (by dsimp only [fileFrame]; sep_perm)) ?_
      rw [hJoin]; exact Entails.rfl
    · intro rv1; dsimp only []; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hRv1 => ?_; subst hRv1
      refine wpOps_call_mkV4GprSpec_ret64_erased
        (hCall := Or.inr (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
        (argBvs := [totalLen]) (hArgs := by simp [envGetList, envGet]) (hLen := rfl)
        (F := ptsTo (ab 0) .full iovBs ∗ Q rb0 ∗ fileFrame)
        (pure_sepConj_intro_left hTot (by sep_perm)) ?_
      intro rv2; dsimp only [fileFrame]
      refine pure_sepConj_elim_left fun hRv2 => ?_; subst hRv2
      have hBufSplit : ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) =
          (ptsToU64 (rb0.x0 + 0x58#64) dqBufMeta fBuf ∗ ptsToU64 (rb0.x0 + 0x60#64) dqBufMeta fBufSize) := by
        have hA : rb0.x0 + 0x58#64 + 8#64 = rb0.x0 + 0x60#64 := by bv_omega
        simpa [ptsToU64, leBytes64_len, hA] using @ptsTo_append (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf) (leBytes64 fBufSize) (by simp)
      rw [hBufSplit]; prog_steps
      prog_branch_true by exact beq_self_eq_true _
      prog_steps
      dsimp only [allocaRes, allocaResAux, stdioWrite_l2, fnV4, mkV4GprSpec, matchGprList, fnPostFn, Val.encodeLE, Val.as64]
      rw [← hBufSplit]
      have hUninit : ptsTo (ab 0) .full iovBs ⊢ |==> ptsToUninit (ab 0) 32 :=
        stackFrame_ptsTo_to_uninit_len (iovec2_bytes_len wbaseOld (wposOld - wbaseOld) rb0.x1 rb0.x2)
      refine Entails.trans
        (Q := ptsTo (ab 0) .full iovBs ∗ ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ emp) ∗
          (⌜rb0.x2 = rb0.x2⌝ ∗ ptsToU64 (rb0.x0 + 0x20#64) .full (fBuf + fBufSize) ∗
            ptsToU64 (rb0.x0 + 0x28#64) .full fBuf ∗ ptsToU64 (rb0.x0 + 0x38#64) .full fBuf ∗
            ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
            ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ Q rb0)))
        (Entails.trans (by sep_perm)
          (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left rfl (by unfold ptsToU64; sep_perm)))))
        (Entails.trans (sepConj_mono_left _ hUninit) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
  rw [AbiCallOk.def_iff] at hOk
  refine Reaches.conseq ?_ (fun pc' => ?_) (hOk rb0 cap hsp hcap)
  · dsimp only [V4CallSpec.toAbiSpec, fnV4, mkV4GprSpec, matchGprList, fnPreFn, readCallConvArgs,
      cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs, stdioWriteGenericSpec]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun ⟨hPhi, hTot⟩ => pure_sepConj_intro_left ⟨rfl, rfl, rfl, hPhi, hTot⟩ Entails.rfl)))
  · dsimp only [V4CallSpec.toAbiSpec, fnV4, mkV4GprSpec, matchGprList, fnPostFn, readCallConvArgs,
      readCallConvRets, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs, stdioWriteGenericSpec]
    exact Entails.rfl

private theorem matchesCodeAtomTemplate_self (canon : CodeAtom)
    (hRel : canon.relocs.all (fun r => match r.target with | .sym _ _ => true | .atom _ _ => false) = true := by decide) :
    Extra.matchesCodeAtomTemplate (fun _ => canon.id) canon canon = true := by
  unfold Extra.matchesCodeAtomTemplate
  have hMap : ∀ rels : List RelocSite,
      rels.all (fun r => match r.target with | .sym _ _ => true | .atom _ _ => false) = true →
      rels.map (Extra.remapReloc (fun _ => canon.id)) = rels := by
    intro rels hr; induction rels with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hr; simp only [List.map_cons, ih hr.2]
      cases ht : r.target with
      | sym _ _ => cases r; simp_all [Extra.remapReloc, Extra.remapTargetRef]
      | atom _ _ => simp [ht] at hr
  have hInj : Extra.remapRelocTargetsInjective (fun _ => canon.id) canon.relocs = true := by
    unfold Extra.remapRelocTargetsInjective; rw [List.all_eq_true]; intro r1 h1
    rw [List.all_eq_true]; intro r2 h2
    have h1' := List.all_eq_true.mp hRel r1 h1; have h2' := List.all_eq_true.mp hRel r2 h2
    cases ht1 : r1.target <;> cases ht2 : r2.target <;> simp_all [Extra.remapTargetRef]
  simp [hMap canon.relocs hRel, hInj]

private theorem matches_stdioWriteCanon :
    Extra.matchesCodeAtomTemplate (fun _ => stdioWriteCanonAtom.id) stdioWriteCanonAtom stdioWriteCanonAtom = true :=
  matchesCodeAtomTemplate_self stdioWriteCanonAtom

private theorem matches_stdoutWriteCanon :
    Extra.matchesCodeAtomTemplate (fun _ => stdoutWriteCanonAtom.id) stdoutWriteCanonAtom stdoutWriteCanonAtom = true :=
  matchesCodeAtomTemplate_self stdoutWriteCanonAtom

/-! ## 4. Public `__stdio_write` Theorems (Canonical & Template-Transported) -/

public section

/-- Template-transported ProofLib V5 (`MidProg`) generic `__stdio_write` combinator. -/
theorem stdio_write_generic_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqBufMeta dqFd : Dfrac}
    {wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64} {fdW32 : BitVec 32}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)] (atom : CodeAtom)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioWriteCanonAtom atom = true := by decide)
    (hpl : StdioWritePlacement atom pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb → rSvc.x8 = SYS_WRITEV → rSvc.x0 = fdW32.signExtend 64 →
      rSvc.x1 ≠ 0#64 → rSvc.x1.toNat + 32 ≤ USER_VA_LIMIT → rSvc.x2 = 2#64 →
      let totalLen := (wposOld - wbaseOld) + rb.x2
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗
          ptsTo rSvc.x1 .full ((leBytes64 wbaseOld ++ leBytes64 (wposOld - wbaseOld)) ++
            (leBytes64 rb.x1 ++ leBytes64 rb.x2)) ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := totalLen } ∗
          ptsTo rSvc.x1 .full ((leBytes64 wbaseOld ++ leBytes64 (wposOld - wbaseOld)) ++
            (leBytes64 rb.x1 ++ leBytes64 rb.x2)) ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx atom pl)
      (stdioWriteGenericSpec dqBufMeta dqFd wendOld wposOld wbaseOld fBuf fBufSize fdW32 Φ P Q) := by
  rcases hpl with ⟨hsym, hsymRet, hven⟩; rw [hsym]
  have hOk := stdio_write_generic_canon_ok (onExit := onExit)
    (pl := Extra.remapAtomPlacement (fun _ => atom.id) pl) (ctx := stdioWriteCtx atom pl)
    (dqBufMeta := dqBufMeta) (dqFd := dqFd) (wendOld := wendOld) (wposOld := wposOld)
    (wbaseOld := wbaseOld) (fBuf := fBuf) (fBufSize := fBufSize) (fdW32 := fdW32) (Φ := Φ) (P := P) (Q := Q)
    (Entails.trans (sepConj_elim_left _ _) (Extra.codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (by rw [Extra.remapAtomPlacement_veneerAt hMatch]; exact hven)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (syscall_ret_sym_fast_ok hsymRet)) hsvc
  rwa [Extra.remapAtomPlacement_atomAddr hMatch] at hOk

/-- Canonical ProofLib V5 (`MidProg`) generic `__stdio_write` combinator on `stdioWriteCanonAtom`. -/
theorem stdio_write_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqBufMeta dqFd : Dfrac}
    {wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64} {fdW32 : BitVec 32}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : StdioWritePlacement stdioWriteCanonAtom pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb → rSvc.x8 = SYS_WRITEV → rSvc.x0 = fdW32.signExtend 64 →
      rSvc.x1 ≠ 0#64 → rSvc.x1.toNat + 32 ≤ USER_VA_LIMIT → rSvc.x2 = 2#64 →
      let totalLen := (wposOld - wbaseOld) + rb.x2
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗
          ptsTo rSvc.x1 .full ((leBytes64 wbaseOld ++ leBytes64 (wposOld - wbaseOld)) ++
            (leBytes64 rb.x1 ++ leBytes64 rb.x2)) ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := totalLen } ∗
          ptsTo rSvc.x1 .full ((leBytes64 wbaseOld ++ leBytes64 (wposOld - wbaseOld)) ++
            (leBytes64 rb.x1 ++ leBytes64 rb.x2)) ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx stdioWriteCanonAtom pl)
      (stdioWriteGenericSpec dqBufMeta dqFd wendOld wposOld wbaseOld fBuf fBufSize fdW32 Φ P Q) :=
  stdio_write_generic_codeAtom_sym_ok stdioWriteCanonAtom matches_stdioWriteCanon hpl hsvc

end -- public section

private theorem stdio_write_channel_core_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fdW32 : BitVec 32) (fd64 : BitVec 64) (mask : BitVec 3) (tag : BitVec 8 → StdioChannelEvent)
    (dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64)
    (bufferedBs newBs : List (BitVec 8)) (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (atom : CodeAtom) (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioWriteCanonAtom atom = true)
    (hpl : StdioWritePlacement atom pl) (allBytes : Option (List (BitVec 8)))
    (hStepFn : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → rSvc.x8 = SYS_WRITEV → rSvc.x0 = fdW32.signExtend 64 →
      (closed &&& mask) = 0#3 → desc.kind = .stdio → rSvc.x2 = 2#64 → rSvc.x1.toNat + 32 ≤ USER_VA_LIMIT →
      bufferedBs.length + newBs.length ≤ MAX_RW_COUNT →
      IovecReadable (ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs) [(wbaseOld, bufferedBs), (rb.x1, newBs)] →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ fdOwn fd64 dqFd desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs ∗
          ptsTo rSvc.x1 .full (encodeIovecs [(wbaseOld, bufferedBs), (rb.x1, newBs)]) ∗
          (ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          (regsOwn { rSvc with x0 := BitVec.ofNat 64 (concatIovecBytes [(wbaseOld, bufferedBs), (rb.x1, newBs)]).length } ∗
          fdOwn fd64 dqFd desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ (concatIovecBytes [(wbaseOld, bufferedBs), (rb.x1, newBs)]).map tag) ∗
          ptsTo rSvc.x1 .full (encodeIovecs [(wbaseOld, bufferedBs), (rb.x1, newBs)]) ∗
          (ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)))) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx atom pl)
      (stdioWriteChannelNoSpSpec fdW32 fd64 mask tag dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
        wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) := by
  let Φ : MachineRegs → Prop := fun rb =>
    (closed &&& mask) = 0#3 ∧ desc.kind = .stdio ∧ wposOld - wbaseOld = BitVec.ofNat 64 bufferedBs.length ∧
    rb.x2 = BitVec.ofNat 64 newBs.length ∧ bufferedBs.length + newBs.length ≤ MAX_RW_COUNT ∧
    wbaseOld.toNat + bufferedBs.length ≤ USER_VA_LIMIT ∧ rb.x1.toNat + newBs.length ≤ USER_VA_LIMIT
  have h := stdio_write_generic_codeAtom_sym_ok (onExit := onExit) (pl := pl) (dqBufMeta := dqBufMeta) (dqFd := dqFdAtom)
    (wendOld := wendOld) (wposOld := wposOld) (wbaseOld := wbaseOld) (fBuf := fBuf) (fBufSize := fBufSize)
    (fdW32 := fdW32) (Φ := Φ)
    (P := fun rb => fdOwn fd64 dqFd desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
      channelTrace evs ∗ ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)
    (Q := fun rb => fdOwn fd64 dqFd desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
      channelTrace (evs ++ (bufferedBs ++ newBs).map tag) ∗ ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)
    atom hMatch hpl fun pc rb rSvc hAl hPhi hNr hA0 _ hVa hA2 => by
      rcases hPhi with ⟨hOpen, hKind, hLen0, hLen1, hMax, hVa0, hVa1⟩
      have hBufs := IovecReadable.cons wbaseOld dqBuf0 bufferedBs hVa0 (IovecReadable.single rb.x1 dqBuf1 newBs hVa1)
      have hEnc : encodeIovecs [(wbaseOld, bufferedBs), (rb.x1, newBs)] =
          (leBytes64 wbaseOld ++ leBytes64 (wposOld - wbaseOld)) ++ (leBytes64 rb.x1 ++ leBytes64 rb.x2) := by
        simp [encodeIovecs, hLen0, hLen1, List.append_assoc]
      have hCat : concatIovecBytes [(wbaseOld, bufferedBs), (rb.x1, newBs)] = bufferedBs ++ newBs := by simp [concatIovecBytes]
      have hTotEq : BitVec.ofNat 64 (bufferedBs ++ newBs).length = (wposOld - wbaseOld) + rb.x2 := by
        rw [List.length_append, hLen0, hLen1, BitVec.ofNat_add]
      have hStep := hStepFn pc rb rSvc hAl hNr hA0 hOpen hKind hA2 hVa hMax hBufs
      rw [hEnc, hCat, hTotEq] at hStep
      exact Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hStep
  rw [AbiCallOk.def_iff] at h ⊢; intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => by dsimp only [stdioWriteGenericSpec, stdioWriteChannelNoSpSpec]; sep_perm) (h rb cap hsp hcap)
  dsimp only [stdioWriteGenericSpec, stdioWriteChannelNoSpSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_elim_left fun hPhi => ?_)))
  have hTotLt : (wposOld - wbaseOld) + rb.x2 < syscallErrThreshold := by
    rcases hPhi with ⟨_, _, hLen0, hLen1, hMax, _, _⟩
    rw [hLen0, hLen1, ← BitVec.ofNat_add]; exact ofNat_lt_syscallErrThreshold_nat (by change _ ≤ 0x7ffff000; exact hMax)
  exact pure_sepConj_intro_left ⟨hPhi, hTotLt⟩ (by sep_perm)

private theorem stdio_write_channel_add_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {atom : CodeAtom}
    {fdW32 : BitVec 32} {fd64 : BitVec 64} {mask : BitVec 3} {tag : BitVec 8 → StdioChannelEvent}
    {dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac} {wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64}
    {bufferedBs newBs : List (BitVec 8)} {desc : FdEntry} {pos : Nat} {avail : List (BitVec 8)}
    {queue : List (List (BitVec 8))} {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {evs : List StdioChannelEvent} {allBytes : Option (List (BitVec 8))}
    (h : AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx atom pl)
      (stdioWriteChannelNoSpSpec fdW32 fd64 mask tag dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
        wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes)) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx atom pl)
      (stdioWriteChannelSpec fdW32 fd64 mask tag dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
        wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) := by
  rw [AbiCallOk.def_iff] at h ⊢; intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (h rb cap hsp hcap)
  dsimp only [stdioWriteChannelSpec, stdioWriteChannelNoSpSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl)))

public section

/-- Stack-pointer-independent variant of `stdio_write_stdout_channel_codeAtom_sym_ok`. -/
theorem stdio_write_stdout_channel_noSp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64)
    (bufferedBs newBs : List (BitVec 8)) (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (atom : CodeAtom)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioWriteCanonAtom atom = true := by decide)
    (hpl : StdioWritePlacement atom pl) (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx atom pl)
      (stdioWriteChannelNoSpSpec 1#32 1#64 2#3 .stdoutByte dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
        wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) :=
  stdio_write_channel_core_codeAtom_sym_ok 1#32 1#64 2#3 .stdoutByte dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
    wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs
    atom hMatch hpl allBytes fun pc rb rSvc hAl hNr hA0 hOpen hKind hA2 hVa hMax hBufs =>
      Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
        (Reaches.step_sys_writev_stdout_channel (onExit := onExit) (pc := pc) (rb := rSvc)
          (dqFd := dqFd) (dqIov := .full) (desc := desc) (pos := pos) (avail := avail)
          (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed)
          (evs := evs) (allBytes := allBytes) (segs := [(wbaseOld, bufferedBs), (rb.x1, newBs)])
          (Pbufs := ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)
          hAl hNr (by rw [hA0]; decide) hOpen (by rw [hA2]; simp) (by simp [UIO_MAXIOV])
          (fun _ => by simpa [encodeIovecs] using hVa) (by simpa [concatIovecBytes] using hMax)
          hBufs (Or.inl (by rw [hKind]; decide)))

/-- Canonical stack-pointer-independent stdout-channel `__stdio_write` theorem. -/
theorem stdio_write_stdout_channel_noSp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64)
    (bufferedBs newBs : List (BitVec 8)) (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : StdioWritePlacement stdioWriteCanonAtom pl) (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx stdioWriteCanonAtom pl)
      (stdioWriteChannelNoSpSpec 1#32 1#64 2#3 .stdoutByte dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
        wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) :=
  stdio_write_stdout_channel_noSp_codeAtom_sym_ok dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
    wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr
    closed evs stdioWriteCanonAtom matches_stdioWriteCanon hpl allBytes

/-- Template-transported ProofLib V5 (`MidProg`) stdout-channel `__stdio_write` theorem. -/
theorem stdio_write_stdout_channel_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64)
    (bufferedBs newBs : List (BitVec 8)) (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (atom : CodeAtom)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioWriteCanonAtom atom = true := by decide)
    (hpl : StdioWritePlacement atom pl) (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx atom pl)
      (stdioWriteChannelSpec 1#32 1#64 2#3 .stdoutByte dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
        wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) :=
  stdio_write_channel_add_sp (stdio_write_stdout_channel_noSp_codeAtom_sym_ok dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
    wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs atom hMatch hpl allBytes)

/-- Canonical ProofLib V5 (`MidProg`) stdout-channel `__stdio_write` theorem on `stdioWriteCanonAtom`. -/
theorem stdio_write_stdout_channel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64)
    (bufferedBs newBs : List (BitVec 8)) (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : StdioWritePlacement stdioWriteCanonAtom pl) (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx stdioWriteCanonAtom pl)
      (stdioWriteChannelSpec 1#32 1#64 2#3 .stdoutByte dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
        wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) :=
  stdio_write_stdout_channel_codeAtom_sym_ok dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
    wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr
    closed evs stdioWriteCanonAtom matches_stdioWriteCanon hpl allBytes

/-- Template-transported ProofLib V5 (`MidProg`) stderr-channel `__stdio_write` theorem. -/
theorem stdio_write_stderr_channel_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64)
    (bufferedBs newBs : List (BitVec 8)) (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (atom : CodeAtom)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioWriteCanonAtom atom = true := by decide)
    (hpl : StdioWritePlacement atom pl) (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx atom pl)
      (stdioWriteChannelSpec 2#32 2#64 4#3 .stderrByte dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
        wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) :=
  stdio_write_channel_add_sp
    (stdio_write_channel_core_codeAtom_sym_ok 2#32 2#64 4#3 .stderrByte dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
      wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs
      atom hMatch hpl allBytes fun pc rb rSvc hAl hNr hA0 hOpen hKind hA2 hVa hMax hBufs =>
        Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
          (Reaches.step_sys_writev_stderr_channel (onExit := onExit) (pc := pc) (rb := rSvc)
            (dqFd := dqFd) (dqIov := .full) (desc := desc) (pos := pos) (avail := avail)
            (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed)
            (evs := evs) (allBytes := allBytes) (segs := [(wbaseOld, bufferedBs), (rb.x1, newBs)])
            (Pbufs := ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs)
            hAl hNr (by rw [hA0]; decide) hOpen (by rw [hA2]; simp) (by simp [UIO_MAXIOV])
            (fun _ => by simpa [encodeIovecs] using hVa) (by simpa [concatIovecBytes] using hMax)
            hBufs (Or.inl (by rw [hKind]; decide))))

/-- Canonical ProofLib V5 (`MidProg`) stderr-channel `__stdio_write` theorem on `stdioWriteCanonAtom`. -/
theorem stdio_write_stderr_channel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64)
    (bufferedBs newBs : List (BitVec 8)) (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : StdioWritePlacement stdioWriteCanonAtom pl) (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx stdioWriteCanonAtom pl)
      (stdioWriteChannelSpec 2#32 2#64 4#3 .stderrByte dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
        wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) :=
  stdio_write_stderr_channel_codeAtom_sym_ok dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1
    wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr
    closed evs stdioWriteCanonAtom matches_stdioWriteCanon hpl allBytes

end -- public section

/-! ## 5. Private V5 `MidProg` Core Proofs for `__stdout_write` -/

private theorem stdoutWrite_ab0_ne_zero {ab : AllocaId → BitVec 64}
    (h : MuslFrameChunksAbLayout 32 32 stdoutWrite_hints.chunks ab) :
    ab 0 ≠ 0#64 :=
  h.alloca_ne_zero 0 (by decide) (by decide)

private theorem stdoutWrite_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hVen : pl.veneerAt stdoutWriteCanonAtom.id 0x54 = none) :
    ctx ⊢ AtomVeneersLoaded stdoutWriteCanonAtom pl := by
  refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hKind => ?_)
  cases hr with
  | head => cases hKind <;> simp_all
  | tail _ hr =>
    cases hr with
    | head => cases hKind <;> simp_all
    | tail _ hr =>
      cases hr with
      | head => exact hVen
      | tail _ h => cases h

private theorem stdoutWrite_fixed_run {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {writeSpec : AbiSpec} (rb0 : MachineRegs) (preBody : SepProp) (postBody : BitVec 64 → SepProp)
    [SepNoTpidr preBody] [∀ r0, SepNoTpidr (postBody r0)] (writePre : SepProp) (writePost : BitVec 64 → SepProp)
    (envCtx : Arm64EnvCtx) (hCode : ctx ⊢ CodeAtomLoaded stdoutWriteCanonAtom pl)
    (hVen : pl.veneerAt stdoutWriteCanonAtom.id 0x54 = none) (hSym1 : arm64V4Arch.symAddr envCtx 1 = pl.symAddr "__stdio_write")
    (hCall0 : ∀ spec, envCtx.calls 0 7 spec →
      spec = mkV4GprSpec 7 3 1
        (fun xs => match xs with | [x0, x1, x2] => ⌜x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2⌝ ∗ writePre | _ => ⌜False⌝)
        (fun _ rs => match rs with | [r0] => writePost r0 | _ => ⌜False⌝))
    (hwrite : AbiCallOk onExit (pl.symAddr "__stdio_write") ctx writeSpec)
    (hwrite_pre : ∀ rCall, rCall.x0 = rb0.x0 → rCall.x1 = rb0.x1 → rCall.x2 = rb0.x2 → writePre ⊢ writeSpec.pre rCall)
    (hwrite_post : ∀ rCall rb', rCall.x0 = rb0.x0 → rCall.x1 = rb0.x1 → rCall.x2 = rb0.x2 → writeSpec.post rCall rb' ⊢ writePost rb'.x0)
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (svcSpec : V4CallSpec SepProp),
      desc ∈ stdoutWrite_hints.svcCalls → desc.exiting = false → envCtx.calls desc.sym desc.ccId svcSpec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64), pc0.toNat % 4 = 0 →
        Reaches onExit pc0 (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            svcSpec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗ svcSpec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]))
    (hWp : ∀ tp ab, MuslFrameChunksAbLayout 32 32 stdoutWrite_hints.chunks ab →
      (preBody ∗ allocaRes stdoutWrite_l2.allocas ab) ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stdoutWrite_l2 ab
        (fun rets => |==> (allocaRes stdoutWrite_l2.allocas ab ∗ matchGprList 1 rets fun rs => match rs with | [r0] => postBody r0 | _ => ⌜False⌝))
        (fun rets => |==> (allocaRes stdoutWrite_l2.allocas ab ∗ matchGprList 1 rets fun rs => match rs with | [r0] => postBody r0 | _ => ⌜False⌝))
        (fun out _ => onExit out) [.int .w64 rb0.x0, .int .w64 rb0.x1, .int .w64 rb0.x2]) :
    ∀ cap, rb0.sp.toNat % 16 = 0 → 32 + writeSpec.stackNeed ≤ cap →
      Reaches onExit (pl.atomAddr stdoutWriteCanonAtom.id) (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ preBody)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗ postBody rb'.x0) := by
  intro cap hsp hcap
  let fnPreFn : List (BitVec 64) → SepProp | [x0, x1, x2] => ⌜x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2⌝ ∗ preBody | _ => ⌜False⌝
  let fnPostFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs => match rs with | [r0] => postBody r0 | _ => ⌜False⌝
  haveI : ∀ xs, SepNoTpidr (fnPreFn xs) := fun xs => by
    dsimp only [fnPreFn]; rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> infer_instance
  have hPostNT : ∀ xs rs, SepNoTpidr (fnPostFn xs rs) := fun _ rs => by
    dsimp only [fnPostFn]; rcases rs with _ | ⟨_, _ | _⟩ <;> infer_instance
  let fnV4 : V4CallSpec SepProp := mkV4GprSpec 7 3 1 fnPreFn fnPostFn
  haveI : ∀ args rets, SepNoTpidr (fnV4.post args rets) := fun args rets => by
    dsimp only [fnV4, mkV4GprSpec]
    exact @sepNoTpidr_matchGprList 3 args _ (fun xs => @sepNoTpidr_matchGprList 1 rets (fnPostFn xs) (hPostNT xs))
  have hL1 := muslAtomBridge_abiLowerSoundTermTpidrWithFrame onExit stdoutWriteCanonAtom pl ctx
    muslCcTable cc3_1 stdoutWrite_hints stdoutWrite_l1 envCtx writeSpec.stackNeed (fun _ => writeSpec.stackNeed)
    rfl (fun _ h => h) hCode (stdoutWrite_veneers_loaded hVen) stdoutWrite_cert1
    (by intro d hd; simp only [stdoutWrite_hints, List.mem_singleton] at hd; subst hd; exact Nat.le_refl _)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [stdoutWrite_hints, List.mem_singleton] at hMem; subst hMem
      have hCcEq : calleeCc = cc3_1 := by
        have hLk : muslCcTable.lookup 7 = some cc3_1 := rfl; rw [hLk] at hCc; exact Option.some.inj hCc.symm
      subst hCcEq; have hSpecEq := hCall0 spec hCall; subst hSpecEq
      let wFixedSpec : AbiSpec :=
        { stackNeed := writeSpec.stackNeed
          pre := fun rCall => ⌜rCall.x0 = rb0.x0 ∧ rCall.x1 = rb0.x1 ∧ rCall.x2 = rb0.x2⌝ ∗ writePre
          post := fun _ rb' => writePost rb'.x0 }
      have hWriteFixed : AbiCallOk onExit (pl.symAddr "__stdio_write") ctx wFixedSpec := by
        rw [AbiCallOk.def_iff] at hwrite ⊢; intro rCall cap' hsp' hcap'; dsimp only [wFixedSpec]
        refine Reaches.mono_pre (P' := ⌜rCall.x0 = rb0.x0 ∧ rCall.x1 = rb0.x1 ∧ rCall.x2 = rb0.x2⌝ ∗
          (ctx ∗ regsOwn rCall ∗ StackBelow rCall.sp cap' ∗ writePre)) (by sep_perm) (Reaches.pure_left fun ⟨h0, h1, h2⟩ =>
          Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hwrite_pre rCall h0 h1 h2))))
            (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
              sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hwrite_post rCall rb' h0 h1 h2)))))
            (hwrite rCall cap' hsp' hcap'))
      exact ⟨by simp [LinkPlacement.isUndefWeakTarget], by
        simpa [LinkPlacement.resolveTarget] using abiCallOk_seam_fnSpecAt (abiSpec := wFixedSpec) hSig (Nat.le_refl _)
          (fun _ => by simp only [wFixedSpec, mkV4GprSpec, readCallConvArgs, cc3_1, aapcs64CallConv, mkArm64CallConv, aapcs64GprLocs, aapcs64VecLocs, List.take]; exact Entails.rfl)
          (fun _ _ => by simp only [wFixedSpec, mkV4GprSpec, readCallConvArgs, readCallConvRets, cc3_1, aapcs64CallConv, mkArm64CallConv, aapcs64GprLocs, aapcs64VecLocs, List.take]; exact Entails.rfl) hWriteFixed⟩)
    (hDataRefs := by intro desc hMem; simp only [stdoutWrite_hints, List.mem_singleton] at hMem; subst hMem; simpa [arm64V4Arch, LinkPlacement.resolveTarget] using hSym1)
    (hSvcCalls := hSvcCalls)
    (hSvcExiting := by intro desc _ hMem hEx; simp only [stdoutWrite_hints, List.mem_singleton] at hMem; subst hMem; simp at hEx)
  have hLower := Arm64AbiLowerSoundTermTpidrWith.of_refines (hAlloc := by decide) (hCtx := Entails.rfl)
    (hRef := L2.checkRaise_sound_term arm64V4Arch .erased ctx ‹SepPersistent ctx›
      stdoutWrite_l1 stdoutWrite_l2 L2.L2Hints.default (by intro _ _ h; cases h) (by intro _ _ h; cases h) stdoutWrite_cert2) (hLower := hL1)
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith hLower (spec := fnV4) fun tp args ab hAlloca => by
    refine matchGprList_sep_elim3 (Q := fun a => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stdoutWrite_l2 ab
      (fun rets => |==> (allocaRes stdoutWrite_l2.allocas ab ∗ fnV4.post a rets))
      (fun rets => |==> (allocaRes stdoutWrite_l2.allocas ab ∗ fnV4.post a rets)) (fun out _ => onExit out) a) fun x0 x1 x2 => ?_
    dsimp only [fnPreFn]; rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ => ?_; subst hx0; subst hx1; subst hx2
    simpa only [fnV4, mkV4GprSpec, fnPostFn, matchGprList] using hWp tp ab hAlloca
  rw [AbiCallOk.def_iff] at hOk
  refine Reaches.conseq ?_ (fun _ => by dsimp only [V4CallSpec.toAbiSpec, fnV4, mkV4GprSpec, matchGprList, fnPostFn, readCallConvArgs, readCallConvRets, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl) (hOk rb0 cap hsp hcap)
  dsimp only [V4CallSpec.toAbiSpec, fnV4, mkV4GprSpec, matchGprList, fnPreFn, readCallConvArgs, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl)))

private theorem stdout_write_svb_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dqFlags : Dfrac} {flagsW32 : BitVec 32} {writeFnOld : BitVec 64}
    {writeSpec : AbiSpec} {Wpre : MachineRegs → SepProp} {Wpost : MachineRegs → BitVec 64 → SepProp}
    [∀ rb, SepNoTpidr (Wpre rb)] [∀ rb ret, SepNoTpidr (Wpost rb ret)]
    (hCode : ctx ⊢ CodeAtomLoaded stdoutWriteCanonAtom pl) (hVen : pl.veneerAt stdoutWriteCanonAtom.id 0x54 = none)
    (hsvb : flagsW32.getLsbD 6 = true)
    (hwrite : AbiCallOk onExit (pl.symAddr "__stdio_write") ctx writeSpec)
    (hwrite_pre : ∀ rb rCall, rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 → Wpre rb ⊢ writeSpec.pre rCall)
    (hwrite_post : ∀ rb rCall rb', rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 →
      writeSpec.post rCall rb' ⊢ Wpost rb rb'.x0) :
    AbiCallOk onExit (pl.atomAddr stdoutWriteCanonAtom.id) ctx
      (stdoutWriteSvbSpec pl dqFlags flagsW32 writeFnOld writeSpec.stackNeed Wpre Wpost) := by
  rw [AbiCallOk.def_iff]; intro rb0 cap hsp hcap
  haveI := sepNoTpidr_ptsToU32 rb0.x0 dqFlags flagsW32
  haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x48#64) .full writeFnOld
  haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x48#64) .full (pl.symAddr "__stdio_write")
  let writeV4 : V4CallSpec SepProp := mkV4GprSpec 7 3 1
    (fun xs => match xs with | [x0, x1, x2] => ⌜x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2⌝ ∗ Wpre rb0 | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => Wpost rb0 r0 | _ => ⌜False⌝)
  let symAddrFn : SymId → BitVec 64 := fun s => if s == 1 then pl.symAddr "__stdio_write" else 0#64
  let envCtx : Arm64EnvCtx := (Arm64EnvCtx.empty symAddrFn muslCcTable).withCall 0 7 writeV4
  refine stdoutWrite_fixed_run rb0
    (ptsToU32 rb0.x0 dqFlags flagsW32 ∗ ptsToU64 (rb0.x0 + 0x48#64) .full writeFnOld ∗ Wpre rb0)
    (fun r0 => ptsToU32 rb0.x0 dqFlags flagsW32 ∗ ptsToU64 (rb0.x0 + 0x48#64) .full (pl.symAddr "__stdio_write") ∗ Wpost rb0 r0)
    (Wpre rb0) (Wpost rb0) envCtx hCode hVen (by simp [arm64V4Arch, envCtx, Arm64EnvCtx.empty, symAddrFn])
    (fun _ hCall => by rcases hCall with ⟨_, _, rfl⟩ | hOld; exact rfl; cases hOld)
    hwrite (hwrite_pre rb0) (hwrite_post rb0)
    (fun desc _ hMem _ hCall => by
      simp only [stdoutWrite_hints, List.mem_singleton] at hMem; subst hMem
      rcases hCall with ⟨hSym, _, _⟩ | hOld; cases hSym; cases hOld)
    (fun tp ab _ => by
      prog_enter; prog_steps
      prog_branch_true by rw [bit6_test_eq]; exact hsvb
      prog_steps
      refine wpOps_call_mkV4GprSpec_ret64_erased
        (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
        (argBvs := [rb0.x0, rb0.x1, rb0.x2]) (hArgs := by simp [envGetList, envGet]) (hLen := rfl)
        (F := ptsTo (rb0.x0 + 72#64) .full (Val.encodeLE .w64 (.int .w64 (arm64V4Arch.symAddr envCtx 1))) ∗
              ptsToU32 rb0.x0 dqFlags flagsW32 ∗ allocaRes stdoutWrite_l2.allocas ab)
        (by dsimp only []; exact Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl))) ?_
      intro r0; dsimp only []; prog_steps
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only [matchGprList, Val.encodeLE, Val.as64, arm64V4Arch, envCtx,
        ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddrFn]
      unfold ptsToU64; sep_perm) cap hsp hcap

private theorem stdout_write_generic_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dqFlags dqFd : Dfrac} {flagsW32 fdW32 lbfOld : BitVec 32} {writeFnOld ioctlRet : BitVec 64}
    {writeSpec : AbiSpec} {Pio Qio : MachineRegs → SepProp} {Wpost : MachineRegs → BitVec 64 → SepProp}
    [∀ rb, SepNoTpidr (Pio rb)] [∀ rb, SepNoTpidr (Qio rb)] [∀ rb ret, SepNoTpidr (Wpost rb ret)]
    (hCode : ctx ⊢ CodeAtomLoaded stdoutWriteCanonAtom pl) (hVen : pl.veneerAt stdoutWriteCanonAtom.id 0x54 = none)
    (hno_svb : flagsW32.getLsbD 6 = false)
    (hwrite : AbiCallOk onExit (pl.symAddr "__stdio_write") ctx writeSpec)
    (hwrite_pre : ∀ rb rCall, rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 →
      (ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ Qio rb) ⊢ writeSpec.pre rCall)
    (hwrite_post : ∀ rb rCall rb', rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 →
      writeSpec.post rCall rb' ⊢ Wpost rb rb'.x0)
    (hioctl : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → rSvc.x8 = SYS_IOCTL → rSvc.x0 = fdW32.signExtend 64 →
      rSvc.x1 = 0x5413#64 → rSvc.x2 ≠ 0#64 → rSvc.x2.toNat + 8 ≤ USER_VA_LIMIT →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ ptsToUninit rSvc.x2 8 ∗ Pio rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := ioctlRet } ∗ ptsToUninit rSvc.x2 8 ∗ Qio rb))) :
    AbiCallOk onExit (pl.atomAddr stdoutWriteCanonAtom.id) ctx
      (stdoutWriteGenericSpec pl dqFlags dqFd flagsW32 fdW32 lbfOld writeFnOld ioctlRet
        writeSpec.stackNeed Pio Wpost) := by
  rw [AbiCallOk.def_iff]; intro rb0 cap hsp hcap
  haveI := sepNoTpidr_ptsToU32 rb0.x0 dqFlags flagsW32
  haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x48#64) .full writeFnOld
  haveI := sepNoTpidr_ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32
  haveI := sepNoTpidr_ptsToU32 (rb0.x0 + 0x90#64) .full lbfOld
  haveI := sepNoTpidr_ptsToU64 (rb0.x0 + 0x48#64) .full (pl.symAddr "__stdio_write")
  haveI := sepNoTpidr_ptsToU32 (rb0.x0 + 0x90#64) .full (if ioctlRet == 0#64 then lbfOld else 0xffffffff#32)
  let writePre := ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ Qio rb0
  let writeV4 : V4CallSpec SepProp := mkV4GprSpec 7 3 1
    (fun xs => match xs with | [x0, x1, x2] => ⌜x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2⌝ ∗ writePre | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => Wpost rb0 r0 | _ => ⌜False⌝)
  let ioctlV4 : V4CallSpec SepProp := mkV4GprSpec 9 4 1
    (fun xs => match xs with
      | [nr, a0, a1, a2] => ⌜nr = SYS_IOCTL ∧ a0 = fdW32.signExtend 64 ∧ a1 = 0x5413#64 ∧ a2 ≠ 0#64⌝ ∗ ptsToUninit a2 8 ∗ Pio rb0
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [_, _, _, a2], [rv] => ⌜rv = ioctlRet⌝ ∗ ptsToUninit a2 8 ∗ Qio rb0 | _, _ => ⌜False⌝)
  let symAddrFn : SymId → BitVec 64 := fun s => if s == 1 then pl.symAddr "__stdio_write" else 0#64
  let envCtx : Arm64EnvCtx := ((Arm64EnvCtx.empty symAddrFn muslCcTable).withCall 0 7 writeV4).withCall 2 9 ioctlV4
  refine stdoutWrite_fixed_run rb0
    (ptsToU32 rb0.x0 dqFlags flagsW32 ∗ ptsToU64 (rb0.x0 + 0x48#64) .full writeFnOld ∗
      ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ ptsToU32 (rb0.x0 + 0x90#64) .full lbfOld ∗ Pio rb0)
    (fun r0 => ptsToU32 rb0.x0 dqFlags flagsW32 ∗ ptsToU64 (rb0.x0 + 0x48#64) .full (pl.symAddr "__stdio_write") ∗
      ptsToU32 (rb0.x0 + 0x90#64) .full (if ioctlRet == 0#64 then lbfOld else 0xffffffff#32) ∗ Wpost rb0 r0)
    writePre (Wpost rb0) envCtx hCode hVen (by simp [arm64V4Arch, envCtx, Arm64EnvCtx.empty, symAddrFn])
    (fun _ hCall => by rcases hCall with ⟨hS, _, _⟩ | ⟨_, _, rfl⟩ | hOld; cases hS; rfl; cases hOld)
    hwrite (hwrite_pre rb0) (hwrite_post rb0)
    (fun desc spec hMem _ hCall pc0 rSvc tp0 hAl => by
      simp only [stdoutWrite_hints, List.mem_singleton] at hMem; subst hMem
      rcases hCall with ⟨_, _, rfl⟩ | ⟨hSym, _, _⟩ | hOld
      · dsimp only [ioctlV4, mkV4GprSpec, matchGprList, List.map, Arm64Loc.readMachineRegs]
        refine Reaches.mono_pre (P' := ⌜rSvc.x8 = SYS_IOCTL ∧ rSvc.x0 = fdW32.signExtend 64 ∧ rSvc.x1 = 0x5413#64 ∧ rSvc.x2 ≠ 0#64⌝ ∗
          (ptsToUninit rSvc.x2 8 ∗ (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rSvc ∗ Pio rb0 ∗ ctx ∗ tpidrOwn .discarded tp0)))
          (by sep_perm) (Reaches.pure_left fun ⟨hNr, hA0, hA1, hNe⟩ => ?_)
        refine Reaches_ptsToUninit_va_bound (by omega) fun hVa => ?_
        refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
          (Reaches.frame (R := ctx ∗ tpidrOwn .discarded tp0) (hioctl pc0 rb0 rSvc hAl hNr hA0 hA1 hNe hVa))
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        refine Entails.trans (by sep_perm)
          (sepConj_mono_right (tpidrOwn .discarded tp0) (Entails.trans ?_ (sepExists_intro _ ioctlRet)))
        exact Entails.trans (by sep_perm) (sepConj_mono_right (regsOwn { rSvc with x0 := ioctlRet })
          (pure_sepConj_intro_left rfl (Entails.trans (by sep_perm) (sepConj_elim_left _ ctx))))
      · cases hSym
      · cases hOld)
    (fun tp ab hAlloca => by
      have hAbNe : ab 0 ≠ 0#64 := stdoutWrite_ab0_ne_zero hAlloca
      prog_enter; prog_steps
      prog_branch_false by rw [bit6_test_eq]; exact hno_svb
      prog_steps
      refine wpOps_call_mkV4GprSpec_ret64_erased
        (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
        (argBvs := [SYS_IOCTL, fdW32.signExtend 64, 0x5413#64, ab 0])
        (hArgs := by simp [envGetList, envGet, SYS_IOCTL]) (hLen := rfl)
        (F := ptsTo (rb0.x0 + 72#64) .full (Val.encodeLE .w64 (.int .w64 (arm64V4Arch.symAddr envCtx 1))) ∗
              ptsToU32 rb0.x0 dqFlags flagsW32 ∗ ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗
              ptsToU32 (rb0.x0 + 0x90#64) .full lbfOld ∗ ⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ emp)
        (by dsimp only [allocaRes, allocaResAux, stdoutWrite_l2]
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hAbNe⟩ Entails.rfl))) ?_
      intro rv; dsimp only []; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hRv => ?_; subst hRv
      prog_steps
      cases hIo : (rv == 0#64)
      · prog_branch_false by rfl
        prog_steps
        refine wpOps_call_mkV4GprSpec_ret64_erased (hCall := Or.inr (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
          (argBvs := [rb0.x0, rb0.x1, rb0.x2]) (hArgs := by simp [envGetList, envGet]) (hLen := rfl)
          (F := ptsTo (rb0.x0 + 72#64) .full (Val.encodeLE .w64 (.int .w64 (arm64V4Arch.symAddr envCtx 1))) ∗
            ptsToU32 rb0.x0 dqFlags flagsW32 ∗ ptsTo (rb0.x0 + 144#64) .full (Val.encodeLE .w32 (.int .w32 0xffffffff#32)) ∗
            ptsToUninit (ab 0) 8 ∗ ⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ emp)
          (by dsimp only [writePre]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl)))
          fun r0 => by
            dsimp only []; prog_steps; refine Entails.trans ?_ (bupd_intro _)
            dsimp only [allocaRes, allocaResAux, stdoutWrite_l2, matchGprList, Val.encodeLE, Val.as64, arm64V4Arch, envCtx, Arm64EnvCtx.empty, symAddrFn]
            simp only [Bool.false_eq_true, ↓reduceIte]; unfold ptsToU64 ptsToU32; sep_perm
      · prog_branch_true by rfl
        prog_steps
        refine wpOps_call_mkV4GprSpec_ret64_erased (hCall := Or.inr (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
          (argBvs := [rb0.x0, rb0.x1, rb0.x2]) (hArgs := by simp [envGetList, envGet]) (hLen := rfl)
          (F := ptsTo (rb0.x0 + 72#64) .full (Val.encodeLE .w64 (.int .w64 (arm64V4Arch.symAddr envCtx 1))) ∗
            ptsToU32 rb0.x0 dqFlags flagsW32 ∗ ptsToU32 (rb0.x0 + 0x90#64) .full lbfOld ∗
            ptsToUninit (ab 0) 8 ∗ ⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ emp)
          (by dsimp only [writePre]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl)))
          fun r0 => by
            dsimp only []; prog_steps; refine Entails.trans ?_ (bupd_intro _)
            dsimp only [allocaRes, allocaResAux, stdoutWrite_l2, matchGprList, Val.encodeLE, Val.as64, arm64V4Arch, envCtx, Arm64EnvCtx.empty, symAddrFn]
            simp only [↓reduceIte]; unfold ptsToU64; sep_perm) cap hsp hcap

/-! ## 6. Public `__stdout_write` Theorems (Canonical & Template-Transported) -/

public section

/-- Template-transported ProofLib V5 (`MidProg`) `F_SVB` `__stdout_write` theorem (skips `ioctl`). -/
theorem stdout_write_svb_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqFlags : Dfrac} {flagsW32 : BitVec 32} {writeFnOld : BitVec 64} {writeSpec : AbiSpec}
    {Wpre : MachineRegs → SepProp} {Wpost : MachineRegs → BitVec 64 → SepProp}
    [∀ rb, SepNoTpidr (Wpre rb)] [∀ rb ret, SepNoTpidr (Wpost rb ret)] (atom writeAtom : CodeAtom)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdoutWriteCanonAtom atom = true := by decide)
    (hpl : StdoutWritePlacement atom writeAtom pl) (hsvb : flagsW32.getLsbD 6 = true)
    (hwrite : AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx writeAtom pl) writeSpec)
    (hwrite_pre : ∀ rb rCall, rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 → Wpre rb ⊢ writeSpec.pre rCall)
    (hwrite_post : ∀ rb rCall rb', rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 → writeSpec.post rCall rb' ⊢ Wpost rb rb'.x0) :
    AbiCallOk onExit (pl.symAddr "__stdout_write") (stdoutWriteCtx atom writeAtom pl)
      (stdoutWriteSvbSpec pl dqFlags flagsW32 writeFnOld writeSpec.stackNeed Wpre Wpost) := by
  rcases hpl with ⟨hsym, _, hven⟩; rw [hsym]
  have hOk := stdout_write_svb_canon_ok (onExit := onExit) (pl := Extra.remapAtomPlacement (fun _ => atom.id) pl)
    (ctx := stdoutWriteCtx atom writeAtom pl) (dqFlags := dqFlags) (flagsW32 := flagsW32) (writeFnOld := writeFnOld)
    (writeSpec := writeSpec) (Wpre := Wpre) (Wpost := Wpost)
    (Entails.trans (sepConj_elim_left _ _) (Extra.codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (by rw [Extra.remapAtomPlacement_veneerAt hMatch]; exact hven) hsvb
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hwrite) hwrite_pre hwrite_post
  rwa [Extra.remapAtomPlacement_atomAddr hMatch] at hOk

/-- Canonical ProofLib V5 (`MidProg`) `F_SVB` `__stdout_write` theorem on `stdoutWriteCanonAtom`. -/
theorem stdout_write_svb_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqFlags : Dfrac} {flagsW32 : BitVec 32} {writeFnOld : BitVec 64} {writeSpec : AbiSpec}
    {Wpre : MachineRegs → SepProp} {Wpost : MachineRegs → BitVec 64 → SepProp}
    [∀ rb, SepNoTpidr (Wpre rb)] [∀ rb ret, SepNoTpidr (Wpost rb ret)]
    (hpl : StdoutWritePlacement stdoutWriteCanonAtom stdioWriteCanonAtom pl) (hsvb : flagsW32.getLsbD 6 = true)
    (hwrite : AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx stdioWriteCanonAtom pl) writeSpec)
    (hwrite_pre : ∀ rb rCall, rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 → Wpre rb ⊢ writeSpec.pre rCall)
    (hwrite_post : ∀ rb rCall rb', rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 → writeSpec.post rCall rb' ⊢ Wpost rb rb'.x0) :
    AbiCallOk onExit (pl.symAddr "__stdout_write") (stdoutWriteCtx stdoutWriteCanonAtom stdioWriteCanonAtom pl)
      (stdoutWriteSvbSpec pl dqFlags flagsW32 writeFnOld writeSpec.stackNeed Wpre Wpost) :=
  stdout_write_svb_codeAtom_sym_ok stdoutWriteCanonAtom stdioWriteCanonAtom matches_stdoutWriteCanon hpl hsvb hwrite hwrite_pre hwrite_post

/-- Template-transported ProofLib V5 (`MidProg`) generic `TIOCGWINSZ`-probing `__stdout_write` theorem. -/
theorem stdout_write_generic_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqFlags dqFd : Dfrac} {flagsW32 fdW32 lbfOld : BitVec 32} {writeFnOld ioctlRet : BitVec 64}
    {writeSpec : AbiSpec} {Pio Qio : MachineRegs → SepProp} {Wpost : MachineRegs → BitVec 64 → SepProp}
    [∀ rb, SepNoTpidr (Pio rb)] [∀ rb, SepNoTpidr (Qio rb)] [∀ rb ret, SepNoTpidr (Wpost rb ret)] (atom writeAtom : CodeAtom)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdoutWriteCanonAtom atom = true := by decide)
    (hpl : StdoutWritePlacement atom writeAtom pl) (hno_svb : flagsW32.getLsbD 6 = false)
    (hwrite : AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx writeAtom pl) writeSpec)
    (hwrite_pre : ∀ rb rCall, rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 → (ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ Qio rb) ⊢ writeSpec.pre rCall)
    (hwrite_post : ∀ rb rCall rb', rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 → writeSpec.post rCall rb' ⊢ Wpost rb rb'.x0)
    (hioctl : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → rSvc.x8 = SYS_IOCTL → rSvc.x0 = fdW32.signExtend 64 → rSvc.x1 = 0x5413#64 → rSvc.x2 ≠ 0#64 → rSvc.x2.toNat + 8 ≤ USER_VA_LIMIT →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ ptsToUninit rSvc.x2 8 ∗ Pio rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := ioctlRet } ∗ ptsToUninit rSvc.x2 8 ∗ Qio rb))) :
    AbiCallOk onExit (pl.symAddr "__stdout_write") (stdoutWriteCtx atom writeAtom pl)
      (stdoutWriteGenericSpec pl dqFlags dqFd flagsW32 fdW32 lbfOld writeFnOld ioctlRet writeSpec.stackNeed Pio Wpost) := by
  rcases hpl with ⟨hsym, _, hven⟩; rw [hsym]
  have hOk := stdout_write_generic_canon_ok (onExit := onExit) (pl := Extra.remapAtomPlacement (fun _ => atom.id) pl)
    (ctx := stdoutWriteCtx atom writeAtom pl) (dqFlags := dqFlags) (dqFd := dqFd) (flagsW32 := flagsW32) (fdW32 := fdW32)
    (lbfOld := lbfOld) (writeFnOld := writeFnOld) (ioctlRet := ioctlRet) (writeSpec := writeSpec) (Pio := Pio) (Qio := Qio) (Wpost := Wpost)
    (Entails.trans (sepConj_elim_left _ _) (Extra.codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (by rw [Extra.remapAtomPlacement_veneerAt hMatch]; exact hven) hno_svb
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hwrite) hwrite_pre hwrite_post hioctl
  rwa [Extra.remapAtomPlacement_atomAddr hMatch] at hOk

/-- Canonical ProofLib V5 (`MidProg`) generic `TIOCGWINSZ`-probing `__stdout_write` theorem. -/
theorem stdout_write_generic_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqFlags dqFd : Dfrac} {flagsW32 fdW32 lbfOld : BitVec 32} {writeFnOld ioctlRet : BitVec 64}
    {writeSpec : AbiSpec} {Pio Qio : MachineRegs → SepProp} {Wpost : MachineRegs → BitVec 64 → SepProp}
    [∀ rb, SepNoTpidr (Pio rb)] [∀ rb, SepNoTpidr (Qio rb)] [∀ rb ret, SepNoTpidr (Wpost rb ret)]
    (hpl : StdoutWritePlacement stdoutWriteCanonAtom stdioWriteCanonAtom pl) (hno_svb : flagsW32.getLsbD 6 = false)
    (hwrite : AbiCallOk onExit (pl.symAddr "__stdio_write") (stdioWriteCtx stdioWriteCanonAtom pl) writeSpec)
    (hwrite_pre : ∀ rb rCall, rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 → (ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ Qio rb) ⊢ writeSpec.pre rCall)
    (hwrite_post : ∀ rb rCall rb', rCall.x0 = rb.x0 → rCall.x1 = rb.x1 → rCall.x2 = rb.x2 → writeSpec.post rCall rb' ⊢ Wpost rb rb'.x0)
    (hioctl : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → rSvc.x8 = SYS_IOCTL → rSvc.x0 = fdW32.signExtend 64 → rSvc.x1 = 0x5413#64 → rSvc.x2 ≠ 0#64 → rSvc.x2.toNat + 8 ≤ USER_VA_LIMIT →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ ptsToUninit rSvc.x2 8 ∗ Pio rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := ioctlRet } ∗ ptsToUninit rSvc.x2 8 ∗ Qio rb))) :
    AbiCallOk onExit (pl.symAddr "__stdout_write") (stdoutWriteCtx stdoutWriteCanonAtom stdioWriteCanonAtom pl)
      (stdoutWriteGenericSpec pl dqFlags dqFd flagsW32 fdW32 lbfOld writeFnOld ioctlRet writeSpec.stackNeed Pio Wpost) :=
  stdout_write_generic_codeAtom_sym_ok stdoutWriteCanonAtom stdioWriteCanonAtom matches_stdoutWriteCanon hpl hno_svb hwrite hwrite_pre hwrite_post hioctl

end -- public section

private theorem stdout_write_channel_core_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (flagsW32 lbfOld lbfNew : BitVec 32)
    (ioctlRet writeFnOld wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64) (bufferedBs newBs : List (BitVec 8))
    (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent) (atom writeAtom : CodeAtom)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdoutWriteCanonAtom atom = true)
    (hMatchWrite : Extra.matchesCodeAtomTemplate (fun _ => writeAtom.id) stdioWriteCanonAtom writeAtom = true)
    (hpl : StdoutWritePlacement atom writeAtom pl) (hno_svb : flagsW32.getLsbD 6 = false)
    (hLbfEq : (if ioctlRet == 0#64 then lbfOld else 0xffffffff#32) = lbfNew)
    (allBytes : Option (List (BitVec 8)))
    (hIoctlCore : ∀ (pc : BitVec 64) (rSvc : MachineRegs),
      pc.toNat % 4 = 0 → rSvc.x8 = SYS_IOCTL → rSvc.x0 = (1#32 : BitVec 32).signExtend 64 →
      rSvc.x1 = 0x5413#64 → desc.kind = .stdio → desc.accMode.canRead = false →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ fdOwn 1#64 dqFd desc ∗
        stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsToUninit rSvc.x2 8))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ |==> (regsOwn { rSvc with x0 := ioctlRet } ∗ fdOwn 1#64 dqFd desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsToUninit rSvc.x2 8))) :
    AbiCallOk onExit (pl.symAddr "__stdout_write") (stdoutWriteCtx atom writeAtom pl)
      (stdoutWriteChannelSpec pl dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 flagsW32 lbfOld lbfNew
        writeFnOld wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) := by
  have hsw := stdio_write_stdout_channel_noSp_codeAtom_sym_ok (onExit := onExit) (pl := pl)
    dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue
    kIn kOut kErr closed evs writeAtom hMatchWrite hpl.stdioWritePlacement (allBytes := allBytes)
  let Φ : MachineRegs → Prop := fun rb =>
    (closed &&& 2#3) = 0#3 ∧ desc.kind = .stdio ∧ desc.accMode.canRead = false ∧
    wposOld - wbaseOld = BitVec.ofNat 64 bufferedBs.length ∧ rb.x2 = BitVec.ofNat 64 newBs.length ∧
    bufferedBs.length + newBs.length ≤ MAX_RW_COUNT ∧ wbaseOld.toNat + bufferedBs.length ≤ USER_VA_LIMIT ∧
    rb.x1.toNat + newBs.length ≤ USER_VA_LIMIT
  let PioBody : MachineRegs → SepProp := fun rb =>
    ptsToU64 (rb.x0 + 0x20#64) .full wendOld ∗ ptsToU64 (rb.x0 + 0x28#64) .full wposOld ∗
    ptsToU64 (rb.x0 + 0x38#64) .full wbaseOld ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
    fdOwn 1#64 dqFd desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
    channelTrace evs ∗ ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs
  let Pio : MachineRegs → SepProp := fun rb => ⌜Φ rb⌝ ∗ PioBody rb
  let Wpost : MachineRegs → BitVec 64 → SepProp := fun rb ret =>
    ⌜ret = rb.x2⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFdAtom 1#32 ∗
    ptsToU64 (rb.x0 + 0x20#64) .full (fBuf + fBufSize) ∗ ptsToU64 (rb.x0 + 0x28#64) .full fBuf ∗
    ptsToU64 (rb.x0 + 0x38#64) .full fBuf ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
    fdOwn 1#64 dqFd desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
    channelTrace (evs ++ (bufferedBs ++ newBs).map .stdoutByte) ∗ ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs
  haveI : ∀ rb, SepNoTpidr (Pio rb) := fun rb => by
    dsimp only [Pio, PioBody]; haveI := sepNoTpidr_ptsToU64 (rb.x0 + 0x20#64) .full wendOld
    haveI := sepNoTpidr_ptsToU64 (rb.x0 + 0x28#64) .full wposOld
    haveI := sepNoTpidr_ptsToU64 (rb.x0 + 0x38#64) .full wbaseOld; infer_instance
  haveI : ∀ rb ret, SepNoTpidr (Wpost rb ret) := fun rb ret => by
    dsimp only [Wpost]; haveI := sepNoTpidr_ptsToU32 (rb.x0 + 0x78#64) dqFdAtom 1#32
    haveI := sepNoTpidr_ptsToU64 (rb.x0 + 0x20#64) .full (fBuf + fBufSize)
    haveI := sepNoTpidr_ptsToU64 (rb.x0 + 0x28#64) .full fBuf
    haveI := sepNoTpidr_ptsToU64 (rb.x0 + 0x38#64) .full fBuf; infer_instance
  have h := stdout_write_generic_codeAtom_sym_ok (onExit := onExit) (pl := pl)
    (dqFlags := dqFlags) (dqFd := dqFdAtom) (flagsW32 := flagsW32) (fdW32 := 1#32) (lbfOld := lbfOld)
    (writeFnOld := writeFnOld) (ioctlRet := ioctlRet) (Pio := Pio) (Qio := Pio) (Wpost := Wpost)
    atom writeAtom hMatch hpl hno_svb hsw
    (fun rb rCall h0 h1 h2 => by
      dsimp only [Pio, stdioWriteChannelNoSpSpec]; rw [h0, h1, h2]
      refine Entails.trans (Q := ⌜Φ rb⌝ ∗ (ptsToU32 (rb.x0 + 0x78#64) dqFdAtom 1#32 ∗ PioBody rb))
        (by sep_perm) (pure_sepConj_elim_left fun ⟨hOpen, hKind, _, hL0, hL1, hM, hV0, hV1⟩ =>
          pure_sepConj_intro_left ⟨hOpen, hKind, hL0, hL1, hM, hV0, hV1⟩ (by dsimp only [PioBody]; sep_perm)))
    (fun rb rCall rb' h0 h1 h2 => by dsimp only [Wpost, stdioWriteChannelNoSpSpec]; rw [h0, h1, h2]; sep_perm)
    (fun pc rb rSvc hAl hNr hA0 hA1 _ _ => by
      dsimp only [Pio, PioBody]
      let R := ptsToU64 (rb.x0 + 0x20#64) .full wendOld ∗ ptsToU64 (rb.x0 + 0x28#64) .full wposOld ∗
        ptsToU64 (rb.x0 + 0x38#64) .full wbaseOld ∗ ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
        channelTrace evs ∗ ptsTo wbaseOld dqBuf0 bufferedBs ∗ ptsTo rb.x1 dqBuf1 newBs
      refine Reaches.mono_pre (P' := ⌜Φ rb⌝ ∗ ((codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rSvc ∗ fdOwn 1#64 dqFd desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
          ptsToUninit rSvc.x2 8)) ∗ R)) (by dsimp only [R]; sep_perm) (Reaches.pure_left fun hP => ?_)
      have hStep := Reaches.frame (R := R) (hIoctlCore pc rSvc hAl hNr hA0 hA1 hP.2.1 hP.2.2.1)
      refine Reaches.bupd_post (Reaches.conseq Entails.rfl (fun pc' => ?_) hStep)
      refine Entails.trans (Q := (|==> (regsOwn { rSvc with x0 := ioctlRet } ∗ fdOwn 1#64 dqFd desc ∗
        stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsToUninit rSvc.x2 8)) ∗ (⌜pc' = pc + 4#64⌝ ∗ R))
        (by sep_perm) (Entails.trans (bupd_frame_r _ _) (bupd_mono
          (Entails.trans (pure_sepConj_intro_left hP Entails.rfl) (by dsimp only [R]; sep_perm)))))
  rw [AbiCallOk.def_iff] at h ⊢; intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => ?_) (h rb cap hsp hcap)
  · dsimp only [stdoutWriteChannelSpec, stdoutWriteGenericSpec, Pio, PioBody]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ =>
        Entails.trans (Q := ⌜Φ rb⌝ ∗ _) (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ Entails.rfl) (by sep_perm))))
  · dsimp only [stdoutWriteChannelSpec, stdoutWriteGenericSpec, Wpost]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hLbfEq]; sep_perm

public section

/-- Template-transported ProofLib V5 (`MidProg`) TTY interactive stdout-channel `__stdout_write`. -/
theorem stdout_write_stdout_tty_channel_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (flagsW32 lbfOld : BitVec 32)
    (writeFnOld wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64) (bufferedBs newBs : List (BitVec 8))
    (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent) (atom writeAtom : CodeAtom)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdoutWriteCanonAtom atom = true := by decide)
    (hMatchWrite : Extra.matchesCodeAtomTemplate (fun _ => writeAtom.id) stdioWriteCanonAtom writeAtom = true := by decide)
    (hpl : StdoutWritePlacement atom writeAtom pl) (hno_svb : flagsW32.getLsbD 6 = false)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdout_write") (stdoutWriteCtx atom writeAtom pl)
      (stdoutWriteChannelSpec pl dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 flagsW32 lbfOld lbfOld
        writeFnOld wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn .tty kErr closed evs allBytes) :=
  stdout_write_channel_core_codeAtom_sym_ok dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 flagsW32 lbfOld lbfOld 0#64
    writeFnOld wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn .tty kErr closed evs
    atom writeAtom hMatch hMatchWrite hpl hno_svb (by simp) allBytes fun pc rSvc hAl hNr hA0 hA1 hKind hCanRead => by
      have hStep := Reaches.step_sys_ioctl_stdio_tty_winsize_fd (onExit := onExit) (pc := pc) (rb := rSvc)
        (fd := 1#64) (dq := dqFd) (desc := desc) (pos := pos) (avail := avail) (queue := queue) (kIn := kIn)
        (kOut := .tty) (kErr := kErr) (closed := closed) (allBytes := allBytes)
        hAl hNr (by rw [hA0]; decide) (by decide) hKind (by simp [hCanRead]) (by rw [hA1]; decide)
      refine Reaches.conseq Entails.rfl (fun pc' => sepConj_mono_right _ (sepExists_elim fun w => ?_)) hStep
      have hWUninit : ptsTo rSvc.x2 .full w.toBytes ⊢ |==> ptsToUninit rSvc.x2 8 :=
        stackFrame_ptsTo_to_uninit_len (by simp [TtyWinsize.toBytes])
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hWUninit) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

/-- Canonical ProofLib V5 (`MidProg`) TTY interactive stdout-channel `__stdout_write`. -/
theorem stdout_write_stdout_tty_channel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (flagsW32 lbfOld : BitVec 32)
    (writeFnOld wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64) (bufferedBs newBs : List (BitVec 8))
    (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : StdoutWritePlacement stdoutWriteCanonAtom stdioWriteCanonAtom pl)
    (hno_svb : flagsW32.getLsbD 6 = false) (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdout_write") (stdoutWriteCtx stdoutWriteCanonAtom stdioWriteCanonAtom pl)
      (stdoutWriteChannelSpec pl dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 flagsW32 lbfOld lbfOld
        writeFnOld wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn .tty kErr closed evs allBytes) :=
  stdout_write_stdout_tty_channel_codeAtom_sym_ok dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 flagsW32 lbfOld
    writeFnOld wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kErr closed evs
    stdoutWriteCanonAtom stdioWriteCanonAtom matches_stdoutWriteCanon matches_stdioWriteCanon hpl hno_svb allBytes

/-- Template-transported ProofLib V5 (`MidProg`) non-TTY interactive stdout-channel `__stdout_write`. -/
theorem stdout_write_stdout_non_tty_channel_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (flagsW32 lbfOld : BitVec 32)
    (writeFnOld wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64) (bufferedBs newBs : List (BitVec 8))
    (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent) (atom writeAtom : CodeAtom)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdoutWriteCanonAtom atom = true := by decide)
    (hMatchWrite : Extra.matchesCodeAtomTemplate (fun _ => writeAtom.id) stdioWriteCanonAtom writeAtom = true := by decide)
    (hpl : StdoutWritePlacement atom writeAtom pl) (hno_svb : flagsW32.getLsbD 6 = false)
    (hnot_tty : kOut = .pipe ∨ kOut = .regFile) (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdout_write") (stdoutWriteCtx atom writeAtom pl)
      (stdoutWriteChannelSpec pl dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 flagsW32 lbfOld 0xffffffff#32
        writeFnOld wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) :=
  stdout_write_channel_core_codeAtom_sym_ok dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 flagsW32 lbfOld 0xffffffff#32
    (-ENOTTY) writeFnOld wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr
    closed evs atom writeAtom hMatch hMatchWrite hpl hno_svb
    (by have hNe : ((-ENOTTY : BitVec 64) == 0#64) = false := by { decide }; simp [hNe]) allBytes
    fun pc rSvc hAl hNr hA0 hA1 hKind hCanRead => by
      have hStep := Reaches.frame (R := ptsToUninit rSvc.x2 8)
        (Reaches.step_sys_ioctl_stdio_non_tty_fd (onExit := onExit) (pc := pc) (rb := rSvc) (fd := 1#64)
          (dq := dqFd) (desc := desc) (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut)
          (kErr := kErr) (closed := closed) (allBytes := allBytes)
          hAl hNr (by rw [hA0]; decide) (by decide) hKind (by simp [hCanRead, hnot_tty]) (by rw [hA1]; decide))
      exact Reaches.conseq (by sep_perm)
        (fun pc' => Entails.trans (Q := ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := -ENOTTY } ∗ fdOwn 1#64 dqFd desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsToUninit rSvc.x2 8))
          (by sep_perm) (sepConj_mono_right _ (bupd_intro _))) hStep

/-- Canonical ProofLib V5 (`MidProg`) non-TTY interactive stdout-channel `__stdout_write`. -/
theorem stdout_write_stdout_non_tty_channel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 : Dfrac) (flagsW32 lbfOld : BitVec 32)
    (writeFnOld wendOld wposOld wbaseOld fBuf fBufSize : BitVec 64) (bufferedBs newBs : List (BitVec 8))
    (desc : FdEntry) (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : StdoutWritePlacement stdoutWriteCanonAtom stdioWriteCanonAtom pl) (hno_svb : flagsW32.getLsbD 6 = false)
    (hnot_tty : kOut = .pipe ∨ kOut = .regFile) (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__stdout_write") (stdoutWriteCtx stdoutWriteCanonAtom stdioWriteCanonAtom pl)
      (stdoutWriteChannelSpec pl dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 flagsW32 lbfOld 0xffffffff#32
        writeFnOld wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs allBytes) :=
  stdout_write_stdout_non_tty_channel_codeAtom_sym_ok dqFlags dqBufMeta dqFdAtom dqFd dqBuf0 dqBuf1 flagsW32 lbfOld
    writeFnOld wendOld wposOld wbaseOld fBuf fBufSize bufferedBs newBs desc pos avail queue kIn kOut kErr closed evs
    stdoutWriteCanonAtom stdioWriteCanonAtom matches_stdoutWriteCanon matches_stdioWriteCanon hpl hno_svb hnot_tty allBytes

end -- public section

end VerifiedLibraries.MuslRust.StdioHooks
