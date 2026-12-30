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
public import VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Core
public import VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Lseek
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Generated.StdioSeekDecomp
import VerifiedLibraries.MuslRust.Generated.StdioCloseDecomp

/-!
# Musl `FILE` Stdio Seek & Close Vtable Hooks (`VerifiedLibraries.MuslRust.Proofs.Stdio.StdioHooksSeekClose`)

Placement-generic ProofLib V5 (`MidProg`) proofs and template transport for stock Rust 1.98.1 musl
`__stdio_seek` and `__stdio_close`:
- `__stdio_seek` (`stdioSeekCanonAtom`, 2 insns: `ldr w0, [x0, #0x78]; b __lseek`):
  `stdio_seek_generic_canon_ok`, template-transported `stdio_seek_generic_codeAtom_sym_ok`,
  and all 7 concrete instantiations (`espipe_0`, `regfile_cur_0`, `regfile_cur_0_back`, `file`,
  `dir_set`, `dir_cur`, `dir_einval`).
- `__stdio_close` (`stdioCloseCanonAtom`, 10 insns: `ldr w0, [x0, #0x78]; bl __aio_close;
  sxtw x0, w0; mov x8, #57; svc #0; bl __syscall_ret`):
  `stdio_close_generic_canon_ok`, template-transported `stdio_close_generic_codeAtom_sym_ok`,
  and all 4 concrete instantiations (`stdio_0`, `stdio_12`, `stdio_dup`, `file`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.StdioHooks

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4 VerifiedLibraries.MuslRust.Interactive
open VerifiedLibraries.MuslRust.Generated.StdioSeekDecomp

/-! ## 1. Shared Private Helpers -/

private theorem matchGprList_elim : ∀ (n : Nat) (args : List Val)
    (k : List (BitVec 64) → SepProp) (F Q : SepProp),
    (∀ xs : List (BitVec 64), xs.length = n → args = xs.map (Val.int .w64) → (k xs ∗ F) ⊢ Q) →
    (matchGprList n args k ∗ F) ⊢ Q
  | 0, [], _, _, _, h => h [] rfl rfl
  | n + 1, .int .w64 v :: rest, k, F, Q, h =>
      matchGprList_elim n rest (fun vs => k (v :: vs)) F Q fun vs hlen hEq => by
        subst hEq; exact h (v :: vs) (by simp [hlen]) rfl
  | 0, _ :: _, _, _, _, _ | _ + 1, [], _, _, _, _ | _ + 1, .int .w8 _ :: _, _, _, _, _
  | _ + 1, .int .w16 _ :: _, _, _, _, _ | _ + 1, .int .w32 _ :: _, _, _, _, _
  | _ + 1, .v128 _ :: _, _, _, _, _ | _ + 1, .bool _ :: _, _, _, _, _ =>
      pure_sepConj_elim_left False.elim

private theorem shl32_ashr32_zext64_eq_sext64 (w : BitVec 32) :
    ((w.zeroExtend 64) <<< (32 : Nat)).sshiftRight 32 = w.signExtend 64 := by
  bv_solve

private theorem trunc32_sext64 (w : BitVec 32) :
    (w.signExtend 64).truncate 32 = w := by
  bv_solve

private theorem slt_zero_false_of_lt_maxOpenFds {w : BitVec 32}
    (h : (w.zeroExtend 64).toNat < FsState.maxOpenFds) :
    w.slt 0#32 = false := by
  have hM : FsState.maxOpenFds = 1024 := rfl
  have hW : w.toNat < 2 ^ 31 := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at h
    omega
  rw [BitVec.slt_eq_decide]
  simp only [decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toNat_zero]
  split <;> omega

private theorem sepNoTpidr_ptsToU32 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    SepNoTpidr (ptsToU32 addr dq v) := by
  unfold ptsToU32; infer_instance

/-! ## 2. `__stdio_seek` (ProofLib V5 `MidProg` + Template Transport) -/

public section

/-- Loaded code atoms for `__stdio_seek` (`atom`) + `__lseek` (`lseekCtx`). -/
@[expose] def stdioSeekCtx (atom : CodeAtom) (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded atom pl ∗
  Interactive.lseekCtx pl

instance instSepPersistentStdioSeekCtx (atom : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (stdioSeekCtx atom pl) := by
  unfold stdioSeekCtx; infer_instance

/-- Placement hypotheses for `__stdio_seek` (`atom`) tail-calling `"__lseek"`. -/
@[expose] def StdioSeekPlacement (atom : CodeAtom) (pl : LinkPlacement) : Prop :=
  pl.symAddr "__stdio_seek" = pl.atomAddr atom.id ∧
  Interactive.LseekInternalPlacement pl ∧
  pl.veneerAt atom.id 0x04 = none

theorem StdioSeekPlacement.lseekPlacement {atom : CodeAtom} {pl : LinkPlacement}
    (h : StdioSeekPlacement atom pl) :
    Interactive.LseekInternalPlacement pl := h.2.1

/-- Canonical ProofLib V5 (`MidProg`) proof of `stdioSeekCanonAtom` delegating to any
    `__lseek` contract depending on `(x0, x1, x2) → x0`. -/
theorem stdio_seek_generic_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dqFd : Dfrac} {fdW32 : BitVec 32}
    {lseekSpec : AbiSpec}
    (hCode : ctx ⊢ CodeAtomLoaded stdioSeekCanonAtom pl)
    (hven04 : pl.veneerAt stdioSeekCanonAtom.id 0x04 = none)
    (hlseek : AbiCallOk onExit (pl.symAddr "__lseek") ctx lseekSpec)
    (hpre : ∀ rb : MachineRegs,
      lseekSpec.pre (CallSig.regsOfVals (CallSig.c 3 1 lseekSpec.stackNeed .sysv).argLocs
        ((CallSig.c 3 1 lseekSpec.stackNeed .sysv).readArgs rb)) = lseekSpec.pre rb := by intro _; rfl)
    (hpost : ∀ rb rb' : MachineRegs,
      lseekSpec.post
        (CallSig.regsOfVals (CallSig.c 3 1 lseekSpec.stackNeed .sysv).argLocs
          ((CallSig.c 3 1 lseekSpec.stackNeed .sysv).readArgs rb))
        (CallSig.regsOfVals (CallSig.c 3 1 lseekSpec.stackNeed .sysv).retLocs
          ((CallSig.c 3 1 lseekSpec.stackNeed .sysv).readRets rb')) = lseekSpec.post rb rb' := by
        intro _ _; rfl) :
    AbiCallOk onExit (pl.atomAddr stdioSeekCanonAtom.id) ctx
      { stackNeed := lseekSpec.stackNeed
        pre := fun rb =>
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          lseekSpec.pre { rb with x0 := fdW32.zeroExtend 64 }
        post := fun rb rb' =>
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          lseekSpec.post { rb with x0 := fdW32.zeroExtend 64 } rb' } := by
  have hVen : ctx ⊢ AtomVeneersLoaded stdioSeekCanonAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _; simp only [stdioSeekCanonAtom, List.mem_singleton] at hr; subst hr; exact hven04
  let sig3 : CallSig := CallSig.c 3 1 lseekSpec.stackNeed .sysv
  let lseekPreFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2] => lseekSpec.pre (CallSig.regsOfVals sig3.argLocs [.gpr x0, .gpr x1, .gpr x2])
    | _ => ⌜False⌝
  let lseekPostFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [x0, x1, x2], [r0] =>
        lseekSpec.post (CallSig.regsOfVals sig3.argLocs [.gpr x0, .gpr x1, .gpr x2])
          (CallSig.regsOfVals sig3.retLocs [.gpr r0])
    | _, _ => ⌜False⌝
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__lseek" | _ => pl.atomAddr stdioSeekCanonAtom.id
  let stackOf : SymId → Nat := fun _ => lseekSpec.stackNeed
  let lseekV4 := mkV4GprSpec 1 3 1 lseekPreFn lseekPostFn
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr stdioSeek_ccTable).withCall 0 1 lseekV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr stdioSeek_ccTable stackOf)
      rfl (Nat.le_refl lseekSpec.stackNeed)
      (fun rb => by
        dsimp only [aapcs64GprVals, lseekPreFn]
        change lseekSpec.pre (CallSig.regsOfVals sig3.argLocs (sig3.readArgs rb)) ⊢ lseekSpec.pre rb
        rw [hpre rb]; exact Entails.refl _)
      (fun rb rb' => by
        dsimp only [aapcs64GprVals, lseekPostFn]
        change lseekSpec.post rb rb' ⊢
          lseekSpec.post (CallSig.regsOfVals sig3.argLocs (sig3.readArgs rb))
            (CallSig.regsOfVals sig3.retLocs (sig3.readRets rb'))
        rw [hpost rb rb']; exact Entails.refl _)
      hlseek
  let P : MidProg := MidProg.add MidProg.empty 1 { fn := stdioSeek_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    have hLow := (stdioSeek_lowerSoundWith onExit pl ctx envCtx lseekSpec.stackNeed
      (fun _ => lseekSpec.stackNeed) hCode hVen
      (fun _ _ => Nat.le_refl _) ?_).forget
    · change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdioSeekCanonAtom.id) ctx envCtx
        stdioSeek_cc lseekSpec.stackNeed .sysv stdioSeek_l2
      simpa [stdioSeek_hints] using hLow
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [stdioSeek_hints, List.mem_singleton] at hMem; subst hMem
      have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "__lseek") (V4CallSpec.toCallSpec sig spec) at hFn
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl lseekSpec.stackNeed)
    (fun xs => match xs with
      | [x0, x1, x2] => ptsToU32 (x0 + 0x78#64) dqFd fdW32 ∗ lseekPreFn [fdW32.zeroExtend 64, x1, x2]
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [x0, x1, x2], [r0] =>
          ptsToU32 (x0 + 0x78#64) dqFd fdW32 ∗ lseekPostFn [fdW32.zeroExtend 64, x1, x2] [r0]
      | _, _ => ⌜False⌝)
    (fun rb => by
      dsimp only [aapcs64GprVals, lseekPreFn]
      have hEq := hpre { rb with x0 := fdW32.zeroExtend 64 }
      refine sepConj_mono_right _ ?_
      change lseekSpec.pre { rb with x0 := fdW32.zeroExtend 64 } ⊢
        lseekSpec.pre (CallSig.regsOfVals sig3.argLocs (sig3.readArgs { rb with x0 := fdW32.zeroExtend 64 }))
      rw [hEq]; exact Entails.refl _)
    (fun rb rb' => by
      dsimp only [aapcs64GprVals, lseekPostFn]
      have hEq := hpost { rb with x0 := fdW32.zeroExtend 64 } rb'
      refine sepConj_mono_right _ ?_
      change lseekSpec.post
          (CallSig.regsOfVals sig3.argLocs (sig3.readArgs { rb with x0 := fdW32.zeroExtend 64 }))
          (CallSig.regsOfVals sig3.retLocs (sig3.readRets rb')) ⊢
        lseekSpec.post { rb with x0 := fdW32.zeroExtend 64 } rb'
      rw [hEq]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  dsimp only []
  prog_inline; intro ab _; prog_steps
  refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
    (preFn := lseekPreFn) (postFn := lseekPostFn)
    (xs := [fdW32.zeroExtend 64, x1, x2]) (F := ptsToU32 (x0 + 0x78#64) dqFd fdW32) (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
    (by simp [envGetList]) rfl (by sep_perm) ?_
  intro r0
  dsimp only [matchGprList]
  exact by sep_perm

/-- Template-transported ProofLib V5 proof of `__stdio_seek` for any matching `CodeAtom`. -/
theorem stdio_seek_generic_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {dqFd : Dfrac} {fdW32 : BitVec 32}
    {lseekSpec : AbiSpec}
    (hpl : StdioSeekPlacement atom pl)
    (hlseek : AbiCallOk onExit (pl.symAddr "__lseek") (Interactive.lseekCtx pl) lseekSpec)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioSeekCanonAtom atom = true := by decide)
    (hpre : ∀ rb : MachineRegs,
      lseekSpec.pre (CallSig.regsOfVals (CallSig.c 3 1 lseekSpec.stackNeed .sysv).argLocs
        ((CallSig.c 3 1 lseekSpec.stackNeed .sysv).readArgs rb)) = lseekSpec.pre rb := by intro _; rfl)
    (hpost : ∀ rb rb' : MachineRegs,
      lseekSpec.post
        (CallSig.regsOfVals (CallSig.c 3 1 lseekSpec.stackNeed .sysv).argLocs
          ((CallSig.c 3 1 lseekSpec.stackNeed .sysv).readArgs rb))
        (CallSig.regsOfVals (CallSig.c 3 1 lseekSpec.stackNeed .sysv).retLocs
          ((CallSig.c 3 1 lseekSpec.stackNeed .sysv).readRets rb')) = lseekSpec.post rb rb' := by
        intro _ _; rfl) :
    AbiCallOk onExit (pl.symAddr "__stdio_seek") (stdioSeekCtx atom pl)
      { stackNeed := lseekSpec.stackNeed
        pre := fun rb =>
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          lseekSpec.pre { rb with x0 := fdW32.zeroExtend 64 }
        post := fun rb rb' =>
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          lseekSpec.post { rb with x0 := fdW32.zeroExtend 64 } rb' } := by
  rcases hpl with ⟨hsym, _, hven04⟩
  let pl' := Extra.remapAtomPlacement (fun _ => atom.id) pl
  have hAddr : pl'.atomAddr stdioSeekCanonAtom.id = pl.atomAddr atom.id :=
    Extra.remapAtomPlacement_atomAddr hMatch
  have hCode' : stdioSeekCtx atom pl ⊢ CodeAtomLoaded stdioSeekCanonAtom pl' :=
    Entails.trans (sepConj_elim_left _ _) (Extra.codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hven04' : pl'.veneerAt stdioSeekCanonAtom.id 0x04 = none := by
    rw [Extra.remapAtomPlacement_veneerAt hMatch]; exact hven04
  have hlseek' : AbiCallOk onExit (pl'.symAddr "__lseek") (stdioSeekCtx atom pl) lseekSpec :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) hlseek
  rw [hsym, ← hAddr]
  exact stdio_seek_generic_canon_ok hCode' hven04' hlseek' hpre hpost

/-! ### Concrete `__stdio_seek` Instantiations (All 7 Cases) -/

theorem stdio_seek_espipe_0_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} (dqFd : Dfrac)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : StdioSeekPlacement atom pl)
    (allBytes : Option (List (BitVec 8)) := none)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioSeekCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__stdio_seek") (stdioSeekCtx atom pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜(closed &&& 1#3) = 0#3 ∧ (kIn = .pipe ∨ kIn = .tty)⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          ErrnoOwn ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes
        post := fun rb rb' =>
          ⌜rb'.x0 = -1#64⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          ErrnoOwn ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes } := by
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ (fun _ _ => by dsimp only; sep_perm)
    (stdio_seek_generic_codeAtom_sym_ok (dqFd := dqFd) (fdW32 := 0#32) hpl
      (lseek_stdio_espipe_0_internal_sym_ok pos avail queue kIn kOut kErr closed hpl.lseekPlacement allBytes)
      hMatch)
  intro rb; dsimp only
  refine pure_sepConj_elim_left fun ⟨hopen, hnotreg⟩ => ?_
  exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, hopen, hnotreg⟩ (Entails.refl _))

theorem stdio_seek_regfile_cur_0_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} (dqFd : Dfrac)
    (pos off : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : StdioSeekPlacement atom pl)
    (allBytes : Option (List (BitVec 8)) := none)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioSeekCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__stdio_seek") (stdioSeekCtx atom pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜(closed &&& 1#3) = 0#3 ∧ rb.x2.truncate 32 = SEEK_CUR_W32 ∧
            rb.x1.toInt = (off : Int) ∧ off ≤ avail.length + queue.flatten.length ∧
            pos + off < FS_SAFE_MAX_FILESIZE⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          stdinInteractive pos avail queue .regFile kOut kErr closed allBytes
        post := fun rb rb' =>
          ⌜rb'.x0 = BitVec.ofNat 64 (pos + off)⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          stdinInteractive (pos + off) ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes } := by
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ (fun _ _ => by dsimp only; sep_perm)
    (stdio_seek_generic_codeAtom_sym_ok (dqFd := dqFd) (fdW32 := 0#32) hpl
      (lseek_stdio_regfile_cur_0_internal_sym_ok pos off avail queue kOut kErr closed hpl.lseekPlacement allBytes)
      hMatch)
  intro rb; dsimp only
  refine pure_sepConj_elim_left fun ⟨hopen, hwhence, hoff, hinb, hsafe⟩ => ?_
  exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, hopen, hwhence, hoff, hinb, hsafe⟩ (Entails.refl _))

theorem stdio_seek_regfile_cur_0_back_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} (dqFd : Dfrac)
    (pos off : Nat) (avail allBytes : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : StdioSeekPlacement atom pl)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioSeekCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__stdio_seek") (stdioSeekCtx atom pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜(closed &&& 1#3) = 0#3 ∧ rb.x2.truncate 32 = SEEK_CUR_W32 ∧
            rb.x1.toInt = -(off : Int) ∧ off ≤ pos ∧ pos < FS_SAFE_MAX_FILESIZE⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          stdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes)
        post := fun rb rb' =>
          ⌜rb'.x0 = BitVec.ofNat 64 (pos - off)⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          stdinInteractive (pos - off) (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes) } := by
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ (fun _ _ => by dsimp only; sep_perm)
    (stdio_seek_generic_codeAtom_sym_ok (dqFd := dqFd) (fdW32 := 0#32) hpl
      (lseek_stdio_regfile_cur_0_back_internal_sym_ok pos off avail allBytes queue kOut kErr closed hpl.lseekPlacement)
      hMatch)
  intro rb; dsimp only
  refine pure_sepConj_elim_left fun ⟨hopen, hwhence, hoff, hinb, hsafe⟩ => ?_
  exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, hopen, hwhence, hoff, hinb, hsafe⟩ (Entails.refl _))

theorem stdio_seek_file_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} (dqFd dqFs : Dfrac) (fdW32 : BitVec 32)
    (desc : FdEntry) (tree : FsTree) (base : Nat)
    (hpl : StdioSeekPlacement atom pl)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioSeekCanonAtom atom = true := by decide) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    AbiCallOk onExit (pl.symAddr "__stdio_seek") (stdioSeekCtx atom pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧ desc.kind = .localFile ∧
            lseekBaseOffset tree desc (rb.x2.truncate 32) = some base ∧
            0 ≤ (base : Int) + rb.x1.toInt ∧
            (base : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          fdOwn fd .full desc ∗ fsTreeOwn dqFs tree
        post := fun rb rb' =>
          let newPos := ((base : Int) + rb.x1.toInt).toNat
          ⌜rb'.x0 = BitVec.ofNat 64 newPos⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          fdOwn fd .full { desc with offset := newPos } ∗ fsTreeOwn dqFs tree } := by
  intro fd
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ (fun _ _ => by dsimp only; sep_perm)
    (stdio_seek_generic_codeAtom_sym_ok (dqFd := dqFd) (fdW32 := fdW32) hpl
      (lseek_file_internal_sym_ok fd dqFs desc tree base hpl.lseekPlacement) hMatch)
  intro rb; dsimp only
  refine pure_sepConj_elim_left fun ⟨hpos, hlt, hkind, hbase, hnn, hmax⟩ => ?_
  exact sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by simp [fd], hpos, hlt, hkind, hbase, hnn, hmax⟩ (Entails.refl _))

theorem stdio_seek_dir_set_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} (dqFd : Dfrac) (fdW32 : BitVec 32) (desc : FdEntry)
    (hpl : StdioSeekPlacement atom pl)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioSeekCanonAtom atom = true := by decide) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    AbiCallOk onExit (pl.symAddr "__stdio_seek") (stdioSeekCtx atom pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜fd.toNat < 2 ^ 31 ∧ desc.kind = .localDir ∧
            rb.x2.truncate 32 = SEEK_SET_W32 ∧ rb.x1.toNat < 2 ^ 63⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ fdOwn fd .full desc
        post := fun rb rb' =>
          ⌜rb'.x0 = BitVec.ofNat 64 rb.x1.toNat⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          fdOwn fd .full
            { desc with
              offset := rb.x1.toNat
              dirSnapshot := if rb.x1.toNat == 0 then none else desc.dirSnapshot } } := by
  intro fd
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ (fun _ _ => by dsimp only; sep_perm)
    (stdio_seek_generic_codeAtom_sym_ok (dqFd := dqFd) (fdW32 := fdW32) hpl
      (lseek_dir_set_internal_sym_ok fd desc hpl.lseekPlacement) hMatch)
  intro rb; dsimp only
  refine pure_sepConj_elim_left fun ⟨hlt, hkind, hwhence, hoff⟩ => ?_
  exact sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by simp [fd], hlt, hkind, hwhence, hoff⟩ (Entails.refl _))

theorem stdio_seek_dir_cur_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} (dqFd : Dfrac) (fdW32 : BitVec 32) (desc : FdEntry)
    (hpl : StdioSeekPlacement atom pl)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioSeekCanonAtom atom = true := by decide) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    AbiCallOk onExit (pl.symAddr "__stdio_seek") (stdioSeekCtx atom pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜fd.toNat < 2 ^ 31 ∧ desc.kind = .localDir ∧
            rb.x2.truncate 32 = SEEK_CUR_W32 ∧
            0 ≤ (desc.offset : Int) + rb.x1.toInt ∧
            (desc.offset : Int) + rb.x1.toInt < (2 ^ 63 : Int)⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ fdOwn fd .full desc
        post := fun rb rb' =>
          let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
          ⌜rb'.x0 = BitVec.ofNat 64 newPos⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          fdOwn fd .full
            { desc with
              offset := newPos
              dirSnapshot := if newPos == 0 then none else desc.dirSnapshot } } := by
  intro fd
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ (fun _ _ => by dsimp only; sep_perm)
    (stdio_seek_generic_codeAtom_sym_ok (dqFd := dqFd) (fdW32 := fdW32) hpl
      (lseek_dir_cur_internal_sym_ok fd desc hpl.lseekPlacement) hMatch)
  intro rb; dsimp only
  refine pure_sepConj_elim_left fun ⟨hlt, hkind, hwhence, hnn, hmax⟩ => ?_
  exact sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by simp [fd], hlt, hkind, hwhence, hnn, hmax⟩ (Entails.refl _))

theorem stdio_seek_dir_einval_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} (dqFd dqFdOwn : Dfrac) (fdW32 : BitVec 32) (desc : FdEntry)
    (hpl : StdioSeekPlacement atom pl)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioSeekCanonAtom atom = true := by decide) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    AbiCallOk onExit (pl.symAddr "__stdio_seek") (stdioSeekCtx atom pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜fd.toNat < 2 ^ 31 ∧ desc.kind = .localDir ∧
            ((rb.x2.truncate 32 = SEEK_SET_W32 ∧ rb.x1.toInt < 0) ∨
             (rb.x2.truncate 32 = SEEK_CUR_W32 ∧
               ((desc.offset : Int) + rb.x1.toInt < 0 ∨
                (desc.offset : Int) + rb.x1.toInt ≥ 2 ^ 63)) ∨
             (rb.x2.truncate 32 ≠ 0#32 ∧ rb.x2.truncate 32 ≠ 1#32 ∧
              rb.x2.truncate 32 ≠ 2#32 ∧ rb.x2.truncate 32 ≠ 3#32 ∧
              rb.x2.truncate 32 ≠ 4#32))⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ErrnoOwn ∗ fdOwn fd dqFdOwn desc
        post := fun rb rb' =>
          ⌜rb'.x0 = -1#64⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ErrnoOwn ∗ fdOwn fd dqFdOwn desc } := by
  intro fd
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ (fun _ _ => by dsimp only; sep_perm)
    (stdio_seek_generic_codeAtom_sym_ok (dqFd := dqFd) (fdW32 := fdW32) hpl
      (lseek_dir_einval_internal_sym_ok fd dqFdOwn desc hpl.lseekPlacement) hMatch)
  intro rb; dsimp only
  refine pure_sepConj_elim_left fun ⟨hlt, hkind, hbad⟩ => ?_
  exact sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by simp [fd], hlt, hkind, hbad⟩ (Entails.refl _))

end -- public section

/-! ## 3. `__stdio_close` (ProofLib V5 `MuslAtomBridge` + Template Transport) -/

private theorem stdio_close_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded stdioCloseCanonAtom pl)
    (hndef_aio : pl.isUndefWeakTarget (.sym "__aio_close" true) = false)
    (hven0c : pl.veneerAt stdioCloseCanonAtom.id 0x0c = none)
    (hven1c : pl.veneerAt stdioCloseCanonAtom.id 0x1c = none)
    (hCallAio : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aio_close")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) spec))
    (hCallRet : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hSvc : ∀ (spec : V4CallSpec SepProp), envCtx.calls 2 5 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0] [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr stdioCloseCanonAtom.id) ctx envCtx cc1_1
      48 .sysv stdioClose_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded stdioCloseCanonAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    simp only [stdioCloseCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hven0c
    · exact hven1c
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit stdioCloseCanonAtom pl ctx
    muslCcTable cc1_1 stdioClose_hints stdioClose_l1 envCtx
    rfl (fun _ h => h) hCode hVen stdioClose_cert1
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [stdioClose_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · have hCcEq : calleeCc = cc1_1 := by
          have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl
          rw [hLk] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        have hSigEq : sig = CallSig.c 1 1 0 .sysv := Option.some.inj hSig.symm
        subst hSigEq
        exact ⟨hndef_aio, by simpa [LinkPlacement.resolveTarget] using hCallAio spec hCall⟩
      · have hCcEq : calleeCc = cc1_1 := by
          have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl
          rw [hLk] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        have hSigEq : sig = CallSig.c 1 1 32 .sysv := Option.some.inj hSig.symm
        subst hSigEq
        exact ⟨by simp [LinkPlacement.isUndefWeakTarget],
          by simpa [LinkPlacement.resolveTarget] using hCallRet spec hCall⟩)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rb tp0 hAl
      simp only [stdioClose_hints, List.mem_singleton] at hMem; subst hMem
      exact hSvc spec hCall pc0 rb tp0 hAl)
    (hSvcExiting := by
      intro desc _ hMem hExit
      simp only [stdioClose_hints, List.mem_singleton] at hMem; subst hMem; cases hExit)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdioClose_l2 stdioClose_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdioClose_l1 stdioClose_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      stdioClose_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := stdioClose_l1) rfl (Entails.refl _) hRef hLower1

private def aioCloseV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 1 (fun _ => emp) (fun xs rs => match xs, rs with | [x0], [r0] => ⌜r0 = x0⌝ | _, _ => ⌜False⌝)

private def syscallRetOkV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 1
    (fun xs => match xs with | [x0] => ⌜x0 < syscallErrThreshold⌝ | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [x0], [r0] => ⌜r0 = x0⌝ | _, _ => ⌜False⌝)

private def closeFixedPreFn (rb0 : MachineRegs) (dqFd : Dfrac) (fdW32 : BitVec 32)
    (φ : Prop) (P : SepProp) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = rb0.x0 ∧ φ⌝ ∗ ptsToU32 (x0 + 0x78#64) dqFd fdW32 ∗ P
  | _ => ⌜False⌝

private def closeFixedPostFn (rb0 : MachineRegs) (dqFd : Dfrac) (fdW32 : BitVec 32)
    (Q : SepProp) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ Q
  | _, _ => ⌜False⌝

private def closeSvcPreFn (fdW32 : BitVec 32) (φ : Prop) (P : SepProp) : List (BitVec 64) → SepProp
  | [x8, x0] => ⌜x8 = SYS_CLOSE ∧ x0 = fdW32.signExtend 64 ∧ φ⌝ ∗ P
  | _ => ⌜False⌝

private def closeSvcPostFn (Q : SepProp) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = 0#64⌝ ∗ Q
  | _, _ => ⌜False⌝

private theorem stdio_close_fixed_canon_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (rb0 : MachineRegs) (dqFd : Dfrac) (fdW32 : BitVec 32) (φ : Prop) (P Q : SepProp)
    [SepNoTpidr P] [SepNoTpidr Q]
    (hCode : ctx ⊢ CodeAtomLoaded stdioCloseCanonAtom pl)
    (hndef_aio : pl.isUndefWeakTarget (.sym "__aio_close" true) = false)
    (hven0c : pl.veneerAt stdioCloseCanonAtom.id 0x0c = none)
    (hven1c : pl.veneerAt stdioCloseCanonAtom.id 0x1c = none)
    (haio : AbiCallOk onExit (pl.symAddr "__aio_close") ctx Interactive.aioCloseSpec)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs),
      pc.toNat % 4 = 0 → φ →
      rSvc.x8 = SYS_CLOSE →
      rSvc.x0 = fdW32.signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := 0#64 } ∗ Q))) :
    AbiCallOk onExit (pl.atomAddr stdioCloseCanonAtom.id) ctx
      { stackNeed := 48
        pre := fun rb => ⌜rb.x0 = rb0.x0 ∧ φ⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ P
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ Q } := by
  let svcV4 : V4CallSpec SepProp :=
    mkV4GprSpec 5 2 1 (closeSvcPreFn fdW32 φ P) (closeSvcPostFn Q)
  let topV4 : V4CallSpec SepProp :=
    mkV4GprSpec 3 1 1 (closeFixedPreFn rb0 dqFd fdW32 φ P) (closeFixedPostFn rb0 dqFd fdW32 Q)
  haveI : ∀ addr, SepNoTpidr (ptsToU32 addr dqFd fdW32) := fun a => sepNoTpidr_ptsToU32 a dqFd fdW32
  haveI : ∀ xs, SepNoTpidr (closeFixedPreFn rb0 dqFd fdW32 φ P xs) := by
    intro xs; rcases xs with _ | ⟨_, _ | _⟩
    all_goals dsimp [closeFixedPreFn]; infer_instance
  haveI : ∀ xs rs, SepNoTpidr (closeFixedPostFn rb0 dqFd fdW32 Q xs rs) := by
    intro xs rs; rcases xs with _ | ⟨_, _ | _⟩ <;> rcases rs with _ | ⟨_, _ | _⟩
    all_goals dsimp [closeFixedPostFn]; infer_instance
  let envCtx : Arm64EnvCtx :=
    (((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 3 aioCloseV4Spec).withCall
      1 3 syscallRetOkV4Spec).withCall 2 5 svcV4
  have hLower : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr stdioCloseCanonAtom.id) ctx envCtx
      cc1_1 48 .sysv stdioClose_l2 := by
    refine stdio_close_lower_l2 pl ctx envCtx hCode hndef_aio hven0c hven1c ?_ ?_ ?_
    · intro spec hCall
      rcases hCall with ⟨h2, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, rfl⟩ | hEmpty
      · cases h2
      · cases h1
      · exact abiCallOk_seam_fnSpecAt (callConvToCallSig?_cc1_1 0) (Nat.le_refl 0)
          (fun _ => by dsimp only [aioCloseV4Spec, mkV4GprSpec, matchGprList,
            readCallConvArgs, cc1_1, aapcs64CallConv, Interactive.aioCloseSpec]; exact Entails.refl _)
          (fun _ _ => by dsimp only [aioCloseV4Spec, mkV4GprSpec, matchGprList,
            readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, Interactive.aioCloseSpec]; exact Entails.refl _)
          haio
      · cases hEmpty
    · intro spec hCall
      rcases hCall with ⟨h2, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _, _⟩ | hEmpty
      · cases h2
      · exact abiCallOk_seam_fnSpecAt (callConvToCallSig?_cc1_1 32) (Nat.le_refl 32)
          (fun _ => by dsimp only [syscallRetOkV4Spec, mkV4GprSpec, matchGprList,
            readCallConvArgs, cc1_1, aapcs64CallConv, syscallRetOkSpec]; exact Entails.refl _)
          (fun _ _ => by dsimp only [syscallRetOkV4Spec, mkV4GprSpec, matchGprList,
            readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, syscallRetOkSpec]; exact Entails.refl _)
          hret
      · cases h0
      · cases hEmpty
    · intro spec hCall pc0 rSvc tp0 hAlign
      rcases hCall with ⟨_, _, rfl⟩ | ⟨h1, _, _⟩ | ⟨h0, _, _⟩ | hEmpty
      · dsimp only [svcV4, mkV4GprSpec, matchGprList, closeSvcPreFn, closeSvcPostFn]
        refine Reaches.mono_pre (Entails.trans (sepConj_elim_right ctx _)
          (by sep_perm :
            (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗ tpidrOwn .discarded tp0 ∗
              (⌜rSvc.x8 = SYS_CLOSE ∧ rSvc.x0 = fdW32.signExtend 64 ∧ φ⌝ ∗ P)) ⊢
            (⌜rSvc.x8 = SYS_CLOSE ∧ rSvc.x0 = fdW32.signExtend 64 ∧ φ⌝ ∗
              ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P)) ∗
                tpidrOwn .discarded tp0)))) ?_
        refine Reaches.pure_left fun ⟨hx8, hx0, hφ⟩ => ?_
        refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
          (Reaches.frame (R := tpidrOwn .discarded tp0) (hsvc pc0 rSvc hAlign hφ hx8 hx0))
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        refine Entails.trans
          (by sep_perm :
            ((regsOwn { rSvc with x0 := 0#64 } ∗ Q) ∗ tpidrOwn .discarded tp0) ⊢
            (tpidrOwn .discarded tp0 ∗ (regsOwn { rSvc with x0 := 0#64 } ∗ Q)))
          (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ 0#64)
        exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
      · cases h1
      · cases h0
      · cases hEmpty
  have hAbi := abiCallOk_of_abiLowerSoundTermTpidr (spec := topV4) hLower ?_
  · refine AbiCallOk.conseq (Nat.le_refl 48) ?_ ?_ hAbi
    · intro rb; simp only [V4CallSpec.toAbiSpec, topV4, mkV4GprSpec,
        readCallConvArgs, cc1_1, aapcs64CallConv]; exact Entails.refl _
    · intro _ _; simp only [V4CallSpec.toAbiSpec, topV4, mkV4GprSpec,
        readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv]; exact Entails.refl _
  · intro tp args ab
    refine matchGprList_elim 1 args _ _ _ fun xs hLen hArgs => ?_; subst hArgs
    rcases xs with _ | ⟨a0, _ | _⟩ <;> simp at hLen
    dsimp only [allocaRes, allocaResAux, closeFixedPreFn, stdioClose_l2]
    refine Entails.trans (Entails.of_eq (sepConj_emp _))
      (pure_sepConj_elim_left fun ⟨ha0, hφ⟩ => ?_)
    subst ha0
    prog_enter; prog_steps
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
          (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)))
      (argBvs := [fdW32.zeroExtend 64])
      (hArgs := by simp [envGetList, envGet])
      (hLen := rfl) (F := ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ P)
      (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (Entails.refl _)) ?_
    intro rAio
    refine pure_sepConj_elim_left fun hrAio => ?_
    rcases hrAio with rfl; prog_steps
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (argBvs := [SYS_CLOSE, fdW32.signExtend 64])
      (hArgs := by simp [envGetList, envGet, shl32_ashr32_zext64_eq_sext64, SYS_CLOSE])
      (hLen := rfl) (F := ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32)
      (Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hφ⟩ (Entails.refl _)))) ?_
    intro rSvcRet
    refine Entails.trans (by sep_perm : ((⌜rSvcRet = 0#64⌝ ∗ Q) ∗ ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32) ⊢
      (⌜rSvcRet = 0#64⌝ ∗ (ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ Q)))
      (pure_sepConj_elim_left fun hrSvc => ?_)
    rcases hrSvc with rfl
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
      (argBvs := [0#64])
      (hArgs := by simp [envGetList, envGet])
      (hLen := rfl) (F := ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ Q)
      (pure_sepConj_intro_left (by decide) (Entails.refl _)) ?_
    intro rFinal
    refine pure_sepConj_elim_left fun hrFinal => ?_
    rcases hrFinal with rfl; prog_steps
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [allocaResAux, topV4, mkV4GprSpec, matchGprList, closeFixedPostFn]
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (by sep_perm) (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))))

public section

/-- Loaded code atoms for `__stdio_close` (`atom`), dummy `__aio_close` (`aioAtom`),
    and `__syscall_ret`. -/
@[expose] def stdioCloseCtx (atom aioAtom : CodeAtom) (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded atom pl ∗
  Interactive.aioCloseCodeAtomCtx aioAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentStdioCloseCtx (atom aioAtom : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (stdioCloseCtx atom aioAtom pl) := by
  unfold stdioCloseCtx; infer_instance

/-- Placement hypotheses for `__stdio_close` (`atom`) + dummy `__aio_close` (`aioAtom`) +
    `__syscall_ret`. -/
@[expose] def StdioClosePlacement (atom aioAtom : CodeAtom) (pl : LinkPlacement) : Prop :=
  pl.symAddr "__stdio_close" = pl.atomAddr atom.id ∧
  Interactive.AioCloseCodeAtomPlacement aioAtom pl ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.isUndefWeakTarget (.sym "__aio_close" true) = false ∧
  pl.veneerAt atom.id 0x0c = none ∧
  pl.veneerAt atom.id 0x1c = none

/-- Canonical ProofLib V5 proof of `stdioCloseCanonAtom` over any `SYS_close` (`57`)
    non-error (`0#64`) transition. -/
theorem stdio_close_generic_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dqFd : Dfrac} {fdW32 : BitVec 32}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hCode : ctx ⊢ CodeAtomLoaded stdioCloseCanonAtom pl)
    (hndef_aio : pl.isUndefWeakTarget (.sym "__aio_close" true) = false)
    (hven0c : pl.veneerAt stdioCloseCanonAtom.id 0x0c = none)
    (hven1c : pl.veneerAt stdioCloseCanonAtom.id 0x1c = none)
    (haio : AbiCallOk onExit (pl.symAddr "__aio_close") ctx Interactive.aioCloseSpec)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb →
      rSvc.x8 = SYS_CLOSE →
      rSvc.x0 = fdW32.signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := 0#64 } ∗ Q rb))) :
    AbiCallOk onExit (pl.atomAddr stdioCloseCanonAtom.id) ctx
      { stackNeed := 48
        pre := fun rb =>
          ⌜Φ rb⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ P rb
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ Q rb } := by
  rw [AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  have hFix := stdio_close_fixed_canon_ok pl ctx rb0 dqFd fdW32 (Φ rb0) (P rb0) (Q rb0)
    hCode hndef_aio hven0c hven1c haio hret (fun pc rSvc => hsvc pc rb0 rSvc)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine pure_sepConj_elim_left fun hφ => ?_
  exact pure_sepConj_intro_left ⟨rfl, hφ⟩ (Entails.refl _)

/-- Template-transported ProofLib V5 proof of `__stdio_close` for any matching `atom` and dummy
    `__aio_close` `aioAtom`. -/
theorem stdio_close_generic_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom aioAtom : CodeAtom}
    {dqFd : Dfrac} {fdW32 : BitVec 32}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : StdioClosePlacement atom aioAtom pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb →
      rSvc.x8 = SYS_CLOSE →
      rSvc.x0 = fdW32.signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := 0#64 } ∗ Q rb)))
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioCloseCanonAtom atom = true := by decide)
    (hAioMatch : Extra.matchesNoRelocAtom aio_closeAtom aioAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__stdio_close") (stdioCloseCtx atom aioAtom pl)
      { stackNeed := 48
        pre := fun rb =>
          ⌜Φ rb⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ P rb
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ Q rb } := by
  rcases hpl with ⟨hsym, hpl_aio, hsym_ret, hndef_aio, hven0c, hven1c⟩
  let pl' := Extra.remapAtomPlacement (fun _ => atom.id) pl
  have hAddr : pl'.atomAddr stdioCloseCanonAtom.id = pl.atomAddr atom.id :=
    Extra.remapAtomPlacement_atomAddr hMatch
  have hCode' : stdioCloseCtx atom aioAtom pl ⊢ CodeAtomLoaded stdioCloseCanonAtom pl' :=
    Entails.trans (sepConj_elim_left _ _) (Extra.codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hven0c' : pl'.veneerAt stdioCloseCanonAtom.id 0x0c = none := by
    rw [Extra.remapAtomPlacement_veneerAt hMatch]; exact hven0c
  have hven1c' : pl'.veneerAt stdioCloseCanonAtom.id 0x1c = none := by
    rw [Extra.remapAtomPlacement_veneerAt hMatch]; exact hven1c
  have haio : AbiCallOk onExit (pl'.symAddr "__aio_close") (stdioCloseCtx atom aioAtom pl)
      Interactive.aioCloseSpec :=
    AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
      (Interactive.aio_close_codeAtom_sym_ok aioAtom hAioMatch hpl_aio)
  have hret : AbiCallOk onExit (pl'.symAddr "__syscall_ret") (stdioCloseCtx atom aioAtom pl)
      syscallRetOkSpec :=
    AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
      (syscall_ret_sym_fast_ok hsym_ret)
  rw [hsym, ← hAddr]
  exact stdio_close_generic_canon_ok hCode' hndef_aio hven0c' hven1c' haio hret hsvc

/-! ### Concrete `__stdio_close` Instantiations (All 4 Cases) -/

theorem stdio_close_stdio_0_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom aioAtom : CodeAtom} (dqFd : Dfrac)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : StdioClosePlacement atom aioAtom pl)
    (allBytes : Option (List (BitVec 8)) := none)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioCloseCanonAtom atom = true := by decide)
    (hAioMatch : Extra.matchesNoRelocAtom aio_closeAtom aioAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__stdio_close") (stdioCloseCtx atom aioAtom pl)
      { stackNeed := 48
        pre := fun rb =>
          ⌜(closed &&& 1#3) = 0#3⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          stdinInteractive pos avail queue kIn kOut kErr (closed ||| 1#3) allBytes } :=
  stdio_close_generic_codeAtom_sym_ok hpl
    (fun pc _ rSvc hAl hopen hx8 hx0 =>
      Reaches.step_sys_close_stdio_0 hAl hx8 (by rw [hx0]; decide) hopen allBytes)
    hMatch hAioMatch

theorem stdio_close_stdio_12_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom aioAtom : CodeAtom} (dqFd : Dfrac) (fdW32 : BitVec 32) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : StdioClosePlacement atom aioAtom pl)
    (allBytes : Option (List (BitVec 8)) := none)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioCloseCanonAtom atom = true := by decide)
    (hAioMatch : Extra.matchesNoRelocAtom aio_closeAtom aioAtom = true := by decide) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    AbiCallOk onExit (pl.symAddr "__stdio_close") (stdioCloseCtx atom aioAtom pl)
      { stackNeed := 48
        pre := fun rb =>
          ⌜(fd = 1#64 ∨ fd = 2#64) ∧ desc.kind = .stdio ∧ desc.accMode.canRead = false⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          (fdOwn fd .full desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          (stdinInteractive pos avail queue kIn kOut kErr (closed ||| (1#3 <<< fd.toNat)) allBytes ∗ channelTrace evs) } :=
  stdio_close_generic_codeAtom_sym_ok hpl
    (fun pc _ rSvc hAl ⟨hfd12, hkind, hnotread⟩ hx8 hx0 =>
      Reaches.step_sys_close_stdio_12 hAl hx8
        (by rw [hx0, trunc32_sext64]) hfd12 hkind hnotread allBytes)
    hMatch hAioMatch

theorem stdio_close_stdio_dup_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom aioAtom : CodeAtom} (dqFd : Dfrac) (fdW32 : BitVec 32) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : StdioClosePlacement atom aioAtom pl)
    (allBytes : Option (List (BitVec 8)) := none)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioCloseCanonAtom atom = true := by decide)
    (hAioMatch : Extra.matchesNoRelocAtom aio_closeAtom aioAtom = true := by decide) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    AbiCallOk onExit (pl.symAddr "__stdio_close") (stdioCloseCtx atom aioAtom pl)
      { stackNeed := 48
        pre := fun rb =>
          ⌜3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .stdio ∧
            (desc.accMode.canRead = true → desc.offset ≤ allBytes.elim pos List.length)⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          (fdOwn fd .full desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          (fdCredit 1 ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes) } :=
  stdio_close_generic_codeAtom_sym_ok hpl
    (fun pc _ rSvc hAl ⟨h3, hlt, hkind, _⟩ hx8 hx0 =>
      Reaches.step_sys_close_stdio_dup hAl hx8
        (by rw [hx0, trunc32_sext64]) ⟨h3, hlt⟩ hkind allBytes)
    hMatch hAioMatch

theorem stdio_close_file_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom aioAtom : CodeAtom} (dqFd : Dfrac) (fdW32 : BitVec 32) (desc : FdEntry)
    (hpl : StdioClosePlacement atom aioAtom pl)
    (hMatch : Extra.matchesCodeAtomTemplate (fun _ => atom.id) stdioCloseCanonAtom atom = true := by decide)
    (hAioMatch : Extra.matchesNoRelocAtom aio_closeAtom aioAtom = true := by decide) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    AbiCallOk onExit (pl.symAddr "__stdio_close") (stdioCloseCtx atom aioAtom pl)
      { stackNeed := 48
        pre := fun rb =>
          ⌜3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
            (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ fdOwn fd .full desc
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ fdCredit 1 } :=
  stdio_close_generic_codeAtom_sym_ok hpl
    (fun pc _ rSvc hAl ⟨h3, hlt, hkind⟩ hx8 hx0 =>
      Reaches.step_sys_close hAl hx8
        (by rw [hx0, trunc32_sext64]; exact slt_zero_false_of_lt_maxOpenFds hlt)
        (by rw [hx0, trunc32_sext64]) ⟨h3, hlt⟩ hkind)
    hMatch hAioMatch

end -- public section

end VerifiedLibraries.MuslRust.StdioHooks
