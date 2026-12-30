/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Verified `syscall(nr, a1..a6)` and Concrete Syscall Instantiations (`VerifiedLibraries.MuslRustX86.Proofs.Syscall`)

Proves:
1. Generic variadic `syscall(nr, a1, a2, a3, a4, a5, a6)` (`syscallAtom`) and concrete
   instantiations for `getrandom`, `clock_gettime`, `madvise`, `fcntl`, `ioctl`, `brk`, `ppoll`,
   and `sched_getaffinity`.
2. `sysconf(_SC_PAGESIZE = 30)` (`sysconfAtom`) returning `4096#64`.
3. `__stdio_exit()` (`stdio_exitAtom`) when `ofl_head = 0` and stdio pointers are null.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Local Step & Data-Atom Helpers -/

private theorem reaches_pure_mid {cfg : RunCfg} {pc : BitVec 64} {φ : Prop}
    {A B : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : φ → X86.Reaches cfg pc (A ∗ B) post) :
    X86.Reaches cfg pc (A ∗ ⌜φ⌝ ∗ B) post := by
  refine X86.Reaches.mono_pre ?_ (X86.reaches_pure_elim h)
  rw [← X86.sepConj_assoc, X86.sepConj_comm A ⌜φ⌝, X86.sepConj_assoc]
  exact X86.Entails.rfl

private theorem reclaim_ptsTo_pre {cfg : RunCfg} {pc addr : BitVec 64} {bs : List (BitVec 8)}
    {P F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hpre : P ⊢ X86.ptsTo addr .full bs ∗ F)
    (hk : X86.Reaches cfg pc (X86.ptsToUninit addr bs.length ∗ F) post) :
    X86.Reaches cfg pc P post :=
  X86.Reaches.bupd_left (X86.Entails.trans hpre
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit addr bs)) (X86.bupd_frame_r _ _))) hk

/-! ## 2. Placements, Code Bundles, & `FnSpec`s -/

public section

/-- Placement requirements for `syscall`, `sysconf`, and `__stdio_exit`. -/
structure MuslRustX86MiscPlacement (pl : LinkPlacement) : Prop where
  syscallRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId
  syscallRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false
  errnoAddr : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtomId
  errnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false
  libcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false
  lockAddr : pl.symAddr "__lock" = pl.atomAddr lockAtomId
  lockDef : pl.isUndefWeakTarget (.sym "__lock" false) = false
  unlockAddr : pl.symAddr "__unlock" = pl.atomAddr unlockAtomId
  unlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false
  oflLockAddr : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtomId
  oflLockDef : pl.isUndefWeakTarget (.sym "__ofl_lock" false) = false
  oflUnlockAddr : pl.symAddr "__ofl_unlock" = pl.atomAddr ofl_unlockAtomId
  oflUnlockDef : pl.isUndefWeakTarget (.sym "__ofl_unlock" false) = false
  stdinUsedDef : pl.isUndefWeakTarget (.sym "__stdin_used" true) = false
  stdoutUsedDef : pl.isUndefWeakTarget (.sym "__stdout_used" true) = false
  stderrUsedDef : pl.isUndefWeakTarget (.sym "__stderr_used" true) = false

/-- Code bundle for `syscall` (with `__syscall_ret` and `___errno_location`). -/
@[expose] def syscallCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded syscallAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
    CodeAtomLoaded errno_locationAtom pl

instance sepPersistent_syscallCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (syscallCodeBundle pl) := by
  unfold syscallCodeBundle; infer_instance

/-- Code + rodata bundle for `sysconf(_SC_PAGESIZE)`. -/
@[expose] def sysconfCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded sysconfAtom pl ∗ RODataAtomLoaded values_2934Atom pl ∗
    RODataAtomLoaded sysconf_sysconfAtom pl

instance sepPersistent_sysconfCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (sysconfCodeBundle pl) := by
  unfold sysconfCodeBundle; infer_instance

/-- Code bundle for `__stdio_exit`. -/
@[expose] def stdioExitCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded stdio_exitAtom pl ∗ CodeAtomLoaded close_fileAtom pl ∗
    CodeAtomLoaded ofl_lockAtom pl ∗ CodeAtomLoaded lockAtom pl

instance sepPersistent_stdioExitCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (stdioExitCodeBundle pl) := by
  unfold stdioExitCodeBundle; infer_instance

/-- `sysconf(_SC_PAGESIZE = 30)` returns `4096#64` (`0x1000`). -/
@[expose] def sysconfPagesizeFnSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 408
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 name :: _ => ⌜name.truncate 32 = 30#32⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0x1000#64]⌝ }

/-- `__stdio_exit()` when `ofl_head = 0` and `*__stdin_used = *__stdout_used = *__stderr_used = 0`. -/
@[expose] def stdioExitEmptyFnSpec (libcAddr oflHeadAddr stdinUsedAddr stdoutUsedAddr stderrUsedAddr : BitVec 64)
    (qOfl qIn qOut qErr : Dfrac) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun _ =>
        X86.ptsTo (libcAddr + 3#64) .discarded [0#8] ∗
        X86.ptsToU64 oflHeadAddr qOfl 0#64 ∗
        X86.ptsToU64 stdinUsedAddr qIn 0#64 ∗
        X86.ptsToU64 stdoutUsedAddr qOut 0#64 ∗
        X86.ptsToU64 stderrUsedAddr qErr 0#64
      post := fun _ _ =>
        X86.ptsTo (libcAddr + 3#64) .discarded [0#8] ∗
        X86.ptsToU64 oflHeadAddr qOfl 0#64 ∗
        X86.ptsToU64 stdinUsedAddr qIn 0#64 ∗
        X86.ptsToU64 stdoutUsedAddr qOut 0#64 ∗
        X86.ptsToU64 stderrUsedAddr qErr 0#64 }

end

/-! ## 3. Generic `syscall(nr, a1, a2, a3, a4, a5, a6)` Execution Lemma -/

public section

/-- Generic step lemma for `syscallAtom`: executes the 20-instruction prologue up to `syscall`
    at `base + 0x59`, delegates the kernel transition to `hsys`, calls `__syscall_ret` via `hret`,
    and restores `rbp`/`rsp`. Always reads the 7th SysV argument from `rsp + 8`. -/
theorem syscall_generic_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr arg6 : BitVec 64} {qArg6 : Dfrac} {cap : Nat}
    {P0 : X86.SepProp} {α : Type} {Q : α → X86.SepProp} {retVal : α → BitVec 64}
    {RetCode PostFin : X86.SepProp} {PostVal : α → X86.SepProp} {finalVal : α → BitVec 64}
    [X86.SepPersistent RetCode]
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 128 ≤ cap)
    (hRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.readReg64 .rax = rb.readReg64 .rdi →
      rbSys.readReg64 .rdi = rb.readReg64 .rsi →
      rbSys.readReg64 .rsi = rb.readReg64 .rdx →
      rbSys.readReg64 .rdx = rb.readReg64 .rcx →
      rbSys.readReg64 .r10 = rb.readReg64 .r8 →
      rbSys.readReg64 .r8 = rb.readReg64 .r9 →
      rbSys.readReg64 .r9 = arg6 →
      rbSys.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64 →
      rbSys.rflags.df = false →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr syscallAtomId + 0x59#64)
        (X86.codeAt (pl.atomAddr syscallAtomId + 0x59#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rbSys ∗ P0)
        (fun pc' => ⌜pc' = pl.atomAddr syscallAtomId + 0x5b#64⌝ ∗
          ∃ₛ a : α, X86.Reaches.afterSyscallRegsOwn rbSys (retVal a) ∗ Q a))
    (hret : ∀ (a : α) (rbCall : X86Regs),
      rbCall.readReg64 .rdi = retVal a →
      rbCall.readReg64 .rsp = rb.readReg64 .rsp - 0x60#64 →
      rbCall.rflags.df = false →
      X86.rspAlignedEntry (rb.readReg64 .rsp - 0x60#64) →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr syscall_retAtomId)
        (RetCode ∗ X86.regsOwn rbCall ∗
          X86.retSlot (rb.readReg64 .rsp - 0x60#64) (pl.atomAddr syscallAtomId + 0x63#64) ∗
          X86.stackBytes (rb.readReg64 .rsp - 0x60#64) (cap - 96) ∗ Q a)
        (fun pc' => ⌜pc' = pl.atomAddr syscallAtomId + 0x63#64⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Cc rbCall rbOut⌝ ∗
            X86.regsOwn rbOut ∗
            X86.retSlot (rb.readReg64 .rsp - 0x60#64) (pl.atomAddr syscallAtomId + 0x63#64) ∗
            X86.stackBytes (rb.readReg64 .rsp - 0x60#64) (cap - 96) ∗
            ⌜rbOut.readReg64 .rax = finalVal a⌝ ∗ PostVal a)) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (CodeAtomLoaded syscallAtom pl ∗ RetCode ∗ X86.regsOwn rb ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ P0 ∗ PostFin)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          (∃ₛ a : α, ⌜rbOut.readReg64 .rax = finalVal a⌝ ∗ PostVal a) ∗ PostFin) := by
  intro cfg rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr syscallAtomId
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded syscallAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr syscallAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 105 := hb.1
  have hTgtRet : (base + BitVec.ofNat 64 0x63) + (X86.Obj.word32OfBytesLE slice 0x5f).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x5f, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by simp [syscallAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [syscallAtom] at hr1; rcases hr1 with rfl; decide)
      hRetDef 0x63
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hRetAddr]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 0x5f) (by omega)
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 105 → sliceHasNoReloc syscallAtom.relocs off len = true →
      (syscallAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj hle hsub
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := hno 0 1 [0x55#8] (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hc01 := hno 0x01 3 [0x48#8, 0x89#8, 0xfd#8] (by decide) (by decide) (by decide)
  have hc04 := hno 0x04 4 [0x48#8, 0x83#8, 0xec#8, 0x50#8] (by decide) (by decide) (by decide)
  have hc08 := hno 0x08 5 [0x48#8, 0x8d#8, 0x44#8, 0x24#8, 0x60#8] (by decide) (by decide) (by decide)
  have hc0d := hno 0x0d 5 [0x4c#8, 0x89#8, 0x4c#8, 0x24#8, 0x48#8] (by decide) (by decide) (by decide)
  have hc12 := hno 0x12 5 [0x4c#8, 0x8b#8, 0x4c#8, 0x24#8, 0x60#8] (by decide) (by decide) (by decide)
  have hc17 := hno 0x17 5 [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x10#8] (by decide) (by decide) (by decide)
  have hc1c := hno 0x1c 5 [0x48#8, 0x8d#8, 0x44#8, 0x24#8, 0x20#8] (by decide) (by decide) (by decide)
  have hc21 := hno 0x21 5 [0x48#8, 0x89#8, 0x74#8, 0x24#8, 0x28#8] (by decide) (by decide) (by decide)
  have hc26 := hno 0x26 5 [0x48#8, 0x89#8, 0x54#8, 0x24#8, 0x30#8] (by decide) (by decide) (by decide)
  have hc2b := hno 0x2b 5 [0x48#8, 0x89#8, 0x4c#8, 0x24#8, 0x38#8] (by decide) (by decide) (by decide)
  have hc30 := hno 0x30 5 [0x4c#8, 0x89#8, 0x44#8, 0x24#8, 0x40#8] (by decide) (by decide) (by decide)
  have hc35 := hno 0x35 4 [0x48#8, 0x8b#8, 0x78#8, 0x08#8] (by decide) (by decide) (by decide)
  have hc39 := hno 0x39 4 [0x48#8, 0x8b#8, 0x70#8, 0x10#8] (by decide) (by decide) (by decide)
  have hc3d := hno 0x3d 4 [0x48#8, 0x8b#8, 0x50#8, 0x18#8] (by decide) (by decide) (by decide)
  have hc41 := hno 0x41 5 [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x18#8] (by decide) (by decide) (by decide)
  have hc46 := hno 0x46 4 [0x4c#8, 0x8b#8, 0x50#8, 0x20#8] (by decide) (by decide) (by decide)
  have hc4a := hno 0x4a 4 [0x4c#8, 0x8b#8, 0x40#8, 0x28#8] (by decide) (by decide) (by decide)
  have hc4e := hno 0x4e 8 [0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)
  have hc56 := hno 0x56 3 [0x48#8, 0x89#8, 0xe8#8] (by decide) (by decide) (by decide)
  have hc59 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x59#64) X86.Reaches.syscallBytes :=
    hno 0x59 2 X86.Reaches.syscallBytes (by decide) (by decide) (by decide)
  have hc5b := hno 0x5b 3 [0x48#8, 0x89#8, 0xc7#8] (by decide) (by decide) (by decide)
  have hc5e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x5e#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 0x5e) (len := 5) (by decide)
    have hsplit := list_take_split slice 0x5e 1 4
    have hop : (slice.drop 0x5e).take 1 = [0xe8#8] := by
      simpa [syscallAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x5e) (len := 1) (by decide)
    rw [hsplit, hop, hCBs] at h; exact h
  have hc63 := hno 0x63 4 [0x48#8, 0x83#8, 0xc4#8, 0x50#8] (by decide) (by decide) (by decide)
  have hc67 := hno 0x67 1 [0x5d#8] (by decide) (by decide) (by decide)
  have hc68 := hno 0x68 1 [0xc3#8] (by decide) (by decide) (by decide)
  -- Split stackBytes rsp cap -> [rsp-8..rsp), [rsp-0x58..rsp-8) (80B), [rsp-0x60..rsp-0x58), rest
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 0x58#64
  let rsp3 := rsp - 0x60#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  have hsb80 : X86.stackBytes rsp1 (cap - 8) =
      X86.stackBytes (rsp1 - BitVec.ofNat 64 80) (cap - 8 - 80) ∗ X86.ptsToUninit (rsp1 - BitVec.ofNat 64 80) 80 :=
    X86.stackBytes_split_eq (by omega) (by omega)
  refine X86.Reaches.mono_pre (by rw [hsb80]; exact X86.Entails.rfl) ?_
  have hr2 : rsp1 - BitVec.ofNat 64 80 = rsp2 := by dsimp only [rsp1, rsp2]; bv_omega
  rw [hr2]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp2 (cap - 8 - 80) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 80) (by omega) ?_
  have hr3 : rsp2 - BitVec.ofNat 64 8 = rsp3 := by dsimp only [rsp2, rsp3]; bv_omega
  have hcapEq : cap - 8 - 80 - 8 = cap - 96 := by omega
  rw [hr3, hcapEq]
  have hrsp2Lim : rsp2.toNat + 80 ≤ 2 ^ 64 := by
    have : rsp2.toNat = rsp.toNat - 88 := bv64_toNat_sub_of_le (by omega)
    omega
  have hfrSplit : X86.ptsToUninit rsp2 80 =
      X86.ptsToUninit rsp2 8 ∗
      (X86.ptsToUninit (rsp2 + 0x08#64) 4 ∗
      (X86.ptsToUninit (rsp2 + 0x0c#64) 4 ∗
      (X86.ptsToUninit (rsp2 + 0x10#64) 8 ∗
      (X86.ptsToUninit (rsp2 + 0x18#64) 8 ∗
      (X86.ptsToUninit (rsp2 + 0x20#64) 8 ∗
      (X86.ptsToUninit (rsp2 + 0x28#64) 8 ∗
      (X86.ptsToUninit (rsp2 + 0x30#64) 8 ∗
      (X86.ptsToUninit (rsp2 + 0x38#64) 8 ∗
      (X86.ptsToUninit (rsp2 + 0x40#64) 8 ∗ X86.ptsToUninit (rsp2 + 0x48#64) 8))))))))) := by
    have s1 : X86.ptsToUninit rsp2 80 = X86.ptsToUninit rsp2 8 ∗ X86.ptsToUninit (rsp2 + 0x08#64) 72 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2) (n := 8) (m := 72) (by decide)
    have s2 : X86.ptsToUninit (rsp2 + 0x08#64) 72 = X86.ptsToUninit (rsp2 + 0x08#64) 4 ∗ X86.ptsToUninit (rsp2 + 0x0c#64) 68 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2 + 0x08#64) (n := 4) (m := 68) (by decide)
    have s3 : X86.ptsToUninit (rsp2 + 0x0c#64) 68 = X86.ptsToUninit (rsp2 + 0x0c#64) 4 ∗ X86.ptsToUninit (rsp2 + 0x10#64) 64 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2 + 0x0c#64) (n := 4) (m := 64) (by decide)
    have s4 : X86.ptsToUninit (rsp2 + 0x10#64) 64 = X86.ptsToUninit (rsp2 + 0x10#64) 8 ∗ X86.ptsToUninit (rsp2 + 0x18#64) 56 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2 + 0x10#64) (n := 8) (m := 56) (by decide)
    have s5 : X86.ptsToUninit (rsp2 + 0x18#64) 56 = X86.ptsToUninit (rsp2 + 0x18#64) 8 ∗ X86.ptsToUninit (rsp2 + 0x20#64) 48 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2 + 0x18#64) (n := 8) (m := 48) (by decide)
    have s6 : X86.ptsToUninit (rsp2 + 0x20#64) 48 = X86.ptsToUninit (rsp2 + 0x20#64) 8 ∗ X86.ptsToUninit (rsp2 + 0x28#64) 40 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2 + 0x20#64) (n := 8) (m := 40) (by decide)
    have s7 : X86.ptsToUninit (rsp2 + 0x28#64) 40 = X86.ptsToUninit (rsp2 + 0x28#64) 8 ∗ X86.ptsToUninit (rsp2 + 0x30#64) 32 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2 + 0x28#64) (n := 8) (m := 32) (by decide)
    have s8 : X86.ptsToUninit (rsp2 + 0x30#64) 32 = X86.ptsToUninit (rsp2 + 0x30#64) 8 ∗ X86.ptsToUninit (rsp2 + 0x38#64) 24 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2 + 0x30#64) (n := 8) (m := 24) (by decide)
    have s9 : X86.ptsToUninit (rsp2 + 0x38#64) 24 = X86.ptsToUninit (rsp2 + 0x38#64) 8 ∗ X86.ptsToUninit (rsp2 + 0x40#64) 16 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2 + 0x38#64) (n := 8) (m := 16) (by decide)
    have s10 : X86.ptsToUninit (rsp2 + 0x40#64) 16 = X86.ptsToUninit (rsp2 + 0x40#64) 8 ∗ X86.ptsToUninit (rsp2 + 0x48#64) 8 := by
      simpa [bv64_add_ofNat] using X86.ptsToUninit_add (addr := rsp2 + 0x40#64) (n := 8) (m := 8) (by decide)
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  refine X86.Reaches.mono_pre (by rw [hfrSplit]; exact X86.Entails.rfl) ?_
  -- 00: push %rbp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc00 (by
      have h := step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, rsp1, rsp, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 01: mov %rdi, %rbp
  let rb2 := rb1.writeReg64 .rbp (rb.readReg64 .rdi)
  refine step_bind hc01 (step_mov64_eq (rb := rb1) (rb' := rb2) (dst := .rbp) (src := .rdi)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 04: sub $0x50, %rsp
  let rb3 := (rb2.writeReg64 .rsp rsp2).setRFlags
    (computeSub .Q64 (rb2.readReg64 .rsp) 0x50#64 false rb2.rflags.df).2
  have hdf3 : rb3.rflags.df = false := by dsimp only [rb3, computeSub]; exact hdf
  refine step_bind hc04 (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 4#64) (imm := 0x50#64)
        (bs := [0x48#8, 0x83#8, 0xec#8, 0x50#8]) (r := .rsp) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb2.readReg64 .rsp - 0x50#64 = rsp2 := by change (rsp - 8#64) - 0x50#64 = rsp - 0x58#64; bv_omega
      simpa [rb3, ha, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 08: lea 0x60(%rsp), %rax -> rsp + 8
  have ha60 : rsp2 + 0x60#64 = rsp + 8#64 := by dsimp only [rsp2]; bv_omega
  let rb4 := rb3.writeReg64 .rax (rsp + 8#64)
  refine step_bind hc08 (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 8#64) (disp := 0x60#64)
        (bs := [0x48#8, 0x8d#8, 0x44#8, 0x24#8, 0x60#8]) (dst := .rax) (base := .rsp) (rb := rb3)
        (hext _) (by decide) (by decide) (by decide)
      have hr : rb3.readReg64 .rsp + 0x60#64 = rsp + 8#64 := ha60
      simpa [rb4, hr, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 0d: mov %r9, 0x48(%rsp)
  refine step_bind hc0d (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x0d#64) (disp := 0x48#64)
        (bs := [0x4c#8, 0x89#8, 0x4c#8, 0x24#8, 0x48#8]) (base := .rsp) (src := .r9) (rb := rb4)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb4.readReg64 .rsp = rsp2 := rfl
      have hr9 : rb4.readReg64 .r9 = rb.readReg64 .r9 := rfl
      simpa [hsp', hr9, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 12: mov 0x60(%rsp), %r9
  let rb5 := rb4.writeReg64 .r9 arg6
  refine step_bind hc12 (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x12#64) (disp := 0x60#64)
        (bs := [0x4c#8, 0x8b#8, 0x4c#8, 0x24#8, 0x60#8]) (dst := .r9) (base := .rsp) (rb := rb4)
        (q := qArg6) (v := arg6) (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb4.readReg64 .rsp + 0x60#64 = rsp + 8#64 := ha60
      simpa [rb5, hsp', bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 17: mov %rax, 0x10(%rsp)
  refine step_bind hc17 (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x17#64) (disp := 0x10#64)
        (bs := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x10#8]) (base := .rsp) (src := .rax) (rb := rb5)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb5.readReg64 .rsp = rsp2 := rfl
      simpa [hsp', bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 1c: lea 0x20(%rsp), %rax
  let rb6 := rb5.writeReg64 .rax (rsp2 + 0x20#64)
  refine step_bind hc1c (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x1c#64) (disp := 0x20#64)
        (bs := [0x48#8, 0x8d#8, 0x44#8, 0x24#8, 0x20#8]) (dst := .rax) (base := .rsp) (rb := rb5)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb5.readReg64 .rsp = rsp2 := rfl
      simpa [rb6, hsp', bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 21..30: save rsi, rdx, rcx, r8 into 0x28..0x40(%rsp)
  refine step_bind hc21 (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x21#64) (disp := 0x28#64)
        (bs := [0x48#8, 0x89#8, 0x74#8, 0x24#8, 0x28#8]) (base := .rsp) (src := .rsi) (rb := rb6)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb6.readReg64 .rsp = rsp2 := rfl; have hv : rb6.readReg64 .rsi = rb.readReg64 .rsi := rfl
      simpa [hsp', hv, bv64_add_ofNat] using h) (by sep_perm) ?_
  refine step_bind hc26 (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x26#64) (disp := 0x30#64)
        (bs := [0x48#8, 0x89#8, 0x54#8, 0x24#8, 0x30#8]) (base := .rsp) (src := .rdx) (rb := rb6)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb6.readReg64 .rsp = rsp2 := rfl; have hv : rb6.readReg64 .rdx = rb.readReg64 .rdx := rfl
      simpa [hsp', hv, bv64_add_ofNat] using h) (by sep_perm) ?_
  refine step_bind hc2b (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x2b#64) (disp := 0x38#64)
        (bs := [0x48#8, 0x89#8, 0x4c#8, 0x24#8, 0x38#8]) (base := .rsp) (src := .rcx) (rb := rb6)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb6.readReg64 .rsp = rsp2 := rfl; have hv : rb6.readReg64 .rcx = rb.readReg64 .rcx := rfl
      simpa [hsp', hv, bv64_add_ofNat] using h) (by sep_perm) ?_
  refine step_bind hc30 (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x30#64) (disp := 0x40#64)
        (bs := [0x4c#8, 0x89#8, 0x44#8, 0x24#8, 0x40#8]) (base := .rsp) (src := .r8) (rb := rb6)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb6.readReg64 .rsp = rsp2 := rfl; have hv : rb6.readReg64 .r8 = rb.readReg64 .r8 := rfl
      simpa [hsp', hv, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 35..4a: load rdi, rsi, rdx, store rax@0x18, load r10, r8
  let rb7 := rb6.writeReg64 .rdi (rb.readReg64 .rsi)
  refine step_bind hc35 (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x35#64) (disp := 0x08#64)
        (bs := [0x48#8, 0x8b#8, 0x78#8, 0x08#8]) (dst := .rdi) (base := .rax) (rb := rb6)
        (q := .full) (v := rb.readReg64 .rsi) (hext _) (by decide) (by decide) (by decide)
      have ha : rb6.readReg64 .rax + 0x08#64 = rsp2 + 0x28#64 := by change rsp2 + 0x20#64 + 0x08#64 = _; bv_omega
      simpa [rb7, ha, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rsi (rb.readReg64 .rdx)
  refine step_bind hc39 (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x39#64) (disp := 0x10#64)
        (bs := [0x48#8, 0x8b#8, 0x70#8, 0x10#8]) (dst := .rsi) (base := .rax) (rb := rb7)
        (q := .full) (v := rb.readReg64 .rdx) (hext _) (by decide) (by decide) (by decide)
      have ha : rb7.readReg64 .rax + 0x10#64 = rsp2 + 0x30#64 := by change rsp2 + 0x20#64 + 0x10#64 = _; bv_omega
      simpa [rb8, ha, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .rdx (rb.readReg64 .rcx)
  refine step_bind hc3d (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x3d#64) (disp := 0x18#64)
        (bs := [0x48#8, 0x8b#8, 0x50#8, 0x18#8]) (dst := .rdx) (base := .rax) (rb := rb8)
        (q := .full) (v := rb.readReg64 .rcx) (hext _) (by decide) (by decide) (by decide)
      have ha : rb8.readReg64 .rax + 0x18#64 = rsp2 + 0x38#64 := by change rsp2 + 0x20#64 + 0x18#64 = _; bv_omega
      simpa [rb9, ha, bv64_add_ofNat] using h) (by sep_perm) ?_
  refine step_bind hc41 (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x41#64) (disp := 0x18#64)
        (bs := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x18#8]) (base := .rsp) (src := .rax) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb9.readReg64 .rsp = rsp2 := rfl
      simpa [hsp', bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb10 := rb9.writeReg64 .r10 (rb.readReg64 .r8)
  refine step_bind hc46 (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x46#64) (disp := 0x20#64)
        (bs := [0x4c#8, 0x8b#8, 0x50#8, 0x20#8]) (dst := .r10) (base := .rax) (rb := rb9)
        (q := .full) (v := rb.readReg64 .r8) (hext _) (by decide) (by decide) (by decide)
      have ha : rb9.readReg64 .rax + 0x20#64 = rsp2 + 0x40#64 := by change rsp2 + 0x20#64 + 0x20#64 = _; bv_omega
      simpa [rb10, ha, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb11 := rb10.writeReg64 .r8 (rb.readReg64 .r9)
  refine step_bind hc4a (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x4a#64) (disp := 0x28#64)
        (bs := [0x4c#8, 0x8b#8, 0x40#8, 0x28#8]) (dst := .r8) (base := .rax) (rb := rb10)
        (q := .full) (v := rb.readReg64 .r9) (hext _) (by decide) (by decide) (by decide)
      have ha : rb10.readReg64 .rax + 0x28#64 = rsp2 + 0x48#64 := by change rsp2 + 0x20#64 + 0x28#64 = _; bv_omega
      simpa [rb11, ha, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 4e: movl $0x8, 0x8(%rsp)
  refine step_bind hc4e (by
      have h := step_mov_mem32_imm_uninit (cfg := cfg) (pc := base + 0x4e#64) (disp := 0x08#64)
        (imm := 0x8#64) (bs := [0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
        (base := .rsp) (rb := rb11) (hext _) (by decide) (by decide) (by decide)
      have hsp' : rb11.readReg64 .rsp = rsp2 := rfl
      have h8 : (0x8#64 : BitVec 64).truncate 32 = 8#32 := rfl
      simpa [hsp', h8, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 56: mov %rbp, %rax
  let rbSys := rb11.writeReg64 .rax (rb.readReg64 .rdi)
  refine step_bind hc56 (step_mov64_eq (rb := rb11) (rb' := rbSys) (dst := .rax) (src := .rbp)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 59: syscall
  have hs59 := hsys rbSys rfl rfl rfl rfl rfl rfl rfl rfl hdf3
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ (step_with_code hc59 hs59))) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ a : α, X86.Reaches.afterSyscallRegsOwn rbSys (retVal a) ∗ Q a) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun a => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.Reaches.afterSyscallRegsOwn rbSys (retVal a) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rbAfter := X86.Reaches.afterSyscallRegs rbSys rcx' r11' (retVal a)
  -- 5b: mov %rax, %rdi
  let rb12 := rbAfter.writeReg64 .rdi (retVal a)
  refine step_bind hc5b (step_mov64_eq (rb := rbAfter) (rb' := rb12) (dst := .rdi) (src := .rax)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 5e: call __syscall_ret
  let rbCall := rb12.writeReg64 .rsp rsp3
  have hs5e : X86.Reaches cfg (base + 0x5e#64)
      (X86.codeAt (base + 0x5e#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb12 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rsp3 (base + 0x63#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x5e#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb12) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb12.readReg64 .rsp - 8#64 = rsp3 := hr3
    rw [hsp, hCW, bv64_add_ofNat, hTgtRet] at h
    simpa [rbCall, X86.retSlot] using h
  refine step_bind hc5e hs5e (by sep_perm) ?_
  have hdfCall : rbCall.rflags.df = false := by
    change rbAfter.rflags.df = false; dsimp only [rbAfter, X86.Reaches.afterSyscallRegs]; exact hdf3
  have hAlign3 : X86.rspAlignedEntry rsp3 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : rsp3.toNat = rsp.toNat - 96 := bv64_toNat_sub_of_le (by omega)
    omega
  have hcallExec := hret a rbCall rfl rfl hdfCall hAlign3
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hcallExec)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rbRet : X86Regs,
          ⌜SysvPreserved sysv6Cc rbCall rbRet⌝ ∗
          X86.regsOwn rbRet ∗ X86.retSlot rsp3 (base + 0x63#64) ∗
          X86.stackBytes rsp3 (cap - 96) ∗
          ⌜rbRet.readReg64 .rax = finalVal a⌝ ∗ PostVal a) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rbRet => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall rbRet⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpresRet => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rbRet.readReg64 .rax = finalVal a⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hraxRet => ?_
  have hrspRet : rbRet.readReg64 .rsp = rsp2 := by
    have h := hpresRet.1; change rbRet.readReg64 .rsp = rsp3 + 8#64 at h
    rw [h]; dsimp only [rsp3, rsp2]; bv_omega
  have hdfRet : rbRet.rflags.df = false := hpresRet.2.1.trans hdfCall
  -- 63: add $0x50, %rsp -> rsp1
  let rb13 := (rbRet.writeReg64 .rsp rsp1).setRFlags
    (computeAdd .Q64 (rbRet.readReg64 .rsp) 0x50#64 false rbRet.rflags.df).2
  refine step_bind hc63 (by
      have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x63#64) (imm := 0x50#64)
        (bs := [0x48#8, 0x83#8, 0xc4#8, 0x50#8]) (r := .rsp) (rb := rbRet)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rbRet.readReg64 .rsp + 0x50#64 = rsp1 := by rw [hrspRet]; dsimp only [rsp2, rsp1]; bv_omega
      simpa [rb13, ha, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 67: pop %rbp -> restores rb.rbp, rsp = rsp
  let rb14 := (rb13.writeReg64 .rsp rsp).writeReg64 .rbp (rb.readReg64 .rbp)
  refine step_bind hc67 (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x67#64) (bs := [0x5d#8]) (dst := .rbp)
        (rb := rb13) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hsp13 : rb13.readReg64 .rsp = rsp1 := rfl
      have hsp14 : rsp1 + 8#64 = rsp := by dsimp only [rsp1]; bv_omega
      rw [hsp13, hsp14, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  -- Reclaim stack frame before `ret`
  refine reclaim_pushed_slot (rsp := rsp2) (v := base + 0x63#64) (cap := cap - 8 - 80) (by omega) (by omega)
    (by dsimp only [X86.retSlot]; rw [hr3, hcapEq]; sep_perm) ?_
  refine reclaim_ptsTo_pre (addr := rsp2 + 0x08#64) (bs := AsmCore.leBytes32 8#32) (by dsimp only [X86.ptsToU32]; sep_perm) ?_
  refine reclaim_ptsTo_pre (addr := rsp2 + 0x10#64) (bs := AsmCore.leBytes64 (rb5.readReg64 .rax)) (by dsimp only [X86.ptsToU64]; sep_perm) ?_
  refine reclaim_ptsTo_pre (addr := rsp2 + 0x18#64) (bs := AsmCore.leBytes64 (rb9.readReg64 .rax)) (by sep_perm) ?_
  refine reclaim_ptsTo_pre (addr := rsp2 + 0x28#64) (bs := AsmCore.leBytes64 (rb.readReg64 .rsi)) (by sep_perm) ?_
  refine reclaim_ptsTo_pre (addr := rsp2 + 0x30#64) (bs := AsmCore.leBytes64 (rb.readReg64 .rdx)) (by sep_perm) ?_
  refine reclaim_ptsTo_pre (addr := rsp2 + 0x38#64) (bs := AsmCore.leBytes64 (rb.readReg64 .rcx)) (by sep_perm) ?_
  refine reclaim_ptsTo_pre (addr := rsp2 + 0x40#64) (bs := AsmCore.leBytes64 (rb.readReg64 .r8)) (by sep_perm) ?_
  refine reclaim_ptsTo_pre (addr := rsp2 + 0x48#64) (bs := AsmCore.leBytes64 (rb.readReg64 .r9)) (by sep_perm) ?_
  simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.stackBytes rsp2 (cap - 8 - 80) ∗
        (X86.ptsToUninit rsp2 8 ∗
          (X86.ptsToUninit (rsp2 + 0x08#64) 4 ∗
          (X86.ptsToUninit (rsp2 + 0x0c#64) 4 ∗
          (X86.ptsToUninit (rsp2 + 0x10#64) 8 ∗
          (X86.ptsToUninit (rsp2 + 0x18#64) 8 ∗
          (X86.ptsToUninit (rsp2 + 0x20#64) 8 ∗
          (X86.ptsToUninit (rsp2 + 0x28#64) 8 ∗
          (X86.ptsToUninit (rsp2 + 0x30#64) 8 ∗
          (X86.ptsToUninit (rsp2 + 0x38#64) 8 ∗
          (X86.ptsToUninit (rsp2 + 0x40#64) 8 ∗ X86.ptsToUninit (rsp2 + 0x48#64) 8))))))))))) ∗ _)) ?_
  rw [← hfrSplit, ← hr2, ← hsb80]
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) (by omega) h264 (by sep_perm) ?_
  -- 68: ret
  let rbOut := rb14.writeReg64 .rsp (rsp + 8#64)
  have hs68 : X86.Reaches cfg (base + 0x68#64)
      (X86.codeAt (base + 0x68#64) [0xc3#8] ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x68#64) (retAddr := retAddr) (rb := rb14)
      (q := .full) (hext _)
    dsimp only [X86.retSlot]; exact h
  refine X86.Reaches.conseq (by dsimp only [rb14, X86.retSlot, X86.ptsToU64]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc68 hs68))
  have hcal : ∀ r ∈ ([.rbx, .r12, .r13, .r14, .r15] : List Reg64), rbOut.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hmem : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
    have h1 := hpresRet.2.2 (.gpr r) hmem
    simp only [x86LocEnv] at h1
    injection h1 with _ h1'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact h1'
  have hpresOut : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved rfl
      (by dsimp only [rbOut, rb14, rb13, computeAdd]; exact hdfRet.trans hdf.symm)
      (hcal .rbx (by simp)) rfl (hcal .r12 (by simp)) (hcal .r13 (by simp))
      (hcal .r14 (by simp)) (hcal .r15 (by simp))
  have hraxOut : rbOut.readReg64 .rax = finalVal a := hraxRet
  refine X86.Entails.trans (by
      dsimp only [X86.ptsToU64, X86.retSlot]
      sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ PostVal a ∗ PostFin) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut))
  refine X86.pure_sepConj_intro_left hpresOut ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))))
  exact X86.Entails.trans (X86.pure_sepConj_intro_left hraxOut X86.Entails.rfl)
    (X86.sepExists_intro (fun x => ⌜rbOut.readReg64 .rax = finalVal x⌝ ∗ PostVal x) a)

end

/-! ## 4. Concrete `syscall` Instantiations -/

private theorem syscall_ok_helper {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr arg6 : BitVec 64} {qArg6 : Dfrac} {cap : Nat}
    {P0 : X86.SepProp} {α : Type} {Q : α → X86.SepProp} {retVal : α → BitVec 64}
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 128 ≤ cap)
    (hpl : MuslRustX86MiscPlacement pl)
    (hlt : ∀ a, retVal a < syscallErrThreshold)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.readReg64 .rax = rb.readReg64 .rdi →
      rbSys.readReg64 .rdi = rb.readReg64 .rsi →
      rbSys.readReg64 .rsi = rb.readReg64 .rdx →
      rbSys.readReg64 .rdx = rb.readReg64 .rcx →
      rbSys.readReg64 .r10 = rb.readReg64 .r8 →
      rbSys.readReg64 .r8 = rb.readReg64 .r9 →
      rbSys.readReg64 .r9 = arg6 →
      rbSys.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64 →
      rbSys.rflags.df = false →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr syscallAtomId + 0x59#64)
        (X86.codeAt (pl.atomAddr syscallAtomId + 0x59#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rbSys ∗ P0)
        (fun pc' => ⌜pc' = pl.atomAddr syscallAtomId + 0x5b#64⌝ ∗
          ∃ₛ a : α, X86.Reaches.afterSyscallRegsOwn rbSys (retVal a) ∗ Q a)) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (syscallCodeBundle pl ∗ X86.regsOwn rb ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ P0)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          (∃ₛ a : α, ⌜rbOut.readReg64 .rax = retVal a⌝ ∗ Q a)) := by
  intro cfg rsp
  have h := syscall_generic_reaches (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rb) (retAddr := retAddr) (arg6 := arg6) (qArg6 := qArg6) (cap := cap)
    (P0 := P0) (α := α) (Q := Q) (retVal := retVal)
    (RetCode := CodeAtomLoaded syscall_retAtom pl) (PostFin := ⌜True⌝)
    (PostVal := Q) (finalVal := retVal)
    halign hdf hcap hpl.syscallRetAddr hpl.syscallRetDef hsys
    (fun a rbCall hrdi hsp hdfC halignC => by
      have hsr := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := retVal a) rfl
        rbCall (pl.atomAddr syscallAtomId + 0x63#64) (cap - 96)
        (by rw [hsp]; exact halignC) hdfC (by dsimp only [syscallRetOkFnSpec]; omega)
      dsimp only [syscallRetOkFnSpec] at hsr
      rw [readCallConvArgs_sysv6] at hsr; dsimp only [] at hsr
      rw [hsp] at hsr
      refine X86.Reaches.conseq ?_ (fun pc' => ?_) (X86.Reaches.frame (Q a) hsr)
      · refine X86.Entails.trans (X86.pure_sepConj_intro_left (⟨hrdi, hlt a⟩ :
            rbCall.readReg64 .rdi = retVal a ∧ retVal a < syscallErrThreshold) X86.Entails.rfl) ?_
        have htd : X86.emp ⊢ tlsRes none ∗ x86V4Arch.ditInv .erased := by
          dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.emp ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ htd) ?_
        sep_perm
      · refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜pc' = pl.atomAddr syscallAtomId + 0x63#64⌝ ∗ _)) ?_
        refine X86.sepConj_mono_right _ ?_
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((∃ₛ rbOut : X86Regs,
              ⌜SysvPreserved sysv6Cc rbCall rbOut⌝ ∗ X86.regsOwn rbOut ∗
              X86.retSlot (rsp - 0x60#64) (pl.atomAddr syscallAtomId + 0x63#64) ∗
              X86.stackBytes (rsp - 0x60#64) (cap - 96) ∗
              ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 (retVal a)]⌝) ∗ Q a)) ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.sepExists_mono fun rbOut => ?_
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ (⌜SysvPreserved sysv6Cc rbCall rbOut⌝ ∗
              (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 (retVal a)]⌝ ∗
                (X86.regsOwn rbOut ∗ X86.retSlot (rsp - 0x60#64) (pl.atomAddr syscallAtomId + 0x63#64) ∗
                  X86.stackBytes (rsp - 0x60#64) (cap - 96) ∗ Q a)))) ?_
        refine X86.sepConj_mono_right _ ?_
        refine X86.pure_sepConj_elim_left fun hrv => ?_
        rw [readCallConvRets_sysv6] at hrv
        have hax : rbOut.readReg64 .rax = retVal a := by injection hrv with h1; injection h1
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hax X86.Entails.rfl) ?_
        sep_perm)
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) h
  · dsimp only [syscallCodeBundle]
    refine X86.Entails.trans (X86.pure_sepConj_intro_left trivial X86.Entails.rfl) ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded syscallAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          P0 ∗ ⌜True⌝) ∗ CodeAtomLoaded errno_locationAtom pl)) ?_
    exact X86.sepConj_elim_left _ _
  · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (_ ∗ ⌜True⌝)) (X86.sepConj_elim_left _ _)

public section

/-- `syscall(__NR_getrandom, buf, len, flags)` into uninitialized `buf`. -/
theorem syscall_getrandom_uninit_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr buf arg6 : BitVec 64} {qArg6 : Dfrac}
    {len cap : Nat} {flags : BitVec 32}
    (hpl : MuslRustX86MiscPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false) (hcap : 128 ≤ cap)
    (hnr : rb.readReg64 .rdi = X86.__NR_getrandom) (hbuf : rb.readReg64 .rsi = buf)
    (hlen : (rb.readReg64 .rdx).toNat = len) (hpos : 0 < len) (hmax : len ≤ AsmCore.MAX_RW_COUNT)
    (hfl : (rb.readReg64 .rcx).truncate 32 = flags)
    (hmask : flags &&& ~~~AsmCore.GRND_KNOWN_MASK = 0#32)
    (hexcl : flags &&& (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE) ≠
      (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE)) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (syscallCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ X86.ptsToUninit buf len)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          ∃ₛ bytes : List (BitVec 8),
            ⌜rbOut.readReg64 .rax = BitVec.ofNat 64 len ∧ bytes.length = len⌝ ∗
            X86.ptsTo buf .full bytes) := by
  intro cfg rsp
  have hlenBv : rb.readReg64 .rdx = BitVec.ofNat 64 len := by
    apply BitVec.eq_of_toNat_eq; rw [hlen]; simp only [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by rw [← hlen]; exact (rb.readReg64 .rdx).isLt)).symm
  have h := syscall_ok_helper (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rb) (retAddr := retAddr) (arg6 := arg6) (qArg6 := qArg6) (cap := cap)
    (P0 := X86.ptsToUninit buf len)
    (α := { bs : List (BitVec 8) // bs.length = len })
    (Q := fun s => X86.ptsTo buf .full s.val)
    (retVal := fun _ => BitVec.ofNat 64 len)
    halign hdf hcap hpl (fun _ => ofNat64_lt_errThreshold hmax)
    (fun rbSys hrax hrdi hrsi hrdx _ _ _ _ _ => by
      dsimp only [X86Regs.readReg64] at *
      have hs := X86.Reaches.step_syscall_getrandom_uninit (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscallAtomId + 0x59#64) (rb := rbSys)
        (hrax.trans hnr) (by rw [hrdx, hfl]; exact hmask) (by rw [hrdx, hfl]; exact hexcl)
        (by rw [hrsi, hlen]; exact hmax) (by rw [hrsi, hlen]; exact hpos)
      rw [hrdi, hbuf, hrsi, hlen, hlenBv, bv64_add_ofNat] at hs
      refine X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ ?_) hs
      refine X86.sepExists_elim fun bs => ?_
      refine X86.pure_sepConj_elim_left fun hbl => ?_
      exact X86.sepExists_intro
        (fun s : { bs : List (BitVec 8) // bs.length = len } =>
          X86.Reaches.afterSyscallRegsOwn rbSys (BitVec.ofNat 64 len) ∗
          X86.ptsTo buf .full s.val)
        ⟨bs, hbl⟩)
  refine X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))) h
  refine X86.sepExists_elim fun s => ?_
  refine X86.pure_sepConj_elim_left fun hrv => ?_
  exact X86.Entails.trans (X86.pure_sepConj_intro_left (⟨hrv, s.property⟩ : rbOut.readReg64 .rax = BitVec.ofNat 64 len ∧ s.val.length = len) X86.Entails.rfl)
    (X86.sepExists_intro (fun bytes => ⌜rbOut.readReg64 .rax = BitVec.ofNat 64 len ∧ bytes.length = len⌝ ∗ X86.ptsTo buf .full bytes) s.val)

/-- `syscall(__NR_clock_gettime, clkid, tp)` into uninitialized 16-byte `tp`. -/
theorem syscall_clock_gettime_uninit_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr tp arg6 : BitVec 64} {qArg6 : Dfrac} {cap : Nat}
    (hpl : MuslRustX86MiscPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false) (hcap : 128 ≤ cap)
    (hnr : rb.readReg64 .rdi = X86.__NR_clock_gettime)
    (hclk : ((rb.readReg64 .rsi).truncate 32).toNat ≤ 7)
    (htp : rb.readReg64 .rdx = tp) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (syscallCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ X86.ptsToUninit tp 16)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          ∃ₛ ts : AsmCore.Timespec,
            ⌜rbOut.readReg64 .rax = 0#64⌝ ∗ X86.ptsTo tp .full (AsmCore.encodeTimespec ts)) := by
  intro cfg rsp
  exact syscall_ok_helper (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rb) (retAddr := retAddr) (arg6 := arg6) (qArg6 := qArg6) (cap := cap)
    (P0 := X86.ptsToUninit tp 16)
    (α := AsmCore.Timespec)
    (Q := fun ts => X86.ptsTo tp .full (AsmCore.encodeTimespec ts))
    (retVal := fun _ => 0#64)
    halign hdf hcap hpl (fun _ => by decide)
    (fun rbSys hrax hrdi hrsi _ _ _ _ _ _ => by
      dsimp only [X86Regs.readReg64] at *
      have hs := X86.Reaches.step_syscall_clock_gettime_uninit (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscallAtomId + 0x59#64) (rb := rbSys)
        (hrax.trans hnr) (by rw [hrdi]; exact hclk)
      rw [hrsi, htp, bv64_add_ofNat] at hs; exact hs)

/-- `syscall(__NR_madvise, addr, len, MADV_DONTNEED)` zeroing anonymous writable memory. -/
theorem syscall_madvise_dontneed_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr addr arg6 : BitVec 64} {qArg6 : Dfrac}
    {len cap : Nat} {Preg : X86.SepProp}
    (hpl : MuslRustX86MiscPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false) (hcap : 128 ≤ cap)
    (hnr : rb.readReg64 .rdi = X86.__NR_madvise) (haddr : rb.readReg64 .rsi = addr)
    (hlen : (rb.readReg64 .rdx).toNat = len) (hadv : rb.readReg64 .rcx = AsmCore.MADV_DONTNEED)
    (hpg : addr.toNat % AsmCore.PAGE_SIZE = 0) (hpos : 0 < len)
    (hlim : addr.toNat + AsmCore.pageAlignUp len ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hreg : X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) (AsmCore.pageAlignUp len)) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    let size := AsmCore.pageAlignUp len
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (syscallCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ Preg ∗ X86.anonRange addr size)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          ⌜rbOut.readReg64 .rax = 0#64⌝ ∗
          X86.ptsTo addr .full (List.replicate size 0#8) ∗ X86.anonRange addr size) := by
  intro cfg rsp size
  have h := syscall_ok_helper (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rb) (retAddr := retAddr) (arg6 := arg6) (qArg6 := qArg6) (cap := cap)
    (P0 := Preg ∗ X86.anonRange addr size)
    (α := Unit)
    (Q := fun _ => X86.ptsTo addr .full (List.replicate size 0#8) ∗ X86.anonRange addr size)
    (retVal := fun _ => 0#64)
    halign hdf hcap hpl (fun _ => by decide)
    (fun rbSys hrax hrdi hrsi hrdx _ _ _ _ _ => by
      dsimp only [X86Regs.readReg64] at *
      have hs := X86.Reaches.step_syscall_madvise_dontneed (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscallAtomId + 0x59#64) (rb := rbSys) (Preg := Preg)
        (hrax.trans hnr) (hrdx.trans hadv) (by rw [hrdi, haddr]; exact hpg)
        (by rw [hrsi, hlen]; exact hpos) (by rw [hrdi, haddr, hrsi, hlen]; exact hlim)
        (by rw [hrdi, haddr, hrsi, hlen]; exact hreg)
      rw [hrdi, haddr, hrsi, hlen, bv64_add_ofNat] at hs
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => X86.sepConj_mono_right _
        (X86.Entails.trans (by sep_perm) (X86.sepExists_intro _ ()))) hs)
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_elim fun _ => X86.Entails.rfl))))))) h

/-- `syscall(__NR_fcntl, fd, F_GETFD)` returning `1` if `desc.cloexec` else `0`. -/
theorem syscall_fcntl_getfd_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr fd arg6 : BitVec 64} {q qArg6 : Dfrac}
    {cap : Nat} {desc : AsmCore.FdEntry}
    (hpl : MuslRustX86MiscPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false) (hcap : 128 ≤ cap)
    (hnr : rb.readReg64 .rdi = X86.__NR_fcntl)
    (hfd : ((rb.readReg64 .rsi).truncate 32).zeroExtend 64 = fd) (hfdLt : fd.toNat < 2 ^ 31)
    (hcmd : (rb.readReg64 .rdx).truncate 32 = AsmCore.F_GETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (syscallCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ X86.fdOwn fd q desc)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          ⌜rbOut.readReg64 .rax = (if desc.cloexec then 1#64 else 0#64)⌝ ∗ X86.fdOwn fd q desc) := by
  intro cfg rsp
  have h := syscall_ok_helper (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rb) (retAddr := retAddr) (arg6 := arg6) (qArg6 := qArg6) (cap := cap)
    (P0 := X86.fdOwn fd q desc) (α := Unit) (Q := fun _ => X86.fdOwn fd q desc)
    (retVal := fun _ => if desc.cloexec then 1#64 else 0#64)
    halign hdf hcap hpl (fun _ => by cases desc.cloexec <;> decide)
    (fun rbSys hrax hrdi hrsi _ _ _ _ _ _ => by
      dsimp only [X86Regs.readReg64] at *
      have hs := X86.Reaches.step_syscall_fcntl_getfd (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscallAtomId + 0x59#64) (rb := rbSys) (fd := fd) (q := q) (desc := desc)
        (hrax.trans hnr) (by rw [hrdi]; exact hfd) hfdLt (by rw [hrsi]; exact hcmd) hkind
      rw [bv64_add_ofNat] at hs
      exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_intro _ ())) hs)
  refine X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_elim fun _ => X86.Entails.rfl))))))) h

/-- `syscall(__NR_fcntl, fd, F_SETFD, arg)` updating `desc.cloexec`. -/
theorem syscall_fcntl_setfd_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr fd arg arg6 : BitVec 64} {qArg6 : Dfrac}
    {cap : Nat} {desc : AsmCore.FdEntry}
    (hpl : MuslRustX86MiscPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false) (hcap : 128 ≤ cap)
    (hnr : rb.readReg64 .rdi = X86.__NR_fcntl)
    (hfd : ((rb.readReg64 .rsi).truncate 32).zeroExtend 64 = fd) (hfdLt : fd.toNat < 2 ^ 31)
    (hcmd : (rb.readReg64 .rdx).truncate 32 = AsmCore.F_SETFD_W32) (harg : rb.readReg64 .rcx = arg)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (syscallCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ X86.fdOwn fd .full desc)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          ⌜rbOut.readReg64 .rax = 0#64⌝ ∗
          X86.fdOwn fd .full { desc with cloexec := (arg &&& 1#64) != 0#64 }) := by
  intro cfg rsp
  have h := syscall_ok_helper (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rb) (retAddr := retAddr) (arg6 := arg6) (qArg6 := qArg6) (cap := cap)
    (P0 := X86.fdOwn fd .full desc) (α := Unit)
    (Q := fun _ => X86.fdOwn fd .full { desc with cloexec := (arg &&& 1#64) != 0#64 })
    (retVal := fun _ => 0#64)
    halign hdf hcap hpl (fun _ => by decide)
    (fun rbSys hrax hrdi hrsi hrdx _ _ _ _ _ => by
      dsimp only [X86Regs.readReg64] at *
      have hs := X86.Reaches.step_syscall_fcntl_setfd (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscallAtomId + 0x59#64) (rb := rbSys) (fd := fd) (desc := desc)
        (hrax.trans hnr) (by rw [hrdi]; exact hfd) hfdLt (by rw [hrsi]; exact hcmd) hkind
      rw [hrdx, harg, bv64_add_ofNat] at hs
      exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_intro _ ())) hs)
  refine X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_elim fun _ => X86.Entails.rfl))))))) h

/-- `syscall(__NR_ioctl, fd, FIOCLEX | FIONCLEX)` updating `desc.cloexec`. -/
theorem syscall_ioctl_cloexec_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr fd arg6 : BitVec 64} {qArg6 : Dfrac}
    {cmd : BitVec 32} {cap : Nat} {desc : AsmCore.FdEntry}
    (hpl : MuslRustX86MiscPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false) (hcap : 128 ≤ cap)
    (hnr : rb.readReg64 .rdi = X86.__NR_ioctl)
    (hnonneg : ((rb.readReg64 .rsi).truncate 32).slt 0#32 = false)
    (hfd : ((rb.readReg64 .rsi).truncate 32).zeroExtend 64 = fd)
    (hcmdEq : (rb.readReg64 .rdx).truncate 32 = cmd)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hcmd : cmd = AsmCore.FIOCLEX_W32 ∨ cmd = AsmCore.FIONCLEX_W32) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (syscallCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ X86.fdOwn fd .full desc)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          ⌜rbOut.readReg64 .rax = 0#64⌝ ∗
          X86.fdOwn fd .full { desc with cloexec := cmd == AsmCore.FIOCLEX_W32 }) := by
  intro cfg rsp
  have h := syscall_ok_helper (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rb) (retAddr := retAddr) (arg6 := arg6) (qArg6 := qArg6) (cap := cap)
    (P0 := X86.fdOwn fd .full desc) (α := Unit)
    (Q := fun _ => X86.fdOwn fd .full { desc with cloexec := cmd == AsmCore.FIOCLEX_W32 })
    (retVal := fun _ => 0#64)
    halign hdf hcap hpl (fun _ => by decide)
    (fun rbSys hrax hrdi hrsi _ _ _ _ _ _ => by
      dsimp only [X86Regs.readReg64] at *
      have hs := X86.Reaches.step_syscall_ioctl_cloexec (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscallAtomId + 0x59#64) (rb := rbSys) (fd := fd) (desc := desc)
        (hrax.trans hnr) (by rw [hrdi]; exact hnonneg) (by rw [hrdi]; exact hfd)
        hkind (by rw [hrsi, hcmdEq]; exact hcmd)
      rw [hrsi, hcmdEq, bv64_add_ofNat] at hs
      exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_intro _ ())) hs)
  refine X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_elim fun _ => X86.Entails.rfl))))))) h

/-- `syscall(__NR_brk, addr)` query returning `curBrk`. -/
theorem syscall_brk_query_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr brkStart curBrk arg6 : BitVec 64} {qArg6 : Dfrac}
    {cap : Nat}
    (hpl : MuslRustX86MiscPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false) (hcap : 128 ≤ cap)
    (hnr : rb.readReg64 .rdi = X86.__NR_brk)
    (hq : rb.readReg64 .rsi = 0#64 ∨ (rb.readReg64 .rsi).ult brkStart = true)
    (hlt : curBrk < syscallErrThreshold) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (syscallCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ X86.brkOwn brkStart curBrk)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          ⌜rbOut.readReg64 .rax = curBrk⌝ ∗ X86.brkOwn brkStart curBrk) := by
  intro cfg rsp
  have h := syscall_ok_helper (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rb) (retAddr := retAddr) (arg6 := arg6) (qArg6 := qArg6) (cap := cap)
    (P0 := X86.brkOwn brkStart curBrk) (α := Unit) (Q := fun _ => X86.brkOwn brkStart curBrk)
    (retVal := fun _ => curBrk)
    halign hdf hcap hpl (fun _ => hlt)
    (fun rbSys hrax hrdi _ _ _ _ _ _ _ => by
      dsimp only [X86Regs.readReg64] at *
      have hs := X86.Reaches.step_syscall_brk_query (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscallAtomId + 0x59#64) (rb := rbSys) (brkStart := brkStart) (curBrk := curBrk)
        (hrax.trans hnr) (by rw [hrdi]; exact hq)
      rw [bv64_add_ofNat] at hs
      exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_intro _ ())) hs)
  refine X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_elim fun _ => X86.Entails.rfl))))))) h

/-- `syscall(__NR_ppoll, ufds, 0, &zero_ts, NULL, _)` returning `0#64`. -/
theorem syscall_ppoll_zero_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr arg6 : BitVec 64} {qTsp qArg6 : Dfrac}
    {tspBs : List (BitVec 8)} {cap : Nat}
    (hpl : MuslRustX86MiscPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false) (hcap : 128 ≤ cap)
    (hnr : rb.readReg64 .rdi = X86.__NR_ppoll)
    (hnfds0 : ((rb.readReg64 .rdx).truncate 32).toNat = 0)
    (htspNe : rb.readReg64 .rcx ≠ 0#64) (htspLen : tspBs.length = 16)
    (htspSec : AsmCore.word64OfBytesLE tspBs 0 = 0#64)
    (htspNsec : AsmCore.word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.readReg64 .r8 = 0#64)
    (hufdsVa : (rb.readReg64 .rsi).toNat ≤ X86.X86_USER_VA_LIMIT.toNat) :
    let cfg := pureMemCfg onExit oom onFault
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr syscallAtomId)
      (syscallCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗ X86.ptsTo (rb.readReg64 .rcx) qTsp tspBs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (rsp + 8#64) qArg6 arg6 ∗
          ⌜rbOut.readReg64 .rax = 0#64⌝ ∗ X86.ptsTo (rb.readReg64 .rcx) qTsp tspBs) := by
  intro cfg rsp
  have h := syscall_ok_helper (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (rb := rb) (retAddr := retAddr) (arg6 := arg6) (qArg6 := qArg6) (cap := cap)
    (P0 := X86.ptsTo (rb.readReg64 .rcx) qTsp tspBs) (α := Unit)
    (Q := fun _ => X86.ptsTo (rb.readReg64 .rcx) qTsp tspBs) (retVal := fun _ => 0#64)
    halign hdf hcap hpl (fun _ => by decide)
    (fun rbSys hrax hrdi hrsi hrdx hr10 _ _ _ _ => by
      dsimp only [X86Regs.readReg64] at *
      have hs := X86.Reaches.step_syscall_ppoll_zero (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscallAtomId + 0x59#64) (rb := rbSys) (qTsp := qTsp) (tspBs := tspBs)
        (hrax.trans hnr) (by rw [hrsi]; exact hnfds0) (by rw [hrdx]; exact htspNe) htspLen
        htspSec htspNsec (hr10.trans hsigmask) (by rw [hrdi]; exact hufdsVa)
      rw [hrdx, bv64_add_ofNat] at hs
      exact X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_intro _ ())) hs)
  refine X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_elim fun _ => X86.Entails.rfl))))))) h

end

end VerifiedLibraries.MuslRustX86
