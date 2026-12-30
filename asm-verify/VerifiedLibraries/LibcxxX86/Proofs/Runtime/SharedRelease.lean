/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Proofs.Vtable
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
public import VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.SharedCount
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# LLVM `libc++` `release_shared` Runtime Proofs (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.SharedRelease`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proofs for the two `memory.cpp` strong-refcount
release atoms on x86-64:
1. `__shared_count::__release_shared()` (`std_1_shared_count_release_sharedAtom`):
   atomic decrement of `shared_owners`, virtual call to `__on_zero_shared` (vtable slot 2)
   when reaching `0`, returning `bool` (`al = 1` iff zero reached).
2. `__shared_weak_count::__release_shared()` (`std_1_shared_weak_count_release_sharedAtom`):
   atomic decrement of `shared_owners`, virtual call to `__on_zero_shared` (vtable slot 2)
   when reaching `0`, followed by weak-count decrement and virtual tail-call to
   `__on_zero_shared_weak` (vtable slot 4) when weak count also reaches `0`.
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

private theorem finish_ret_drop_rel {cfg : RunCfg} {pc retAddr : BitVec 64} {cap : Nat}
    {C Pre PostRes Drop : X86.SepProp} {postFun : X86Regs → X86.SepProp} {rb rbPre : X86Regs}
    [X86.SepPersistent C]
    (hext : cfg.prog.externAt? pc = none) (hcRet : C ⊢ X86.codeAt pc [0xc3#8])
    (hrsp : rbPre.readReg64 .rsp = rb.readReg64 .rsp)
    (hpres : SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)))
    (hpre : Pre ⊢ ((C ∗ X86.regsOwn rbPre ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes) ∗ Drop))
    (hpost : PostRes ⊢ postFun (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))) :
    X86.Reaches cfg pc Pre
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ postFun rb') :=
  finish_ret_step hext hcRet hrsp hpres (X86.Entails.trans hpre (X86.sepConj_elim_left _ _)) hpost

private theorem sysvPreserved_ret_rel {rb rbPre : X86Regs}
    (hdf : rbPre.rflags.df = rb.rflags.df)
    (hrbx : rbPre.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbPre.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbPre.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbPre.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbPre.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbPre.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) :=
  sysvPreserved_of_same_calleeSaved (readReg64_writeReg64_eq _ _ _) hdf
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrbx)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrbp)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr12)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr13)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr14)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr15)

/-! ## 1. `__shared_count::__release_shared` -/

/-- Contract for `__shared_count::__release_shared()`:
    returns a C++ `bool` in the low byte of `rax` (`1` iff `sharedOwners = 0`). -/
@[expose] def sharedCountReleaseSharedSpec (ctrlPtr vptr sharedOwners : BitVec 64)
    (cbExtra cbPost : X86.SepProp) (cbStack : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := if sharedOwners = 0#64 then cbStack + 16 else 8
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.head? = some (.int .w64 ctrlPtr)⌝ ∗
        X86.ptsToU64 (ctrlPtr + 8#64) .full sharedOwners ∗
        (if sharedOwners = 0#64 then X86.ptsToU64 ctrlPtr .full vptr ∗ cbExtra else X86.emp)
      post := fun _ rets =>
        ⌜∃ v : BitVec 64, rets = [.int .w64 v] ∧
          v.truncate 8 = if sharedOwners = 0#64 then 1#8 else 0#8⌝ ∗
        (if sharedOwners = 0#64 then cbPost
         else X86.ptsToU64 (ctrlPtr + 8#64) .full (sharedOwners - 1#64)) }

/-- Shared epilogue (`0x19..0x20`) of `__shared_count::__release_shared`:
    `test rbx, rbx; sete al; pop rbx; ret`. -/
private theorem shared_count_release_epilogue {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rbMid : X86Regs} {retAddr sharedOwners : BitVec 64}
    {cap : Nat} {PostRes : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice std_1_shared_count_release_sharedAtom pl slice = true)
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hrbxMid : rbMid.readReg64 .rbx = sharedOwners)
    (hrspMid : rbMid.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hdfMid : rbMid.rflags.df = rb.rflags.df)
    (hrbpMid : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12Mid : rbMid.readReg64 .r12 = rb.readReg64 .r12)
    (hr13Mid : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14Mid : rbMid.readReg64 .r14 = rb.readReg64 .r14)
    (hr15Mid : rbMid.readReg64 .r15 = rb.readReg64 .r15) :
    let base := pl.atomAddr std_1_shared_count_release_sharedAtom.id
    X86.Reaches cfg (base + 25#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbMid ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ PostRes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        ⌜∃ v : BitVec 64, readCallConvRets sysv6Cc rb' = [.int .w64 v] ∧
          v.truncate 8 = if sharedOwners = 0#64 then 1#8 else 0#8⌝ ∗ PostRes) := by
  intro base
  have hc25 : X86.codeAt base slice ⊢ X86.codeAt (base + 25#64) [0x48#8, 0x85#8, 0xdb#8] :=
    codeAt_atom_noReloc_eq (off := 25) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0x0f#8, 0x94#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq (off := 28) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 31#64) [0x5b#8] :=
    codeAt_atom_noReloc_eq (off := 31) (len := 1) hreal (by decide) (by decide) (by decide)
  have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 32) (len := 1) hreal (by decide) (by decide) (by decide)
  -- 0x19: test rbx, rbx
  refine step_seq_af hc25 (step_test_reg64_self (cfg := cfg) (pc := base + 25#64) (r := .rbx)
    (bs := [0x48#8, 0x85#8, 0xdb#8]) (rb := rbMid) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rbA hagA => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregsA, _, _, hdfA, hzfA, _, _, _⟩ := agreeExcept_af_all hagA
  have hregA : ∀ r, rbA.readReg64 r = rbMid.readReg64 r :=
    fun r => congrArg (fun f => f.get r) hregsA
  have hzfA' : rbA.rflags.zf = decide (sharedOwners = 0#64) := by
    rw [hzfA, hrbxMid]
    exact evalCond_e_logic64 sharedOwners rbMid.rflags.df
  -- 0x1c: sete al
  have hs28 := step_sete_al (cfg := cfg) (pc := base + 28#64) (rb := rbA) (hext _)
  dsimp only at hs28
  refine step_seq hc28 hs28 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let alVal := (rbA.readReg64 .rax &&& 0xffffffffffffff00#64) ||| (if rbA.rflags.zf then 1#64 else 0#64)
  let rbB := rbA.writeReg64 .rax alVal
  have hrbB : rbA.writeReg8 .al (if rbA.rflags.zf then 1#8 else 0#8) = rbB := by
    simp only [rbB, alVal, X86Regs.writeReg8, X86Regs.writeReg64, X86Regs.readReg64]
    cases rbA.rflags.zf <;> rfl
  rw [hrbB]
  -- 0x1f: pop rbx
  have hs31 := step_pop_reg64 (cfg := cfg) (pc := base + 31#64) (bs := [0x5b#8])
    (dst := .rbx) (rb := rbB) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
  have hrspB : rbB.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), hregA .rsp]; exact hrspMid
  simp only [hrspB, BitVec.sub_add_cancel] at hs31
  refine step_seq hc31 hs31 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rbC := (rbB.writeReg64 .rsp (rb.readReg64 .rsp)).writeReg64 .rbx (rb.readReg64 .rbx)
  refine reclaim_pushed_slot (rsp := rb.readReg64 .rsp) (v := rb.readReg64 .rbx) h8 h264
    (by sep_perm) ?_
  have hrspC : rbC.readReg64 .rsp = rb.readReg64 .rsp := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  refine finish_ret_drop_rel (rbPre := rbC) (PostRes := PostRes) (hext _) hc32 hrspC ?_ (by sep_perm) ?_
  · exact sysvPreserved_ret_rel
      (by rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, hdfA, computeLogicFlags_df]; exact hdfMid)
      (readReg64_writeReg64_eq _ _ _)
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hregA .rbp]; exact hrbpMid)
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hregA .r12]; exact hr12Mid)
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hregA .r13]; exact hr13Mid)
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hregA .r14]; exact hr14Mid)
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hregA .r15]; exact hr15Mid)
  · refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
    refine ⟨alVal, ?_, ?_⟩
    · change [Val.int .w64 ((rbC.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax)] = [Val.int .w64 alVal]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    · simp only [alVal, hzfA']
      by_cases hz : sharedOwners = 0#64 <;> simp [hz] <;> bv_omega

theorem shared_count_release_shared_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (ctrlPtr vptr fnPtr sharedOwners : BitVec 64) (qvt : Dfrac)
    (cbExtra cbPost : X86.SepProp) (cbStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_count_release_sharedAtom pl)
    (hvt : ctx ⊢ X86.ptsToU64 (vptr + 16#64) qvt fnPtr)
    (hcb : sharedOwners = 0#64 →
      FnSpecAt cfg fnPtr ctx
        (virtualVoidCallbackSpec ctrlPtr
          (X86.ptsToU64 ctrlPtr .full vptr ∗
            X86.ptsToU64 (ctrlPtr + 8#64) .full 0xffffffffffffffff#64 ∗ cbExtra)
          cbPost cbStack)) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_count_release_sharedAtom.id) ctx
      (sharedCountReleaseSharedSpec ctrlPtr vptr sharedOwners cbExtra cbPost cbStack) := by
  intro rb retAddr cap hsp hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr std_1_shared_count_release_sharedAtom.id
  have hdup : ctx ⊢ CodeAtomLoaded std_1_shared_count_release_sharedAtom pl ∗ ctx :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hdup) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [sharedCountReleaseSharedSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 ctrlPtr)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = ctrlPtr := by injection harg with h; injection h
  have h8 : 8 ≤ cap := by
    dsimp only [sharedCountReleaseSharedSpec] at hcap
    split at hcap <;> omega
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds (by omega) fun hRspGe h264 => ?_
  refine split_stackBytes_pre h8 h264 ?_
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x53#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 1) hreal (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64)
      [0x48#8, 0xc7#8, 0xc3#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] :=
    codeAt_atom_noReloc_eq (off := 1) (len := 7) hreal (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64)
      [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x5f#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 8) (len := 6) hreal (by decide) (by decide) (by decide)
  have hc14 : X86.codeAt base slice ⊢ X86.codeAt (base + 14#64) [0x48#8, 0x85#8, 0xdb#8] :=
    codeAt_atom_noReloc_eq (off := 14) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64) [0x75#8, 0x06#8] :=
    codeAt_atom_noReloc_eq (off := 17) (len := 2) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (ctx ∗ X86.regsOwn rb ∗
      X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8 ∗
      X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.ptsToU64 (ctrlPtr + 8#64) .full sharedOwners ∗
      (if sharedOwners = 0#64 then X86.ptsToU64 ctrlPtr .full vptr ∗ cbExtra else X86.emp)))
    (by sep_perm) ?_
  -- 0x00: push rbx
  refine step_seq hc0 (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x53#8])
    (src := .rbx) (rb := rb) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
  -- 0x01: mov rbx, -1
  refine step_seq hc1 (step_mov_reg64_imm (cfg := cfg) (pc := base + 1#64)
    (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0xc7#8, 0xc3#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .rbx) (rb := rb1) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rbx 0xffffffffffffffff#64
  -- 0x08: lock xadd [rdi + 8], rbx
  have hs8 := step_lock_xadd_mem64_reg64 (cfg := cfg) (pc := base + 8#64) (disp := 8#64)
    (v := sharedOwners) (bs := [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x5f#8, 0x08#8])
    (base := .rdi) (src := .rbx) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  dsimp only at hs8
  have hrdi2 : rb2.readReg64 .rdi = ctrlPtr := hrdi
  have haddM1 : sharedOwners + 0xffffffffffffffff#64 = sharedOwners - 1#64 := by bv_omega
  rw [hrdi2, show rb2.readReg64 .rbx = 0xffffffffffffffff#64 from rfl, add64_compute_val, haddM1] at hs8
  refine step_seq hc8 hs8 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb3 := { rb2.writeReg64 .rbx sharedOwners with
    rflags := (computeAdd .Q64 sharedOwners 0xffffffffffffffff#64 false rb2.rflags.df).2 }
  -- 0x0e: test rbx, rbx
  refine step_seq_af hc14 (step_test_reg64_self (cfg := cfg) (pc := base + 14#64) (r := .rbx)
    (bs := [0x48#8, 0x85#8, 0xdb#8]) (rb := rb3) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb4 hag4 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs4, _, _, hdf4, hzf4, _, _, _⟩ := agreeExcept_af_all hag4
  have hreg4 : ∀ r, rb4.readReg64 r = rb3.readReg64 r :=
    fun r => congrArg (fun f => f.get r) hregs4
  have hne4 : evalCond .ne rb4.rflags = decide (sharedOwners ≠ 0#64) := by
    change (!rb4.rflags.zf) = decide (sharedOwners ≠ 0#64)
    rw [hzf4, show rb3.readReg64 .rbx = sharedOwners from rfl]
    exact evalCond_ne_logic64 sharedOwners rb3.rflags.df
  -- 0x11: jne +6 (to 0x19)
  have hs17 := step_jcc_rel (cfg := cfg) (pc := base + 17#64) (disp := 6#64)
    (bs := [0x75#8, 0x06#8]) (cc := .ne) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  rw [hne4] at hs17
  refine step_seq hc17 hs17 (by sep_perm) ?_
  by_cases hzero : sharedOwners = 0#64
  · -- Zero path: 0x13 `mov rax, [rdi]; call [rax + 16]` then epilogue at 0x19
    subst hzero
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 19#64) [0x48#8, 0x8b#8, 0x07#8] :=
      codeAt_atom_noReloc_eq (off := 19) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 22#64) [0xff#8, 0x50#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 22) (len := 3) hreal (by decide) (by decide) (by decide)
    have hrdi4 : rb4.readReg64 .rdi = ctrlPtr := by rw [hreg4 .rdi]; exact hrdi
    have hs19 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 19#64) (disp := 0#64) (v := vptr)
      (bs := [0x48#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .rdi) (rb := rb4) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrdi4, BitVec.add_zero] at hs19
    refine step_seq hc19 hs19 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb5 := rb4.writeReg64 .rax vptr
    have hrsp5 : rb5.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := hreg4 .rsp
    have halign5 : rspAligned16 (rb5.readReg64 .rsp) := by
      rw [hrsp5]
      exact rspAlignedEntry_sub_frame (frame := 8) hsp (by decide) (by omega)
    have hrsp5Ge : 8 ≤ (rb5.readReg64 .rsp).toNat := by
      rw [hrsp5]
      have hcap16 : cbStack + 16 ≤ cap := by simpa [sharedCountReleaseSharedSpec] using hcap
      have hsub : (rb.readReg64 .rsp - 8#64).toNat = (rb.readReg64 .rsp).toNat - 8 := by
        rw [BitVec.toNat_sub]; simp; omega
      omega
    have hdf5 : rb5.rflags.df = false := by
      rw [rflags_writeReg64, hdf4]; dsimp only [rb3, rb2, rb1]
      rw [computeLogicFlags_df, computeAdd_df]; exact hdf
    have hcapCall : (virtualVoidCallbackSpec ctrlPtr
        (X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 8#64) .full 0xffffffffffffffff#64 ∗ cbExtra)
        cbPost cbStack).stackNeed + 8 ≤ cap - 8 := by
      dsimp only [virtualVoidCallbackSpec, sharedCountReleaseSharedSpec] at hcap ⊢
      simp only [↓reduceIte] at hcap; omega
    have hcall := call_ind_mem64_fnSpecAt (runCfg := cfg) (pc := base + 22#64) (disp := 16#64)
      (target := fnPtr) (base := .rax) (q := qvt) (bs := [0xff#8, 0x50#8, 0x10#8]) (ctx := ctx)
      (fnSpec := virtualVoidCallbackSpec ctrlPtr
        (X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 8#64) .full 0xffffffffffffffff#64 ∗ cbExtra)
        cbPost cbStack)
      (rb := rb5) (cap := cap - 8)
      (hext _) (by decide) (by decide) (by decide) rsp_not_in_sysv6Cc_argLocs
      halign5 hrsp5Ge hdf5 hcapCall (hcb rfl)
    dsimp only [virtualVoidCallbackSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcall
    have hargs5 : (readCallConvArgs sysv6Cc rb5).head? = some (.int .w64 ctrlPtr) := by
      change some (Val.int .w64 (rb5.readReg64 .rdi)) = some (.int .w64 ctrlPtr)
      rw [readReg64_writeReg64_ne _ (by decide), hrdi4]
    rw [hargs5, hrsp5, show rb5.readReg64 .rax = vptr from rfl] at hcall
    have hdupVt : ctx ⊢ X86.ptsToU64 (vptr + 16#64) qvt fnPtr ∗ ctx :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hvt)
    have h0sub1 : (0#64 : BitVec 64) - 1#64 = 0xffffffffffffffff#64 := rfl
    rw [h0sub1]
    refine step_seq hc22 hcall
      (X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ hdupVt)
          (X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.ptsToU64 (vptr + 16#64) qvt fnPtr ∗ ctx ∗ X86.emp ∗ X86.emp ∗
              X86.regsOwn rb5 ∗ X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
              (X86.ptsToU64 ctrlPtr .full vptr ∗
                X86.ptsToU64 (ctrlPtr + 8#64) .full 0xffffffffffffffff#64 ∗ cbExtra)) ∗ _))
            (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))))))) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre
      (P' := ∃ₛ rb6 : X86Regs,
        (⌜rb6.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
          SysvPreserved sysv6Cc (rb5.writeReg64 .rsp (rb.readReg64 .rsp - 8#64 - 8#64)) rb6⌝ ∗
          X86.regsOwn rb6 ∗ X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          X86.ptsToU64 (vptr + 16#64) qvt fnPtr ∗ cbPost) ∗
          (X86.codeAt base slice ∗ X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr))
      (by
        rw [← X86.sepConj_assoc, X86.sepConj_comm (X86.codeAt base slice), X86.sepConj_assoc,
            X86.sepExists_sepConj_left]
        exact X86.sepExists_mono fun _ => by sep_perm) ?_
    refine X86.Reaches.exists_left fun rb6 => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜rb6.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
          SysvPreserved sysv6Cc (rb5.writeReg64 .rsp (rb.readReg64 .rsp - 8#64 - 8#64)) rb6⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hrsp6, hpres6⟩ => ?_
    obtain ⟨h6rbx, h6rbp, h6r12, h6r13, h6r14, h6r15⟩ := hpres6.sysv_gprs lookup_ccSysv6
    have h6df : rb6.rflags.df = rb.rflags.df := by rw [hpres6.df_eq, rflags_writeReg64, hdf5, hdf]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb6 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ cbPost) ∗
          X86.ptsToU64 (vptr + 16#64) qvt fnPtr)) (X86.sepConj_elim_left _ _)) ?_
    exact shared_count_release_epilogue (rb := rb) (rbMid := rb6) (sharedOwners := 0#64)
      hext hreal h8 h264
      (by rw [h6rbx, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .rbx)
      hrsp6 h6df
      (by rw [h6rbp, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .rbp)
      (by rw [h6r12, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .r12)
      (by rw [h6r13, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .r13)
      (by rw [h6r14, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .r14)
      (by rw [h6r15, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .r15)
  · -- Non-zero path: jumps directly to epilogue at 0x19!
    simp only [hzero, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h25 : (17 + ([0x75#8, 0x06#8].length + 6)) = 25 := rfl
    rw [h25]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb4 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.ptsToU64 (ctrlPtr + 8#64) .full (sharedOwners - 1#64)) ∗ ctx))
        (X86.sepConj_elim_left _ _)) ?_
    have hstep := shared_count_release_epilogue (rb := rb) (rbMid := rb4) (sharedOwners := sharedOwners)
      (retAddr := retAddr) (cap := cap) (PostRes := X86.ptsToU64 (ctrlPtr + 8#64) .full (sharedOwners - 1#64))
      hext hreal h8 h264
      (hreg4 .rbx) (hreg4 .rsp)
      (by rw [hdf4, computeLogicFlags_df]; dsimp only [rb3, rb2, rb1]; rw [computeAdd_df, rflags_writeReg64, rflags_writeReg64])
      (hreg4 .rbp) (hreg4 .r12) (hreg4 .r13) (hreg4 .r14) (hreg4 .r15)
    simpa [hzero] using hstep

/-! ## 2. `__shared_weak_count::__release_shared` -/

@[expose] def sharedWeakCountReleaseSharedSpec (ctrlPtr vptr sharedOwners weakAfter : BitVec 64)
    (extraPre afterSharedRes zeroWeakPost : X86.SepProp)
    (onZeroSharedStack onZeroWeakStack : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed :=
    if sharedOwners = 0#64 then
      if weakAfter = 0#64 then Nat.max (onZeroSharedStack + 16) (Nat.max onZeroWeakStack 8)
      else onZeroSharedStack + 16
    else 8
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.head? = some (.int .w64 ctrlPtr)⌝ ∗
        X86.ptsToU64 (ctrlPtr + 8#64) .full sharedOwners ∗
        (if sharedOwners = 0#64 then X86.ptsToU64 ctrlPtr .full vptr ∗ extraPre else X86.emp)
      post := fun _ _ =>
        if sharedOwners = 0#64 then
          if weakAfter = 0#64 then zeroWeakPost
          else
            X86.ptsToU64 ctrlPtr .full vptr ∗
            X86.ptsToU64 (ctrlPtr + 16#64) .full (weakAfter - 1#64) ∗ afterSharedRes
        else X86.ptsToU64 (ctrlPtr + 8#64) .full (sharedOwners - 1#64) }

/-- Shared `pop rbx; ret` epilogue at `0x13..0x14` of `__shared_weak_count::__release_shared`. -/
private theorem shared_weak_release_pop_ret {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rbMid : X86Regs} {retAddr : BitVec 64}
    {cap : Nat} {PostRes : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice std_1_shared_weak_count_release_sharedAtom pl slice = true)
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hrspMid : rbMid.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hdfMid : rbMid.rflags.df = rb.rflags.df)
    (hrbpMid : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12Mid : rbMid.readReg64 .r12 = rb.readReg64 .r12)
    (hr13Mid : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14Mid : rbMid.readReg64 .r14 = rb.readReg64 .r14)
    (hr15Mid : rbMid.readReg64 .r15 = rb.readReg64 .r15) :
    let base := pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id
    X86.Reaches cfg (base + 19#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbMid ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ PostRes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes) := by
  intro base
  have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 19#64) [0x5b#8] :=
    codeAt_atom_noReloc_eq (off := 19) (len := 1) hreal (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 20) (len := 1) hreal (by decide) (by decide) (by decide)
  have hs19 := step_pop_reg64 (cfg := cfg) (pc := base + 19#64) (bs := [0x5b#8])
    (dst := .rbx) (rb := rbMid) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
  simp only [hrspMid, BitVec.sub_add_cancel] at hs19
  refine step_seq hc19 hs19 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rbOut := (rbMid.writeReg64 .rsp (rb.readReg64 .rsp)).writeReg64 .rbx (rb.readReg64 .rbx)
  refine reclaim_pushed_slot (rsp := rb.readReg64 .rsp) (v := rb.readReg64 .rbx) h8 h264
    (by sep_perm) ?_
  have hrspOut : rbOut.readReg64 .rsp = rb.readReg64 .rsp := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  refine finish_ret_drop_rel (rbPre := rbOut) (PostRes := PostRes) (hext _) hc20 hrspOut ?_
    (by sep_perm) X86.Entails.rfl
  exact sysvPreserved_ret_rel (by rw [rflags_writeReg64, rflags_writeReg64]; exact hdfMid)
    (readReg64_writeReg64_eq _ _ _)
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hrbpMid)
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hr12Mid)
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hr13Mid)
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hr14Mid)
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hr15Mid)

/-- Weak-teardown phase (`0x1e..0x40`) of `__shared_weak_count::__release_shared` after
    `__on_zero_shared` returns. -/
private theorem shared_weak_release_after_shared {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {rb rbMid : X86Regs} {retAddr ctrlPtr vptr fnWeak weakAfter : BitVec 64}
    {qvt : Dfrac} {cap onZeroWeakStack : Nat} {afterSharedRes zeroWeakPost : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice std_1_shared_weak_count_release_sharedAtom pl slice = true)
    (hsp : rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false)
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hcapW : weakAfter = 0#64 → onZeroWeakStack ≤ cap)
    (hvtW : ctx ⊢ X86.ptsToU64 (vptr + 32#64) qvt fnWeak)
    (hcbW : weakAfter = 0#64 →
      FnSpecAt cfg fnWeak ctx
        (virtualVoidCallbackSpec ctrlPtr
          (X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 16#64) .full 0#64 ∗ afterSharedRes)
          zeroWeakPost onZeroWeakStack))
    (hrbxMid : rbMid.readReg64 .rbx = ctrlPtr)
    (hrspMid : rbMid.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hdfMid : rbMid.rflags.df = rb.rflags.df)
    (hrbpMid : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12Mid : rbMid.readReg64 .r12 = rb.readReg64 .r12)
    (hr13Mid : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14Mid : rbMid.readReg64 .r14 = rb.readReg64 .r14)
    (hr15Mid : rbMid.readReg64 .r15 = rb.readReg64 .r15) :
    let base := pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id
    X86.Reaches cfg (base + 30#64)
      (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rbMid ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 16#64) .full weakAfter ∗
        afterSharedRes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        if weakAfter = 0#64 then zeroWeakPost
        else
          X86.ptsToU64 ctrlPtr .full vptr ∗
          X86.ptsToU64 (ctrlPtr + 16#64) .full (weakAfter - 1#64) ∗ afterSharedRes) := by
  intro base
  have hc30 : X86.codeAt base slice ⊢ X86.codeAt (base + 30#64) [0x48#8, 0x8b#8, 0x43#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 30) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc34 : X86.codeAt base slice ⊢ X86.codeAt (base + 34#64) [0x48#8, 0x85#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq (off := 34) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc37 : X86.codeAt base slice ⊢ X86.codeAt (base + 37#64) [0x74#8, 0x12#8] :=
    codeAt_atom_noReloc_eq (off := 37) (len := 2) hreal (by decide) (by decide) (by decide)
  -- 0x1e: mov rax, [rbx + 16]
  have hs30 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 30#64) (disp := 16#64) (v := weakAfter)
    (bs := [0x48#8, 0x8b#8, 0x43#8, 0x10#8]) (dst := .rax) (base := .rbx) (rb := rbMid) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrbxMid] at hs30
  refine step_seq hc30 hs30 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb1 := rbMid.writeReg64 .rax weakAfter
  -- 0x22: test rax, rax
  refine step_seq_af hc34 (step_test_reg64_self (cfg := cfg) (pc := base + 34#64) (r := .rax)
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (rb := rb1) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb2 hag2 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
  have hreg2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r :=
    fun r => congrArg (fun f => f.get r) hregs2
  have hzf2' : evalCond .e rb2.rflags = decide (weakAfter = 0#64) := by
    change rb2.rflags.zf = decide (weakAfter = 0#64)
    rw [hzf2]; exact evalCond_e_logic64 weakAfter rb1.rflags.df
  -- 0x25: je +18 (to 0x39)
  have hs37 := step_jcc_rel (cfg := cfg) (pc := base + 37#64) (disp := 18#64)
    (bs := [0x74#8, 0x12#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [hzf2'] at hs37
  refine step_seq hc37 hs37 (by sep_perm) ?_
  by_cases hwz : weakAfter = 0#64
  · -- weakAfter = 0: 0x39 `mov rax, [rbx]; mov rdi, rbx; pop rbx; jmp [rax + 32]`
    subst hwz
    simp only [decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h57 : (37 + ([0x74#8, 0x12#8].length + 18)) = 57 := rfl
    rw [h57]
    have hc57 : X86.codeAt base slice ⊢ X86.codeAt (base + 57#64) [0x48#8, 0x8b#8, 0x03#8] :=
      codeAt_atom_noReloc_eq (off := 57) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc60 : X86.codeAt base slice ⊢ X86.codeAt (base + 60#64) [0x48#8, 0x89#8, 0xdf#8] :=
      codeAt_atom_noReloc_eq (off := 60) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc63 : X86.codeAt base slice ⊢ X86.codeAt (base + 63#64) [0x5b#8] :=
      codeAt_atom_noReloc_eq (off := 63) (len := 1) hreal (by decide) (by decide) (by decide)
    have hc64 : X86.codeAt base slice ⊢ X86.codeAt (base + 64#64) [0xff#8, 0x60#8, 0x20#8] :=
      codeAt_atom_noReloc_eq (off := 64) (len := 3) hreal (by decide) (by decide) (by decide)
    have hrbx2 : rb2.readReg64 .rbx = ctrlPtr := by
      rw [hreg2 .rbx, readReg64_writeReg64_ne _ (by decide)]; exact hrbxMid
    -- 0x39: mov rax, [rbx]
    have hs57 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 57#64) (disp := 0#64) (v := vptr)
      (bs := [0x48#8, 0x8b#8, 0x03#8]) (dst := .rax) (base := .rbx) (rb := rb2) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrbx2, BitVec.add_zero] at hs57
    refine step_seq hc57 hs57 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rax vptr
    -- 0x3c: mov rdi, rbx
    have hs60 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 60#64)
      (bs := [0x48#8, 0x89#8, 0xdf#8]) (dst := .rdi) (src := .rbx) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb3.readReg64 .rbx = ctrlPtr from by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrbx2] at hs60
    refine step_seq hc60 hs60 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb4 := rb3.writeReg64 .rdi ctrlPtr
    -- 0x3f: pop rbx
    have hs63 := step_pop_reg64 (cfg := cfg) (pc := base + 63#64) (bs := [0x5b#8])
      (dst := .rbx) (rb := rb4) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
    have hrsp4 : rb4.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hreg2 .rsp,
          readReg64_writeReg64_ne _ (by decide)]; exact hrspMid
    simp only [hrsp4, BitVec.sub_add_cancel] at hs63
    refine step_seq hc63 hs63 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb5 := (rb4.writeReg64 .rsp (rb.readReg64 .rsp)).writeReg64 .rbx (rb.readReg64 .rbx)
    refine reclaim_pushed_slot (rsp := rb.readReg64 .rsp) (v := rb.readReg64 .rbx) h8 h264
      (by sep_perm) ?_
    -- 0x40: jmp [rax + 32] (tail-call `__on_zero_shared_weak`)
    have hdupVtW : ctx ⊢ X86.ptsToU64 (vptr + 32#64) qvt fnWeak ∗ ctx :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hvtW)
    have hs64 := step_jmpInd_mem64 (cfg := cfg) (pc := base + 64#64) (disp := 32#64) (tgt := fnWeak)
      (bs := [0xff#8, 0x60#8, 0x20#8]) (base := .rax) (rb := rb5) (q := qvt)
      (hext _) (by decide) (by decide) (by decide)
    have hrax5 : rb5.readReg64 .rax = vptr := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    rw [hrax5] at hs64
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
    refine step_seq hc64 hs64
      (X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ hdupVtW) (by sep_perm))) ?_
    have hrsp5 : rb5.readReg64 .rsp = rb.readReg64 .rsp := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have hsp5 : rspAlignedEntry (rb5.readReg64 .rsp) := by rw [hrsp5]; exact hsp
    have hdf5 : rb5.rflags.df = false := by
      rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, hdf2,
          computeLogicFlags_df, rflags_writeReg64, hdfMid]; exact hdf
    have hcallW := hcbW rfl rb5 retAddr cap hsp5 hdf5 (hcapW rfl)
    dsimp only [virtualVoidCallbackSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcallW
    have hargs5 : (readCallConvArgs sysv6Cc rb5).head? = some (.int .w64 ctrlPtr) := by
      change some (Val.int .w64 (rb5.readReg64 .rdi)) = some (.int .w64 ctrlPtr)
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_eq]
    rw [hargs5, hrsp5] at hcallW
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hcallW
    · refine X86.Entails.trans (X86.sepConj_elim_right (X86.codeAt base slice) _) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((ctx ∗ X86.emp ∗ X86.emp ∗ X86.regsOwn rb5 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 16#64) .full 0#64 ∗ afterSharedRes)) ∗
          X86.ptsToU64 (vptr + 32#64) qvt fnWeak)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))
    · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
      refine X86.pure_sepConj_elim_left fun hpresOut => X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
      have hrspOut := hpresOut.rsp_eq
      rw [hrsp5] at hrspOut
      obtain ⟨hOutRbx, hOutRbp, hOutR12, hOutR13, hOutR14, hOutR15⟩ := hpresOut.sysv_gprs lookup_ccSysv6
      exact sysvPreserved_of_same_calleeSaved hrspOut (by rw [hpresOut.df_eq, hdf5, hdf])
        (by rw [hOutRbx]; exact readReg64_writeReg64_eq _ _ _)
        (by rw [hOutRbp, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                hreg2 .rbp, readReg64_writeReg64_ne _ (by decide)]; exact hrbpMid)
        (by rw [hOutR12, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                hreg2 .r12, readReg64_writeReg64_ne _ (by decide)]; exact hr12Mid)
        (by rw [hOutR13, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                hreg2 .r13, readReg64_writeReg64_ne _ (by decide)]; exact hr13Mid)
        (by rw [hOutR14, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                hreg2 .r14, readReg64_writeReg64_ne _ (by decide)]; exact hr14Mid)
        (by rw [hOutR15, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
                hreg2 .r15, readReg64_writeReg64_ne _ (by decide)]; exact hr15Mid)
  · -- weakAfter ≠ 0: 0x27 `mov rax, -1; lock xadd [rbx+16], rax; test rax, rax; jne 0x13`
    simp only [hwz, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hc39 : X86.codeAt base slice ⊢ X86.codeAt (base + 39#64)
        [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] :=
      codeAt_atom_noReloc_eq (off := 39) (len := 7) hreal (by decide) (by decide) (by decide)
    have hc46 : X86.codeAt base slice ⊢ X86.codeAt (base + 46#64)
        [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x43#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 46) (len := 6) hreal (by decide) (by decide) (by decide)
    have hc52 : X86.codeAt base slice ⊢ X86.codeAt (base + 52#64) [0x48#8, 0x85#8, 0xc0#8] :=
      codeAt_atom_noReloc_eq (off := 52) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc55 : X86.codeAt base slice ⊢ X86.codeAt (base + 55#64) [0x75#8, 0xda#8] :=
      codeAt_atom_noReloc_eq (off := 55) (len := 2) hreal (by decide) (by decide) (by decide)
    -- 0x27: mov rax, -1
    refine step_seq hc39 (step_mov_reg64_imm (cfg := cfg) (pc := base + 39#64)
      (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
      (dst := .rax) (rb := rb2) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rax 0xffffffffffffffff#64
    -- 0x2e: lock xadd [rbx + 16], rax
    have hs46 := step_lock_xadd_mem64_reg64 (cfg := cfg) (pc := base + 46#64) (disp := 16#64)
      (v := weakAfter) (bs := [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x43#8, 0x10#8])
      (base := .rbx) (src := .rax) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    dsimp only at hs46
    have hrbx3 : rb3.readReg64 .rbx = ctrlPtr := by
      rw [readReg64_writeReg64_ne _ (by decide), hreg2 .rbx, readReg64_writeReg64_ne _ (by decide)]; exact hrbxMid
    have haddM1 : weakAfter + 0xffffffffffffffff#64 = weakAfter - 1#64 := by bv_omega
    rw [hrbx3, show rb3.readReg64 .rax = 0xffffffffffffffff#64 from rfl, add64_compute_val, haddM1] at hs46
    refine step_seq hc46 hs46 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb4 := { rb3.writeReg64 .rax weakAfter with
      rflags := (computeAdd .Q64 weakAfter 0xffffffffffffffff#64 false rb3.rflags.df).2 }
    -- 0x34: test rax, rax
    refine step_seq_af hc52 (step_test_reg64_self (cfg := cfg) (pc := base + 52#64) (r := .rax)
      (bs := [0x48#8, 0x85#8, 0xc0#8]) (rb := rb4) (hext _) (by decide) (by decide) (by decide))
      (by sep_perm) fun rb5 hag5 => ?_
    rw [bv64_add_ofNat]
    obtain ⟨hregs5, _, _, hdf5, hzf5, _, _, _⟩ := agreeExcept_af_all hag5
    have hreg5 : ∀ r, rb5.readReg64 r = rb4.readReg64 r :=
      fun r => congrArg (fun f => f.get r) hregs5
    have hne5 : evalCond .ne rb5.rflags = true := by
      change (!rb5.rflags.zf) = true
      rw [hzf5, show rb4.readReg64 .rax = weakAfter from rfl]
      have h := evalCond_ne_logic64 weakAfter rb4.rflags.df
      change (!(computeLogicFlags .Q64 weakAfter rb4.rflags.df).1.zf) = true
      have hdec : decide (weakAfter ≠ 0#64) = true := by simp [hwz]
      rw [← hdec]
      exact h
    -- 0x37: jne -38 (taken -> 0x13 = base + 19)
    have hs55 := step_jcc_rel (cfg := cfg) (pc := base + 55#64) (disp := 0xffffffffffffffda#64)
      (bs := [0x75#8, 0xda#8]) (cc := .ne) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    rw [hne5] at hs55
    refine step_seq hc55 hs55 (by sep_perm) ?_
    simp only [↓reduceIte]
    have hpc19 : base + 55#64 + BitVec.ofNat 64 [0x75#8, 0xda#8].length + 0xffffffffffffffda#64 = base + 19#64 := by
      change base + 55#64 + 2#64 + 0xffffffffffffffda#64 = base + 19#64; bv_omega
    rw [hpc19]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb5 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          (X86.ptsToU64 ctrlPtr .full vptr ∗
            X86.ptsToU64 (ctrlPtr + 16#64) .full (weakAfter - 1#64) ∗ afterSharedRes)) ∗ ctx))
        (X86.sepConj_elim_left _ _)) ?_
    exact shared_weak_release_pop_ret (rb := rb) (rbMid := rb5) hext hreal h8 h264
      (by rw [hreg5 .rsp, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hreg2 .rsp, readReg64_writeReg64_ne _ (by decide)]; exact hrspMid)
      (by rw [hdf5]; dsimp only [rb4, rb3]
          rw [computeLogicFlags_df, computeAdd_df, rflags_writeReg64, hdf2, computeLogicFlags_df,
              rflags_writeReg64]; exact hdfMid)
      (by rw [hreg5 .rbp, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hreg2 .rbp, readReg64_writeReg64_ne _ (by decide)]; exact hrbpMid)
      (by rw [hreg5 .r12, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hreg2 .r12, readReg64_writeReg64_ne _ (by decide)]; exact hr12Mid)
      (by rw [hreg5 .r13, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hreg2 .r13, readReg64_writeReg64_ne _ (by decide)]; exact hr13Mid)
      (by rw [hreg5 .r14, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hreg2 .r14, readReg64_writeReg64_ne _ (by decide)]; exact hr14Mid)
      (by rw [hreg5 .r15, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hreg2 .r15, readReg64_writeReg64_ne _ (by decide)]; exact hr15Mid)

theorem shared_weak_count_release_shared_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (ctrlPtr vptr fnShared fnWeak sharedOwners weakAfter : BitVec 64) (qvt : Dfrac)
    (extraPre afterSharedRes zeroWeakPost : X86.SepProp)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl)
    (hvtS : ctx ⊢ X86.ptsToU64 (vptr + 16#64) qvt fnShared)
    (hvtW : ctx ⊢ X86.ptsToU64 (vptr + 32#64) qvt fnWeak)
    (hcbS : sharedOwners = 0#64 →
      FnSpecAt cfg fnShared ctx
        (virtualVoidCallbackSpec ctrlPtr
          (X86.ptsToU64 ctrlPtr .full vptr ∗
            X86.ptsToU64 (ctrlPtr + 8#64) .full 0xffffffffffffffff#64 ∗ extraPre)
          (X86.ptsToU64 ctrlPtr .full vptr ∗
            X86.ptsToU64 (ctrlPtr + 16#64) .full weakAfter ∗ afterSharedRes)
          onZeroSharedStack))
    (hcbW : sharedOwners = 0#64 → weakAfter = 0#64 →
      FnSpecAt cfg fnWeak ctx
        (virtualVoidCallbackSpec ctrlPtr
          (X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 16#64) .full 0#64 ∗ afterSharedRes)
          zeroWeakPost onZeroWeakStack)) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id) ctx
      (sharedWeakCountReleaseSharedSpec ctrlPtr vptr sharedOwners weakAfter
        extraPre afterSharedRes zeroWeakPost onZeroSharedStack onZeroWeakStack) := by
  intro rb retAddr cap hsp hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id
  have hdup : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ ctx :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hdup) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [sharedWeakCountReleaseSharedSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 ctrlPtr)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = ctrlPtr := by injection harg with h; injection h
  have h8 : 8 ≤ cap := by
    dsimp only [sharedWeakCountReleaseSharedSpec] at hcap
    split at hcap
    · split at hcap
      · exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hcap
      · omega
    · omega
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds (by omega) fun hRspGe h264 => ?_
  refine split_stackBytes_pre h8 h264 ?_
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x53#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 1) hreal (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64)
      [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] :=
    codeAt_atom_noReloc_eq (off := 1) (len := 7) hreal (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64)
      [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x47#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 8) (len := 6) hreal (by decide) (by decide) (by decide)
  have hc14 : X86.codeAt base slice ⊢ X86.codeAt (base + 14#64) [0x48#8, 0x85#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq (off := 14) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64) [0x74#8, 0x02#8] :=
    codeAt_atom_noReloc_eq (off := 17) (len := 2) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (ctx ∗ X86.regsOwn rb ∗
      X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8 ∗
      X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.ptsToU64 (ctrlPtr + 8#64) .full sharedOwners ∗
      (if sharedOwners = 0#64 then X86.ptsToU64 ctrlPtr .full vptr ∗ extraPre else X86.emp)))
    (by sep_perm) ?_
  -- 0x00: push rbx
  refine step_seq hc0 (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x53#8])
    (src := .rbx) (rb := rb) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
  -- 0x01: mov rax, -1
  refine step_seq hc1 (step_mov_reg64_imm (cfg := cfg) (pc := base + 1#64)
    (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .rax) (rb := rb1) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rax 0xffffffffffffffff#64
  -- 0x08: lock xadd [rdi + 8], rax
  have hs8 := step_lock_xadd_mem64_reg64 (cfg := cfg) (pc := base + 8#64) (disp := 8#64)
    (v := sharedOwners) (bs := [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x47#8, 0x08#8])
    (base := .rdi) (src := .rax) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  dsimp only at hs8
  have haddM1 : sharedOwners + 0xffffffffffffffff#64 = sharedOwners - 1#64 := by bv_omega
  rw [show rb2.readReg64 .rdi = ctrlPtr from hrdi,
      show rb2.readReg64 .rax = 0xffffffffffffffff#64 from rfl, add64_compute_val, haddM1] at hs8
  refine step_seq hc8 hs8 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb3 := { rb2.writeReg64 .rax sharedOwners with
    rflags := (computeAdd .Q64 sharedOwners 0xffffffffffffffff#64 false rb2.rflags.df).2 }
  -- 0x0e: test rax, rax
  refine step_seq_af hc14 (step_test_reg64_self (cfg := cfg) (pc := base + 14#64) (r := .rax)
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (rb := rb3) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb4 hag4 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs4, _, _, hdf4, hzf4, _, _, _⟩ := agreeExcept_af_all hag4
  have hreg4 : ∀ r, rb4.readReg64 r = rb3.readReg64 r :=
    fun r => congrArg (fun f => f.get r) hregs4
  have heq4 : evalCond .e rb4.rflags = decide (sharedOwners = 0#64) := by
    change rb4.rflags.zf = decide (sharedOwners = 0#64)
    rw [hzf4, show rb3.readReg64 .rax = sharedOwners from rfl]
    exact evalCond_e_logic64 sharedOwners rb3.rflags.df
  -- 0x11: je +2 (to 0x15)
  have hs17 := step_jcc_rel (cfg := cfg) (pc := base + 17#64) (disp := 2#64)
    (bs := [0x74#8, 0x02#8]) (cc := .e) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  rw [heq4] at hs17
  refine step_seq hc17 hs17 (by sep_perm) ?_
  by_cases hzero : sharedOwners = 0#64
  · -- Zero strong owners: 0x15 `mov rax, [rdi]; mov rbx, rdi; call [rax + 16]` then `0x1e`
    subst hzero
    simp only [decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h21 : (17 + ([0x74#8, 0x02#8].length + 2)) = 21 := rfl
    rw [h21]
    have hc21 : X86.codeAt base slice ⊢ X86.codeAt (base + 21#64) [0x48#8, 0x8b#8, 0x07#8] :=
      codeAt_atom_noReloc_eq (off := 21) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 24#64) [0x48#8, 0x89#8, 0xfb#8] :=
      codeAt_atom_noReloc_eq (off := 24) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0xff#8, 0x50#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 27) (len := 3) hreal (by decide) (by decide) (by decide)
    have hrdi4 : rb4.readReg64 .rdi = ctrlPtr := by rw [hreg4 .rdi]; exact hrdi
    -- 0x15: mov rax, [rdi]
    have hs21 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 21#64) (disp := 0#64) (v := vptr)
      (bs := [0x48#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .rdi) (rb := rb4) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrdi4, BitVec.add_zero] at hs21
    refine step_seq hc21 hs21 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb5 := rb4.writeReg64 .rax vptr
    -- 0x18: mov rbx, rdi
    have hs24 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 24#64)
      (bs := [0x48#8, 0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi) (rb := rb5)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb5.readReg64 .rdi = ctrlPtr from by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrdi4] at hs24
    refine step_seq hc24 hs24 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb6 := rb5.writeReg64 .rbx ctrlPtr
    -- 0x1b: call [rax + 16] (`__on_zero_shared`)
    have hrsp6 : rb6.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .rsp
    have hcapS : onZeroSharedStack + 16 ≤ cap := by
      dsimp only [sharedWeakCountReleaseSharedSpec] at hcap
      simp only [↓reduceIte] at hcap
      split at hcap
      · exact Nat.le_trans (Nat.le_max_left _ _) hcap
      · exact hcap
    have halign6 : rspAligned16 (rb6.readReg64 .rsp) := by
      rw [hrsp6]
      exact rspAlignedEntry_sub_frame (frame := 8) hsp (by decide) (by omega)
    have hrsp6Ge : 8 ≤ (rb6.readReg64 .rsp).toNat := by
      rw [hrsp6]
      have hsub : (rb.readReg64 .rsp - 8#64).toNat = (rb.readReg64 .rsp).toNat - 8 := by
        rw [BitVec.toNat_sub]; simp; omega
      omega
    have hdf6 : rb6.rflags.df = false := by
      rw [rflags_writeReg64, rflags_writeReg64, hdf4]; dsimp only [rb3, rb2, rb1]
      rw [computeLogicFlags_df, computeAdd_df]; exact hdf
    have hcallS := call_ind_mem64_fnSpecAt (runCfg := cfg) (pc := base + 27#64) (disp := 16#64)
      (target := fnShared) (base := .rax) (q := qvt) (bs := [0xff#8, 0x50#8, 0x10#8]) (ctx := ctx)
      (fnSpec := virtualVoidCallbackSpec ctrlPtr
        (X86.ptsToU64 ctrlPtr .full vptr ∗
          X86.ptsToU64 (ctrlPtr + 8#64) .full 0xffffffffffffffff#64 ∗ extraPre)
        (X86.ptsToU64 ctrlPtr .full vptr ∗
          X86.ptsToU64 (ctrlPtr + 16#64) .full weakAfter ∗ afterSharedRes)
        onZeroSharedStack)
      (rb := rb6) (cap := cap - 8)
      (hext _) (by decide) (by decide) (by decide) rsp_not_in_sysv6Cc_argLocs
      halign6 hrsp6Ge hdf6 (by dsimp only [virtualVoidCallbackSpec]; omega) (hcbS rfl)
    dsimp only [virtualVoidCallbackSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcallS
    have hargs6 : (readCallConvArgs sysv6Cc rb6).head? = some (.int .w64 ctrlPtr) := by
      change some (Val.int .w64 (rb6.readReg64 .rdi)) = some (.int .w64 ctrlPtr)
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi4]
    have hrax6 : rb6.readReg64 .rax = vptr := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    rw [hargs6, hrsp6, hrax6] at hcallS
    have hdupCtx : ctx ⊢ ctx ∗ ctx := X86.Entails.of_eq (X86.pers_dup ctx)
    have hdupVtS : ctx ⊢ X86.ptsToU64 (vptr + 16#64) qvt fnShared ∗ ctx ∗ ctx :=
      X86.Entails.trans hdupCtx (X86.sepConj_mono hvtS hdupCtx)
    have h0sub1 : (0#64 : BitVec 64) - 1#64 = 0xffffffffffffffff#64 := rfl
    rw [h0sub1]
    refine step_seq hc27 hcallS
      (X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ hdupVtS)
          (X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.ptsToU64 (vptr + 16#64) qvt fnShared ∗ ctx ∗ X86.emp ∗ X86.emp ∗
              X86.regsOwn rb6 ∗ X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
              (X86.ptsToU64 ctrlPtr .full vptr ∗
                X86.ptsToU64 (ctrlPtr + 8#64) .full 0xffffffffffffffff#64 ∗ extraPre)) ∗ _))
            (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))))))) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre
      (P' := ∃ₛ rb7 : X86Regs,
        (⌜rb7.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
          SysvPreserved sysv6Cc (rb6.writeReg64 .rsp (rb.readReg64 .rsp - 8#64 - 8#64)) rb7⌝ ∗
          X86.regsOwn rb7 ∗ X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          X86.ptsToU64 (vptr + 16#64) qvt fnShared ∗
          (X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 16#64) .full weakAfter ∗ afterSharedRes)) ∗
          (X86.codeAt base slice ∗ ctx ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr))
      (by
        rw [← X86.sepConj_assoc, X86.sepConj_comm (X86.codeAt base slice), X86.sepConj_assoc,
            X86.sepExists_sepConj_left]
        exact X86.sepExists_mono fun _ => by sep_perm) ?_
    refine X86.Reaches.exists_left fun rb7 => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜rb7.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
          SysvPreserved sysv6Cc (rb6.writeReg64 .rsp (rb.readReg64 .rsp - 8#64 - 8#64)) rb7⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hrsp7, hpres7⟩ => ?_
    obtain ⟨h7rbx, h7rbp, h7r12, h7r13, h7r14, h7r15⟩ := hpres7.sysv_gprs lookup_ccSysv6
    have h7df : rb7.rflags.df = rb.rflags.df := by rw [hpres7.df_eq, rflags_writeReg64, hdf6, hdf]
    have hcapW : weakAfter = 0#64 → onZeroWeakStack ≤ cap := by
      intro hwz
      dsimp only [sharedWeakCountReleaseSharedSpec] at hcap
      simp only [hwz, ↓reduceIte] at hcap
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hcap
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb7 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 16#64) .full weakAfter ∗
          afterSharedRes) ∗ X86.ptsToU64 (vptr + 16#64) qvt fnShared))
        (X86.sepConj_elim_left _ _)) ?_
    exact shared_weak_release_after_shared (rb := rb) (rbMid := rb7)
      hext hreal hsp hdf h8 h264 hcapW hvtW (hcbW rfl)
      (by rw [h7rbx, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
      hrsp7 h7df
      (by rw [h7rbp, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .rbp)
      (by rw [h7r12, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .r12)
      (by rw [h7r13, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .r13)
      (by rw [h7r14, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .r14)
      (by rw [h7r15, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide)]; exact hreg4 .r15)
  · -- Non-zero strong owners: falls through to `0x13: pop rbx; ret`!
    simp only [hzero, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb4 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.ptsToU64 (ctrlPtr + 8#64) .full (sharedOwners - 1#64)) ∗ ctx))
        (X86.sepConj_elim_left _ _)) ?_
    exact shared_weak_release_pop_ret (rb := rb) (rbMid := rb4) hext hreal h8 h264
      (hreg4 .rsp)
      (by rw [hdf4]; dsimp only [rb3, rb2, rb1]; rw [computeLogicFlags_df, computeAdd_df]; rfl)
      (hreg4 .rbp) (hreg4 .r12) (hreg4 .r13) (hreg4 .r14) (hreg4 .r15)

end VerifiedLibraries.LibcxxX86

end
