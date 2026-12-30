/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.VmOps
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl `mmap`, `mremap`, & Allocator Dependencies (`VerifiedLibraries.MuslRustX86.Proofs.VmMmap`)

Proves canonical `ProofLib.X86.ABI.FnSpecAt` contracts for `mmap`/`__mmap` (`mmapAtom`,
covering anonymous RW, zero-filled RW, `PROT_NONE`, recyclable `vmaTokenAt`, and `MAP_FIXED`)
and `mremap`/`__mremap` (`mremapAtom`, raw and `vmaTokenAt`), together with the
`MuslRustX86AllocDepsIface` and `MuslRustX86AllocVmaDepsIface` bundles used by `MallocngX86`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

private theorem reaches_pure_right {cfg : RunCfg} {pc : BitVec 64} {φ : Prop}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : φ → X86.Reaches cfg pc P post) :
    X86.Reaches cfg pc (P ∗ ⌜φ⌝) post :=
  X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_comm _ _)) (X86.Reaches.pure_left h)

private theorem reaches_pure_mid {cfg : RunCfg} {pc : BitVec 64} {φ : Prop}
    {A B : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : φ → X86.Reaches cfg pc (A ∗ B) post) :
    X86.Reaches cfg pc (A ∗ ⌜φ⌝ ∗ B) post := by
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.pure_left h)
  rw [← X86.sepConj_assoc, X86.sepConj_comm A ⌜φ⌝, X86.sepConj_assoc]
  exact X86.Entails.rfl

private theorem reaches_sepOr_elim {cfg : RunCfg} {pc : BitVec 64} {P Q : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hp : X86.Reaches cfg pc P post) (hq : X86.Reaches cfg pc Q post) :
    X86.Reaches cfg pc (P ∨ₛ Q) post := by
  refine X86.Reaches.mono_pre (P' := ∃ₛ b : Bool, if b then P else Q) ?_ ?_
  · exact X86.sepOr_elim
      (X86.sepExists_intro (fun b : Bool => if b then P else Q) true)
      (X86.sepExists_intro (fun b : Bool => if b then P else Q) false)
  · refine X86.Reaches.exists_left fun b => ?_
    cases b <;> assumption

private theorem step_movabs_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movabs dst imm, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst imm)) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_test_reg8low_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 (Reg8.lowOfReg64 r)) (.imm imm), bs.length)) :
    let v := (((rb.readReg64 r).truncate 8).zeroExtend 64 &&& (imm &&& opSizeMask .B8)) &&& opSizeMask .B8
    let rf := (computeLogicFlags .B8 v rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro v rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize]
  have h8 : s.readReg8 (Reg8.lowOfReg64 r) = (s.readReg64 r).truncate 8 := by cases r <;> rfl
  rw [h8]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem base_lt_syscallErrThreshold {base : BitVec 64} {size : Nat}
    (hlim : base.toNat + size ≤ X86_USER_VA_LIMIT.toNat) :
    base < syscallErrThreshold := by
  rw [BitVec.lt_def]
  have h1 : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  have h2 : syscallErrThreshold.toNat = 0xfffffffffffff001 := rfl
  omega

private theorem base_ne_neg1 {base : BitVec 64} {size : Nat}
    (hlim : base.toNat + size ≤ X86_USER_VA_LIMIT.toNat) :
    base ≠ 0xffffffffffffffff#64 := by
  intro h
  have h1 : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  have h2 : base.toNat = (0xffffffffffffffff#64).toNat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h2
  omega

private theorem errRet_ge_syscallErrThreshold {errRet : BitVec 64}
    (herr : errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET) :
    ¬ (errRet < syscallErrThreshold) := by
  rcases herr with rfl | rfl <;> decide

private theorem len_not_gt_mmapCap {aLen : BitVec 64}
    (hle : aLen.toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat) :
    ¬ (0x7ffffffffffffffe#64 < aLen) := by
  rw [BitVec.lt_def]; omega

private theorem signExtend_prot_rw {x : BitVec 64}
    (h : x.truncate 32 = AsmCore.MMAP_PROT_RW.truncate 32) :
    (x.truncate 32).signExtend 64 = AsmCore.MMAP_PROT_RW := by
  rw [h]; decide

private theorem signExtend_prot_none {x : BitVec 64}
    (h : x.truncate 32 = AsmCore.MMAP_PROT_NONE.truncate 32) :
    (x.truncate 32).signExtend 64 = AsmCore.MMAP_PROT_NONE := by
  rw [h]; decide

private theorem signExtend_flags_anon {x : BitVec 64}
    (h : x.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON.truncate 32 ∨
         x.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK.truncate 32) :
    (x.truncate 32).signExtend 64 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
    (x.truncate 32).signExtend 64 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK := by
  rcases h with h | h <;> rw [h]
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)

private theorem signExtend_flags_fixed {x : BitVec 64}
    (h : x.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED.truncate 32) :
    (x.truncate 32).signExtend 64 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED := by
  rw [h]; decide

private theorem signExtend_mremap_maymove {x : BitVec 64}
    (h : x.truncate 32 = AsmCore.MREMAP_MAYMOVE.truncate 32) :
    (x.truncate 32).signExtend 64 = AsmCore.MREMAP_MAYMOVE := by
  rw [h]; decide

private theorem flags_maymove_bit2_false {x : BitVec 64}
    (h : x.truncate 32 = AsmCore.MREMAP_MAYMOVE.truncate 32) :
    (((x.truncate 32).zeroExtend 64).truncate 8).zeroExtend 64 &&& 2#64 = 0#64 := by
  rw [h]; decide

private theorem sysvPreserved_of_pre_tail {rb0 rb1 rb2 : X86Regs}
    (hrsp : rb1.readReg64 .rsp = rb0.readReg64 .rsp)
    (hdf : rb1.rflags.df = rb0.rflags.df)
    (hcal : ∀ loc ∈ sysv6Cc.preservedLocs, x86LocEnv rb1 loc = x86LocEnv rb0 loc)
    (h12 : SysvPreserved sysv6Cc rb1 rb2) :
    SysvPreserved sysv6Cc rb0 rb2 :=
  ⟨h12.1.trans (congrArg (· + 8#64) hrsp), h12.2.1.trans hdf,
   fun loc hloc => (h12.2.2 loc hloc).trans (hcal loc hloc)⟩

/-! ## 1. `mmap` / `__mmap` (`mmapAtom`) -/

/-- Shared tail of `__mmap` starting at offset `0x29`: sign-extends `prot`/`flags`/`fd`,
    executes `SYSCALL` (`__NR_mmap = 9`), checks `rax ≠ -1`, restores the frame, and
    tail-jumps to `__syscall_ret`. -/
private theorem mmap_tail {cfg : RunCfg} {pl : LinkPlacement}
    {base rsp retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {rb0 rbCur : X86Regs} {Ppre : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    {prot64 flags64 : BitVec 64} {size : Nat}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86VmPlacement pl)
    (hreal : codeAtomRealizesSlice mmapAtom pl slice)
    (hbase : base = pl.atomAddr mmapAtomId)
    (halign : X86.rspAlignedEntry rsp)
    (hcap : 56 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hdf : rbCur.rflags.df = false)
    (hrsp_cur : rbCur.readReg64 .rsp = rsp - 56#64)
    (hprot : ((rbCur.readReg64 .rdx).truncate 32).signExtend 64 = prot64)
    (hflags : ((rbCur.readReg64 .rbx).truncate 32).signExtend 64 = flags64)
    (hcal : rbCur.readReg64 .rbp = rb0.readReg64 .rbp ∧
            rbCur.readReg64 .r13 = rb0.readReg64 .r13 ∧
            rbCur.readReg64 .r14 = rb0.readReg64 .r14 ∧
            rbCur.readReg64 .r15 = rb0.readReg64 .r15)
    (hr0_rsp : rb0.readReg64 .rsp = rsp)
    (hr0_df : rb0.rflags.df = false)
    (hSys : ∀ rbSys : X86Regs,
      rbSys.readReg64 .rax = X86.__NR_mmap →
      rbSys.readReg64 .rdi = rbCur.readReg64 .r12 →
      rbSys.readReg64 .rsi = rbCur.readReg64 .rsi →
      rbSys.readReg64 .rdx = prot64 →
      rbSys.readReg64 .r10 = flags64 →
      rbSys.readReg64 .r9 = rbCur.readReg64 .r9 →
      X86.Reaches cfg (base + 0x3a#64)
        (X86.codeAt (base + 0x3a#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rbSys ∗ Ppre)
        (fun pc' => ⌜pc' = base + 0x3c#64⌝ ∗
          ∃ₛ mappedBase : BitVec 64,
            ⌜AsmCore.MMAP_MIN_ADDR ≤ mappedBase.toNat ∧
             mappedBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
             mappedBase.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            X86.Reaches.afterSyscallRegsOwn rbSys mappedBase ∗
            Q mappedBase)) :
    X86.Reaches cfg (base + 0x29#64)
      (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rbCur ∗
        X86.ptsToU64 (rsp - 16#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToUninit (rsp - 56#64) 40 ∗
        X86.stackBytes (rsp - 56#64) (cap - 56) ∗
        X86.retSlot rsp retAddr ∗
        Ppre ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes rsp cap ∗
          (∃ₛ mappedBase : BitVec 64,
            ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 mappedBase] ∧
             AsmCore.MMAP_MIN_ADDR ≤ mappedBase.toNat ∧
             mappedBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
             mappedBase.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            Q mappedBase)) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  subst hbase
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlenSlice : slice.length = 190 := hb.1
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 190 → sliceHasNoReloc mmapAtom.relocs off len = true →
      (mmapAtom.bytes.drop off).take len = sub →
      X86.codeAt (pl.atomAddr mmapAtomId) slice ⊢ X86.codeAt (pl.atomAddr mmapAtomId + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
    rw [heq, hsub] at h; exact h
  let base := pl.atomAddr mmapAtomId
  have hc29 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x29#64) [0x48#8, 0x63#8, 0xd2#8] :=
    hno 0x29 3 _ (by decide) (by decide) (by decide)
  have hc2c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2c#64) [0x4c#8, 0x63#8, 0xd3#8] :=
    hno 0x2c 3 _ (by decide) (by decide) (by decide)
  have hc2f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2f#64) [0x4d#8, 0x63#8, 0xc0#8] :=
    hno 0x2f 3 _ (by decide) (by decide) (by decide)
  have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x32#64) [0xb8#8, 0x09#8, 0x00#8, 0x00#8, 0x00#8] :=
    hno 0x32 5 _ (by decide) (by decide) (by decide)
  have hc37 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x37#64) [0x4c#8, 0x89#8, 0xe7#8] :=
    hno 0x37 3 _ (by decide) (by decide) (by decide)
  have hc3a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3a#64) X86.Reaches.syscallBytes :=
    hno 0x3a 2 _ (by decide) (by decide) (by decide)
  have hc3c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3c#64) [0x48#8, 0x89#8, 0xc7#8] :=
    hno 0x3c 3 _ (by decide) (by decide) (by decide)
  have hc3f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3f#64) [0x48#8, 0x83#8, 0xf8#8, 0xff#8] :=
    hno 0x3f 4 _ (by decide) (by decide) (by decide)
  have hc43 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x43#64) [0x75#8, 0x16#8] :=
    hno 0x43 2 _ (by decide) (by decide) (by decide)
  have hc5b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x5b#64) [0x48#8, 0x83#8, 0xc4#8, 0x28#8] :=
    hno 0x5b 4 _ (by decide) (by decide) (by decide)
  have hc5f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x5f#64) [0x5b#8] :=
    hno 0x5f 1 _ (by decide) (by decide) (by decide)
  have hc60 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x60#64) [0x41#8, 0x5c#8] :=
    hno 0x60 2 _ (by decide) (by decide) (by decide)
  have hTgtRet : (base + BitVec.ofNat 64 0x67) + (X86.Obj.word32OfBytesLE slice 0x63).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x63, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by simp [mmapAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [mmapAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.syscall_ret_def 0x67
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_ret_addr]
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0x63) (by omega)
  have hc62 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x62#64) [0xe9#8, r0, r1, r2, r3] := by
    have h := codeAt_atom_subslice hreal (off := 0x62) (len := 5) (by omega)
    have hsp := list_take_split slice 0x62 1 4
    have hbyte : (mmapAtom.bytes.drop 0x62).take 1 = [0xe9#8] := by decide
    have hop : (slice.drop 0x62).take 1 = [0xe9#8] :=
      (codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x62) (len := 1) (by decide)).trans hbyte
    rw [hsp, hop, hRBs] at h; exact h
  -- 29: movslq %edx, %rdx
  let rb1 := rbCur.writeReg64 .rdx prot64
  have hs29 : X86.Reaches cfg (base + 0x29#64)
      (X86.codeAt (base + 0x29#64) [0x48#8, 0x63#8, 0xd2#8] ∗ X86.regsOwn rbCur)
      (fun pc' => ⌜pc' = base + 0x2c#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0x29#64)
      (bs := [0x48#8, 0x63#8, 0xd2#8]) (dst := .rdx) (src := .rdx) (rb := rbCur)
      (hext _) (by decide) (by decide) (by decide)
    rw [hprot] at h; simpa [rb1, bv64_add_ofNat] using h
  refine step_bind hc29 hs29 (by sep_perm) ?_
  -- 2c: movslq %ebx, %r10
  let rb2 := rb1.writeReg64 .r10 flags64
  have hs2c : X86.Reaches cfg (base + 0x2c#64)
      (X86.codeAt (base + 0x2c#64) [0x4c#8, 0x63#8, 0xd3#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 0x2f#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0x2c#64)
      (bs := [0x4c#8, 0x63#8, 0xd3#8]) (dst := .r10) (src := .rbx) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    have hbx : rb1.readReg64 .rbx = rbCur.readReg64 .rbx := rfl
    rw [hbx, hflags] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc2c hs2c (by sep_perm) ?_
  -- 2f: movslq %r8d, %r8
  let rb3 := rb2.writeReg64 .r8 (((rb2.readReg64 .r8).truncate 32).signExtend 64)
  have hs2f : X86.Reaches cfg (base + 0x2f#64)
      (X86.codeAt (base + 0x2f#64) [0x4d#8, 0x63#8, 0xc0#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 0x32#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0x2f#64)
      (bs := [0x4d#8, 0x63#8, 0xc0#8]) (dst := .r8) (src := .r8) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc2f hs2f (by sep_perm) ?_
  -- 32: mov $9, %eax
  let rb4 := rb3.writeReg64 .rax 9#64
  have hs32 : X86.Reaches cfg (base + 0x32#64)
      (X86.codeAt (base + 0x32#64) [0xb8#8, 0x09#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 0x37#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x32#64) (imm := 9#64)
      (bs := [0xb8#8, 0x09#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    simpa [rb4, bv64_add_ofNat] using h
  refine step_bind hc32 hs32 (by sep_perm) ?_
  -- 37: mov %r12, %rdi
  let rb5 := rb4.writeReg64 .rdi (rbCur.readReg64 .r12)
  have hs37 : X86.Reaches cfg (base + 0x37#64)
      (X86.codeAt (base + 0x37#64) [0x4c#8, 0x89#8, 0xe7#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 0x3a#64⌝ ∗ X86.regsOwn rb5) := by
    have hr12 : rb4.readReg64 .r12 = rbCur.readReg64 .r12 := rfl
    exact step_mov64_eq (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hr12 rfl
  refine step_bind hc37 hs37 (by sep_perm) ?_
  -- 3a: syscall (__NR_mmap = 9)
  have hS := hSys rb5 rfl rfl rfl rfl rfl rfl
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre (by sep_perm)
      (X86.Reaches.frame
        (CodeAtomLoaded syscall_retAtom pl ∗
          X86.ptsToU64 (rsp - 16#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToUninit (rsp - 56#64) 40 ∗
          X86.stackBytes (rsp - 56#64) (cap - 56) ∗
          X86.retSlot rsp retAddr ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
        (step_with_code hc3a hS)))
    (fun pc1 => ?_)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc1 = base + 0x3c#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpc1 => ?_; subst hpc1
  refine X86.Reaches.mono_pre (by
      sep_perm : _ ⊢ ((∃ₛ mappedBase : BitVec 64,
        ⌜AsmCore.MMAP_MIN_ADDR ≤ mappedBase.toNat ∧
         mappedBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
         mappedBase.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.Reaches.afterSyscallRegsOwn rb5 mappedBase ∗
        Q mappedBase) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun mappedBase => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜AsmCore.MMAP_MIN_ADDR ≤ mappedBase.toNat ∧
            mappedBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
            mappedBase.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hmin, hpg, hlim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.Reaches.afterSyscallRegsOwn rb5 mappedBase ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rb6 := X86.Reaches.afterSyscallRegs rb5 rcx' r11' mappedBase
  -- 3c: mov %rax, %rdi
  let rb7 := rb6.writeReg64 .rdi mappedBase
  have hs3c : X86.Reaches cfg (base + 0x3c#64)
      (X86.codeAt (base + 0x3c#64) [0x48#8, 0x89#8, 0xc7#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 0x3f#64⌝ ∗ X86.regsOwn rb7) :=
    step_mov64_eq (dst := .rdi) (src := .rax) (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl
  refine step_bind hc3c hs3c (by sep_perm) ?_
  -- 3f: cmp $-1, %rax
  let rf8 := (computeSub .Q64 mappedBase 0xffffffffffffffff#64 false rb7.rflags.df).2
  let rb8 := rb7.setRFlags rf8
  have hs3f : X86.Reaches cfg (base + 0x3f#64)
      (X86.codeAt (base + 0x3f#64) [0x48#8, 0x83#8, 0xf8#8, 0xff#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x43#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x3f#64) (imm := 0xffffffffffffffff#64)
      (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (r := .rax) (rb := rb7)
      (hext _) (by decide) (by decide) (by decide)
    have hrax7 : rb7.readReg64 .rax = mappedBase := rfl
    rw [hrax7] at h; simpa [rb8, rf8, bv64_add_ofNat] using h
  refine step_bind hc3f hs3f (by sep_perm) ?_
  -- 43: jne 5b (taken since mappedBase ≠ -1)
  have hjne : evalCond .ne rb8.rflags = true := by
    change evalCond .ne (computeSub .Q64 mappedBase 0xffffffffffffffff#64 false rb7.rflags.df).2 = true
    rw [evalCond_jne_subFlags]
    have hne := base_ne_neg1 hlim
    refine decide_eq_true ?_
    change ((mappedBase &&& 0xffffffffffffffff#64) - (0xffffffffffffffff#64 &&& 0xffffffffffffffff#64)) &&&
      0xffffffffffffffff#64 ≠ 0#64
    have hm : ∀ x : BitVec 64, x &&& 0xffffffffffffffff#64 = x :=
      fun x => by change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes
    rw [hm, hm, hm]
    intro h; exact hne (by bv_omega)
  have hs43 : X86.Reaches cfg (base + 0x43#64)
      (X86.codeAt (base + 0x43#64) [0x75#8, 0x16#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 0x5b#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x43#64) (disp := 0x16#64)
      (bs := [0x75#8, 0x16#8]) (cc := .ne) (rb := rb8)
      (hext _) (by decide) (by decide) (by decide)
    simpa [hjne, bv64_add_ofNat] using h
  refine step_bind hc43 hs43 (by sep_perm) ?_
  -- 5b: add $0x28, %rsp
  have hrsp8 : rb8.readReg64 .rsp = rsp - 56#64 := hrsp_cur
  let rf9 := (computeAdd .Q64 (rsp - 56#64) 0x28#64 false rb8.rflags.df).2
  let rb9 := (rb8.writeReg64 .rsp (rsp - 16#64)).setRFlags rf9
  have hs5b : X86.Reaches cfg (base + 0x5b#64)
      (X86.codeAt (base + 0x5b#64) [0x48#8, 0x83#8, 0xc4#8, 0x28#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 0x5f#64⌝ ∗ X86.regsOwn rb9) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x5b#64) (imm := 0x28#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x28#8]) (r := .rsp) (rb := rb8)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hrsp8] at h
    have hadd56 : rsp - 56#64 + 0x28#64 = rsp - 16#64 := by bv_omega
    rw [hadd56] at h; simpa [rb9, rf9, bv64_add_ofNat] using h
  refine step_bind hc5b hs5b (by sep_perm) ?_
  have hrsp9 : rb9.readReg64 .rsp = rsp - 16#64 := rfl
  -- 5f: pop %rbx
  let rb10 := (rb9.writeReg64 .rsp (rsp - 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  have hs5f : X86.Reaches cfg (base + 0x5f#64)
      (X86.codeAt (base + 0x5f#64) [0x5b#8] ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (rsp - 16#64) .full (rb0.readReg64 .rbx))
      (fun pc' => ⌜pc' = base + 0x60#64⌝ ∗ X86.regsOwn rb10 ∗
        X86.ptsToU64 (rsp - 16#64) .full (rb0.readReg64 .rbx)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x5f#64) (bs := [0x5b#8]) (dst := .rbx) (rb := rb9)
      (q := .full) (v := rb0.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hrsp9] at h
    have h8 : rsp - 16#64 + 8#64 = rsp - 8#64 := by bv_omega
    rw [h8] at h; simpa [rb10, bv64_add_ofNat] using h
  refine step_bind hc5f hs5f (by sep_perm) ?_
  -- 60: pop %r12
  let rb11 := (rb10.writeReg64 .rsp rsp).writeReg64 .r12 (rb0.readReg64 .r12)
  have hs60 : X86.Reaches cfg (base + 0x60#64)
      (X86.codeAt (base + 0x60#64) [0x41#8, 0x5c#8] ∗ X86.regsOwn rb10 ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb0.readReg64 .r12))
      (fun pc' => ⌜pc' = base + 0x62#64⌝ ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb0.readReg64 .r12)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x60#64) (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb10)
      (q := .full) (v := rb0.readReg64 .r12) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h
    have hrsp10 : rb10.readReg64 .rsp = rsp - 8#64 := rfl
    rw [hrsp10] at h
    have h8 : rsp - 8#64 + 8#64 = rsp := by bv_omega
    rw [h8] at h; simpa [rb11, bv64_add_ofNat] using h
  refine step_bind hc60 hs60 (by sep_perm) ?_
  -- Reclaim pushed rbx & r12 slots into `stackBytes rsp cap` before tail-jumping to `__syscall_ret`
  have hsb56 : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - 56#64) (cap - 56) ∗ X86.ptsToUninit (rsp - 56#64) 56 :=
    X86.stackBytes_split_eq hcap hcap264
  have hsp56 : X86.ptsToUninit (rsp - 56#64) 56 =
      X86.ptsToUninit (rsp - 56#64) 40 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8 := by
    have h1 := X86.ptsToUninit_add (addr := rsp - 56#64) (n := 40) (m := 16) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp - 16#64) (n := 8) (m := 8) (by decide)
    have ha1 : (rsp - 56#64) + BitVec.ofNat 64 40 = rsp - 16#64 := by bv_omega
    have ha2 : (rsp - 16#64) + BitVec.ofNat 64 8 = rsp - 8#64 := by bv_omega
    rw [ha1] at h1; rw [ha2] at h2; rw [h1, h2]
  refine X86.Reaches.bupd_left (by
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (rsp - 16#64) .full (AsmCore.leBytes64 (rb0.readReg64 .rbx)) ∗
            X86.ptsTo (rsp - 8#64) .full (AsmCore.leBytes64 (rb0.readReg64 .r12)) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
        (X86.sepConj_mono (X86.ptsTo_to_uninit _ _) (X86.bupd_intro _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
      exact X86.bupd_sepConj _ _) ?_
  have hlbx : (AsmCore.leBytes64 (rb0.readReg64 .rbx)).length = 8 := AtomSep.Pure.leBytes64_length _
  have hl12 : (AsmCore.leBytes64 (rb0.readReg64 .r12)).length = 8 := AtomSep.Pure.leBytes64_length _
  -- 62: jmp __syscall_ret
  have hs62 : X86.Reaches cfg (base + 0x62#64)
      (X86.codeAt (base + 0x62#64) [0xe9#8, r0, r1, r2, r3] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rb11) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 0x62#64)
      (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
      (bs := [0xe9#8, r0, r1, r2, r3]) (rb := rb11) (hext _) (by simp) (by simp)
      (decode_jmpRel_5 r0 r1 r2 r3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hRW] at h
    have h67 : base + BitVec.ofNat 64 (0x62 + 5) = base + BitVec.ofNat 64 0x67 := rfl
    rw [h67, hTgtRet] at h; exact h
  refine step_bind hc62 hs62 (by sep_perm) ?_
  -- Tail call `syscall_ret_ok_fnSpecAt`
  have hdf9 : rb9.rflags.df = false := by
    change (computeAdd .Q64 (rsp - 56#64) 0x28#64 false rb8.rflags.df).2.df = false
    unfold computeAdd rb8 rf8 computeSub; exact hdf
  have hdf11 : rb11.rflags.df = false := hdf9
  have hsr := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := mappedBase) hprog rb11 retAddr
    cap halign hdf11 (Nat.zero_le _)
  dsimp only [syscallRetOkFnSpec] at hsr
  rw [readCallConvArgs_sysv6] at hsr
  dsimp only [] at hsr
  have hrdi11 : rb11.readReg64 .rdi = mappedBase := rfl
  have hrsp11 : rb11.readReg64 .rsp = rsp := rfl
  rw [hrsp11] at hsr
  have hlt : mappedBase < syscallErrThreshold := base_lt_syscallErrThreshold hlim
  have hcal11 : ∀ loc ∈ sysv6Cc.preservedLocs, x86LocEnv rb11 loc = x86LocEnv rb0 loc := by
    intro loc hloc
    simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
    rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact congrArg (Val.int .w64) hcal.1
    · rfl
    · exact congrArg (Val.int .w64) hcal.2.1
    · exact congrArg (Val.int .w64) hcal.2.2.1
    · exact congrArg (Val.int .w64) hcal.2.2.2
  refine X86.Reaches.conseq ?_ (fun pc' => ?_)
    (X86.Reaches.frame (Q mappedBase) hsr)
  · rw [hlbx, hl12, hsb56, hsp56]
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb11 ∗
          X86.retSlot rsp retAddr ∗
          (X86.stackBytes (rsp - 56#64) (cap - 56) ∗
            (X86.ptsToUninit (rsp - 56#64) 40 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8)) ∗
          tlsRes none ∗ x86V4Arch.ditInv .erased) ∗ Q mappedBase) ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_left _ ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro (And.intro hrdi11 hlt))) ?_
    sep_perm
  · refine X86.Entails.trans (by
        sep_perm : _ ⊢ (⌜pc' = retAddr⌝ ∗
          ((∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Cc rb11 rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
            X86.stackBytes rsp cap ∗ ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 mappedBase]⌝) ∗ Q mappedBase))) ?_
    refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rbOut => ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜SysvPreserved sysv6Cc rb11 rbOut⌝ ∗ ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 mappedBase]⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun hpres11 => ?_
    refine X86.pure_sepConj_elim_left fun hretsOut => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    have hpres0Out : SysvPreserved sysv6Cc rb0 rbOut :=
      sysvPreserved_of_pre_tail (hrsp11.trans hr0_rsp.symm) (hdf11.trans hr0_df.symm) hcal11 hpres11
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hpres0Out)) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ Q mappedBase)) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ mappedBase)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    exact X86.sepConj_mono_left _ (X86.pure_intro ⟨hretsOut, hmin, hpg, hlim⟩)

/-- Generic proof driver for `mmapAtom` covering both non-`MAP_FIXED` and `MAP_FIXED` paths. -/
private theorem mmap_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {Ppre : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    {prot64 flags64 : BitVec 64} {size : Nat}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86VmPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 64 ≤ cap)
    (hoff0 : rb.readReg64 .r9 = 0#64)
    (hlen_le : (rb.readReg64 .rsi).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat)
    (hprot : ((rb.readReg64 .rdx).truncate 32).signExtend 64 = prot64)
    (hflags : ((rb.readReg64 .rcx).truncate 32).signExtend 64 = flags64)
    (hSys : ∀ rbSys : X86Regs,
      rbSys.readReg64 .rax = X86.__NR_mmap →
      rbSys.readReg64 .rdi = rb.readReg64 .rdi →
      rbSys.readReg64 .rsi = rb.readReg64 .rsi →
      rbSys.readReg64 .rdx = prot64 →
      rbSys.readReg64 .r10 = flags64 →
      rbSys.readReg64 .r9 = 0#64 →
      X86.Reaches cfg (pl.atomAddr mmapAtomId + 0x3a#64)
        (X86.codeAt (pl.atomAddr mmapAtomId + 0x3a#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rbSys ∗ Ppre)
        (fun pc' => ⌜pc' = pl.atomAddr mmapAtomId + 0x3c#64⌝ ∗
          ∃ₛ mappedBase : BitVec 64,
            ⌜AsmCore.MMAP_MIN_ADDR ≤ mappedBase.toNat ∧
             mappedBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
             mappedBase.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            X86.Reaches.afterSyscallRegsOwn rbSys mappedBase ∗
            Q mappedBase)) :
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr mmapAtomId)
      (vmCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ Ppre ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes rsp cap ∗
          (∃ₛ mappedBase : BitVec 64,
            ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 mappedBase] ∧
             AsmCore.MMAP_MIN_ADDR ≤ mappedBase.toNat ∧
             mappedBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
             mappedBase.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            Q mappedBase)) := by
  intro rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr mmapAtomId
  refine X86.Reaches.mono_pre (by dsimp only [vmCodeBundle]; sep_perm :
      _ ⊢ (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ Ppre ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_elim_left _ _))))))))) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlenSlice : slice.length = 190 := hb.1
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 190 → sliceHasNoReloc mmapAtom.relocs off len = true →
      (mmapAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
    rw [heq, hsub] at h; exact h
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x54#8] := by
    have h := hno 0 2 [0x41#8, 0x54#8] (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hc02 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0x53#8] :=
    hno 2 1 _ (by decide) (by decide) (by decide)
  have hc03 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x83#8, 0xec#8, 0x28#8] :=
    hno 3 4 _ (by decide) (by decide) (by decide)
  have hc07 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x41#8, 0xf7#8, 0xc1#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8] :=
    hno 7 7 _ (by decide) (by decide) (by decide)
  have hc0e : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe#64) [0x75#8, 0x57#8] :=
    hno 0xe 2 _ (by decide) (by decide) (by decide)
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x10#64)
      [0x48#8, 0xb8#8, 0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8] :=
    hno 0x10 10 _ (by decide) (by decide) (by decide)
  have hc1a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1a#64) [0x48#8, 0x39#8, 0xc6#8] :=
    hno 0x1a 3 _ (by decide) (by decide) (by decide)
  have hc1d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1d#64) [0x77#8, 0x62#8] :=
    hno 0x1d 2 _ (by decide) (by decide) (by decide)
  have hc1f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1f#64) [0x49#8, 0x89#8, 0xfc#8] :=
    hno 0x1f 3 _ (by decide) (by decide) (by decide)
  have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x22#64) [0x89#8, 0xcb#8] :=
    hno 0x22 2 _ (by decide) (by decide) (by decide)
  have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x24#64) [0xf6#8, 0xc1#8, 0x10#8] :=
    hno 0x24 3 _ (by decide) (by decide) (by decide)
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x27#64) [0x75#8, 0x65#8] :=
    hno 0x27 2 _ (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapLe hcap264 => ?_
  have hcap56 : 56 ≤ cap := by omega
  have hsb56 : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - 56#64) (cap - 56) ∗ X86.ptsToUninit (rsp - 56#64) 56 :=
    X86.stackBytes_split_eq hcap56 hcap264
  have hsp56 : X86.ptsToUninit (rsp - 56#64) 56 =
      X86.ptsToUninit (rsp - 56#64) 40 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8 := by
    have h1 := X86.ptsToUninit_add (addr := rsp - 56#64) (n := 40) (m := 16) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp - 16#64) (n := 8) (m := 8) (by decide)
    have ha1 : (rsp - 56#64) + BitVec.ofNat 64 40 = rsp - 16#64 := by bv_omega
    have ha2 : (rsp - 16#64) + BitVec.ofNat 64 8 = rsp - 8#64 := by bv_omega
    rw [ha1] at h1; rw [ha2] at h2; rw [h1, h2]
  refine X86.Reaches.mono_pre (by rw [hsb56, hsp56]; exact X86.Entails.rfl) ?_
  -- 00: push %r12
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  have hs00 : X86.Reaches cfg base
      (X86.codeAt base [0x41#8, 0x54#8] ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rsp - 8#64) 8)
      (fun pc' => ⌜pc' = base + 2#64⌝ ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12)) :=
    step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb)
      (hext _) (by decide) (by decide) (by decide)
  refine step_bind hc00 hs00 (by sep_perm) ?_
  -- 02: push %rbx
  let rb2 := rb1.writeReg64 .rsp (rsp - 16#64)
  have hs02 : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0x53#8] ∗ X86.regsOwn rb1 ∗ X86.ptsToUninit (rsp - 16#64) 8)
      (fun pc' => ⌜pc' = base + 3#64⌝ ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 2#64) (bs := [0x53#8]) (src := .rbx) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    have hr1 : rb1.readReg64 .rsp = rsp - 8#64 := rfl
    have hrbx1 : rb1.readReg64 .rbx = rb.readReg64 .rbx := rfl
    have hsub16 : (rsp - 8#64) - 8#64 = rsp - 16#64 := by bv_omega
    rw [hr1, hrbx1, hsub16, bv64_add_ofNat] at h; exact h
  refine step_bind hc02 hs02 (by sep_perm) ?_
  -- 03: sub $0x28, %rsp
  let rf3 := (computeSub .Q64 (rsp - 16#64) 0x28#64 false rb2.rflags.df).2
  let rb3 := (rb2.writeReg64 .rsp (rsp - 56#64)).setRFlags rf3
  have hs03 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64) [0x48#8, 0x83#8, 0xec#8, 0x28#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 3#64) (imm := 0x28#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x28#8]) (r := .rsp) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    have hr2 : rb2.readReg64 .rsp = rsp - 16#64 := rfl
    have hsub56 : (rsp - 16#64) - 0x28#64 = rsp - 56#64 := by bv_omega
    dsimp only at h; rw [hr2, hsub56] at h; simpa [rb3, rf3, bv64_add_ofNat] using h
  refine step_bind hc03 hs03 (by sep_perm) ?_
  -- 07: test $0xfff, %r9d
  have hr9_3 : rb3.readReg64 .r9 = 0#64 := hoff0
  have hdf3 : rb3.rflags.df = false := by
    change (computeSub .Q64 (rsp - 16#64) 0x28#64 false rb2.rflags.df).2.df = false
    unfold computeSub; exact hdf
  have hs07 := step_test_reg32_imm (cfg := cfg) (pc := base + 7#64) (imm := 0xfff#64)
    (bs := [0x41#8, 0xf7#8, 0xc1#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8]) (r := .r9) (rb := rb3)
    (hext _) (by decide) (by decide) (by decide)
  rw [hr9_3] at hs07
  refine step_bind_exists_pure hc07 (by simpa [bv64_add_ofNat] using hs07) (by sep_perm)
    fun rb4 hag4 => ?_
  -- 0e: jne 67 (not taken since 0 &&& 0xfff = 0)
  have hjne0e : evalCond .ne rb4.rflags = false := by
    have hzf : rb4.rflags.zf = true := by
      rw [agreeExcept_af_zf hag4]; rfl
    simp [evalCond, hzf]
  have hs0e : X86.Reaches cfg (base + 0xe#64)
      (X86.codeAt (base + 0xe#64) [0x75#8, 0x57#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 0x10#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0xe#64) (disp := 0x57#64)
      (bs := [0x75#8, 0x57#8]) (cc := .ne) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide)
    simpa [hjne0e, bv64_add_ofNat] using h
  refine step_bind hc0e hs0e (by sep_perm) ?_
  -- 10: movabs $0x7ffffffffffffffe, %rax
  let rb5 := rb4.writeReg64 .rax 0x7ffffffffffffffe#64
  have hs10 : X86.Reaches cfg (base + 0x10#64)
      (X86.codeAt (base + 0x10#64)
        [0x48#8, 0xb8#8, 0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8] ∗
        X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 0x1a#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_movabs_reg64_imm (cfg := cfg) (pc := base + 0x10#64) (imm := 0x7ffffffffffffffe#64)
      (bs := [0x48#8, 0xb8#8, 0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8])
      (dst := .rax) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
    simpa [rb5, bv64_add_ofNat] using h
  refine step_bind hc10 hs10 (by sep_perm) ?_
  -- 1a: cmp %rax, %rsi
  have hrsi5 : rb5.readReg64 .rsi = rb.readReg64 .rsi := by
    change rb4.readReg64 .rsi = _; rw [agreeExcept_af_regs hag4]; rfl
  let rf6 := (computeSub .Q64 (rb.readReg64 .rsi) 0x7ffffffffffffffe#64 false rb5.rflags.df).2
  let rb6 := rb5.setRFlags rf6
  have hs1a : X86.Reaches cfg (base + 0x1a#64)
      (X86.codeAt (base + 0x1a#64) [0x48#8, 0x39#8, 0xc6#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 0x1d#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x1a#64)
      (bs := [0x48#8, 0x39#8, 0xc6#8]) (lhs := .rsi) (rhs := .rax) (rb := rb5)
      (hext _) (by decide) (by decide) (by decide)
    have hrax5 : rb5.readReg64 .rax = 0x7ffffffffffffffe#64 := rfl
    rw [hrsi5, hrax5] at h; simpa [rb6, rf6, bv64_add_ofNat] using h
  refine step_bind hc1a hs1a (by sep_perm) ?_
  -- 1d: ja 81 (not taken since rsi ≤ 0x7ffffffffffffffe)
  have hja1d : evalCond .a rb6.rflags = false := by
    change evalCond .a (computeSub .Q64 (rb.readReg64 .rsi) 0x7ffffffffffffffe#64 false rb5.rflags.df).2 = false
    rw [evalCond_ja_subFlags]
    simp [len_not_gt_mmapCap hlen_le]
  have hs1d : X86.Reaches cfg (base + 0x1d#64)
      (X86.codeAt (base + 0x1d#64) [0x77#8, 0x62#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 0x1f#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x1d#64) (disp := 0x62#64)
      (bs := [0x77#8, 0x62#8]) (cc := .a) (rb := rb6)
      (hext _) (by decide) (by decide) (by decide)
    simpa [hja1d, bv64_add_ofNat] using h
  refine step_bind hc1d hs1d (by sep_perm) ?_
  -- 1f: mov %rdi, %r12
  have hrdi6 : rb6.readReg64 .rdi = rb.readReg64 .rdi := by
    change rb4.readReg64 .rdi = _; rw [agreeExcept_af_regs hag4]; rfl
  let rb7 := rb6.writeReg64 .r12 (rb.readReg64 .rdi)
  have hs1f : X86.Reaches cfg (base + 0x1f#64)
      (X86.codeAt (base + 0x1f#64) [0x49#8, 0x89#8, 0xfc#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 0x22#64⌝ ∗ X86.regsOwn rb7) :=
    step_mov64_eq (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hrdi6 rfl
  refine step_bind hc1f hs1f (by sep_perm) ?_
  -- 22: mov %ecx, %ebx
  have hrcx7 : rb7.readReg64 .rcx = rb.readReg64 .rcx := by
    change rb4.readReg64 .rcx = _; rw [agreeExcept_af_regs hag4]; rfl
  let rb8 := rb7.writeReg64 .rbx (((rb.readReg64 .rcx).truncate 32).zeroExtend 64)
  have hs22 : X86.Reaches cfg (base + 0x22#64)
      (X86.codeAt (base + 0x22#64) [0x89#8, 0xcb#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x24#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 0x22#64)
      (bs := [0x89#8, 0xcb#8]) (dst := .rbx) (src := .rcx) (rb := rb7)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrcx7] at h; simpa [rb8, bv64_add_ofNat] using h
  refine step_bind hc22 hs22 (by sep_perm) ?_
  -- 24: test $0x10, %cl
  have hrcx8 : rb8.readReg64 .rcx = rb.readReg64 .rcx := hrcx7
  have hs24 := step_test_reg8low_imm (cfg := cfg) (pc := base + 0x24#64) (imm := 0x10#64)
    (bs := [0xf6#8, 0xc1#8, 0x10#8]) (r := .rcx) (rb := rb8)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrcx8] at hs24
  refine step_bind_exists_pure hc24 (by simpa [bv64_add_ofNat] using hs24) (by sep_perm)
    fun rb9 hag9 => ?_
  have hdf9 : rb9.rflags.df = false := by
    have h4 : rb4.rflags.df = false := by
      have h := agreeExcept_af_df hag4
      change rb4.rflags.df = (computeLogicFlags .D32 _ rb3.rflags.df).1.df at h
      unfold computeLogicFlags at h; exact h.trans hdf3
    have h8 : rb8.rflags.df = false := by
      change (computeSub .Q64 (rb.readReg64 .rsi) 0x7ffffffffffffffe#64 false rb5.rflags.df).2.df = false
      unfold computeSub; exact h4
    have h := agreeExcept_af_df hag9
    change rb9.rflags.df = (computeLogicFlags .B8 _ rb8.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans h8
  have hreg9 : ∀ r, rb9.readReg64 r = rb8.readReg64 r := fun r => agreeExcept_af_regs hag9 r
  have hrsp9 : rb9.readReg64 .rsp = rsp - 56#64 := by
    rw [hreg9]; change rb4.readReg64 .rsp = _; rw [agreeExcept_af_regs hag4]; rfl
  have hr12_9 : rb9.readReg64 .r12 = rb.readReg64 .rdi := by rw [hreg9]; rfl
  have hrsi9 : rb9.readReg64 .rsi = rb.readReg64 .rsi := by rw [hreg9]; exact hrsi5
  have hr9_9 : rb9.readReg64 .r9 = 0#64 := by
    rw [hreg9]; change rb4.readReg64 .r9 = _; rw [agreeExcept_af_regs hag4]; exact hr9_3
  have hrdx9 : rb9.readReg64 .rdx = rb.readReg64 .rdx := by
    rw [hreg9]; change rb4.readReg64 .rdx = _; rw [agreeExcept_af_regs hag4]; rfl
  have hrbx9 : ((rb9.readReg64 .rbx).truncate 32).signExtend 64 = flags64 := by
    rw [hreg9]
    have htr : (((rb.readReg64 .rcx).truncate 32).zeroExtend 64).truncate 32 =
        (rb.readReg64 .rcx).truncate 32 := truncate32_zeroExtend64 _
    change ((((rb.readReg64 .rcx).truncate 32).zeroExtend 64).truncate 32).signExtend 64 = _
    rw [htr]; exact hflags
  have hcal9 : rb9.readReg64 .rbp = rb.readReg64 .rbp ∧
               rb9.readReg64 .r13 = rb.readReg64 .r13 ∧
               rb9.readReg64 .r14 = rb.readReg64 .r14 ∧
               rb9.readReg64 .r15 = rb.readReg64 .r15 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hreg9]; change rb4.readReg64 .rbp = _; rw [agreeExcept_af_regs hag4]; rfl
    · rw [hreg9]; change rb4.readReg64 .r13 = _; rw [agreeExcept_af_regs hag4]; rfl
    · rw [hreg9]; change rb4.readReg64 .r14 = _; rw [agreeExcept_af_regs hag4]; rfl
    · rw [hreg9]; change rb4.readReg64 .r15 = _; rw [agreeExcept_af_regs hag4]; rfl
  -- 27: jne 8e (branch on `MAP_FIXED` bit 0x10)
  by_cases hfixed : (((rb.readReg64 .rcx).truncate 8).zeroExtend 64 &&& 0x10#64) = 0#64
  · -- Non-`MAP_FIXED` path: jne not taken -> straight to `mmap_tail` at 0x29
    have hjne27 : evalCond .ne rb9.rflags = false := by
      have hzf : rb9.rflags.zf = true := by
        rw [agreeExcept_af_zf hag9]
        change (computeLogicFlags .B8
          ((((rb.readReg64 .rcx).truncate 8).zeroExtend 64 &&& (0x10#64 &&& opSizeMask .B8)) &&& opSizeMask .B8) _).1.zf = true
        have h10 : (0x10#64 &&& opSizeMask .B8) = 0x10#64 := by decide
        rw [h10, hfixed]; rfl
      simp [evalCond, hzf]
    have hs27 : X86.Reaches cfg (base + 0x27#64)
        (X86.codeAt (base + 0x27#64) [0x75#8, 0x65#8] ∗ X86.regsOwn rb9)
        (fun pc' => ⌜pc' = base + 0x29#64⌝ ∗ X86.regsOwn rb9) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x27#64) (disp := 0x65#64)
        (bs := [0x75#8, 0x65#8]) (cc := .ne) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      simpa [hjne27, bv64_add_ofNat] using h
    refine step_bind hc27 hs27 (by sep_perm) ?_
    have htail := mmap_tail (cfg := cfg) (pl := pl) (base := base) (rsp := rsp) (retAddr := retAddr)
      (cap := cap) (slice := slice) (rb0 := rb) (rbCur := rb9) (Ppre := Ppre) (Q := Q)
      (prot64 := prot64) (flags64 := flags64) (size := size)
      hprog hpl hreal rfl halign hcap56 hcap264 hdf9 hrsp9 (hrdx9 ▸ hprot) hrbx9 hcal9 rfl hdf
      (fun rbSys h1 h2 h3 h4 h5 h6 => hSys rbSys h1 (h2.trans hr12_9) (h3.trans hrsi9) h4 h5 (h6.trans hr9_9))
    refine X86.Reaches.mono_pre (by
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
              X86.regsOwn rb9 ∗
              X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
              X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗
              X86.ptsToUninit (rsp - 56#64) 40 ∗
              X86.stackBytes (rsp - 56#64) (cap - 56) ∗
              X86.retSlot rsp retAddr ∗
              Ppre ∗ tlsRes none ∗ x86V4Arch.ditInv .erased) ∗ _)) ?_
        exact X86.sepConj_elim_left _ _) htail
  · -- `MAP_FIXED` path: jne taken -> 0x8e..0xb9 (spill regs, call `__vm_wait`, reload regs, jmp 0x29)
    have hjne27 : evalCond .ne rb9.rflags = true := by
      have hzf : rb9.rflags.zf = false := by
        rw [agreeExcept_af_zf hag9]
        change (computeLogicFlags .B8
          ((((rb.readReg64 .rcx).truncate 8).zeroExtend 64 &&& (0x10#64 &&& opSizeMask .B8)) &&& opSizeMask .B8) _).1.zf = false
        have h10 : (0x10#64 &&& opSizeMask .B8) = 0x10#64 := by decide
        rw [h10]
        have hm : (((((rb.readReg64 .rcx).truncate 8).zeroExtend 64 &&& 0x10#64) &&& opSizeMask .B8) &&& opSizeMask .B8) ≠ 0#64 := by
          intro heq
          apply hfixed
          have hsub : ((((rb.readReg64 .rcx).truncate 8).zeroExtend 64 &&& 0x10#64) &&& 0xff#64) &&& 0xff#64 =
              ((rb.readReg64 .rcx).truncate 8).zeroExtend 64 &&& 0x10#64 := by
            rw [BitVec.and_assoc, BitVec.and_assoc]; rfl
          exact hsub.symm.trans heq
        simp [computeLogicFlags, hm]
      simp [evalCond, hzf]
    have hs27 : X86.Reaches cfg (base + 0x27#64)
        (X86.codeAt (base + 0x27#64) [0x75#8, 0x65#8] ∗ X86.regsOwn rb9)
        (fun pc' => ⌜pc' = base + 0x8e#64⌝ ∗ X86.regsOwn rb9) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x27#64) (disp := 0x65#64)
        (bs := [0x75#8, 0x65#8]) (cc := .ne) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      simpa [hjne27, bv64_add_ofNat] using h
    refine step_bind hc27 hs27 (by sep_perm) ?_
    have hc8e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x8e#64) [0x4c#8, 0x89#8, 0x4c#8, 0x24#8, 0x18#8] :=
      hno 0x8e 5 _ (by decide) (by decide) (by decide)
    have hc93 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x93#64) [0x44#8, 0x89#8, 0x44#8, 0x24#8, 0x14#8] :=
      hno 0x93 5 _ (by decide) (by decide) (by decide)
    have hc98 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x98#64) [0x89#8, 0x54#8, 0x24#8, 0x10#8] :=
      hno 0x98 4 _ (by decide) (by decide) (by decide)
    have hc9c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x9c#64) [0x48#8, 0x89#8, 0x74#8, 0x24#8, 0x08#8] :=
      hno 0x9c 5 _ (by decide) (by decide) (by decide)
    have hca6 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa6#64) [0x4c#8, 0x8b#8, 0x4c#8, 0x24#8, 0x18#8] :=
      hno 0xa6 5 _ (by decide) (by decide) (by decide)
    have hcab : X86.codeAt base slice ⊢ X86.codeAt (base + 0xab#64) [0x44#8, 0x8b#8, 0x44#8, 0x24#8, 0x14#8] :=
      hno 0xab 5 _ (by decide) (by decide) (by decide)
    have hcb0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xb0#64) [0x8b#8, 0x54#8, 0x24#8, 0x10#8] :=
      hno 0xb0 4 _ (by decide) (by decide) (by decide)
    have hcb4 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xb4#64) [0x48#8, 0x8b#8, 0x74#8, 0x24#8, 0x08#8] :=
      hno 0xb4 5 _ (by decide) (by decide) (by decide)
    have hcb9 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xb9#64) [0xe9#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8] :=
      hno 0xb9 5 _ (by decide) (by decide) (by decide)
    have hTgtVm : (base + BitVec.ofNat 64 0xa6) + (X86.Obj.word32OfBytesLE slice 0xa2).signExtend 64 =
        pl.atomAddr vm_waitAtomId := by
      have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
        (r := { offset := 0xa2, kind := .plt32, target := .sym "__vm_wait" true, addend := -4 })
        (by simp [mmapAtom]) (Or.inr rfl)
        (fun r1 hr1 => by simp [mmapAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
        hpl.vm_wait_def 0xa6
      dsimp only at h; refine h.trans ?_
      change pl.symAddr "__vm_wait" + 0#64 = _
      rw [BitVec.add_zero, hpl.vm_wait_addr]
    obtain ⟨v0, v1, v2, v3, hVBs, hVW⟩ := slice_word32_take4 (slice := slice) (off := 0xa2) (by omega)
    have hca1 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa1#64) [0xe8#8, v0, v1, v2, v3] := by
      have h := codeAt_atom_subslice hreal (off := 0xa1) (len := 5) (by omega)
      have hsp := list_take_split slice 0xa1 1 4
      have hbyte : (mmapAtom.bytes.drop 0xa1).take 1 = [0xe8#8] := by decide
      have hop : (slice.drop 0xa1).take 1 = [0xe8#8] :=
        (codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xa1) (len := 1) (by decide)).trans hbyte
      rw [hsp, hop, hVBs] at h; exact h
    -- Split `stackBytes (rsp - 56) (cap - 56)` for call slot `[rsp - 64, rsp - 56)` and split
    -- `ptsToUninit (rsp - 56) 40` into spill slots
    have hsb64 : X86.stackBytes (rsp - 56#64) (cap - 56) =
        X86.stackBytes (rsp - 64#64) (cap - 64) ∗ X86.ptsToUninit (rsp - 64#64) 8 := by
      have h := X86.stackBytes_split_eq (rsp := rsp - 56#64) (cap := cap - 56) (frame := 8)
        (by omega) (by omega)
      have hsub : (rsp - 56#64) - 8#64 = rsp - 64#64 := by bv_omega
      have hcap64 : cap - 56 - 8 = cap - 64 := by omega
      rw [hsub, hcap64] at h; exact h
    have hsp40 : X86.ptsToUninit (rsp - 56#64) 40 =
        X86.ptsToUninit (rsp - 56#64) 8 ∗ X86.ptsToUninit (rsp - 48#64) 8 ∗
        X86.ptsToUninit (rsp - 40#64) 4 ∗ X86.ptsToUninit (rsp - 36#64) 4 ∗
        X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 := by
      have h1 := X86.ptsToUninit_add (addr := rsp - 56#64) (n := 8) (m := 32) (by decide)
      have h2 := X86.ptsToUninit_add (addr := rsp - 48#64) (n := 8) (m := 24) (by decide)
      have h3 := X86.ptsToUninit_add (addr := rsp - 40#64) (n := 4) (m := 20) (by decide)
      have h4 := X86.ptsToUninit_add (addr := rsp - 36#64) (n := 4) (m := 16) (by decide)
      have h5 := X86.ptsToUninit_add (addr := rsp - 32#64) (n := 8) (m := 8) (by decide)
      have ha1 : (rsp - 56#64) + BitVec.ofNat 64 8 = rsp - 48#64 := by bv_omega
      have ha2 : (rsp - 48#64) + BitVec.ofNat 64 8 = rsp - 40#64 := by bv_omega
      have ha3 : (rsp - 40#64) + BitVec.ofNat 64 4 = rsp - 36#64 := by bv_omega
      have ha4 : (rsp - 36#64) + BitVec.ofNat 64 4 = rsp - 32#64 := by bv_omega
      have ha5 : (rsp - 32#64) + BitVec.ofNat 64 8 = rsp - 24#64 := by bv_omega
      rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4; rw [ha5] at h5
      rw [h1, h2, h3, h4, h5]
    refine X86.Reaches.mono_pre (by rw [hsb64, hsp40]; exact X86.Entails.rfl) ?_
    -- 8e: mov %r9, 0x18(%rsp)
    have hs8e : X86.Reaches cfg (base + 0x8e#64)
        (X86.codeAt (base + 0x8e#64) [0x4c#8, 0x89#8, 0x4c#8, 0x24#8, 0x18#8] ∗
          X86.regsOwn rb9 ∗ X86.ptsToUninit (rsp - 32#64) 8)
        (fun pc' => ⌜pc' = base + 0x93#64⌝ ∗ X86.regsOwn rb9 ∗ X86.ptsToU64 (rsp - 32#64) .full 0#64) := by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x8e#64) (disp := 0x18#64)
        (bs := [0x4c#8, 0x89#8, 0x4c#8, 0x24#8, 0x18#8]) (base := .rsp) (src := .r9) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrsp9, hr9_9] at h
      have ha : (rsp - 56#64) + 0x18#64 = rsp - 32#64 := by bv_omega
      rw [ha, bv64_add_ofNat] at h; exact h
    refine step_bind hc8e hs8e (by sep_perm) ?_
    -- 93: mov %r8d, 0x14(%rsp)
    have hs93 : X86.Reaches cfg (base + 0x93#64)
        (X86.codeAt (base + 0x93#64) [0x44#8, 0x89#8, 0x44#8, 0x24#8, 0x14#8] ∗
          X86.regsOwn rb9 ∗ X86.ptsToUninit (rsp - 36#64) 4)
        (fun pc' => ⌜pc' = base + 0x98#64⌝ ∗ X86.regsOwn rb9 ∗
          X86.ptsToU32 (rsp - 36#64) .full ((rb9.readReg64 .r8).truncate 32)) := by
      have h := step_mov_mem32_reg32_uninit (cfg := cfg) (pc := base + 0x93#64) (disp := 0x14#64)
        (bs := [0x44#8, 0x89#8, 0x44#8, 0x24#8, 0x14#8]) (base := .rsp) (src := .r8) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrsp9] at h
      have ha : (rsp - 56#64) + 0x14#64 = rsp - 36#64 := by bv_omega
      rw [ha, bv64_add_ofNat] at h; exact h
    refine step_bind hc93 hs93 (by sep_perm) ?_
    -- 98: mov %edx, 0x10(%rsp)
    have hs98 : X86.Reaches cfg (base + 0x98#64)
        (X86.codeAt (base + 0x98#64) [0x89#8, 0x54#8, 0x24#8, 0x10#8] ∗
          X86.regsOwn rb9 ∗ X86.ptsToUninit (rsp - 40#64) 4)
        (fun pc' => ⌜pc' = base + 0x9c#64⌝ ∗ X86.regsOwn rb9 ∗
          X86.ptsToU32 (rsp - 40#64) .full ((rb.readReg64 .rdx).truncate 32)) := by
      have h := step_mov_mem32_reg32_uninit (cfg := cfg) (pc := base + 0x98#64) (disp := 0x10#64)
        (bs := [0x89#8, 0x54#8, 0x24#8, 0x10#8]) (base := .rsp) (src := .rdx) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrsp9, hrdx9] at h
      have ha : (rsp - 56#64) + 0x10#64 = rsp - 40#64 := by bv_omega
      rw [ha, bv64_add_ofNat] at h; exact h
    refine step_bind hc98 hs98 (by sep_perm) ?_
    -- 9c: mov %rsi, 0x8(%rsp)
    have hs9c : X86.Reaches cfg (base + 0x9c#64)
        (X86.codeAt (base + 0x9c#64) [0x48#8, 0x89#8, 0x74#8, 0x24#8, 0x08#8] ∗
          X86.regsOwn rb9 ∗ X86.ptsToUninit (rsp - 48#64) 8)
        (fun pc' => ⌜pc' = base + 0xa1#64⌝ ∗ X86.regsOwn rb9 ∗
          X86.ptsToU64 (rsp - 48#64) .full (rb.readReg64 .rsi)) := by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x9c#64) (disp := 0x8#64)
        (bs := [0x48#8, 0x89#8, 0x74#8, 0x24#8, 0x08#8]) (base := .rsp) (src := .rsi) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrsp9, hrsi9] at h
      have ha : (rsp - 56#64) + 0x8#64 = rsp - 48#64 := by bv_omega
      rw [ha, bv64_add_ofNat] at h; exact h
    refine step_bind hc9c hs9c (by sep_perm) ?_
    -- a1: call __vm_wait
    let rb10 := rb9.writeReg64 .rsp (rsp - 64#64)
    have hsa1 : X86.Reaches cfg (base + 0xa1#64)
        (X86.codeAt (base + 0xa1#64) [0xe8#8, v0, v1, v2, v3] ∗ X86.regsOwn rb9 ∗ X86.ptsToUninit (rsp - 64#64) 8)
        (fun pc' => ⌜pc' = pl.atomAddr vm_waitAtomId⌝ ∗
          X86.regsOwn rb10 ∗ X86.ptsToU64 (rsp - 64#64) .full (base + 0xa6#64)) := by
      have h := step_call_rel (cfg := cfg) (pc := base + 0xa1#64)
        (disp := (X86.Obj.word32OfBytesLE [v0, v1, v2, v3] 0).signExtend 64)
        (bs := [0xe8#8, v0, v1, v2, v3]) (rb := rb9) (hext _) (by simp) (by simp)
        (decode_callRel_5 v0 v1 v2 v3)
      have hsub64 : (rsp - 56#64) - 8#64 = rsp - 64#64 := by bv_omega
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hrsp9, hsub64, bv64_add_ofNat, hVW] at h
      have ha6 : base + BitVec.ofNat 64 (0xa1 + 5) = base + BitVec.ofNat 64 0xa6 := rfl
      rw [ha6, hTgtVm] at h; exact h
    refine step_bind hca1 hsa1 (by sep_perm) ?_
    -- Invoke `vm_wait_fnSpecAt`
    have halign10 : X86.rspAlignedEntry (rb10.readReg64 .rsp) := by
      change X86.rspAlignedEntry (rsp - 64#64)
      unfold X86.rspAlignedEntry at halign ⊢
      have h64 : 64 ≤ rsp.toNat := Nat.le_trans hcap hcapLe
      have hsub : (rsp - 64#64).toNat = rsp.toNat - 64 := bv64_toNat_sub_of_le h64
      have hmod : (rsp - 64#64).toNat % 16 = rsp.toNat % 16 := by rw [hsub]; omega
      exact hmod.trans halign
    have hdf10 : rb10.rflags.df = false := hdf9
    have hvm := vm_wait_fnSpecAt (cfg := cfg) (pl := pl) hprog 0 rb10 (base + 0xa6#64) (cap - 64)
      halign10 hdf10 (Nat.zero_le _)
    dsimp only [dummyFnSpec] at hvm
    have hrsp10 : rb10.readReg64 .rsp = rsp - 64#64 := rfl
    rw [hrsp10] at hvm
    refine X86.Reaches.bind_at
      (X86.Reaches.conseq (by
          refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
              _ ⊢ ((CodeAtomLoaded vm_waitAtom pl ∗ X86.regsOwn rb10 ∗
                X86.retSlot (rsp - 64#64) (base + 0xa6#64) ∗ X86.stackBytes (rsp - 64#64) (cap - 64)) ∗
                (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
                  X86.ptsToU64 (rsp - 32#64) .full 0#64 ∗
                  X86.ptsToU32 (rsp - 36#64) .full ((rb9.readReg64 .r8).truncate 32) ∗
                  X86.ptsToU32 (rsp - 40#64) .full ((rb.readReg64 .rdx).truncate 32) ∗
                  X86.ptsToU64 (rsp - 48#64) .full (rb.readReg64 .rsi) ∗
                  X86.ptsToUninit (rsp - 56#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
                  X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
                  X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗
                  X86.retSlot rsp retAddr ∗ Ppre ∗ tlsRes none ∗ x86V4Arch.ditInv .erased))) ?_
          refine X86.sepConj_mono_left _ ?_
          have htls : X86.emp ⊢ tlsRes none := X86.Entails.rfl
          have hdit : X86.emp ⊢ x86V4Arch.ditInv .erased := X86.Entails.rfl
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.emp ∗ X86.emp ∗ X86.emp ∗ _)) ?_
          exact X86.Entails.trans (X86.sepConj_mono htls (X86.sepConj_mono hdit X86.Entails.rfl)) (by sep_perm))
        (fun pc' => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
        (X86.Reaches.frame _ hvm)) ?_
    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.reaches_exists_elim fun rb11 => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb10 rb11⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hpres11 => ?_
    have hrsp11 : rb11.readReg64 .rsp = rsp - 56#64 := by
      have h1 : rb11.readReg64 .rsp = rb10.readReg64 .rsp + 8#64 := hpres11.1
      rw [hrsp10] at h1; exact h1.trans (by bv_omega)
    -- a6: mov 0x18(%rsp), %r9
    let rb12 := rb11.writeReg64 .r9 0#64
    have hsa6 : X86.Reaches cfg (base + 0xa6#64)
        (X86.codeAt (base + 0xa6#64) [0x4c#8, 0x8b#8, 0x4c#8, 0x24#8, 0x18#8] ∗
          X86.regsOwn rb11 ∗ X86.ptsToU64 (rsp - 32#64) .full 0#64)
        (fun pc' => ⌜pc' = base + 0xab#64⌝ ∗ X86.regsOwn rb12 ∗ X86.ptsToU64 (rsp - 32#64) .full 0#64) := by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0xa6#64) (disp := 0x18#64)
        (bs := [0x4c#8, 0x8b#8, 0x4c#8, 0x24#8, 0x18#8]) (dst := .r9) (base := .rsp) (rb := rb11)
        (q := .full) (v := 0#64) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrsp11] at h
      have ha : (rsp - 56#64) + 0x18#64 = rsp - 32#64 := by bv_omega
      rw [ha, bv64_add_ofNat] at h; exact h
    refine step_bind hca6 hsa6 (by sep_perm) ?_
    -- ab: mov 0x14(%rsp), %r8d
    let rb13 := rb12.writeReg64 .r8 (((rb9.readReg64 .r8).truncate 32).zeroExtend 64)
    have hsab : X86.Reaches cfg (base + 0xab#64)
        (X86.codeAt (base + 0xab#64) [0x44#8, 0x8b#8, 0x44#8, 0x24#8, 0x14#8] ∗
          X86.regsOwn rb12 ∗ X86.ptsToU32 (rsp - 36#64) .full ((rb9.readReg64 .r8).truncate 32))
        (fun pc' => ⌜pc' = base + 0xb0#64⌝ ∗ X86.regsOwn rb13 ∗
          X86.ptsToU32 (rsp - 36#64) .full ((rb9.readReg64 .r8).truncate 32)) := by
      have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 0xab#64) (disp := 0x14#64)
        (bs := [0x44#8, 0x8b#8, 0x44#8, 0x24#8, 0x14#8]) (dst := .r8) (base := .rsp) (rb := rb12)
        (q := .full) (v := (rb9.readReg64 .r8).truncate 32) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; have hrsp12 : rb12.readReg64 .rsp = rsp - 56#64 := hrsp11
      rw [hrsp12] at h
      have ha : (rsp - 56#64) + 0x14#64 = rsp - 36#64 := by bv_omega
      rw [ha, bv64_add_ofNat] at h; exact h
    refine step_bind hcab hsab (by sep_perm) ?_
    -- b0: mov 0x10(%rsp), %edx
    let rb14 := rb13.writeReg64 .rdx (((rb.readReg64 .rdx).truncate 32).zeroExtend 64)
    have hsb0 : X86.Reaches cfg (base + 0xb0#64)
        (X86.codeAt (base + 0xb0#64) [0x8b#8, 0x54#8, 0x24#8, 0x10#8] ∗
          X86.regsOwn rb13 ∗ X86.ptsToU32 (rsp - 40#64) .full ((rb.readReg64 .rdx).truncate 32))
        (fun pc' => ⌜pc' = base + 0xb4#64⌝ ∗ X86.regsOwn rb14 ∗
          X86.ptsToU32 (rsp - 40#64) .full ((rb.readReg64 .rdx).truncate 32)) := by
      have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 0xb0#64) (disp := 0x10#64)
        (bs := [0x8b#8, 0x54#8, 0x24#8, 0x10#8]) (dst := .rdx) (base := .rsp) (rb := rb13)
        (q := .full) (v := (rb.readReg64 .rdx).truncate 32) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; have hrsp13 : rb13.readReg64 .rsp = rsp - 56#64 := hrsp11
      rw [hrsp13] at h
      have ha : (rsp - 56#64) + 0x10#64 = rsp - 40#64 := by bv_omega
      rw [ha, bv64_add_ofNat] at h; exact h
    refine step_bind hcb0 hsb0 (by sep_perm) ?_
    -- b4: mov 0x8(%rsp), %rsi
    let rb15 := rb14.writeReg64 .rsi (rb.readReg64 .rsi)
    have hsb4 : X86.Reaches cfg (base + 0xb4#64)
        (X86.codeAt (base + 0xb4#64) [0x48#8, 0x8b#8, 0x74#8, 0x24#8, 0x08#8] ∗
          X86.regsOwn rb14 ∗ X86.ptsToU64 (rsp - 48#64) .full (rb.readReg64 .rsi))
        (fun pc' => ⌜pc' = base + 0xb9#64⌝ ∗ X86.regsOwn rb15 ∗
          X86.ptsToU64 (rsp - 48#64) .full (rb.readReg64 .rsi)) := by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0xb4#64) (disp := 0x8#64)
        (bs := [0x48#8, 0x8b#8, 0x74#8, 0x24#8, 0x08#8]) (dst := .rsi) (base := .rsp) (rb := rb14)
        (q := .full) (v := rb.readReg64 .rsi) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; have hrsp14 : rb14.readReg64 .rsp = rsp - 56#64 := hrsp11
      rw [hrsp14] at h
      have ha : (rsp - 56#64) + 0x8#64 = rsp - 48#64 := by bv_omega
      rw [ha, bv64_add_ofNat] at h; exact h
    refine step_bind hcb4 hsb4 (by sep_perm) ?_
    -- b9: jmp 0x29
    have hsb9 : X86.Reaches cfg (base + 0xb9#64)
        (X86.codeAt (base + 0xb9#64) [0xe9#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8] ∗ X86.regsOwn rb15)
        (fun pc' => ⌜pc' = base + 0x29#64⌝ ∗ X86.regsOwn rb15) := by
      have h := step_jmp_rel (cfg := cfg) (pc := base + 0xb9#64) (disp := 0xffffffffffffff6b#64)
        (bs := [0xe9#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rb15)
        (hext _) (by decide) (by decide) (by decide)
      have ha : (base + 0xb9#64) + BitVec.ofNat 64 5 + 0xffffffffffffff6b#64 = base + 0x29#64 := by bv_omega
      dsimp only [List.length_cons, List.length_nil] at h; rw [ha] at h; exact h
    refine step_bind hcb9 hsb9 (by sep_perm) ?_
    -- Reclaim spill slots + call slot back into `ptsToUninit (rsp - 56) 40 ∗ stackBytes (rsp - 56) (cap - 56)`
    refine X86.Reaches.bupd_left (by
        refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
            _ ⊢ (X86.ptsTo (rsp - 64#64) .full (AsmCore.leBytes64 (base + 0xa6#64)) ∗
              X86.ptsTo (rsp - 48#64) .full (AsmCore.leBytes64 (rb.readReg64 .rsi)) ∗
              X86.ptsTo (rsp - 40#64) .full (AsmCore.leBytes32 ((rb.readReg64 .rdx).truncate 32)) ∗
              X86.ptsTo (rsp - 36#64) .full (AsmCore.leBytes32 ((rb9.readReg64 .r8).truncate 32)) ∗
              X86.ptsTo (rsp - 32#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
          (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
            (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
              (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
                (X86.sepConj_mono (X86.ptsTo_to_uninit _ _) (X86.bupd_intro _)))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.bupd_sepConj _ _))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
        exact X86.bupd_sepConj _ _) ?_
    have hl64 : (AsmCore.leBytes64 (base + 0xa6#64)).length = 8 := AtomSep.Pure.leBytes64_length _
    have hl48 : (AsmCore.leBytes64 (rb.readReg64 .rsi)).length = 8 := AtomSep.Pure.leBytes64_length _
    have hl40 : (AsmCore.leBytes32 ((rb.readReg64 .rdx).truncate 32)).length = 4 := AtomSep.Pure.leBytes32_length _
    have hl36 : (AsmCore.leBytes32 ((rb9.readReg64 .r8).truncate 32)).length = 4 := AtomSep.Pure.leBytes32_length _
    have hl32 : (AsmCore.leBytes64 0#64).length = 8 := AtomSep.Pure.leBytes64_length _
    have hcal11 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
        rb11.readReg64 r = rb10.readReg64 r := by
      intro r hr
      have h := hpres11.2.2 (.gpr r) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
      injection h
    have hprot15 : ((rb15.readReg64 .rdx).truncate 32).signExtend 64 = prot64 := by
      change ((((rb.readReg64 .rdx).truncate 32).zeroExtend 64).truncate 32).signExtend 64 = _
      rw [truncate32_zeroExtend64]; exact hprot
    have hflags15 : ((rb15.readReg64 .rbx).truncate 32).signExtend 64 = flags64 := by
      have h : rb15.readReg64 .rbx = rb9.readReg64 .rbx := hcal11 .rbx (by simp)
      rw [h]; exact hrbx9
    have hcal15 : rb15.readReg64 .rbp = rb.readReg64 .rbp ∧
                  rb15.readReg64 .r13 = rb.readReg64 .r13 ∧
                  rb15.readReg64 .r14 = rb.readReg64 .r14 ∧
                  rb15.readReg64 .r15 = rb.readReg64 .r15 :=
      ⟨(hcal11 .rbp (by simp)).trans hcal9.1, (hcal11 .r13 (by simp)).trans hcal9.2.1,
       (hcal11 .r14 (by simp)).trans hcal9.2.2.1, (hcal11 .r15 (by simp)).trans hcal9.2.2.2⟩
    have hr12_15 : rb15.readReg64 .r12 = rb.readReg64 .rdi :=
      (hcal11 .r12 (by simp)).trans hr12_9
    have hdf15 : rb15.rflags.df = false := hpres11.2.1.trans hdf10
    have htail := mmap_tail (cfg := cfg) (pl := pl) (base := base) (rsp := rsp) (retAddr := retAddr)
      (cap := cap) (slice := slice) (rb0 := rb) (rbCur := rb15) (Ppre := Ppre) (Q := Q)
      (prot64 := prot64) (flags64 := flags64) (size := size)
      hprog hpl hreal rfl halign hcap56 hcap264 hdf15 hrsp11 hprot15 hflags15 hcal15 rfl hdf
      (fun rbSys h1 h2 h3 h4 h5 h6 => hSys rbSys h1 (h2.trans hr12_15) h3 h4 h5 h6)
    refine X86.Reaches.mono_pre (by
        rw [hl64, hl48, hl40, hl36, hl32, hsb64, hsp40]
        dsimp only [X86.retSlot]
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
              X86.regsOwn rb15 ∗
              X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
              X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗
              (X86.ptsToUninit (rsp - 56#64) 8 ∗ X86.ptsToUninit (rsp - 48#64) 8 ∗
                X86.ptsToUninit (rsp - 40#64) 4 ∗ X86.ptsToUninit (rsp - 36#64) 4 ∗
                X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8) ∗
              (X86.stackBytes (rsp - 64#64) (cap - 64) ∗ X86.ptsToUninit (rsp - 64#64) 8) ∗
              X86.ptsToU64 rsp .full retAddr ∗ Ppre ∗ tlsRes none ∗ x86V4Arch.ditInv .erased) ∗ _)) ?_
        exact X86.sepConj_elim_left _ _) htail

/-- Anonymous `mmap(addr, len, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS[_STACK], fd, 0)`
    at VA granularity `g`, returning uninitialized writable memory. -/
theorem mmap_anon_rw_fnSpecAt (g : AtomSep.VaGranularity) {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement} (len : Nat)
    (hpl : MuslRustX86VmPlacement pl) :
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr mmapAtomId)
      (vmCodeBundle pl) (mmapAnonRwFnSpecAt g len) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [mmapAnonRwFnSpecAt]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hlen, hpos, hsize, hprot, hflags, hoff0⟩ => ?_
  have hlen_le : (rb.readReg64 .rsi).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
    have h1 := len_le_pageAlignUp len
    have h2 := maxVmaBytes_le_mmapCap g
    omega
  refine X86.Reaches.mono_pre (by sep_perm)
    (mmap_generic (cfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩) (pl := pl)
      (rb := rb) (retAddr := retAddr) (cap := cap)
      (Ppre := X86.physMemOwn (AsmCore.pageAlignUp len) ∗ X86.vaSlotsAt g 2)
      (Q := fun b => X86.ptsToUninit b (AsmCore.pageAlignUp len) ∗
        X86.anonRange b (AsmCore.pageAlignUp len) ∗
        X86.mappedPageRange (b.toNat / AsmCore.PAGE_SIZE) (AsmCore.pageAlignUp len / AsmCore.PAGE_SIZE))
      (prot64 := AsmCore.MMAP_PROT_RW) (flags64 := ((rb.readReg64 .rcx).truncate 32).signExtend 64)
      (size := AsmCore.pageAlignUp len)
      rfl hpl halign hdf hcap hoff0 hlen_le (signExtend_prot_rw hprot) rfl
      (fun rbSys hrax _ hrsi hrdx hr10 hr9 => by
        have h1 : rbSys.regs.get .rax = X86.__NR_mmap := hrax
        have h2 : (rbSys.regs.get .rsi).toNat = len := (congrArg BitVec.toNat hrsi).trans hlen
        have h3 : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_RW := hrdx
        have h4 : rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
                  rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK := by
          have hr10' : rbSys.regs.get .r10 = ((rb.readReg64 .rcx).truncate 32).signExtend 64 := hr10
          rw [hr10']; exact signExtend_flags_anon hflags
        have h5 : rbSys.regs.get .r9 = 0#64 := hr9
        have h := X86.Reaches.step_syscall_mmap_anon_at g (onExit := onExit) (oom := oom)
          (onFault := onFault) (pc := pl.atomAddr mmapAtomId + 0x3a#64) (rb := rbSys)
          h1 (by omega) (by rw [h2]; exact hsize) h3 h4 h5
        dsimp only at h; rw [h2] at h
        have ha : (pl.atomAddr mmapAtomId + 0x3a#64) + 2#64 = pl.atomAddr mmapAtomId + 0x3c#64 := by bv_omega
        rw [ha] at h
        exact X86.Reaches.mono_pre (by sep_perm) h))

/-- Zero-filled anonymous `mmap` (`PROT_READ|PROT_WRITE`) at VA granularity `g`. -/
theorem mmap_anon_rw_zero_fnSpecAt (g : AtomSep.VaGranularity) {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement} (len : Nat)
    (hpl : MuslRustX86VmPlacement pl) :
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr mmapAtomId)
      (vmCodeBundle pl) (mmapAnonRwZeroFnSpecAt g len) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [mmapAnonRwZeroFnSpecAt]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hlen, hpos, hsize, hprot, hflags, hoff0⟩ => ?_
  have hlen_le : (rb.readReg64 .rsi).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
    have h1 := len_le_pageAlignUp len; have h2 := maxVmaBytes_le_mmapCap g; omega
  refine X86.Reaches.mono_pre (by sep_perm)
    (mmap_generic (cfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩) (pl := pl)
      (rb := rb) (retAddr := retAddr) (cap := cap)
      (Ppre := X86.physMemOwn (AsmCore.pageAlignUp len) ∗ X86.vaSlotsAt g 2)
      (Q := fun b => X86.ptsTo b .full (List.replicate (AsmCore.pageAlignUp len) 0#8) ∗
        X86.anonRange b (AsmCore.pageAlignUp len) ∗
        X86.mappedPageRange (b.toNat / AsmCore.PAGE_SIZE) (AsmCore.pageAlignUp len / AsmCore.PAGE_SIZE))
      (prot64 := AsmCore.MMAP_PROT_RW) (flags64 := ((rb.readReg64 .rcx).truncate 32).signExtend 64)
      (size := AsmCore.pageAlignUp len)
      rfl hpl halign hdf hcap hoff0 hlen_le (signExtend_prot_rw hprot) rfl
      (fun rbSys hrax _ hrsi hrdx hr10 hr9 => by
        have h1 : rbSys.regs.get .rax = X86.__NR_mmap := hrax
        have h2 : (rbSys.regs.get .rsi).toNat = len := (congrArg BitVec.toNat hrsi).trans hlen
        have h3 : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_RW := hrdx
        have h4 : rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
                  rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK := by
          have hr10' : rbSys.regs.get .r10 = ((rb.readReg64 .rcx).truncate 32).signExtend 64 := hr10
          rw [hr10']; exact signExtend_flags_anon hflags
        have h5 : rbSys.regs.get .r9 = 0#64 := hr9
        have h := X86.Reaches.step_syscall_mmap_anon_zero_at g (onExit := onExit) (oom := oom)
          (onFault := onFault) (pc := pl.atomAddr mmapAtomId + 0x3a#64) (rb := rbSys)
          h1 (by omega) (by rw [h2]; exact hsize) h3 h4 h5
        dsimp only at h; rw [h2] at h
        have ha : (pl.atomAddr mmapAtomId + 0x3a#64) + 2#64 = pl.atomAddr mmapAtomId + 0x3c#64 := by bv_omega
        rw [ha] at h
        exact X86.Reaches.mono_pre (by sep_perm) h))

/-- Anonymous `mmap` with `PROT_NONE` at VA granularity `g`. -/
theorem mmap_anon_protNone_fnSpecAt (g : AtomSep.VaGranularity) {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement} (len : Nat)
    (hpl : MuslRustX86VmPlacement pl) :
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr mmapAtomId)
      (vmCodeBundle pl) (mmapAnonProtNoneFnSpecAt g len) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [mmapAnonProtNoneFnSpecAt]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hlen, hpos, hsize, hprot, hflags, hoff0⟩ => ?_
  have hlen_le : (rb.readReg64 .rsi).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
    have h1 := len_le_pageAlignUp len; have h2 := maxVmaBytes_le_mmapCap g; omega
  refine X86.Reaches.mono_pre (by sep_perm)
    (mmap_generic (cfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩) (pl := pl)
      (rb := rb) (retAddr := retAddr) (cap := cap)
      (Ppre := X86.vaSlotsAt g 2)
      (Q := fun b => X86.protNoneRange b (AsmCore.pageAlignUp len) ∗
        X86.anonRange b (AsmCore.pageAlignUp len) ∗
        X86.mappedPageRange (b.toNat / AsmCore.PAGE_SIZE) (AsmCore.pageAlignUp len / AsmCore.PAGE_SIZE))
      (prot64 := AsmCore.MMAP_PROT_NONE) (flags64 := ((rb.readReg64 .rcx).truncate 32).signExtend 64)
      (size := AsmCore.pageAlignUp len)
      rfl hpl halign hdf hcap hoff0 hlen_le (signExtend_prot_none hprot) rfl
      (fun rbSys hrax _ hrsi hrdx hr10 hr9 => by
        have h1 : rbSys.regs.get .rax = X86.__NR_mmap := hrax
        have h2 : (rbSys.regs.get .rsi).toNat = len := (congrArg BitVec.toNat hrsi).trans hlen
        have h3 : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_NONE := hrdx
        have h4 : rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
                  rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK := by
          have hr10' : rbSys.regs.get .r10 = ((rb.readReg64 .rcx).truncate 32).signExtend 64 := hr10
          rw [hr10']; exact signExtend_flags_anon hflags
        have h5 : rbSys.regs.get .r9 = 0#64 := hr9
        have h := X86.Reaches.step_syscall_mmap_anon_protNone_at g (onExit := onExit) (oom := oom)
          (onFault := onFault) (pc := pl.atomAddr mmapAtomId + 0x3a#64) (rb := rbSys)
          h1 (by omega) (by rw [h2]; exact hsize) h3 h4 h5
        dsimp only at h; rw [h2] at h
        have ha : (pl.atomAddr mmapAtomId + 0x3a#64) + 2#64 = pl.atomAddr mmapAtomId + 0x3c#64 := by bv_omega
        rw [ha] at h; exact h))

/-- Anonymous `mmap` (`PROT_READ|PROT_WRITE`, uninitialized) + recyclable `vmaTokenAt g`. -/
theorem mmap_anon_rw_vma_fnSpecAt (g : AtomSep.VaGranularity) {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement} (len : Nat)
    (hpl : MuslRustX86VmPlacement pl) :
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr mmapAtomId)
      (vmCodeBundle pl) (mmapAnonRwVmaFnSpecAt g len) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [mmapAnonRwVmaFnSpecAt]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hlen, hpos, hsize, hprot, hflags, hoff0⟩ => ?_
  have hlen_le : (rb.readReg64 .rsi).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
    have h1 := len_le_pageAlignUp len; have h2 := maxVmaBytes_le_mmapCap g; omega
  refine X86.Reaches.mono_pre (by sep_perm)
    (mmap_generic (cfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩) (pl := pl)
      (rb := rb) (retAddr := retAddr) (cap := cap)
      (Ppre := X86.physMemOwn (AsmCore.pageAlignUp len) ∗ X86.vaSlotsAt g 2)
      (Q := fun b => X86.ptsToUninit b (AsmCore.pageAlignUp len) ∗
        X86.anonRange b (AsmCore.pageAlignUp len) ∗
        X86.mappedPageRange (b.toNat / AsmCore.PAGE_SIZE) (AsmCore.pageAlignUp len / AsmCore.PAGE_SIZE) ∗
        X86.vmaTokenAt g b (AsmCore.pageAlignUp len))
      (prot64 := AsmCore.MMAP_PROT_RW) (flags64 := ((rb.readReg64 .rcx).truncate 32).signExtend 64)
      (size := AsmCore.pageAlignUp len)
      rfl hpl halign hdf hcap hoff0 hlen_le (signExtend_prot_rw hprot) rfl
      (fun rbSys hrax _ hrsi hrdx hr10 hr9 => by
        have h1 : rbSys.regs.get .rax = X86.__NR_mmap := hrax
        have h2 : (rbSys.regs.get .rsi).toNat = len := (congrArg BitVec.toNat hrsi).trans hlen
        have h3 : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_RW := hrdx
        have h4 : rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
                  rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK := by
          have hr10' : rbSys.regs.get .r10 = ((rb.readReg64 .rcx).truncate 32).signExtend 64 := hr10
          rw [hr10']; exact signExtend_flags_anon hflags
        have h5 : rbSys.regs.get .r9 = 0#64 := hr9
        have h := X86.Reaches.step_syscall_mmap_anon_vma_at g (onExit := onExit) (oom := oom)
          (onFault := onFault) (pc := pl.atomAddr mmapAtomId + 0x3a#64) (rb := rbSys)
          h1 (by omega) (by rw [h2]; exact hsize) h3 h4 h5
        dsimp only at h; rw [h2] at h
        have ha : (pl.atomAddr mmapAtomId + 0x3a#64) + 2#64 = pl.atomAddr mmapAtomId + 0x3c#64 := by bv_omega
        rw [ha] at h
        exact X86.Reaches.mono_pre (by sep_perm) h))

/-- Zero-filled anonymous `mmap` (`PROT_READ|PROT_WRITE`) + recyclable `vmaTokenAt g`. -/
theorem mmap_anon_rw_zero_vma_fnSpecAt (g : AtomSep.VaGranularity) {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement} (len : Nat)
    (hpl : MuslRustX86VmPlacement pl) :
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr mmapAtomId)
      (vmCodeBundle pl) (mmapAnonRwZeroVmaFnSpecAt g len) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [mmapAnonRwZeroVmaFnSpecAt]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hlen, hpos, hsize, hprot, hflags, hoff0⟩ => ?_
  have hlen_le : (rb.readReg64 .rsi).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
    have h1 := len_le_pageAlignUp len; have h2 := maxVmaBytes_le_mmapCap g; omega
  refine X86.Reaches.mono_pre (by sep_perm)
    (mmap_generic (cfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩) (pl := pl)
      (rb := rb) (retAddr := retAddr) (cap := cap)
      (Ppre := X86.physMemOwn (AsmCore.pageAlignUp len) ∗ X86.vaSlotsAt g 2)
      (Q := fun b => X86.ptsTo b .full (List.replicate (AsmCore.pageAlignUp len) 0#8) ∗
        X86.anonRange b (AsmCore.pageAlignUp len) ∗
        X86.mappedPageRange (b.toNat / AsmCore.PAGE_SIZE) (AsmCore.pageAlignUp len / AsmCore.PAGE_SIZE) ∗
        X86.vmaTokenAt g b (AsmCore.pageAlignUp len))
      (prot64 := AsmCore.MMAP_PROT_RW) (flags64 := ((rb.readReg64 .rcx).truncate 32).signExtend 64)
      (size := AsmCore.pageAlignUp len)
      rfl hpl halign hdf hcap hoff0 hlen_le (signExtend_prot_rw hprot) rfl
      (fun rbSys hrax _ hrsi hrdx hr10 hr9 => by
        have h1 : rbSys.regs.get .rax = X86.__NR_mmap := hrax
        have h2 : (rbSys.regs.get .rsi).toNat = len := (congrArg BitVec.toNat hrsi).trans hlen
        have h3 : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_RW := hrdx
        have h4 : rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
                  rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK := by
          have hr10' : rbSys.regs.get .r10 = ((rb.readReg64 .rcx).truncate 32).signExtend 64 := hr10
          rw [hr10']; exact signExtend_flags_anon hflags
        have h5 : rbSys.regs.get .r9 = 0#64 := hr9
        have h := X86.Reaches.step_syscall_mmap_anon_zero_vma_at g (onExit := onExit) (oom := oom)
          (onFault := onFault) (pc := pl.atomAddr mmapAtomId + 0x3a#64) (rb := rbSys)
          h1 (by omega) (by rw [h2]; exact hsize) h3 h4 h5
        dsimp only at h; rw [h2] at h
        have ha : (pl.atomAddr mmapAtomId + 0x3a#64) + 2#64 = pl.atomAddr mmapAtomId + 0x3c#64 := by bv_omega
        rw [ha] at h
        exact X86.Reaches.mono_pre (by sep_perm) h))

/-- Anonymous `MAP_FIXED` `mmap` replacing an owned `MunmapRegion` with `PROT_NONE`. -/
theorem mmap_fixed_protNone_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp) (refund : Nat)
    (hpl : MuslRustX86VmPlacement pl)
    (hreg : X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund) :
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr mmapAtomId)
      (vmCodeBundle pl) (mmapFixedProtNoneFnSpec addr len Preg refund) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [mmapFixedProtNoneFnSpec]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨haddr, hlen, hpos, hpg, hmin, hlim, hprot, hflags, hoff0⟩ => ?_
  have hlen_le : (rb.readReg64 .rsi).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
    have h1 := len_le_pageAlignUp len
    have h2 : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
    have h3 : (0x7ffffffffffffffe#64 : BitVec 64).toNat = 0x7ffffffffffffffe := rfl
    omega
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (mmap_generic (cfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩) (pl := pl)
      (rb := rb) (retAddr := retAddr) (cap := cap)
      (Ppre := Preg)
      (Q := fun b => ⌜b = addr⌝ ∗ X86.protNoneRange addr (AsmCore.pageAlignUp len) ∗
        X86.anonRange addr (AsmCore.pageAlignUp len) ∗ X86.physMemOwn refund)
      (prot64 := AsmCore.MMAP_PROT_NONE) (flags64 := AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED)
      (size := AsmCore.pageAlignUp len)
      rfl hpl halign hdf hcap hoff0 hlen_le (signExtend_prot_none hprot) (signExtend_flags_fixed hflags)
      (fun rbSys hrax hrdi hrsi hrdx hr10 hr9 => by
        have h1 : rbSys.regs.get .rax = X86.__NR_mmap := hrax
        have h2 : rbSys.regs.get .rdi = addr := hrdi.trans haddr
        have h3 : (rbSys.regs.get .rsi).toNat = len := (congrArg BitVec.toNat hrsi).trans hlen
        have h4 : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_NONE := hrdx
        have h5 : rbSys.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED := hr10
        have h6 : rbSys.regs.get .r9 = 0#64 := hr9
        have h := X86.Reaches.step_syscall_mmap_fixed_protNone (onExit := onExit) (oom := oom)
          (onFault := onFault) (pc := pl.atomAddr mmapAtomId + 0x3a#64) (rb := rbSys)
          h1 h4 h5 h6 (by rw [h2]; exact hpg) (by rw [h2]; exact hmin) (by omega)
          (by rw [h2, h3]; exact hlim) (by rw [h2, h3]; exact hreg)
        dsimp only at h; rw [h2, h3] at h
        have ha : (pl.atomAddr mmapAtomId + 0x3a#64) + 2#64 = pl.atomAddr mmapAtomId + 0x3c#64 := by bv_omega
        rw [ha] at h
        refine X86.Reaches.mono_post (fun pc1 => ?_) h
        refine X86.sepConj_mono_right _ ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ addr)
        refine X86.pure_sepConj_intro_left ⟨hmin, hpg, hlim⟩ ?_
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.Reaches.afterSyscallRegsOwn rbSys addr ∗
              (X86.protNoneRange addr (AsmCore.pageAlignUp len) ∗
               X86.anonRange addr (AsmCore.pageAlignUp len) ∗ X86.physMemOwn refund))) ?_
        refine X86.sepConj_mono_right _ ?_
        exact X86.pure_sepConj_intro_left (rfl : addr = addr) X86.Entails.rfl))
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.Entails.trans (by
      sep_perm : _ ⊢ ((∃ₛ b : BitVec 64,
        ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 b] ∧
         AsmCore.MMAP_MIN_ADDR ≤ b.toNat ∧ b.toNat % AsmCore.PAGE_SIZE = 0 ∧
         b.toNat + AsmCore.pageAlignUp len ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        ⌜b = addr⌝ ∗ X86.protNoneRange addr (AsmCore.pageAlignUp len) ∗
        X86.anonRange addr (AsmCore.pageAlignUp len) ∗ X86.physMemOwn refund) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun b => ?_
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 b] ∧
            AsmCore.MMAP_MIN_ADDR ≤ b.toNat ∧ b.toNat % AsmCore.PAGE_SIZE = 0 ∧
            b.toNat + AsmCore.pageAlignUp len ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ ⌜b = addr⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hrets, _, _, _⟩ => ?_
  refine X86.pure_sepConj_elim_left fun hb => ?_; subst hb
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hrets)) ?_
  sep_perm

/-! ## 2. `mremap` / `__mremap` (`mremapAtom`) -/

/-- Generic proof driver for `mremapAtom` under `MREMAP_MAYMOVE` covering both the success
    and `-ENOMEM`/`-EFAULT` failure paths via `syscall_ret_fnSpecAt`. -/
private theorem mremap_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr tp : BitVec 64} {cap : Nat}
    {Ppre : X86.SepProp} {Qok : BitVec 64 → X86.SepProp} {newAligned : Nat}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86VmPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 160 ≤ cap)
    (hnew_le : (rb.readReg64 .rdx).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat)
    (hflags : (rb.readReg64 .rcx).truncate 32 = AsmCore.MREMAP_MAYMOVE.truncate 32)
    (hSys : ∀ rbSys : X86Regs,
      rbSys.readReg64 .rax = X86.__NR_mremap →
      rbSys.readReg64 .rdi = rb.readReg64 .rdi →
      rbSys.readReg64 .rsi = rb.readReg64 .rsi →
      rbSys.readReg64 .rdx = rb.readReg64 .rdx →
      rbSys.readReg64 .r10 = AsmCore.MREMAP_MAYMOVE →
      X86.Reaches cfg (pl.atomAddr mremapAtomId + 0x2c#64)
        (X86.codeAt (pl.atomAddr mremapAtomId + 0x2c#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rbSys ∗ Ppre)
        (fun pc' => ⌜pc' = pl.atomAddr mremapAtomId + 0x2e#64⌝ ∗
          ((∃ₛ newBase : BitVec 64,
              ⌜AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧
               newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
              X86.Reaches.afterSyscallRegsOwn rbSys newBase ∗
              Qok newBase) ∨ₛ
           (∃ₛ errRet : BitVec 64,
              ⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗
              X86.Reaches.afterSyscallRegsOwn rbSys errRet ∗
              Ppre)))) :
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (pl.atomAddr mremapAtomId)
      (vmCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ Ppre ∗ ErrnoOwn tp ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes rsp cap ∗
          ((∃ₛ newBase : BitVec 64,
              ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 newBase] ∧
               AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧
               newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
              Qok newBase ∗ ErrnoOwn tp) ∨ₛ
           (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0xffffffffffffffff#64]⌝ ∗
              Ppre ∗ ErrnoOwn tp))) := by
  intro rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr mremapAtomId
  refine X86.Reaches.mono_pre (by dsimp only [vmCodeBundle]; sep_perm :
      _ ⊢ (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗
        X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        Ppre ∗ ErrnoOwn tp ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)))))))))) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlenSlice : slice.length = 153 := hb.1
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 153 → sliceHasNoReloc mremapAtom.relocs off len = true →
      (mremapAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
    rw [heq, hsub] at h; exact h
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := hno 0 1 [0x55#8] (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hc01 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0x89#8, 0xcd#8] :=
    hno 1 2 _ (by decide) (by decide) (by decide)
  have hc03 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64)
      [0x48#8, 0xb9#8, 0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8] :=
    hno 3 10 _ (by decide) (by decide) (by decide)
  have hc0d : X86.codeAt base slice ⊢ X86.codeAt (base + 0xd#64) [0x48#8, 0x83#8, 0xec#8, 0x70#8] :=
    hno 0xd 4 _ (by decide) (by decide) (by decide)
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11#64) [0x4c#8, 0x89#8, 0x44#8, 0x24#8, 0x60#8] :=
    hno 0x11 5 _ (by decide) (by decide) (by decide)
  have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x16#64) [0x48#8, 0x39#8, 0xca#8] :=
    hno 0x16 3 _ (by decide) (by decide) (by decide)
  have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x19#64) [0x77#8, 0x21#8] :=
    hno 0x19 2 _ (by decide) (by decide) (by decide)
  have hc1b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1b#64) [0x45#8, 0x31#8, 0xc0#8] :=
    hno 0x1b 3 _ (by decide) (by decide) (by decide)
  have hc1e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1e#64) [0x40#8, 0xf6#8, 0xc5#8, 0x02#8] :=
    hno 0x1e 4 _ (by decide) (by decide) (by decide)
  have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x22#64) [0x75#8, 0x2c#8] :=
    hno 0x22 2 _ (by decide) (by decide) (by decide)
  have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x24#64) [0x4c#8, 0x63#8, 0xd5#8] :=
    hno 0x24 3 _ (by decide) (by decide) (by decide)
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x27#64) [0xb8#8, 0x19#8, 0x00#8, 0x00#8, 0x00#8] :=
    hno 0x27 5 _ (by decide) (by decide) (by decide)
  have hc2c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2c#64) X86.Reaches.syscallBytes :=
    hno 0x2c 2 _ (by decide) (by decide) (by decide)
  have hc2e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2e#64) [0x48#8, 0x89#8, 0xc7#8] :=
    hno 0x2e 3 _ (by decide) (by decide) (by decide)
  have hc36 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x36#64) [0x48#8, 0x83#8, 0xc4#8, 0x70#8] :=
    hno 0x36 4 _ (by decide) (by decide) (by decide)
  have hc3a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3a#64) [0x5d#8] :=
    hno 0x3a 1 _ (by decide) (by decide) (by decide)
  have hc3b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3b#64) [0xc3#8] :=
    hno 0x3b 1 _ (by decide) (by decide) (by decide)
  have hTgtRet : (base + BitVec.ofNat 64 0x36) + (X86.Obj.word32OfBytesLE slice 0x32).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x32, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by simp [mremapAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [mremapAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hpl.syscall_ret_def 0x36
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_ret_addr]
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0x32) (by omega)
  have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x31#64) [0xe8#8, r0, r1, r2, r3] := by
    have h := codeAt_atom_subslice hreal (off := 0x31) (len := 5) (by omega)
    have hsp := list_take_split slice 0x31 1 4
    have hbyte : (mremapAtom.bytes.drop 0x31).take 1 = [0xe8#8] := by decide
    have hop : (slice.drop 0x31).take 1 = [0xe8#8] :=
      (codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x31) (len := 1) (by decide)).trans hbyte
    rw [hsp, hop, hRBs] at h; exact h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapLe hcap264 => ?_
  -- Split 128 bytes of stack: [rsp-128, rsp-120) call slot, [rsp-120, rsp-24) unused 96B,
  -- [rsp-24, rsp-16) saved r8, [rsp-16, rsp-8) unused 8B, [rsp-8, rsp) saved rbp.
  have hcap128 : 128 ≤ cap := by omega
  have hsb128 : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - 128#64) (cap - 128) ∗ X86.ptsToUninit (rsp - 128#64) 128 :=
    X86.stackBytes_split_eq hcap128 hcap264
  have hsp128 : X86.ptsToUninit (rsp - 128#64) 128 =
      X86.ptsToUninit (rsp - 128#64) 8 ∗ X86.ptsToUninit (rsp - 120#64) 96 ∗
      X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
      X86.ptsToUninit (rsp - 8#64) 8 := by
    have h1 := X86.ptsToUninit_add (addr := rsp - 128#64) (n := 8) (m := 120) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp - 120#64) (n := 96) (m := 24) (by decide)
    have h3 := X86.ptsToUninit_add (addr := rsp - 24#64) (n := 8) (m := 16) (by decide)
    have h4 := X86.ptsToUninit_add (addr := rsp - 16#64) (n := 8) (m := 8) (by decide)
    have ha1 : (rsp - 128#64) + BitVec.ofNat 64 8 = rsp - 120#64 := by bv_omega
    have ha2 : (rsp - 120#64) + BitVec.ofNat 64 96 = rsp - 24#64 := by bv_omega
    have ha3 : (rsp - 24#64) + BitVec.ofNat 64 8 = rsp - 16#64 := by bv_omega
    have ha4 : (rsp - 16#64) + BitVec.ofNat 64 8 = rsp - 8#64 := by bv_omega
    rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4
    rw [h1, h2, h3, h4]
  refine X86.Reaches.mono_pre (by rw [hsb128, hsp128]; exact X86.Entails.rfl) ?_
  -- 00: push %rbp
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  have hs00 : X86.Reaches cfg base
      (X86.codeAt base [0x55#8] ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rsp - 8#64) 8)
      (fun pc' => ⌜pc' = base + 1#64⌝ ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp)) :=
    step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb)
      (hext _) (by decide) (by decide) (by decide)
  refine step_bind hc00 hs00 (by sep_perm) ?_
  -- 01: mov %ecx, %ebp
  let rb2 := rb1.writeReg64 .rbp (((rb.readReg64 .rcx).truncate 32).zeroExtend 64)
  have hs01 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x89#8, 0xcd#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 3#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x89#8, 0xcd#8]) (dst := .rbp) (src := .rcx) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    have hrcx1 : rb1.readReg64 .rcx = rb.readReg64 .rcx := rfl
    rw [hrcx1] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc01 hs01 (by sep_perm) ?_
  -- 03: movabs $0x7ffffffffffffffe, %rcx
  let rb3 := rb2.writeReg64 .rcx 0x7ffffffffffffffe#64
  have hs03 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64)
        [0x48#8, 0xb9#8, 0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8] ∗
        X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 0xd#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_movabs_reg64_imm (cfg := cfg) (pc := base + 3#64) (imm := 0x7ffffffffffffffe#64)
      (bs := [0x48#8, 0xb9#8, 0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8])
      (dst := .rcx) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc03 hs03 (by sep_perm) ?_
  -- 0d: sub $0x70, %rsp
  let rf4 := (computeSub .Q64 (rsp - 8#64) 0x70#64 false rb3.rflags.df).2
  let rb4 := (rb3.writeReg64 .rsp (rsp - 120#64)).setRFlags rf4
  have hs0d : X86.Reaches cfg (base + 0xd#64)
      (X86.codeAt (base + 0xd#64) [0x48#8, 0x83#8, 0xec#8, 0x70#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 0x11#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 0xd#64) (imm := 0x70#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x70#8]) (r := .rsp) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    have hr3 : rb3.readReg64 .rsp = rsp - 8#64 := rfl
    have hsub120 : (rsp - 8#64) - 0x70#64 = rsp - 120#64 := by bv_omega
    dsimp only at h; rw [hr3, hsub120] at h; simpa [rb4, rf4, bv64_add_ofNat] using h
  refine step_bind hc0d hs0d (by sep_perm) ?_
  have hrsp4 : rb4.readReg64 .rsp = rsp - 120#64 := rfl
  have hr8_4 : rb4.readReg64 .r8 = rb.readReg64 .r8 := rfl
  -- 11: mov %r8, 0x60(%rsp)
  have hs11 : X86.Reaches cfg (base + 0x11#64)
      (X86.codeAt (base + 0x11#64) [0x4c#8, 0x89#8, 0x44#8, 0x24#8, 0x60#8] ∗
        X86.regsOwn rb4 ∗ X86.ptsToUninit (rsp - 24#64) 8)
      (fun pc' => ⌜pc' = base + 0x16#64⌝ ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .r8)) := by
    have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x11#64) (disp := 0x60#64)
      (bs := [0x4c#8, 0x89#8, 0x44#8, 0x24#8, 0x60#8]) (base := .rsp) (src := .r8) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hrsp4, hr8_4] at h
    have ha : (rsp - 120#64) + 0x60#64 = rsp - 24#64 := by bv_omega
    rw [ha, bv64_add_ofNat] at h; exact h
  refine step_bind hc11 hs11 (by sep_perm) ?_
  -- 16: cmp %rcx, %rdx
  have hrdx4 : rb4.readReg64 .rdx = rb.readReg64 .rdx := rfl
  have hrcx4 : rb4.readReg64 .rcx = 0x7ffffffffffffffe#64 := rfl
  let rf5 := (computeSub .Q64 (rb.readReg64 .rdx) 0x7ffffffffffffffe#64 false rb4.rflags.df).2
  let rb5 := rb4.setRFlags rf5
  have hs16 : X86.Reaches cfg (base + 0x16#64)
      (X86.codeAt (base + 0x16#64) [0x48#8, 0x39#8, 0xca#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 0x19#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x16#64)
      (bs := [0x48#8, 0x39#8, 0xca#8]) (lhs := .rdx) (rhs := .rcx) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrdx4, hrcx4] at h; simpa [rb5, rf5, bv64_add_ofNat] using h
  refine step_bind hc16 hs16 (by sep_perm) ?_
  -- 19: ja 3c (not taken since newSize ≤ 0x7ffffffffffffffe)
  have hja19 : evalCond .a rb5.rflags = false := by
    change evalCond .a (computeSub .Q64 (rb.readReg64 .rdx) 0x7ffffffffffffffe#64 false rb4.rflags.df).2 = false
    rw [evalCond_ja_subFlags]
    simp [len_not_gt_mmapCap hnew_le]
  have hs19 : X86.Reaches cfg (base + 0x19#64)
      (X86.codeAt (base + 0x19#64) [0x77#8, 0x21#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 0x1b#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x19#64) (disp := 0x21#64)
      (bs := [0x77#8, 0x21#8]) (cc := .a) (rb := rb5)
      (hext _) (by decide) (by decide) (by decide)
    simpa [hja19, bv64_add_ofNat] using h
  refine step_bind hc19 hs19 (by sep_perm) ?_
  -- 1b: xor %r8d, %r8d
  have hs1b := step_xor_reg32_self (cfg := cfg) (pc := base + 0x1b#64)
    (bs := [0x45#8, 0x31#8, 0xc0#8]) (r := .r8) (rb := rb5)
    (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc1b (by simpa [bv64_add_ofNat] using hs1b) (by sep_perm)
    fun rb6 hag6 => ?_
  -- 1e: test $0x2, %bpl
  have hrbp6 : rb6.readReg64 .rbp = ((rb.readReg64 .rcx).truncate 32).zeroExtend 64 := by
    rw [agreeExcept_af_regs hag6]; rfl
  have hs1e := step_test_reg8low_imm (cfg := cfg) (pc := base + 0x1e#64) (imm := 2#64)
    (bs := [0x40#8, 0xf6#8, 0xc5#8, 0x02#8]) (r := .rbp) (rb := rb6)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrbp6] at hs1e
  refine step_bind_exists_pure hc1e (by simpa [bv64_add_ofNat] using hs1e) (by sep_perm)
    fun rb7 hag7 => ?_
  -- 22: jne 50 (not taken since MREMAP_MAYMOVE = 1 has bit 1 = 0)
  have hjne22 : evalCond .ne rb7.rflags = false := by
    have hzf : rb7.rflags.zf = true := by
      rw [agreeExcept_af_zf hag7]
      have hmask : BitVec.setWidth 64 (BitVec.setWidth 8 (rb.readReg64 .rcx)) &&& 2#64 = 0#64 := by
        simpa using flags_maymove_bit2_false hflags
      have h2 : (2#64 &&& opSizeMask .B8) = 2#64 := by decide
      dsimp only [X86Regs.setRFlags]
      rw [h2, hmask]; rfl
    simp [evalCond, hzf]
  have hs22 : X86.Reaches cfg (base + 0x22#64)
      (X86.codeAt (base + 0x22#64) [0x75#8, 0x2c#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x24#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x22#64) (disp := 0x2c#64)
      (bs := [0x75#8, 0x2c#8]) (cc := .ne) (rb := rb7)
      (hext _) (by decide) (by decide) (by decide)
    simpa [hjne22, bv64_add_ofNat] using h
  refine step_bind hc22 hs22 (by sep_perm) ?_
  -- 24: movslq %ebp, %r10
  have hrbp7 : ((rb7.readReg64 .rbp).truncate 32).signExtend 64 = AsmCore.MREMAP_MAYMOVE := by
    have h : rb7.readReg64 .rbp = ((rb.readReg64 .rcx).truncate 32).zeroExtend 64 := by
      rw [agreeExcept_af_regs hag7]; exact hrbp6
    rw [h, truncate32_zeroExtend64]; exact signExtend_mremap_maymove hflags
  let rb8 := rb7.writeReg64 .r10 AsmCore.MREMAP_MAYMOVE
  have hs24 : X86.Reaches cfg (base + 0x24#64)
      (X86.codeAt (base + 0x24#64) [0x4c#8, 0x63#8, 0xd5#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x27#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0x24#64)
      (bs := [0x4c#8, 0x63#8, 0xd5#8]) (dst := .r10) (src := .rbp) (rb := rb7)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrbp7] at h; simpa [rb8, bv64_add_ofNat] using h
  refine step_bind hc24 hs24 (by sep_perm) ?_
  -- 27: mov $0x19, %eax
  let rb9 := rb8.writeReg64 .rax 0x19#64
  have hs27 : X86.Reaches cfg (base + 0x27#64)
      (X86.codeAt (base + 0x27#64) [0xb8#8, 0x19#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 0x2c#64⌝ ∗ X86.regsOwn rb9) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x27#64) (imm := 0x19#64)
      (bs := [0xb8#8, 0x19#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb8)
      (hext _) (by decide) (by decide) (by decide)
    simpa [rb9, bv64_add_ofNat] using h
  refine step_bind hc27 hs27 (by sep_perm) ?_
  -- Common register facts for rb9
  have hreg9_from4 : ∀ r ∈ ([.rdi, .rsi, .rdx, .rsp, .rbx, .r12, .r13, .r14, .r15] : List Reg64),
      rb9.readReg64 r = rb4.readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show rb9.readReg64 .rdi = rb7.readReg64 .rdi from rfl).trans
        ((agreeExcept_af_regs hag7 .rdi).trans (agreeExcept_af_regs hag6 .rdi))
    · exact (show rb9.readReg64 .rsi = rb7.readReg64 .rsi from rfl).trans
        ((agreeExcept_af_regs hag7 .rsi).trans (agreeExcept_af_regs hag6 .rsi))
    · exact (show rb9.readReg64 .rdx = rb7.readReg64 .rdx from rfl).trans
        ((agreeExcept_af_regs hag7 .rdx).trans (agreeExcept_af_regs hag6 .rdx))
    · exact (show rb9.readReg64 .rsp = rb7.readReg64 .rsp from rfl).trans
        ((agreeExcept_af_regs hag7 .rsp).trans (agreeExcept_af_regs hag6 .rsp))
    · exact (show rb9.readReg64 .rbx = rb7.readReg64 .rbx from rfl).trans
        ((agreeExcept_af_regs hag7 .rbx).trans (agreeExcept_af_regs hag6 .rbx))
    · exact (show rb9.readReg64 .r12 = rb7.readReg64 .r12 from rfl).trans
        ((agreeExcept_af_regs hag7 .r12).trans (agreeExcept_af_regs hag6 .r12))
    · exact (show rb9.readReg64 .r13 = rb7.readReg64 .r13 from rfl).trans
        ((agreeExcept_af_regs hag7 .r13).trans (agreeExcept_af_regs hag6 .r13))
    · exact (show rb9.readReg64 .r14 = rb7.readReg64 .r14 from rfl).trans
        ((agreeExcept_af_regs hag7 .r14).trans (agreeExcept_af_regs hag6 .r14))
    · exact (show rb9.readReg64 .r15 = rb7.readReg64 .r15 from rfl).trans
        ((agreeExcept_af_regs hag7 .r15).trans (agreeExcept_af_regs hag6 .r15))
  have hrdi9 : rb9.readReg64 .rdi = rb.readReg64 .rdi := hreg9_from4 .rdi (by simp)
  have hrsi9 : rb9.readReg64 .rsi = rb.readReg64 .rsi := hreg9_from4 .rsi (by simp)
  have hrdx9 : rb9.readReg64 .rdx = rb.readReg64 .rdx := (hreg9_from4 .rdx (by simp)).trans hrdx4
  have hrsp9 : rb9.readReg64 .rsp = rsp - 120#64 := (hreg9_from4 .rsp (by simp)).trans hrsp4
  have hdf9 : rb9.rflags.df = false := by
    have h4 : rb4.rflags.df = false := by
      change (computeSub .Q64 (rsp - 8#64) 0x70#64 false rb3.rflags.df).2.df = false
      unfold computeSub; exact hdf
    have h5 : rb5.rflags.df = false := by
      change (computeSub .Q64 (rb.readReg64 .rdx) 0x7ffffffffffffffe#64 false rb4.rflags.df).2.df = false
      unfold computeSub; exact h4
    have h6 : rb6.rflags.df = false := by
      have h := agreeExcept_af_df hag6
      change rb6.rflags.df = (computeLogicFlags .D32 _ rb5.rflags.df).1.df at h
      unfold computeLogicFlags at h; exact h.trans h5
    have h7 : rb7.rflags.df = false := by
      have h := agreeExcept_af_df hag7
      change rb7.rflags.df = (computeLogicFlags .B8 _ rb6.rflags.df).1.df at h
      unfold computeLogicFlags at h; exact h.trans h6
    exact h7
  -- Shared epilogue from 0x2e after syscall returns `retVal` with resource `Qres`
  have hEpilogue : ∀ (retVal : BitVec 64) (Qres : X86.SepProp),
      X86.Reaches cfg (base + 0x2e#64)
        (X86.codeAt base slice ∗
          (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗
          X86.Reaches.afterSyscallRegsOwn rb9 retVal ∗
          X86.ptsToUninit (rsp - 128#64) 8 ∗ X86.ptsToUninit (rsp - 120#64) 96 ∗
          X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .r8) ∗
          X86.ptsToUninit (rsp - 16#64) 8 ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
          X86.stackBytes (rsp - 128#64) (cap - 128) ∗
          X86.retSlot rsp retAddr ∗
          Qres ∗ ErrnoOwn tp ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased)
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Cc rb rbOut ∧
             readCallConvRets sysv6Cc rbOut =
               [.int .w64 (if retVal < syscallErrThreshold then retVal else 0xffffffffffffffff#64)]⌝ ∗
            X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
            Qres ∗ ErrnoOwn tp) := by
    intro retVal Qres
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.Reaches.afterSyscallRegsOwn rb9 retVal ∗ _)) ?_
    rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
    let rb10 := X86.Reaches.afterSyscallRegs rb9 rcx' r11' retVal
    -- 2e: mov %rax, %rdi
    let rb11 := rb10.writeReg64 .rdi retVal
    have hs2e : X86.Reaches cfg (base + 0x2e#64)
        (X86.codeAt (base + 0x2e#64) [0x48#8, 0x89#8, 0xc7#8] ∗ X86.regsOwn rb10)
        (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗ X86.regsOwn rb11) :=
      step_mov64_eq (dst := .rdi) (src := .rax) (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl
    refine step_bind hc2e hs2e (by sep_perm) ?_
    -- 31: call __syscall_ret
    let rb12 := rb11.writeReg64 .rsp (rsp - 128#64)
    have hs31 : X86.Reaches cfg (base + 0x31#64)
        (X86.codeAt (base + 0x31#64) [0xe8#8, r0, r1, r2, r3] ∗ X86.regsOwn rb11 ∗ X86.ptsToUninit (rsp - 128#64) 8)
        (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗
          X86.regsOwn rb12 ∗ X86.ptsToU64 (rsp - 128#64) .full (base + 0x36#64)) := by
      have h := step_call_rel (cfg := cfg) (pc := base + 0x31#64)
        (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
        (bs := [0xe8#8, r0, r1, r2, r3]) (rb := rb11) (hext _) (by simp) (by simp)
        (decode_callRel_5 r0 r1 r2 r3)
      have hr11 : rb11.readReg64 .rsp = rsp - 120#64 := hrsp9
      have hsub128 : (rsp - 120#64) - 8#64 = rsp - 128#64 := by bv_omega
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hr11, hsub128, bv64_add_ofNat, hRW] at h
      have h36 : base + BitVec.ofNat 64 (0x31 + 5) = base + BitVec.ofNat 64 0x36 := rfl
      rw [h36, hTgtRet] at h; exact h
    refine step_bind hc31 hs31 (by sep_perm) ?_
    -- Invoke `syscall_ret_fnSpecAt`
    have halign12 : X86.rspAlignedEntry (rb12.readReg64 .rsp) := by
      change X86.rspAlignedEntry (rsp - 128#64)
      unfold X86.rspAlignedEntry at halign ⊢
      have h128 : 128 ≤ rsp.toNat := Nat.le_trans hcap128 hcapLe
      have hsub : (rsp - 128#64).toNat = rsp.toNat - 128 := bv64_toNat_sub_of_le h128
      have hmod : (rsp - 128#64).toNat % 16 = rsp.toNat % 16 := by rw [hsub]; omega
      exact hmod.trans halign
    have hdf12 : rb12.rflags.df = false := hdf9
    have hsr := syscall_ret_fnSpecAt (cfg := cfg) (pl := pl) (tp := tp) (r := retVal)
      hprog hpl.errno_loc_addr hpl.errno_loc_def rb12 (base + 0x36#64) (cap - 128)
      halign12 hdf12 (by dsimp only [syscallRetFnSpec]; omega)
    dsimp only [syscallRetFnSpec] at hsr
    rw [readCallConvArgs_sysv6] at hsr; dsimp only [] at hsr
    have hrdi12 : rb12.readReg64 .rdi = retVal := rfl
    have hrsp12 : rb12.readReg64 .rsp = rsp - 128#64 := rfl
    rw [hrsp12] at hsr
    refine X86.Reaches.bind_at
      (X86.Reaches.conseq (by
          refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
              _ ⊢ (((CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗
                X86.regsOwn rb12 ∗ X86.retSlot (rsp - 128#64) (base + 0x36#64) ∗
                X86.stackBytes (rsp - 128#64) (cap - 128) ∗ ErrnoOwn tp ∗
                tlsRes (some tp) ∗ x86V4Arch.ditInv .erased) ∗
                (X86.codeAt base slice ∗ X86.ptsToUninit (rsp - 120#64) 96 ∗
                  X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .r8) ∗
                  X86.ptsToUninit (rsp - 16#64) 8 ∗
                  X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
                  X86.retSlot rsp retAddr ∗ Qres))) ?_
          refine X86.sepConj_mono_left _ ?_
          refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hrdi12)) ?_
          sep_perm)
        (fun pc' => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
        (X86.Reaches.frame _ hsr)) ?_
    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.reaches_exists_elim fun rb13 => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb12 rb13⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hpres13 => ?_
    -- Normalize `if retVal < syscallErrThreshold then ... else ...` into `⌜rets = ...⌝ ∗ ErrnoOwn tp`
    have hnormPost :
        (if retVal < syscallErrThreshold then
          ⌜readCallConvRets sysv6Cc rb13 = [.int .w64 retVal]⌝ ∗ ErrnoOwn tp
        else
          ⌜readCallConvRets sysv6Cc rb13 = [.int .w64 0xffffffffffffffff#64]⌝ ∗
          TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full (0#32 - retVal.truncate 32)) ⊢
        (⌜readCallConvRets sysv6Cc rb13 =
            [.int .w64 (if retVal < syscallErrThreshold then retVal else 0xffffffffffffffff#64)]⌝ ∗
          ErrnoOwn tp) := by
      split
      · exact X86.Entails.rfl
      · refine X86.sepConj_mono_right _ ?_
        unfold ErrnoOwn
        refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepExists_intro _ (0#32 - retVal.truncate 32)))
        exact X86.Entails.rfl
    let Rpost :=
      X86.regsOwn rb13 ∗ X86.retSlot (rsp - 128#64) (base + 0x36#64) ∗
      X86.stackBytes (rsp - 128#64) (cap - 128) ∗
      X86.codeAt base slice ∗ X86.ptsToUninit (rsp - 120#64) 96 ∗
      X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .r8) ∗
      X86.ptsToUninit (rsp - 16#64) 8 ∗
      X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
      X86.retSlot rsp retAddr ∗ Qres
    refine X86.Reaches.mono_pre
      (P' := (⌜readCallConvRets sysv6Cc rb13 =
          [.int .w64 (if retVal < syscallErrThreshold then retVal else 0xffffffffffffffff#64)]⌝ ∗
        ErrnoOwn tp) ∗ Rpost) (by
        refine X86.Entails.trans (by
            dsimp only [Rpost]
            sep_perm :
            _ ⊢ (((if retVal < syscallErrThreshold then
              ⌜readCallConvRets sysv6Cc rb13 = [.int .w64 retVal]⌝ ∗ ErrnoOwn tp
            else
              ⌜readCallConvRets sysv6Cc rb13 = [.int .w64 0xffffffffffffffff#64]⌝ ∗
              TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full (0#32 - retVal.truncate 32)) ∗ Rpost) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
        exact X86.sepConj_mono_left _ hnormPost) ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜readCallConvRets sysv6Cc rb13 =
          [.int .w64 (if retVal < syscallErrThreshold then retVal else 0xffffffffffffffff#64)]⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hret13 => ?_
    rw [readCallConvRets_sysv6] at hret13
    have hrax13 : rb13.readReg64 .rax =
        (if retVal < syscallErrThreshold then retVal else 0xffffffffffffffff#64) := by
      injection hret13 with h1; injection h1
    have hrsp13 : rb13.readReg64 .rsp = rsp - 120#64 := by
      have h1 : rb13.readReg64 .rsp = rb12.readReg64 .rsp + 8#64 := hpres13.1
      rw [hrsp12] at h1; exact h1.trans (by bv_omega)
    -- 36: add $0x70, %rsp
    let rf14 := (computeAdd .Q64 (rsp - 120#64) 0x70#64 false rb13.rflags.df).2
    let rb14 := (rb13.writeReg64 .rsp (rsp - 8#64)).setRFlags rf14
    have hs36 : X86.Reaches cfg (base + 0x36#64)
        (X86.codeAt (base + 0x36#64) [0x48#8, 0x83#8, 0xc4#8, 0x70#8] ∗ X86.regsOwn rb13)
        (fun pc' => ⌜pc' = base + 0x3a#64⌝ ∗ X86.regsOwn rb14) := by
      have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x36#64) (imm := 0x70#64)
        (bs := [0x48#8, 0x83#8, 0xc4#8, 0x70#8]) (r := .rsp) (rb := rb13)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrsp13] at h
      have hadd120 : rsp - 120#64 + 0x70#64 = rsp - 8#64 := by bv_omega
      rw [hadd120] at h; simpa [rb14, rf14, bv64_add_ofNat] using h
    refine step_bind hc36 hs36 (by dsimp only [Rpost]; sep_perm) ?_
    have hrsp14 : rb14.readReg64 .rsp = rsp - 8#64 := rfl
    -- 3a: pop %rbp
    let rb15 := (rb14.writeReg64 .rsp rsp).writeReg64 .rbp (rb.readReg64 .rbp)
    have hs3a : X86.Reaches cfg (base + 0x3a#64)
        (X86.codeAt (base + 0x3a#64) [0x5d#8] ∗ X86.regsOwn rb14 ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp))
        (fun pc' => ⌜pc' = base + 0x3b#64⌝ ∗ X86.regsOwn rb15 ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp)) := by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x3a#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb14)
        (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrsp14] at h
      have h8 : rsp - 8#64 + 8#64 = rsp := by bv_omega
      rw [h8] at h; simpa [rb15, bv64_add_ofNat] using h
    refine step_bind hc3a hs3a (by sep_perm) ?_
    -- Reclaim call slot, saved r8, saved rbp into `stackBytes rsp cap`
    refine X86.Reaches.bupd_left (by
        refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
            _ ⊢ (X86.ptsTo (rsp - 128#64) .full (AsmCore.leBytes64 (base + 0x36#64)) ∗
              X86.ptsTo (rsp - 24#64) .full (AsmCore.leBytes64 (rb.readReg64 .r8)) ∗
              X86.ptsTo (rsp - 8#64) .full (AsmCore.leBytes64 (rb.readReg64 .rbp)) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
          (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
            (X86.sepConj_mono (X86.ptsTo_to_uninit _ _) (X86.bupd_intro _)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
        exact X86.bupd_sepConj _ _) ?_
    have hl1 : (AsmCore.leBytes64 (base + 0x36#64)).length = 8 := AtomSep.Pure.leBytes64_length _
    have hl2 : (AsmCore.leBytes64 (rb.readReg64 .r8)).length = 8 := AtomSep.Pure.leBytes64_length _
    have hl3 : (AsmCore.leBytes64 (rb.readReg64 .rbp)).length = 8 := AtomSep.Pure.leBytes64_length _
    -- 3b: ret
    let rb16 := rb15.writeReg64 .rsp (rsp + 8#64)
    have hs3b : X86.Reaches cfg (base + 0x3b#64)
        (X86.codeAt (base + 0x3b#64) [0xc3#8] ∗ X86.regsOwn rb15 ∗ X86.retSlot rsp retAddr)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb16 ∗ X86.retSlot rsp retAddr) := by
      have h := step_ret (cfg := cfg) (pc := base + 0x3b#64) (retAddr := retAddr) (rb := rb15)
        (q := .full) (hext _)
      have hr15 : rb15.readReg64 .rsp = rsp := rfl
      dsimp only [X86.retSlot]; rw [hr15] at h; exact h
    refine X86.Reaches.conseq (by
        rw [hl1, hl2, hl3, hsb128, hsp128]
        dsimp only [X86.retSlot]
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb15 ∗ X86.ptsToU64 rsp .full retAddr) ∗
              ((X86.stackBytes (rsp - 128#64) (cap - 128) ∗
                (X86.ptsToUninit (rsp - 128#64) 8 ∗ X86.ptsToUninit (rsp - 120#64) 96 ∗
                 X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
                 X86.ptsToUninit (rsp - 8#64) 8)) ∗
                Qres ∗ ErrnoOwn tp)) ∗ _) ?_
        exact X86.sepConj_elim_left _ _)
      (fun pc' => ?_)
      (X86.Reaches.frame (X86.stackBytes rsp cap ∗ Qres ∗ ErrnoOwn tp) (step_with_code hc3b hs3b))
    have hcal13 : ∀ r ∈ ([.rbx, .r12, .r13, .r14, .r15] : List Reg64), rb13.readReg64 r = rb.readReg64 r := by
      intro r hr
      have h1 := hpres13.2.2 (.gpr r) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
      have h1' : rb13.readReg64 r = rb12.readReg64 r := by injection h1
      have h2 : rb12.readReg64 r = rb9.readReg64 r := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
      have h3 : rb9.readReg64 r = rb4.readReg64 r := hreg9_from4 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)
      have h4 : rb4.readReg64 r = rb.readReg64 r := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
      exact h1'.trans (h2.trans (h3.trans h4))
    have hdf16 : rb16.rflags.df = rb.rflags.df := by
      have h13 : rb13.rflags.df = false := hpres13.2.1.trans hdf12
      have h14 : rb14.rflags.df = false := by
        change (computeAdd .Q64 (rsp - 120#64) 0x70#64 false rb13.rflags.df).2.df = false
        simp [computeAdd, h13]
      exact h14.trans hdf.symm
    have hpres16 : SysvPreserved sysv6Cc rb rb16 := by
      refine sysvPreserved_of_same_calleeSaved rfl hdf16 ?_ rfl ?_ ?_ ?_ ?_
      · exact hcal13 .rbx (by simp)
      · exact hcal13 .r12 (by simp)
      · exact hcal13 .r13 (by simp)
      · exact hcal13 .r14 (by simp)
      · exact hcal13 .r15 (by simp)
    have hret16 : readCallConvRets sysv6Cc rb16 =
        [.int .w64 (if retVal < syscallErrThreshold then retVal else 0xffffffffffffffff#64)] := by
      rw [readCallConvRets_sysv6]
      change [Val.int .w64 (rb13.readReg64 .rax)] = _
      rw [hrax13]
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜pc' = retAddr⌝ ∗ (X86.regsOwn rb16 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          Qres ∗ ErrnoOwn tp) ∗ _)) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb16)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    exact X86.sepConj_mono_left _ (X86.pure_intro ⟨hpres16, hret16⟩)
  -- 2c: syscall (__NR_mremap = 0x19)
  have hS := hSys rb9 rfl hrdi9 hrsi9 hrdx9 rfl
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre (by sep_perm)
      (X86.Reaches.frame
        ((CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗
          X86.ptsToUninit (rsp - 128#64) 8 ∗ X86.ptsToUninit (rsp - 120#64) 96 ∗
          X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .r8) ∗
          X86.ptsToUninit (rsp - 16#64) 8 ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
          X86.stackBytes (rsp - 128#64) (cap - 128) ∗
          X86.retSlot rsp retAddr ∗ ErrnoOwn tp ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased)
        (step_with_code hc2c hS)))
    (fun pc1 => ?_)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc1 = base + 0x2e#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpc1 => ?_; subst hpc1
  let D1 : X86.SepProp :=
    ∃ₛ newBase : BitVec 64,
      ⌜AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
       newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      X86.Reaches.afterSyscallRegsOwn rb9 newBase ∗ Qok newBase
  let D2 : X86.SepProp :=
    ∃ₛ errRet : BitVec 64,
      ⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗
      X86.Reaches.afterSyscallRegsOwn rb9 errRet ∗ Ppre
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((D1 ∨ₛ D2) ∗ _)) ?_
  rw [X86.sepOr_sepConj_left]
  refine reaches_sepOr_elim ?_ ?_
  · -- Success disjunct
    dsimp only [D1]
    rw [X86.sepExists_sepConj_left]
    refine X86.Reaches.exists_left fun newBase => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
              newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hmin, hpg, hlim⟩ => ?_
    have hlt : newBase < syscallErrThreshold := base_lt_syscallErrThreshold hlim
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (hEpilogue newBase (Qok newBase))
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜SysvPreserved sysv6Cc rb rbOut ∧
              readCallConvRets sysv6Cc rbOut = [.int .w64 (if newBase < syscallErrThreshold then newBase else 0xffffffffffffffff#64)]⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hpres, hrets⟩ => ?_
    simp only [hlt, ↓reduceIte] at hrets
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hpres)) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          (Qok newBase ∗ ErrnoOwn tp)) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.Entails.trans ?_ (X86.sepOr_intro_left _ _)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ newBase)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    exact X86.sepConj_mono_left _ (X86.pure_intro ⟨hrets, hmin, hpg, hlim⟩)
  · -- Error disjunct (`-ENOMEM` or `-EFAULT`)
    dsimp only [D2]
    rw [X86.sepExists_sepConj_left]
    refine X86.Reaches.exists_left fun errRet => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun herr => ?_
    have hnlt : ¬ (errRet < syscallErrThreshold) := errRet_ge_syscallErrThreshold herr
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (hEpilogue errRet Ppre)
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜SysvPreserved sysv6Cc rb rbOut ∧
              readCallConvRets sysv6Cc rbOut = [.int .w64 (if errRet < syscallErrThreshold then errRet else 0xffffffffffffffff#64)]⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hpres, hrets⟩ => ?_
    simp only [hnlt, ↓reduceIte] at hrets
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hpres)) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          (Ppre ∗ ErrnoOwn tp)) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.Entails.trans ?_ (X86.sepOr_intro_right _ _)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    exact X86.sepConj_mono_left _ (X86.pure_intro hrets)

/-- `mremap(oldAddr, oldSize, newSize, MREMAP_MAYMOVE)` at VA granularity `g`. -/
theorem mremap_maymove_fnSpecAt (g : AtomSep.VaGranularity) {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (tp oldAddr : BitVec 64) (oldSize newSize : Nat) (bs : List (BitVec 8))
    (hpl : MuslRustX86VmPlacement pl) :
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr mremapAtomId)
      (vmCodeBundle pl) (mremapMaymoveFnSpecAt g tp oldAddr oldSize newSize bs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [mremapMaymoveFnSpecAt]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨haddr, hold, hnew, hflags, hpg, hold_pos, hnew_pos, hnew_lim, hold_lim, hbs_le⟩ => ?_
  have hnew_le : (rb.readReg64 .rdx).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
    have h1 := len_le_pageAlignUp newSize; have h2 := maxVmaBytes_le_mmapCap g; omega
  let oldAligned := AsmCore.pageAlignUp oldSize
  let newAligned := AsmCore.pageAlignUp newSize
  let keepLen := min bs.length newAligned
  let Ppre :=
    X86.ptsTo oldAddr .full bs ∗
    X86.ptsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
    X86.anonRange oldAddr oldAligned ∗
    X86.mappedPageRange (oldAddr.toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
    X86.vaSlotsAt g 2 ∗
    X86.physMemOwn (newAligned - oldAligned)
  let Qok := fun newBase : BitVec 64 =>
    X86.ptsTo newBase .full (bs.take newAligned) ∗
    X86.ptsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ∗
    X86.anonRange newBase newAligned ∗
    X86.mappedPageRange (newBase.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
    X86.physMemOwn (oldAligned - newAligned)
  refine X86.Reaches.conseq (by dsimp only [Ppre]; sep_perm) (fun pc' => ?_)
    (mremap_generic (cfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩) (pl := pl)
      (rb := rb) (retAddr := retAddr) (tp := tp) (cap := cap)
      (Ppre := Ppre) (Qok := Qok) (newAligned := newAligned)
      rfl hpl halign hdf hcap hnew_le hflags
      (fun rbSys hrax hrdi hrsi hrdx hr10 => by
        have h1 : rbSys.regs.get .rax = X86.__NR_mremap := hrax
        have h2 : rbSys.regs.get .rdi = oldAddr := hrdi.trans haddr
        have h3 : (rbSys.regs.get .rsi).toNat = oldSize := (congrArg BitVec.toNat hrsi).trans hold
        have h4 : (rbSys.regs.get .rdx).toNat = newSize := (congrArg BitVec.toNat hrdx).trans hnew
        have h5 : rbSys.regs.get .r10 = AsmCore.MREMAP_MAYMOVE := hr10
        have h := X86.Reaches.step_syscall_mremap_maymove_at g (onExit := onExit) (oom := oom)
          (onFault := onFault) (pc := pl.atomAddr mremapAtomId + 0x2c#64) (rb := rbSys) (bs := bs)
          h1 h5 (by rw [h2]; exact hpg) (by omega) (by omega) (by rw [h4]; exact hnew_lim)
          (by rw [h2, h3]; exact hold_lim) (by rw [h3]; exact hbs_le)
        dsimp only at h; rw [h2, h3, h4] at h
        have ha : (pl.atomAddr mremapAtomId + 0x2c#64) + 2#64 = pl.atomAddr mremapAtomId + 0x2e#64 := by bv_omega
        rw [ha] at h; exact h))
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ ?_)))
  refine X86.sepOr_elim (X86.Entails.trans ?_ (X86.sepOr_intro_left _ _))
    (X86.Entails.trans ?_ (X86.sepOr_intro_right _ _))
  · refine X86.sepExists_elim fun newBase => X86.Entails.trans ?_ (X86.sepExists_intro _ newBase)
    dsimp only [Qok]; sep_perm
  · dsimp only [Ppre]; sep_perm

/-- `mremap(oldAddr, oldSize, newSize, MREMAP_MAYMOVE)` with recyclable `vmaTokenAt g`. -/
theorem mremap_maymove_vma_fnSpecAt (g : AtomSep.VaGranularity) {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (tp oldAddr : BitVec 64) (oldSize newSize : Nat) (bs : List (BitVec 8))
    (hpl : MuslRustX86VmPlacement pl) :
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr mremapAtomId)
      (vmCodeBundle pl) (mremapMaymoveVmaFnSpecAt g tp oldAddr oldSize newSize bs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [mremapMaymoveVmaFnSpecAt]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨haddr, hold, hnew, hflags, hpg, hold_pos, hnew_pos, hnew_lim, hold_lim, hbs_le⟩ => ?_
  have hnew_le : (rb.readReg64 .rdx).toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
    have h1 := len_le_pageAlignUp newSize; have h2 := maxVmaBytes_le_mmapCap g; omega
  let oldAligned := AsmCore.pageAlignUp oldSize
  let newAligned := AsmCore.pageAlignUp newSize
  let keepLen := min bs.length newAligned
  let Ppre :=
    X86.ptsTo oldAddr .full bs ∗
    X86.ptsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
    X86.anonRange oldAddr oldAligned ∗
    X86.mappedPageRange (oldAddr.toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
    X86.vmaTokenAt g oldAddr oldAligned ∗
    X86.vaSlotsAt g 2 ∗
    X86.physMemOwn (newAligned - oldAligned)
  let Qok := fun newBase : BitVec 64 =>
    X86.ptsTo newBase .full (bs.take newAligned) ∗
    X86.ptsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ∗
    X86.anonRange newBase newAligned ∗
    X86.mappedPageRange (newBase.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
    X86.vmaTokenAt g newBase newAligned ∗
    X86.vaSlotsAt g 2 ∗
    X86.physMemOwn (oldAligned - newAligned)
  refine X86.Reaches.conseq (by dsimp only [Ppre]; sep_perm) (fun pc' => ?_)
    (mremap_generic (cfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩) (pl := pl)
      (rb := rb) (retAddr := retAddr) (tp := tp) (cap := cap)
      (Ppre := Ppre) (Qok := Qok) (newAligned := newAligned)
      rfl hpl halign hdf hcap hnew_le hflags
      (fun rbSys hrax hrdi hrsi hrdx hr10 => by
        have h1 : rbSys.regs.get .rax = X86.__NR_mremap := hrax
        have h2 : rbSys.regs.get .rdi = oldAddr := hrdi.trans haddr
        have h3 : (rbSys.regs.get .rsi).toNat = oldSize := (congrArg BitVec.toNat hrsi).trans hold
        have h4 : (rbSys.regs.get .rdx).toNat = newSize := (congrArg BitVec.toNat hrdx).trans hnew
        have h5 : rbSys.regs.get .r10 = AsmCore.MREMAP_MAYMOVE := hr10
        have h := X86.Reaches.step_syscall_mremap_maymove_vma_at g (onExit := onExit) (oom := oom)
          (onFault := onFault) (pc := pl.atomAddr mremapAtomId + 0x2c#64) (rb := rbSys) (bs := bs)
          h1 h5 (by rw [h2]; exact hpg) (by omega) (by omega) (by rw [h4]; exact hnew_lim)
          (by rw [h2, h3]; exact hold_lim) (by rw [h3]; exact hbs_le)
        dsimp only at h; rw [h2, h3, h4] at h
        have ha : (pl.atomAddr mremapAtomId + 0x2c#64) + 2#64 = pl.atomAddr mremapAtomId + 0x2e#64 := by bv_omega
        rw [ha] at h; exact h))
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ ?_)))
  refine X86.sepOr_elim (X86.Entails.trans ?_ (X86.sepOr_intro_left _ _))
    (X86.Entails.trans ?_ (X86.sepOr_intro_right _ _))
  · refine X86.sepExists_elim fun newBase => X86.Entails.trans ?_ (X86.sepExists_intro _ newBase)
    dsimp only [Qok]; sep_perm
  · dsimp only [Ppre]; sep_perm

/-! ## 3. Allocator Dependency Interface Bundles (`MuslRustX86AllocDepsIface`, `MuslRustX86AllocVmaDepsIface`) -/

/-- Existential interface bundle packaging all musl virtual-memory syscall contracts
    (`mmap`, `mprotect`, `munmap`, `mremap`) at VA granularity `g` for downstream
    allocator (`MallocngX86`) proofs. -/
structure MuslRustX86AllocDepsIface (g : AtomSep.VaGranularity)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop)
    (pl : LinkPlacement) (codeP : X86.SepProp) : Prop where
  mmap_anon_rw : ∀ len,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mmap") codeP
      (mmapAnonRwFnSpecAt g len)
  mmap_anon_rw_zero : ∀ len,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mmap") codeP
      (mmapAnonRwZeroFnSpecAt g len)
  mmap_anon_protNone : ∀ len,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mmap") codeP
      (mmapAnonProtNoneFnSpecAt g len)
  mmap_fixed_protNone : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mmap") codeP
      (mmapFixedProtNoneFnSpec addr len Preg refund)
  mprotect_zero : ∀ addr,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mprotect") codeP
      (mprotectZeroFnSpec addr)
  mprotect_uninit_to_protNone : ∀ addr len,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mprotect") codeP
      (mprotectUninitToProtNoneFnSpec addr len)
  mprotect_protNone_to_uninit : ∀ addr len,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mprotect") codeP
      (mprotectProtNoneToUninitFnSpec addr len)
  mprotect_uninit_to_uninit : ∀ addr len,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mprotect") codeP
      (mprotectUninitToUninitFnSpec addr len)
  munmap : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "munmap") codeP
      (munmapFnSpec addr len Preg refund)
  mremap_maymove : ∀ tp oldAddr oldSize newSize bs,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mremap") codeP
      (mremapMaymoveFnSpecAt g tp oldAddr oldSize newSize bs)

/-- Extended allocator dependency interface adding recyclable `vmaTokenAt g` / `vaSlotsAt g`
    contracts for `mmap`, `munmap`, and `mremap`. -/
structure MuslRustX86AllocVmaDepsIface (g : AtomSep.VaGranularity)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop)
    (pl : LinkPlacement) (codeP : X86.SepProp) : Prop
    extends MuslRustX86AllocDepsIface g onExit oom onFault pl codeP where
  mmap_anon_rw_vma : ∀ len,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mmap") codeP
      (mmapAnonRwVmaFnSpecAt g len)
  mmap_anon_rw_zero_vma : ∀ len,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mmap") codeP
      (mmapAnonRwZeroVmaFnSpecAt g len)
  munmap_vma : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "munmap") codeP
      (munmapVmaFnSpecAt g addr len Preg refund)
  munmap_vma_exact : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "munmap") codeP
      (munmapVmaExactFnSpecAt g addr len Preg refund)
  mremap_maymove_vma : ∀ tp oldAddr oldSize newSize bs,
    FnSpecAt ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.symAddr "mremap") codeP
      (mremapMaymoveVmaFnSpecAt g tp oldAddr oldSize newSize bs)

/-- Instantiate `MuslRustX86AllocDepsIface` directly from `vmCodeBundle pl`. -/
theorem muslRustX86AllocDepsIface_of_atoms (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) :
    MuslRustX86AllocDepsIface g onExit oom onFault pl (vmCodeBundle pl) where
  mmap_anon_rw len := by rw [hpl.mmap_addr]; exact mmap_anon_rw_fnSpecAt g len hpl
  mmap_anon_rw_zero len := by rw [hpl.mmap_addr]; exact mmap_anon_rw_zero_fnSpecAt g len hpl
  mmap_anon_protNone len := by rw [hpl.mmap_addr]; exact mmap_anon_protNone_fnSpecAt g len hpl
  mmap_fixed_protNone addr len Preg refund hreg := by
    rw [hpl.mmap_addr]; exact mmap_fixed_protNone_fnSpecAt addr len Preg refund hpl hreg
  mprotect_zero addr := mprotect_zero_fnSpecAt hpl addr
  mprotect_uninit_to_protNone addr len := mprotect_uninit_to_protNone_fnSpecAt hpl addr len
  mprotect_protNone_to_uninit addr len := mprotect_protNone_to_uninit_fnSpecAt hpl addr len
  mprotect_uninit_to_uninit addr len := mprotect_uninit_to_uninit_fnSpecAt hpl addr len
  munmap addr len Preg refund hreg := munmap_fnSpecAt hpl addr len Preg refund hreg
  mremap_maymove tp oldAddr oldSize newSize bs := by
    rw [hpl.mremap_addr]; exact mremap_maymove_fnSpecAt g tp oldAddr oldSize newSize bs hpl

/-- Instantiate `MuslRustX86AllocVmaDepsIface` directly from `vmCodeBundle pl`. -/
theorem muslRustX86AllocVmaDepsIface_of_atoms (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) :
    MuslRustX86AllocVmaDepsIface g onExit oom onFault pl (vmCodeBundle pl) where
  toMuslRustX86AllocDepsIface := muslRustX86AllocDepsIface_of_atoms g hpl
  mmap_anon_rw_vma len := by rw [hpl.mmap_addr]; exact mmap_anon_rw_vma_fnSpecAt g len hpl
  mmap_anon_rw_zero_vma len := by rw [hpl.mmap_addr]; exact mmap_anon_rw_zero_vma_fnSpecAt g len hpl
  munmap_vma addr len Preg refund hreg := munmap_vma_fnSpecAt hpl g addr len Preg refund hreg
  munmap_vma_exact addr len Preg refund hreg := munmap_vma_exact_fnSpecAt hpl g addr len Preg refund hreg
  mremap_maymove_vma tp oldAddr oldSize newSize bs := by
    rw [hpl.mremap_addr]; exact mremap_maymove_vma_fnSpecAt g tp oldAddr oldSize newSize bs hpl

end VerifiedLibraries.MuslRustX86
