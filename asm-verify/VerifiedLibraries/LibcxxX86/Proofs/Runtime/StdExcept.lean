/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StdExceptAt
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# LLVM `libc++` `<stdexcept>` & `<exception>` Runtime Proofs (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.StdExcept`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proofs for the 4 core `stdexcept.cpp` / `exception.cpp`
atoms on x86-64:
1. `std::runtime_error::what() const` (`std_runtime_error_whatAtom`)
2. `std::logic_error::what() const` (`std_logic_error_whatAtom`)
3. `std::exception::~exception()` D2/D1 (`std_bad_typeid_bad_typeidAtom`)
4. `std::runtime_error::runtime_error(const runtime_error&)` C2/C1 (`stdexcept_std_runtime_error_runtime_error_s7Atom`)
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

/-! ## 1. `std::runtime_error::what()` & `std::logic_error::what()` -/

@[expose] def stdExceptWhatSpec (objPtr msgPtr : BitVec 64) (q : Dfrac) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.head? = some (.int .w64 objPtr)⌝ ∗ X86.ptsToU64 (objPtr + 8#64) q msgPtr
      post := fun _ rets =>
        ⌜rets = [.int .w64 msgPtr]⌝ ∗ X86.ptsToU64 (objPtr + 8#64) q msgPtr }

private theorem what_atom_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} (objPtr msgPtr : BitVec 64) (q : Dfrac)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hbytes : atom.bytes = [0x48#8, 0x8b#8, 0x47#8, 0x08#8, 0xc3#8])
    (hrel : atom.relocs = [])
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (stdExceptWhatSpec objPtr msgPtr q) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [stdExceptWhatSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 objPtr)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = objPtr := by injection harg with h; injection h
  have hc0 : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + 0#64) [0x48#8, 0x8b#8, 0x47#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 4) hreal (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide)
  have hc4 : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + 4#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 4) (len := 1) hreal (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide)
  rw [BitVec.add_zero] at hc0
  have hstep0 := step_mov_reg64_mem64 (cfg := cfg) (pc := pl.atomAddr atom.id) (disp := 8#64)
    (v := msgPtr) (bs := [0x48#8, 0x8b#8, 0x47#8, 0x08#8]) (dst := .rax) (base := .rdi)
    (rb := rb) (q := q) (hext _) (by decide) (by decide) (by decide)
  rw [hrdi] at hstep0
  refine step_bind hc0 hstep0 (by sep_perm) ?_
  refine finish_ret_step (rbPre := rb.writeReg64 .rax msgPtr)
    (PostRes := X86.ptsToU64 (objPtr + 8#64) q msgPtr) (hext _) hc4 rfl ?_
    (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 .rax msgPtr) ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 (objPtr + 8#64) q msgPtr) ∗ _)) (X86.sepConj_elim_left _ _)) ?_
  · exact sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl
  · exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl

theorem std_runtime_error_what_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (objPtr msgPtr : BitVec 64) (q : Dfrac)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_runtime_error_whatAtom.id) ctx (stdExceptWhatSpec objPtr msgPtr q) :=
  what_atom_fnSpecAt objPtr msgPtr q hprog rfl rfl hcode

theorem std_logic_error_what_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (objPtr msgPtr : BitVec 64) (q : Dfrac)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_logic_error_whatAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_logic_error_whatAtom.id) ctx (stdExceptWhatSpec objPtr msgPtr q) :=
  what_atom_fnSpecAt objPtr msgPtr q hprog rfl rfl hcode

/-! ## 2. `std::exception::~exception()` (`D2`/`D1`, 1 insn `retq`) -/

@[expose] def stdExceptionDtorSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ _ => X86.emp }

theorem std_exception_dtor_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_bad_typeid_bad_typeidAtom.id) ctx stdExceptionDtorSpec := by
  intro rb retAddr cap _ _ _
  have hext : cfg.prog.externAt? (pl.atomAddr std_bad_typeid_bad_typeidAtom.id) = none := by
    rw [hprog]; rfl
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt (pl.atomAddr std_bad_typeid_bad_typeidAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr std_bad_typeid_bad_typeidAtom.id + 0#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 1) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  dsimp only [stdExceptionDtorSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  refine finish_ret_step hext hc0 rfl ?_ (by sep_perm) X86.Entails.rfl
  exact sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## 3. `std::runtime_error::runtime_error(const runtime_error&)` (`C2`/`C1`, 5 insns) -/

@[expose] def stdRuntimeErrorCopyCtorSpec (pl : LinkPlacement)
    (dstPtr srcPtr msgPtr : BitVec 64) (q : Dfrac) (rc : BitVec 32) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 dstPtr, .int .w64 srcPtr]⌝ ∗
        X86.ptsToUninit dstPtr 16 ∗
        X86.ptsToU64 (srcPtr + 8#64) q msgPtr ∗
        X86.ptsToU32 (msgPtr - 24#64 + 16#64) .full rc
      post := fun _ _ =>
        RuntimeErrorAt pl dstPtr msgPtr ∗
        X86.ptsToU64 (srcPtr + 8#64) q msgPtr ∗
        X86.ptsToU32 (msgPtr - 24#64 + 16#64) .full (rc + 1#32) }

theorem std_runtime_error_copy_ctor_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (dstPtr srcPtr msgPtr : BitVec 64) (q : Dfrac) (rc : BitVec 32)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hvtDef : pl.isUndefWeakTarget (.sym "_ZTVSt13runtime_error" false) = false)
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    FnSpecAt cfg (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) ctx
      (stdRuntimeErrorCopyCtorSpec pl dstPtr srcPtr msgPtr q rc) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).take 2 =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi)] := rfl
  dsimp only [stdRuntimeErrorCopyCtorSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜[Val.int .w64 (rb.readReg64 .rdi), Val.int .w64 (rb.readReg64 .rsi)] =
          [Val.int .w64 dstPtr, Val.int .w64 srcPtr]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = dstPtr := by injection harg with h1 _; injection h1
  have hrsi : rb.readReg64 .rsi = srcPtr := by injection harg with _ h2; injection h2 with h2' _; injection h2'
  -- Split dstPtr uninit16 into two 8-byte uninit slots
  have hsplit16 : X86.ptsToUninit dstPtr 16 =
      (X86.ptsToUninit dstPtr 8 ∗ X86.ptsToUninit (dstPtr + 8#64) 8) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by decide)]
  rw [hsplit16]
  -- Extract relocated instruction 0: `mov qword ptr [rdi], _ZTVSt13runtime_error+16` (7 bytes)
  let r0 : RelocSite := { offset := 3, kind := .abs32s, target := .sym "_ZTVSt13runtime_error" false, addend := 16 }
  obtain ⟨b0, b1, b2, b3, hc0, himm0⟩ := extract_abs32s_mov_mem64_rdi hreal
    (by intro r' hr'; simp [stdexcept_std_runtime_error_runtime_error_s7Atom] at hr'; subst hr'; decide)
    (off := 0) (r := r0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  rw [BitVec.add_zero] at hc0
  have hvptr : (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.symAddr "_ZTVSt13runtime_error" + 16#64 := by
    rw [himm0]; simp [r0, LinkPlacement.codeTargetBase, hvtDef, LinkPlacement.targetBase]
  have hc7 : X86.codeAt (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id + 7#64)
        [0x48#8, 0x8b#8, 0x46#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 7) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc11 : X86.codeAt (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id + 11#64)
        [0x48#8, 0x89#8, 0x47#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 11) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc15 : X86.codeAt (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id + 15#64)
        [0xf0#8, 0x83#8, 0x40#8, 0xf8#8, 0x01#8] :=
    codeAt_atom_noReloc_eq (off := 15) (len := 5) hreal (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id + 20#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 20) (len := 1) hreal (by decide) (by decide) (by decide)
  -- Step 0: mov qword ptr [rdi], vptr
  have hs0 := step_mov_mem64_imm_uninit (cfg := cfg)
    (pc := pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) (disp := 0#64)
    (imm := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0x48#8, 0xc7#8, 0x07#8, b0, b1, b2, b3]) (base := .rdi) (rb := rb)
    (hext _) (by simp) (by simp) (decode_mov_mem64_rdi_imm32s b0 b1 b2 b3)
  rw [hrdi, BitVec.add_zero, hvptr] at hs0
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- Step 1: mov rax, [rsi + 8]
  have hs1 := step_mov_reg64_mem64 (cfg := cfg)
    (pc := pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id + 7#64) (disp := 8#64)
    (v := msgPtr) (bs := [0x48#8, 0x8b#8, 0x46#8, 0x08#8]) (dst := .rax) (base := .rsi)
    (rb := rb) (q := q) (hext _) (by decide) (by decide) (by decide)
  rw [hrsi] at hs1
  refine step_bind hc7 hs1 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- Step 2: mov [rdi + 8], rax
  have hs2 := step_mov_mem64_reg64_uninit (cfg := cfg)
    (pc := pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id + 11#64) (disp := 8#64)
    (bs := [0x48#8, 0x89#8, 0x47#8, 0x08#8]) (base := .rdi) (src := .rax)
    (rb := rb.writeReg64 .rax msgPtr) (hext _) (by decide) (by decide) (by decide)
  have hrdi2 : (rb.writeReg64 .rax msgPtr).readReg64 .rdi = dstPtr := hrdi
  have hrax2 : (rb.writeReg64 .rax msgPtr).readReg64 .rax = msgPtr := rfl
  rw [hrdi2, hrax2] at hs2
  refine step_bind hc11 hs2 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- Step 3: lock add dword ptr [rax - 8], 1
  have hs3 := step_lock_add_mem32_imm (cfg := cfg)
    (pc := pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id + 15#64)
    (disp := 0xfffffffffffffff8#64) (imm := 1#64) (v := rc)
    (bs := [0xf0#8, 0x83#8, 0x40#8, 0xf8#8, 0x01#8]) (base := .rax)
    (rb := rb.writeReg64 .rax msgPtr) (hext _) (by decide) (by decide) (by decide)
  rw [hrax2, ← libcppRefstring_rc_addr msgPtr] at hs3
  have hrcAdd : ((computeAdd .D32 (rc.zeroExtend 64) (1#64 &&& 0xffffffff#64) false
      (rb.writeReg64 .rax msgPtr).rflags.df).1.truncate 32) = rc + 1#32 := by
    simp only [computeAdd, opSizeMask, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 &&& (4294967295#64 : BitVec 64)) = 1#64 := by decide
    have hlt32 : 2 ^ 32 < 2 ^ 64 := by decide
    have hrcLt := rc.isLt
    simp only [h1, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hrcLt hlt32)]
    have hm : (4294967295 : Nat) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hrcLt]
    omega
  dsimp only at hs3
  rw [hrcAdd] at hs3
  refine step_bind hc15 hs3 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- Step 4: ret
  refine finish_ret_step
    (rbPre := { rb.writeReg64 .rax msgPtr with
      rflags := (computeAdd .D32 (rc.zeroExtend 64) (1#64 &&& 0xffffffff#64) false
        (rb.writeReg64 .rax msgPtr).rflags.df).2 })
    (hext _) hc20 rfl ?_ (by sep_perm) ?_
  · exact sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl
  · unfold RuntimeErrorAt
    exact X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 dstPtr .full (pl.symAddr "_ZTVSt13runtime_error" + 16#64) ∗
              X86.ptsToU64 (dstPtr + 8#64) .full msgPtr) ∗
             X86.ptsToU64 (srcPtr + 8#64) q msgPtr ∗
             X86.ptsToU32 (msgPtr - 24#64 + 16#64) .full (rc + 1#32)) ∗ _)
      (X86.sepConj_elim_left _ _)

end VerifiedLibraries.LibcxxX86

end
