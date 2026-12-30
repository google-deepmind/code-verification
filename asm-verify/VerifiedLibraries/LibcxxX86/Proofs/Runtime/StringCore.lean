/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
public import VerifiedLibraries.CxxAbiX86.Proofs.NewDelete
public import VerifiedLibraries.CxxAbiX86.Proofs.GuardsAndAbort
public import VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StringAt

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringSteps

/-!
# LLVM `libc++` Core `std::string` & Throw Helpers (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringCore`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proofs for 13 `new_helpers.cpp` / `string.cpp` atoms:
- 7 non-returning throw helpers (`__throw_bad_alloc`, `__throw_length_error`, `__throw_out_of_range`,
  `__basic_string_common::__throw_{length_error,out_of_range}`, `basic_string::__throw_{length_error,out_of_range}`)
- `basic_string<char>::~basic_string()` (`D2Ev` / `D1Ev`)
- `basic_string<char>::operator=(char)`
- `basic_string<char>::at(size_t)` (mutable and `const` overloads)
- `basic_string<char>::assign(const char*, size_t)` (tail jump to `__assign_external`)
- `basic_string<char>::resize(size_t, char)` (in-place shrink and `append`-delegating grow)
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open AsmCore.Process X86 X86.Obj X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86 VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

public section

/-! ## 1. Non-Returning Throw Helpers (7 Atoms) -/

/-- Generic proof for `push %rax; [mov %rdi,%rsi;] mov $imm32,%edi; [xor %eax,%eax;] call target`
    non-returning throw wrappers. -/
private theorem throw_push_call_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} {abortSpec : FnSpec} {abortPre : X86.SepProp}
    {sym : String} {weak : Bool} {hasMovRsi hasXorEax : Bool}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (hdef : pl.isUndefWeakTarget (.sym sym weak) = false)
    (habort : FnSpecAt cfg (pl.symAddr sym) ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝)
    (hPushNo : sliceHasNoReloc atom.relocs 0 1 = true)
    (hPushBs : (atom.bytes.drop 0).take 1 = [0x50#8])
    (hMovRsi : hasMovRsi = true →
      sliceHasNoReloc atom.relocs 1 3 = true ∧ (atom.bytes.drop 1).take 3 = [0x48#8, 0x89#8, 0xfe#8])
    (movOff : Nat) (hMovOff : movOff = if hasMovRsi then 4 else 1)
    (hEdiNo : sliceHasNoReloc atom.relocs movOff 1 = true)
    (hEdiBs : (atom.bytes.drop movOff).take 1 = [0xbf#8])
    (hXorEax : hasXorEax = true →
      sliceHasNoReloc atom.relocs (movOff + 5) 2 = true ∧
      (atom.bytes.drop (movOff + 5)).take 2 = [0x31#8, 0xc0#8])
    (callOff : Nat) (hCallOff : callOff = movOff + 5 + if hasXorEax then 2 else 0)
    (hCallNo : sliceHasNoReloc atom.relocs callOff 1 = true)
    (hCallBs : (atom.bytes.drop callOff).take 1 = [0xe8#8])
    (hLen : callOff + 5 ≤ atom.bytes.length)
    (hRel : { offset := callOff + 1, kind := .plt32, target := .sym sym weak, addend := -4 } ∈ atom.relocs)
    (hNotTls : notTlsPaired atom.relocs { offset := callOff + 1, kind := .plt32, target := .sym sym weak, addend := -4 }) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [cxxAbortCallSpec] at hcap ⊢
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr atom.id; let rsp := rb.readReg64 .rsp
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x50#8] := by
    simpa [base, BitVec.add_zero] using codeAt_atom_noReloc_eq (off := 0) (len := 1) hreal hPushNo (by omega) hPushBs
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds (by omega) fun hrspGe h264 => ?_
  refine split_stackBytes_pre (by omega) h264 ?_
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  refine step_bind hc0 (X86.step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x50#8]) (src := .rax)
    (rb := rb) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hsp1 : rb1.readReg64 .rsp = rsp - 8#64 := rfl
  have hAlign1 : X86.rspAligned16 (rsp - 8#64) :=
    X86.rspAlignedEntry_sub_frame hsp (frame := 8) (by decide) (by omega)
  have hrsp1Ge : 8 ≤ (rsp - 8#64).toNat := by have := rsp.isLt; rw [BitVec.toNat_sub]; simp; omega
  have hAtMov : ∀ (rbM : X86Regs), rbM.readReg64 .rsp = rsp - 8#64 → rbM.rflags.df = false →
      X86.Reaches cfg (base + BitVec.ofNat 64 movOff)
        (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rbM ∗ X86.stackBytes (rsp - 8#64) (cap - 8) ∗
          abortPre ∗ X86.retSlot rsp retAddr ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rax))
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ ⌜False⌝) := by
    intro rbM hspM hdfM
    obtain ⟨b0, b1, b2, b3, hcEdi⟩ := extract_mov_edi_5 hreal hEdiNo hEdiBs (by omega)
    let imm64 := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64
    refine step_bind hcEdi (step_mov_reg32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 movOff)
      (imm := imm64) (bs := [0xbf#8, b0, b1, b2, b3]) (dst := .rdi) (rb := rbM)
      (hext _) (by simp) (by simp) (decode_mov_edi_imm32 b0 b1 b2 b3)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xbf#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 from rfl, bv64_add_ofNat]
    let rbE := rbM.writeReg32 .rdi (imm64.truncate 32)
    have hspE : rbE.readReg64 .rsp = rsp - 8#64 := by
      rw [show rbE = rbM.writeReg64 .rdi ((imm64.truncate 32).zeroExtend 64) from rfl,
        readReg64_writeReg64_ne _ (by decide), hspM]
    cases hasXorEax with
    | false =>
      have hco : callOff = movOff + 5 := by simpa using hCallOff
      rw [← hco]
      refine X86.Reaches.mono_pre (by rw [hspE]; sep_perm)
        (call_noreturn_rel32 (atom := atom) (sym := sym) (weak := weak) (abortSpec := abortSpec)
          (abortPre := abortPre) (rb := rbE) (cap := cap - 8)
          hext hreal hCallNo hCallBs hLen hRel hNotTls hdef hcc hlm htls
          (by rw [hspE]; exact hAlign1) (by rw [hspE]; exact hrsp1Ge) hdfM (by omega) habort hpre hpost)
    | true =>
      obtain ⟨hXNo, hXBs⟩ := hXorEax rfl
      have hcX := codeAt_atom_noReloc_eq (off := movOff + 5) (len := 2) hreal hXNo (by omega) hXBs
      refine step_bind hcX (step_xor_eax_eax (cfg := cfg) (pc := base + BitVec.ofNat 64 (movOff + 5))
        (rb := rbE) (hext _)) (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine reaches_step_agree_elim fun rbX hag => ?_
      have ⟨hregsX, _, _, hdfX, _, _, _, _⟩ := agreeExcept_af_all hag
      have hspX : rbX.readReg64 .rsp = rsp - 8#64 := by
        rw [readReg64_of_agree hregsX, readReg64_writeReg64_ne _ (by decide)]; exact hspE
      have hdfX' : rbX.rflags.df = false := by rw [hdfX, computeLogicFlags_df]; exact hdfM
      have hco : callOff = movOff + 5 + 2 := by simpa using hCallOff
      rw [← hco]
      refine X86.Reaches.mono_pre (by rw [hspX]; sep_perm)
        (call_noreturn_rel32 (atom := atom) (sym := sym) (weak := weak) (abortSpec := abortSpec)
          (abortPre := abortPre) (rb := rbX) (cap := cap - 8)
          hext hreal hCallNo hCallBs hLen hRel hNotTls hdef hcc hlm htls
          (by rw [hspX]; exact hAlign1) (by rw [hspX]; exact hrsp1Ge) hdfX' (by omega) habort hpre hpost)
  cases hasMovRsi with
  | false =>
    have hmo : movOff = 1 := by simpa using hMovOff
    rw [show BitVec.ofNat 64 ([0x50#8] : List (BitVec 8)).length = 1#64 from rfl, ← hmo]
    exact X86.Reaches.mono_pre (by sep_perm) (hAtMov rb1 hsp1 hdf)
  | true =>
    obtain ⟨hMNo, hMBs⟩ := hMovRsi rfl
    have hcM := codeAt_atom_noReloc_eq (off := 1) (len := 3) hreal hMNo (by omega) hMBs
    rw [show BitVec.ofNat 64 ([0x50#8] : List (BitVec 8)).length = 1#64 from rfl]
    refine step_bind hcM (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .rdi) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x89#8, 0xfe#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    have hmo : movOff = 1 + 3 := by simpa using hMovOff
    rw [← hmo]
    exact X86.Reaches.mono_pre (by sep_perm)
      (hAtMov (rb1.writeReg64 .rsi (rb1.readReg64 .rdi)) (by rw [readReg64_writeReg64_ne _ (by decide), hsp1]) hdf)

theorem std_throw_bad_alloc_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem) (hcode : ctx ⊢ CodeAtomLoaded std_throw_bad_allocAtom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (habort : FnSpecAt cfg (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr std_throw_bad_allocAtom.id) ctx
      (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) :=
  throw_push_call_fnSpecAt (weak := false) (hasMovRsi := false) (hasXorEax := true) (movOff := 1) (callOff := 8)
    hprog hcode hcc hlm htls rfl habort hpre hpost (by decide) (by decide) (by intro h; cases h)
    rfl (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem std_1_throw_length_error_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem) (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (habort : FnSpecAt cfg (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr std_1_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) :=
  throw_push_call_fnSpecAt (weak := false) (hasMovRsi := true) (hasXorEax := true) (movOff := 4) (callOff := 11)
    hprog hcode hcc hlm htls rfl habort hpre hpost (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩)
    rfl (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem std_1_throw_out_of_range_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem) (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (habort : FnSpecAt cfg (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr std_1_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) :=
  throw_push_call_fnSpecAt (weak := false) (hasMovRsi := true) (hasXorEax := true) (movOff := 4) (callOff := 11)
    hprog hcode hcc hlm htls rfl habort hpre hpost (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩)
    rfl (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem basic_string_common_throw_length_error_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__120__throw_length_errorB9nin220108EPKc" true) = false)
    (habort : FnSpecAt cfg (pl.symAddr "_ZNSt3__120__throw_length_errorB9nin220108EPKc") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) :=
  throw_push_call_fnSpecAt (hasMovRsi := false) (hasXorEax := false) (movOff := 1) (callOff := 6)
    hprog hcode hcc hlm htls hdef habort hpre hpost (by decide) (by decide) (by intro h; cases h)
    rfl (by decide) (by decide) (by intro h; cases h) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem basic_string_common_throw_out_of_range_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__120__throw_out_of_rangeB9nin220108EPKc" true) = false)
    (habort : FnSpecAt cfg (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nin220108EPKc") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) :=
  throw_push_call_fnSpecAt (hasMovRsi := false) (hasXorEax := false) (movOff := 1) (callOff := 6)
    hprog hcode hcc hlm htls hdef habort hpre hpost (by decide) (by decide) (by intro h; cases h)
    rfl (by decide) (by decide) (by intro h; cases h) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem basic_string_throw_length_error_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__120__throw_length_errorB9nin220108EPKc" true) = false)
    (habort : FnSpecAt cfg (pl.symAddr "_ZNSt3__120__throw_length_errorB9nin220108EPKc") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) :=
  throw_push_call_fnSpecAt (hasMovRsi := false) (hasXorEax := false) (movOff := 1) (callOff := 6)
    hprog hcode hcc hlm htls hdef habort hpre hpost (by decide) (by decide) (by intro h; cases h)
    rfl (by decide) (by decide) (by intro h; cases h) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem basic_string_throw_out_of_range_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__120__throw_out_of_rangeB9nin220108EPKc" true) = false)
    (habort : FnSpecAt cfg (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nin220108EPKc") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) :=
  throw_push_call_fnSpecAt (hasMovRsi := false) (hasXorEax := false) (movOff := 1) (callOff := 6)
    hprog hcode hcc hlm htls hdef habort hpre hpost (by decide) (by decide) (by intro h; cases h)
    rfl (by decide) (by decide) (by intro h; cases h) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ## 2. `basic_string<char>::~basic_string()` (`D2Ev` / `D1Ev`) -/

/-- Parametric deallocation contract for `_ZdlPvm(ptr, cap)` (`operator delete(void*, size_t)`). -/
@[expose] def cxxDeleteBlockSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (ptr : BitVec 64) (cap : Nat)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap)] ∧ ptr ≠ 0#64⌝ ∗
        X86.ptsToUninit ptr cap ∗ block ptr cap ∗ heapPre
      post := fun _ _ => heapPost }

/-- SysV x86-64 contract for `std::__1::basic_string<char>::~basic_string()` (`D2Ev` / `D1Ev`):
    reclaims `ptsToUninit strPtr 24` and frees the heap buffer in Long mode. -/
@[expose] def libcxxStringDtorSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64) (bs : List (BitVec 8))
    (freeStack : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := freeStack
  spec :=
    { cc := ccSysv6
      pre := fun args => ⌜args.take 1 = [.int .w64 strPtr]⌝ ∗ LibcxxStringAt block strPtr bs ∗ heapPre
      post := fun _ _ => X86.ptsToUninit strPtr 24 ∗ heapPost }

theorem libcxx_string_dtor_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64) (bs : List (BitVec 8))
    (freeStack : Nat) (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl)
    (hheap : heapPre ⊢ heapPost)
    (hdel : ∀ ptr cap, FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx
      (cxxDeleteBlockSpec heapPre heapPost block ptr cap freeStack)) :
    FnSpecAt cfg (pl.atomAddr string_std_1_basic_string_basic_stringAtom.id) ctx
      (libcxxStringDtorSpec heapPre heapPost block strPtr bs freeStack) := by
  intro rb retAddr cap hsp hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr string_std_1_basic_string_basic_stringAtom.id
  have hdup : ctx ⊢ (CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).take 1 = [.int .w64 (rb.readReg64 .rdi)] := rfl
  dsimp only [libcxxStringDtorSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜[Val.int .w64 (rb.readReg64 .rdi)] = [Val.int .w64 strPtr]⌝ ∗ _) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = strPtr := by injection harg with h _; injection h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0xf6#8, 0x07#8, 0x01#8] := by
    simpa [base, BitVec.add_zero] using codeAt_atom_noReloc_eq (off := 0) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc3 := codeAt_atom_rfl (off := 3) (len := 2) hreal (by decide) (by decide)
  have hc5 := codeAt_atom_rfl (off := 5) (len := 1) hreal (by decide) (by decide)
  have hc6 := codeAt_atom_rfl (off := 6) (len := 3) hreal (by decide) (by decide)
  have hc9 := codeAt_atom_rfl (off := 9) (len := 4) hreal (by decide) (by decide)
  have hcd := codeAt_atom_rfl (off := 13) (len := 4) hreal (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ LibcxxStringAt block strPtr bs ∗ _) ?_
  dsimp only [LibcxxStringAt]
  rw [X86.sepOr_sepConj_left]
  refine X86.Reaches.or_left ?_ ?_
  · -- SSO case: testb $1, (%rdi) → ZF = 1, jne not taken, ret
    dsimp only [LibcxxStringSsoAt]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs.length ≤ 22⌝ ∗ _) (X86.reaches_pure_elim fun hle => ?_)
    have ht := step_test_mem8_imm (cfg := cfg) (pc := base) (disp := 0#64) (imm := 1#64)
      (bs := [0xf6#8, 0x07#8, 0x01#8]) (base := .rdi) (rb := rb) (q := .full)
      (b := BitVec.ofNat 8 (bs.length * 2)) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi, BitVec.add_zero] at ht
    refine step_bind hc0 ht (by sep_perm) ?_
    refine reaches_step_agree_mem_elim fun rb1 hag1 => ?_
    have ⟨hregs1, _, _, hdf1, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
    have hj := step_jcc_rel (cfg := cfg) (pc := base + 3#64) (disp := 1#64)
      (bs := [0x75#8, 0x01#8]) (cc := .ne) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    have hcond : evalCond .ne rb1.rflags = false := by
      rw [evalCond, hzf1]
      have h := evalCond_ne_logic8_imm1 (BitVec.ofNat 8 (bs.length * 2)) rb.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& 255#64) = 1#64 from rfl, h, sso_tag_byte_lsb]; decide
    rw [hcond] at hj; simp only [Bool.false_eq_true, ↓reduceIte] at hj
    refine step_bind hc3 hj (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x75#8, 0x01#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    have hupd : LibcxxStringSsoAt strPtr bs ⊢ |==> X86.ptsToUninit strPtr 24 := libcxxStringAt_sso_to_uninit24
    refine X86.reaches_bupd (X86.Entails.trans (by dsimp only [LibcxxStringSsoAt]; sep_perm :
        _ ⊢ LibcxxStringSsoAt strPtr bs ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ hupd) (X86.bupd_frame_r _ _))) ?_
    refine finish_ret_step (C := X86.codeAt base slice) (PostRes := X86.ptsToUninit strPtr 24 ∗ heapPost)
      (hext _) hc5 (readReg64_of_agree hregs1 .rsp)
      (sysvPreserved_ret (by rw [hdf1, computeLogicFlags_df])
        (readReg64_of_agree hregs1 .rbx) (readReg64_of_agree hregs1 .rbp)
        (readReg64_of_agree hregs1 .r12) (readReg64_of_agree hregs1 .r13)
        (readReg64_of_agree hregs1 .r14) (readReg64_of_agree hregs1 .r15))
      ?_ X86.Entails.rfl
    exact X86.Entails.trans
      (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.ptsToUninit strPtr 24) ∗ heapPre) ∗ _)
      (X86.Entails.trans (X86.sepConj_elim_left _ _)
        (X86.Entails.trans (X86.sepConj_mono_right _ hheap) (by sep_perm)))
  · -- Long case: testb $1, (%rdi) → ZF = 0, jne to 0x06, load cap & ptr, and $-2, tail-jmp _ZdlPvm
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun lcap => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun dptr => ?_
    dsimp only [LibcxxStringLongAt]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜lcap % 2 = 0 ∧ 24 ≤ lcap ∧ bs.length < lcap ∧ dptr ≠ 0#64 ∧
        dptr.toNat + lcap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
      (X86.reaches_pure_elim fun ⟨heven, hge24, hlt, hdne, hva⟩ => ?_)
    -- Split byte 0 of word 0 for testb, then recombine for movq (%rdi), %rsi
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗ _) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 strPtr .full _))) ?_
    have ht := step_test_mem8_imm (cfg := cfg) (pc := base) (disp := 0#64) (imm := 1#64)
      (bs := [0xf6#8, 0x07#8, 0x01#8]) (base := .rdi) (rb := rb) (q := .full)
      (b := (BitVec.ofNat 64 lcap ||| 1#64).truncate 8) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi, BitVec.add_zero] at ht
    refine step_bind hc0 ht (by sep_perm) ?_
    refine reaches_step_agree_mem_elim fun rb1 hag1 => ?_
    have ⟨hregs1, _, _, hdf1, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
    have hj := step_jcc_rel (cfg := cfg) (pc := base + 3#64) (disp := 1#64)
      (bs := [0x75#8, 0x01#8]) (cc := .ne) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    have hcond : evalCond .ne rb1.rflags = true := by
      rw [evalCond, hzf1]
      have h := evalCond_ne_logic8_imm1 ((BitVec.ofNat 64 lcap ||| 1#64).truncate 8) rb.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& 255#64) = 1#64 from rfl, h, long_capWord_byte0_lsb]; decide
    rw [hcond] at hj; simp only [↓reduceIte] at hj
    refine step_bind hc3 hj (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x75#8, 0x01#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
    -- Recombine ptsToU64 strPtr
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU8 strPtr .full ((BitVec.ofNat 64 lcap ||| 1#64).truncate 8) ∗
          X86.ptsTo (strPtr + 1#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 lcap ||| 1#64)).tail) ∗ _)
        (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64)).symm))) ?_
    -- 0x06: mov (%rdi), %rsi
    have hm1 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 6#64) (disp := 0#64)
      (v := BitVec.ofNat 64 lcap ||| 1#64) (bs := [0x48#8, 0x8b#8, 0x37#8]) (dst := .rsi) (base := .rdi)
      (rb := rb1) (q := .full) (hext _) (by decide) (by decide) (by decide)
    have hrdi1 : rb1.readReg64 .rdi = strPtr := by rw [readReg64_of_agree hregs1]; exact hrdi
    rw [hrdi1, BitVec.add_zero] at hm1
    refine step_bind hc6 hm1 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x37#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rb2 := rb1.writeReg64 .rsi (BitVec.ofNat 64 lcap ||| 1#64)
    -- 0x09: mov 0x10(%rdi), %rdi
    have hm2 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 9#64) (disp := 16#64)
      (v := dptr) (bs := [0x48#8, 0x8b#8, 0x7f#8, 0x10#8]) (dst := .rdi) (base := .rdi)
      (rb := rb2) (q := .full) (hext _) (by decide) (by decide) (by decide)
    have hrdi2 : rb2.readReg64 .rdi = strPtr := by rw [readReg64_writeReg64_ne _ (by decide), hrdi1]
    rw [hrdi2] at hm2
    refine step_bind hc9 hm2 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x7f#8, 0x10#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rdi dptr
    -- 0x0d: and $-2, %rsi
    have hand := step_and_reg64_imm (cfg := cfg) (pc := base + 13#64) (imm := 0xfffffffffffffffe#64)
      (bs := [0x48#8, 0x83#8, 0xe6#8, 0xfe#8]) (dst := .rsi) (rb := rb3)
      (vd := BitVec.ofNat 64 lcap ||| 1#64) (hext _) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide)]; exact readReg64_writeReg64_eq _ _ _)
    refine step_bind hcd hand (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x83#8, 0xe6#8, 0xfe#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_elim fun rb4 hag4 => ?_
    have ⟨hregs4, _, _, hdf4, _, _, _, _⟩ := agreeExcept_af_all hag4
    have hsp4 : rb4.readReg64 .rsp = rb.readReg64 .rsp := by
      rw [readReg64_of_agree hregs4]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs1]
    have hdf4' : rb4.rflags.df = false := by
      rw [hdf4, computeLogicFlags_df]; dsimp only [rb3, rb2]
      rw [rflags_writeReg64, rflags_writeReg64, hdf1, computeLogicFlags_df]; exact hdf
    have hrdi4 : rb4.readReg64 .rdi = dptr := by
      rw [readReg64_of_agree hregs4]
      rw [readReg64_writeReg64_ne _ (by decide)]; exact readReg64_writeReg64_eq _ _ _
    have hrsi4 : rb4.readReg64 .rsi = BitVec.ofNat 64 lcap := by
      rw [readReg64_of_agree hregs4]; rw [readReg64_writeReg64_eq]
      exact long_capWord_mask heven
    -- Reclaim Long string parts via bupd
    have hupd : LibcxxStringLongAt block strPtr bs lcap dptr ⊢
        |==> (X86.ptsToUninit strPtr 24 ∗ X86.ptsToUninit dptr lcap ∗ block dptr lcap) :=
      X86.Entails.trans libcxxStringAt_long_to_free_parts
        (X86.bupd_mono (X86.sepConj_elim_right _ _))
    refine X86.reaches_bupd (X86.Entails.trans (by
        dsimp only [LibcxxStringLongAt]
        exact X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗
            X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            X86.ptsToU64 (strPtr + 16#64) .full dptr ∗
            X86.ptsTo dptr .full (bs ++ [0#8]) ∗
            X86.ptsToUninit (dptr + BitVec.ofNat 64 (bs.length + 1)) (lcap - (bs.length + 1)) ∗
            block dptr lcap) ∗ _)
          (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨heven, hge24, hlt, hdne, hva⟩ X86.Entails.rfl)))
      (X86.Entails.trans (X86.sepConj_mono_left _ hupd) (X86.bupd_frame_r _ _))) ?_
    -- 0x11: tail-jmp _ZdlPvm
    have hpres : ∀ rb', SysvPreserved sysv6Cc rb4 rb' → SysvPreserved sysv6Cc rb rb' := fun rb' hp =>
      ⟨by rw [hp.1, hsp4], hp.2.1.trans (by rw [hdf4', hdf]), fun loc hloc => by
        have hv := hp.2.2 loc hloc
        simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [x86LocEnv] at hv ⊢
           rw [readReg64_of_agree hregs4, readReg64_writeReg64_ne _ (by decide),
             readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
             readReg64_of_agree hregs1] at hv
           exact hv)⟩
    refine X86.Reaches.mono_pre ?_
      (tail_jmp_rel32_any (atom := string_std_1_basic_string_basic_stringAtom) (off := 17)
        (sym := "_ZdlPvm") (weak := false)
        (calleeSpec := cxxDeleteBlockSpec heapPre heapPost block dptr lcap freeStack)
        (rb := rb4) (rbOrig := rb) (retAddr := retAddr) (cap := cap)
        (F := X86.ptsToUninit strPtr 24)
        hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        rfl rfl rfl (by rw [hsp4]; exact hsp) hdf4' hcap (hdel dptr lcap) hsp4 hpres
        fun pc' rb' => X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc
          (X86.Entails.trans (by dsimp only [cxxDeleteBlockSpec]; sep_perm) (X86.sepExists_intro _ rb')))
    dsimp only [cxxDeleteBlockSpec]
    have hargs4 : (readCallConvArgs sysv6Cc rb4).take 2 =
        [.int .w64 dptr, .int .w64 (BitVec.ofNat 64 lcap)] := by
      change [Val.int .w64 (rb4.readReg64 .rdi), Val.int .w64 (rb4.readReg64 .rsi)] = _
      rw [hrdi4, hrsi4]
    rw [hargs4]
    exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨rfl, hdne⟩ X86.Entails.rfl)))))))

/-! ## 3. `basic_string<char>::operator=(char)` -/

/-- SysV x86-64 contract for `std::__1::basic_string<char>::operator=(char)` (`stackNeed = 0`). -/
@[expose] def libcxxStringAssignCharSpec (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (ch : BitVec 8) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 1 = [.int .w64 strPtr] ∧ (∃ v : BitVec 64, args[1]? = some (.int .w64 v) ∧ v.truncate 8 = ch)⌝ ∗
        LibcxxStringAt block strPtr bs
      post := fun _ rets =>
        ⌜rets = [.int .w64 strPtr]⌝ ∗ LibcxxStringAt block strPtr [ch] }

theorem libcxx_string_assign_char_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (ch : BitVec 8)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_operatorAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_operatorAtom.id) ctx
      (libcxxStringAssignCharSpec block strPtr bs ch) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr std_1_basic_string_operatorAtom.id
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs1 : (readCallConvArgs sysv6Cc rb).take 1 = [.int .w64 (rb.readReg64 .rdi)] := rfl
  have harg2 : (readCallConvArgs sysv6Cc rb)[1]? = some (.int .w64 (rb.readReg64 .rsi)) := rfl
  dsimp only [libcxxStringAssignCharSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs1, harg2]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜[Val.int .w64 (rb.readReg64 .rdi)] = [Val.int .w64 strPtr] ∧
        ∃ v, some (Val.int .w64 (rb.readReg64 .rsi)) = some (Val.int .w64 v) ∧ v.truncate 8 = ch⌝ ∗ _) ?_
  refine X86.reaches_pure_elim fun ⟨harg, v, hv, hch⟩ => ?_
  have hrdi : rb.readReg64 .rdi = strPtr := by injection harg with h _; injection h
  have hrsil : rb.readReg8 .sil = ch := readReg8_of_val_eq hv hch rfl
  -- 0x00: mov %rdi, %rax
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xf8#8] := by
    simpa [base, BitVec.add_zero] using codeAt_atom_noReloc_eq (off := 0) (len := 3) hreal (by decide) (by decide) (by decide)
  refine step_bind hc0 (step_mov_reg64_reg64 (cfg := cfg) (pc := base) (bs := [0x48#8, 0x89#8, 0xf8#8])
    (dst := .rax) (src := .rdi) (rb := rb) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax strPtr
  have hrb1Eq : rb.writeReg64 .rax (rb.readReg64 .rdi) = rb1 := by rw [hrdi]
  rw [hrb1Eq, show BitVec.ofNat 64 ([0x48#8, 0x89#8, 0xf8#8] : List (BitVec 8)).length = 3#64 from rfl]
  -- Helper for tail 0x1d..0x24: movb %sil, (%rcx); movb $0, 1(%rcx); ret
  have hTail : ∀ (rbT : X86Regs) (dst : BitVec 64) (PostF : X86.SepProp),
      rbT.readReg64 .rax = strPtr → rbT.readReg64 .rcx = dst → rbT.readReg8 .sil = ch →
      rbT.readReg64 .rsp = rb.readReg64 .rsp → rbT.rflags.df = rb.rflags.df →
      rbT.readReg64 .rbx = rb.readReg64 .rbx → rbT.readReg64 .rbp = rb.readReg64 .rbp →
      rbT.readReg64 .r12 = rb.readReg64 .r12 → rbT.readReg64 .r13 = rb.readReg64 .r13 →
      rbT.readReg64 .r14 = rb.readReg64 .r14 → rbT.readReg64 .r15 = rb.readReg64 .r15 →
      (X86.ptsToU8 dst .full ch ∗ X86.ptsToU8 (dst + 1#64) .full 0#8 ∗ PostF ⊢ LibcxxStringAt block strPtr [ch]) →
      X86.Reaches cfg (base + 29#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbT ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.ptsToUninit dst 2 ∗ PostF)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 strPtr]⌝ ∗ LibcxxStringAt block strPtr [ch]) := by
    intro rbT dst PostF hraxT hrcxT hsilT hspT hdfT hrbxT hrbpT hr12T hr13T hr14T hr15T hPack
    have hc1d := codeAt_atom_rfl (off := 29) (len := 3) hreal (by decide) (by decide)
    have hc20 := codeAt_atom_rfl (off := 32) (len := 4) hreal (by decide) (by decide)
    have hc24 := codeAt_atom_rfl (off := 36) (len := 1) hreal (by decide) (by decide)
    have hsp2 : X86.ptsToUninit dst 2 = (X86.ptsToUninit dst 1 ∗ X86.ptsToUninit (dst + 1#64) 1) := by
      simpa using X86.ptsToUninit_add (addr := dst) (m := 1) (n := 1) (by decide)
    rw [hsp2]
    have hs1 := step_mov_mem8_uninit_r8 (cfg := cfg) (pc := base + 29#64) (disp := 0#64)
      (bs := [0x40#8, 0x88#8, 0x31#8]) (base := .rcx) (src := .sil) (rb := rbT) (vs := ch)
      (hext _) (by decide) (by decide) (by decide) hsilT
    rw [hrcxT, BitVec.add_zero] at hs1
    refine step_bind hc1d hs1 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x40#8, 0x88#8, 0x31#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    have hs2 := step_mov_mem8_uninit_imm (cfg := cfg) (pc := base + 32#64) (disp := 1#64) (imm := 0#64)
      (bs := [0xc6#8, 0x41#8, 0x01#8, 0x00#8]) (base := .rcx) (rb := rbT)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrcxT] at hs2
    refine step_bind hc20 hs2 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xc6#8, 0x41#8, 0x01#8, 0x00#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
    have hret : readCallConvRets sysv6Cc (rbT.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) = [.int .w64 strPtr] := by
      change [Val.int .w64 ((rbT.writeReg64 .rsp _).readReg64 .rax)] = _
      rw [readReg64_writeReg64_ne _ (by decide), hraxT]
    refine finish_ret_step (C := X86.codeAt base slice)
      (PostRes := X86.ptsToU8 dst .full ch ∗ X86.ptsToU8 (dst + 1#64) .full 0#8 ∗ PostF)
      (hext _) hc24 hspT
      (sysvPreserved_ret hdfT hrbxT hrbpT hr12T hr13T hr14T hr15T)
      (by exact X86.Entails.trans (by sep_perm : _ ⊢ (_ ∗ (X86.codeAt base slice ∗ X86.codeAt base slice))) (X86.sepConj_elim_left _ _))
      (X86.pure_sepConj_intro_left hret hPack)
  have hc3 := codeAt_atom_rfl (off := 3) (len := 3) hreal (by decide) (by decide)
  have hc6 := codeAt_atom_rfl (off := 6) (len := 2) hreal (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ LibcxxStringAt block strPtr bs ∗ _) ?_
  dsimp only [LibcxxStringAt]
  rw [X86.sepOr_sepConj_left]
  refine X86.Reaches.or_left ?_ ?_
  · -- SSO case: testb $1, (%rdi) → ZF = 1; lea 1(%rax), %rcx; movb $2, (%rax); jmp 0x1d
    dsimp only [LibcxxStringSsoAt]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs.length ≤ 22⌝ ∗ _) (X86.reaches_pure_elim fun hle => ?_)
    have hrdi1 : rb1.readReg64 .rdi = strPtr := by rw [readReg64_writeReg64_ne _ (by decide), hrdi]
    have ht := step_test_mem8_imm (cfg := cfg) (pc := base + 3#64) (disp := 0#64) (imm := 1#64)
      (bs := [0xf6#8, 0x07#8, 0x01#8]) (base := .rdi) (rb := rb1) (q := .full)
      (b := BitVec.ofNat 8 (bs.length * 2)) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi1, BitVec.add_zero] at ht
    refine step_bind hc3 ht (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xf6#8, 0x07#8, 0x01#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_mem_elim fun rb2 hag2 => ?_
    have ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hj := step_jcc_rel (cfg := cfg) (pc := base + 6#64) (disp := 9#64)
      (bs := [0x75#8, 0x09#8]) (cc := .ne) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    have hcond : evalCond .ne rb2.rflags = false := by
      rw [evalCond, hzf2]
      have h := evalCond_ne_logic8_imm1 (BitVec.ofNat 8 (bs.length * 2)) rb1.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& 255#64) = 1#64 from rfl, h, sso_tag_byte_lsb]; decide
    rw [hcond] at hj; simp only [Bool.false_eq_true, ↓reduceIte] at hj
    refine step_bind hc6 hj (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x75#8, 0x09#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    have hc8 := codeAt_atom_rfl (off := 8) (len := 4) hreal (by decide) (by decide)
    have hcc := codeAt_atom_rfl (off := 12) (len := 3) hreal (by decide) (by decide)
    have hcf := codeAt_atom_rfl (off := 15) (len := 2) hreal (by decide) (by decide)
    have hrax2 : rb2.readReg64 .rax = strPtr := by
      rw [readReg64_of_agree hregs2]; exact readReg64_writeReg64_eq _ _ _
    have hlea := step_lea_baseDisp (cfg := cfg) (pc := base + 8#64) (disp := 1#64)
      (bs := [0x48#8, 0x8d#8, 0x48#8, 0x01#8]) (dst := .rcx) (base := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrax2] at hlea
    refine step_bind hc8 hlea (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x48#8, 0x01#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rcx (strPtr + 1#64)
    have hrax3 : rb3.readReg64 .rax = strPtr := by rw [readReg64_writeReg64_ne _ (by decide), hrax2]
    have hmb := step_mov_mem8_imm (cfg := cfg) (pc := base + 12#64) (disp := 0#64) (imm := 2#64)
      (bs := [0xc6#8, 0x00#8, 0x02#8]) (base := .rax) (rb := rb3) (bOld := BitVec.ofNat 8 (bs.length * 2))
      (hext _) (by decide) (by decide) (by decide)
    rw [hrax3, BitVec.add_zero] at hmb
    refine step_bind hcc hmb (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xc6#8, 0x00#8, 0x02#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    refine step_bind hcf (step_jmp_rel (cfg := cfg) (pc := base + 15#64) (disp := 12#64)
      (bs := [0xeb#8, 0x0c#8]) (rb := rb3) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xeb#8, 0x0c#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
    -- Convert old SSO body [1..24) to ptsToUninit (strPtr + 1) 2 ∗ ptsToUninit (strPtr + 3) 21 via bupd
    have hbody : (X86.ptsTo (strPtr + 1#64) .full bs ∗
        X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
        |==> (X86.ptsToUninit (strPtr + 1#64) 2 ∗ X86.ptsToUninit (strPtr + 3#64) 21) := by
      refine X86.Entails.trans
        (X86.sepConj_mono (X86.ptsTo_to_uninit (strPtr + 1#64) bs)
          (X86.sepConj_mono (X86.ptsTo_to_uninit (strPtr + BitVec.ofNat 64 (bs.length + 1)) [0#8]) X86.Entails.rfl))
        (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_frame_r _ _))
          (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)))
      have ha1 : strPtr + 1#64 + BitVec.ofNat 64 bs.length = strPtr + BitVec.ofNat 64 (bs.length + 1) := by
        rw [bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      have ha2 : strPtr + BitVec.ofNat 64 (bs.length + 1) + 1#64 = strPtr + BitVec.ofNat 64 (bs.length + 2) := by
        rw [bv64_add_ofNat]
      simp only [List.length_cons, List.length_nil]
      rw [← ha2, ← X86.ptsToUninit_add (by omega), ← ha1, ← X86.ptsToUninit_add (by omega)]
      have h23 : bs.length + (1 + (22 - bs.length)) = 2 + 21 := by omega
      rw [h23, X86.ptsToUninit_add (by decide), bv64_add_ofNat]; exact X86.Entails.rfl
    refine X86.reaches_bupd (X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.sepConj_mono_left _ hbody) (X86.bupd_frame_r _ _))) ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (hTail rb3 (strPtr + 1#64) (X86.ptsToU8 strPtr .full 2#8 ∗ X86.ptsToUninit (strPtr + 3#64) 21)
        hrax3 (readReg64_writeReg64_eq _ _ _)
        (by rw [readReg8_writeReg64_ne _ _ (by decide)]; rw [readReg8_of_agree hregs2]; rw [readReg8_writeReg64_ne _ _ (by decide), hrsil])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by dsimp only [rb3]; rw [rflags_writeReg64, hdf2, computeLogicFlags_df]; rfl)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        ?_)
    refine X86.Entails.trans ?_ (libcxxStringAt_of_sso block strPtr [ch])
    dsimp only [LibcxxStringSsoAt, X86.ptsToU8]
    rw [bv64_add_ofNat]
    exact X86.pure_sepConj_intro_left (by simp) (by sep_perm)
  · -- Long case: testb $1, (%rdi) → ZF = 0; jne to 0x11; mov 0x10(%rax), %rcx; movq $1, 8(%rax); fall into 0x1d
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun lcap => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun dptr => ?_
    dsimp only [LibcxxStringLongAt]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜lcap % 2 = 0 ∧ 24 ≤ lcap ∧ bs.length < lcap ∧ dptr ≠ 0#64 ∧
        dptr.toNat + lcap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
      (X86.reaches_pure_elim fun ⟨heven, hge24, hlt, hdne, hva⟩ => ?_)
    have hrdi1 : rb1.readReg64 .rdi = strPtr := by rw [readReg64_writeReg64_ne _ (by decide), hrdi]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗ _) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 strPtr .full _))) ?_
    have ht := step_test_mem8_imm (cfg := cfg) (pc := base + 3#64) (disp := 0#64) (imm := 1#64)
      (bs := [0xf6#8, 0x07#8, 0x01#8]) (base := .rdi) (rb := rb1) (q := .full)
      (b := (BitVec.ofNat 64 lcap ||| 1#64).truncate 8) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi1, BitVec.add_zero] at ht
    refine step_bind hc3 ht (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xf6#8, 0x07#8, 0x01#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_mem_elim fun rb2 hag2 => ?_
    have ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hj := step_jcc_rel (cfg := cfg) (pc := base + 6#64) (disp := 9#64)
      (bs := [0x75#8, 0x09#8]) (cc := .ne) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    have hcond : evalCond .ne rb2.rflags = true := by
      rw [evalCond, hzf2]
      have h := evalCond_ne_logic8_imm1 ((BitVec.ofNat 64 lcap ||| 1#64).truncate 8) rb1.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& 255#64) = 1#64 from rfl, h, long_capWord_byte0_lsb]; decide
    rw [hcond] at hj; simp only [↓reduceIte] at hj
    refine step_bind hc6 hj (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x75#8, 0x09#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU8 strPtr .full ((BitVec.ofNat 64 lcap ||| 1#64).truncate 8) ∗
          X86.ptsTo (strPtr + 1#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 lcap ||| 1#64)).tail) ∗ _)
        (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64)).symm))) ?_
    have hc11 := codeAt_atom_rfl (off := 17) (len := 4) hreal (by decide) (by decide)
    have hc15 := codeAt_atom_rfl (off := 21) (len := 8) hreal (by decide) (by decide)
    have hrax2 : rb2.readReg64 .rax = strPtr := by
      rw [readReg64_of_agree hregs2]; exact readReg64_writeReg64_eq _ _ _
    have hm1 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 17#64) (disp := 16#64) (v := dptr)
      (bs := [0x48#8, 0x8b#8, 0x48#8, 0x10#8]) (dst := .rcx) (base := .rax) (rb := rb2) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrax2] at hm1
    refine step_bind hc11 hm1 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x48#8, 0x10#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rcx dptr
    have hrax3 : rb3.readReg64 .rax = strPtr := by rw [readReg64_writeReg64_ne _ (by decide), hrax2]
    have hm2 := step_mov_mem64_imm (cfg := cfg) (pc := base + 21#64) (disp := 8#64)
      (vOld := BitVec.ofNat 64 bs.length) (imm := 1#64)
      (bs := [0x48#8, 0xc7#8, 0x40#8, 0x08#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8])
      (base := .rax) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [hrax3] at hm2
    refine step_bind hc15 hm2 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0xc7#8, 0x40#8, 0x08#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 8#64 from rfl, bv64_add_ofNat]
    -- Convert old Long buffer into ptsToUninit dptr 2 ∗ ptsToUninit (dptr + 2) (lcap - 2) via bupd
    have hbuf : (X86.ptsTo dptr .full bs ∗ X86.ptsToU8 (dptr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
        X86.ptsToUninit (dptr + BitVec.ofNat 64 (bs.length + 1)) (lcap - bs.length - 1)) ⊢
        |==> (X86.ptsToUninit dptr 2 ∗ X86.ptsToUninit (dptr + 2#64) (lcap - 2)) := by
      have hlim : lcap < 2 ^ 64 := by have : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega
      refine X86.Entails.trans
        (X86.sepConj_mono (X86.ptsTo_to_uninit dptr bs)
          (X86.sepConj_mono (X86.ptsTo_to_uninit (dptr + BitVec.ofNat 64 bs.length) [0#8]) X86.Entails.rfl))
        (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_frame_r _ _))
          (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)))
      have ha2 : dptr + BitVec.ofNat 64 bs.length + 1#64 = dptr + BitVec.ofNat 64 (bs.length + 1) := by
        rw [bv64_add_ofNat]
      simp only [List.length_cons, List.length_nil]
      rw [← ha2, ← X86.ptsToUninit_add (by omega), ← X86.ptsToUninit_add (by omega)]
      have hlc : bs.length + (1 + (lcap - bs.length - 1)) = 2 + (lcap - 2) := by omega
      rw [hlc, X86.ptsToUninit_add (by omega)]; exact X86.Entails.rfl
    have hsplitNul : X86.ptsTo dptr .full (bs ++ [0#8]) =
        (X86.ptsTo dptr .full bs ∗ X86.ptsToU8 (dptr + BitVec.ofNat 64 bs.length) .full 0#8) :=
      X86.ptsTo_append (by simp only [List.length_cons, List.length_nil]; have : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega)
    refine X86.reaches_bupd (X86.Entails.trans (by rw [hsplitNul]; sep_perm :
        _ ⊢ (X86.ptsTo dptr .full bs ∗ X86.ptsToU8 (dptr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
          X86.ptsToUninit (dptr + BitVec.ofNat 64 (bs.length + 1)) (lcap - bs.length - 1)) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ hbuf) (X86.bupd_frame_r _ _))) ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (hTail rb3 dptr (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗
          X86.ptsToU64 (strPtr + 8#64) .full 1#64 ∗ X86.ptsToU64 (strPtr + 16#64) .full dptr ∗
          X86.ptsToUninit (dptr + 2#64) (lcap - 2) ∗ block dptr lcap)
        hrax3 (readReg64_writeReg64_eq _ _ _)
        (by rw [readReg8_writeReg64_ne _ _ (by decide)]; rw [readReg8_of_agree hregs2]; rw [readReg8_writeReg64_ne _ _ (by decide), hrsil])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by dsimp only [rb3]; rw [rflags_writeReg64, hdf2, computeLogicFlags_df]; rfl)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide)])
        ?_)
    refine X86.Entails.trans ?_ (libcxxStringAt_of_long block strPtr [ch] lcap dptr)
    dsimp only [LibcxxStringLongAt, X86.ptsToU8]
    rw [X86.ptsTo_append (by simp)]
    simp only [List.length_cons, List.length_nil]
    exact X86.pure_sepConj_intro_left ⟨heven, hge24, by omega, hdne, hva⟩ (by sep_perm)

/-! ## 4. `basic_string<char>::at(size_t)` (Mutable & `const` Overloads) -/

/-- SysV x86-64 in-bounds contract for `basic_string<char>::at(size_t pos)` (`stackNeed = 0`). -/
@[expose] def libcxxStringAtSpec (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr pos : BitVec 64) (bs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 strPtr, .int .w64 pos] ∧ pos.toNat < bs.length⌝ ∗
        LibcxxStringAt block strPtr bs
      post := fun _ rets =>
        (⌜rets = [.int .w64 (strPtr + 1#64 + pos)]⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
        (∃ₛ lcap : Nat, ∃ₛ dptr : BitVec 64,
          ⌜rets = [.int .w64 (dptr + pos)]⌝ ∗ LibcxxStringLongAt block strPtr bs lcap dptr) }

private theorem libcxx_string_at_common {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr pos : BitVec 64) (bs : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hNo : sliceHasNoReloc atom.relocs 0 43 = true)
    (hPrefix : atom.bytes.take 43 =
      [0x0f#8, 0xb6#8, 0x07#8, 0xa8#8, 0x01#8, 0x74#8, 0x06#8, 0x48#8, 0x8b#8, 0x4f#8, 0x08#8,
       0xeb#8, 0x04#8, 0x89#8, 0xc1#8, 0xd1#8, 0xe9#8, 0x48#8, 0x39#8, 0xce#8, 0x73#8, 0x15#8,
       0xa8#8, 0x01#8, 0x74#8, 0x06#8, 0x48#8, 0x8b#8, 0x7f#8, 0x10#8, 0xeb#8, 0x04#8, 0x48#8,
       0x83#8, 0xc7#8, 0x01#8, 0x48#8, 0x01#8, 0xf7#8, 0x48#8, 0x89#8, 0xf8#8, 0xc3#8])
    (hLen : 43 ≤ atom.bytes.length) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (libcxxStringAtSpec block strPtr pos bs) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr atom.id
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).take 2 =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi)] := rfl
  dsimp only [libcxxStringAtSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜[Val.int .w64 (rb.readReg64 .rdi), Val.int .w64 (rb.readReg64 .rsi)] =
        [Val.int .w64 strPtr, Val.int .w64 pos] ∧ pos.toNat < bs.length⌝ ∗ _) ?_
  refine X86.reaches_pure_elim fun ⟨harg, hpos⟩ => ?_
  have hrdi : rb.readReg64 .rdi = strPtr := by injection harg with h _; injection h
  have hrsi : rb.readReg64 .rsi = pos := by injection harg with _ h; injection h with h _; injection h
  have hSub : ∀ off len (sub : List (BitVec 8)), off + len ≤ 43 →
      ((atom.bytes.take 43).drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := fun off len sub hle hsub => by
    have hnoSub : sliceHasNoReloc atom.relocs off len = true :=
      sliceHasNoReloc_sub hNo (Nat.zero_le off) (by omega)
    have htake : (atom.bytes.drop off).take len = sub := by
      rw [← hsub, List.take_drop, List.take_drop, List.take_take, Nat.min_eq_left hle]
    exact codeAt_atom_noReloc_eq (off := off) (len := len) hreal hnoSub (by omega) htake
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x0f#8, 0xb6#8, 0x07#8] := by
    simpa [base, BitVec.add_zero] using hSub 0 3 _ (by decide) (by rw [hPrefix]; decide)
  have hc3 := hSub 3 2 [0xa8#8, 0x01#8] (by decide) (by rw [hPrefix]; decide)
  have hc5 := hSub 5 2 [0x74#8, 0x06#8] (by decide) (by rw [hPrefix]; decide)
  have hc7 := hSub 7 4 [0x48#8, 0x8b#8, 0x4f#8, 0x08#8] (by decide) (by rw [hPrefix]; decide)
  have hcb := hSub 11 2 [0xeb#8, 0x04#8] (by decide) (by rw [hPrefix]; decide)
  have hcd := hSub 13 2 [0x89#8, 0xc1#8] (by decide) (by rw [hPrefix]; decide)
  have hcf := hSub 15 2 [0xd1#8, 0xe9#8] (by decide) (by rw [hPrefix]; decide)
  have hc11 := hSub 17 3 [0x48#8, 0x39#8, 0xce#8] (by decide) (by rw [hPrefix]; decide)
  have hc14 := hSub 20 2 [0x73#8, 0x15#8] (by decide) (by rw [hPrefix]; decide)
  have hc16 := hSub 22 2 [0xa8#8, 0x01#8] (by decide) (by rw [hPrefix]; decide)
  have hc18 := hSub 24 2 [0x74#8, 0x06#8] (by decide) (by rw [hPrefix]; decide)
  have hc1a := hSub 26 4 [0x48#8, 0x8b#8, 0x7f#8, 0x10#8] (by decide) (by rw [hPrefix]; decide)
  have hc1e := hSub 30 2 [0xeb#8, 0x04#8] (by decide) (by rw [hPrefix]; decide)
  have hc20 := hSub 32 4 [0x48#8, 0x83#8, 0xc7#8, 0x01#8] (by decide) (by rw [hPrefix]; decide)
  have hc24 := hSub 36 3 [0x48#8, 0x01#8, 0xf7#8] (by decide) (by rw [hPrefix]; decide)
  have hc27 := hSub 39 3 [0x48#8, 0x89#8, 0xf8#8] (by decide) (by rw [hPrefix]; decide)
  have hc2a := hSub 42 1 [0xc3#8] (by decide) (by rw [hPrefix]; decide)
  -- Shared epilogue from 0x24: add %rsi, %rdi; mov %rdi, %rax; ret
  have hEnd : ∀ (rbE : X86Regs) (dataPtr : BitVec 64) (Post : X86.SepProp),
      rbE.readReg64 .rdi = dataPtr → rbE.readReg64 .rsi = pos →
      rbE.readReg64 .rsp = rb.readReg64 .rsp → rbE.rflags.df = rb.rflags.df →
      rbE.readReg64 .rbx = rb.readReg64 .rbx → rbE.readReg64 .rbp = rb.readReg64 .rbp →
      rbE.readReg64 .r12 = rb.readReg64 .r12 → rbE.readReg64 .r13 = rb.readReg64 .r13 →
      rbE.readReg64 .r14 = rb.readReg64 .r14 → rbE.readReg64 .r15 = rb.readReg64 .r15 →
      (⌜[Val.int .w64 (dataPtr + pos)] = [.int .w64 (dataPtr + pos)]⌝ ∗ Post ⊢
        (⌜[Val.int .w64 (dataPtr + pos)] = [.int .w64 (strPtr + 1#64 + pos)]⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
        (∃ₛ lcap : Nat, ∃ₛ dptr : BitVec 64,
          ⌜[Val.int .w64 (dataPtr + pos)] = [.int .w64 (dptr + pos)]⌝ ∗ LibcxxStringLongAt block strPtr bs lcap dptr)) →
      X86.Reaches cfg (base + 36#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbE ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ Post)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ((⌜readCallConvRets sysv6Cc rb' = [.int .w64 (strPtr + 1#64 + pos)]⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
           (∃ₛ lcap : Nat, ∃ₛ dptr : BitVec 64,
             ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (dptr + pos)]⌝ ∗ LibcxxStringLongAt block strPtr bs lcap dptr))) := by
    intro rbE dataPtr Post hrdiE hrsiE hspE hdfE hrbxE hrbpE hr12E hr13E hr14E hr15E hOr
    refine step_bind hc24 (step_add_reg64_reg64 (cfg := cfg) (pc := base + 36#64)
      (bs := [0x48#8, 0x01#8, 0xf7#8]) (dst := .rdi) (src := .rsi) (rb := rbE)
      (vd := dataPtr) (vs := pos) (hext _) (by decide) (by decide) (by decide) hrdiE hrsiE) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x01#8, 0xf7#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rbF := { rbE.writeReg64 .rdi (dataPtr + pos) with rflags := (computeAdd .Q64 dataPtr pos false rbE.rflags.df).2 }
    refine step_bind hc27 (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 39#64)
      (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rbF)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x89#8, 0xf8#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rbG := rbF.writeReg64 .rax (rbF.readReg64 .rdi)
    have hraxG : rbG.readReg64 .rax = dataPtr + pos := by
      rw [readReg64_writeReg64_eq]; dsimp only [rbF]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]
    have hretsG : readCallConvRets sysv6Cc (rbG.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) = [.int .w64 (dataPtr + pos)] := by
      change [Val.int .w64 ((rbG.writeReg64 .rsp _).readReg64 .rax)] = _
      rw [readReg64_writeReg64_ne _ (by decide), hraxG]
    have hregG : ∀ r : Reg64, r ≠ .rax → r ≠ .rdi → rbG.readReg64 r = rbE.readReg64 r := fun r hra hri => by
      dsimp only [rbG, rbF]; rw [readReg64_writeReg64_ne _ hra.symm, readReg64_mk_flags, readReg64_writeReg64_ne _ hri.symm]
    refine finish_ret_step (C := X86.codeAt base slice) (PostRes := Post) (hext _) hc2a
      (by rw [hregG .rsp (by decide) (by decide), hspE])
      (sysvPreserved_ret
        (by dsimp only [rbG, rbF]; rw [rflags_writeReg64, computeAdd_df, hdfE])
        (by rw [hregG .rbx (by decide) (by decide), hrbxE])
        (by rw [hregG .rbp (by decide) (by decide), hrbpE])
        (by rw [hregG .r12 (by decide) (by decide), hr12E])
        (by rw [hregG .r13 (by decide) (by decide), hr13E])
        (by rw [hregG .r14 (by decide) (by decide), hr14E])
        (by rw [hregG .r15 (by decide) (by decide), hr15E]))
      (by exact X86.Entails.trans (by sep_perm : _ ⊢ (_ ∗ (X86.codeAt base slice ∗ X86.codeAt base slice))) (X86.sepConj_elim_left _ _))
      ?_
    rw [hretsG]
    exact X86.Entails.trans (X86.pure_sepConj_intro_left rfl X86.Entails.rfl) hOr
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ LibcxxStringAt block strPtr bs ∗ _) ?_
  dsimp only [LibcxxStringAt]
  rw [X86.sepOr_sepConj_left]
  refine X86.Reaches.or_left ?_ ?_
  · -- SSO case
    dsimp only [LibcxxStringSsoAt]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs.length ≤ 22⌝ ∗ _) (X86.reaches_pure_elim fun hle => ?_)
    have hm0 := step_movzx_reg32_mem8 (cfg := cfg) (pc := base) (disp := 0#64)
      (bs := [0x0f#8, 0xb6#8, 0x07#8]) (dst := .rax) (base := .rdi) (rb := rb) (q := .full)
      (b := BitVec.ofNat 8 (bs.length * 2)) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi, BitVec.add_zero] at hm0
    refine step_bind hc0 hm0 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x0f#8, 0xb6#8, 0x07#8] : List (BitVec 8)).length = 3#64 from rfl]
    let rb1 := rb.writeReg64 .rax ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64)
    have hal1 : rb1.readReg8 .al = BitVec.ofNat 8 (bs.length * 2) := by
      have h := readReg8_writeReg64_eq (r8 := .al) rb rfl ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64)
      exact h.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi])
    refine step_bind hc3 (step_test_reg8_imm (cfg := cfg) (pc := base + 3#64) (imm := 1#64)
      (bs := [0xa8#8, 0x01#8]) (a := .al) (rb := rb1) (va := BitVec.ofNat 8 (bs.length * 2))
      (hext _) (by decide) (by decide) (by decide) hal1) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xa8#8, 0x01#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_elim fun rb2 hag2 => ?_
    have ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hj5 := step_jcc_rel (cfg := cfg) (pc := base + 5#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    have hc5_t : evalCond .e rb2.rflags = true := by
      rw [evalCond, hzf2]
      have h := evalCond_e_logic8_imm1 (BitVec.ofNat 8 (bs.length * 2)) rb1.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& opSizeMask .B8) = 1#64 from rfl, h, sso_tag_byte_lsb]; decide
    rw [hc5_t] at hj5; simp only [↓reduceIte] at hj5
    refine step_bind hc5 hj5 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x74#8, 0x06#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
    have hrax2 : rb2.readReg64 .rax = (BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64 := by
      rw [readReg64_of_agree hregs2]; exact readReg64_writeReg64_eq _ _ _
    refine step_bind hcd (step_mov_reg32_reg32 (cfg := cfg) (pc := base + 13#64)
      (bs := [0x89#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x89#8, 0xc1#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rcx (((rb2.readReg64 .rax).truncate 32).zeroExtend 64)
    have hrcx3 : rb3.readReg64 .rcx = BitVec.ofNat 64 (bs.length * 2) := by
      rw [readReg64_writeReg64_eq, hrax2]
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 256)]
    refine step_bind hcf (step_shr_reg32_1 (cfg := cfg) (pc := base + 15#64)
      (bs := [0xd1#8, 0xe9#8]) (dst := .rcx) (rb := rb3) (vd := BitVec.ofNat 64 (bs.length * 2))
      (hext _) (by decide) (by decide) (by decide) hrcx3) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xd1#8, 0xe9#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_elim fun rb4 hag4 => ?_
    have ⟨hregs4, _, _, hdf4, _, _, _, _⟩ := agreeExcept_af_all hag4
    have hrcx4 : rb4.readReg64 .rcx = BitVec.ofNat 64 bs.length := by
      rw [readReg64_of_agree hregs4]; rw [readReg64_writeReg64_eq]
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 32)]; omega
    have hrsi4 : rb4.readReg64 .rsi = pos := by
      rw [readReg64_of_agree hregs4]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]
      rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide), hrsi]
    have hcmp11 := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 17#64)
      (bs := [0x48#8, 0x39#8, 0xce#8]) (a := .rsi) (b := .rcx) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrsi4, hrcx4] at hcmp11
    refine step_bind hc11 hcmp11 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x39#8, 0xce#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rb5 := { rb4 with rflags := (computeSub .Q64 pos (BitVec.ofNat 64 bs.length) false rb4.rflags.df).2 }
    have hj14 := step_jcc_rel (cfg := cfg) (pc := base + 20#64) (disp := 21#64)
      (bs := [0x73#8, 0x15#8]) (cc := .ae) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    have hc14_f : evalCond .ae rb5.rflags = false := by
      dsimp only [rb5]; rw [evalCond_ae_sub64]
      have hblt : (BitVec.ofNat 64 bs.length).toNat = bs.length := Nat.mod_eq_of_lt (by omega)
      rw [hblt]; exact decide_eq_false (by omega)
    rw [hc14_f] at hj14; simp only [Bool.false_eq_true, ↓reduceIte] at hj14
    refine step_bind hc14 hj14 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x73#8, 0x15#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    have hal5 : rb5.readReg8 .al = BitVec.ofNat 8 (bs.length * 2) := by
      dsimp only [rb5]; rw [readReg8_mk_flags]; rw [readReg8_of_agree hregs4]
      rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide)]
      rw [readReg8_of_agree hregs2]; exact hal1
    refine step_bind hc16 (step_test_reg8_imm (cfg := cfg) (pc := base + 22#64) (imm := 1#64)
      (bs := [0xa8#8, 0x01#8]) (a := .al) (rb := rb5) (va := BitVec.ofNat 8 (bs.length * 2))
      (hext _) (by decide) (by decide) (by decide) hal5) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xa8#8, 0x01#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_elim fun rb6 hag6 => ?_
    have ⟨hregs6, _, _, hdf6, hzf6, _, _, _⟩ := agreeExcept_af_all hag6
    have hj18 := step_jcc_rel (cfg := cfg) (pc := base + 24#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
    have hc18_t : evalCond .e rb6.rflags = true := by
      rw [evalCond, hzf6]
      have h := evalCond_e_logic8_imm1 (BitVec.ofNat 8 (bs.length * 2)) rb5.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& opSizeMask .B8) = 1#64 from rfl, h, sso_tag_byte_lsb]; decide
    rw [hc18_t] at hj18; simp only [↓reduceIte] at hj18
    refine step_bind hc18 hj18 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x74#8, 0x06#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
    have hreg6 : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → rb6.readReg64 r = rb.readReg64 r := fun r hra hrc => by
      rw [readReg64_of_agree hregs6]; dsimp only [rb5]; rw [readReg64_mk_flags, readReg64_of_agree hregs4]
      rw [readReg64_writeReg64_ne _ hrc.symm, readReg64_writeReg64_ne _ hrc.symm]
      rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ hra.symm]
    have hadd20 := step_add_reg64_imm (cfg := cfg) (pc := base + 32#64) (imm := 1#64)
      (bs := [0x48#8, 0x83#8, 0xc7#8, 0x01#8]) (r := .rdi) (rb := rb6)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at hadd20
    rw [hreg6 .rdi (by decide) (by decide), hrdi, add64_compute_val] at hadd20
    refine step_bind hc20 hadd20 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x83#8, 0xc7#8, 0x01#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
    let rb7 := { rb6.writeReg64 .rdi (strPtr + 1#64) with rflags := (computeAdd .Q64 strPtr 1#64 false rb6.rflags.df).2 }
    have hdf6' : rb6.rflags.df = rb.rflags.df := by
      rw [hdf6, computeLogicFlags_df]; dsimp only [rb5]; rw [computeSub_df, hdf4]; dsimp only; rw [rflags_writeReg64, hdf2, computeLogicFlags_df]; rfl
    refine X86.Reaches.mono_pre ?_
      (hEnd rb7 (strPtr + 1#64) (LibcxxStringSsoAt strPtr bs)
        (by dsimp only [rb7]; rw [readReg64_mk_flags, readReg64_writeReg64_eq])
        (by dsimp only [rb7]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg6 .rsi (by decide) (by decide), hrsi])
        (by dsimp only [rb7]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg6 .rsp (by decide) (by decide)])
        (by dsimp only [rb7]; rw [computeAdd_df, hdf6'])
        (by dsimp only [rb7]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg6 .rbx (by decide) (by decide)])
        (by dsimp only [rb7]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg6 .rbp (by decide) (by decide)])
        (by dsimp only [rb7]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg6 .r12 (by decide) (by decide)])
        (by dsimp only [rb7]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg6 .r13 (by decide) (by decide)])
        (by dsimp only [rb7]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg6 .r14 (by decide) (by decide)])
        (by dsimp only [rb7]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg6 .r15 (by decide) (by decide)])
        (X86.sepOr_intro_left _ _))
    dsimp only [LibcxxStringSsoAt]
    exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left hle (by sep_perm))))))
  · -- Long case
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun lcap => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun dptr => ?_
    dsimp only [LibcxxStringLongAt]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜lcap % 2 = 0 ∧ 24 ≤ lcap ∧ bs.length < lcap ∧ dptr ≠ 0#64 ∧
        dptr.toNat + lcap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
      (X86.reaches_pure_elim fun ⟨heven, hge24, hlt, hdne, hva⟩ => ?_)
    have hblt64 : bs.length < 2 ^ 64 := by have : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗ _) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 strPtr .full _))) ?_
    have hm0 := step_movzx_reg32_mem8 (cfg := cfg) (pc := base) (disp := 0#64)
      (bs := [0x0f#8, 0xb6#8, 0x07#8]) (dst := .rax) (base := .rdi) (rb := rb) (q := .full)
      (b := (BitVec.ofNat 64 lcap ||| 1#64).truncate 8) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi, BitVec.add_zero] at hm0
    refine step_bind hc0 hm0 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x0f#8, 0xb6#8, 0x07#8] : List (BitVec 8)).length = 3#64 from rfl]
    let b0 := (BitVec.ofNat 64 lcap ||| 1#64).truncate 8
    let rb1 := rb.writeReg64 .rax (b0.zeroExtend 64)
    have hal1 : rb1.readReg8 .al = b0 := by
      have h := readReg8_writeReg64_eq (r8 := .al) rb rfl (b0.zeroExtend 64)
      exact h.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi])
    refine step_bind hc3 (step_test_reg8_imm (cfg := cfg) (pc := base + 3#64) (imm := 1#64)
      (bs := [0xa8#8, 0x01#8]) (a := .al) (rb := rb1) (va := b0)
      (hext _) (by decide) (by decide) (by decide) hal1) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xa8#8, 0x01#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_elim fun rb2 hag2 => ?_
    have ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hj5 := step_jcc_rel (cfg := cfg) (pc := base + 5#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    have hc5_f : evalCond .e rb2.rflags = false := by
      rw [evalCond, hzf2]
      have h := evalCond_e_logic8_imm1 b0 rb1.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& opSizeMask .B8) = 1#64 from rfl, h, long_capWord_byte0_lsb]; decide
    rw [hc5_f] at hj5; simp only [Bool.false_eq_true, ↓reduceIte] at hj5
    refine step_bind hc5 hj5 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x74#8, 0x06#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    have hrdi2 : rb2.readReg64 .rdi = strPtr := by
      rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide), hrdi]
    have hm7 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 7#64) (disp := 8#64)
      (v := BitVec.ofNat 64 bs.length) (bs := [0x48#8, 0x8b#8, 0x4f#8, 0x08#8]) (dst := .rcx) (base := .rdi)
      (rb := rb2) (q := .full) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi2] at hm7
    refine step_bind hc7 hm7 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x4f#8, 0x08#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rcx (BitVec.ofNat 64 bs.length)
    refine step_bind hcb (step_jmp_rel (cfg := cfg) (pc := base + 11#64) (disp := 4#64)
      (bs := [0xeb#8, 0x04#8]) (rb := rb3) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xeb#8, 0x04#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
    have hrsi3 : rb3.readReg64 .rsi = pos := by
      rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs2]
      rw [readReg64_writeReg64_ne _ (by decide), hrsi]
    have hcmp11 := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 17#64)
      (bs := [0x48#8, 0x39#8, 0xce#8]) (a := .rsi) (b := .rcx) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrsi3, readReg64_writeReg64_eq] at hcmp11
    refine step_bind hc11 hcmp11 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x39#8, 0xce#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rb4 := { rb3 with rflags := (computeSub .Q64 pos (BitVec.ofNat 64 bs.length) false rb3.rflags.df).2 }
    have hj14 := step_jcc_rel (cfg := cfg) (pc := base + 20#64) (disp := 21#64)
      (bs := [0x73#8, 0x15#8]) (cc := .ae) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
    have hc14_f : evalCond .ae rb4.rflags = false := by
      dsimp only [rb4]; rw [evalCond_ae_sub64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblt64]
      exact decide_eq_false (by omega)
    rw [hc14_f] at hj14; simp only [Bool.false_eq_true, ↓reduceIte] at hj14
    refine step_bind hc14 hj14 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x73#8, 0x15#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    have hal4 : rb4.readReg8 .al = b0 := by
      dsimp only [rb4]; rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide)]
      rw [readReg8_of_agree hregs2]; exact hal1
    refine step_bind hc16 (step_test_reg8_imm (cfg := cfg) (pc := base + 22#64) (imm := 1#64)
      (bs := [0xa8#8, 0x01#8]) (a := .al) (rb := rb4) (va := b0)
      (hext _) (by decide) (by decide) (by decide) hal4) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xa8#8, 0x01#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_elim fun rb5 hag5 => ?_
    have ⟨hregs5, _, _, hdf5, hzf5, _, _, _⟩ := agreeExcept_af_all hag5
    have hj18 := step_jcc_rel (cfg := cfg) (pc := base + 24#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    have hc18_f : evalCond .e rb5.rflags = false := by
      rw [evalCond, hzf5]
      have h := evalCond_e_logic8_imm1 b0 rb4.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& opSizeMask .B8) = 1#64 from rfl, h, long_capWord_byte0_lsb]; decide
    rw [hc18_f] at hj18; simp only [Bool.false_eq_true, ↓reduceIte] at hj18
    refine step_bind hc18 hj18 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x74#8, 0x06#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    have hreg5 : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → rb5.readReg64 r = rb.readReg64 r := fun r hra hrc => by
      rw [readReg64_of_agree hregs5]; dsimp only [rb4, rb3]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ hrc.symm]
      rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ hra.symm]
    have hm1a := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 26#64) (disp := 16#64) (v := dptr)
      (bs := [0x48#8, 0x8b#8, 0x7f#8, 0x10#8]) (dst := .rdi) (base := .rdi) (rb := rb5) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [hreg5 .rdi (by decide) (by decide), hrdi] at hm1a
    refine step_bind hc1a hm1a (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x7f#8, 0x10#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
    let rb6 := rb5.writeReg64 .rdi dptr
    refine step_bind hc1e (step_jmp_rel (cfg := cfg) (pc := base + 30#64) (disp := 4#64)
      (bs := [0xeb#8, 0x04#8]) (rb := rb6) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xeb#8, 0x04#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
    have hdf5' : rb5.rflags.df = rb.rflags.df := by
      rw [hdf5, computeLogicFlags_df]; dsimp only [rb4, rb3]; rw [computeSub_df, rflags_writeReg64, hdf2, computeLogicFlags_df]; rfl
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU8 strPtr .full b0 ∗
          X86.ptsTo (strPtr + 1#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 lcap ||| 1#64)).tail) ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64)).symm)) ?_))
      (hEnd rb6 dptr (LibcxxStringLongAt block strPtr bs lcap dptr)
        (readReg64_writeReg64_eq _ _ _)
        (by rw [readReg64_writeReg64_ne _ (by decide), hreg5 .rsi (by decide) (by decide), hrsi])
        (by rw [readReg64_writeReg64_ne _ (by decide), hreg5 .rsp (by decide) (by decide)])
        hdf5'
        (by rw [readReg64_writeReg64_ne _ (by decide), hreg5 .rbx (by decide) (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide), hreg5 .rbp (by decide) (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide), hreg5 .r12 (by decide) (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide), hreg5 .r13 (by decide) (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide), hreg5 .r14 (by decide) (by decide)])
        (by rw [readReg64_writeReg64_ne _ (by decide), hreg5 .r15 (by decide) (by decide)])
        (X86.Entails.trans
          (X86.sepExists_intro (fun d => ⌜[Val.int .w64 (dptr + pos)] = [Val.int .w64 (d + pos)]⌝ ∗ LibcxxStringLongAt block strPtr bs lcap d) dptr)
          (X86.Entails.trans
            (X86.sepExists_intro (fun c => ∃ₛ d, ⌜[Val.int .w64 (dptr + pos)] = [Val.int .w64 (d + pos)]⌝ ∗ LibcxxStringLongAt block strPtr bs c d) lcap)
            (X86.sepOr_intro_right _ _))))
    dsimp only [LibcxxStringLongAt]
    exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.pure_sepConj_intro_left ⟨heven, hge24, hlt, hdne, hva⟩ (by sep_perm))))))

theorem libcxx_string_at_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr pos : BitVec 64) (bs : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_atAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_atAtom.id) ctx
      (libcxxStringAtSpec block strPtr pos bs) :=
  libcxx_string_at_common block strPtr pos bs hprog hcode (by decide) (by decide) (by decide)

theorem libcxx_string_at_const_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr pos : BitVec 64) (bs : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_atAtom pl) :
    FnSpecAt cfg (pl.atomAddr string_std_1_basic_string_atAtom.id) ctx
      (libcxxStringAtSpec block strPtr pos bs) :=
  libcxx_string_at_common block strPtr pos bs hprog hcode (by decide) (by decide) (by decide)

/-! ## 5. `basic_string<char>::assign(const char*, size_t)` & `basic_string<char>::resize(size_t, char)` -/

/-- `assign(const char*, size_t)` is a 5-byte tail jump to `__assign_external(const char*, size_t)`. -/
theorem libcxx_string_assign_ptr_len_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {spec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl)
    (hcc : spec.cc = sysv6Cc) (hlm : spec.lm = .erased) (htls : spec.tls = none)
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" true) = false)
    (hcallee : FnSpecAt cfg
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx spec) :
    FnSpecAt cfg (pl.atomAddr string_std_1_basic_string_assign_s12Atom.id) ctx spec := by
  intro rb retAddr cap hsp hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  rw [hcc, hlm, htls]
  dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]
  conv => arg 2; rw [← BitVec.add_zero (pl.atomAddr string_std_1_basic_string_assign_s12Atom.id)]
  refine X86.Reaches.mono_pre (by sep_perm)
    (tail_jmp_rel32_any (atom := string_std_1_basic_string_assign_s12Atom) (off := 0)
      (sym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      (weak := true) (calleeSpec := spec) (rb := rb) (rbOrig := rb) (retAddr := retAddr)
      (cap := cap) (F := X86.emp)
      hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) hdef
      hcc hlm htls hsp hdf hcap hcallee rfl (fun _ hp => hp)
      fun pc' rb' => X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc
        (X86.Entails.trans (by sep_perm) (X86.sepExists_intro _ rb')))

/-- Parametric contract for `basic_string<char>::append(size_t count, char c)`. -/
@[expose] def libcxxStringAppendFillSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64) (bs : List (BitVec 8))
    (count : BitVec 64) (ch : BitVec 8) (countGuard : Nat → Prop := fun _ => True)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 strPtr, .int .w64 count] ∧
          (∃ v : BitVec 64, args[2]? = some (.int .w64 v) ∧ v.truncate 8 = ch) ∧
          countGuard count.toNat⌝ ∗
        LibcxxStringAt block strPtr bs ∗ heapPre
      post := fun _ _ =>
        LibcxxStringAt block strPtr (bs ++ List.replicate count.toNat ch) ∗ heapPost }

/-- Unified SysV x86-64 contract for `basic_string<char>::resize(size_t n, char c)`:
    shrinks in place when `n ≤ bs.length` and tail-calls `append(n - bs.length, c)` when `bs.length < n`. -/
@[expose] def libcxxStringResizeSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64) (bs : List (BitVec 8))
    (newLen : BitVec 64) (ch : BitVec 8) (countGuard : Nat → Prop := fun _ => True)
    (appendStack : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := appendStack
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 strPtr, .int .w64 newLen] ∧
          (∃ v : BitVec 64, args[2]? = some (.int .w64 v) ∧ v.truncate 8 = ch) ∧
          (bs.length < newLen.toNat → countGuard (newLen.toNat - bs.length))⌝ ∗
        LibcxxStringAt block strPtr bs ∗ heapPre
      post := fun _ _ =>
        LibcxxStringAt block strPtr
          (if newLen.toNat ≤ bs.length then bs.take newLen.toNat
           else bs ++ List.replicate (newLen.toNat - bs.length) ch) ∗ heapPost }

theorem libcxx_string_resize_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64) (bs : List (BitVec 8))
    (newLen : BitVec 64) (ch : BitVec 8) (countGuard : Nat → Prop) (appendStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl)
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" true) = false)
    (hheap : heapPre ⊢ heapPost)
    (happend : bs.length < newLen.toNat →
      FnSpecAt cfg (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc") ctx
        (libcxxStringAppendFillSpec heapPre heapPost block strPtr bs
          (newLen - BitVec.ofNat 64 bs.length) ch countGuard appendStack)) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_resizeAtom.id) ctx
      (libcxxStringResizeSpec heapPre heapPost block strPtr bs newLen ch countGuard appendStack) := by
  intro rb retAddr cap hsp hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr std_1_basic_string_resizeAtom.id
  have hdup : ctx ⊢ (CodeAtomLoaded std_1_basic_string_resizeAtom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs2 : (readCallConvArgs sysv6Cc rb).take 2 =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi)] := rfl
  have harg3 : (readCallConvArgs sysv6Cc rb)[2]? = some (.int .w64 (rb.readReg64 .rdx)) := rfl
  dsimp only [libcxxStringResizeSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [hargs2, harg3]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜[Val.int .w64 (rb.readReg64 .rdi), Val.int .w64 (rb.readReg64 .rsi)] =
          [Val.int .w64 strPtr, Val.int .w64 newLen] ∧
        (∃ v, some (Val.int .w64 (rb.readReg64 .rdx)) = some (Val.int .w64 v) ∧ v.truncate 8 = ch) ∧
        (bs.length < newLen.toNat → countGuard (newLen.toNat - bs.length))⌝ ∗ _) ?_
  refine X86.reaches_pure_elim fun ⟨harg, ⟨v, hv, hch⟩, hguard⟩ => ?_
  have hrdi : rb.readReg64 .rdi = strPtr := by injection harg with h _; injection h
  have hrsi : rb.readReg64 .rsi = newLen := by injection harg with _ h; injection h with h _; injection h
  have hrdl : rb.readReg8 .dl = ch := readReg8_of_val_eq hv hch rfl
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x0f#8, 0xb6#8, 0x0f#8] := by
    simpa [base, BitVec.add_zero] using codeAt_atom_noReloc_eq (off := 0) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc3 := codeAt_atom_rfl (off := 3) (len := 3) hreal (by decide) (by decide)
  have hc6 := codeAt_atom_rfl (off := 6) (len := 2) hreal (by decide) (by decide)
  have hc8 := codeAt_atom_rfl (off := 8) (len := 4) hreal (by decide) (by decide)
  have hcc := codeAt_atom_rfl (off := 12) (len := 2) hreal (by decide) (by decide)
  have hce := codeAt_atom_rfl (off := 14) (len := 3) hreal (by decide) (by decide)
  have hc11 := codeAt_atom_rfl (off := 17) (len := 3) hreal (by decide) (by decide)
  have hc14 := codeAt_atom_rfl (off := 20) (len := 3) hreal (by decide) (by decide)
  have hc17 := codeAt_atom_rfl (off := 23) (len := 3) hreal (by decide) (by decide)
  have hc1a := codeAt_atom_rfl (off := 26) (len := 2) hreal (by decide) (by decide)
  have hc1c := codeAt_atom_rfl (off := 28) (len := 3) hreal (by decide) (by decide)
  have hc1f := codeAt_atom_rfl (off := 31) (len := 3) hreal (by decide) (by decide)
  have hc27 := codeAt_atom_rfl (off := 39) (len := 3) hreal (by decide) (by decide)
  have hc2a := codeAt_atom_rfl (off := 42) (len := 2) hreal (by decide) (by decide)
  -- Shared grow branch at 0x1c: movsbl %dl, %edx; mov %rax, %rsi; jmp append(count, c)
  have hGrow : ∀ (rbG : X86Regs), bs.length < newLen.toNat → bs.length < 2 ^ 64 →
      rbG.readReg64 .rdi = strPtr → rbG.readReg64 .rax = newLen - BitVec.ofNat 64 bs.length →
      rbG.readReg8 .dl = ch → rbG.readReg64 .rsp = rb.readReg64 .rsp → rbG.rflags.df = false →
      rbG.readReg64 .rbx = rb.readReg64 .rbx → rbG.readReg64 .rbp = rb.readReg64 .rbp →
      rbG.readReg64 .r12 = rb.readReg64 .r12 → rbG.readReg64 .r13 = rb.readReg64 .r13 →
      rbG.readReg64 .r14 = rb.readReg64 .r14 → rbG.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 28#64)
        (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rbG ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ LibcxxStringAt block strPtr bs ∗ heapPre)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          LibcxxStringAt block strPtr
            (if newLen.toNat ≤ bs.length then bs.take newLen.toNat
             else bs ++ List.replicate (newLen.toNat - bs.length) ch) ∗ heapPost) := by
    intro rbG hlt hblt hrdiG hraxG hrdlG hspG hdfG hrbxG hrbpG hr12G hr13G hr14G hr15G
    have hnotLe : ¬ newLen.toNat ≤ bs.length := by omega
    simp only [hnotLe, ↓reduceIte]
    refine step_bind hc1c (step_movsx_reg32_reg8 (cfg := cfg) (pc := base + 28#64)
      (bs := [0x0f#8, 0xbe#8, 0xd2#8]) (dst := .rdx) (src := .dl) (rb := rbG) (vs := ch)
      (hext _) (by decide) (by decide) (by decide) hrdlG) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x0f#8, 0xbe#8, 0xd2#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rbD := rbG.writeReg64 .rdx ((ch.signExtend 32).zeroExtend 64)
    refine step_bind hc1f (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 31#64)
      (bs := [0x48#8, 0x89#8, 0xc6#8]) (dst := .rsi) (src := .rax) (rb := rbD)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x89#8, 0xc6#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rbS := rbD.writeReg64 .rsi (rbD.readReg64 .rax)
    have hdiff : (newLen - BitVec.ofNat 64 bs.length).toNat = newLen.toNat - bs.length := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblt]; have := newLen.isLt; omega
    have hspS : rbS.readReg64 .rsp = rb.readReg64 .rsp := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hspG]
    have hpres : ∀ rb', SysvPreserved sysv6Cc rbS rb' → SysvPreserved sysv6Cc rb rb' := fun rb' hp =>
      ⟨by rw [hp.1, hspS], hp.2.1.trans (by rw [hdf]; exact hdfG), fun loc hloc => by
        have hv := hp.2.2 loc hloc
        simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [x86LocEnv] at hv ⊢
           rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)] at hv
           simpa [hrbxG, hrbpG, hr12G, hr13G, hr14G, hr15G] using hv)⟩
    refine X86.Reaches.mono_pre ?_
      (tail_jmp_rel32_any (atom := std_1_basic_string_resizeAtom) (off := 34)
        (sym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc")
        (weak := true)
        (calleeSpec := libcxxStringAppendFillSpec heapPre heapPost block strPtr bs
          (newLen - BitVec.ofNat 64 bs.length) ch countGuard appendStack)
        (rb := rbS) (rbOrig := rb) (retAddr := retAddr) (cap := cap) (F := X86.emp)
        hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) hdef
        rfl rfl rfl (by rw [hspS]; exact hsp) hdfG hcap (happend hlt) hspS hpres
        fun pc' rb' => X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc
          (X86.Entails.trans (by dsimp only [libcxxStringAppendFillSpec]; rw [hdiff]; sep_perm)
            (X86.sepExists_intro _ rb')))
    dsimp only [libcxxStringAppendFillSpec]
    have hargsS : (readCallConvArgs sysv6Cc rbS).take 2 =
        [.int .w64 strPtr, .int .w64 (newLen - BitVec.ofNat 64 bs.length)] := by
      change [Val.int .w64 (rbS.readReg64 .rdi), Val.int .w64 (rbS.readReg64 .rsi)] = _
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdiG,
        readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide), hraxG]
    have harg3S : (readCallConvArgs sysv6Cc rbS)[2]? = some (.int .w64 ((ch.signExtend 32).zeroExtend 64)) := by
      change some (Val.int .w64 (rbS.readReg64 .rdx)) = _
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have htrunc : ((ch.signExtend 32).zeroExtend 64).truncate 8 = ch := by
      have h : ∀ c : BitVec 8, ((c.signExtend 32).zeroExtend 64).truncate 8 = c := by decide
      exact h ch
    rw [hargsS, harg3S, hdiff]
    exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨rfl, ⟨_, rfl, htrunc⟩, hguard hlt⟩ X86.Entails.rfl)))))))
  -- Split SSO vs Long
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ LibcxxStringAt block strPtr bs ∗ _) ?_
  dsimp only [LibcxxStringAt]
  rw [X86.sepOr_sepConj_left]
  refine X86.Reaches.or_left ?_ ?_
  · -- SSO case
    dsimp only [LibcxxStringSsoAt]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs.length ≤ 22⌝ ∗ _) (X86.reaches_pure_elim fun hle => ?_)
    have hm0 := step_movzx_reg32_mem8 (cfg := cfg) (pc := base) (disp := 0#64)
      (bs := [0x0f#8, 0xb6#8, 0x0f#8]) (dst := .rcx) (base := .rdi) (rb := rb) (q := .full)
      (b := BitVec.ofNat 8 (bs.length * 2)) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi, BitVec.add_zero] at hm0
    refine step_bind hc0 hm0 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x0f#8, 0xb6#8, 0x0f#8] : List (BitVec 8)).length = 3#64 from rfl]
    let rb1 := rb.writeReg64 .rcx ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64)
    have hcl1 : rb1.readReg8 .cl = BitVec.ofNat 8 (bs.length * 2) := by
      have h := readReg8_writeReg64_eq (r8 := .cl) rb rfl ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64)
      exact h.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi])
    refine step_bind hc3 (step_test_reg8_imm (cfg := cfg) (pc := base + 3#64) (imm := 1#64)
      (bs := [0xf6#8, 0xc1#8, 0x01#8]) (a := .cl) (rb := rb1) (va := BitVec.ofNat 8 (bs.length * 2))
      (hext _) (by decide) (by decide) (by decide) hcl1) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xf6#8, 0xc1#8, 0x01#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_elim fun rb2 hag2 => ?_
    have ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hj6 := step_jcc_rel (cfg := cfg) (pc := base + 6#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    have hc6_t : evalCond .e rb2.rflags = true := by
      rw [evalCond, hzf2]
      have h := evalCond_e_logic8_imm1 (BitVec.ofNat 8 (bs.length * 2)) rb1.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& opSizeMask .B8) = 1#64 from rfl, h, sso_tag_byte_lsb]; decide
    rw [hc6_t] at hj6; simp only [↓reduceIte] at hj6
    refine step_bind hc6 hj6 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x74#8, 0x06#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
    refine step_bind hce (step_mov_reg32_reg32 (cfg := cfg) (pc := base + 14#64)
      (bs := [0x41#8, 0x89#8, 0xc8#8]) (dst := .r8) (src := .rcx) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x41#8, 0x89#8, 0xc8#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .r8 (((rb2.readReg64 .rcx).truncate 32).zeroExtend 64)
    have hr8_3 : rb3.readReg64 .r8 = BitVec.ofNat 64 (bs.length * 2) := by
      rw [readReg64_writeReg64_eq]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_eq]
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 256)]
    refine step_bind hc11 (step_shr_reg32_1 (cfg := cfg) (pc := base + 17#64)
      (bs := [0x41#8, 0xd1#8, 0xe8#8]) (dst := .r8) (rb := rb3) (vd := BitVec.ofNat 64 (bs.length * 2))
      (hext _) (by decide) (by decide) (by decide) hr8_3) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x41#8, 0xd1#8, 0xe8#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_elim fun rb4 hag4 => ?_
    have ⟨hregs4, _, _, hdf4, _, _, _, _⟩ := agreeExcept_af_all hag4
    have hr8_4 : rb4.readReg64 .r8 = BitVec.ofNat 64 bs.length := by
      rw [readReg64_of_agree hregs4]; rw [readReg64_writeReg64_eq]
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 32)]; omega
    have hreg4 : ∀ r : Reg64, r ≠ .rcx → r ≠ .r8 → rb4.readReg64 r = rb.readReg64 r := fun r hrc hr8 => by
      rw [readReg64_of_agree hregs4]; rw [readReg64_writeReg64_ne _ hr8.symm, readReg64_writeReg64_ne _ hr8.symm]
      rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ hrc.symm]
    refine step_bind hc14 (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 20#64)
      (bs := [0x48#8, 0x89#8, 0xf0#8]) (dst := .rax) (src := .rsi) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x89#8, 0xf0#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rb5 := rb4.writeReg64 .rax (rb4.readReg64 .rsi)
    have hrax5 : rb5.readReg64 .rax = newLen := by rw [readReg64_writeReg64_eq, hreg4 .rsi (by decide) (by decide), hrsi]
    have hsub17 := step_sub_reg64_reg64 (cfg := cfg) (pc := base + 23#64)
      (bs := [0x4c#8, 0x29#8, 0xc0#8]) (dst := .rax) (src := .r8) (rb := rb5)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at hsub17
    rw [hrax5, show rb5.readReg64 .r8 = BitVec.ofNat 64 bs.length from by rw [readReg64_writeReg64_ne _ (by decide), hr8_4],
      sub64_compute_val] at hsub17
    refine step_bind hc17 hsub17 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x4c#8, 0x29#8, 0xc0#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rb6 := { rb5.writeReg64 .rax (newLen - BitVec.ofNat 64 bs.length) with
      rflags := (computeSub .Q64 newLen (BitVec.ofNat 64 bs.length) false rb5.rflags.df).2 }
    have hdf6 : rb6.rflags.df = false := by
      dsimp only [rb6, rb5]; rw [computeSub_df, rflags_writeReg64, hdf4]; dsimp only; rw [rflags_writeReg64, hdf2, computeLogicFlags_df]; exact hdf
    have hreg6 : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → rb6.readReg64 r = rb.readReg64 r := fun r hra hrc hr8 => by
      dsimp only [rb6, rb5]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ hra.symm,
        readReg64_writeReg64_ne _ hra.symm, hreg4 r hrc hr8]
    by_cases hShrink : newLen.toNat ≤ bs.length
    · -- Shrink SSO in place: jbe taken → 0x27
      have hj1a := step_jcc_rel (cfg := cfg) (pc := base + 26#64) (disp := 11#64)
        (bs := [0x76#8, 0x0b#8]) (cc := .be) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
      have hc1a_t : evalCond .be rb6.rflags = true := by
        dsimp only [rb6]; rw [evalCond_be_sub64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
        exact decide_eq_true hShrink
      rw [hc1a_t] at hj1a; simp only [↓reduceIte] at hj1a
      refine step_bind hc1a hj1a (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x76#8, 0x0b#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
      have hcl6 : rb6.readReg8 .cl = BitVec.ofNat 8 (bs.length * 2) := by
        dsimp only [rb6, rb5]; rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide),
          readReg8_writeReg64_ne _ _ (by decide)]; rw [readReg8_of_agree hregs4]
        rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide)]
        rw [readReg8_of_agree hregs2]; exact hcl1
      refine step_bind hc27 (step_test_reg8_imm (cfg := cfg) (pc := base + 39#64) (imm := 1#64)
        (bs := [0xf6#8, 0xc1#8, 0x01#8]) (a := .cl) (rb := rb6) (va := BitVec.ofNat 8 (bs.length * 2))
        (hext _) (by decide) (by decide) (by decide) hcl6) (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0xf6#8, 0xc1#8, 0x01#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
      refine reaches_step_agree_elim fun rb7 hag7 => ?_
      have ⟨hregs7, _, _, hdf7, hzf7, _, _, _⟩ := agreeExcept_af_all hag7
      have hj2a := step_jcc_rel (cfg := cfg) (pc := base + 42#64) (disp := 14#64)
        (bs := [0x75#8, 0x0e#8]) (cc := .ne) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
      have hc2a_f : evalCond .ne rb7.rflags = false := by
        rw [evalCond, hzf7]
        have h := evalCond_ne_logic8_imm1 (BitVec.ofNat 8 (bs.length * 2)) rb6.rflags.df
        simp only [evalCond] at h; rw [show (1#64 &&& opSizeMask .B8) = 1#64 from rfl, h, sso_tag_byte_lsb]; decide
      rw [hc2a_f] at hj2a; simp only [Bool.false_eq_true, ↓reduceIte] at hj2a
      refine step_bind hc2a hj2a (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x75#8, 0x0e#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
      have hc2c := codeAt_atom_rfl (off := 44) (len := 3) hreal (by decide) (by decide)
      have hc2f := codeAt_atom_rfl (off := 47) (len := 2) hreal (by decide) (by decide)
      have hc31 := codeAt_atom_rfl (off := 49) (len := 4) hreal (by decide) (by decide)
      have hc35 := codeAt_atom_rfl (off := 53) (len := 4) hreal (by decide) (by decide)
      have hc39 := codeAt_atom_rfl (off := 57) (len := 1) hreal (by decide) (by decide)
      have hrsi7 : rb7.readReg64 .rsi = newLen := by
        rw [readReg64_of_agree hregs7]; rw [hreg6 .rsi (by decide) (by decide) (by decide), hrsi]
      refine step_bind hc2c (step_lea_reg32_sib1 (cfg := cfg) (pc := base + 44#64) (disp := 0#64)
        (bs := [0x8d#8, 0x04#8, 0x36#8]) (dst := .rax) (baseR := .rsi) (idxR := .rsi) (rb := rb7)
        (vb := newLen) (vi := newLen) (hext _) (by decide) (by decide) (by decide) hrsi7 hrsi7) (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x8d#8, 0x04#8, 0x36#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
      let rb8 := rb7.writeReg64 .rax (((newLen + newLen + 0#64).truncate 32).zeroExtend 64)
      have hal8 : rb8.readReg8 .al = BitVec.ofNat 8 (newLen.toNat * 2) := by
        have h := readReg8_writeReg64_eq (r8 := .al) rb7 rfl (((newLen + newLen + 0#64).truncate 32).zeroExtend 64)
        exact h.trans (by apply BitVec.eq_of_toNat_eq; simp; omega)
      have hrdi8 : rb8.readReg64 .rdi = strPtr := by
        rw [readReg64_writeReg64_ne _ (by decide)]; rw [readReg64_of_agree hregs7]
        rw [hreg6 .rdi (by decide) (by decide) (by decide), hrdi]
      have hmb := step_mov_mem8_reg8_r8 (cfg := cfg) (pc := base + 47#64) (disp := 0#64)
        (bs := [0x88#8, 0x07#8]) (base := .rdi) (src := .al) (rb := rb8) (vb := strPtr)
        (bOld := BitVec.ofNat 8 (bs.length * 2)) (vs := BitVec.ofNat 8 (newLen.toNat * 2))
        (hext _) (by decide) (by decide) (by decide) hrdi8 hal8
      rw [BitVec.add_zero] at hmb
      refine step_bind hc2f hmb (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x88#8, 0x07#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
      have hadd31 := step_add_reg64_imm (cfg := cfg) (pc := base + 49#64) (imm := 1#64)
        (bs := [0x48#8, 0x83#8, 0xc7#8, 0x01#8]) (r := .rdi) (rb := rb8)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only at hadd31
      rw [hrdi8, add64_compute_val] at hadd31
      refine step_bind hc31 hadd31 (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x48#8, 0x83#8, 0xc7#8, 0x01#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
      let rb9 := { rb8.writeReg64 .rdi (strPtr + 1#64) with rflags := (computeAdd .Q64 strPtr 1#64 false rb8.rflags.df).2 }
      -- Split bs into take newLen.toNat ++ drop newLen.toNat and convert tail + old NUL + slack into uninit 1 ∗ uninit (22 - newLen)
      have hsplit : (X86.ptsTo (strPtr + 1#64) .full bs ∗
          X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
          |==> (X86.ptsTo (strPtr + 1#64) .full (bs.take newLen.toNat) ∗
            X86.ptsToUninit (strPtr + 1#64 + newLen) 1 ∗
            X86.ptsToUninit (strPtr + BitVec.ofNat 64 (newLen.toNat + 2)) (22 - newLen.toNat)) := by
        have hlenT : (bs.take newLen.toNat).length = newLen.toNat := List.length_take_of_le hShrink
        have hlenD : (bs.drop newLen.toNat).length = bs.length - newLen.toNat := List.length_drop
        have hcat : bs = bs.take newLen.toNat ++ bs.drop newLen.toNat := (List.take_append_drop newLen.toNat bs).symm
        have hnew : BitVec.ofNat 64 newLen.toNat = newLen := by apply BitVec.eq_of_toNat_eq; simp
        have hpts : X86.ptsTo (strPtr + 1#64) .full bs =
            (X86.ptsTo (strPtr + 1#64) .full (bs.take newLen.toNat) ∗
              X86.ptsTo (strPtr + 1#64 + newLen) .full (bs.drop newLen.toNat)) := by
          conv => lhs; rw [hcat]
          rw [X86.ptsTo_append (by omega), hlenT, hnew]
        have haN : strPtr + 1#64 + BitVec.ofNat 64 newLen.toNat = strPtr + 1#64 + newLen := by rw [hnew]
        rw [hpts, X86.sepConj_assoc]
        refine X86.Entails.trans
          (X86.sepConj_mono X86.Entails.rfl
            (X86.sepConj_mono (X86.ptsTo_to_uninit (strPtr + 1#64 + newLen) (bs.drop newLen.toNat))
              (X86.sepConj_mono (X86.ptsTo_to_uninit (strPtr + BitVec.ofNat 64 (bs.length + 1)) [0#8]) X86.Entails.rfl)))
          (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
            (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_frame_r _ _)) (X86.bupd_sepConj _ _)))
            (X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (X86.sepConj_mono X86.Entails.rfl ?_))))
        simp only [List.length_cons, List.length_nil, hlenD]
        have ha1 : strPtr + 1#64 + newLen + BitVec.ofNat 64 (bs.length - newLen.toNat) =
            strPtr + BitVec.ofNat 64 (bs.length + 1) := by
          rw [← haN, bv64_add_ofNat, bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
        have ha2 : strPtr + BitVec.ofNat 64 (bs.length + 1) + 1#64 = strPtr + BitVec.ofNat 64 (bs.length + 2) := by
          rw [bv64_add_ofNat]
        rw [← ha2, ← X86.ptsToUninit_add (by omega), ← ha1, ← X86.ptsToUninit_add (by omega)]
        have htot : bs.length - newLen.toNat + (1 + (22 - bs.length)) = 1 + (22 - newLen.toNat) := by omega
        rw [htot, X86.ptsToUninit_add (by omega)]
        have ha3 : strPtr + 1#64 + newLen + 1#64 = strPtr + BitVec.ofNat 64 (newLen.toNat + 2) := by
          rw [← haN, bv64_add_ofNat, bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
        rw [ha3]; exact X86.Entails.rfl
      refine X86.reaches_bupd (X86.Entails.trans (by sep_perm)
        (X86.Entails.trans (X86.sepConj_mono_left _ hsplit) (X86.bupd_frame_r _ _))) ?_
      have hs0 := step_mov_mem8_sib1_uninit_imm (cfg := cfg) (pc := base + 53#64) (disp := 0#64) (imm := 0#64)
        (bs := [0xc6#8, 0x04#8, 0x37#8, 0x00#8]) (baseR := .rdi) (idxR := .rsi) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      have hrdi9 : rb9.readReg64 .rdi = strPtr + 1#64 := by dsimp only [rb9]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]
      have hrsi9 : rb9.readReg64 .rsi = newLen := by
        dsimp only [rb9]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi7]
      rw [hrdi9, hrsi9, BitVec.add_zero] at hs0
      refine step_bind hc35 hs0 (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0xc6#8, 0x04#8, 0x37#8, 0x00#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
      have hreg9 : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → r ≠ .rdi → rb9.readReg64 r = rb.readReg64 r :=
        fun r hra hrc hr8 hri => by
          dsimp only [rb9, rb8]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ hri.symm,
            readReg64_writeReg64_ne _ hra.symm]; rw [readReg64_of_agree hregs7]; exact hreg6 r hra hrc hr8
      have hdf9 : rb9.rflags.df = rb.rflags.df := by
        dsimp only [rb9, rb8]; rw [computeAdd_df, rflags_writeReg64, hdf7, computeLogicFlags_df, hdf6, hdf]
      simp only [hShrink, ↓reduceIte]
      refine finish_ret_step (C := X86.codeAt base slice) (PostRes := LibcxxStringAt block strPtr (bs.take newLen.toNat) ∗ heapPost)
        (hext _) hc39 (hreg9 .rsp (by decide) (by decide) (by decide) (by decide))
        (sysvPreserved_ret hdf9
          (hreg9 .rbx (by decide) (by decide) (by decide) (by decide))
          (hreg9 .rbp (by decide) (by decide) (by decide) (by decide))
          (hreg9 .r12 (by decide) (by decide) (by decide) (by decide))
          (hreg9 .r13 (by decide) (by decide) (by decide) (by decide))
          (hreg9 .r14 (by decide) (by decide) (by decide) (by decide))
          (hreg9 .r15 (by decide) (by decide) (by decide) (by decide)))
        ?_ X86.Entails.rfl
      have hpack : (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (newLen.toNat * 2)) ∗
          X86.ptsTo (strPtr + 1#64) .full (bs.take newLen.toNat) ∗
          X86.ptsToU8 (strPtr + 1#64 + newLen) .full 0#8 ∗
          X86.ptsToUninit (strPtr + BitVec.ofNat 64 (newLen.toNat + 2)) (22 - newLen.toNat)) ⊢
          LibcxxStringAt block strPtr (bs.take newLen.toNat) := by
        refine X86.Entails.trans ?_ (libcxxStringAt_of_sso block strPtr (bs.take newLen.toNat))
        dsimp only [LibcxxStringSsoAt]
        have hltake : (bs.take newLen.toNat).length = newLen.toNat := List.length_take_of_le hShrink
        have haN : strPtr + 1#64 + newLen = strPtr + BitVec.ofNat 64 (newLen.toNat + 1) := by
          have hnew : BitVec.ofNat 64 newLen.toNat = newLen := by apply BitVec.eq_of_toNat_eq; simp
          rw [← hnew, bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
        rw [hltake, haN]; exact X86.pure_sepConj_intro_left (by omega) (by sep_perm)
      exact X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb9 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap) ∗
            ((X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (newLen.toNat * 2)) ∗
              X86.ptsTo (strPtr + 1#64) .full (bs.take newLen.toNat) ∗
              X86.ptsToU8 (strPtr + 1#64 + newLen) .full 0#8 ∗
              X86.ptsToUninit (strPtr + BitVec.ofNat 64 (newLen.toNat + 2)) (22 - newLen.toNat)) ∗ heapPre)) ∗ _)
        (X86.Entails.trans (X86.sepConj_elim_left _ _)
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono hpack hheap)) (by sep_perm)))
    · -- Grow SSO: jbe not taken → 0x1c hGrow
      have hlt : bs.length < newLen.toNat := by omega
      have hj1a := step_jcc_rel (cfg := cfg) (pc := base + 26#64) (disp := 11#64)
        (bs := [0x76#8, 0x0b#8]) (cc := .be) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
      have hc1a_f : evalCond .be rb6.rflags = false := by
        dsimp only [rb6]; rw [evalCond_be_sub64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
        exact decide_eq_false hShrink
      rw [hc1a_f] at hj1a; simp only [Bool.false_eq_true, ↓reduceIte] at hj1a
      refine step_bind hc1a hj1a (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x76#8, 0x0b#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
      refine X86.Reaches.mono_pre ?_
        (hGrow rb6 hlt (by omega)
          (by rw [hreg6 .rdi (by decide) (by decide) (by decide), hrdi])
          (by dsimp only [rb6]; rw [readReg64_mk_flags, readReg64_writeReg64_eq])
          (by
            dsimp only [rb6, rb5]
            rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide),
              readReg8_writeReg64_ne _ _ (by decide), readReg8_of_agree hregs4,
              readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide),
              readReg8_of_agree hregs2, readReg8_writeReg64_ne _ _ (by decide), hrdl])
          (hreg6 .rsp (by decide) (by decide) (by decide)) hdf6
          (hreg6 .rbx (by decide) (by decide) (by decide))
          (hreg6 .rbp (by decide) (by decide) (by decide))
          (hreg6 .r12 (by decide) (by decide) (by decide))
          (hreg6 .r13 (by decide) (by decide) (by decide))
          (hreg6 .r14 (by decide) (by decide) (by decide))
          (hreg6 .r15 (by decide) (by decide) (by decide)))
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb6 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗
            (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
              X86.ptsTo (strPtr + 1#64) .full bs ∗
              X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
              X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗ heapPre)
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
            (X86.Entails.trans (X86.pure_sepConj_intro_left hle X86.Entails.rfl)
              (libcxxStringAt_of_sso block strPtr bs))))))))
  · -- Long case
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun lcap => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun dptr => ?_
    dsimp only [LibcxxStringLongAt]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜lcap % 2 = 0 ∧ 24 ≤ lcap ∧ bs.length < lcap ∧ dptr ≠ 0#64 ∧
        dptr.toNat + lcap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
      (X86.reaches_pure_elim fun ⟨heven, hge24, hlt, hdne, hva⟩ => ?_)
    have hblt64 : bs.length < 2 ^ 64 := by have : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega
    have hlcap64 : lcap < 2 ^ 64 := by have : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗ _) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 strPtr .full _))) ?_
    let b0 := (BitVec.ofNat 64 lcap ||| 1#64).truncate 8
    have hm0 := step_movzx_reg32_mem8 (cfg := cfg) (pc := base) (disp := 0#64)
      (bs := [0x0f#8, 0xb6#8, 0x0f#8]) (dst := .rcx) (base := .rdi) (rb := rb) (q := .full)
      (b := b0) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi, BitVec.add_zero] at hm0
    refine step_bind hc0 hm0 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x0f#8, 0xb6#8, 0x0f#8] : List (BitVec 8)).length = 3#64 from rfl]
    let rb1 := rb.writeReg64 .rcx (b0.zeroExtend 64)
    have hcl1 : rb1.readReg8 .cl = b0 := by
      have h := readReg8_writeReg64_eq (r8 := .cl) rb rfl (b0.zeroExtend 64)
      exact h.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi])
    refine step_bind hc3 (step_test_reg8_imm (cfg := cfg) (pc := base + 3#64) (imm := 1#64)
      (bs := [0xf6#8, 0xc1#8, 0x01#8]) (a := .cl) (rb := rb1) (va := b0)
      (hext _) (by decide) (by decide) (by decide) hcl1) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xf6#8, 0xc1#8, 0x01#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    refine reaches_step_agree_elim fun rb2 hag2 => ?_
    have ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hj6 := step_jcc_rel (cfg := cfg) (pc := base + 6#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    have hc6_f : evalCond .e rb2.rflags = false := by
      rw [evalCond, hzf2]
      have h := evalCond_e_logic8_imm1 b0 rb1.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& opSizeMask .B8) = 1#64 from rfl, h, long_capWord_byte0_lsb]; decide
    rw [hc6_f] at hj6; simp only [Bool.false_eq_true, ↓reduceIte] at hj6
    refine step_bind hc6 hj6 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x74#8, 0x06#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
    have hrdi2 : rb2.readReg64 .rdi = strPtr := by
      rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ (by decide), hrdi]
    have hm8 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 8#64) (disp := 8#64)
      (v := BitVec.ofNat 64 bs.length) (bs := [0x4c#8, 0x8b#8, 0x47#8, 0x08#8]) (dst := .r8) (base := .rdi)
      (rb := rb2) (q := .full) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi2] at hm8
    refine step_bind hc8 hm8 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x4c#8, 0x8b#8, 0x47#8, 0x08#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .r8 (BitVec.ofNat 64 bs.length)
    refine step_bind hcc (step_jmp_rel (cfg := cfg) (pc := base + 12#64) (disp := 6#64)
      (bs := [0xeb#8, 0x06#8]) (rb := rb3) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xeb#8, 0x06#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
    have hreg3 : ∀ r : Reg64, r ≠ .rcx → r ≠ .r8 → rb3.readReg64 r = rb.readReg64 r := fun r hrc hr8 => by
      rw [readReg64_writeReg64_ne _ hr8.symm]; rw [readReg64_of_agree hregs2]; rw [readReg64_writeReg64_ne _ hrc.symm]
    refine step_bind hc14 (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 20#64)
      (bs := [0x48#8, 0x89#8, 0xf0#8]) (dst := .rax) (src := .rsi) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x48#8, 0x89#8, 0xf0#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rb4 := rb3.writeReg64 .rax (rb3.readReg64 .rsi)
    have hrax4 : rb4.readReg64 .rax = newLen := by rw [readReg64_writeReg64_eq, hreg3 .rsi (by decide) (by decide), hrsi]
    have hsub17 := step_sub_reg64_reg64 (cfg := cfg) (pc := base + 23#64)
      (bs := [0x4c#8, 0x29#8, 0xc0#8]) (dst := .rax) (src := .r8) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at hsub17
    rw [hrax4, show rb4.readReg64 .r8 = BitVec.ofNat 64 bs.length from by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq],
      sub64_compute_val] at hsub17
    refine step_bind hc17 hsub17 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0x4c#8, 0x29#8, 0xc0#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
    let rb5 := { rb4.writeReg64 .rax (newLen - BitVec.ofNat 64 bs.length) with
      rflags := (computeSub .Q64 newLen (BitVec.ofNat 64 bs.length) false rb4.rflags.df).2 }
    have hdf5 : rb5.rflags.df = false := by
      dsimp only [rb5, rb4, rb3]; rw [computeSub_df, rflags_writeReg64, rflags_writeReg64, hdf2, computeLogicFlags_df]; exact hdf
    have hreg5 : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → rb5.readReg64 r = rb.readReg64 r := fun r hra hrc hr8 => by
      dsimp only [rb5, rb4]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ hra.symm,
        readReg64_writeReg64_ne _ hra.symm, hreg3 r hrc hr8]
    -- Recombine ptsToU64 strPtr
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU8 strPtr .full b0 ∗
          X86.ptsTo (strPtr + 1#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 lcap ||| 1#64)).tail) ∗ _)
        (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64)).symm))) ?_
    by_cases hShrink : newLen.toNat ≤ bs.length
    · -- Shrink Long in place: jbe taken → 0x27, testb $1, %cl → jne 0x3a
      have hj1a := step_jcc_rel (cfg := cfg) (pc := base + 26#64) (disp := 11#64)
        (bs := [0x76#8, 0x0b#8]) (cc := .be) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      have hc1a_t : evalCond .be rb5.rflags = true := by
        dsimp only [rb5]; rw [evalCond_be_sub64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblt64]; exact decide_eq_true hShrink
      rw [hc1a_t] at hj1a; simp only [↓reduceIte] at hj1a
      refine step_bind hc1a hj1a (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x76#8, 0x0b#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
      have hcl5 : rb5.readReg8 .cl = b0 := by
        dsimp only [rb5, rb4, rb3]; rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide),
          readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide)]
        rw [readReg8_of_agree hregs2]; exact hcl1
      refine step_bind hc27 (step_test_reg8_imm (cfg := cfg) (pc := base + 39#64) (imm := 1#64)
        (bs := [0xf6#8, 0xc1#8, 0x01#8]) (a := .cl) (rb := rb5) (va := b0)
        (hext _) (by decide) (by decide) (by decide) hcl5) (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0xf6#8, 0xc1#8, 0x01#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat]
      refine reaches_step_agree_elim fun rb6 hag6 => ?_
      have ⟨hregs6, _, _, hdf6, hzf6, _, _, _⟩ := agreeExcept_af_all hag6
      have hj2a := step_jcc_rel (cfg := cfg) (pc := base + 42#64) (disp := 14#64)
        (bs := [0x75#8, 0x0e#8]) (cc := .ne) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
      have hc2a_t : evalCond .ne rb6.rflags = true := by
        rw [evalCond, hzf6]
        have h := evalCond_ne_logic8_imm1 b0 rb5.rflags.df
        simp only [evalCond] at h; rw [show (1#64 &&& opSizeMask .B8) = 1#64 from rfl, h, long_capWord_byte0_lsb]; decide
      rw [hc2a_t] at hj2a; simp only [↓reduceIte] at hj2a
      refine step_bind hc2a hj2a (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x75#8, 0x0e#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_add_ofNat]
      have hc3a := codeAt_atom_rfl (off := 58) (len := 4) hreal (by decide) (by decide)
      have hc3e := codeAt_atom_rfl (off := 62) (len := 4) hreal (by decide) (by decide)
      have hc42 := codeAt_atom_rfl (off := 66) (len := 4) hreal (by decide) (by decide)
      have hc46 := codeAt_atom_rfl (off := 70) (len := 1) hreal (by decide) (by decide)
      have hreg6 : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → rb6.readReg64 r = rb.readReg64 r :=
        fun r hra hrc hr8 => by rw [readReg64_of_agree hregs6]; exact hreg5 r hra hrc hr8
      have hm3a := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 58#64) (disp := 16#64) (v := dptr)
        (bs := [0x48#8, 0x8b#8, 0x47#8, 0x10#8]) (dst := .rax) (base := .rdi) (rb := rb6) (q := .full)
        (hext _) (by decide) (by decide) (by decide)
      rw [hreg6 .rdi (by decide) (by decide) (by decide), hrdi] at hm3a
      refine step_bind hc3a hm3a (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x47#8, 0x10#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
      let rb7 := rb6.writeReg64 .rax dptr
      have hm3e := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 62#64) (disp := 8#64)
        (vOld := BitVec.ofNat 64 bs.length) (bs := [0x48#8, 0x89#8, 0x77#8, 0x08#8])
        (base := .rdi) (src := .rsi) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
      have hrdi7 : rb7.readReg64 .rdi = strPtr := by
        rw [readReg64_writeReg64_ne _ (by decide), hreg6 .rdi (by decide) (by decide) (by decide), hrdi]
      have hrsi7 : rb7.readReg64 .rsi = newLen := by
        rw [readReg64_writeReg64_ne _ (by decide), hreg6 .rsi (by decide) (by decide) (by decide), hrsi]
      rw [hrdi7, hrsi7] at hm3e
      refine step_bind hc3e hm3e (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x77#8, 0x08#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
      have hsplit : (X86.ptsTo dptr .full bs ∗ X86.ptsToU8 (dptr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
          X86.ptsToUninit (dptr + BitVec.ofNat 64 (bs.length + 1)) (lcap - bs.length - 1)) ⊢
          |==> (X86.ptsTo dptr .full (bs.take newLen.toNat) ∗ X86.ptsToUninit (dptr + newLen) 1 ∗
            X86.ptsToUninit (dptr + BitVec.ofNat 64 (newLen.toNat + 1)) (lcap - newLen.toNat - 1)) := by
        have hlenT : (bs.take newLen.toNat).length = newLen.toNat := List.length_take_of_le hShrink
        have hlenD : (bs.drop newLen.toNat).length = bs.length - newLen.toNat := List.length_drop
        have hcat : bs = bs.take newLen.toNat ++ bs.drop newLen.toNat := (List.take_append_drop newLen.toNat bs).symm
        have hnew : BitVec.ofNat 64 newLen.toNat = newLen := by apply BitVec.eq_of_toNat_eq; simp
        have hpts : X86.ptsTo dptr .full bs =
            (X86.ptsTo dptr .full (bs.take newLen.toNat) ∗ X86.ptsTo (dptr + newLen) .full (bs.drop newLen.toNat)) := by
          conv => lhs; rw [hcat]
          rw [X86.ptsTo_append (by omega), hlenT, hnew]
        rw [hpts, X86.sepConj_assoc]
        refine X86.Entails.trans
          (X86.sepConj_mono X86.Entails.rfl
            (X86.sepConj_mono (X86.ptsTo_to_uninit (dptr + newLen) (bs.drop newLen.toNat))
              (X86.sepConj_mono (X86.ptsTo_to_uninit (dptr + BitVec.ofNat 64 bs.length) [0#8]) X86.Entails.rfl)))
          (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
            (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_frame_r _ _)) (X86.bupd_sepConj _ _)))
            (X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (X86.sepConj_mono X86.Entails.rfl ?_))))
        simp only [List.length_cons, List.length_nil, hlenD]
        have ha1 : dptr + newLen + BitVec.ofNat 64 (bs.length - newLen.toNat) = dptr + BitVec.ofNat 64 bs.length := by
          rw [← hnew, bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
        have ha2 : dptr + BitVec.ofNat 64 bs.length + 1#64 = dptr + BitVec.ofNat 64 (bs.length + 1) := by rw [bv64_add_ofNat]
        rw [← ha2, ← X86.ptsToUninit_add (by omega), ← ha1, ← X86.ptsToUninit_add (by omega)]
        have htot : bs.length - newLen.toNat + (1 + (lcap - bs.length - 1)) = 1 + (lcap - newLen.toNat - 1) := by omega
        rw [htot, X86.ptsToUninit_add (by omega)]
        have ha3 : dptr + newLen + 1#64 = dptr + BitVec.ofNat 64 (newLen.toNat + 1) := by
          rw [← hnew, bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp
        rw [ha3]; exact X86.Entails.rfl
      have hsplitNul : X86.ptsTo dptr .full (bs ++ [0#8]) =
          (X86.ptsTo dptr .full bs ∗ X86.ptsToU8 (dptr + BitVec.ofNat 64 bs.length) .full 0#8) :=
        X86.ptsTo_append (by simp only [List.length_cons, List.length_nil]; omega)
      refine X86.reaches_bupd (X86.Entails.trans (by rw [hsplitNul]; sep_perm :
          _ ⊢ (X86.ptsTo dptr .full bs ∗ X86.ptsToU8 (dptr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
            X86.ptsToUninit (dptr + BitVec.ofNat 64 (bs.length + 1)) (lcap - bs.length - 1)) ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ hsplit) (X86.bupd_frame_r _ _))) ?_
      have hs0 := step_mov_mem8_sib1_uninit_imm (cfg := cfg) (pc := base + 66#64) (disp := 0#64) (imm := 0#64)
        (bs := [0xc6#8, 0x04#8, 0x30#8, 0x00#8]) (baseR := .rax) (idxR := .rsi) (rb := rb7)
        (hext _) (by decide) (by decide) (by decide)
      rw [readReg64_writeReg64_eq, hrsi7, BitVec.add_zero] at hs0
      refine step_bind hc42 hs0 (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0xc6#8, 0x04#8, 0x30#8, 0x00#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
      have hreg7 : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → rb7.readReg64 r = rb.readReg64 r :=
        fun r hra hrc hr8 => by rw [readReg64_writeReg64_ne _ hra.symm, hreg6 r hra hrc hr8]
      have hdf7 : rb7.rflags.df = rb.rflags.df := by
        dsimp only [rb7]; rw [rflags_writeReg64, hdf6, computeLogicFlags_df, hdf5, hdf]
      simp only [hShrink, ↓reduceIte]
      refine finish_ret_step (C := X86.codeAt base slice) (PostRes := LibcxxStringAt block strPtr (bs.take newLen.toNat) ∗ heapPost)
        (hext _) hc46 (hreg7 .rsp (by decide) (by decide) (by decide))
        (sysvPreserved_ret hdf7
          (hreg7 .rbx (by decide) (by decide) (by decide))
          (hreg7 .rbp (by decide) (by decide) (by decide))
          (hreg7 .r12 (by decide) (by decide) (by decide))
          (hreg7 .r13 (by decide) (by decide) (by decide))
          (hreg7 .r14 (by decide) (by decide) (by decide))
          (hreg7 .r15 (by decide) (by decide) (by decide)))
        ?_ X86.Entails.rfl
      have hpack : (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗
          X86.ptsToU64 (strPtr + 8#64) .full newLen ∗ X86.ptsToU64 (strPtr + 16#64) .full dptr ∗
          X86.ptsTo dptr .full (bs.take newLen.toNat) ∗ X86.ptsToU8 (dptr + newLen) .full 0#8 ∗
          X86.ptsToUninit (dptr + BitVec.ofNat 64 (newLen.toNat + 1)) (lcap - newLen.toNat - 1) ∗
          block dptr lcap) ⊢ LibcxxStringAt block strPtr (bs.take newLen.toNat) := by
        refine X86.Entails.trans ?_ (libcxxStringAt_of_long block strPtr (bs.take newLen.toNat) lcap dptr)
        dsimp only [LibcxxStringLongAt]
        have hltake : (bs.take newLen.toNat).length = newLen.toNat := List.length_take_of_le hShrink
        have hnew : BitVec.ofNat 64 newLen.toNat = newLen := by apply BitVec.eq_of_toNat_eq; simp
        rw [X86.ptsTo_append (by simp only [List.length_cons, List.length_nil]; omega), hltake, hnew]
        exact X86.pure_sepConj_intro_left ⟨heven, hge24, by omega, hdne, hva⟩ (by sep_perm)
      exact X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap) ∗
            ((X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗
              X86.ptsToU64 (strPtr + 8#64) .full newLen ∗ X86.ptsToU64 (strPtr + 16#64) .full dptr ∗
              X86.ptsTo dptr .full (bs.take newLen.toNat) ∗ X86.ptsToU8 (dptr + newLen) .full 0#8 ∗
              X86.ptsToUninit (dptr + BitVec.ofNat 64 (newLen.toNat + 1)) (lcap - newLen.toNat - 1) ∗
              block dptr lcap) ∗ heapPre)) ∗ _)
        (X86.Entails.trans (X86.sepConj_elim_left _ _)
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono hpack hheap)) (by sep_perm)))
    · -- Grow Long: jbe not taken → 0x1c hGrow
      have hltGrow : bs.length < newLen.toNat := by omega
      have hj1a := step_jcc_rel (cfg := cfg) (pc := base + 26#64) (disp := 11#64)
        (bs := [0x76#8, 0x0b#8]) (cc := .be) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      have hc1a_f : evalCond .be rb5.rflags = false := by
        dsimp only [rb5]; rw [evalCond_be_sub64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblt64]; exact decide_eq_false hShrink
      rw [hc1a_f] at hj1a; simp only [Bool.false_eq_true, ↓reduceIte] at hj1a
      refine step_bind hc1a hj1a (by sep_perm) ?_
      rw [show BitVec.ofNat 64 ([0x76#8, 0x0b#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
      refine X86.Reaches.mono_pre ?_
        (hGrow rb5 hltGrow hblt64
          (by rw [hreg5 .rdi (by decide) (by decide) (by decide), hrdi])
          (by dsimp only [rb5]; rw [readReg64_mk_flags, readReg64_writeReg64_eq])
          (by
            dsimp only [rb5, rb4, rb3]
            rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide),
              readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide),
              readReg8_of_agree hregs2, readReg8_writeReg64_ne _ _ (by decide), hrdl])
          (hreg5 .rsp (by decide) (by decide) (by decide)) hdf5
          (hreg5 .rbx (by decide) (by decide) (by decide))
          (hreg5 .rbp (by decide) (by decide) (by decide))
          (hreg5 .r12 (by decide) (by decide) (by decide))
          (hreg5 .r13 (by decide) (by decide) (by decide))
          (hreg5 .r14 (by decide) (by decide) (by decide))
          (hreg5 .r15 (by decide) (by decide) (by decide)))
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb5 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗
            (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗
              X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
              X86.ptsToU64 (strPtr + 16#64) .full dptr ∗
              X86.ptsTo dptr .full (bs ++ [0#8]) ∗
              X86.ptsToUninit (dptr + BitVec.ofNat 64 (bs.length + 1)) (lcap - (bs.length + 1)) ∗
              block dptr lcap) ∗ heapPre)
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
            (X86.Entails.trans (X86.pure_sepConj_intro_left ⟨heven, hge24, hlt, hdne, hva⟩ X86.Entails.rfl)
              (libcxxStringAt_of_long block strPtr bs lcap dptr))))))))

end

end VerifiedLibraries.LibcxxX86
