/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.Spec
public import VerifiedLibraries.MuslX86.Proofs.Exit
public import VerifiedLibraries.MuslX86.Proofs.CrtInit
public import VerifiedLibraries.MuslX86.Proofs.TlsInit
public import ProofLib.X86.Process.StaticCarve
import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import VerifiedLibraries.MuslX86.Proofs.Leaves
import VerifiedLibraries.MuslX86.Proofs.SyscallCp

/-!
# Musl x86-64 CRT Entry & Whole-Binary `ElfRunsTo` (`VerifiedLibraries.MuslX86.Proofs.CrtStart`)

Proves the complete stock musl 1.2.5 x86-64 startup chain:
1. `libc_start_main_terminates` (`__libc_start_main` → `__init_libc` → `libc_start_main_stage2`);
2. `start_c_terminates` (`_start_c` → `__libc_start_main`);
3. `start_terminates` (`_start` → `_start_c`);
4. `crt_elfRunsTo_of_carve_static` (whole-binary `X86.Process.ElfRunsTo` from static ELF carving,
   `__init_libc : FnSpecAt`, and `main : FnSpecAt`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open AsmCore.Process
open X86 X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

private theorem codeAt_atom_noReloc_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice sub : List (BitVec 8)} (hreal : codeAtomRealizesSlice atom pl slice = true)
    {off len : Nat} (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact codeAt_atom_slice_of_noReloc hreal hno hoff

private theorem bv64_toNat_sub_of_le {x : BitVec 64} {k : Nat} (hle : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have hlt := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk]; omega

private theorem bv64_sub_add_8 (x : BitVec 64) (k : Nat) :
    x - BitVec.ofNat 64 (k + 8) + 8#64 = x - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_and_neg16_of_mod16 {x : BitVec 64} (hmod : x.toNat % 16 = 0) :
    x &&& 0xfffffffffffffff0#64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  have hlow : ∀ j < 4, x.getLsbD j = false := by
    intro j hj
    rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : x.toNat / 2 ^ j % 2 = 0 := by
      match j, hj with
      | 0, _ => omega
      | 1, _ => omega
      | 2, _ => omega
      | 3, _ => omega
      | _ + 4, h => omega
    simp [hdiv]
  by_cases h4 : i < 4
  · rw [hlow i h4, Bool.false_and]
  · have hmask : ∀ k < 64, 4 ≤ k → (0xfffffffffffffff0#64).getLsbD k = true := by decide
    rw [hmask i hi (by omega), Bool.and_true]

private theorem truncate32_zeroExtend64 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
  simp [hi]

private theorem extractLsb'_truncate32 (v : BitVec 64) {k : Nat} (hk : k + 8 ≤ 32) :
    BitVec.extractLsb' k 8 v = BitVec.extractLsb' k 8 (v.truncate 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  change v.getLsbD (k + i) = (BitVec.setWidth 32 v).getLsbD (k + i)
  have h32 : k + i < 32 := by omega
  simp [h32]

private theorem ptsToU32_of_ptsToU64 {addr : BitVec 64} {q : Dfrac} {v : BitVec 64} :
    X86.ptsToU64 addr q v ⊢ X86.ptsToU32 addr q (v.truncate 32) := by
  have htake : (AsmCore.leBytes64 v).take 4 = AsmCore.leBytes32 (v.truncate 32) := by
    simp only [AsmCore.leBytes64, AsmCore.leBytes32, List.take_succ_cons, List.take_zero]
    rw [extractLsb'_truncate32 v (by omega), extractLsb'_truncate32 v (by omega),
      extractLsb'_truncate32 v (by omega), extractLsb'_truncate32 v (by omega)]
  change X86.ptsTo addr q (AsmCore.leBytes64 v) ⊢ X86.ptsTo addr q (AsmCore.leBytes32 (v.truncate 32))
  rw [X86.ptsTo_split (k := 4) (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64]), htake]
  exact X86.sepConj_elim_left _ _

/-! ## 1. Combined CRT Code Bundle -/

/-- Complete persistent code bundle for the stock musl x86-64 CRT startup & exit chain
    (`_start`, `_start_c`, `__libc_start_main`, `libc_start_main_stage2`, `__libc_start_init`,
    `_init`, `exit`, `__funcs_on_exit`/`__stdio_exit`/`_fini`, `__libc_exit_fini`, `_Exit`). -/
@[expose] def crtCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded startAtom pl ∗
  CodeAtomLoaded start_cAtom pl ∗
  CodeAtomLoaded libc_start_mainAtom pl ∗
  stage2CodeBundle pl

instance sepPersistent_crtCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (crtCodeBundle pl) := by
  unfold crtCodeBundle; infer_instance

/-! ## 2. `__libc_start_main` (`libc_start_mainAtom`) -/

/-- `__libc_start_main(main, argc, argv, ...)` calls `__init_libc(envp, argv[0])`, restores
    callee-saved registers, and tail-jumps to `libc_start_main_stage2`. -/
theorem libc_start_main_terminates
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {initCtx mainCtx : X86.SepProp} {initSpec mainSpec : FnSpec}
    {rb : X86Regs} {retAddr argv0 : BitVec 64} {cap : Nat}
    {post : BitVec 64 → X86.SepProp}
    (hpl : MuslX86CrtPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : Nat.max (Nat.max 144 (mainSpec.stackNeed + 48)) (initSpec.stackNeed + 48) ≤ cap)
    (hInitCc : initSpec.cc = sysv6Cc)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc") initCtx initSpec)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (rb.readReg64 .rdi) mainCtx mainSpec)
    (hInitPost : ∀ (rbInit : X86Regs) (rets : List Val),
      let argc32 := (rb.readReg64 .rsi).truncate 32
      let argcExt := argc32.signExtend 64
      let envp := rb.readReg64 .rdx + argcExt * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      initSpec.spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = rb.readReg64 .rdx ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 := (rb.readReg64 .rsi).truncate 32
      let argcExt := argc32.signExtend 64
      let envp := rb.readReg64 .rdx + argcExt * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = rb.readReg64 .rdx →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argc32 := (rb.readReg64 .rsi).truncate 32
    let argcExt := argc32.signExtend 64
    let envp := rb.readReg64 .rdx + argcExt * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_mainAtomId)
      (CodeAtomLoaded libc_start_mainAtom pl ∗ stage2CodeBundle pl ∗
        initCtx ∗ mainCtx ∗ tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rdx) .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit))
      post := by
  intro argc32 argcExt envp
  have hcap144 : 144 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hcap)
  have hcapMain : mainSpec.stackNeed + 48 ≤ cap :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hcap)
  have hcapInit : initSpec.stackNeed + 48 ≤ cap := Nat.le_trans (Nat.le_max_right _ _) hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr libc_start_mainAtom.id
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_start_mainAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  change X86.Reaches _ _ (X86.codeAt base slice ∗ _) _
  have hb := codeAtomRealizesSlice_bounds hreal
  have h61 : slice.length = 61 := hb.1
  have hsimple : ∀ r' ∈ libc_start_mainAtom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by
    intro r' hr'; simp [libc_start_mainAtom] at hr'
    rcases hr' with rfl | rfl <;> decide
  have hInitPc : (base + BitVec.ofNat 64 35) + (X86.Obj.word32OfBytesLE slice 31).signExtend 64 =
      pl.symAddr "__init_libc" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1f, kind := .plt32, target := .sym "__init_libc" false, addend := -4 })
      (by simp [libc_start_mainAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_start_mainAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.init_libc_def 35
    simpa [base, LinkPlacement.targetBase] using h
  obtain ⟨i0, i1, i2, i3, hIBs, hIW⟩ := slice_word32_take4 (slice := slice) (off := 31) (by omega)
  obtain ⟨s0, s1, s2, s3, hSt2Bs, hSt2Val⟩ :=
    codeAtomRealizesSlice_abs32_val hreal hsimple
      (r := { offset := 0x24, kind := .abs32, target := .atom libc_start_main_stage2AtomId 0, addend := 0 })
      (by simp [libc_start_mainAtom]) rfl rfl rfl
  have hSt2Eq : (X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).zeroExtend 64 =
      pl.atomAddr libc_start_main_stage2AtomId := by
    simpa [LinkPlacement.targetBase, BitVec.add_zero] using hSt2Val
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x41#8, 0x57#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 2) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x41#8, 0x56#8] :=
    codeAt_atom_noReloc_eq hreal (off := 6) (len := 2) (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0x53#8] :=
    codeAt_atom_noReloc_eq hreal (off := 8) (len := 1) (by decide) (by decide) (by decide)
  have hc9 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x50#8] :=
    codeAt_atom_noReloc_eq hreal (off := 9) (len := 1) (by decide) (by decide) (by decide)
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 10#64) [0x48#8, 0x89#8, 0xd3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 10) (len := 3) (by decide) (by decide) (by decide)
  have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [0x49#8, 0x89#8, 0xfe#8] :=
    codeAt_atom_noReloc_eq hreal (off := 13) (len := 3) (by decide) (by decide) (by decide)
  have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x4c#8, 0x63#8, 0xfe#8] :=
    codeAt_atom_noReloc_eq hreal (off := 16) (len := 3) (by decide) (by decide) (by decide)
  have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 19#64) [0x4a#8, 0x8d#8, 0x3c#8, 0xfa#8] :=
    codeAt_atom_noReloc_eq hreal (off := 19) (len := 4) (by decide) (by decide) (by decide)
  have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x48#8, 0x83#8, 0xc7#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 23) (len := 4) (by decide) (by decide) (by decide)
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0x48#8, 0x8b#8, 0x32#8] :=
    codeAt_atom_noReloc_eq hreal (off := 27) (len := 3) (by decide) (by decide) (by decide)
  have hc30 : X86.codeAt base slice ⊢ X86.codeAt (base + 30#64) [0xe8#8, i0, i1, i2, i3] := by
    have h := codeAt_atom_subslice hreal (off := 30) (len := 5) (by decide)
    have hsplit : (slice.drop 30).take 5 = (slice.drop 30).take 1 ++ (slice.drop 31).take 4 := list_take_split slice 30 1 4
    have hop : (slice.drop 30).take 1 = [0xe8#8] := by
      simpa [libc_start_mainAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 30) (len := 1) (by decide)
    rw [hsplit, hop, hIBs] at h; simpa [base] using h
  have hc35 : X86.codeAt base slice ⊢ X86.codeAt (base + 35#64) [0xb8#8, s0, s1, s2, s3] := by
    have h := codeAt_atom_subslice hreal (off := 35) (len := 5) (by decide)
    have hsplit : (slice.drop 35).take 5 = (slice.drop 35).take 1 ++ (slice.drop 36).take 4 := list_take_split slice 35 1 4
    have hop : (slice.drop 35).take 1 = [0xb8#8] := by
      simpa [libc_start_mainAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 35) (len := 1) (by decide)
    rw [hsplit, hop, hSt2Bs] at h; simpa [base] using h
  have hc40 : X86.codeAt base slice ⊢ X86.codeAt (base + 40#64) [0x4c#8, 0x89#8, 0xf7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 40) (len := 3) (by decide) (by decide) (by decide)
  have hc43 : X86.codeAt base slice ⊢ X86.codeAt (base + 43#64) [0x44#8, 0x89#8, 0xfe#8] :=
    codeAt_atom_noReloc_eq hreal (off := 43) (len := 3) (by decide) (by decide) (by decide)
  have hc46 : X86.codeAt base slice ⊢ X86.codeAt (base + 46#64) [0x48#8, 0x89#8, 0xda#8] :=
    codeAt_atom_noReloc_eq hreal (off := 46) (len := 3) (by decide) (by decide) (by decide)
  have hc49 : X86.codeAt base slice ⊢ X86.codeAt (base + 49#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 49) (len := 4) (by decide) (by decide) (by decide)
  have hc53 : X86.codeAt base slice ⊢ X86.codeAt (base + 53#64) [0x5b#8] :=
    codeAt_atom_noReloc_eq hreal (off := 53) (len := 1) (by decide) (by decide) (by decide)
  have hc54 : X86.codeAt base slice ⊢ X86.codeAt (base + 54#64) [0x41#8, 0x5e#8] :=
    codeAt_atom_noReloc_eq hreal (off := 54) (len := 2) (by decide) (by decide) (by decide)
  have hc56 : X86.codeAt base slice ⊢ X86.codeAt (base + 56#64) [0x41#8, 0x5f#8] :=
    codeAt_atom_noReloc_eq hreal (off := 56) (len := 2) (by decide) (by decide) (by decide)
  have hc58 : X86.codeAt base slice ⊢ X86.codeAt (base + 58#64) [0x5d#8] :=
    codeAt_atom_noReloc_eq hreal (off := 58) (len := 1) (by decide) (by decide) (by decide)
  have hc59 : X86.codeAt base slice ⊢ X86.codeAt (base + 59#64) [0xff#8, 0xe0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 59) (len := 2) (by decide) (by decide) (by decide)
  -- Split 5 push slots (40 bytes)
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  let rsp5 := rsp - 40#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64) (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64 - 8#64) (cap - 8 - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8 - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  have hr5 : rsp4 - 8#64 = rsp5 := bv64_sub_sub_8 rsp 32
  rw [hr2, hr3, hr4, hr5]
  -- 0..9: prologue pushes
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp rsp1
  refine step_bind hc1 (step_mov64_eq (cfg := cfg) (pc := base + 1#64) (pcNext := base + 4#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hs4 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x41#8, 0x57#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r15)) := by
    have hr : rb2.readReg64 .rsp = rsp1 := rfl
    have hr15 : rb2.readReg64 .r15 = rb.readReg64 .r15 := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 4#64) (bs := [0x41#8, 0x57#8]) (src := .r15)
      (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr2, hr15] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc4 hs4 (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp rsp3
  have hs6 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0x41#8, 0x56#8] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .r14)) := by
    have hr : rb3.readReg64 .rsp = rsp2 := rfl
    have hr14 : rb3.readReg64 .r14 = rb.readReg64 .r14 := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 6#64) (bs := [0x41#8, 0x56#8]) (src := .r14)
      (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr3, hr14] at h; simpa [rb4, bv64_add_ofNat] using h
  refine step_bind hc6 hs6 (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rsp rsp4
  have hs8 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0x53#8] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = base + 9#64⌝ ∗ X86.regsOwn rb5 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx)) := by
    have hr : rb4.readReg64 .rsp = rsp3 := rfl
    have hrbx : rb4.readReg64 .rbx = rb.readReg64 .rbx := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 8#64) (bs := [0x53#8]) (src := .rbx)
      (rb := rb4) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr4, hrbx] at h; simpa [rb5, bv64_add_ofNat] using h
  refine step_bind hc8 hs8 (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rsp rsp5
  have hs9 : X86.Reaches cfg (base + 9#64)
      (X86.codeAt (base + 9#64) [0x50#8] ∗ X86.regsOwn rb5 ∗ X86.ptsToUninit rsp5 8)
      (fun pc' => ⌜pc' = base + 10#64⌝ ∗ X86.regsOwn rb6 ∗ X86.ptsToU64 rsp5 .full (rb.readReg64 .rax)) := by
    have hr : rb5.readReg64 .rsp = rsp4 := rfl
    have hrax : rb5.readReg64 .rax = rb.readReg64 .rax := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 9#64) (bs := [0x50#8]) (src := .rax)
      (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr5, hrax] at h; simpa [rb6, bv64_add_ofNat] using h
  refine step_bind hc9 hs9 (by sep_perm) ?_
  -- 10..27: compute envp in rdi and argv[0] in rsi
  let rb7 := rb6.writeReg64 .rbx (rb.readReg64 .rdx)
  refine step_bind hc10 (step_mov64_eq (cfg := cfg) (pc := base + 10#64) (pcNext := base + 13#64)
    (bs := [0x48#8, 0x89#8, 0xd3#8]) (dst := .rbx) (src := .rdx) (rb := rb6) (rb' := rb7)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _)
    (by simp only [rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    rfl) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .r14 (rb.readReg64 .rdi)
  refine step_bind hc13 (step_mov64_eq (cfg := cfg) (pc := base + 13#64) (pcNext := base + 16#64)
    (bs := [0x49#8, 0x89#8, 0xfe#8]) (dst := .r14) (src := .rdi) (rb := rb7) (rb' := rb8)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _)
    (by simp only [rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    rfl) (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .r15 argcExt
  have hs16 : X86.Reaches cfg (base + 16#64)
      (X86.codeAt (base + 16#64) [0x4c#8, 0x63#8, 0xfe#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 19#64⌝ ∗ X86.regsOwn rb9) := by
    have hr : rb8.readReg64 .rsi = rb.readReg64 .rsi := by
      simp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 16#64) (bs := [0x4c#8, 0x63#8, 0xfe#8])
      (dst := .r15) (src := .rsi) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
    rw [hr] at h; simpa [rb9, argcExt, argc32, bv64_add_ofNat] using h
  refine step_bind hc16 hs16 (by sep_perm) ?_
  let rb10 := rb9.writeReg64 .rdi (rb.readReg64 .rdx + argcExt * 8#64)
  have hs19 : X86.Reaches cfg (base + 19#64)
      (X86.codeAt (base + 19#64) [0x4a#8, 0x8d#8, 0x3c#8, 0xfa#8] ∗ X86.regsOwn rb9)
      (fun pc' => ⌜pc' = base + 23#64⌝ ∗ X86.regsOwn rb10) := by
    have h := step_lea_sib8 (cfg := cfg) (pc := base + 19#64) (disp := 0#64)
      (bs := [0x4a#8, 0x8d#8, 0x3c#8, 0xfa#8]) (dst := .rdi) (base := .rdx) (idx := .r15)
      (rb := rb9) (hext _) (by decide) (by decide) (by decide)
    have hrdx : rb9.readReg64 .rdx = rb.readReg64 .rdx := by
      simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have hr15 : rb9.readReg64 .r15 = argcExt := readReg64_writeReg64_self _ _ _
    rw [hrdx, hr15, BitVec.add_zero, bv64_shl3_eq_mul8] at h; simpa [rb10, bv64_add_ofNat] using h
  refine step_bind hc19 hs19 (by sep_perm) ?_
  let rb11 := (rb10.writeReg64 .rdi envp).setRFlags
    (computeAdd .Q64 (rb.readReg64 .rdx + argcExt * 8#64) 8#64 false rb10.rflags.df).2
  have hs23 : X86.Reaches cfg (base + 23#64)
      (X86.codeAt (base + 23#64) [0x48#8, 0x83#8, 0xc7#8, 0x08#8] ∗ X86.regsOwn rb10)
      (fun pc' => ⌜pc' = base + 27#64⌝ ∗ X86.regsOwn rb11) := by
    have hrdi : rb10.readReg64 .rdi = rb.readReg64 .rdx + argcExt * 8#64 := readReg64_writeReg64_self _ _ _
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 23#64) (bs := [0x48#8, 0x83#8, 0xc7#8, 0x08#8])
      (imm := 8#64) (r := .rdi) (rb := rb10) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi] at h; simpa [rb11, envp, bv64_add_ofNat] using h
  refine step_bind hc23 hs23 (by sep_perm) ?_
  let rb12 := rb11.writeReg64 .rsi argv0
  have hs27 : X86.Reaches cfg (base + 27#64)
      (X86.codeAt (base + 27#64) [0x48#8, 0x8b#8, 0x32#8] ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (rb.readReg64 .rdx) .discarded argv0)
      (fun pc' => ⌜pc' = base + 30#64⌝ ∗ X86.regsOwn rb12 ∗
        X86.ptsToU64 (rb.readReg64 .rdx) .discarded argv0) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 27#64) (disp := 0#64)
      (bs := [0x48#8, 0x8b#8, 0x32#8]) (dst := .rsi) (base := .rdx) (rb := rb11)
      (q := .discarded) (v := argv0) (hext _) (by decide) (by decide) (by decide)
    have haddr : rb11.readReg64 .rdx + 0#64 = rb.readReg64 .rdx := by
      rw [BitVec.add_zero]
      simp only [rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags,
        readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [haddr] at h; simpa [rb12, bv64_add_ofNat] using h
  refine step_bind hc27 hs27 (by sep_perm) ?_
  -- 30: call __init_libc(envp, argv0)
  have hAlign5 : X86.rspAligned16 rsp5 :=
    X86.rspAlignedEntry_sub_frame halign (by decide) (by omega)
  have hRsp5Ge : 8 ≤ rsp5.toNat := by
    dsimp only [rsp5]; rw [bv64_toNat_sub_of_le (by omega)]; omega
  have hdf12 : rb12.rflags.df = false := by
    simpa [rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, computeAdd,
      X86Regs.writeReg64, X86Regs.setRFlags] using hdf
  have hrsp12 : rb12.readReg64 .rsp = rsp5 := by
    simp only [rb12, rb11, rb10, rb9, rb8, rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hrdi12 : rb12.readReg64 .rdi = envp := by
    simp only [rb12, rb11, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hrsi12 : rb12.readReg64 .rsi = argv0 := readReg64_writeReg64_self _ _ _
  have hCallInit := FnSpecAt.call_rel (runCfg := cfg) (pc := base + 30#64)
    (disp := (X86.Obj.word32OfBytesLE [i0, i1, i2, i3] 0).signExtend 64)
    (bs := [0xe8#8, i0, i1, i2, i3]) (ctx := initCtx) (fnSpec := initSpec)
    (rb := rb12) (cap := cap - 8 - 8 - 8 - 8 - 8)
    (hext _) (by simp) (by simp) (decode_callRel_5 i0 i1 i2 i3)
    (hInitCc ▸ rsp_not_in_sysv6Cc_argLocs) (hrsp12 ▸ hAlign5) (hrsp12 ▸ hRsp5Ge) hdf12 (by omega)
    (by
      have htgt : base + 30#64 + BitVec.ofNat 64 [0xe8#8, i0, i1, i2, i3].length +
          (X86.Obj.word32OfBytesLE [i0, i1, i2, i3] 0).signExtend 64 = pl.symAddr "__init_libc" := by
        simp only [List.length_cons, List.length_nil, hIW, bv64_add_ofNat]; exact hInitPc
      rw [htgt]; exact hInit)
  rw [hrsp12, hInitCc] at hCallInit
  have hpc35 : base + 30#64 + BitVec.ofNat 64 [0xe8#8, i0, i1, i2, i3].length = base + 35#64 := by
    simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
  rw [hpc35] at hCallInit
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∀ₛ rbInit : X86Regs,
            ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
            initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit)) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (elim_sepForall_pure_wand rb12 ⟨hrdi12, hrsi12⟩)) ?_
  refine step_bind_exists_pure hc30 hCallInit (by sep_perm) fun rb13 ⟨hrsp13, hpres13⟩ => ?_
  have hloc13 := hpres13.sysv_gprs lookup_sysv6Cc
  have hrbx13 : rb13.readReg64 .rbx = rb.readReg64 .rdx := by
    rw [hloc13.1]
    simp only [rb12, rb11, rb10, rb9, rb8, rb7, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr14_13 : rb13.readReg64 .r14 = rb.readReg64 .rdi := by
    rw [hloc13.2.2.2.2.1]
    simp only [rb12, rb11, rb10, rb9, rb8, rb7, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr15_13 : rb13.readReg64 .r15 = argcExt := by
    rw [hloc13.2.2.2.2.2]
    simp only [rb12, rb11, rb10, rb9, rb8, rb7, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hdf13 : rb13.rflags.df = false := hpres13.2.1.trans hdf12
  -- 35: mov eax, libc_start_main_stage2
  let st2Addr := pl.atomAddr libc_start_main_stage2AtomId
  let rb14 := rb13.writeReg64 .rax st2Addr
  have hs35 : X86.Reaches cfg (base + 35#64)
      (X86.codeAt (base + 35#64) [0xb8#8, s0, s1, s2, s3] ∗ X86.regsOwn rb13)
      (fun pc' => ⌜pc' = base + 40#64⌝ ∗ X86.regsOwn rb14) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 35#64) (dst := .rax) (rb := rb13)
      (hext _) (by simp) (by simp) (decode_mov_eax_imm32 s0 s1 s2 s3)
    have ht : (((X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).zeroExtend 64).truncate 32).zeroExtend 64 = st2Addr := by
      rw [truncate32_zeroExtend64]; exact hSt2Eq
    rw [ht] at h; simpa [rb14, bv64_add_ofNat] using h
  refine step_bind hc35 hs35 (by sep_perm) ?_
  -- 40: mov rdi, r14; 43: mov esi, r15d; 46: mov rdx, rbx
  let rb15 := rb14.writeReg64 .rdi (rb.readReg64 .rdi)
  refine step_bind hc40 (step_mov64_eq (cfg := cfg) (pc := base + 40#64) (pcNext := base + 43#64)
    (bs := [0x4c#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .r14) (rb := rb14) (rb' := rb15)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hr14_13 rfl) (by sep_perm) ?_
  let rb16 := rb15.writeReg64 .rsi (argc32.zeroExtend 64)
  have hs43 : X86.Reaches cfg (base + 43#64)
      (X86.codeAt (base + 43#64) [0x44#8, 0x89#8, 0xfe#8] ∗ X86.regsOwn rb15)
      (fun pc' => ⌜pc' = base + 46#64⌝ ∗ X86.regsOwn rb16) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 43#64) (bs := [0x44#8, 0x89#8, 0xfe#8])
      (dst := .rsi) (src := .r15) (rb := rb15) (hext _) (by decide) (by decide) (by decide)
    have hr : rb15.readReg64 .r15 = argcExt := hr15_13
    rw [hr, truncate32_signExtend64] at h; simpa [rb16, bv64_add_ofNat] using h
  refine step_bind hc43 hs43 (by sep_perm) ?_
  let rb17 := rb16.writeReg64 .rdx (rb.readReg64 .rdx)
  refine step_bind hc46 (step_mov64_eq (cfg := cfg) (pc := base + 46#64) (pcNext := base + 49#64)
    (bs := [0x48#8, 0x89#8, 0xda#8]) (dst := .rdx) (src := .rbx) (rb := rb16) (rb' := rb17)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hrbx13 rfl) (by sep_perm) ?_
  -- 49..58: epilogue (add rsp, 8; pop rbx, r14, r15, rbp) + reclaim all 5 stack slots
  let rb18 := (rb17.writeReg64 .rsp rsp4).setRFlags (computeAdd .Q64 rsp5 8#64 false rb17.rflags.df).2
  have hs49 : X86.Reaches cfg (base + 49#64)
      (X86.codeAt (base + 49#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb17)
      (fun pc' => ⌜pc' = base + 53#64⌝ ∗ X86.regsOwn rb18) := by
    have hr17 : rb17.readReg64 .rsp = rsp5 := hrsp13
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 49#64) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
      (imm := 8#64) (r := .rsp) (rb := rb17) (hext _) (by decide) (by decide) (by decide)
    rw [hr17, bv64_sub_add_8 rsp 32] at h; simpa [rb18, rsp4, bv64_add_ofNat] using h
  refine step_bind hc49 hs49 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp4) (v := rb.readReg64 .rax) (cap := cap - 8 - 8 - 8 - 8)
    (by omega) (by omega) (by rw [hr5]; sep_perm) ?_
  let rb19 := (rb18.writeReg64 .rsp rsp3).writeReg64 .rbx (rb.readReg64 .rbx)
  have hs53 : X86.Reaches cfg (base + 53#64)
      (X86.codeAt (base + 53#64) [0x5b#8] ∗ X86.regsOwn rb18 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx))
      (fun pc' => ⌜pc' = base + 54#64⌝ ∗ X86.regsOwn rb19 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx)) := by
    have hr18 : rb18.readReg64 .rsp = rsp4 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 53#64) (bs := [0x5b#8]) (dst := .rbx)
      (rb := rb18) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hr18, bv64_sub_add_8 rsp 24] at h; simpa [rb19, rsp3, bv64_add_ofNat] using h
  refine step_bind hc53 hs53 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp3) (v := rb.readReg64 .rbx) (cap := cap - 8 - 8 - 8)
    (by omega) (by omega) (by rw [hr4]; sep_perm) ?_
  let rb20 := (rb19.writeReg64 .rsp rsp2).writeReg64 .r14 (rb.readReg64 .r14)
  have hs54 : X86.Reaches cfg (base + 54#64)
      (X86.codeAt (base + 54#64) [0x41#8, 0x5e#8] ∗ X86.regsOwn rb19 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .r14))
      (fun pc' => ⌜pc' = base + 56#64⌝ ∗ X86.regsOwn rb20 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .r14)) := by
    have hr19 : rb19.readReg64 .rsp = rsp3 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 54#64) (bs := [0x41#8, 0x5e#8]) (dst := .r14)
      (rb := rb19) (q := .full) (v := rb.readReg64 .r14) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hr19, bv64_sub_add_8 rsp 16] at h; simpa [rb20, rsp2, bv64_add_ofNat] using h
  refine step_bind hc54 hs54 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp2) (v := rb.readReg64 .r14) (cap := cap - 8 - 8)
    (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  let rb21 := (rb20.writeReg64 .rsp rsp1).writeReg64 .r15 (rb.readReg64 .r15)
  have hs56 : X86.Reaches cfg (base + 56#64)
      (X86.codeAt (base + 56#64) [0x41#8, 0x5f#8] ∗ X86.regsOwn rb20 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r15))
      (fun pc' => ⌜pc' = base + 58#64⌝ ∗ X86.regsOwn rb21 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r15)) := by
    have hr20 : rb20.readReg64 .rsp = rsp2 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 56#64) (bs := [0x41#8, 0x5f#8]) (dst := .r15)
      (rb := rb20) (q := .full) (v := rb.readReg64 .r15) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hr20, bv64_sub_add_8 rsp 8] at h; simpa [rb21, rsp1, bv64_add_ofNat] using h
  refine step_bind hc56 hs56 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .r15) (cap := cap - 8)
    (by omega) (by omega) (by rw [hr2]; sep_perm) ?_
  let rb22 := (rb21.writeReg64 .rsp rsp).writeReg64 .rbp (rb.readReg64 .rbp)
  have hs58 : X86.Reaches cfg (base + 58#64)
      (X86.codeAt (base + 58#64) [0x5d#8] ∗ X86.regsOwn rb21 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 59#64⌝ ∗ X86.regsOwn rb22 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have hr21 : rb21.readReg64 .rsp = rsp1 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 58#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb21) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hr21, BitVec.sub_add_cancel] at h; simpa [rb22, bv64_add_ofNat] using h
  refine step_bind hc58 hs58 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap)
    (by omega) h264 (by sep_perm) ?_
  -- 59: jmp *%rax -> libc_start_main_stage2
  have hs59 : X86.Reaches cfg (base + 59#64)
      (X86.codeAt (base + 59#64) [0xff#8, 0xe0#8] ∗ X86.regsOwn rb22)
      (fun pc' => ⌜pc' = st2Addr⌝ ∗ X86.regsOwn rb22) := by
    have hrax22 : rb22.readReg64 .rax = st2Addr := by
      simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, rb14, readReg64_setRFlags,
        readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have h := step_jmp_reg64 (cfg := cfg) (pc := base + 59#64) (bs := [0xff#8, 0xe0#8])
      (r := .rax) (rb := rb22) (hext _) (by decide) (by decide) (by decide)
    rw [hrax22] at h; exact h
  refine step_bind hc59 hs59 (by sep_perm) ?_
  -- Transfer via `hInitPost` into `libc_start_main_stage2_terminates`!
  have hrsp22 : rb22.readReg64 .rsp = rsp := by
    simp only [rb22, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hrdi22 : rb22.readReg64 .rdi = rb.readReg64 .rdi := by
    simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags,
      readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hrsi22 : (rb22.readReg64 .rsi).truncate 32 = argc32 := by
    have : rb22.readReg64 .rsi = argc32.zeroExtend 64 := by
      simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, readReg64_setRFlags,
        readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [this]; exact truncate32_zeroExtend64 argc32
  have hrdx22 : rb22.readReg64 .rdx = rb.readReg64 .rdx := by
    simp only [rb22, rb21, rb20, rb19, rb18, rb17, readReg64_setRFlags,
      readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hdf22 : rb22.rflags.df = false := by
    simpa [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, rb14, computeAdd, X86Regs.writeReg64,
      X86Regs.setRFlags] using hdf13
  have hSt2 := libc_start_main_stage2_terminates (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (mainCtx := mainCtx) (mainSpec := mainSpec) (rb := rb22) (retAddr := retAddr) (cap := cap)
    (post := post)
    hpl (hrsp22 ▸ halign) hdf22 (Nat.max_le.mpr ⟨hcap144, hcapMain⟩) hMainCc (hrdi22.symm ▸ hMain)
    (fun rbM retCode h1 h2 h3 => by
      rw [hrsi22] at h1 h3; rw [hrdx22] at h2 h3
      exact hMainPost rbM retCode h1 h2 h3)
  dsimp only at hSt2
  rw [hrsp22, hrsi22, hrdx22] at hSt2
  refine X86.Reaches.mono_pre ?_ hSt2
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((stage2CodeBundle pl ∗ mainCtx ∗ X86.regsOwn rb22 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗
        initSpec.spec.post (readCallConvArgs sysv6Cc rb12) (readCallConvRets sysv6Cc rb13)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (hInitPost rb12 (readCallConvRets sysv6Cc rb13) hrdi12 hrsi12)))))) ?_
  sep_perm

/-! ## 3. `_start_c` (`start_cAtom`) & `_start` (`startAtom`) -/

/-- `_start_c(p)` loads `argc = *(uint32_t*)p` and `argv = p + 8`, loads `main`/`_init`/`_fini`,
    and tail-calls `__libc_start_main`. -/
theorem start_c_terminates
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {initCtx mainCtx : X86.SepProp} {initSpec mainSpec : FnSpec}
    {rb : X86Regs} {retAddr argv0 : BitVec 64} {argc32 : BitVec 32} {cap : Nat}
    {post : BitVec 64 → X86.SepProp}
    (hpl : MuslX86CrtPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : Nat.max (Nat.max 144 (mainSpec.stackNeed + 48)) (initSpec.stackNeed + 48) ≤ cap)
    (hInitCc : initSpec.cc = sysv6Cc)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc") initCtx initSpec)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hInitPost : ∀ (rbInit : X86Regs) (rets : List Val),
      let argv := rb.readReg64 .rdi + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      initSpec.spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argv := rb.readReg64 .rdi + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argv := rb.readReg64 .rdi + 8#64
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr start_cAtomId)
      (CodeAtomLoaded start_cAtom pl ∗ CodeAtomLoaded libc_start_mainAtom pl ∗ stage2CodeBundle pl ∗
        initCtx ∗ mainCtx ∗ tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU32 (rb.readReg64 .rdi) .discarded argc32 ∗
        X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit))
      post := by
  intro argv envp
  have hcap144 : 144 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hcap)
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr start_cAtom.id
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  change X86.Reaches _ _ (X86.codeAt base slice ∗ _) _
  have hb := codeAtomRealizesSlice_bounds hreal
  have h35 : slice.length = 35 := hb.1
  have hsimple : ∀ r' ∈ start_cAtom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by
    intro r' hr'; simp [start_cAtom] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m0, m1, m2, m3, hMainBs, hMainVal⟩ :=
    codeAtomRealizesSlice_abs32_val hreal hsimple
      (r := { offset := 0xb, kind := .abs32, target := .sym "main" false, addend := 0 })
      (by simp [start_cAtom]) rfl hpl.main_def rfl
  obtain ⟨i0, i1, i2, i3, hInitBs, _⟩ :=
    codeAtomRealizesSlice_abs32_val hreal hsimple
      (r := { offset := 0x10, kind := .abs32, target := .sym "_init" true, addend := 0 })
      (by simp [start_cAtom]) rfl hpl.init_def rfl
  obtain ⟨f0, f1, f2, f3, hFiniBs, _⟩ :=
    codeAtomRealizesSlice_abs32_val hreal hsimple
      (r := { offset := 0x16, kind := .abs32, target := .sym "_fini" true, addend := 0 })
      (by simp [start_cAtom]) rfl hpl.fini_def rfl
  have hLsmPc : (base + BitVec.ofNat 64 35) + (X86.Obj.word32OfBytesLE slice 31).signExtend 64 =
      pl.atomAddr libc_start_mainAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1f, kind := .plt32, target := .sym "__libc_start_main" false, addend := -4 })
      (by simp [start_cAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [start_cAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.libc_start_main_def 35
    simpa [base, LinkPlacement.targetBase, hpl.libc_start_main_addr] using h
  obtain ⟨l0, l1, l2, l3, hLsmBs, hLsmW⟩ := slice_word32_take4 (slice := slice) (off := 31) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x8b#8, 0x37#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 2) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x48#8, 0x8d#8, 0x57#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 6) (len := 4) (by decide) (by decide) (by decide)
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 10#64) [0xbf#8, m0, m1, m2, m3] := by
    have h := codeAt_atom_subslice hreal (off := 10) (len := 5) (by decide)
    have hsplit : (slice.drop 10).take 5 = (slice.drop 10).take 1 ++ (slice.drop 11).take 4 := list_take_split slice 10 1 4
    have hop : (slice.drop 10).take 1 = [0xbf#8] := by
      simpa [start_cAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 10) (len := 1) (by decide)
    rw [hsplit, hop, hMainBs] at h; simpa [base] using h
  have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0xb9#8, i0, i1, i2, i3] := by
    have h := codeAt_atom_subslice hreal (off := 15) (len := 5) (by decide)
    have hsplit : (slice.drop 15).take 5 = (slice.drop 15).take 1 ++ (slice.drop 16).take 4 := list_take_split slice 15 1 4
    have hop : (slice.drop 15).take 1 = [0xb9#8] := by
      simpa [start_cAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 15) (len := 1) (by decide)
    rw [hsplit, hop, hInitBs] at h; simpa [base] using h
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0x41#8, 0xb8#8, f0, f1, f2, f3] := by
    have h := codeAt_atom_subslice hreal (off := 20) (len := 6) (by decide)
    have hsplit : (slice.drop 20).take 6 = (slice.drop 20).take 2 ++ (slice.drop 22).take 4 := list_take_split slice 20 2 4
    have hop : (slice.drop 20).take 2 = [0x41#8, 0xb8#8] := by
      simpa [start_cAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 20) (len := 2) (by decide)
    rw [hsplit, hop, hFiniBs] at h; simpa [base] using h
  have hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0x45#8, 0x31#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq hreal (off := 26) (len := 3) (by decide) (by decide) (by decide)
  have hc29 : X86.codeAt base slice ⊢ X86.codeAt (base + 29#64) [0x5d#8] :=
    codeAt_atom_noReloc_eq hreal (off := 29) (len := 1) (by decide) (by decide) (by decide)
  have hc30 : X86.codeAt base slice ⊢ X86.codeAt (base + 30#64) [0xe9#8, l0, l1, l2, l3] := by
    have h := codeAt_atom_subslice hreal (off := 30) (len := 5) (by decide)
    have hsplit : (slice.drop 30).take 5 = (slice.drop 30).take 1 ++ (slice.drop 31).take 4 := list_take_split slice 30 1 4
    have hop : (slice.drop 30).take 1 = [0xe9#8] := by
      simpa [start_cAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 30) (len := 1) (by decide)
    rw [hsplit, hop, hLsmBs] at h; simpa [base] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_cap fun h264 => ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  -- 0: push rbp; 1: mov rbp, rsp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp rsp1
  refine step_bind hc1 (step_mov64_eq (cfg := cfg) (pc := base + 1#64) (pcNext := base + 4#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 4: mov esi, [rdi]
  let rb3 := rb2.writeReg64 .rsi (argc32.zeroExtend 64)
  have hs4 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x8b#8, 0x37#8] ∗ X86.regsOwn rb2 ∗
        X86.ptsToU32 (rb.readReg64 .rdi) .discarded argc32)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ X86.regsOwn rb3 ∗
        X86.ptsToU32 (rb.readReg64 .rdi) .discarded argc32) := by
    have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 4#64) (disp := 0#64)
      (bs := [0x8b#8, 0x37#8]) (dst := .rsi) (base := .rdi) (rb := rb2)
      (q := .discarded) (v := argc32) (hext _) (by decide) (by decide) (by decide)
    have haddr : rb2.readReg64 .rdi + 0#64 = rb.readReg64 .rdi := BitVec.add_zero _
    dsimp only at h; rw [haddr] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc4 hs4 (by sep_perm) ?_
  -- 6: lea rdx, [rdi + 8]
  let rb4 := rb3.writeReg64 .rdx argv
  have hs6 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0x48#8, 0x8d#8, 0x57#8, 0x08#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 10#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 6#64) (disp := 8#64)
      (bs := [0x48#8, 0x8d#8, 0x57#8, 0x08#8]) (dst := .rdx) (base := .rdi) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    have hr : rb3.readReg64 .rdi = rb.readReg64 .rdi := rfl
    rw [hr] at h; simpa [rb4, argv, bv64_add_ofNat] using h
  refine step_bind hc6 hs6 (by sep_perm) ?_
  -- 10: mov edi, main; 15: mov ecx, _init; 20: mov r8d, _fini
  let rb5 := rb4.writeReg64 .rdi (pl.symAddr "main")
  have hs10 : X86.Reaches cfg (base + 10#64)
      (X86.codeAt (base + 10#64) [0xbf#8, m0, m1, m2, m3] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 15#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 10#64) (dst := .rdi) (rb := rb4)
      (hext _) (by simp) (by simp) (decode_mov_edi_imm32 m0 m1 m2 m3)
    have ht : (((X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).zeroExtend 64).truncate 32).zeroExtend 64 =
        pl.symAddr "main" := by
      rw [truncate32_zeroExtend64]; simpa [LinkPlacement.targetBase] using hMainVal
    rw [ht] at h; simpa [rb5, bv64_add_ofNat] using h
  refine step_bind hc10 hs10 (by sep_perm) ?_
  let initImm := (((X86.Obj.word32OfBytesLE [i0, i1, i2, i3] 0).zeroExtend 64).truncate 32).zeroExtend 64
  let rb6 := rb5.writeReg64 .rcx initImm
  have hs15 : X86.Reaches cfg (base + 15#64)
      (X86.codeAt (base + 15#64) [0xb9#8, i0, i1, i2, i3] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 20#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 15#64) (dst := .rcx) (rb := rb5)
      (hext _) (by simp) (by simp) (decode_mov_ecx_imm32 i0 i1 i2 i3)
    simpa [rb6, initImm, bv64_add_ofNat] using h
  refine step_bind hc15 hs15 (by sep_perm) ?_
  let finiImm := (((X86.Obj.word32OfBytesLE [f0, f1, f2, f3] 0).zeroExtend 64).truncate 32).zeroExtend 64
  let rb7 := rb6.writeReg64 .r8 finiImm
  have hs20 : X86.Reaches cfg (base + 20#64)
      (X86.codeAt (base + 20#64) [0x41#8, 0xb8#8, f0, f1, f2, f3] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 26#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 20#64) (dst := .r8) (rb := rb6)
      (hext _) (by simp) (by simp) (decode_mov_r8d_imm32 f0 f1 f2 f3)
    simpa [rb7, finiImm, bv64_add_ofNat] using h
  refine step_bind hc20 hs20 (by sep_perm) ?_
  -- 26: xor r9d, r9d
  let rb8Base := (rb7.writeReg64 .r9 0#64).setRFlags (computeLogicFlags .D32 0#64 rb7.rflags.df).1
  refine step_bind_exists_pure hc26 (show X86.Reaches cfg (base + 26#64)
      (X86.codeAt (base + 26#64) [0x45#8, 0x31#8, 0xc9#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 29#64⌝ ∗
        ∃ₛ rb8 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb8Base rb8⌝ ∗ X86.regsOwn rb8) by
    have h := step_xor_reg32_self (cfg := cfg) (pc := base + 26#64) (bs := [0x45#8, 0x31#8, 0xc9#8])
      (r := .r9) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
    simpa [rb8Base, bv64_add_ofNat] using h) (by sep_perm) fun rb8 hag8 => ?_
  -- 29: pop rbp
  have hrsp8 : rb8.readReg64 .rsp = rsp1 := by rw [agreeExcept_af_regs hag8 .rsp]; rfl
  let rb9 := (rb8.writeReg64 .rsp rsp).writeReg64 .rbp (rb.readReg64 .rbp)
  have hs29 : X86.Reaches cfg (base + 29#64)
      (X86.codeAt (base + 29#64) [0x5d#8] ∗ X86.regsOwn rb8 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 30#64⌝ ∗ X86.regsOwn rb9 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 29#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb8) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hrsp8, BitVec.sub_add_cancel] at h; simpa [rb9, bv64_add_ofNat] using h
  refine step_bind hc29 hs29 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap)
    (by omega) h264 (by sep_perm) ?_
  -- 30: jmp __libc_start_main
  have hs30 : X86.Reaches cfg (base + 30#64)
      (X86.codeAt (base + 30#64) [0xe9#8, l0, l1, l2, l3] ∗ X86.regsOwn rb9)
      (fun pc' => ⌜pc' = pl.atomAddr libc_start_mainAtomId⌝ ∗ X86.regsOwn rb9) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 30#64) (rb := rb9)
      (hext _) (by simp) (by simp) (decode_jmpRel_5 l0 l1 l2 l3)
    have htgt : base + 30#64 + BitVec.ofNat 64 [0xe9#8, l0, l1, l2, l3].length +
        (X86.Obj.word32OfBytesLE [l0, l1, l2, l3] 0).signExtend 64 = pl.atomAddr libc_start_mainAtomId := by
      simp only [List.length_cons, List.length_nil, hLsmW, bv64_add_ofNat]; exact hLsmPc
    rw [htgt] at h; exact h
  refine step_bind hc30 hs30 (by sep_perm) ?_
  -- Close via `libc_start_main_terminates`!
  have hrsp9 : rb9.readReg64 .rsp = rsp := rfl
  have hrdi9 : rb9.readReg64 .rdi = pl.symAddr "main" := by
    change rb8.readReg64 .rdi = _; rw [agreeExcept_af_regs hag8 .rdi]; rfl
  have hrsi9 : (rb9.readReg64 .rsi).truncate 32 = argc32 := by
    have : rb9.readReg64 .rsi = argc32.zeroExtend 64 := by
      change rb8.readReg64 .rsi = _; rw [agreeExcept_af_regs hag8 .rsi]; rfl
    rw [this]; exact truncate32_zeroExtend64 argc32
  have hrdx9 : rb9.readReg64 .rdx = argv := by
    change rb8.readReg64 .rdx = _; rw [agreeExcept_af_regs hag8 .rdx]; rfl
  have hdf9 : rb9.rflags.df = false := by
    change rb8.rflags.df = false; rw [agreeExcept_af_df hag8]; exact hdf
  have hLsm := libc_start_main_terminates (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (initCtx := initCtx) (mainCtx := mainCtx) (initSpec := initSpec) (mainSpec := mainSpec)
    (rb := rb9) (retAddr := retAddr) (argv0 := argv0) (cap := cap) (post := post)
    hpl (hrsp9 ▸ halign) hdf9 hcap hInitCc hMainCc hInit (hrdi9.symm ▸ hMain)
    (fun rbI rets h1 h2 => by rw [hrsi9, hrdx9] at h1 ⊢; exact hInitPost rbI rets h1 h2)
    (fun rbM rc h1 h2 h3 => by rw [hrsi9] at h1 h3; rw [hrdx9] at h2 h3; exact hMainPost rbM rc h1 h2 h3)
  dsimp only at hLsm
  rw [hrsp9, hrsi9, hrdx9] at hLsm
  refine X86.Reaches.mono_pre ?_ hLsm
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((CodeAtomLoaded libc_start_mainAtom pl ∗ stage2CodeBundle pl ∗
        initCtx ∗ mainCtx ∗ tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb9 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit)) ∗ _)) ?_
  exact X86.sepConj_elim_left _ _

/-- `_start` (`startAtom`): clears `rbp`, passes initial `sp` in `rdi`, aligns `rsp` (no-op
    when `sp % 16 = 0`), and calls `_start_c`. -/
theorem start_terminates
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {initCtx mainCtx : X86.SepProp} {initSpec mainSpec : FnSpec}
    {sp argv0 : BitVec 64} {argc32 : BitVec 32} {cap : Nat}
    {post : BitVec 64 → X86.SepProp}
    (hpl : MuslX86CrtPlacement pl)
    (hmod16 : sp.toNat % 16 = 0)
    (hcap : Nat.max (Nat.max 144 (mainSpec.stackNeed + 48)) (initSpec.stackNeed + 48) + 8 ≤ cap)
    (hInitCc : initSpec.cc = sysv6Cc)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc") initCtx initSpec)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hInitPost : ∀ (rbInit : X86Regs) (rets : List Val),
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      initSpec.spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argv := sp + 8#64
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr startAtomId)
      (crtCodeBundle pl ∗ initCtx ∗ mainCtx ∗ tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn (initX86Regs sp) ∗ X86.stackBytes sp cap ∗
        X86.ptsToU32 sp .discarded argc32 ∗
        X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit))
      post := by
  intro argv envp
  have hcap144 : 144 ≤ cap := by
    have h1 : 144 ≤ Nat.max (Nat.max 144 (mainSpec.stackNeed + 48)) (initSpec.stackNeed + 48) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    omega
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr startAtom.id
  let rb0 := initX86Regs sp
  dsimp only [crtCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes sp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded startAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  change X86.Reaches _ _ (X86.codeAt base slice ∗ _) _
  have hb := codeAtomRealizesSlice_bounds hreal
  have h22 : slice.length = 22 := hb.1
  have hStartCPc : (base + BitVec.ofNat 64 22) + (X86.Obj.word32OfBytesLE slice 18).signExtend 64 =
      pl.atomAddr start_cAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x12, kind := .plt32, target := .sym "_start_c" false, addend := -4 })
      (by simp [startAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [startAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.start_c_def 22
    simpa [base, LinkPlacement.targetBase, hpl.start_c_addr] using h
  obtain ⟨d0, d1, d2, d3, hDynBs, _⟩ := slice_word32_take4 (slice := slice) (off := 9) (by omega)
  obtain ⟨c0, c1, c2, c3, hScBs, hScW⟩ := slice_word32_take4 (slice := slice) (off := 18) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x31#8, 0xed#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 3) (by decide) (by decide) (by decide)
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x89#8, 0xe7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 3) (len := 3) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x48#8, 0x8d#8, 0x35#8, d0, d1, d2, d3] := by
    have h := codeAt_atom_subslice hreal (off := 6) (len := 7) (by decide)
    have hsplit : (slice.drop 6).take 7 = (slice.drop 6).take 3 ++ (slice.drop 9).take 4 := list_take_split slice 6 3 4
    have hop : (slice.drop 6).take 3 = [0x48#8, 0x8d#8, 0x35#8] := by
      simpa [startAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 6) (len := 3) (by decide)
    rw [hsplit, hop, hDynBs] at h; simpa [base] using h
  have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [0x48#8, 0x83#8, 0xe4#8, 0xf0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 13) (len := 4) (by decide) (by decide) (by decide)
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 17) (len := 5) (by decide)
    have hsplit : (slice.drop 17).take 5 = (slice.drop 17).take 1 ++ (slice.drop 18).take 4 := list_take_split slice 17 1 4
    have hop : (slice.drop 17).take 1 = [0xe8#8] := by
      simpa [startAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 17) (len := 1) (by decide)
    rw [hsplit, hop, hScBs] at h; simpa [base] using h
  -- 0: xor rbp, rbp
  let rb1Base := (rb0.writeReg64 .rbp 0#64).setRFlags (computeLogicFlags .Q64 0#64 rb0.rflags.df).1
  refine step_bind_exists_pure hc0 (show X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x31#8, 0xed#8] ∗ X86.regsOwn rb0)
      (fun pc' => ⌜pc' = base + 3#64⌝ ∗
        ∃ₛ rb1 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb1Base rb1⌝ ∗ X86.regsOwn rb1) by
    have h := step_xor_reg64_self (cfg := cfg) (pc := base) (bs := [0x48#8, 0x31#8, 0xed#8])
      (r := .rbp) (rb := rb0) (hext _) (by decide) (by decide) (by decide)
    simpa [rb1Base] using h) (by sep_perm) fun rb1 hag1 => ?_
  -- 3: mov rdi, rsp
  have hrsp1 : rb1.readReg64 .rsp = sp := by rw [agreeExcept_af_regs hag1 .rsp]; rfl
  let rb2 := rb1.writeReg64 .rdi sp
  refine step_bind hc3 (step_mov64_eq (cfg := cfg) (pc := base + 3#64) (pcNext := base + 6#64)
    (bs := [0x48#8, 0x89#8, 0xe7#8]) (dst := .rdi) (src := .rsp) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hrsp1 rfl) (by sep_perm) ?_
  -- 6: lea rsi, [_DYNAMIC] (value ignored by `_start_c`)
  let dynVal := base + 6#64 + 7#64 + (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64
  let rb3 := rb2.writeReg64 .rsi dynVal
  have hs6 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0x48#8, 0x8d#8, 0x35#8, d0, d1, d2, d3] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 6#64) (dst := .rsi) (rb := rb2)
      (hext _) (by simp) (by simp) (decode_lea_rsi_rip d0 d1 d2 d3)
    simpa [rb3, dynVal, bv64_add_ofNat] using h
  refine step_bind hc6 hs6 (by sep_perm) ?_
  -- 13: and rsp, -16 (no-op since `sp % 16 = 0`)
  let rb4Base := (rb3.writeReg64 .rsp sp).setRFlags (computeLogicFlags .Q64 sp rb3.rflags.df).1
  refine step_bind_exists_pure hc13 (show X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) [0x48#8, 0x83#8, 0xe4#8, 0xf0#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 17#64⌝ ∗
        ∃ₛ rb4 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb4Base rb4⌝ ∗ X86.regsOwn rb4) by
    have h := step_and_reg64_imm (cfg := cfg) (pc := base + 13#64) (bs := [0x48#8, 0x83#8, 0xe4#8, 0xf0#8])
      (imm := 0xfffffffffffffff0#64) (r := .rsp) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    have hr3 : rb3.readReg64 .rsp = sp := hrsp1
    rw [hr3, bv64_and_neg16_of_mod16 hmod16] at h
    simpa [rb4Base, bv64_add_ofNat] using h) (by sep_perm) fun rb4 hag4 => ?_
  -- 17: call _start_c
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes sp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  have hrsp4 : rb4.readReg64 .rsp = sp := by rw [agreeExcept_af_regs hag4 .rsp]; rfl
  let rb5 := rb4.writeReg64 .rsp (sp - 8#64)
  have hs17 : X86.Reaches cfg (base + 17#64)
      (X86.codeAt (base + 17#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit (sp - 8#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr start_cAtomId⌝ ∗ X86.regsOwn rb5 ∗ X86.retSlot (sp - 8#64) (base + 22#64)) := by
    have h := X86.step_call_rel (cfg := cfg) (pc := base + 17#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb4)
      (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    rw [hrsp4] at h
    have htgt : base + 17#64 + BitVec.ofNat 64 [0xe8#8, c0, c1, c2, c3].length +
        (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64 = pl.atomAddr start_cAtomId := by
      simp only [List.length_cons, List.length_nil, hScW, bv64_add_ofNat]; exact hStartCPc
    have hret : base + 17#64 + BitVec.ofNat 64 [0xe8#8, c0, c1, c2, c3].length = base + 22#64 := by
      simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
    dsimp only at h; rw [htgt, hret] at h; simpa [rb5, X86.retSlot] using h
  refine step_bind hc17 hs17 (by sep_perm) ?_
  -- Close via `start_c_terminates`!
  have hrsp5 : rb5.readReg64 .rsp = sp - 8#64 := rfl
  have hrdi5 : rb5.readReg64 .rdi = sp := by
    change rb4.readReg64 .rdi = sp; rw [agreeExcept_af_regs hag4 .rdi]; rfl
  have hdf5 : rb5.rflags.df = false := by
    change rb4.rflags.df = false; rw [agreeExcept_af_df hag4]
    change rb1.rflags.df = false; rw [agreeExcept_af_df hag1]; rfl
  have hAlign5 : X86.rspAlignedEntry (rb5.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hmod16 (by omega)
  have hSc := start_c_terminates (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (initCtx := initCtx) (mainCtx := mainCtx) (initSpec := initSpec) (mainSpec := mainSpec)
    (rb := rb5) (retAddr := base + 22#64) (argv0 := argv0) (argc32 := argc32) (cap := cap - 8) (post := post)
    hpl hAlign5 hdf5 (by omega) hInitCc hMainCc hInit hMain
    (fun rbI rets h1 h2 => by rw [hrdi5] at h1 ⊢; exact hInitPost rbI rets h1 h2)
    (fun rbM rc h1 h2 h3 => by rw [hrdi5] at h2 h3; exact hMainPost rbM rc h1 h2 h3)
  dsimp only at hSc
  rw [hrsp5, hrdi5] at hSc
  refine X86.Reaches.mono_pre ?_ hSc
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((CodeAtomLoaded start_cAtom pl ∗ CodeAtomLoaded libc_start_mainAtom pl ∗ stage2CodeBundle pl ∗
        initCtx ∗ mainCtx ∗ tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb5 ∗ X86.retSlot (sp - 8#64) (base + 22#64) ∗ X86.stackBytes (sp - 8#64) (cap - 8) ∗
        X86.ptsToU32 sp .discarded argc32 ∗ X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit)) ∗ _)) ?_
  exact X86.sepConj_elim_left _ _

/-! ## 4. Whole-Binary `ElfRunsTo` Adequacy (`crt_elfRunsTo_of_carve_static`) -/

private theorem execve_argv0_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ∃ₛ argv0 : BitVec 64, X86.ptsToU64 (sp + 8#64) .discarded argv0 := by
  by_cases h0 : inputs.argv.length = 0
  · refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0#64)
    have h := ExecveStackLayout.argv_null_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr)
    simp only [h0, Nat.mul_zero, BitVec.add_zero] at h
    exact h
  · have hpos : 0 < inputs.argv.length := Nat.pos_of_ne_zero h0
    have h := ExecveStackLayout.argv_ptr_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hpos
    simp only [Nat.mul_zero, BitVec.add_zero] at h
    exact X86.Entails.trans h (X86.sepExists_intro _ _)

/-- End-to-end whole-binary `X86.Process.ElfRunsTo` adequacy for any statically linked x86-64
    musl binary: combines `elfRunsTo_of_carve_static` with `start_terminates` so case studies
    only supply a static ELF carve, an `__init_libc` contract, and a `main` `FnSpecAt` contract. -/
theorem crt_elfRunsTo_of_carve_static
    {elfBytes : List (BitVec 8)} {img : ElfImage} {pl : LinkPlacement}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit initCtx mainCtx : X86.SepProp}
    {initSpec : ProcessInputs → BitVec 64 → FnSpec}
    {mainSpec : ProcessInputs → BitVec 64 → FnSpec}
    {phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hparse : parseElf elfBytes = .ok img)
    (hentry : img.entry = pl.atomAddr startAtomId)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hpl : MuslX86CrtPlacement pl)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hCtxCrt : LoadedCtx ⊢ crtCodeBundle pl ∗ initCtx ∗ mainCtx)
    (hCapOk : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      let sp := s0.regs.get .rsp
      Nat.max (Nat.max 144 ((mainSpec inputs sp).stackNeed + 48))
        ((initSpec inputs sp).stackNeed + 48) + 8 ≤
      sp.toNat - execveStackBaseNat inputs)
    (hInitCc : ∀ inputs sp, (initSpec inputs sp).cc = sysv6Cc)
    (hMainCc : ∀ inputs sp, (mainSpec inputs sp).cc = sysv6Cc)
    (hInit : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__init_libc") initCtx (initSpec inputs sp))
    (hMain : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "main") mainCtx (mainSpec inputs sp))
    (hInitPre : ∀ inputs sp argv0, pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ∗
        WritableInit ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
        X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
        X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes (initSpec inputs sp).tls ∗ x86V4Arch.ditInv (initSpec inputs sp).lm ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          (initSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbInit)))
    (hInitPost : ∀ inputs sp argv0 (rbInit : X86Regs) (rets : List Val), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      (initSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        tlsRes (mainSpec inputs sp).tls ∗ x86V4Arch.ditInv (mainSpec inputs sp).lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          (mainSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbMain))
    (hMainPost : ∀ inputs sp (rbMain : X86Regs) (retCode : BitVec 64), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      (mainSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            post inputs { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                          signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries')
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom X86.Program.pureMem := by
  refine elfRunsTo_of_carve_static hparse hentry hphdr hphent hphnum hbrk hvalid hcarve ?_
    (hOom := hOom)
  intro _ inputs s0 hpre hs0
  let sp := s0.regs.get .rsp
  let cap := sp.toNat - execveStackBaseNat inputs
  let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
  -- Extract `sp % 16 = 0`, `ptsToU32 sp .discarded argc32`, and `∃ argv0, ptsToU64 (sp + 8) .discarded argv0`
  -- while keeping `ExecveStackLayout` (which is persistent!).
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ ExecveStackLayout.valid_and_sp) ?_
  refine X86.reaches_pure_elim fun ⟨_, _, hmod16⟩ => ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId))
    (by sep_perm) ?_
  have hArgc : ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ⊢
      X86.ptsToU32 sp .discarded argc32 := by
    refine X86.Entails.trans ExecveStackLayout.argc_ptsTo ?_
    have htr : (BitVec.ofNat 64 inputs.argv.length).truncate 32 = argc32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 32 (BitVec.ofNat 64 inputs.argv.length)).getLsbD i = _
      simp [argc32, hi]
    rw [← htr]
    exact ptsToU32_of_ptsToU64
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hArgc) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ execve_argv0_ptsTo) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun argv0 => ?_
  -- Unpack `StackBelow sp cap` into `X86.stackBytes sp cap`
  have hStack : StackBelow sp cap ⊢ X86.stackBytes sp cap := by
    dsimp only [StackBelow, ElfInitWorldCore.StackBelowCore, X86.stackBytes]
    exact X86.sepConj_elim_right _ _
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (StackBelow sp cap ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hStack) ?_
  have hStart := start_terminates (onExit := post inputs)
    (oom := fun s => oom inputs (MtState.ofSingle s)) (onFault := fun _ => False)
    (pl := pl) (initCtx := initCtx) (mainCtx := mainCtx)
    (initSpec := initSpec inputs sp) (mainSpec := mainSpec inputs sp)
    (sp := sp) (argv0 := argv0) (argc32 := argc32) (cap := cap) (post := fun _ => ⌜False⌝)
    hpl hmod16 (hCapOk inputs s0 hpre hs0) (hInitCc inputs sp) (hMainCc inputs sp)
    (hInit inputs sp hpre) (hMain inputs sp hpre)
    (hInitPost inputs sp argv0 · · hpre)
    (hMainPost inputs sp · · hpre)
  refine X86.Reaches.mono_pre ?_ hStart
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (LoadedCtx ∗
        (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ∗
          WritableInit ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
          X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
          X86.fsOwn .full (initFsState inputs).entries) ∗
        (X86.regsOwn (initX86Regs sp) ∗ X86.stackBytes sp cap ∗
          X86.ptsToU32 sp .discarded argc32 ∗ X86.ptsToU64 (sp + 8#64) .discarded argv0))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxCrt) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _
    (X86.sepConj_mono_left _ (hInitPre inputs sp argv0 hpre))) ?_
  sep_perm

/-- Complete CRT + `__init_libc` persistent code bundle (`crtCodeBundle pl ∗ initLibcCodeBundle pl`). -/
@[expose] def crtFullCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  crtCodeBundle pl ∗ initLibcCodeBundle pl

instance sepPersistent_crtFullCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (crtFullCodeBundle pl) := by
  unfold crtFullCodeBundle; infer_instance

private theorem execve_argv0_ptsTo_exact {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      X86.ptsToU64 (sp + 8#64) .discarded (execveArgv0 inputs) := by
  unfold execveArgv0
  by_cases hpos : 0 < inputs.argv.length
  · simp only [hpos, ↓reduceDIte]
    have h := ExecveStackLayout.argv_ptr_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hpos
    simp only [Nat.mul_zero, BitVec.add_zero] at h
    exact h
  · simp only [hpos, ↓reduceDIte]
    have h0 : inputs.argv.length = 0 := by omega
    have h := ExecveStackLayout.argv_null_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr)
    simp only [h0, Nat.mul_zero, BitVec.add_zero] at h
    exact h

private theorem crt_envp_eq_execveEnvpPtr {sp : BitVec 64} {inputs : ProcessInputs}
    (hv : ProcessInputs.Valid inputs) :
    sp + 8#64 + (BitVec.ofNat 32 inputs.argv.length).signExtend 64 * 8#64 + 8#64 =
      execveEnvpPtr sp inputs := by
  have hlt : inputs.argv.length < 2 ^ 31 := (ElfInitCore.argv_envp_count_bounds_for hv).2.2.1
  have hse : (BitVec.ofNat 32 inputs.argv.length).signExtend 64 = BitVec.ofNat 64 inputs.argv.length := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_signExtend]; simp only [hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp only [h32, ↓reduceIte, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    · simp only [h32, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
      have hpow : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv0 : inputs.argv.length / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
      have hdiv31 : inputs.argv.length / 2 ^ 31 = 0 := Nat.div_eq_of_lt hlt
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0, hdiv31]
  rw [hse, ElfInitCore.execveEnvpPtr_eq_argvPtr_add, ElfInitCore.execveArgvPtr, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- Batteries-included whole-binary `X86.Process.ElfRunsTo` adequacy for any statically linked
    x86-64 musl binary without `PT_TLS`: discharges `__init_libc` automatically via
    `init_libc_fnSpecAt`, so case studies only supply static ELF carving and a `main` `FnSpecAt`. -/
theorem crt_elfRunsTo_of_carve_static_full
    {elfBytes : List (BitVec 8)} {img : ElfImage} {pl : LinkPlacement}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit MainWritableInit mainCtx : X86.SepProp}
    {mainSpec : ProcessInputs → BitVec 64 → FnSpec}
    {phdrVaddr : BitVec 64} {ePhnum : Nat} {phdrBytes : List (BitVec 8)}
    (hparse : parseElf elfBytes = .ok img)
    (hentry : img.entry = pl.atomAddr startAtomId)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hplCrt : MuslX86CrtPlacement pl)
    (hplTls : MuslX86TlsPlacement pl)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hphdrNum : ePhnum < 2 ^ 64)
    (hphdrLen : phdrBytes.length = 56 * ePhnum)
    (hphdrBound : phdrVaddr.toNat + 56 * ePhnum ≤ 2 ^ 64)
    (hnoTls : ∀ i < ePhnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hCtxCrt : LoadedCtx ⊢ crtFullCodeBundle pl ∗ mainCtx)
    (hWritable : WritableInit ⊢
      X86.ptsTo phdrVaddr .discarded phdrBytes ∗ MuslX86CrtGlobalsInit pl ∗ MainWritableInit)
    (hCapOk : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      let sp := s0.regs.get .rsp
      Nat.max (Nat.max 144 ((mainSpec inputs sp).stackNeed + 48)) (480 + 48) + 8 ≤
        sp.toNat - execveStackBaseNat inputs)
    (hMainCc : ∀ inputs sp, (mainSpec inputs sp).cc = sysv6Cc)
    (hMain : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "main") mainCtx (mainSpec inputs sp))
    (hMainPre : ∀ inputs sp, pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ∗
        MainWritableInit ∗ X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
        X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes (mainSpec inputs sp).tls ∗ x86V4Arch.ditInv (mainSpec inputs sp).lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          (mainSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ inputs sp (rbMain : X86Regs) (retCode : BitVec 64), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      (mainSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            post inputs { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                          signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries')
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom X86.Program.pureMem := by
  refine elfRunsTo_of_carve_static hparse hentry hphdr hphent hphnum hbrk hvalid hcarve ?_
    (hOom := hOom)
  intro _ inputs s0 hpre hs0
  let sp := s0.regs.get .rsp
  let cap := sp.toNat - execveStackBaseNat inputs
  let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
  have hv := hvalid inputs hpre
  have henvp : sp + 8#64 + argc32.signExtend 64 * 8#64 + 8#64 = execveEnvpPtr sp inputs :=
    crt_envp_eq_execveEnvpPtr hv
  let F : X86.SepProp :=
    ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ∗
    MainWritableInit ∗ X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗
    X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries
  let initS := (initLibcFnSpec pl sp inputs phdrVaddr ePhnum (pl.atomAddr startAtomId) phdrBytes 0#64).withFrame F
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ ExecveStackLayout.valid_and_sp) ?_
  refine X86.reaches_pure_elim fun ⟨_, _, hmod16⟩ => ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId))
    (by sep_perm) ?_
  have hArgc : ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ⊢
      X86.ptsToU32 sp .discarded argc32 := by
    refine X86.Entails.trans ExecveStackLayout.argc_ptsTo ?_
    have htr : (BitVec.ofNat 64 inputs.argv.length).truncate 32 = argc32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 32 (BitVec.ofNat 64 inputs.argv.length)).getLsbD i = _
      simp [argc32, hi]
    rw [← htr]
    exact ptsToU32_of_ptsToU64
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hArgc) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ execve_argv0_ptsTo_exact) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId))
    (by sep_perm) ?_
  have hStack : StackBelow sp cap ⊢ X86.stackBytes sp cap := by
    dsimp only [StackBelow, ElfInitWorldCore.StackBelowCore, X86.stackBytes]
    exact X86.sepConj_elim_right _ _
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (StackBelow sp cap ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hStack) ?_
  have hInitFn : FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
      (pl.symAddr "__init_libc") (initLibcCodeBundle pl) initS :=
    FnSpec.frame F (init_libc_fnSpecAt hplTls sp inputs phdrVaddr ePhnum (pl.atomAddr startAtomId) phdrBytes 0#64)
  have hStart := start_terminates (onExit := post inputs)
    (oom := fun s => oom inputs (MtState.ofSingle s)) (onFault := fun _ => False)
    (pl := pl) (initCtx := initLibcCodeBundle pl) (mainCtx := mainCtx)
    (initSpec := initS) (mainSpec := mainSpec inputs sp)
    (sp := sp) (argv0 := execveArgv0 inputs) (argc32 := argc32) (cap := cap) (post := fun _ => ⌜False⌝)
    hplCrt hmod16 (hCapOk inputs s0 hpre hs0) rfl (hMainCc inputs sp) hInitFn (hMain inputs sp hpre)
    (fun rbInit rets _ _ => by
      dsimp only [initS, FnSpec.withFrame, initLibcFnSpec, F]
      refine X86.Entails.trans (by sep_perm : _ ⊢
          ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ∗
          MainWritableInit ∗ X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
          X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
          X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ?_
      rw [henvp]
      exact hMainPre inputs sp hpre)
    (fun rbMain retCode h1 h2 h3 => hMainPost inputs sp rbMain retCode hpre h1 h2 (h3.trans henvp))
  refine X86.Reaches.mono_pre ?_ hStart
  have hInitPreEnt :
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ∗
        ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ∗
        WritableInit ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
        X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
        X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes initS.tls ∗ x86V4Arch.ditInv initS.lm ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = sp + 8#64 + argc32.signExtend 64 * 8#64 + 8#64 ∧
           rbInit.readReg64 .rsi = execveArgv0 inputs⌝ -∗
          initS.spec.pre (readCallConvArgs sysv6Cc rbInit)) := by
    dsimp only [initS, FnSpec.withFrame, initLibcFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
    rw [X86.emp_sepConj, X86.emp_sepConj]
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hWritable))) ?_
    refine X86.sepForall_intro fun rbInit => X86.sepImp_intro ?_
    refine X86.pure_sepConj_elim_right fun ⟨hrdi, hrsi⟩ => ?_
    dsimp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, F]
    have hP : rbInit.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rbInit.readReg64 .rsi = execveArgv0 inputs ∧
        ePhnum < 2 ^ 64 ∧ phdrBytes.length = 56 * ePhnum ∧ phdrVaddr.toNat + 56 * ePhnum ≤ 2 ^ 64 ∧
        (∀ i < ePhnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32) :=
      ⟨hrdi.trans henvp, hrsi, hphdrNum, hphdrLen, hphdrBound, hnoTls⟩
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP)) (by sep_perm))
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (LoadedCtx ∗
        (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ∗
          ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr startAtomId) ∗
          WritableInit ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
          X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
          X86.fsOwn .full (initFsState inputs).entries) ∗
        (X86.regsOwn (initX86Regs sp) ∗ X86.stackBytes sp cap ∗
          X86.ptsToU32 sp .discarded argc32 ∗ X86.ptsToU64 (sp + 8#64) .discarded (execveArgv0 inputs)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans hCtxCrt (by unfold crtFullCodeBundle; sep_perm))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hInitPreEnt)) ?_
  sep_perm

end VerifiedLibraries.MuslX86

end
