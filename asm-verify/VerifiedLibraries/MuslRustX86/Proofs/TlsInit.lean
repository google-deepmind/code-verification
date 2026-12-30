/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.TlsTp
public import VerifiedLibraries.MuslRustX86.Proofs.TlsInitWithTls
import VerifiedLibraries.MuslRustX86.Proofs.TlsHelpers
import VerifiedLibraries.MuslRustX86.Proofs.TlsInitTls
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Static Libc Startup Proof (`VerifiedLibraries.MuslRustX86.Proofs.TlsInit`)

Proves `init_libc_fnSpecAt` for Rust-sysroot musl's `__init_libc` (`init_libcAtom`):
zeroes `aux[38]` via inline `rep stosq`, initializes `__environ`, scans `envp` and `auxv`,
populates `__libc.auxv`, `__hwcap`, optional `__sysinfo`, `__libc.page_size`, `__progname_full`,
and `__progname`, invokes `__init_tls` and `__init_ssp`, checks `uid == euid ∧ gid == egid ∧
secure == 0`, and delivers `fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open AsmCore.Process
open X86 X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open VerifiedLibraries.MuslRustX86.TlsHelpers
open scoped X86.SepNotation

/-! ## 1. Pure & Spatial Helpers -/

private theorem readReg64_setRFlags_tc (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

private theorem rflags_df_writeReg64_ti (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem rflags_df_setRFlags_ti (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags.df = rf.df := rfl

private theorem computeAdd_df_ti (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (computeAdd sz a b cin df).2.df = df := rfl

private theorem computeSub_df_ti (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl

private theorem reaches_refl_pure {cfg : RunCfg} {pc pc' : BitVec 64} {P : X86.SepProp}
    {Q : BitVec 64 → X86.SepProp} (hpc : pc = pc') (h : P ⊢ Q pc') :
    X86.Reaches cfg pc P (fun p => ⌜p = pc'⌝ ∗ Q p) := by
  subst hpc
  exact X86.Reaches.conseq h
    (fun p => X86.pure_sepConj_elim_left fun hp => hp ▸ X86.pure_sepConj_intro_left rfl X86.Entails.rfl)
    (X86.Reaches.refl cfg pc (Q pc))

private theorem sepImp_elim_right_ti (P Q : X86.SepProp) : (P ∗ (P -∗ Q)) ⊢ Q :=
  X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) (X86.sepImp_elim X86.Entails.rfl)

private theorem bv64_and_mask64_ti (v : BitVec 64) : v &&& 0xffffffffffffffff#64 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact (Nat.and_two_pow_sub_one_eq_mod v.toNat 64).trans (Nat.mod_eq_of_lt v.isLt)

private theorem ptsToU64_to_uninit_ti {a v : BitVec 64} :
    X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 := by
  dsimp only [X86.ptsToU64]
  exact X86.ptsTo_to_uninit a (AsmCore.leBytes64 v)

private theorem u64Arr_restore_self (base : BitVec 64) (vs : List (BitVec 64)) (i : Nat) (hi : i < vs.length) :
    (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full (vs[i]'hi) ∗
      (∀ₛ v', X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full v' -∗
        u64Arr base (vs.set i v'))) ⊢ u64Arr base vs := by
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepForall_elim _ (vs[i]'hi))) ?_
  refine X86.Entails.trans (sepImp_elim_right_ti _ _) ?_
  rw [List.set_getElem_self]; exact X86.Entails.rfl

private theorem pure_mono_ent {P Q : Prop} (h : P → Q) :
    (⌜P⌝ : X86.SepProp) ⊢ ⌜Q⌝ :=
  X86.pure_elim fun hp => X86.pure_intro (h hp)

private theorem init_libcAtom_len : init_libcAtom.bytes.length = 413 := by decide +kernel

private theorem init_libcAtom_relocs : init_libcAtom.relocs = [
    { offset := 0x1f, kind := X86.Obj.RelocKind.gotpcrel, target := .sym "__environ" false, addend := (-4) },
    { offset := 0x3c, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 4 },
    { offset := 0x6a, kind := X86.Obj.RelocKind.pc32, target := .sym "__hwcap" false, addend := (-4) },
    { offset := 0x7e, kind := X86.Obj.RelocKind.pc32, target := .sym "__sysinfo" false, addend := (-4) },
    { offset := 0x8a, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 44 },
    { offset := 0x96, kind := X86.Obj.RelocKind.gotpcrel, target := .sym "__progname_full" false, addend := (-4) },
    { offset := 0x9d, kind := X86.Obj.RelocKind.gotpcrel, target := .sym "__progname" false, addend := (-4) },
    { offset := 0xb8, kind := X86.Obj.RelocKind.pc32, target := .atom init_libc_str1_1_off0AtomId 0, addend := (-4) },
    { offset := 0xde, kind := X86.Obj.RelocKind.plt32, target := .sym "__init_tls" false, addend := (-4) },
    { offset := 0xeb, kind := X86.Obj.RelocKind.plt32, target := .sym "__init_ssp" true, addend := (-4) },
    { offset := 0x14a, kind := X86.Obj.RelocKind.pc32, target := .atom init_libc_str1_1_off1AtomId 0, addend := (-4) },
    { offset := 0x190, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := (-3) }
  ] := rfl

private theorem x86_platformBytes_le_init : x86ElfCfg.platformBytes.length ≤ 8 := by decide
private theorem x86_taskSize_lt_init : x86Assumptions.taskSize < 2 ^ 64 := by decide

private theorem sysvPreserved_calleeSaved {rb rb' : X86Regs} (h : SysvPreserved sysv6Cc rb rb') :
    rb'.readReg64 .rbx = rb.readReg64 .rbx ∧
    rb'.readReg64 .rbp = rb.readReg64 .rbp ∧
    rb'.readReg64 .r12 = rb.readReg64 .r12 ∧
    rb'.readReg64 .r13 = rb.readReg64 .r13 ∧
    rb'.readReg64 .r14 = rb.readReg64 .r14 ∧
    rb'.readReg64 .r15 = rb.readReg64 .r15 := by
  have hg : ∀ r : Reg64, X86Loc.gpr r ∈ x86PreservedLocs → rb'.readReg64 r = rb.readReg64 r := by
    intro r hr; have heq := h.2.2 (.gpr r) hr; simp only [x86LocEnv] at heq; injection heq
  exact ⟨hg .rbx (by simp [x86PreservedLocs]), hg .rbp (by simp [x86PreservedLocs]),
         hg .r12 (by simp [x86PreservedLocs]), hg .r13 (by simp [x86PreservedLocs]),
         hg .r14 (by simp [x86PreservedLocs]), hg .r15 (by simp [x86PreservedLocs])⟩

private theorem bss8_to_u64 {atom : ObjDataAtom} {pl : LinkPlacement}
    (hsz : atom.size = 8) :
    BssDataAtomInit atom pl ⊢ X86.ptsToU64 (pl.atomAddr atom.id) .full 0#64 := by
  refine X86.Entails.trans bssDataAtomInit_ptsTo ?_
  rw [hsz, ptsTo_zero_eq_u64]; exact X86.Entails.rfl

private theorem libc_bss_split (libcAddr : BitVec 64) :
    X86.ptsTo libcAddr .full (List.replicate 104 0#8) ⊢
      (X86.ptsTo libcAddr .full [0#8] ∗
       X86.ptsTo (libcAddr + 1#64) .full [0#8] ∗
       X86.ptsTo (libcAddr + 2#64) .full [0#8, 0#8] ∗
       X86.ptsToU64 (libcAddr + 8#64) .full 0#64 ∗
       X86.ptsTo (libcAddr + 0x10#64) .full (List.replicate 0x20 0#8) ∗
       X86.ptsToU64 (libcAddr + 0x30#64) .full 0#64) := by
  have h1 := ptsTo_zero_split libcAddr (k := 1) (n := 104) (by decide) (by decide)
  have h2 := ptsTo_zero_split (libcAddr + 1#64) (k := 1) (n := 103) (by decide) (by decide)
  have h3 := ptsTo_zero_split (libcAddr + 2#64) (k := 2) (n := 102) (by decide) (by decide)
  have h4 := ptsTo_zero_split (libcAddr + 4#64) (k := 4) (n := 100) (by decide) (by decide)
  have h5 := ptsTo_zero_split (libcAddr + 8#64) (k := 8) (n := 96) (by decide) (by decide)
  have h6 := ptsTo_zero_split (libcAddr + 0x10#64) (k := 0x20) (n := 88) (by decide) (by decide)
  have h7 := ptsTo_zero_split (libcAddr + 0x30#64) (k := 8) (n := 56) (by decide) (by decide)
  simp only [bv64_add_ofNat] at h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u8, ptsTo_zero_eq_u8]
  have h2z : List.replicate 2 (0#8 : BitVec 8) = [0#8, 0#8] := rfl
  rw [h2z]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo libcAddr .full [0#8] ∗
            X86.ptsTo (libcAddr + 1#64) .full [0#8] ∗
            X86.ptsTo (libcAddr + 2#64) .full [0#8, 0#8] ∗
            X86.ptsToU64 (libcAddr + 8#64) .full 0#64 ∗
            X86.ptsTo (libcAddr + 0x10#64) .full (List.replicate 0x20 0#8) ∗
            X86.ptsToU64 (libcAddr + 0x30#64) .full 0#64) ∗ _))
    (X86.sepConj_elim_left _ _)

private theorem ptsToU64G_eq_x86 (a : BitVec 64) (q : Dfrac) (v : BitVec 64) :
    AtomSep.ptsToU64G (Prop_ := X86.SepProp) a q v = X86.ptsToU64 a q v := rfl

private theorem cstrAddrsFrom_addr_bounds (baseAddr : BitVec 64) (off : Nat) (strs : List (List (BitVec 8)))
    (hsum : baseAddr.toNat + off + ElfInitCore.cstrTotalBytes strs < 2 ^ 64)
    {i : Nat} (hi : i < strs.length) :
    baseAddr.toNat + off ≤
      ((ElfInitCore.cstrAddrsFrom baseAddr off strs)[i]'(by
        rw [ElfInitCore.length_cstrAddrsFrom]; exact hi)).toNat ∧
    ((ElfInitCore.cstrAddrsFrom baseAddr off strs)[i]'(by
        rw [ElfInitCore.length_cstrAddrsFrom]; exact hi)).toNat <
      baseAddr.toNat + off + ElfInitCore.cstrTotalBytes strs := by
  induction strs generalizing off i with
  | nil => cases hi
  | cons s rest ih =>
    simp only [ElfInitCore.cstrTotalBytes] at hsum ⊢
    cases i with
    | zero =>
      simp only [ElfInitCore.cstrAddrsFrom, List.getElem_cons_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hsub := ih (off + (s.length + 1)) (by omega) hj
      simp only [ElfInitCore.cstrAddrsFrom, List.getElem_cons_succ]
      omega

private theorem cstrTotalBytes_getElem_le (strs : List (List (BitVec 8))) {i : Nat} (hi : i < strs.length) :
    (strs[i]'hi).length + 1 ≤ ElfInitCore.cstrTotalBytes strs := by
  induction strs generalizing i with
  | nil => cases hi
  | cons s rest ih =>
    simp only [ElfInitCore.cstrTotalBytes]
    cases i with
    | zero => simp
    | succ j =>
      have := ih (Nat.lt_of_succ_lt_succ hi)
      simp only [List.getElem_cons_succ]; omega

private theorem execve_str_ptrs_ne_zero {inputs : ProcessInputs} (hv : ProcessInputs.Valid inputs) :
    (∀ (i : Nat) (hi : i < inputs.envp.length),
      (execveEnvpAddrs inputs)[i]'(by simp [execveEnvpAddrs, ElfInitCore.execveEnvpAddrsFor, ElfInitCore.packCStringList_eq, hi]) ≠ 0#64) ∧
    (∀ (_hi : 0 < inputs.argv.length), execveArgv0 inputs ≠ 0#64) ∧
    execveExecfnAddr inputs ≠ 0#64 ∧
    (∀ (hi : 0 < inputs.argv.length), (inputs.argv[0]'hi ++ [0#8]).length ≤ 2 ^ 64) ∧
    (inputs.execfn ++ [0#8]).length ≤ 2 ^ 64 := by
  have hb := ElfInitCore.execve_nat_bounds_for (cfg := x86ElfCfg) x86_platformBytes_le_init hv
  have hstackMin : 0 < STACK_BASE_MIN := by decide
  have htask : x86Assumptions.taskSize < 2 ^ 64 := x86_taskSize_lt_init
  have hfoldEq : ∀ strs : List (List (BitVec 8)),
      strs.foldl (fun n s => n + s.length + 1) 0 = ElfInitCore.cstrTotalBytes strs := by
    intro strs
    have hf : (fun (n : Nat) (s : List (BitVec 8)) => n + s.length + 1) =
        (fun n s => n + (s.length + 1)) := by funext n s; omega
    rw [hf, ElfInitCore.foldl_cstr_len_paren, Nat.zero_add]
  have hinfoLen : ElfInitCore.execveInfoLenFor x86ElfCfg inputs =
      16 + ElfInitCore.execveInfoPadBelowFor x86ElfCfg inputs + x86ElfCfg.platformBytes.length +
      ElfInitCore.execveInfoPadAboveFor x86ElfCfg inputs +
      (ElfInitCore.cstrTotalBytes inputs.argv +
       ElfInitCore.cstrTotalBytes inputs.envp +
       (inputs.execfn.length + 1) + 8) := by
    unfold ElfInitCore.execveInfoLenFor ElfInitCore.execveStrBlockLen
    rw [hfoldEq, hfoldEq]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  have hPlatNat : (ElfInitCore.execvePlatformAddrFor x86ElfCfg inputs).toNat =
      ElfInitCore.execveInfoBaseNatFor x86ElfCfg inputs +
        (16 + ElfInitCore.execveInfoPadBelowFor x86ElfCfg inputs) := by
    unfold ElfInitCore.execvePlatformAddrFor
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.2.2, BitVec.toNat_ofNat]; omega
  have hArgvBaseNat : (ElfInitCore.execveArgvStrBaseFor x86ElfCfg inputs).toNat =
      (ElfInitCore.execvePlatformAddrFor x86ElfCfg inputs).toNat +
        (x86ElfCfg.platformBytes.length + ElfInitCore.execveInfoPadAboveFor x86ElfCfg inputs) := by
    unfold ElfInitCore.execveArgvStrBaseFor
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hEnvpBaseNat : (ElfInitCore.execveEnvpStrBaseFor x86ElfCfg inputs).toNat =
      (ElfInitCore.execveArgvStrBaseFor x86ElfCfg inputs).toNat +
        ElfInitCore.cstrTotalBytes inputs.argv := by
    unfold ElfInitCore.execveEnvpStrBaseFor
    rw [ElfInitCore.packCStringList_eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hExecfnNat : (ElfInitCore.execveExecfnAddrFor x86ElfCfg inputs).toNat =
      (ElfInitCore.execveEnvpStrBaseFor x86ElfCfg inputs).toNat +
        ElfInitCore.cstrTotalBytes inputs.envp := by
    unfold ElfInitCore.execveExecfnAddrFor
    rw [ElfInitCore.packCStringList_eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi heq
    have hbd := cstrAddrsFrom_addr_bounds (ElfInitCore.execveEnvpStrBaseFor x86ElfCfg inputs) 0 inputs.envp (by omega) hi
    have h0 : ((ElfInitCore.cstrAddrsFrom (ElfInitCore.execveEnvpStrBaseFor x86ElfCfg inputs) 0 inputs.envp)[i]'(by
        rw [ElfInitCore.length_cstrAddrsFrom]; exact hi)).toNat = 0 := by
      have : (execveEnvpAddrs inputs)[i]'(by simp [execveEnvpAddrs, ElfInitCore.execveEnvpAddrsFor, ElfInitCore.packCStringList_eq, hi]) =
          (ElfInitCore.cstrAddrsFrom (ElfInitCore.execveEnvpStrBaseFor x86ElfCfg inputs) 0 inputs.envp)[i]'(by
            rw [ElfInitCore.length_cstrAddrsFrom]; exact hi) := by
        simp [execveEnvpAddrs, ElfInitCore.execveEnvpAddrsFor, ElfInitCore.packCStringList_eq]
      rw [← this, heq]; rfl
    omega
  · intro hi heq
    simp only [execveArgv0, hi, ↓reduceDIte] at heq
    have hbd := cstrAddrsFrom_addr_bounds (ElfInitCore.execveArgvStrBaseFor x86ElfCfg inputs) 0 inputs.argv (by omega) hi
    have h0 : ((ElfInitCore.cstrAddrsFrom (ElfInitCore.execveArgvStrBaseFor x86ElfCfg inputs) 0 inputs.argv)[0]'(by
        rw [ElfInitCore.length_cstrAddrsFrom]; exact hi)).toNat = 0 := by
      have : (execveArgvAddrs inputs)[0]'(by rw [execveArgvAddrs, ElfInitCore.length_execveArgvAddrsFor]; exact hi) =
          (ElfInitCore.cstrAddrsFrom (ElfInitCore.execveArgvStrBaseFor x86ElfCfg inputs) 0 inputs.argv)[0]'(by
            rw [ElfInitCore.length_cstrAddrsFrom]; exact hi) := by
        simp [execveArgvAddrs, ElfInitCore.execveArgvAddrsFor, ElfInitCore.packCStringList_eq]
      rw [← this, heq]; rfl
    omega
  · intro heq
    have h0 : (ElfInitCore.execveExecfnAddrFor x86ElfCfg inputs).toNat = 0 := by
      change (execveExecfnAddr inputs).toNat = 0; rw [heq]; rfl
    omega
  · intro hi
    have hle := cstrTotalBytes_getElem_le inputs.argv hi
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega

private theorem scanAuxvPairs_take_succ (pairs : List (BitVec 64 × BitVec 64)) {i : Nat}
    (hi : i < pairs.length) (t : BitVec 64) :
    ElfInitCore.scanAuxvPairs (pairs.take (i + 1)) t =
      if (pairs[i]'hi).1 = t then (pairs[i]'hi).2 else ElfInitCore.scanAuxvPairs (pairs.take i) t := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  unfold ElfInitCore.scanAuxvPairs
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases h : (pairs[i]'hi).1 = t <;> simp [h]

/-! ## 2. `envp` Scan Loop (`0x28..0x35`) -/

private theorem init_libc_envp_loop
    {cfg : RunCfg} {base sp phdrAddr entryAddr : BitVec 64}
    {inputs : ProcessInputs} {phnum : Nat} {slice : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hv : ProcessInputs.Valid inputs)
    (hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x28#64) [0x49#8, 0x8b#8, 0x14#8, 0xc0#8])
    (hc2c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2c#64) [0x48#8, 0x83#8, 0xc0#8, 0x01#8])
    (hc30 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x30#64) [0x48#8, 0x85#8, 0xd2#8])
    (hc33 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x33#64) [0x75#8, 0xf3#8]) :
    ∀ (rem : Nat) (rb : X86Regs),
      rem ≤ inputs.envp.length →
      rb.readReg64 .r8 = execveEnvpPtr sp inputs →
      rb.readReg64 .rax = BitVec.ofNat 64 (inputs.envp.length - rem) →
      X86.Reaches cfg (base + 0x28#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr)
        (fun pc' => ⌜pc' = base + 0x35#64⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
             rbOut.rflags.df = rb.rflags.df ∧
             rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
             rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
             rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
             rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
             rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
             rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
             rbOut.readReg64 .rsi = rb.readReg64 .rsi ∧
             rbOut.readReg64 .r8 = execveEnvpPtr sp inputs ∧
             rbOut.readReg64 .r9 = rb.readReg64 .r9 ∧
             rbOut.readReg64 .rax = BitVec.ofNat 64 (inputs.envp.length + 1)⌝ ∗
            X86.regsOwn rbOut) := by
  have hne := (execve_str_ptrs_ne_zero hv).1
  intro rem
  induction rem with
  | zero =>
    intro rb _ hr8 hrax
    have hidx : inputs.envp.length - 0 = inputs.envp.length := Nat.sub_zero _
    rw [hidx] at hrax
    have hAddr : rb.readReg64 .r8 + (rb.readReg64 .rax <<< 3) + 0#64 =
        execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length) := by
      rw [hr8, hrax, BitVec.add_zero]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have : 2 ^ 3 = 8 := rfl
      rw [this, Nat.mul_comm 8]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) (by sep_perm) ?_
    have hNull : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length)) .discarded 0#64 := by
      rw [← ptsToU64G_eq_x86]; exact ExecveStackLayout.envp_null_ptsTo
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hNull) ?_
    -- 0x28: mov rdx, [r8 + rax*8] (= 0)
    let rb1 := rb.writeReg64 .rdx 0#64
    have hs28 : X86.Reaches cfg (base + 0x28#64)
        (X86.codeAt (base + 0x28#64) [0x49#8, 0x8b#8, 0x14#8, 0xc0#8] ∗ X86.regsOwn rb ∗
          X86.ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length)) .discarded 0#64)
        (fun pc' => ⌜pc' = base + 0x2c#64⌝ ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length)) .discarded 0#64) := by
      have h := step_mov_reg64_sib8 (cfg := cfg) (pc := base + 0x28#64) (disp := 0#64)
        (bs := [0x49#8, 0x8b#8, 0x14#8, 0xc0#8]) (dst := .rdx) (base := .r8) (idx := .rax)
        (rb := rb) (q := .discarded) (v := 0#64) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hAddr] at h; simpa [rb1, bv64_add_ofNat] using h
    refine step_bind hc28 hs28 (by sep_perm) ?_
    -- 0x2c: add rax, 1
    let rb2 := (rb1.writeReg64 .rax (BitVec.ofNat 64 (inputs.envp.length + 1))).setRFlags
      (computeAdd .Q64 (BitVec.ofNat 64 inputs.envp.length) 1#64 false rb1.rflags.df).2
    have hs2c : X86.Reaches cfg (base + 0x2c#64)
        (X86.codeAt (base + 0x2c#64) [0x48#8, 0x83#8, 0xc0#8, 0x01#8] ∗ X86.regsOwn rb1)
        (fun pc' => ⌜pc' = base + 0x30#64⌝ ∗ X86.regsOwn rb2) := by
      have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x2c#64) (imm := 1#64)
        (bs := [0x48#8, 0x83#8, 0xc0#8, 0x01#8]) (r := .rax) (rb := rb1)
        (hext _) (by decide) (by decide) (by decide)
      have hr1a : rb1.readReg64 .rax = BitVec.ofNat 64 inputs.envp.length := hrax
      have hadd1 : BitVec.ofNat 64 inputs.envp.length + 1#64 = BitVec.ofNat 64 (inputs.envp.length + 1) := by
        rw [← BitVec.ofNat_add]
      dsimp only at h; rw [hr1a, hadd1] at h; simpa [rb2, bv64_add_ofNat] using h
    refine step_bind hc2c hs2c (by sep_perm) ?_
    -- 0x30: test rdx, rdx
    refine step_bind_exists_pure hc30 (step_test_reg64_self (cfg := cfg) (pc := base + 0x30#64)
      (bs := [0x48#8, 0x85#8, 0xd2#8]) (r := .rdx) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb3 hag3 => ?_
    have hr3 : ∀ r, rb3.readReg64 r = rb2.readReg64 r := fun r => agreeExcept_af_regs hag3 r
    have h3df : rb3.rflags.df = rb.rflags.df := by
      have h := agreeExcept_af_df hag3
      simp only [X86Regs.setRFlags, computeLogicFlags, rb2, computeAdd] at h; exact h
    have hjne : evalCond .ne rb3.rflags = false := by
      have hzf := agreeExcept_af_zf hag3
      have hr2d : rb2.readReg64 .rdx = 0#64 := by
        simp only [rb2, rb1, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
          ne_eq, reduceCtorEq, not_false_eq_true]
      dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, hr2d]
      decide
    -- 0x33: jne 0x28 (not taken -> 0x35)
    have hs33 : X86.Reaches cfg (base + 0x33#64)
        (X86.codeAt (base + 0x33#64) [0x75#8, 0xf3#8] ∗ X86.regsOwn rb3)
        (fun pc' => ⌜pc' = base + 0x35#64⌝ ∗ X86.regsOwn rb3) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x33#64) (cc := .ne)
        (disp := 0xfffffffffffffff3#64) (bs := [0x75#8, 0xf3#8]) (rb := rb3)
        (hext _) (by decide) (by decide) (by decide)
      simpa [hjne, bv64_add_ofNat] using h
    rw [bv64_add_ofNat]
    refine step_bind hc33 hs33 (by sep_perm) ?_
    refine reaches_refl_pure rfl ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb3)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.regsOwn rb3 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact X86.pure_sepConj_intro_left
      ⟨hr3 .rsp, h3df, hr3 .rbx, hr3 .rbp, hr3 .r12, hr3 .r13, hr3 .r14, hr3 .r15,
       hr3 .rsi, (hr3 .r8).trans hr8, hr3 .r9, hr3 .rax⟩ X86.Entails.rfl
  | succ rem' ih =>
    intro rb hrem hr8 hrax
    let idx := inputs.envp.length - (rem' + 1)
    have hidxLt : idx < inputs.envp.length := by omega
    have hidxSucc : inputs.envp.length - rem' = idx + 1 := by omega
    let ptr := (execveEnvpAddrs inputs)[idx]'(by
      simp [execveEnvpAddrs, ElfInitCore.execveEnvpAddrsFor, ElfInitCore.packCStringList_eq, hidxLt])
    have hPtrNe : ptr ≠ 0#64 := hne idx hidxLt
    have hAddr : rb.readReg64 .r8 + (rb.readReg64 .rax <<< 3) + 0#64 =
        execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * idx) := by
      rw [hr8, hrax, BitVec.add_zero]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have : 2 ^ 3 = 8 := rfl
      rw [this, Nat.mul_comm 8]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) (by sep_perm) ?_
    have hEnt : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * idx)) .discarded ptr := by
      rw [← ptsToU64G_eq_x86]; exact ExecveStackLayout.envp_ptr_ptsTo hidxLt
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hEnt) ?_
    -- 0x28: mov rdx, [r8 + rax*8] (= ptr ≠ 0)
    let rb1 := rb.writeReg64 .rdx ptr
    have hs28 : X86.Reaches cfg (base + 0x28#64)
        (X86.codeAt (base + 0x28#64) [0x49#8, 0x8b#8, 0x14#8, 0xc0#8] ∗ X86.regsOwn rb ∗
          X86.ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * idx)) .discarded ptr)
        (fun pc' => ⌜pc' = base + 0x2c#64⌝ ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * idx)) .discarded ptr) := by
      have h := step_mov_reg64_sib8 (cfg := cfg) (pc := base + 0x28#64) (disp := 0#64)
        (bs := [0x49#8, 0x8b#8, 0x14#8, 0xc0#8]) (dst := .rdx) (base := .r8) (idx := .rax)
        (rb := rb) (q := .discarded) (v := ptr) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hAddr] at h; simpa [rb1, bv64_add_ofNat] using h
    refine step_bind hc28 hs28 (by sep_perm) ?_
    -- 0x2c: add rax, 1
    let rb2 := (rb1.writeReg64 .rax (BitVec.ofNat 64 (idx + 1))).setRFlags
      (computeAdd .Q64 (BitVec.ofNat 64 idx) 1#64 false rb1.rflags.df).2
    have hs2c : X86.Reaches cfg (base + 0x2c#64)
        (X86.codeAt (base + 0x2c#64) [0x48#8, 0x83#8, 0xc0#8, 0x01#8] ∗ X86.regsOwn rb1)
        (fun pc' => ⌜pc' = base + 0x30#64⌝ ∗ X86.regsOwn rb2) := by
      have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x2c#64) (imm := 1#64)
        (bs := [0x48#8, 0x83#8, 0xc0#8, 0x01#8]) (r := .rax) (rb := rb1)
        (hext _) (by decide) (by decide) (by decide)
      have hr1a : rb1.readReg64 .rax = BitVec.ofNat 64 idx := hrax
      have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by rw [← BitVec.ofNat_add]
      dsimp only at h; rw [hr1a, hadd1] at h; simpa [rb2, bv64_add_ofNat] using h
    refine step_bind hc2c hs2c (by sep_perm) ?_
    -- 0x30: test rdx, rdx
    refine step_bind_exists_pure hc30 (step_test_reg64_self (cfg := cfg) (pc := base + 0x30#64)
      (bs := [0x48#8, 0x85#8, 0xd2#8]) (r := .rdx) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb3 hag3 => ?_
    have hr3 : ∀ r, rb3.readReg64 r = rb2.readReg64 r := fun r => agreeExcept_af_regs hag3 r
    have h3df : rb3.rflags.df = rb.rflags.df := by
      have h := agreeExcept_af_df hag3
      simp only [X86Regs.setRFlags, computeLogicFlags, rb2, computeAdd] at h; exact h
    have hjne : evalCond .ne rb3.rflags = true := by
      have hzf := agreeExcept_af_zf hag3
      have hr2d : rb2.readReg64 .rdx = ptr := by
        simp only [rb2, rb1, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
          ne_eq, reduceCtorEq, not_false_eq_true]
      dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, hr2d, opSizeMask, bv64_and_mask64_ti]
      simp [beq_eq_false_iff_ne.mpr hPtrNe]
    -- 0x33: jne 0x28 (taken)
    have hs33 : X86.Reaches cfg (base + 0x33#64)
        (X86.codeAt (base + 0x33#64) [0x75#8, 0xf3#8] ∗ X86.regsOwn rb3)
        (fun pc' => ⌜pc' = base + 0x28#64⌝ ∗ X86.regsOwn rb3) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x33#64) (cc := .ne)
        (disp := 0xfffffffffffffff3#64) (bs := [0x75#8, 0xf3#8]) (rb := rb3)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only [List.length_cons, List.length_nil] at h
      have hpc : base + 0x33#64 + 2#64 + 0xfffffffffffffff3#64 = base + 0x28#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
      rw [hjne, hpc] at h; simpa using h
    rw [bv64_add_ofNat]
    refine step_bind hc33 hs33 (by sep_perm) ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb3 ∗
              ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) ∗ _)) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
    have hIH := ih rb3 (by omega) ((hr3 .r8).trans hr8) ((hr3 .rax).trans (by rw [hidxSucc]; rfl))
    refine X86.Reaches.mono_post (fun pc' => ?_) hIH
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
    refine X86.sepConj_mono_left _ (pure_mono_ent fun h => ?_)
    exact ⟨h.1.trans (hr3 .rsp), h.2.1.trans h3df, h.2.2.1.trans (hr3 .rbx),
      h.2.2.2.1.trans (hr3 .rbp), h.2.2.2.2.1.trans (hr3 .r12),
      h.2.2.2.2.2.1.trans (hr3 .r13), h.2.2.2.2.2.2.1.trans (hr3 .r14),
      h.2.2.2.2.2.2.2.1.trans (hr3 .r15), h.2.2.2.2.2.2.2.2.1.trans (hr3 .rsi),
      h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1.trans (hr3 .r9), h.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 3. `auxv` Scan Loop (`0x42..0x5f`) -/

private theorem init_libc_auxv_loop
    {cfg : RunCfg} {base sp phdrAddr entryAddr : BitVec 64}
    {inputs : ProcessInputs} {phnum : Nat} {slice : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hv : ProcessInputs.Valid inputs)
    (hc42 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x42#64) [0x48#8, 0x83#8, 0xc0#8, 0x10#8])
    (hc46 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x46#64) [0x48#8, 0x8b#8, 0x10#8])
    (hc49 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x49#64) [0x48#8, 0x85#8, 0xd2#8])
    (hc4c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x4c#64) [0x74#8, 0x11#8])
    (hc4e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x4e#64) [0x48#8, 0x83#8, 0xfa#8, 0x25#8])
    (hc52 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x52#64) [0x77#8, 0xee#8])
    (hc54 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x54#64) [0x48#8, 0x8b#8, 0x48#8, 0x08#8])
    (hc58 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x58#64) [0x48#8, 0x89#8, 0x4c#8, 0xd4#8, 0x20#8])
    (hc5d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x5d#64) [0xeb#8, 0xe3#8]) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    ∀ (rem : Nat) (rb : X86Regs) (aux : List (BitVec 64)),
      rem ≤ pairs.length →
      (hauxLen : aux.length = 38) →
      rb.readReg64 .rax = execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (pairs.length - rem)) →
      (∀ (t : Nat) (ht : t < 38),
        aux[t]'(by omega) = ElfInitCore.scanAuxvPairs (pairs.take (pairs.length - rem)) (BitVec.ofNat 64 t)) →
      X86.Reaches cfg (base + 0x46#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗
          u64Arr (rb.readReg64 .rsp + 0x20#64) aux ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr)
        (fun pc' => ⌜pc' = base + 0x5f#64⌝ ∗
          ∃ₛ rbOut : X86Regs, ∃ₛ auxOut : List (BitVec 64),
            ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
             rbOut.rflags.df = rb.rflags.df ∧
             rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
             rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
             rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
             rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
             rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
             rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
             rbOut.readReg64 .rsi = rb.readReg64 .rsi ∧
             rbOut.readReg64 .r9 = rb.readReg64 .r9 ∧
             auxOut.length = 38 ∧
             (∀ (t : Nat) (_ht : t < 38),
               auxOut[t]? = some (ElfInitCore.scanAuxvPairs pairs (BitVec.ofNat 64 t)))⌝ ∗
            X86.regsOwn rbOut ∗
            u64Arr (rb.readReg64 .rsp + 0x20#64) auxOut) := by
  intro pairs rem
  induction rem with
  | zero =>
    intro rb aux _ hauxLen hrax hinv
    have hidx : pairs.length - 0 = pairs.length := Nat.sub_zero _
    rw [hidx] at hrax hinv
    refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) (by sep_perm) ?_
    have hNull : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * pairs.length)) .discarded 0#64 := by
      rw [← ptsToU64G_eq_x86]
      exact X86.Entails.trans ExecveStackLayout.auxv_null_ptsTo (X86.sepConj_elim_left _ _)
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hNull) ?_
    -- 0x46: mov rdx, [rax] (= 0)
    let rb1 := rb.writeReg64 .rdx 0#64
    have hs46 : X86.Reaches cfg (base + 0x46#64)
        (X86.codeAt (base + 0x46#64) [0x48#8, 0x8b#8, 0x10#8] ∗ X86.regsOwn rb ∗
          X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * pairs.length)) .discarded 0#64)
        (fun pc' => ⌜pc' = base + 0x49#64⌝ ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * pairs.length)) .discarded 0#64) := by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x46#64) (disp := 0#64)
        (bs := [0x48#8, 0x8b#8, 0x10#8]) (dst := .rdx) (base := .rax) (rb := rb)
        (q := .discarded) (v := 0#64) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrax, BitVec.add_zero] at h; simpa [rb1, bv64_add_ofNat] using h
    refine step_bind hc46 hs46 (by sep_perm) ?_
    -- 0x49: test rdx, rdx
    refine step_bind_exists_pure hc49 (step_test_reg64_self (cfg := cfg) (pc := base + 0x49#64)
      (bs := [0x48#8, 0x85#8, 0xd2#8]) (r := .rdx) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb2 hag2 => ?_
    have hr2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => agreeExcept_af_regs hag2 r
    have h2df : rb2.rflags.df = rb.rflags.df := by
      have h := agreeExcept_af_df hag2; simp only [X86Regs.setRFlags, computeLogicFlags, rb1] at h; exact h
    have hje : evalCond .e rb2.rflags = true := by
      have hzf := agreeExcept_af_zf hag2; dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, rb1, readReg64_writeReg64_self]
      decide
    -- 0x4c: je 0x5f (taken)
    have hs4c : X86.Reaches cfg (base + 0x4c#64)
        (X86.codeAt (base + 0x4c#64) [0x74#8, 0x11#8] ∗ X86.regsOwn rb2)
        (fun pc' => ⌜pc' = base + 0x5f#64⌝ ∗ X86.regsOwn rb2) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x4c#64) (cc := .e) (disp := 0x11#64)
        (bs := [0x74#8, 0x11#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      simpa [hje, bv64_add_ofNat] using h
    rw [bv64_add_ofNat]
    refine step_bind hc4c hs4c (by sep_perm) ?_
    refine reaches_refl_pure rfl ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb2)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ aux)
    have hinvFull : ∀ (t : Nat) (ht : t < 38),
        aux[t]? = some (ElfInitCore.scanAuxvPairs pairs (BitVec.ofNat 64 t)) := by
      intro t ht
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (by simpa [List.take_length] using hinv t ht)
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.regsOwn rb2 ∗ u64Arr (rb.readReg64 .rsp + 0x20#64) aux) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact X86.pure_sepConj_intro_left
      ⟨hr2 .rsp, h2df, hr2 .rbx, hr2 .rbp, hr2 .r12, hr2 .r13, hr2 .r14, hr2 .r15,
       hr2 .rsi, hr2 .r9, hauxLen, hinvFull⟩ X86.Entails.rfl
  | succ rem' ih =>
    intro rb aux hrem hauxLen hrax hinv
    let idx := pairs.length - (rem' + 1)
    have hidxLt : idx < pairs.length := by omega
    have hidxSucc : pairs.length - rem' = idx + 1 := by omega
    let tag := (pairs[idx]'hidxLt).1
    let val := (pairs[idx]'hidxLt).2
    have hTagNe : tag ≠ 0#64 :=
      ElfInitCore.execveAuxvEntries_tag_ne_zero_for (cfg := x86ElfCfg) phdrAddr 56 phnum entryAddr
        hv.2.1.1 (pairs[idx]'hidxLt) (List.getElem_mem hidxLt)
    refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) (by sep_perm) ?_
    have hEnt : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        (X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * idx)) .discarded tag ∗
         X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * idx) + 8#64) .discarded val) := by
      rw [← ptsToU64G_eq_x86, ← ptsToU64G_eq_x86, bv64_add_ofNat]
      exact ExecveStackLayout.auxv_entry_ptsTo (sp := sp) (inputs := inputs)
        (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr) hidxLt
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hEnt) ?_
    -- 0x46: mov rdx, [rax] (= tag ≠ 0)
    let rb1 := rb.writeReg64 .rdx tag
    have hs46 : X86.Reaches cfg (base + 0x46#64)
        (X86.codeAt (base + 0x46#64) [0x48#8, 0x8b#8, 0x10#8] ∗ X86.regsOwn rb ∗
          X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * idx)) .discarded tag)
        (fun pc' => ⌜pc' = base + 0x49#64⌝ ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * idx)) .discarded tag) := by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x46#64) (disp := 0#64)
        (bs := [0x48#8, 0x8b#8, 0x10#8]) (dst := .rdx) (base := .rax) (rb := rb)
        (q := .discarded) (v := tag) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrax, BitVec.add_zero] at h; simpa [rb1, bv64_add_ofNat] using h
    refine step_bind hc46 hs46 (by sep_perm) ?_
    -- 0x49: test rdx, rdx
    refine step_bind_exists_pure hc49 (step_test_reg64_self (cfg := cfg) (pc := base + 0x49#64)
      (bs := [0x48#8, 0x85#8, 0xd2#8]) (r := .rdx) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb2 hag2 => ?_
    have hr2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => agreeExcept_af_regs hag2 r
    have h2df : rb2.rflags.df = rb.rflags.df := by
      have h := agreeExcept_af_df hag2; simp only [X86Regs.setRFlags, computeLogicFlags, rb1] at h; exact h
    have hje : evalCond .e rb2.rflags = false := by
      have hzf := agreeExcept_af_zf hag2
      have hr1d : rb1.readReg64 .rdx = tag := by simp only [rb1, readReg64_writeReg64_self]
      dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, hr1d, opSizeMask, bv64_and_mask64_ti]
      simp [beq_eq_false_iff_ne.mpr hTagNe]
    -- 0x4c: je 0x5f (not taken -> 0x4e)
    have hs4c : X86.Reaches cfg (base + 0x4c#64)
        (X86.codeAt (base + 0x4c#64) [0x74#8, 0x11#8] ∗ X86.regsOwn rb2)
        (fun pc' => ⌜pc' = base + 0x4e#64⌝ ∗ X86.regsOwn rb2) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x4c#64) (cc := .e) (disp := 0x11#64)
        (bs := [0x74#8, 0x11#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      simpa [hje, bv64_add_ofNat] using h
    rw [bv64_add_ofNat]
    refine step_bind hc4c hs4c (by sep_perm) ?_
    -- 0x4e: cmp rdx, 0x25
    let rb3 := rb2.setRFlags (computeSub .Q64 tag 0x25#64 false rb2.rflags.df).2
    have hs4e : X86.Reaches cfg (base + 0x4e#64)
        (X86.codeAt (base + 0x4e#64) [0x48#8, 0x83#8, 0xfa#8, 0x25#8] ∗ X86.regsOwn rb2)
        (fun pc' => ⌜pc' = base + 0x52#64⌝ ∗ X86.regsOwn rb3) := by
      have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x4e#64) (imm := 0x25#64)
        (bs := [0x48#8, 0x83#8, 0xfa#8, 0x25#8]) (r := .rdx) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      have hr2d : rb2.readReg64 .rdx = tag := hr2 .rdx
      dsimp only at h; rw [hr2d] at h; simpa [rb3, bv64_add_ofNat] using h
    refine step_bind hc4e hs4e (by sep_perm) ?_
    have hNextRax : execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * idx) + 0x10#64 =
        execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (pairs.length - rem')) := by
      rw [hidxSucc, BitVec.add_assoc]
      congr 1; rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    -- Shared tail from 0x42 (`add rax, 0x10` -> IH)
    have hTail : ∀ (rbT : X86Regs) (auxT : List (BitVec 64)),
        (hLenT : auxT.length = 38) →
        rbT.readReg64 .rax = execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * idx) →
        rbT.readReg64 .rsp = rb.readReg64 .rsp →
        rbT.rflags.df = rb.rflags.df →
        rbT.readReg64 .rbx = rb.readReg64 .rbx →
        rbT.readReg64 .rbp = rb.readReg64 .rbp →
        rbT.readReg64 .r12 = rb.readReg64 .r12 →
        rbT.readReg64 .r13 = rb.readReg64 .r13 →
        rbT.readReg64 .r14 = rb.readReg64 .r14 →
        rbT.readReg64 .r15 = rb.readReg64 .r15 →
        rbT.readReg64 .rsi = rb.readReg64 .rsi →
        rbT.readReg64 .r9 = rb.readReg64 .r9 →
        (∀ (t : Nat) (ht : t < 38),
          auxT[t]'(by omega) = ElfInitCore.scanAuxvPairs (pairs.take (idx + 1)) (BitVec.ofNat 64 t)) →
        X86.Reaches cfg (base + 0x42#64)
          (X86.codeAt base slice ∗ X86.regsOwn rbT ∗
            u64Arr (rb.readReg64 .rsp + 0x20#64) auxT ∗
            ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr)
          (fun pc' => ⌜pc' = base + 0x5f#64⌝ ∗
            ∃ₛ rbOut : X86Regs, ∃ₛ auxOut : List (BitVec 64),
              ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
               rbOut.rflags.df = rb.rflags.df ∧
               rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
               rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
               rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
               rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
               rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
               rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
               rbOut.readReg64 .rsi = rb.readReg64 .rsi ∧
               rbOut.readReg64 .r9 = rb.readReg64 .r9 ∧
               auxOut.length = 38 ∧
               (∀ (t : Nat) (ht : t < 38),
                 auxOut[t]? = some (ElfInitCore.scanAuxvPairs pairs (BitVec.ofNat 64 t)))⌝ ∗
              X86.regsOwn rbOut ∗
              u64Arr (rb.readReg64 .rsp + 0x20#64) auxOut) := by
      intro rbT auxT hLenT hraxT hrspT hdfT hrbxT hrbpT hr12T hr13T hr14T hr15T hrsiT hr9T hinvT
      let rbN := (rbT.writeReg64 .rax (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (pairs.length - rem')))).setRFlags
        (computeAdd .Q64 (rbT.readReg64 .rax) 0x10#64 false rbT.rflags.df).2
      have hs42 : X86.Reaches cfg (base + 0x42#64)
          (X86.codeAt (base + 0x42#64) [0x48#8, 0x83#8, 0xc0#8, 0x10#8] ∗ X86.regsOwn rbT)
          (fun pc' => ⌜pc' = base + 0x46#64⌝ ∗ X86.regsOwn rbN) := by
        have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x42#64) (imm := 0x10#64)
          (bs := [0x48#8, 0x83#8, 0xc0#8, 0x10#8]) (r := .rax) (rb := rbT)
          (hext _) (by decide) (by decide) (by decide)
        dsimp only at h; rw [hraxT, hNextRax] at h; simpa [rbN, hraxT, bv64_add_ofNat] using h
      refine step_bind hc42 hs42 (by sep_perm) ?_
      have hIH := ih rbN auxT (by omega) hLenT rfl (by simpa [hidxSucc] using hinvT)
      have hrNsp : rbN.readReg64 .rsp = rb.readReg64 .rsp := hrspT
      rw [hrNsp] at hIH
      refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hIH)
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => X86.sepExists_mono fun auxOut => ?_)
      refine X86.sepConj_mono_left _ (pure_mono_ent fun h => ?_)
      have hNdf : rbN.rflags.df = rb.rflags.df := by
        simp only [rbN, rflags_df_setRFlags_ti, computeAdd_df_ti, hdfT]
      exact ⟨h.1, h.2.1.trans hNdf, h.2.2.1.trans hrbxT, h.2.2.2.1.trans hrbpT,
        h.2.2.2.2.1.trans hr12T, h.2.2.2.2.2.1.trans hr13T, h.2.2.2.2.2.2.1.trans hr14T,
        h.2.2.2.2.2.2.2.1.trans hr15T, h.2.2.2.2.2.2.2.2.1.trans hrsiT,
        h.2.2.2.2.2.2.2.2.2.1.trans hr9T, h.2.2.2.2.2.2.2.2.2.2⟩
    by_cases hgt : 37 < tag.toNat
    · -- tag > 37: `ja 0x42` taken, `aux` unchanged
      have hja : evalCond .a rb3.rflags = true := by
        change evalCond .a (computeSub .Q64 tag 0x25#64 false rb2.rflags.df).2 = true
        rw [evalCond_ja_subFlags]
        exact decide_eq_true (BitVec.lt_def.mpr (by change 37 < tag.toNat; omega))
      have hs52 : X86.Reaches cfg (base + 0x52#64)
          (X86.codeAt (base + 0x52#64) [0x77#8, 0xee#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x42#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x52#64) (cc := .a)
          (disp := 0xffffffffffffffee#64) (bs := [0x77#8, 0xee#8]) (rb := rb3)
          (hext _) (by decide) (by decide) (by decide)
        dsimp only [List.length_cons, List.length_nil] at h
        have hpc : base + 0x52#64 + 2#64 + 0xffffffffffffffee#64 = base + 0x42#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
        rw [hja, hpc] at h; simpa using h
      refine step_bind hc52 hs52 (by sep_perm) ?_
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb3 ∗
                u64Arr (rb.readReg64 .rsp + 0x20#64) aux ∗
                ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
      refine hTail rb3 aux hauxLen ((hr2 .rax).trans hrax) (hr2 .rsp)
        (by simp only [rb3, rflags_df_setRFlags_ti, computeSub_df_ti, h2df]) (hr2 .rbx) (hr2 .rbp) (hr2 .r12) (hr2 .r13)
        (hr2 .r14) (hr2 .r15) (hr2 .rsi) (hr2 .r9) ?_
      intro t ht
      rw [scanAuxvPairs_take_succ pairs hidxLt]
      have hneq : tag ≠ BitVec.ofNat 64 t := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp only [tag] at hneq
      simp only [hneq, ↓reduceIte]
      exact hinv t ht
    · -- tag ≤ 37: `ja 0x42` not taken; store `val` into `aux[tag.toNat]`
      have hle : tag.toNat < 38 := by omega
      have hja : evalCond .a rb3.rflags = false := by
        change evalCond .a (computeSub .Q64 tag 0x25#64 false rb2.rflags.df).2 = false
        rw [evalCond_ja_subFlags]
        exact decide_eq_false (fun h => by have := BitVec.lt_def.mp h; change 37 < tag.toNat at this; omega)
      have hs52 : X86.Reaches cfg (base + 0x52#64)
          (X86.codeAt (base + 0x52#64) [0x77#8, 0xee#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x54#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x52#64) (cc := .a)
          (disp := 0xffffffffffffffee#64) (bs := [0x77#8, 0xee#8]) (rb := rb3)
          (hext _) (by decide) (by decide) (by decide)
        simpa [hja, bv64_add_ofNat] using h
      refine step_bind hc52 hs52 (by sep_perm) ?_
      -- 0x54: mov rcx, [rax + 8] (= val)
      let rb4 := rb3.writeReg64 .rcx val
      have hs54 : X86.Reaches cfg (base + 0x54#64)
          (X86.codeAt (base + 0x54#64) [0x48#8, 0x8b#8, 0x48#8, 0x08#8] ∗ X86.regsOwn rb3 ∗
            X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * idx) + 8#64) .discarded val)
          (fun pc' => ⌜pc' = base + 0x58#64⌝ ∗ X86.regsOwn rb4 ∗
            X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * idx) + 8#64) .discarded val) := by
        have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x54#64) (disp := 8#64)
          (bs := [0x48#8, 0x8b#8, 0x48#8, 0x08#8]) (dst := .rcx) (base := .rax) (rb := rb3)
          (q := .discarded) (v := val) (hext _) (by decide) (by decide) (by decide)
        have hr3a : rb3.readReg64 .rax = execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * idx) :=
          (hr2 .rax).trans hrax
        dsimp only at h; rw [hr3a] at h; simpa [rb4, bv64_add_ofNat] using h
      refine step_bind hc54 hs54 (by sep_perm) ?_
      -- 0x58: mov [rsp + rdx*8 + 0x20], rcx
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (u64Arr (rb.readReg64 .rsp + 0x20#64) aux ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus _ aux tag.toNat (by omega))) ?_
      have hSlotAddr : rb4.readReg64 .rsp + (rb4.readReg64 .rdx <<< 3) + 0x20#64 =
          rb.readReg64 .rsp + 0x20#64 + BitVec.ofNat 64 (8 * tag.toNat) := by
        have hr4sp : rb4.readReg64 .rsp = rb.readReg64 .rsp := hr2 .rsp
        have hr4dx : rb4.readReg64 .rdx = tag := hr2 .rdx
        rw [hr4sp, hr4dx, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [BitVec.add_comm]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        have : 2 ^ 3 = 8 := rfl
        rw [this, Nat.mul_comm 8]
      have hs58 : X86.Reaches cfg (base + 0x58#64)
          (X86.codeAt (base + 0x58#64) [0x48#8, 0x89#8, 0x4c#8, 0xd4#8, 0x20#8] ∗ X86.regsOwn rb4 ∗
            X86.ptsToU64 (rb.readReg64 .rsp + 0x20#64 + BitVec.ofNat 64 (8 * tag.toNat)) .full (aux[tag.toNat]'(by omega)))
          (fun pc' => ⌜pc' = base + 0x5d#64⌝ ∗ X86.regsOwn rb4 ∗
            X86.ptsToU64 (rb.readReg64 .rsp + 0x20#64 + BitVec.ofNat 64 (8 * tag.toNat)) .full val) := by
        have h := step_mov_sib8_reg64_ptsTo (cfg := cfg) (pc := base + 0x58#64) (disp := 0x20#64)
          (bs := [0x48#8, 0x89#8, 0x4c#8, 0xd4#8, 0x20#8]) (base := .rsp) (idx := .rdx) (src := .rcx)
          (rb := rb4) (vOld := aux[tag.toNat]'(by omega)) (hext _) (by decide) (by decide) (by decide)
        have hr4c : rb4.readReg64 .rcx = val := rfl
        dsimp only at h; rw [hSlotAddr, hr4c] at h; simpa [bv64_add_ofNat] using h
      refine step_bind hc58 hs58 (by sep_perm) ?_
      -- Reassemble `u64Arr` with `aux.set tag.toNat val`
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ ((X86.ptsToU64 (rb.readReg64 .rsp + 0x20#64 + BitVec.ofNat 64 (8 * tag.toNat)) .full val ∗
                (∀ₛ v' : BitVec 64,
                  X86.ptsToU64 (rb.readReg64 .rsp + 0x20#64 + BitVec.ofNat 64 (8 * tag.toNat)) .full v' -∗
                    u64Arr (rb.readReg64 .rsp + 0x20#64) (aux.set tag.toNat v'))) ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
        (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepForall_elim _ val))
          (sepImp_elim_right_ti _ _))) ?_
      -- 0x5d: jmp 0x42
      have hs5d : X86.Reaches cfg (base + 0x5d#64)
          (X86.codeAt (base + 0x5d#64) [0xeb#8, 0xe3#8] ∗ X86.regsOwn rb4)
          (fun pc' => ⌜pc' = base + 0x42#64⌝ ∗ X86.regsOwn rb4) := by
        have h := step_jmp_rel (cfg := cfg) (pc := base + 0x5d#64) (disp := 0xffffffffffffffe3#64)
          (bs := [0xeb#8, 0xe3#8]) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
        dsimp only [List.length_cons, List.length_nil] at h
        have hpc : base + 0x5d#64 + 2#64 + 0xffffffffffffffe3#64 = base + 0x42#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [hpc] at h; exact h
      refine step_bind hc5d hs5d (by sep_perm) ?_
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb4 ∗
                u64Arr (rb.readReg64 .rsp + 0x20#64) (aux.set tag.toNat val) ∗
                ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
      refine hTail rb4 (aux.set tag.toNat val) (by simp [hauxLen]) ((hr2 .rax).trans hrax)
        (hr2 .rsp) (by simp only [rb4, rb3, rflags_df_writeReg64_ti, rflags_df_setRFlags_ti, computeSub_df_ti, h2df]) (hr2 .rbx) (hr2 .rbp)
        (hr2 .r12) (hr2 .r13) (hr2 .r14) (hr2 .r15) (hr2 .rsi) (hr2 .r9) ?_
      intro t ht
      rw [scanAuxvPairs_take_succ pairs hidxLt]
      by_cases hteq : tag.toNat = t
      · have hbv : tag = BitVec.ofNat 64 t := BitVec.eq_of_toNat_eq (by simp [hteq]; omega)
        simp only [List.getElem_set, hteq, ↓reduceIte]
        simp only [tag] at hbv; simp [hbv, val]
      · have hbv : tag ≠ BitVec.ofNat 64 t := by
          intro h; apply hteq; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this; omega
        simp only [List.getElem_set, hteq, ↓reduceIte]
        simp only [tag] at hbv; simp only [hbv, ↓reduceIte]
        exact hinv t ht

/-! ## 4. `progname` Scan Loop (`0xc5..0xda`) -/

private theorem step_test_reg8_lo_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 (Reg8.lowOfReg64 r)) (.reg8 (Reg8.lowOfReg64 r)), bs.length)) :
    let v := ((rb.readReg64 r).truncate 8).zeroExtend 64
    let rf := (computeLogicFlags .B8 v rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbF : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rbF⌝ ∗
          X86.regsOwn rbF) := by
  intro v rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hlow : s.readReg8 (Reg8.lowOfReg64 r) = (s.readReg64 r).truncate 8 := by
    have hto : (Reg8.lowOfReg64 r).toReg64 = r := by cases r <;> rfl
    have hhi : (Reg8.lowOfReg64 r).isHigh = false := by cases r <;> rfl
    unfold CpuState.readReg8 CpuState.readReg64
    rw [hto, hhi]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hand : (((s.readReg64 r).truncate 8).zeroExtend 64 &&&
      ((s.readReg64 r).truncate 8).zeroExtend 64) &&& opSizeMask .B8 =
      ((s.readReg64 r).truncate 8).zeroExtend 64 := by
    rw [BitVec.and_self, opSizeMask]
    have hlt : ((s.readReg64 r).truncate 8).toNat < 256 := ((s.readReg64 r).truncate 8).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hlt2 : (s.readReg64 r).toNat % 2 ^ 8 % 2 ^ 64 < 256 := by omega
    exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt hlt2)
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize]
  rw [hlow, hand]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cmp_al_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.reg8 .al) (.imm imm), bs.length)) :
    let v := ((rb.readReg64 .rax).truncate 8).zeroExtend 64
    let rhs := imm &&& opSizeMask .B8
    let rf := (computeSub .B8 v rhs false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro v rhs rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hal : s.readReg8 .al = (s.readReg64 .rax).truncate 8 := by
    unfold CpuState.readReg8 CpuState.readReg64
    simp only [Reg8.toReg64, Reg8.isHigh, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize]
  rw [hal]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem init_libc_progname_loop
    {cfg : RunCfg} {base strAddr progAddr : BitVec 64}
    {slice strBytes : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hLen264 : strBytes.length ≤ 2 ^ 64)
    (hNulEnd : ∃ k < strBytes.length, strBytes[k]? = some 0#8)
    (hLastNul : ∀ k (_ : strBytes.length = k + 1), strBytes[k]'(by omega) = 0#8)
    (hc5 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc5#64) [0x48#8, 0x83#8, 0xc6#8, 0x01#8])
    (hc9 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc9#64) [0x0f#8, 0xb6#8, 0x46#8, 0xff#8])
    (hcd : X86.codeAt base slice ⊢ X86.codeAt (base + 0xcd#64) [0x84#8, 0xc0#8])
    (hcf : X86.codeAt base slice ⊢ X86.codeAt (base + 0xcf#64) [0x74#8, 0x09#8])
    (hd1 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xd1#64) [0x3c#8, 0x2f#8])
    (hd3 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xd3#64) [0x75#8, 0xf0#8])
    (hd5 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xd5#64) [0x48#8, 0x89#8, 0x32#8])
    (hd8 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xd8#64) [0xeb#8, 0xeb#8]) :
    ∀ (rem : Nat) (rb : X86Regs) (curProg : BitVec 64),
      0 < rem →
      rem ≤ strBytes.length →
      rb.readReg64 .rdx = progAddr →
      rb.readReg64 .rsi = strAddr + BitVec.ofNat 64 (strBytes.length - rem + 1) →
      X86.Reaches cfg (base + 0xc9#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗
          X86.ptsTo strAddr .discarded strBytes ∗
          X86.ptsToU64 progAddr .full curProg)
        (fun pc' => ⌜pc' = base + 0xda#64⌝ ∗
          ∃ₛ rbOut : X86Regs, ∃ₛ progOut : BitVec 64,
            ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
             rbOut.rflags.df = rb.rflags.df ∧
             rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
             rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
             rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
             rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
             rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
             rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
             rbOut.readReg64 .r9 = rb.readReg64 .r9⌝ ∗
            X86.regsOwn rbOut ∗
            X86.ptsToU64 progAddr .full progOut) := by
  have _ := hNulEnd
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ rem' ih =>
    intro rb curProg _ hrem hrdx hrsi
    let idx := strBytes.length - (rem' + 1)
    have hidxLt : idx < strBytes.length := by omega
    let b := strBytes[idx]'hidxLt
    have hByteSub : X86.ptsTo strAddr .discarded strBytes ⊢
        X86.ptsTo (strAddr + BitVec.ofNat 64 idx) .discarded [b] := by
      have h := ptsTo_subslice_discarded (base := strAddr) (bs := strBytes) (off := idx) (len := 1)
        (by omega) hLen264
      have htake : (strBytes.drop idx).take 1 = [b] := by
        apply List.ext_getElem (by simp; omega)
        intro j hj1 hj2
        have hj0 : j = 0 := by simp at hj2; omega
        subst hj0; simp [b]
      rw [htake] at h; exact h
    have hRsiM1 : rb.readReg64 .rsi + 0xffffffffffffffff#64 = strAddr + BitVec.ofNat 64 idx := by
      rw [hrsi, BitVec.add_assoc]
      exact congrArg (strAddr + ·) (by
        have h1 : BitVec.ofNat 64 (idx + 1) = BitVec.ofNat 64 idx + 1#64 := BitVec.ofNat_add idx 1
        have h2 : (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 := by decide
        rw [show strBytes.length - (rem' + 1) = idx from rfl, h1, BitVec.add_assoc, h2, BitVec.add_zero])
    refine dup_pers_pre (Q := X86.ptsTo strAddr .discarded strBytes) (by sep_perm) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hByteSub) ?_
    -- 0xc9: movzbl eax, [rsi - 1]
    let rb1 := rb.writeReg64 .rax (b.zeroExtend 64)
    have hsc9 : X86.Reaches cfg (base + 0xc9#64)
        (X86.codeAt (base + 0xc9#64) [0x0f#8, 0xb6#8, 0x46#8, 0xff#8] ∗ X86.regsOwn rb ∗
          X86.ptsTo (strAddr + BitVec.ofNat 64 idx) .discarded [b])
        (fun pc' => ⌜pc' = base + 0xcd#64⌝ ∗ X86.regsOwn rb1 ∗
          X86.ptsTo (strAddr + BitVec.ofNat 64 idx) .discarded [b]) := by
      have h := step_movzx_reg32_mem8 (cfg := cfg) (pc := base + 0xc9#64) (disp := 0xffffffffffffffff#64)
        (bs := [0x0f#8, 0xb6#8, 0x46#8, 0xff#8]) (dst := .rax) (base := .rsi)
        (rb := rb) (q := .discarded) (b := b) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hRsiM1] at h; simpa [rb1, bv64_add_ofNat] using h
    refine step_bind hc9 hsc9 (by sep_perm) ?_
    -- 0xcd: test al, al
    refine step_bind_exists_pure hcd (step_test_reg8_lo_self (cfg := cfg) (pc := base + 0xcd#64)
      (bs := [0x84#8, 0xc0#8]) (r := .rax) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb2 hag2 => ?_
    have hr2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => agreeExcept_af_regs hag2 r
    have h2df : rb2.rflags.df = rb.rflags.df := by
      have h := agreeExcept_af_df hag2; simp only [X86Regs.setRFlags, computeLogicFlags, rb1] at h; exact h
    have hAl : ((rb1.readReg64 .rax).truncate 8).zeroExtend 64 = b.zeroExtend 64 := by
      simp only [rb1, readReg64_writeReg64_self]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
      have hbLt : b.toNat < 256 := b.isLt
      omega
    rw [bv64_add_ofNat]
    by_cases hb0 : b = 0#8
    · -- NUL byte: `je 0xda` taken, exit loop
      have hje : evalCond .e rb2.rflags = true := by
        have hzf := agreeExcept_af_zf hag2; dsimp only [evalCond]; rw [hzf]
        simp only [X86Regs.setRFlags, computeLogicFlags, hAl, hb0]
        decide
      have hscf : X86.Reaches cfg (base + 0xcf#64)
          (X86.codeAt (base + 0xcf#64) [0x74#8, 0x09#8] ∗ X86.regsOwn rb2)
          (fun pc' => ⌜pc' = base + 0xda#64⌝ ∗ X86.regsOwn rb2) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0xcf#64) (cc := .e) (disp := 0x09#64)
          (bs := [0x74#8, 0x09#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
        simpa [hje, bv64_add_ofNat] using h
      refine step_bind hcf hscf (by sep_perm) ?_
      refine reaches_refl_pure rfl ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb2)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ curProg)
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.regsOwn rb2 ∗ X86.ptsToU64 progAddr .full curProg) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      exact X86.pure_sepConj_intro_left
        ⟨hr2 .rsp, h2df, hr2 .rbx, hr2 .rbp, hr2 .r12, hr2 .r13, hr2 .r14, hr2 .r15, hr2 .r9⟩ X86.Entails.rfl
    · -- Non-NUL byte: must have `0 < rem'` (since last byte is `0#8`)
      have hremPos : 0 < rem' := Classical.byContradiction fun h0 => by
        have h0' : rem' = 0 := by omega
        subst h0'
        have hlast := hLastNul idx (by omega)
        exact hb0 hlast
      have hje : evalCond .e rb2.rflags = false := by
        have hzf := agreeExcept_af_zf hag2; dsimp only [evalCond]; rw [hzf]
        simp only [X86Regs.setRFlags, computeLogicFlags, hAl]
        have hbm : b.zeroExtend 64 &&& opSizeMask .B8 = b.zeroExtend 64 := by
          have hlt : b.toNat < 256 := b.isLt
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, opSizeMask, BitVec.toNat_ofNat]
          have hlt2 : b.toNat % 2 ^ 64 < 256 := by omega
          exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt hlt2)
        have hne : b.zeroExtend 64 ≠ 0#64 := by
          intro h; apply hb0
          apply BitVec.eq_of_toNat_eq
          have h0 := congrArg BitVec.toNat h
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h0
          have hlt : b.toNat < 256 := b.isLt
          have hmod : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at h0; exact h0
        rw [hbm]; exact beq_eq_false_iff_ne.mpr hne
      -- 0xcf: je 0xda (not taken -> 0xd1)
      have hscf : X86.Reaches cfg (base + 0xcf#64)
          (X86.codeAt (base + 0xcf#64) [0x74#8, 0x09#8] ∗ X86.regsOwn rb2)
          (fun pc' => ⌜pc' = base + 0xd1#64⌝ ∗ X86.regsOwn rb2) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0xcf#64) (cc := .e) (disp := 0x09#64)
          (bs := [0x74#8, 0x09#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
        simpa [hje, bv64_add_ofNat] using h
      refine step_bind hcf hscf (by sep_perm) ?_
      -- 0xd1: cmp al, 0x2f
      let rb3 := rb2.setRFlags (computeSub .B8 (((rb2.readReg64 .rax).truncate 8).zeroExtend 64) 0x2f#64 false rb2.rflags.df).2
      have hsd1 : X86.Reaches cfg (base + 0xd1#64)
          (X86.codeAt (base + 0xd1#64) [0x3c#8, 0x2f#8] ∗ X86.regsOwn rb2)
          (fun pc' => ⌜pc' = base + 0xd3#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_cmp_al_imm (cfg := cfg) (pc := base + 0xd1#64) (imm := 0x2f#64)
          (bs := [0x3c#8, 0x2f#8]) (rb := rb2)
          (hext _) (by decide) (by decide) (by decide)
        have hm2f : (0x2f#64 &&& opSizeMask .B8) = 0x2f#64 := by decide
        dsimp only at h; rw [hm2f] at h; simpa [rb3, bv64_add_ofNat] using h
      refine step_bind hd1 hsd1 (by sep_perm) ?_
      -- Shared step at 0xc5: `add rsi, 1` -> IH
      have hNextRsi : rb3.readReg64 .rsi + 1#64 = strAddr + BitVec.ofNat 64 (strBytes.length - rem' + 1) := by
        have hr3s : rb3.readReg64 .rsi = strAddr + BitVec.ofNat 64 (idx + 1) := (hr2 .rsi).trans hrsi
        rw [hr3s, BitVec.add_assoc]
        exact congrArg (strAddr + ·) (by rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
      have hStepC5 : ∀ (prog' : BitVec 64),
          X86.Reaches cfg (base + 0xc5#64)
            (X86.codeAt base slice ∗ X86.regsOwn rb3 ∗
              X86.ptsTo strAddr .discarded strBytes ∗
              X86.ptsToU64 progAddr .full prog')
            (fun pc' => ⌜pc' = base + 0xda#64⌝ ∗
              ∃ₛ rbOut : X86Regs, ∃ₛ progOut : BitVec 64,
                ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
                 rbOut.rflags.df = rb.rflags.df ∧
                 rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
                 rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
                 rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
                 rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
                 rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
                 rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
                 rbOut.readReg64 .r9 = rb.readReg64 .r9⌝ ∗
                X86.regsOwn rbOut ∗
                X86.ptsToU64 progAddr .full progOut) := by
        intro prog'
        let rb4 := (rb3.writeReg64 .rsi (strAddr + BitVec.ofNat 64 (strBytes.length - rem' + 1))).setRFlags
          (computeAdd .Q64 (rb3.readReg64 .rsi) 1#64 false rb3.rflags.df).2
        have hsc5 : X86.Reaches cfg (base + 0xc5#64)
            (X86.codeAt (base + 0xc5#64) [0x48#8, 0x83#8, 0xc6#8, 0x01#8] ∗ X86.regsOwn rb3)
            (fun pc' => ⌜pc' = base + 0xc9#64⌝ ∗ X86.regsOwn rb4) := by
          have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0xc5#64) (imm := 1#64)
            (bs := [0x48#8, 0x83#8, 0xc6#8, 0x01#8]) (r := .rsi) (rb := rb3)
            (hext _) (by decide) (by decide) (by decide)
          dsimp only at h; rw [hNextRsi] at h; simpa [rb4, bv64_add_ofNat] using h
        refine step_bind hc5 hsc5 (by sep_perm) ?_
        have hIH := ih rb4 prog' hremPos (by omega) ((hr2 .rdx).trans hrdx) rfl
        refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hIH)
        refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => X86.sepExists_mono fun progOut => ?_)
        refine X86.sepConj_mono_left _ (pure_mono_ent fun h => ?_)
        have h4df : rb4.rflags.df = rb.rflags.df := by
          simp only [rb4, rb3, rflags_df_setRFlags_ti, computeAdd_df_ti, computeSub_df_ti, h2df]
        exact ⟨h.1.trans (hr2 .rsp), h.2.1.trans h4df, h.2.2.1.trans (hr2 .rbx),
          h.2.2.2.1.trans (hr2 .rbp), h.2.2.2.2.1.trans (hr2 .r12),
          h.2.2.2.2.2.1.trans (hr2 .r13), h.2.2.2.2.2.2.1.trans (hr2 .r14),
          h.2.2.2.2.2.2.2.1.trans (hr2 .r15), h.2.2.2.2.2.2.2.2.trans (hr2 .r9)⟩
      by_cases hslash : b = 0x2f#8
      · -- '/' : `jne 0xc5` not taken; store `rsi` to `[rdx]`, `jmp 0xc5`
        have hjne : evalCond .ne rb3.rflags = false := by
          dsimp only [evalCond, rb3, X86Regs.setRFlags, computeSub]
          rw [hr2 .rax, hAl, hslash]
          decide
        have hsd3 : X86.Reaches cfg (base + 0xd3#64)
            (X86.codeAt (base + 0xd3#64) [0x75#8, 0xf0#8] ∗ X86.regsOwn rb3)
            (fun pc' => ⌜pc' = base + 0xd5#64⌝ ∗ X86.regsOwn rb3) := by
          have h := step_jcc_rel (cfg := cfg) (pc := base + 0xd3#64) (cc := .ne)
            (disp := 0xfffffffffffffff0#64) (bs := [0x75#8, 0xf0#8]) (rb := rb3)
            (hext _) (by decide) (by decide) (by decide)
          simpa [hjne, bv64_add_ofNat] using h
        refine step_bind hd3 hsd3 (by sep_perm) ?_
        have hsd5 : X86.Reaches cfg (base + 0xd5#64)
            (X86.codeAt (base + 0xd5#64) [0x48#8, 0x89#8, 0x32#8] ∗ X86.regsOwn rb3 ∗
              X86.ptsToU64 progAddr .full curProg)
            (fun pc' => ⌜pc' = base + 0xd8#64⌝ ∗ X86.regsOwn rb3 ∗
              X86.ptsToU64 progAddr .full (rb3.readReg64 .rsi)) := by
          have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0xd5#64) (disp := 0#64)
            (bs := [0x48#8, 0x89#8, 0x32#8]) (base := .rdx) (src := .rsi) (rb := rb3) (vOld := curProg)
            (hext _) (by decide) (by decide) (by decide)
          have hr3d : rb3.readReg64 .rdx = progAddr := (hr2 .rdx).trans hrdx
          dsimp only at h; rw [hr3d, BitVec.add_zero] at h; simpa [bv64_add_ofNat] using h
        refine step_bind hd5 hsd5 (by sep_perm) ?_
        have hsd8 : X86.Reaches cfg (base + 0xd8#64)
            (X86.codeAt (base + 0xd8#64) [0xeb#8, 0xeb#8] ∗ X86.regsOwn rb3)
            (fun pc' => ⌜pc' = base + 0xc5#64⌝ ∗ X86.regsOwn rb3) := by
          have h := step_jmp_rel (cfg := cfg) (pc := base + 0xd8#64) (disp := 0xffffffffffffffeb#64)
            (bs := [0xeb#8, 0xeb#8]) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
          dsimp only [List.length_cons, List.length_nil] at h
          have hpc : base + 0xd8#64 + 2#64 + 0xffffffffffffffeb#64 = base + 0xc5#64 := by
            rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
          rw [hpc] at h; exact h
        refine step_bind hd8 hsd8 (by sep_perm) ?_
        refine X86.Reaches.mono_pre (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb3 ∗
                  X86.ptsTo strAddr .discarded strBytes ∗
                  X86.ptsToU64 progAddr .full (rb3.readReg64 .rsi)) ∗ _)) ?_
        exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) (hStepC5 (rb3.readReg64 .rsi))
      · -- Not '/': `jne 0xc5` taken
        have hjne : evalCond .ne rb3.rflags = true := by
          dsimp only [evalCond, rb3, X86Regs.setRFlags, computeSub]
          rw [hr2 .rax, hAl]
          have hbm : b.zeroExtend 64 &&& opSizeMask .B8 = b.zeroExtend 64 := by
            have hlt : b.toNat < 256 := b.isLt
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, opSizeMask, BitVec.toNat_ofNat]
            have hlt2 : b.toNat % 2 ^ 64 < 256 := by omega
            exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt hlt2)
          rw [hbm]
          have hne : ((b.zeroExtend 64 - (0x2f#64 &&& opSizeMask .B8)) &&& opSizeMask .B8) ≠ 0#64 := by
            intro h; apply hslash
            have hlt : b.toNat < 256 := b.isLt
            have hm1 : (0x2f#64 &&& opSizeMask .B8) = 0x2f#64 := by decide
            rw [hm1] at h
            have h0 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth,
              opSizeMask, BitVec.toNat_ofNat] at h0
            have hmod : (2 ^ 64 - 47 + b.toNat % 2 ^ 64) % 2 ^ 64 &&& 255 =
                (2 ^ 64 - 47 + b.toNat % 2 ^ 64) % 2 ^ 64 % 256 :=
              Nat.and_two_pow_sub_one_eq_mod _ 8
            rw [hmod] at h0
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ofNat]; omega
          simp [hne]
        have hsd3 : X86.Reaches cfg (base + 0xd3#64)
            (X86.codeAt (base + 0xd3#64) [0x75#8, 0xf0#8] ∗ X86.regsOwn rb3)
            (fun pc' => ⌜pc' = base + 0xc5#64⌝ ∗ X86.regsOwn rb3) := by
          have h := step_jcc_rel (cfg := cfg) (pc := base + 0xd3#64) (cc := .ne)
            (disp := 0xfffffffffffffff0#64) (bs := [0x75#8, 0xf0#8]) (rb := rb3)
            (hext _) (by decide) (by decide) (by decide)
          dsimp only [List.length_cons, List.length_nil] at h
          have hpc : base + 0xd3#64 + 2#64 + 0xfffffffffffffff0#64 = base + 0xc5#64 := by
            rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [hjne, hpc] at h; simpa using h
        refine step_bind hd3 hsd3 (by sep_perm) ?_
        refine X86.Reaches.mono_pre (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb3 ∗
                  X86.ptsTo strAddr .discarded strBytes ∗
                  X86.ptsToU64 progAddr .full curProg) ∗ _)) ?_
        exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) (hStepC5 curProg)

/-! ## 5. Calls (`__init_tls`, `__init_ssp`), UID/GID/Secure Check, & Epilogue (`0xda..0x19d`) -/

private theorem u64Arr_split_345 (base : BitVec 64) (aux : List (BitVec 64)) (hlen : aux.length = 38) :
    u64Arr base aux =
      (u64Arr base (aux.take 3) ∗
       X86.ptsToU64 (base + 0x18#64) .full (aux[3]'(by omega)) ∗
       X86.ptsToU64 (base + 0x20#64) .full (aux[4]'(by omega)) ∗
       X86.ptsToU64 (base + 0x28#64) .full (aux[5]'(by omega)) ∗
       u64Arr (base + 0x30#64) (aux.drop 6)) := by
  have hAux : aux = aux.take 3 ++ [aux[3]'(by omega), aux[4]'(by omega), aux[5]'(by omega)] ++ aux.drop 6 := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    rcases Nat.lt_or_ge i 3 with h3 | h3
    · simp
    · rcases Nat.lt_or_ge i 6 with h6 | h6
      · have hcases : i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases hcases with rfl | rfl | rfl <;> simp
      · simp
  have hApp : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)),
      u64Arr a (xs ++ ys) = (u64Arr a xs ∗ u64Arr (a + BitVec.ofNat 64 (8 * xs.length)) ys) := by
    intro a xs ys
    induction xs generalizing a with
    | nil => simp [u64Arr, X86.emp_sepConj]
    | cons x rest ih =>
      simp only [List.cons_append, u64Arr, ih (a + 8#64), X86.sepConj_assoc, List.length_cons]
      have haddr : a + 8#64 + BitVec.ofNat 64 (8 * rest.length) = a + BitVec.ofNat 64 (8 * (rest.length + 1)) := by
        rw [BitVec.add_assoc]
        exact congrArg (a + ·) (by
          change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * rest.length) = BitVec.ofNat 64 (8 * (rest.length + 1))
          rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
      rw [haddr]
  refine (congrArg (u64Arr base) hAux).trans ?_
  rw [hApp, hApp]
  have hl1 : (aux.take 3).length = 3 := by simp [hlen]
  have hl2 : (aux.take 3 ++ [aux[3]'(by omega), aux[4]'(by omega), aux[5]'(by omega)]).length = 6 := by
    simp [hlen]
  rw [hl1, hl2]
  simp only [u64Arr, X86.sepConj_emp, bv64_add_ofNat, X86.sepConj_assoc]

/-- Isolated security checks (`0xef..0x16d`) and epilogue (`0x195..0x19c`) of `__init_libc`,
    framed away from `tlsOut`, `LibcPostInitCtx`, and unused stack regions. -/
private theorem init_libc_sec_checks_ret
    {cfg : RunCfg} {base rsp rsp1 retAddr : BitVec 64}
    {slice : List (BitVec 8)} {aux : List (BitVec 64)} {rb6 : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hrsp1 : rsp1 = rsp - 0x158#64)
    (hauxLen : aux.length = 38)
    (hauxUid : aux[11]'(by omega) = aux[12]'(by omega))
    (hauxGid : aux[13]'(by omega) = aux[14]'(by omega))
    (hauxSec : aux[23]'(by omega) = 0#64)
    (h6sp : rb6.readReg64 .rsp = rsp1)
    (h6df : rb6.rflags.df = false)
    (hef : X86.codeAt base slice ⊢ X86.codeAt (base + 0xef#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x80#8, 0x00#8, 0x00#8, 0x00#8])
    (hf7 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf7#64) [0x48#8, 0x39#8, 0x44#8, 0x24#8, 0x78#8])
    (hfc : X86.codeAt base slice ⊢ X86.codeAt (base + 0xfc#64) [0x74#8, 0x52#8])
    (h150 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x150#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8])
    (h158 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x158#64) [0x48#8, 0x39#8, 0x84#8, 0x24#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8])
    (h160 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x160#64) [0x75#8, 0x9c#8])
    (h162 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x162#64) [0x48#8, 0x83#8, 0xbc#8, 0x24#8, 0xd8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (h16b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x16b#64) [0x75#8, 0x91#8])
    (h16d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x16d#64) [0xeb#8, 0x26#8])
    (h195 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x195#64) [0x48#8, 0x81#8, 0xc4#8, 0x58#8, 0x01#8, 0x00#8, 0x00#8])
    (h19c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x19c#64) [0xc3#8]) :
    X86.Reaches cfg (base + 0xef#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb6 ∗ X86.retSlot rsp retAddr ∗
        u64Arr (rsp1 + 0x20#64) aux)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb13 : X86Regs,
          ⌜rb13.readReg64 .rsp = rsp + 8#64 ∧
           rb13.rflags.df = false ∧
           rb13.readReg64 .rbx = rb6.readReg64 .rbx ∧
           rb13.readReg64 .rbp = rb6.readReg64 .rbp ∧
           rb13.readReg64 .r12 = rb6.readReg64 .r12 ∧
           rb13.readReg64 .r13 = rb6.readReg64 .r13 ∧
           rb13.readReg64 .r14 = rb6.readReg64 .r14 ∧
           rb13.readReg64 .r15 = rb6.readReg64 .r15⌝ ∗
          X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr ∗ u64Arr (rsp1 + 0x20#64) aux) := by
  let auxBase := rsp1 + 0x20#64
  -- 0xef: mov rax, [rsp + 0x80] (`aux[12]`)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (u64Arr auxBase aux ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 12 (by omega))) ?_
  let rb7 := rb6.writeReg64 .rax (aux[12]'(by omega))
  have hsef : X86.Reaches cfg (base + 0xef#64)
      (X86.codeAt (base + 0xef#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x80#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb6 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 12)) .full (aux[12]'(by omega)))
      (fun pc' => ⌜pc' = base + 0xf7#64⌝ ∗ X86.regsOwn rb7 ∗
        X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 12)) .full (aux[12]'(by omega))) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0xef#64) (disp := 0x80#64)
      (bs := [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x80#8, 0x00#8, 0x00#8, 0x00#8])
      (dst := .rax) (base := .rsp) (rb := rb6) (q := .full) (v := aux[12]'(by omega))
      (hext _) (by decide) (by decide) rfl
    have ha : rb6.readReg64 .rsp + 0x80#64 = auxBase + BitVec.ofNat 64 (8 * 12) := by
      rw [h6sp]; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
    dsimp only at h; rw [ha] at h; simpa [rb7, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hef hsef (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 12)) .full (aux[12]'(by omega)) ∗
            (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 12)) .full v' -∗
              u64Arr auxBase (aux.set 12 v'))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 12 (by omega))) ?_
  -- 0xf7: cmp [rsp + 0x78], rax (`aux[11]` vs `aux[12]`)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 11 (by omega))) ?_
  let rb8 := rb7.setRFlags (computeSub .Q64 (aux[11]'(by omega)) (aux[12]'(by omega)) false rb7.rflags.df).2
  have hsf7 : X86.Reaches cfg (base + 0xf7#64)
      (X86.codeAt (base + 0xf7#64) [0x48#8, 0x39#8, 0x44#8, 0x24#8, 0x78#8] ∗
        X86.regsOwn rb7 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 11)) .full (aux[11]'(by omega)))
      (fun pc' => ⌜pc' = base + 0xfc#64⌝ ∗ X86.regsOwn rb8 ∗
        X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 11)) .full (aux[11]'(by omega))) := by
    have h := step_cmp_mem64_reg64 (cfg := cfg) (pc := base + 0xf7#64) (disp := 0x78#64)
      (bs := [0x48#8, 0x39#8, 0x44#8, 0x24#8, 0x78#8]) (base := .rsp) (src := .rax)
      (rb := rb7) (q := .full) (v := aux[11]'(by omega)) (hext _) (by decide) (by decide) rfl
    have ha : rb7.readReg64 .rsp + 0x78#64 = auxBase + BitVec.ofNat 64 (8 * 11) := by
      have : rb7.readReg64 .rsp = rsp1 := h6sp
      rw [this]; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
    have hra : rb7.readReg64 .rax = aux[12]'(by omega) := rfl
    dsimp only at h; rw [ha, hra] at h; simpa [rb8, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hf7 hsf7 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 11)) .full (aux[11]'(by omega)) ∗
            (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 11)) .full v' -∗
              u64Arr auxBase (aux.set 11 v'))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 11 (by omega))) ?_
  -- 0xfc: je 0x150 (taken since `aux[11] = aux[12]`)
  have hsfc : X86.Reaches cfg (base + 0xfc#64)
      (X86.codeAt (base + 0xfc#64) [0x74#8, 0x52#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 0x150#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0xfc#64) (cc := .e) (disp := 0x52#64)
      (bs := [0x74#8, 0x52#8]) (rb := rb8) (hext _) (by decide) (by decide) rfl
    have hje : evalCond .e rb8.rflags = true := by
      dsimp only [evalCond, rb8, X86Regs.setRFlags, computeSub]; rw [hauxUid]; simp [opSizeMask]
    simpa [hje, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hfc hsfc (by sep_perm) ?_
  -- 0x150: mov rax, [rsp + 0x90] (`aux[14]`)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (u64Arr auxBase aux ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 14 (by omega))) ?_
  let rb9 := rb8.writeReg64 .rax (aux[14]'(by omega))
  have hs150 : X86.Reaches cfg (base + 0x150#64)
      (X86.codeAt (base + 0x150#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb8 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 14)) .full (aux[14]'(by omega)))
      (fun pc' => ⌜pc' = base + 0x158#64⌝ ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 14)) .full (aux[14]'(by omega))) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x150#64) (disp := 0x90#64)
      (bs := [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8])
      (dst := .rax) (base := .rsp) (rb := rb8) (q := .full) (v := aux[14]'(by omega))
      (hext _) (by decide) (by decide) rfl
    have ha : rb8.readReg64 .rsp + 0x90#64 = auxBase + BitVec.ofNat 64 (8 * 14) := by
      have : rb8.readReg64 .rsp = rsp1 := h6sp
      rw [this]; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
    dsimp only at h; rw [ha] at h; simpa [rb9, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c h150 hs150 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 14)) .full (aux[14]'(by omega)) ∗
            (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 14)) .full v' -∗
              u64Arr auxBase (aux.set 14 v'))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 14 (by omega))) ?_
  -- 0x158: cmp [rsp + 0x88], rax (`aux[13]` vs `aux[14]`)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 13 (by omega))) ?_
  let rb10 := rb9.setRFlags (computeSub .Q64 (aux[13]'(by omega)) (aux[14]'(by omega)) false rb9.rflags.df).2
  have hs158 : X86.Reaches cfg (base + 0x158#64)
      (X86.codeAt (base + 0x158#64) [0x48#8, 0x39#8, 0x84#8, 0x24#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb9 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 13)) .full (aux[13]'(by omega)))
      (fun pc' => ⌜pc' = base + 0x160#64⌝ ∗ X86.regsOwn rb10 ∗
        X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 13)) .full (aux[13]'(by omega))) := by
    have h := step_cmp_mem64_reg64 (cfg := cfg) (pc := base + 0x158#64) (disp := 0x88#64)
      (bs := [0x48#8, 0x39#8, 0x84#8, 0x24#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rsp) (src := .rax)
      (rb := rb9) (q := .full) (v := aux[13]'(by omega)) (hext _) (by decide) (by decide) rfl
    have ha : rb9.readReg64 .rsp + 0x88#64 = auxBase + BitVec.ofNat 64 (8 * 13) := by
      have : rb9.readReg64 .rsp = rsp1 := h6sp
      rw [this]; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
    have hra : rb9.readReg64 .rax = aux[14]'(by omega) := rfl
    dsimp only at h; rw [ha, hra] at h; simpa [rb10, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c h158 hs158 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 13)) .full (aux[13]'(by omega)) ∗
            (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 13)) .full v' -∗
              u64Arr auxBase (aux.set 13 v'))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 13 (by omega))) ?_
  -- 0x160: jne 0xfe (not taken since `aux[13] = aux[14]`)
  have hs160 : X86.Reaches cfg (base + 0x160#64)
      (X86.codeAt (base + 0x160#64) [0x75#8, 0x9c#8] ∗ X86.regsOwn rb10)
      (fun pc' => ⌜pc' = base + 0x162#64⌝ ∗ X86.regsOwn rb10) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x160#64) (cc := .ne)
      (disp := 0xffffffffffffff9c#64) (bs := [0x75#8, 0x9c#8]) (rb := rb10)
      (hext _) (by decide) (by decide) rfl
    have hjne : evalCond .ne rb10.rflags = false := by
      dsimp only [evalCond, rb10, X86Regs.setRFlags, computeSub]; rw [hauxGid]; simp [opSizeMask]
    simpa [hjne, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c h160 hs160 (by sep_perm) ?_
  -- 0x162: cmpq [rsp + 0xd8], 0 (`aux[23] = 0`)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (u64Arr auxBase aux ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 23 (by omega))) ?_
  let rb11 := rb10.setRFlags (computeSub .Q64 (aux[23]'(by omega)) 0#64 false rb10.rflags.df).2
  have hs162 : X86.Reaches cfg (base + 0x162#64)
      (X86.codeAt (base + 0x162#64) [0x48#8, 0x83#8, 0xbc#8, 0x24#8, 0xd8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb10 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 23)) .full (aux[23]'(by omega)))
      (fun pc' => ⌜pc' = base + 0x16b#64⌝ ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 23)) .full (aux[23]'(by omega))) := by
    have h := step_cmp_mem64_imm (cfg := cfg) (pc := base + 0x162#64) (disp := 0xd8#64) (imm := 0#64)
      (bs := [0x48#8, 0x83#8, 0xbc#8, 0x24#8, 0xd8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rsp)
      (rb := rb10) (q := .full) (v := aux[23]'(by omega)) (hext _) (by decide) (by decide) rfl
    have ha : rb10.readReg64 .rsp + 0xd8#64 = auxBase + BitVec.ofNat 64 (8 * 23) := by
      have : rb10.readReg64 .rsp = rsp1 := h6sp
      rw [this]; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
    dsimp only at h; rw [ha] at h; simpa [rb11, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c h162 hs162 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 23)) .full (aux[23]'(by omega)) ∗
            (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 23)) .full v' -∗
              u64Arr auxBase (aux.set 23 v'))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 23 (by omega))) ?_
  -- 0x16b: jne 0xfe (not taken since `aux[23] = 0`)
  have hs16b : X86.Reaches cfg (base + 0x16b#64)
      (X86.codeAt (base + 0x16b#64) [0x75#8, 0x91#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 0x16d#64⌝ ∗ X86.regsOwn rb11) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x16b#64) (cc := .ne)
      (disp := 0xffffffffffffff91#64) (bs := [0x75#8, 0x91#8]) (rb := rb11)
      (hext _) (by decide) (by decide) rfl
    have hjne : evalCond .ne rb11.rflags = false := by
      dsimp only [evalCond, rb11, X86Regs.setRFlags, computeSub]; rw [hauxSec]; simp [opSizeMask]
    simpa [hjne, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c h16b hs16b (by sep_perm) ?_
  -- 0x16d: jmp 0x195
  have hs16d : X86.Reaches cfg (base + 0x16d#64)
      (X86.codeAt (base + 0x16d#64) [0xeb#8, 0x26#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 0x195#64⌝ ∗ X86.regsOwn rb11) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 0x16d#64) (disp := 0x26#64)
      (bs := [0xeb#8, 0x26#8]) (rb := rb11) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, bv64_add_ofNat] at h; simpa using h
  refine step_bind_c h16d hs16d (by sep_perm) ?_
  -- 0x195: add rsp, 0x158
  let rb12 := (rb11.writeReg64 .rsp rsp).setRFlags
    (computeAdd .Q64 rsp1 0x158#64 false rb11.rflags.df).2
  have hs195 : X86.Reaches cfg (base + 0x195#64)
      (X86.codeAt (base + 0x195#64) [0x48#8, 0x81#8, 0xc4#8, 0x58#8, 0x01#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 0x19c#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x195#64) (imm := 0x158#64)
      (bs := [0x48#8, 0x81#8, 0xc4#8, 0x58#8, 0x01#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb11)
      (hext _) (by decide) (by decide) rfl
    have hsp11 : rb11.readReg64 .rsp = rsp1 := h6sp
    have hadd : rsp1 + 0x158#64 = rsp := by rw [hrsp1]; exact BitVec.sub_add_cancel rsp 0x158#64
    dsimp only at h; rw [hsp11, hadd] at h; simpa [rb12, bv64_add_ofNat] using h
  refine step_bind_c h195 hs195 (by sep_perm) ?_
  -- 0x19c: ret
  let rb13 := rb12.writeReg64 .rsp (rsp + 8#64)
  have hs19c : X86.Reaches cfg (base + 0x19c#64)
      (X86.codeAt (base + 0x19c#64) [0xc3#8] ∗ X86.regsOwn rb12 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x19c#64) (retAddr := retAddr) (rb := rb12) (q := .full) (hext _)
    have hsp12 : rb12.readReg64 .rsp = rsp := rfl
    dsimp only at h; rw [hsp12] at h; simpa [rb13, X86.retSlot] using h
  refine step_bind_c h19c hs19c (by sep_perm) ?_
  have hinv : rb13.readReg64 .rsp = rsp + 8#64 ∧ rb13.rflags.df = false ∧
      rb13.readReg64 .rbx = rb6.readReg64 .rbx ∧ rb13.readReg64 .rbp = rb6.readReg64 .rbp ∧
      rb13.readReg64 .r12 = rb6.readReg64 .r12 ∧ rb13.readReg64 .r13 = rb6.readReg64 .r13 ∧
      rb13.readReg64 .r14 = rb6.readReg64 .r14 ∧ rb13.readReg64 .r15 = rb6.readReg64 .r15 :=
    ⟨rfl,
     by simp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7,
          rflags_df_writeReg64_ti, rflags_df_setRFlags_ti, computeAdd_df_ti, computeSub_df_ti, h6df],
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine reaches_refl_pure rfl ?_
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr ∗ u64Arr auxBase aux) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb13)
  exact X86.pure_sepConj_intro_left hinv X86.Entails.rfl

private theorem init_libc_after_progname
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (_hpl : MuslRustX86TlsPlacement pl)
    {tlsCtx tlsExtraPre tlsOut : X86.SepProp}
    {sp phdrAddr retAddr oldFs sysinfoVal : BitVec 64}
    {inputs : ProcessInputs} {phnum cap : Nat}
    {slice phdrBytes : List (BitVec 8)} {aux : List (BitVec 64)} {rb0 rb : X86Regs}
    {t0 t1 t2 t3 s0 s1 s2 s3 : BitVec 8}
    (halign : X86.rspAlignedEntry (rb0.readReg64 .rsp))
    (hdf : rb0.rflags.df = false)
    (hcap : 480 ≤ cap) (hcapRsp : cap ≤ (rb0.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hInitTls : FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr init_tlsAtomId) tlsCtx
      { cc := sysv6Cc
        stackNeed := 64
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 auxPtr :: _ =>
                ⌜auxPtr = rb0.readReg64 .rsp - 0x158#64 + 0x20#64⌝ ∗
                X86.ptsToU64 (rb0.readReg64 .rsp - 0x158#64 + 0x20#64 + 0x18#64) .full phdrAddr ∗
                X86.ptsToU64 (rb0.readReg64 .rsp - 0x158#64 + 0x20#64 + 0x20#64) .full 56#64 ∗
                X86.ptsToU64 (rb0.readReg64 .rsp - 0x158#64 + 0x20#64 + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
                X86.ptsTo phdrAddr .discarded phdrBytes ∗
                RWDataAtomInit default_stacksizeAtom pl ∗
                BssDataAtomInit main_tlsAtom pl ∗
                BssDataAtomInit builtin_tlsAtom pl ∗
                X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
                X86.ptsTo (pl.symAddr "__libc" + 0x10#64) .full (List.replicate 0x20 0#8) ∗
                X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
                X86.fsBaseOwn oldFs ∗
                tlsExtraPre
              | _ => ⌜False⌝
            post := fun _ _ =>
              X86.ptsToU64 (rb0.readReg64 .rsp - 0x158#64 + 0x20#64 + 0x18#64) .full phdrAddr ∗
              X86.ptsToU64 (rb0.readReg64 .rsp - 0x158#64 + 0x20#64 + 0x20#64) .full 56#64 ∗
              X86.ptsToU64 (rb0.readReg64 .rsp - 0x158#64 + 0x20#64 + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
              tlsOut } })
    (hauxLen : aux.length = 38)
    (haux3 : aux[3]'(by omega) = phdrAddr)
    (haux4 : aux[4]'(by omega) = 56#64)
    (haux5 : aux[5]'(by omega) = BitVec.ofNat 64 phnum)
    (hauxUid : aux[11]'(by omega) = aux[12]'(by omega))
    (hauxGid : aux[13]'(by omega) = aux[14]'(by omega))
    (hauxSec : aux[23]'(by omega) = 0#64)
    (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 0x158#64)
    (hrdf : rb.rflags.df = false)
    (hrbx : rb.readReg64 .rbx = rb0.readReg64 .rbx)
    (hrbp : rb.readReg64 .rbp = rb0.readReg64 .rbp)
    (hr12 : rb.readReg64 .r12 = rb0.readReg64 .r12)
    (hr13 : rb.readReg64 .r13 = rb0.readReg64 .r13)
    (hr14 : rb.readReg64 .r14 = rb0.readReg64 .r14)
    (hr15 : rb.readReg64 .r15 = rb0.readReg64 .r15)
    (hr9 : rb.readReg64 .r9 = rb0.readReg64 .rsp - 0x158#64 + 0x20#64)
    (hTgtTls : (pl.atomAddr init_libcAtomId + 0xe2#64) + (X86.Obj.word32OfBytesLE [t0, t1, t2, t3] 0).signExtend 64 =
      pl.atomAddr init_tlsAtomId)
    (hTgtSsp : (pl.atomAddr init_libcAtomId + 0xef#64) + (X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).signExtend 64 =
      pl.atomAddr init_sspAtomId)
    (hda : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xda#64) [0x4c#8, 0x89#8, 0xcf#8])
    (hdd : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xdd#64) [0xe8#8, t0, t1, t2, t3])
    (he2 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xe2#64) [0x48#8, 0x8b#8, 0xbc#8, 0x24#8, 0xe8#8, 0x00#8, 0x00#8, 0x00#8])
    (hea : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xea#64) [0xe8#8, s0, s1, s2, s3])
    (hef : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xef#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x80#8, 0x00#8, 0x00#8, 0x00#8])
    (hf7 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xf7#64) [0x48#8, 0x39#8, 0x44#8, 0x24#8, 0x78#8])
    (hfc : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xfc#64) [0x74#8, 0x52#8])
    (h150 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x150#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8])
    (h158 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x158#64) [0x48#8, 0x39#8, 0x84#8, 0x24#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8])
    (h160 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x160#64) [0x75#8, 0x9c#8])
    (h162 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x162#64) [0x48#8, 0x83#8, 0xbc#8, 0x24#8, 0xd8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (h16b : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x16b#64) [0x75#8, 0x91#8])
    (h16d : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x16d#64) [0xeb#8, 0x26#8])
    (h195 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x195#64) [0x48#8, 0x81#8, 0xc4#8, 0x58#8, 0x01#8, 0x00#8, 0x00#8])
    (h19c : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x19c#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr init_libcAtomId
    let rsp := rb0.readReg64 .rsp
    let rsp1 := rsp - 0x158#64
    X86.Reaches cfg (base + 0xda#64)
      (X86.codeAt base slice ∗ tlsCtx ∗ CodeAtomLoaded init_sspAtom pl ∗
        X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp1 (cap - 344) ∗
        X86.ptsToUninit rsp1 32 ∗
        u64Arr (rsp1 + 0x20#64) aux ∗
        X86.ptsToUninit (rsp1 + 0x150#64) 8 ∗
        X86.ptsTo phdrAddr .discarded phdrBytes ∗
        RWDataAtomInit default_stacksizeAtom pl ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsTo (pl.symAddr "__libc" + 0x10#64) .full (List.replicate 0x20 0#8) ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs ∗
        tlsExtraPre ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          tlsOut ∗
          LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8) := by
  intro cfg base rsp rsp1
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let auxBase := rsp1 + 0x20#64
  have hrspCap : 480 ≤ rsp.toNat := by dsimp only [rsp]; omega
  have hAlign1 : rspAligned16 rsp1 := by
    have h : rsp.toNat % 16 = 8 := halign
    have hsub : rsp1.toNat = rsp.toNat - 344 :=
      bv64_toNat_sub_of_le (x := rsp) (k := 344) (by omega)
    change rsp1.toNat % 16 = 0; omega
  have hAlign2 : X86.rspAlignedEntry (rsp1 - 8#64) := by
    have h1 : rsp1.toNat % 16 = 0 := hAlign1
    have hsub1 : rsp1.toNat = rsp.toNat - 344 :=
      bv64_toNat_sub_of_le (x := rsp) (k := 344) (by omega)
    have hsub : (rsp1 - 8#64).toNat = rsp1.toNat - 8 :=
      bv64_toNat_sub_of_le (x := rsp1) (k := 8) (by omega)
    change (rsp1 - 8#64).toNat % 16 = 8; omega
  -- 0xda: mov rdi, r9
  let rb1 := rb.writeReg64 .rdi auxBase
  have hsda : X86.Reaches cfg (base + 0xda#64)
      (X86.codeAt (base + 0xda#64) [0x4c#8, 0x89#8, 0xcf#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 0xdd#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0xda#64)
      (bs := [0x4c#8, 0x89#8, 0xcf#8]) (dst := .rdi) (src := .r9) (rb := rb)
      (hext _) (by decide) (by decide) rfl
    rw [hr9] at h; simpa [rb1, auxBase, rsp1, rsp, bv64_add_ofNat] using h
  refine step_bind_c hda hsda (by sep_perm) ?_
  -- Split 8-byte call-return slot at `rsp1 - 8`
  let rsp2 := rsp1 - 8#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 344) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 344) (by omega) ?_
  -- 0xdd: call __init_tls
  let rb2 := rb1.writeReg64 .rsp rsp2
  have hsdd : X86.Reaches cfg (base + 0xdd#64)
      (X86.codeAt (base + 0xdd#64) [0xe8#8, t0, t1, t2, t3] ∗ X86.regsOwn rb1 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr init_tlsAtomId⌝ ∗ X86.regsOwn rb2 ∗
        X86.retSlot rsp2 (base + 0xe2#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0xdd#64)
      (disp := (X86.Obj.word32OfBytesLE [t0, t1, t2, t3] 0).signExtend 64)
      (bs := [0xe8#8, t0, t1, t2, t3]) (rb := rb1)
      (hext _) (by simp) (by simp) (decode_callRel_5 t0 t1 t2 t3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hr1sp : rb1.readReg64 .rsp = rsp1 := hrsp
    rw [hr1sp, bv64_add_ofNat, hTgtTls] at h; simpa [rb2, rsp2, X86.retSlot] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hdd hsdd (by sep_perm) ?_
  -- Split `u64Arr` around indices 3, 4, 5 for `__init_tls`
  rw [u64Arr_split_345 auxBase aux hauxLen, haux3, haux4, haux5]
  have hTls := hInitTls rb2 (base + 0xe2#64) (cap - 344 - 8) hAlign2 hrdf (by change 64 ≤ _; omega)
  have hr2sp : rb2.readReg64 .rsp = rsp2 := rfl
  rw [hr2sp] at hTls
  dsimp only [x86V4Arch, x86V4ArchWith] at hTls
  rw [readCallConvArgs_sysv6] at hTls
  have hTlsPure : X86.emp ⊢ ⌜rb2.readReg64 .rdi = auxBase⌝ := X86.pure_intro rfl
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq
      (X86.Entails.trans (by sep_perm :
          _ ⊢ ((tlsCtx ∗ X86.emp ∗ X86.emp ∗ X86.regsOwn rb2 ∗
            X86.retSlot rsp2 (base + 0xe2#64) ∗ X86.stackBytes rsp2 (cap - 344 - 8) ∗
            (X86.emp ∗ X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
              X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
              X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
              X86.ptsTo phdrAddr .discarded phdrBytes ∗
              RWDataAtomInit default_stacksizeAtom pl ∗
              BssDataAtomInit main_tlsAtom pl ∗
              BssDataAtomInit builtin_tlsAtom pl ∗
              X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
              X86.ptsTo (pl.symAddr "__libc" + 0x10#64) .full (List.replicate 0x20 0#8) ∗
              X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
              X86.fsBaseOwn oldFs ∗ tlsExtraPre)) ∗ _))
        (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hTlsPure)))))))))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hTls)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb3 : X86Regs, ⌜SysvPreserved sysv6Cc rb2 rb3⌝ ∗ X86.regsOwn rb3 ∗
        X86.retSlot rsp2 (base + 0xe2#64) ∗ X86.stackBytes rsp2 (cap - 344 - 8) ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        tlsOut) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb2 rb3⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres3 => ?_
  have h3sp : rb3.readReg64 .rsp = rsp1 := by
    have h := hpres3.1
    change rb3.readReg64 .rsp = rb2.readReg64 .rsp + 8#64 at h
    simp only [rb2, readReg64_writeReg64_self, rsp2] at h
    rw [h]; exact BitVec.sub_add_cancel rsp1 8#64
  have h3df : rb3.rflags.df = false := hpres3.2.1.trans hrdf
  have h3cs := sysvPreserved_calleeSaved hpres3
  -- Reassemble `u64Arr auxBase aux`
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((u64Arr auxBase (aux.take 3) ∗
            X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
            X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
            u64Arr (auxBase + 0x30#64) (aux.drop 6)) ∗ _)) ?_
  rw [← haux3, ← haux4, ← haux5, ← u64Arr_split_345 auxBase aux hauxLen]
  -- 0xe2: mov rdi, [rsp + 0xe8] (`aux[25]`)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (u64Arr auxBase aux ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 25 (by omega))) ?_
  let rb4 := rb3.writeReg64 .rdi (aux[25]'(by omega))
  have hse2 : X86.Reaches cfg (base + 0xe2#64)
      (X86.codeAt (base + 0xe2#64) [0x48#8, 0x8b#8, 0xbc#8, 0x24#8, 0xe8#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb3 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 25)) .full (aux[25]'(by omega)))
      (fun pc' => ⌜pc' = base + 0xea#64⌝ ∗ X86.regsOwn rb4 ∗
        X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 25)) .full (aux[25]'(by omega))) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0xe2#64) (disp := 0xe8#64)
      (bs := [0x48#8, 0x8b#8, 0xbc#8, 0x24#8, 0xe8#8, 0x00#8, 0x00#8, 0x00#8])
      (dst := .rdi) (base := .rsp) (rb := rb3) (q := .full) (v := aux[25]'(by omega))
      (hext _) (by decide) (by decide) rfl
    have ha : rb3.readReg64 .rsp + 0xe8#64 = auxBase + BitVec.ofNat 64 (8 * 25) := by
      rw [h3sp]; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
    dsimp only at h; rw [ha] at h; simpa [rb4, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c he2 hse2 (by sep_perm) ?_
  -- Restore `u64Arr`
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 25)) .full (aux[25]'(by omega)) ∗
            (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 25)) .full v' -∗
              u64Arr auxBase (aux.set 25 v'))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 25 (by omega))) ?_
  -- 0xea: call __init_ssp (reuse `retSlot rsp2` as uninit)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rsp2 (base + 0xe2#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (ptsToU64_to_uninit_ti (a := _)))
      (X86.bupd_frame_r _ _)) ?_
  let rb5 := rb4.writeReg64 .rsp rsp2
  have hsea : X86.Reaches cfg (base + 0xea#64)
      (X86.codeAt (base + 0xea#64) [0xe8#8, s0, s1, s2, s3] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr init_sspAtomId⌝ ∗ X86.regsOwn rb5 ∗
        X86.retSlot rsp2 (base + 0xef#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0xea#64)
      (disp := (X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).signExtend 64)
      (bs := [0xe8#8, s0, s1, s2, s3]) (rb := rb4)
      (hext _) (by simp) (by simp) (decode_callRel_5 s0 s1 s2 s3)
    have hlen : ([0xe8#8, s0, s1, s2, s3] : List (BitVec 8)).length = 5 := rfl
    have hr4sp : rb4.readReg64 .rsp = rsp1 := h3sp
    rw [hlen] at h; dsimp only at h
    rw [hr4sp, bv64_add_ofNat, hTgtSsp] at h; simpa [rb5, rsp2, X86.retSlot] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hea hsea (by sep_perm) ?_
  have hSsp := init_ssp_fnSpecAt (cfg := cfg) (pl := pl) rfl 0
    rb5 (base + 0xef#64) (cap - 344 - 8) hAlign2 h3df (Nat.zero_le _)
  have hr5sp : rb5.readReg64 .rsp = rsp2 := rfl
  rw [hr5sp] at hSsp
  dsimp only [dummyFnSpec, x86V4Arch, x86V4ArchWith] at hSsp
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq
      (by sep_perm :
        _ ⊢ ((CodeAtomLoaded init_sspAtom pl ∗ X86.emp ∗ X86.emp ∗ X86.regsOwn rb5 ∗
          X86.retSlot rsp2 (base + 0xef#64) ∗ X86.stackBytes rsp2 (cap - 344 - 8) ∗ X86.emp) ∗ _))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hSsp)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb6 : X86Regs, ⌜SysvPreserved sysv6Cc rb5 rb6⌝ ∗ X86.regsOwn rb6 ∗
        X86.retSlot rsp2 (base + 0xef#64) ∗ X86.stackBytes rsp2 (cap - 344 - 8) ∗ X86.emp) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb6 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb5 rb6⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres6 => ?_
  have h6sp : rb6.readReg64 .rsp = rsp1 := by
    have h := hpres6.1
    rw [hr5sp] at h
    dsimp only [rsp2] at h
    simpa [BitVec.sub_add_cancel] using h
  have h6df : rb6.rflags.df = false := hpres6.2.1.trans h3df
  have h6cs := sysvPreserved_calleeSaved hpres6
  -- 0xef..0x19c via isolated security-checks + ret stage
  have hSec := init_libc_sec_checks_ret (cfg := cfg) (base := base) (rsp := rsp) (rsp1 := rsp1)
    (retAddr := retAddr) (slice := slice) (aux := aux) (rb6 := rb6)
    hext rfl hauxLen hauxUid hauxGid hauxSec h6sp h6df
    hef hf7 hfc h150 h158 h160 h162 h16b h16d h195 h19c
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hSec)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb13 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨h13sp, h13df, h13bx, h13bp, h13r12, h13r13, h13r14, h13r15⟩ => ?_
  -- Reconstruct `stackBytes rsp cap` via `bupd_left`
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (u64Arr auxBase aux ∗ X86.retSlot rsp2 (base + 0xef#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (u64Arr_to_uninit auxBase aux (by omega)))
      (X86.bupd_frame_r _ _)) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rsp2 (base + 0xef#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (ptsToU64_to_uninit_ti (a := _)))
      (X86.bupd_frame_r _ _)) ?_
  have hAuxUninit : 8 * aux.length = 304 := by omega
  rw [hAuxUninit]
  have hMerge344 :
      (X86.ptsToUninit rsp1 32 ∗ X86.ptsToUninit auxBase 304 ∗ X86.ptsToUninit (rsp1 + 0x150#64) 8) ⊢
      X86.ptsToUninit rsp1 344 := by
    have h1 := X86.ptsToUninit_add (addr := rsp1) (n := 32) (m := 304) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp1) (n := 336) (m := 8) (by decide)
    dsimp only [auxBase]
    have h32 : (32#64 : BitVec 64) = 0x20#64 := rfl
    have h336 : (336#64 : BitVec 64) = 0x150#64 := rfl
    rw [← X86.sepConj_assoc, ← h32, ← h336, ← h1, ← h2]
    exact X86.Entails.rfl
  have hMergeAll :
      (X86.stackBytes rsp2 (cap - 344 - 8) ∗ X86.ptsToUninit rsp2 8 ∗
        X86.ptsToUninit rsp1 32 ∗ X86.ptsToUninit auxBase 304 ∗ X86.ptsToUninit (rsp1 + 0x150#64) 8) ⊢
      X86.stackBytes rsp cap := by
    have hrsp1Nat : rsp1.toNat = rsp.toNat - 344 := by
      dsimp only [rsp1]
      have h344le : (0x158#64 : BitVec 64).toNat ≤ rsp.toNat := by
        change 344 ≤ rsp.toNat; omega
      rw [BitVec.toNat_sub_of_le h344le]; rfl
    have hLowEq : X86.stackBytes rsp1 (cap - 344) =
        (X86.stackBytes rsp2 (cap - 344 - 8) ∗ X86.ptsToUninit rsp2 8) := by
      have h := X86.stackBytes_split_eq (rsp := rsp1) (cap := cap - 344) (frame := 8)
        (by omega) (by omega)
      exact h
    have hTopEq : X86.stackBytes rsp cap =
        (X86.stackBytes rsp1 (cap - 344) ∗ X86.ptsToUninit rsp1 344) :=
      X86.stackBytes_split_eq (rsp := rsp) (cap := cap) (frame := 344) (by omega) h264
    have hLow : (X86.stackBytes rsp2 (cap - 344 - 8) ∗ X86.ptsToUninit rsp2 8) ⊢
        X86.stackBytes rsp1 (cap - 344) := by rw [hLowEq]; exact X86.Entails.rfl
    have hTop : (X86.stackBytes rsp1 (cap - 344) ∗ X86.ptsToUninit rsp1 344) ⊢
        X86.stackBytes rsp cap := by rw [hTopEq]; exact X86.Entails.rfl
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.stackBytes rsp2 (cap - 344 - 8) ∗ X86.ptsToUninit rsp2 8) ∗
              (X86.ptsToUninit rsp1 32 ∗ X86.ptsToUninit auxBase 304 ∗ X86.ptsToUninit (rsp1 + 0x150#64) 8))) ?_
    exact X86.Entails.trans (X86.sepConj_mono hLow hMerge344) hTop
  refine reaches_refl_pure rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb13)
  have hpres : SysvPreserved sysv6Cc rb0 rb13 := by
    refine sysvPreserved_of_same_calleeSaved h13sp (h13df.trans hdf.symm) ?_ ?_ ?_ ?_ ?_ ?_
    · exact h13bx.trans (h6cs.1.trans (h3cs.1.trans hrbx))
    · exact h13bp.trans (h6cs.2.1.trans (h3cs.2.1.trans hrbp))
    · exact h13r12.trans (h6cs.2.2.1.trans (h3cs.2.2.1.trans hr12))
    · exact h13r13.trans (h6cs.2.2.2.1.trans (h3cs.2.2.2.1.trans hr13))
    · exact h13r14.trans (h6cs.2.2.2.2.1.trans (h3cs.2.2.2.2.1.trans hr14))
    · exact h13r15.trans (h6cs.2.2.2.2.2.trans (h3cs.2.2.2.2.2.trans hr15))
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hpres)) ?_)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((⌜SysvPreserved sysv6Cc rb0 rb13⌝ ∗ X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr ∗
            (X86.stackBytes rsp2 (cap - 344 - 8) ∗ X86.ptsToUninit rsp2 8 ∗
              X86.ptsToUninit rsp1 32 ∗ X86.ptsToUninit auxBase 304 ∗ X86.ptsToUninit (rsp1 + 0x150#64) 8) ∗
            tlsOut ∗
            LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_left _ hMergeAll)))

/-! ## 6. Parameterized & Specialized `__init_libc` Theorems -/

/-- Core persistent code, `.rodata`, and GOT bundle for `__init_libc` excluding `__init_tls`. -/
@[expose] def initLibcCoreCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded init_libcAtom pl ∗
  RODataAtomLoaded init_libc_str1_1_off0Atom pl ∗
  GotSlotFrozen pl (.sym "__environ" false) ∗
  GotSlotFrozen pl (.sym "__progname_full" false) ∗
  GotSlotFrozen pl (.sym "__progname" false) ∗
  CodeAtomLoaded init_sspAtom pl

instance sepPersistent_initLibcCoreCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (initLibcCoreCodeBundle pl) := by
  unfold initLibcCoreCodeBundle; infer_instance

/-- Parameterized contract for `__init_libc(envp, argv0)` over arbitrary `__init_tls` pre/post
    resources (`tlsExtraPre`, `tlsOut`). -/
@[expose] def initLibcGenFnSpec (pl : LinkPlacement) (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldFs : BitVec 64)
    (tlsExtraPre tlsOut : X86.SepProp) : FnSpec where
  cc := sysv6Cc
  stackNeed := 480
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 envp :: .int .w64 pn :: _ =>
          ⌜envp = execveEnvpPtr sp inputs ∧ pn = execveArgv0 inputs⌝ ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗
          MuslRustX86CrtGlobalsInit pl ∗
          X86.fsBaseOwn oldFs ∗
          tlsExtraPre
        | _ => ⌜False⌝
      post := fun _ _ =>
        tlsOut ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] }

/-- Stage 1 (`0x00..0x46`): stack alloc, `rep stosq`, `__environ := envp`, `envp` scan, `__libc.auxv := auxvPtr`. -/
private theorem init_libc_stage_prologue_envp
    {cfg : RunCfg} {pl : LinkPlacement} (hpl : MuslRustX86TlsPlacement pl)
    {sp phdrAddr entryAddr : BitVec 64} {inputs : ProcessInputs} {phnum : Nat}
    {rb : X86Regs} {slice oldAuxBs : List (BitVec 8)}
    {es0 es1 es2 es3 es4 es5 es6 l80 l81 l82 l83 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hv : ProcessInputs.Valid inputs)
    (hdf : rb.rflags.df = false)
    (hrdi : rb.readReg64 .rdi = execveEnvpPtr sp inputs)
    (hOldAuxLen : oldAuxBs.length = 304)
    (hEchk : checkGotWindow7 .gotpcrel (pl.atomAddr init_libcAtomId + 0x1f#64)
        (pl.codeTargetBase (.sym "__environ" false)) (pl.gotSlot (.sym "__environ" false))
        (-4) 0x48#8 0x8b#8 0x05#8 es0 es1 es2 es3 es4 es5 es6 = true)
    (hTgtLibc8 : (pl.atomAddr init_libcAtomId + 0x40#64) +
        (X86.Obj.word32OfBytesLE [l80, l81, l82, l83] 0).signExtend 64 = pl.symAddr "__libc" + 8#64)
    (hc0 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId) [0x48#8, 0x81#8, 0xec#8, 0x58#8, 0x01#8, 0x00#8, 0x00#8])
    (hc7 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x7#64) [0x49#8, 0x89#8, 0xf8#8])
    (hca : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xa#64) [0x31#8, 0xc0#8])
    (hcc : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xc#64) [0xb9#8, 0x26#8, 0x00#8, 0x00#8, 0x00#8])
    (hc11 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x11#64) [0x4c#8, 0x8d#8, 0x4c#8, 0x24#8, 0x20#8])
    (hc16 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x16#64) [0x4c#8, 0x89#8, 0xcf#8])
    (hc19 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x19#64) [0xf3#8, 0x48#8, 0xab#8])
    (hc1c : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x1c#64) [es0, es1, es2, es3, es4, es5, es6])
    (hc23 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x23#64) [0x4c#8, 0x89#8, 0x00#8])
    (hc26 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x26#64) [0x31#8, 0xc0#8])
    (hc28 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x28#64) [0x49#8, 0x8b#8, 0x14#8, 0xc0#8])
    (hc2c : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x2c#64) [0x48#8, 0x83#8, 0xc0#8, 0x01#8])
    (hc30 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x30#64) [0x48#8, 0x85#8, 0xd2#8])
    (hc33 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x33#64) [0x75#8, 0xf3#8])
    (hc35 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x35#64) [0x49#8, 0x8d#8, 0x04#8, 0xc0#8])
    (hc39 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x39#64) [0x48#8, 0x89#8, 0x05#8, l80, l81, l82, l83])
    (hc40 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x40#64) [0xeb#8, 0x04#8]) :
    let base := pl.atomAddr init_libcAtomId
    let rsp1 := rb.readReg64 .rsp - 0x158#64
    let auxBase := rsp1 + 0x20#64
    X86.Reaches cfg base
      (X86.codeAt base slice ∗
        GotSlotFrozen pl (.sym "__environ" false) ∗
        ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
        X86.regsOwn rb ∗
        X86.ptsTo auxBase .full oldAuxBs ∗
        X86.ptsToU64 (pl.symAddr "__environ") .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x46#64⌝ ∗
        ∃ₛ rb11 : X86Regs,
          ⌜rb11.readReg64 .rsp = rsp1 ∧
           rb11.rflags.df = false ∧
           rb11.readReg64 .rbx = rb.readReg64 .rbx ∧
           rb11.readReg64 .rbp = rb.readReg64 .rbp ∧
           rb11.readReg64 .r12 = rb.readReg64 .r12 ∧
           rb11.readReg64 .r13 = rb.readReg64 .r13 ∧
           rb11.readReg64 .r14 = rb.readReg64 .r14 ∧
           rb11.readReg64 .r15 = rb.readReg64 .r15 ∧
           rb11.readReg64 .rsi = rb.readReg64 .rsi ∧
           rb11.readReg64 .r9 = auxBase ∧
           rb11.readReg64 .rax = execveAuxvPtr sp inputs⌝ ∗
          X86.codeAt base slice ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
          X86.regsOwn rb11 ∗
          u64Arr auxBase (List.replicate 38 0#64) ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .full (execveAuxvPtr sp inputs)) := by
  intro base rsp1 auxBase
  let rsp := rb.readReg64 .rsp
  let envp := execveEnvpPtr sp inputs
  let auxvPtr := execveAuxvPtr sp inputs
  -- 0x0: sub rsp, 0x158
  let rb1 := (rb.writeReg64 .rsp rsp1).setRFlags (computeSub .Q64 rsp 0x158#64 false rb.rflags.df).2
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x81#8, 0xec#8, 0x58#8, 0x01#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 0x7#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 0x158#64)
      (bs := [0x48#8, 0x81#8, 0xec#8, 0x58#8, 0x01#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb)
      (hext _) (by decide) (by decide) rfl
    simpa [rb1, rsp1, rsp] using h
  refine step_bind_c hc0 hs0 (by sep_perm) ?_
  -- 0x7: mov r8, rdi (= envp)
  let rb2 := rb1.writeReg64 .r8 envp
  have hs7 : X86.Reaches cfg (base + 0x7#64)
      (X86.codeAt (base + 0x7#64) [0x49#8, 0x89#8, 0xf8#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 0xa#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x7#64)
      (bs := [0x49#8, 0x89#8, 0xf8#8]) (dst := .r8) (src := .rdi) (rb := rb1)
      (hext _) (by decide) (by decide) rfl
    have hr1i : rb1.readReg64 .rdi = envp := hrdi
    rw [hr1i] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind_c hc7 hs7 (by sep_perm) ?_
  -- 0xa: xor eax, eax
  refine step_bind_exists_pure_c hca (step_xor_reg32_self (cfg := cfg) (pc := base + 0xa#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb2)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb3 hag3 => ?_
  have hr3 : ∀ r, rb3.readReg64 r = (rb2.writeReg64 .rax 0#64).readReg64 r :=
    fun r => agreeExcept_af_regs hag3 r
  have h3df : rb3.rflags.df = false := by
    have h := agreeExcept_af_df hag3; simp only [X86Regs.setRFlags, computeLogicFlags, rb2, rb1, computeSub] at h
    exact h.trans hdf
  rw [bv64_add_ofNat]
  -- 0xc: mov ecx, 0x26
  let rb4 := rb3.writeReg64 .rcx 38#64
  have hsc : X86.Reaches cfg (base + 0xc#64)
      (X86.codeAt (base + 0xc#64) [0xb9#8, 0x26#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 0x11#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0xc#64) (imm := 0x26#64)
      (bs := [0xb9#8, 0x26#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rb3)
      (hext _) (by decide) (by decide) rfl
    simpa [rb4, bv64_add_ofNat] using h
  refine step_bind_c hcc hsc (by sep_perm) ?_
  -- 0x11: lea r9, [rsp + 0x20]
  let rb5 := rb4.writeReg64 .r9 auxBase
  have hs11 : X86.Reaches cfg (base + 0x11#64)
      (X86.codeAt (base + 0x11#64) [0x4c#8, 0x8d#8, 0x4c#8, 0x24#8, 0x20#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 0x16#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x11#64) (disp := 0x20#64)
      (bs := [0x4c#8, 0x8d#8, 0x4c#8, 0x24#8, 0x20#8]) (dst := .r9) (base := .rsp) (rb := rb4)
      (hext _) (by decide) (by decide) rfl
    have hr4sp : rb4.readReg64 .rsp = rsp1 := hr3 .rsp
    rw [hr4sp] at h; simpa [rb5, auxBase, bv64_add_ofNat] using h
  refine step_bind_c hc11 hs11 (by sep_perm) ?_
  -- 0x16: mov rdi, r9
  let rb6 := rb5.writeReg64 .rdi auxBase
  have hs16 : X86.Reaches cfg (base + 0x16#64)
      (X86.codeAt (base + 0x16#64) [0x4c#8, 0x89#8, 0xcf#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 0x19#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x16#64)
      (bs := [0x4c#8, 0x89#8, 0xcf#8]) (dst := .rdi) (src := .r9) (rb := rb5)
      (hext _) (by decide) (by decide) rfl
    have hr5_9 : rb5.readReg64 .r9 = auxBase := readReg64_writeReg64_self _ _ _
    rw [hr5_9] at h; simpa [rb6, bv64_add_ofNat] using h
  refine step_bind_c hc16 hs16 (by sep_perm) ?_
  -- 0x19: rep stosq (38 qwords = 304 bytes -> `u64Arr auxBase (List.replicate 38 0#64)`)
  let rb7 := (rb6.writeReg64 .rdi (auxBase + 304#64)).writeReg64 .rcx 0#64
  have hs19 : X86.Reaches cfg (base + 0x19#64)
      (X86.codeAt (base + 0x19#64) [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb6 ∗
        X86.ptsTo auxBase .full oldAuxBs)
      (fun pc' => ⌜pc' = base + 0x1c#64⌝ ∗ X86.regsOwn rb7 ∗
        X86.ptsTo auxBase .full (List.replicate 304 0#8)) := by
    have h := rep_stosq_zero_loop (cfg := cfg) (pc := base + 0x19#64) (hext _)
      38 rb6 oldAuxBs (by decide) (by decide) hOldAuxLen (hr3 .rax) rfl h3df
    have hr6i : rb6.readReg64 .rdi = auxBase := readReg64_writeReg64_self _ _ _
    rw [hr6i] at h; simpa [rb7, bv64_add_ofNat] using h
  refine step_bind_c hc19 hs19 (by sep_perm) ?_
  rw [show (304 : Nat) = 8 * 38 by rfl, u64Arr_of_zero_bytes auxBase 38 (by decide)]
  -- 0x1c: mov rax, __environ@GOTPCREL(%rip)
  let rb8 := rb7.writeReg64 .rax (pl.symAddr "__environ")
  have hs1c : X86.Reaches cfg (base + 0x1c#64)
      (X86.codeAt (base + 0x1c#64) [es0, es1, es2, es3, es4, es5, es6] ∗
        GotSlotFrozen pl (.sym "__environ" false) ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x23#64⌝ ∗ GotSlotFrozen pl (.sym "__environ" false) ∗
        X86.regsOwn rb8) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 0x1c)
      (r := { offset := 0x1f, kind := .gotpcrel, target := .sym "__environ" false, addend := -4 })
      (a0 := 0x48#8) (a2 := 0x05#8) (dst := .rax) (rb := rb7)
      (hext _) rfl hpl.environ_def rfl rfl (by decide) (by decide)
      decode_lea_rax_rip decode_mov_rax_rip decode_mov_rax_imm32s hEchk
    have htgt : pl.codeTargetBase (.sym "__environ" false) = pl.symAddr "__environ" := by
      simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.environ_def]
    dsimp only at h; rw [htgt] at h; simpa [rb8] using h
  refine step_bind_c hc1c hs1c (by sep_perm) ?_
  -- 0x23: mov [rax], r8 (`__environ := envp`)
  have hs23 : X86.Reaches cfg (base + 0x23#64)
      (X86.codeAt (base + 0x23#64) [0x4c#8, 0x89#8, 0x00#8] ∗ X86.regsOwn rb8 ∗
        X86.ptsToU64 (pl.symAddr "__environ") .full 0#64)
      (fun pc' => ⌜pc' = base + 0x26#64⌝ ∗ X86.regsOwn rb8 ∗
        X86.ptsToU64 (pl.symAddr "__environ") .full envp) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x23#64) (disp := 0#64)
      (bs := [0x4c#8, 0x89#8, 0x00#8]) (base := .rax) (src := .r8) (rb := rb8) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    have hr8r8 : rb8.readReg64 .r8 = envp := hr3 .r8
    have hr8a : rb8.readReg64 .rax = pl.symAddr "__environ" := readReg64_writeReg64_self _ _ _
    dsimp only at h; rw [hr8a, hr8r8, BitVec.add_zero] at h; simpa [bv64_add_ofNat] using h
  refine step_bind_c hc23 hs23 (by sep_perm) ?_
  -- 0x26: xor eax, eax
  refine step_bind_exists_pure_c hc26 (step_xor_reg32_self (cfg := cfg) (pc := base + 0x26#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb8)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb9 hag9 => ?_
  have hr9 : ∀ r, rb9.readReg64 r = (rb8.writeReg64 .rax 0#64).readReg64 r :=
    fun r => agreeExcept_af_regs hag9 r
  have h9df : rb9.rflags.df = false := by
    have h := agreeExcept_af_df hag9; simp only [X86Regs.setRFlags, computeLogicFlags] at h; exact h.trans h3df
  rw [bv64_add_ofNat]
  -- 0x28..0x35: `envp` scan loop
  have hEnvLoop := init_libc_envp_loop (cfg := cfg) (base := base) (sp := sp) (phdrAddr := phdrAddr)
    (entryAddr := entryAddr) (inputs := inputs) (phnum := phnum) (slice := slice)
    hext hv hc28 hc2c hc30 hc33
    inputs.envp.length rb9 (Nat.le_refl _) ((hr9 .r8).trans (hr3 .r8))
    ((hr9 .rax).trans (by rw [readReg64_writeReg64_self, Nat.sub_self]))
  refine dup_pers_pre (Q := X86.codeAt base slice) (by sep_perm) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) (by sep_perm) ?_
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hEnvLoop)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb10 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨h10sp, h10df, h10bx, h10bp, h10r12, h10r13, h10r14, h10r15, h10si, h10r8, h10r9, h10ax⟩ => ?_
  -- 0x35: lea rax, [r8 + rax*8]  (= `execveAuxvPtr sp inputs`)
  let rb11 := rb10.writeReg64 .rax auxvPtr
  have hs35 : X86.Reaches cfg (base + 0x35#64)
      (X86.codeAt (base + 0x35#64) [0x49#8, 0x8d#8, 0x04#8, 0xc0#8] ∗ X86.regsOwn rb10)
      (fun pc' => ⌜pc' = base + 0x39#64⌝ ∗ X86.regsOwn rb11) := by
    have h := step_lea_sib (cfg := cfg) (pc := base + 0x35#64) (disp := 0#64)
      (bs := [0x49#8, 0x8d#8, 0x04#8, 0xc0#8]) (dst := .rax) (base := .r8) (idx := .rax) (sc := .s8)
      (rb := rb10) (hext _) (by decide) (by decide) rfl
    have hAuxEq : rb10.readReg64 .r8 + (rb10.readReg64 .rax <<< Scale.shift .s8) + 0#64 = auxvPtr := by
      rw [h10r8, h10ax, BitVec.add_zero]
      dsimp only [auxvPtr]; rw [ElfInitCore.execveAuxvPtr_eq_envpPtr_add]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [Scale.shift, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have : 2 ^ 3 = 8 := rfl
      rw [this, Nat.mul_comm 8]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hAuxEq] at h; simpa [rb11, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hc35 hs35 (by sep_perm) ?_
  -- 0x39: mov [__libc + 8], rax (`__libc.auxv := auxvPtr`)
  have hs39 : X86.Reaches cfg (base + 0x39#64)
      (X86.codeAt (base + 0x39#64) [0x48#8, 0x89#8, 0x05#8, l80, l81, l82, l83] ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x40#64⌝ ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .full auxvPtr) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0x39#64)
      (disp := (X86.Obj.word32OfBytesLE [l80, l81, l82, l83] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x05#8, l80, l81, l82, l83]) (src := .rax) (rb := rb11) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rax l80 l81 l82 l83)
    have hlen : ([0x48#8, 0x89#8, 0x05#8, l80, l81, l82, l83] : List (BitVec 8)).length = 7 := rfl
    rw [hlen] at h; dsimp only at h
    rw [bv64_add_ofNat, hTgtLibc8] at h; simpa [rb11, readReg64_writeReg64_self] using h
  refine step_bind_c hc39 hs39 (by sep_perm) ?_
  -- 0x40: jmp 0x46
  have hs40 : X86.Reaches cfg (base + 0x40#64)
      (X86.codeAt (base + 0x40#64) [0xeb#8, 0x04#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 0x46#64⌝ ∗ X86.regsOwn rb11) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 0x40#64) (disp := 4#64)
      (bs := [0xeb#8, 0x04#8]) (rb := rb11) (hext _) (by decide) (by decide) rfl
    have hlen : ([0xeb#8, 0x04#8] : List (BitVec 8)).length = 2 := rfl
    rw [hlen, bv64_add_ofNat, bv64_add_ofNat] at h; simpa using h
  refine step_bind_c hc40 hs40 (by sep_perm) ?_
  have hinv : rb11.readReg64 .rsp = rsp1 ∧ rb11.rflags.df = false ∧
      rb11.readReg64 .rbx = rb.readReg64 .rbx ∧ rb11.readReg64 .rbp = rb.readReg64 .rbp ∧
      rb11.readReg64 .r12 = rb.readReg64 .r12 ∧ rb11.readReg64 .r13 = rb.readReg64 .r13 ∧
      rb11.readReg64 .r14 = rb.readReg64 .r14 ∧ rb11.readReg64 .r15 = rb.readReg64 .r15 ∧
      rb11.readReg64 .rsi = rb.readReg64 .rsi ∧ rb11.readReg64 .r9 = auxBase ∧
      rb11.readReg64 .rax = auxvPtr :=
    ⟨h10sp.trans ((hr9 .rsp).trans (hr3 .rsp)), h10df.trans h9df,
     h10bx.trans ((hr9 .rbx).trans (hr3 .rbx)), h10bp.trans ((hr9 .rbp).trans (hr3 .rbp)),
     h10r12.trans ((hr9 .r12).trans (hr3 .r12)), h10r13.trans ((hr9 .r13).trans (hr3 .r13)),
     h10r14.trans ((hr9 .r14).trans (hr3 .r14)), h10r15.trans ((hr9 .r15).trans (hr3 .r15)),
     h10si.trans ((hr9 .rsi).trans (hr3 .rsi)), h10r9.trans (hr9 .r9), rfl⟩
  refine reaches_refl_pure rfl ?_
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
            X86.regsOwn rb11 ∗ u64Arr auxBase (List.replicate 38 0#64) ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .full auxvPtr) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb11)
  exact X86.pure_sepConj_intro_left hinv X86.Entails.rfl

/-- Stage 2 (`0x46..0x8e`): `auxv` scan loop, `__hwcap`, optional `__sysinfo`, `__libc.page_size := 0x1000`. -/
private theorem init_libc_stage_auxv_globals
    {cfg : RunCfg} {pl : LinkPlacement}
    {sp phdrAddr entryAddr rsp1 : BitVec 64} {inputs : ProcessInputs} {phnum : Nat}
    {rb11 : X86Regs} {slice : List (BitVec 8)}
    {hw0 hw1 hw2 hw3 sy0 sy1 sy2 sy3 l30 l31 l32 l33 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hv : ProcessInputs.Valid inputs)
    (h11sp : rb11.readReg64 .rsp = rsp1)
    (h11df : rb11.rflags.df = false)
    (h11ax : rb11.readReg64 .rax = execveAuxvPtr sp inputs)
    (hTgtHwcap : (pl.atomAddr init_libcAtomId + 0x6e#64) +
        (X86.Obj.word32OfBytesLE [hw0, hw1, hw2, hw3] 0).signExtend 64 = pl.symAddr "__hwcap")
    (hTgtSysinfo : (pl.atomAddr init_libcAtomId + 0x82#64) +
        (X86.Obj.word32OfBytesLE [sy0, sy1, sy2, sy3] 0).signExtend 64 = pl.symAddr "__sysinfo")
    (hTgtLibc30 : (pl.atomAddr init_libcAtomId + 0x8e#64) +
        (X86.Obj.word32OfBytesLE [l30, l31, l32, l33] 0).signExtend 64 = pl.symAddr "__libc" + 0x30#64)
    (hc42 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x42#64) [0x48#8, 0x83#8, 0xc0#8, 0x10#8])
    (hc46 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x46#64) [0x48#8, 0x8b#8, 0x10#8])
    (hc49 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x49#64) [0x48#8, 0x85#8, 0xd2#8])
    (hc4c : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x4c#64) [0x74#8, 0x11#8])
    (hc4e : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x4e#64) [0x48#8, 0x83#8, 0xfa#8, 0x25#8])
    (hc52 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x52#64) [0x77#8, 0xee#8])
    (hc54 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x54#64) [0x48#8, 0x8b#8, 0x48#8, 0x08#8])
    (hc58 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x58#64) [0x48#8, 0x89#8, 0x4c#8, 0xd4#8, 0x20#8])
    (hc5d : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x5d#64) [0xeb#8, 0xe3#8])
    (hc5f : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x5f#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8])
    (hc67 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x67#64) [0x48#8, 0x89#8, 0x05#8, hw0, hw1, hw2, hw3])
    (hc6e : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x6e#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x20#8, 0x01#8, 0x00#8, 0x00#8])
    (hc76 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x76#64) [0x48#8, 0x85#8, 0xc0#8])
    (hc79 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x79#64) [0x74#8, 0x07#8])
    (hc7b : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x7b#64) [0x48#8, 0x89#8, 0x05#8, sy0, sy1, sy2, sy3])
    (hc82 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x82#64) [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x50#8])
    (hc87 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x87#64) [0x48#8, 0x89#8, 0x05#8, l30, l31, l32, l33]) :
    let base := pl.atomAddr init_libcAtomId
    let auxBase := rsp1 + 0x20#64
    X86.Reaches cfg (base + 0x46#64)
      (X86.codeAt base slice ∗
        ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
        X86.regsOwn rb11 ∗
        u64Arr auxBase (List.replicate 38 0#64) ∗
        X86.ptsToU64 (pl.symAddr "__hwcap") .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x30#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x8e#64⌝ ∗
        ∃ₛ rb16 : X86Regs, ∃ₛ aux : List (BitVec 64), ∃ₛ sysVal : BitVec 64,
          ⌜rb16.readReg64 .rsp = rsp1 ∧
           rb16.rflags.df = false ∧
           rb16.readReg64 .rbx = rb11.readReg64 .rbx ∧
           rb16.readReg64 .rbp = rb11.readReg64 .rbp ∧
           rb16.readReg64 .r12 = rb11.readReg64 .r12 ∧
           rb16.readReg64 .r13 = rb11.readReg64 .r13 ∧
           rb16.readReg64 .r14 = rb11.readReg64 .r14 ∧
           rb16.readReg64 .r15 = rb11.readReg64 .r15 ∧
           rb16.readReg64 .rsi = rb11.readReg64 .rsi ∧
           rb16.readReg64 .r9 = rb11.readReg64 .r9 ∧
           aux.length = 38 ∧
           aux[3]? = some phdrAddr ∧
           aux[4]? = some 56#64 ∧
           aux[5]? = some (BitVec.ofNat 64 phnum) ∧
           aux[11]? = aux[12]? ∧
           aux[13]? = aux[14]? ∧
           aux[23]? = some 0#64 ∧
           aux[31]? = some (execveExecfnAddr inputs)⌝ ∗
          X86.codeAt base slice ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
          X86.regsOwn rb16 ∗
          u64Arr auxBase aux ∗
          X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysVal ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x30#64) .full 0x1000#64) := by
  intro base auxBase
  let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  have hAuxLoop := init_libc_auxv_loop (cfg := cfg) (base := base) (sp := sp) (phdrAddr := phdrAddr)
    (entryAddr := entryAddr) (inputs := inputs) (phnum := phnum) (slice := slice)
    hext hv hc42 hc46 hc49 hc4c hc4e hc52 hc54 hc58 hc5d
    pairs.length rb11 (List.replicate 38 0#64) (Nat.le_refl _) (by simp)
    (by rw [h11ax, Nat.sub_self]; exact (BitVec.add_zero _).symm)
    (fun t ht => by rw [Nat.sub_self, List.take_zero, List.getElem_replicate]; rfl)
  rw [h11sp] at hAuxLoop
  refine dup_pers_pre (Q := X86.codeAt base slice) (by sep_perm) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) (by sep_perm) ?_
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hAuxLoop)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb12 => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun aux => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨h12sp, h12df, h12bx, h12bp, h12r12, h12r13, h12r14, h12r15, h12si, h12r9, hauxLen, hauxInv⟩ => ?_
  have hauxAt : ∀ (t : Nat) (ht : t < 38),
      aux[t]'(by omega) = ElfInitCore.scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) (BitVec.ofNat 64 t) :=
    fun t ht => Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact hauxInv t ht)
  have hscan := ElfInitCore.scanAuxvPairs_execveAuxvEntries_for (cfg := x86ElfCfg)
    phdrAddr 56 phnum entryAddr hv.2.1.1
  have haux3 : aux[3]'(by omega) = phdrAddr := (hauxAt 3 (by decide)).trans hscan.2.1
  have haux4 : aux[4]'(by omega) = 56#64 := (hauxAt 4 (by decide)).trans hscan.2.2.1
  have haux5 : aux[5]'(by omega) = BitVec.ofNat 64 phnum := (hauxAt 5 (by decide)).trans hscan.2.2.2.1
  have haux6 : aux[6]'(by omega) = 0x1000#64 := (hauxAt 6 (by decide)).trans hscan.2.2.2.2.1
  have hauxUid : aux[11]'(by omega) = aux[12]'(by omega) := by
    rw [hauxAt 11 (by decide), hauxAt 12 (by decide)]
    exact hscan.2.2.2.2.2.2.2.2.1.trans (hscan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      hscan.2.2.2.2.2.2.2.2.2.1.symm)
  have hauxGid : aux[13]'(by omega) = aux[14]'(by omega) := by
    rw [hauxAt 13 (by decide), hauxAt 14 (by decide)]
    exact hscan.2.2.2.2.2.2.2.2.2.2.1.trans (hscan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
      hscan.2.2.2.2.2.2.2.2.2.2.2.1.symm)
  have hauxSec : aux[23]'(by omega) = 0#64 := (hauxAt 23 (by decide)).trans
    hscan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have haux31 : aux[31]'(by omega) = execveExecfnAddr inputs := (hauxAt 31 (by decide)).trans
    hscan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h12sp' : rb12.readReg64 .rsp = rsp1 := h12sp
  -- 0x5f: mov rax, [rsp + 0xa0] (`aux[16]`); 0x67: mov [__hwcap], rax
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (u64Arr auxBase aux ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 16 (by omega))) ?_
  let rb13 := rb12.writeReg64 .rax (aux[16]'(by omega))
  have hs5f : X86.Reaches cfg (base + 0x5f#64)
      (X86.codeAt (base + 0x5f#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb12 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 16)) .full (aux[16]'(by omega)))
      (fun pc' => ⌜pc' = base + 0x67#64⌝ ∗ X86.regsOwn rb13 ∗
        X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 16)) .full (aux[16]'(by omega))) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x5f#64) (disp := 0xa0#64)
      (bs := [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8])
      (dst := .rax) (base := .rsp) (rb := rb12) (q := .full) (v := aux[16]'(by omega))
      (hext _) (by decide) (by decide) rfl
    have ha : rb12.readReg64 .rsp + 0xa0#64 = auxBase + BitVec.ofNat 64 (8 * 16) := by
      rw [h12sp']; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
    dsimp only at h; rw [ha] at h; simpa [rb13, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hc5f hs5f (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 16)) .full (aux[16]'(by omega)) ∗
            (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 16)) .full v' -∗
              u64Arr auxBase (aux.set 16 v'))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 16 (by omega))) ?_
  have hs67 : X86.Reaches cfg (base + 0x67#64)
      (X86.codeAt (base + 0x67#64) [0x48#8, 0x89#8, 0x05#8, hw0, hw1, hw2, hw3] ∗ X86.regsOwn rb13 ∗
        X86.ptsToU64 (pl.symAddr "__hwcap") .full 0#64)
      (fun pc' => ⌜pc' = base + 0x6e#64⌝ ∗ X86.regsOwn rb13 ∗
        X86.ptsToU64 (pl.symAddr "__hwcap") .full (aux[16]'(by omega))) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0x67#64)
      (disp := (X86.Obj.word32OfBytesLE [hw0, hw1, hw2, hw3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x05#8, hw0, hw1, hw2, hw3]) (src := .rax) (rb := rb13) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rax hw0 hw1 hw2 hw3)
    have hlen : ([0x48#8, 0x89#8, 0x05#8, hw0, hw1, hw2, hw3] : List (BitVec 8)).length = 7 := rfl
    rw [hlen] at h; dsimp only at h
    rw [bv64_add_ofNat, hTgtHwcap] at h; simpa [rb13, readReg64_writeReg64_self] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hc67 hs67 (by sep_perm) ?_
  -- 0x6e: mov rax, [rsp + 0x120] (`aux[32]`); 0x76..0x82: if nonzero write `__sysinfo`
  let sysVal := aux[32]'(by omega)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (u64Arr auxBase aux ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 32 (by omega))) ?_
  let rb14 := rb13.writeReg64 .rax sysVal
  have hs6e : X86.Reaches cfg (base + 0x6e#64)
      (X86.codeAt (base + 0x6e#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x20#8, 0x01#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb13 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 32)) .full sysVal)
      (fun pc' => ⌜pc' = base + 0x76#64⌝ ∗ X86.regsOwn rb14 ∗
        X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 32)) .full sysVal) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x6e#64) (disp := 0x120#64)
      (bs := [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x20#8, 0x01#8, 0x00#8, 0x00#8])
      (dst := .rax) (base := .rsp) (rb := rb13) (q := .full) (v := sysVal)
      (hext _) (by decide) (by decide) rfl
    have ha : rb13.readReg64 .rsp + 0x120#64 = auxBase + BitVec.ofNat 64 (8 * 32) := by
      have : rb13.readReg64 .rsp = rsp1 := h12sp'
      rw [this]; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
    dsimp only at h; rw [ha] at h; simpa [rb14, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hc6e hs6e (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 32)) .full sysVal ∗
            (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 32)) .full v' -∗
              u64Arr auxBase (aux.set 32 v'))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 32 (by omega))) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_exists_pure_c hc76 (step_test_reg64_self (cfg := cfg) (pc := base + 0x76#64)
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb14)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb15 hag15 => ?_
  have hr15 : ∀ r, rb15.readReg64 r = rb14.readReg64 r := fun r => agreeExcept_af_regs hag15 r
  have h15df : rb15.rflags.df = false := by
    have h := agreeExcept_af_df hag15
    simp only [X86Regs.setRFlags, computeLogicFlags, rb14, rb13] at h
    exact h.trans (h12df.trans h11df)
  have hSysStep : X86.Reaches cfg (base + 0x79#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb15 ∗ X86.ptsToU64 (pl.symAddr "__sysinfo") .full 0#64)
      (fun pc' => ⌜pc' = base + 0x82#64⌝ ∗ X86.regsOwn rb15 ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysVal) := by
    by_cases hsy0 : sysVal = 0#64
    · have hje : evalCond .e rb15.rflags = true := by
        have hzf := agreeExcept_af_zf hag15; dsimp only [evalCond]; rw [hzf]
        simp only [X86Regs.setRFlags, computeLogicFlags, rb14, readReg64_writeReg64_self, hsy0]
        decide
      have hs79 : X86.Reaches cfg (base + 0x79#64)
          (X86.codeAt (base + 0x79#64) [0x74#8, 0x07#8] ∗ X86.regsOwn rb15)
          (fun pc' => ⌜pc' = base + 0x82#64⌝ ∗ X86.regsOwn rb15) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x79#64) (cc := .e) (disp := 0x07#64)
          (bs := [0x74#8, 0x07#8]) (rb := rb15) (hext _) (by decide) (by decide) rfl
        simpa [hje, bv64_add_ofNat] using h
      refine step_bind_c hc79 hs79 (by sep_perm) ?_
      rw [hsy0]
      refine reaches_refl_pure rfl ?_
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.regsOwn rb15 ∗ X86.ptsToU64 (pl.symAddr "__sysinfo") .full 0#64) ∗ _))
        (X86.sepConj_elim_left _ _)
    · have hje : evalCond .e rb15.rflags = false := by
        have hzf := agreeExcept_af_zf hag15; dsimp only [evalCond]; rw [hzf]
        simp only [X86Regs.setRFlags, computeLogicFlags, rb14, readReg64_writeReg64_self, opSizeMask, bv64_and_mask64_ti]
        exact beq_eq_false_iff_ne.mpr hsy0
      have hs79 : X86.Reaches cfg (base + 0x79#64)
          (X86.codeAt (base + 0x79#64) [0x74#8, 0x07#8] ∗ X86.regsOwn rb15)
          (fun pc' => ⌜pc' = base + 0x7b#64⌝ ∗ X86.regsOwn rb15) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x79#64) (cc := .e) (disp := 0x07#64)
          (bs := [0x74#8, 0x07#8]) (rb := rb15) (hext _) (by decide) (by decide) rfl
        simpa [hje, bv64_add_ofNat] using h
      refine step_bind_c hc79 hs79 (by sep_perm) ?_
      have hs7b : X86.Reaches cfg (base + 0x7b#64)
          (X86.codeAt (base + 0x7b#64) [0x48#8, 0x89#8, 0x05#8, sy0, sy1, sy2, sy3] ∗ X86.regsOwn rb15 ∗
            X86.ptsToU64 (pl.symAddr "__sysinfo") .full 0#64)
          (fun pc' => ⌜pc' = base + 0x82#64⌝ ∗ X86.regsOwn rb15 ∗
            X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysVal) := by
        have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0x7b#64)
          (disp := (X86.Obj.word32OfBytesLE [sy0, sy1, sy2, sy3] 0).signExtend 64)
          (bs := [0x48#8, 0x89#8, 0x05#8, sy0, sy1, sy2, sy3]) (src := .rax) (rb := rb15) (vOld := 0#64)
          (hext _) (by simp) (by simp) (decode_mov_rip_rax sy0 sy1 sy2 sy3)
        have hlen : ([0x48#8, 0x89#8, 0x05#8, sy0, sy1, sy2, sy3] : List (BitVec 8)).length = 7 := rfl
        rw [hlen] at h; dsimp only at h
        rw [bv64_add_ofNat, hTgtSysinfo, hr15 .rax] at h
        simpa [rb14, readReg64_writeReg64_self] using h
      refine step_bind_c hc7b hs7b (by sep_perm) ?_
      refine reaches_refl_pure rfl ?_
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.regsOwn rb15 ∗ X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysVal) ∗ _))
        (X86.sepConj_elim_left _ _)
  rw [bv64_add_ofNat]
  refine dup_pers_pre (Q := X86.codeAt base slice) (by sep_perm) ?_
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hSysStep)) ?_
  -- 0x82: mov rax, [rsp + 0x50] (`aux[6] = 0x1000`); 0x87: mov [__libc + 0x30], rax
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (u64Arr auxBase aux ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 6 (by omega))) ?_
  let rb16 := rb15.writeReg64 .rax 0x1000#64
  have hs82 : X86.Reaches cfg (base + 0x82#64)
      (X86.codeAt (base + 0x82#64) [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x50#8] ∗
        X86.regsOwn rb15 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 6)) .full (aux[6]'(by omega)))
      (fun pc' => ⌜pc' = base + 0x87#64⌝ ∗ X86.regsOwn rb16 ∗
        X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 6)) .full (aux[6]'(by omega))) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x82#64) (disp := 0x50#64)
      (bs := [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x50#8]) (dst := .rax) (base := .rsp)
      (rb := rb15) (q := .full) (v := aux[6]'(by omega)) (hext _) (by decide) (by decide) rfl
    have ha : rb15.readReg64 .rsp + 0x50#64 = auxBase + BitVec.ofNat 64 (8 * 6) := by
      rw [hr15 .rsp]; change rb12.readReg64 .rsp + 0x50#64 = _
      rw [h12sp']; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
    dsimp only at h; rw [ha, haux6] at h; simpa [rb16, haux6, bv64_add_ofNat] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hc82 hs82 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 6)) .full (aux[6]'(by omega)) ∗
            (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 6)) .full v' -∗
              u64Arr auxBase (aux.set 6 v'))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 6 (by omega))) ?_
  have hs87 : X86.Reaches cfg (base + 0x87#64)
      (X86.codeAt (base + 0x87#64) [0x48#8, 0x89#8, 0x05#8, l30, l31, l32, l33] ∗ X86.regsOwn rb16 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x30#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x8e#64⌝ ∗ X86.regsOwn rb16 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x30#64) .full 0x1000#64) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0x87#64)
      (disp := (X86.Obj.word32OfBytesLE [l30, l31, l32, l33] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x05#8, l30, l31, l32, l33]) (src := .rax) (rb := rb16) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rax l30 l31 l32 l33)
    have hlen : ([0x48#8, 0x89#8, 0x05#8, l30, l31, l32, l33] : List (BitVec 8)).length = 7 := rfl
    rw [hlen] at h; dsimp only at h
    rw [bv64_add_ofNat, hTgtLibc30] at h; simpa [rb16, readReg64_writeReg64_self] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine step_bind_c hc87 hs87 (by sep_perm) ?_
  have hinv : rb16.readReg64 .rsp = rsp1 ∧ rb16.rflags.df = false ∧
      rb16.readReg64 .rbx = rb11.readReg64 .rbx ∧ rb16.readReg64 .rbp = rb11.readReg64 .rbp ∧
      rb16.readReg64 .r12 = rb11.readReg64 .r12 ∧ rb16.readReg64 .r13 = rb11.readReg64 .r13 ∧
      rb16.readReg64 .r14 = rb11.readReg64 .r14 ∧ rb16.readReg64 .r15 = rb11.readReg64 .r15 ∧
      rb16.readReg64 .rsi = rb11.readReg64 .rsi ∧ rb16.readReg64 .r9 = rb11.readReg64 .r9 ∧
      aux.length = 38 ∧ aux[3]? = some phdrAddr ∧ aux[4]? = some 56#64 ∧
      aux[5]? = some (BitVec.ofNat 64 phnum) ∧ aux[11]? = aux[12]? ∧ aux[13]? = aux[14]? ∧
      aux[23]? = some 0#64 ∧ aux[31]? = some (execveExecfnAddr inputs) :=
    ⟨(hr15 .rsp).trans h12sp', h15df,
     (hr15 .rbx).trans h12bx, (hr15 .rbp).trans h12bp,
     (hr15 .r12).trans h12r12, (hr15 .r13).trans h12r13,
     (hr15 .r14).trans h12r14, (hr15 .r15).trans h12r15,
     (hr15 .rsi).trans h12si, (hr15 .r9).trans h12r9,
     hauxLen,
     by rw [List.getElem?_eq_getElem (by omega), haux3],
     by rw [List.getElem?_eq_getElem (by omega), haux4],
     by rw [List.getElem?_eq_getElem (by omega), haux5],
     by rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hauxUid],
     by rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hauxGid],
     by rw [List.getElem?_eq_getElem (by omega), hauxSec],
     by rw [List.getElem?_eq_getElem (by omega), haux31]⟩
  refine reaches_refl_pure rfl ?_
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
            X86.regsOwn rb16 ∗ u64Arr auxBase aux ∗
            X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysVal ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x30#64) .full 0x1000#64) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb16)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ aux)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ sysVal)
  exact X86.pure_sepConj_intro_left hinv X86.Entails.rfl

/-- Stage 3 (`0x93..0xda`): `__progname_full` / `__progname` store and slash-scan loop. -/
private theorem init_libc_stage_from93
    {cfg : RunCfg} {pl : LinkPlacement} (hpl : MuslRustX86TlsPlacement pl)
    {rbP : X86Regs} {strAddr : BitVec 64} {slice cs : List (BitVec 8)}
    {fs0 fs1 fs2 fs3 fs4 fs5 fs6 ps0 ps1 ps2 ps3 ps4 ps5 ps6 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hCsLen : (cs ++ [0#8]).length ≤ 2 ^ 64)
    (hPsi : rbP.readReg64 .rsi = strAddr)
    (hPdf : rbP.rflags.df = false)
    (hFchk : checkGotWindow7 .gotpcrel (pl.atomAddr init_libcAtomId + 0x96#64)
        (pl.codeTargetBase (.sym "__progname_full" false)) (pl.gotSlot (.sym "__progname_full" false))
        (-4) 0x48#8 0x8b#8 0x05#8 fs0 fs1 fs2 fs3 fs4 fs5 fs6 = true)
    (hPchk : checkGotWindow7 .gotpcrel (pl.atomAddr init_libcAtomId + 0x9d#64)
        (pl.codeTargetBase (.sym "__progname" false)) (pl.gotSlot (.sym "__progname" false))
        (-4) 0x48#8 0x8b#8 0x15#8 ps0 ps1 ps2 ps3 ps4 ps5 ps6 = true)
    (hc93 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x93#64) [fs0, fs1, fs2, fs3, fs4, fs5, fs6])
    (hc9a : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x9a#64) [ps0, ps1, ps2, ps3, ps4, ps5, ps6])
    (hca1 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xa1#64) [0x48#8, 0x89#8, 0x30#8])
    (hca4 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xa4#64) [0x48#8, 0x89#8, 0x32#8])
    (hca7 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xa7#64) [0x48#8, 0x83#8, 0xc6#8, 0x01#8])
    (hcab : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xab#64) [0xeb#8, 0x1c#8])
    (hcc5 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xc5#64) [0x48#8, 0x83#8, 0xc6#8, 0x01#8])
    (hcc9 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xc9#64) [0x0f#8, 0xb6#8, 0x46#8, 0xff#8])
    (hccd : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xcd#64) [0x84#8, 0xc0#8])
    (hccf : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xcf#64) [0x74#8, 0x09#8])
    (hcd1 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xd1#64) [0x3c#8, 0x2f#8])
    (hcd3 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xd3#64) [0x75#8, 0xf0#8])
    (hcd5 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xd5#64) [0x48#8, 0x89#8, 0x32#8])
    (hcd8 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xd8#64) [0xeb#8, 0xeb#8]) :
    let base := pl.atomAddr init_libcAtomId
    X86.Reaches cfg (base + 0x93#64)
      (X86.codeAt base slice ∗
        GotSlotFrozen pl (.sym "__progname_full" false) ∗
        GotSlotFrozen pl (.sym "__progname" false) ∗
        X86.regsOwn rbP ∗
        X86.ptsTo strAddr .discarded (cs ++ [0#8]) ∗
        X86.ptsToU64 (pl.symAddr "__progname_full") .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__progname") .full 0#64)
      (fun pc' => ⌜pc' = base + 0xda#64⌝ ∗
        ∃ₛ rbQ : X86Regs,
          ⌜rbQ.readReg64 .rsp = rbP.readReg64 .rsp ∧
           rbQ.rflags.df = false ∧
           rbQ.readReg64 .rbx = rbP.readReg64 .rbx ∧
           rbQ.readReg64 .rbp = rbP.readReg64 .rbp ∧
           rbQ.readReg64 .r12 = rbP.readReg64 .r12 ∧
           rbQ.readReg64 .r13 = rbP.readReg64 .r13 ∧
           rbQ.readReg64 .r14 = rbP.readReg64 .r14 ∧
           rbQ.readReg64 .r15 = rbP.readReg64 .r15 ∧
           rbQ.readReg64 .r9 = rbP.readReg64 .r9⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rbQ) := by
  intro base
  -- 0x93: mov rax, __progname_full@GOTPCREL(%rip)
  let rbP1 := rbP.writeReg64 .rax (pl.symAddr "__progname_full")
  have hs93 : X86.Reaches cfg (base + 0x93#64)
      (X86.codeAt (base + 0x93#64) [fs0, fs1, fs2, fs3, fs4, fs5, fs6] ∗
        GotSlotFrozen pl (.sym "__progname_full" false) ∗ X86.regsOwn rbP)
      (fun pc' => ⌜pc' = base + 0x9a#64⌝ ∗ GotSlotFrozen pl (.sym "__progname_full" false) ∗
        X86.regsOwn rbP1) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 0x93)
      (r := { offset := 0x96, kind := .gotpcrel, target := .sym "__progname_full" false, addend := -4 })
      (a0 := 0x48#8) (a2 := 0x05#8) (dst := .rax) (rb := rbP)
      (hext _) rfl hpl.progname_full_def rfl rfl (by decide) (by decide)
      decode_lea_rax_rip decode_mov_rax_rip decode_mov_rax_imm32s hFchk
    have htgt : pl.codeTargetBase (.sym "__progname_full" false) = pl.symAddr "__progname_full" := by
      simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.progname_full_def]
    dsimp only at h; rw [htgt] at h; simpa [rbP1] using h
  refine step_bind_c hc93 hs93 (by sep_perm) ?_
  -- 0x9a: mov rdx, __progname@GOTPCREL(%rip)
  let rbP2 := rbP1.writeReg64 .rdx (pl.symAddr "__progname")
  have hs9a : X86.Reaches cfg (base + 0x9a#64)
      (X86.codeAt (base + 0x9a#64) [ps0, ps1, ps2, ps3, ps4, ps5, ps6] ∗
        GotSlotFrozen pl (.sym "__progname" false) ∗ X86.regsOwn rbP1)
      (fun pc' => ⌜pc' = base + 0xa1#64⌝ ∗ GotSlotFrozen pl (.sym "__progname" false) ∗
        X86.regsOwn rbP2) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 0x9a)
      (r := { offset := 0x9d, kind := .gotpcrel, target := .sym "__progname" false, addend := -4 })
      (a0 := 0x48#8) (a2 := 0x15#8) (dst := .rdx) (rb := rbP1)
      (hext _) rfl hpl.progname_def rfl rfl (by decide) (by decide)
      decode_lea_rdx_rip decode_mov_rdx_rip decode_mov_rdx_imm32s hPchk
    have htgt : pl.codeTargetBase (.sym "__progname" false) = pl.symAddr "__progname" := by
      simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.progname_def]
    dsimp only at h; rw [htgt] at h; simpa [rbP2] using h
  refine step_bind_c hc9a hs9a (by sep_perm) ?_
  -- 0xa1: mov [rax], rsi; 0xa4: mov [rdx], rsi
  have hsa1 : X86.Reaches cfg (base + 0xa1#64)
      (X86.codeAt (base + 0xa1#64) [0x48#8, 0x89#8, 0x30#8] ∗ X86.regsOwn rbP2 ∗
        X86.ptsToU64 (pl.symAddr "__progname_full") .full 0#64)
      (fun pc' => ⌜pc' = base + 0xa4#64⌝ ∗ X86.regsOwn rbP2 ∗
        X86.ptsToU64 (pl.symAddr "__progname_full") .full strAddr) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0xa1#64) (disp := 0#64)
      (bs := [0x48#8, 0x89#8, 0x30#8]) (base := .rax) (src := .rsi) (rb := rbP2) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    have hsi : rbP2.readReg64 .rsi = strAddr := hPsi
    have hax : rbP2.readReg64 .rax = pl.symAddr "__progname_full" := rfl
    dsimp only at h; rw [hsi, hax, BitVec.add_zero] at h; simpa [bv64_add_ofNat] using h
  refine step_bind_c hca1 hsa1 (by sep_perm) ?_
  have hsa4 : X86.Reaches cfg (base + 0xa4#64)
      (X86.codeAt (base + 0xa4#64) [0x48#8, 0x89#8, 0x32#8] ∗ X86.regsOwn rbP2 ∗
        X86.ptsToU64 (pl.symAddr "__progname") .full 0#64)
      (fun pc' => ⌜pc' = base + 0xa7#64⌝ ∗ X86.regsOwn rbP2 ∗
        X86.ptsToU64 (pl.symAddr "__progname") .full strAddr) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0xa4#64) (disp := 0#64)
      (bs := [0x48#8, 0x89#8, 0x32#8]) (base := .rdx) (src := .rsi) (rb := rbP2) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    have hsi : rbP2.readReg64 .rsi = strAddr := hPsi
    have hdx : rbP2.readReg64 .rdx = pl.symAddr "__progname" := rfl
    dsimp only at h; rw [hsi, hdx, BitVec.add_zero] at h; simpa [bv64_add_ofNat] using h
  refine step_bind_c hca4 hsa4 (by sep_perm) ?_
  -- 0xa7: add rsi, 1; 0xab: jmp 0xc9
  let rbP3 := (rbP2.writeReg64 .rsi (strAddr + 1#64)).setRFlags
    (computeAdd .Q64 strAddr 1#64 false rbP2.rflags.df).2
  have hsa7 : X86.Reaches cfg (base + 0xa7#64)
      (X86.codeAt (base + 0xa7#64) [0x48#8, 0x83#8, 0xc6#8, 0x01#8] ∗ X86.regsOwn rbP2)
      (fun pc' => ⌜pc' = base + 0xab#64⌝ ∗ X86.regsOwn rbP3) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0xa7#64) (imm := 1#64)
      (bs := [0x48#8, 0x83#8, 0xc6#8, 0x01#8]) (r := .rsi) (rb := rbP2)
      (hext _) (by decide) (by decide) rfl
    have hsi : rbP2.readReg64 .rsi = strAddr := hPsi
    dsimp only at h; rw [hsi] at h; simpa [rbP3, bv64_add_ofNat] using h
  refine step_bind_c hca7 hsa7 (by sep_perm) ?_
  have hsab : X86.Reaches cfg (base + 0xab#64)
      (X86.codeAt (base + 0xab#64) [0xeb#8, 0x1c#8] ∗ X86.regsOwn rbP3)
      (fun pc' => ⌜pc' = base + 0xc9#64⌝ ∗ X86.regsOwn rbP3) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 0xab#64) (disp := 0x1c#64)
      (bs := [0xeb#8, 0x1c#8]) (rb := rbP3) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, bv64_add_ofNat] at h; simpa using h
  refine step_bind_c hcab hsab (by sep_perm) ?_
  -- 0xc9..0xda: `progname` scan loop
  have hProgLoop := init_libc_progname_loop (cfg := cfg) (base := base) (strAddr := strAddr)
    (progAddr := pl.symAddr "__progname") (slice := slice) (strBytes := cs ++ [0#8])
    hext hCsLen
    ⟨cs.length, by simp, by simp⟩
    (fun k hk => by
      have hkeq : k = cs.length := by simp at hk; omega
      subst hkeq; simp)
    hcc5 hcc9 hccd hccf hcd1 hcd3 hcd5 hcd8
    (cs ++ [0#8]).length rbP3 strAddr (by simp) (Nat.le_refl _) rfl
    (by rw [Nat.sub_self]; rfl)
  refine dup_pers_pre (Q := X86.codeAt base slice) (by sep_perm) ?_
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hProgLoop)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rbQ => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun _progOut => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hQsp, hQdf, hQbx, hQbp, hQr12, hQr13, hQr14, hQr15, hQr9⟩ => ?_
  have hP3df : rbP3.rflags.df = false := by
    simp only [rbP3, rbP2, rbP1, rflags_df_setRFlags_ti, computeAdd_df_ti, rflags_df_writeReg64_ti, hPdf]
  have hinv : rbQ.readReg64 .rsp = rbP.readReg64 .rsp ∧ rbQ.rflags.df = false ∧
      rbQ.readReg64 .rbx = rbP.readReg64 .rbx ∧ rbQ.readReg64 .rbp = rbP.readReg64 .rbp ∧
      rbQ.readReg64 .r12 = rbP.readReg64 .r12 ∧ rbQ.readReg64 .r13 = rbP.readReg64 .r13 ∧
      rbQ.readReg64 .r14 = rbP.readReg64 .r14 ∧ rbQ.readReg64 .r15 = rbP.readReg64 .r15 ∧
      rbQ.readReg64 .r9 = rbP.readReg64 .r9 :=
    ⟨hQsp, hQdf.trans hP3df, hQbx, hQbp, hQr12, hQr13, hQr14, hQr15, hQr9⟩
  refine reaches_refl_pure rfl ?_
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rbQ) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbQ)
  exact X86.pure_sepConj_intro_left hinv X86.Entails.rfl

/-- Stage 4 (`0x8e..0xda`): `argv[0]` / `AT_EXECFN` dispatch into `init_libc_stage_from93`. -/
private theorem init_libc_stage_progname
    {cfg : RunCfg} {pl : LinkPlacement} (hpl : MuslRustX86TlsPlacement pl)
    {sp phdrAddr entryAddr rsp1 : BitVec 64} {inputs : ProcessInputs} {phnum : Nat}
    {rb16 : X86Regs} {slice : List (BitVec 8)} {aux : List (BitVec 64)}
    {fs0 fs1 fs2 fs3 fs4 fs5 fs6 ps0 ps1 ps2 ps3 ps4 ps5 ps6 lc0 lc1 lc2 lc3 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hv : ProcessInputs.Valid inputs)
    (h16si : rb16.readReg64 .rsi = execveArgv0 inputs)
    (h16sp : rb16.readReg64 .rsp = rsp1)
    (h16df : rb16.rflags.df = false)
    (hauxLen : aux.length = 38)
    (haux31 : aux[31]'(by omega) = execveExecfnAddr inputs)
    (hFchk : checkGotWindow7 .gotpcrel (pl.atomAddr init_libcAtomId + 0x96#64)
        (pl.codeTargetBase (.sym "__progname_full" false)) (pl.gotSlot (.sym "__progname_full" false))
        (-4) 0x48#8 0x8b#8 0x05#8 fs0 fs1 fs2 fs3 fs4 fs5 fs6 = true)
    (hPchk : checkGotWindow7 .gotpcrel (pl.atomAddr init_libcAtomId + 0x9d#64)
        (pl.codeTargetBase (.sym "__progname" false)) (pl.gotSlot (.sym "__progname" false))
        (-4) 0x48#8 0x8b#8 0x15#8 ps0 ps1 ps2 ps3 ps4 ps5 ps6 = true)
    (hTgtStr0 : (pl.atomAddr init_libcAtomId + 0xbc#64) +
        (X86.Obj.word32OfBytesLE [lc0, lc1, lc2, lc3] 0).signExtend 64 = pl.atomAddr init_libc_str1_1_off0AtomId)
    (hc8e : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x8e#64) [0x48#8, 0x85#8, 0xf6#8])
    (hc91 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x91#64) [0x74#8, 0x1a#8])
    (hc93 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x93#64) [fs0, fs1, fs2, fs3, fs4, fs5, fs6])
    (hc9a : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0x9a#64) [ps0, ps1, ps2, ps3, ps4, ps5, ps6])
    (hca1 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xa1#64) [0x48#8, 0x89#8, 0x30#8])
    (hca4 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xa4#64) [0x48#8, 0x89#8, 0x32#8])
    (hca7 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xa7#64) [0x48#8, 0x83#8, 0xc6#8, 0x01#8])
    (hcab : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xab#64) [0xeb#8, 0x1c#8])
    (hcad : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xad#64) [0x48#8, 0x8b#8, 0xb4#8, 0x24#8, 0x18#8, 0x01#8, 0x00#8, 0x00#8])
    (hcb5 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xb5#64) [0x48#8, 0x8d#8, 0x05#8, lc0, lc1, lc2, lc3])
    (hcbc : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xbc#64) [0x48#8, 0x85#8, 0xf6#8])
    (hcbf : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xbf#64) [0x48#8, 0x0f#8, 0x44#8, 0xf0#8])
    (hcc3 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xc3#64) [0xeb#8, 0xce#8])
    (hcc5 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xc5#64) [0x48#8, 0x83#8, 0xc6#8, 0x01#8])
    (hcc9 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xc9#64) [0x0f#8, 0xb6#8, 0x46#8, 0xff#8])
    (hccd : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xcd#64) [0x84#8, 0xc0#8])
    (hccf : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xcf#64) [0x74#8, 0x09#8])
    (hcd1 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xd1#64) [0x3c#8, 0x2f#8])
    (hcd3 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xd3#64) [0x75#8, 0xf0#8])
    (hcd5 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xd5#64) [0x48#8, 0x89#8, 0x32#8])
    (hcd8 : X86.codeAt (pl.atomAddr init_libcAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_libcAtomId + 0xd8#64) [0xeb#8, 0xeb#8]) :
    let base := pl.atomAddr init_libcAtomId
    let auxBase := rsp1 + 0x20#64
    X86.Reaches cfg (base + 0x8e#64)
      (X86.codeAt base slice ∗
        GotSlotFrozen pl (.sym "__progname_full" false) ∗
        GotSlotFrozen pl (.sym "__progname" false) ∗
        ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
        X86.regsOwn rb16 ∗
        u64Arr auxBase aux ∗
        X86.ptsToU64 (pl.symAddr "__progname_full") .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__progname") .full 0#64)
      (fun pc' => ⌜pc' = base + 0xda#64⌝ ∗
        ∃ₛ rbQ : X86Regs,
          ⌜rbQ.readReg64 .rsp = rsp1 ∧
           rbQ.rflags.df = false ∧
           rbQ.readReg64 .rbx = rb16.readReg64 .rbx ∧
           rbQ.readReg64 .rbp = rb16.readReg64 .rbp ∧
           rbQ.readReg64 .r12 = rb16.readReg64 .r12 ∧
           rbQ.readReg64 .r13 = rb16.readReg64 .r13 ∧
           rbQ.readReg64 .r14 = rb16.readReg64 .r14 ∧
           rbQ.readReg64 .r15 = rb16.readReg64 .r15 ∧
           rbQ.readReg64 .r9 = rb16.readReg64 .r9⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rbQ ∗ u64Arr auxBase aux) := by
  intro base auxBase
  refine step_bind_exists_pure_c hc8e (step_test_reg64_self (cfg := cfg) (pc := base + 0x8e#64)
    (bs := [0x48#8, 0x85#8, 0xf6#8]) (r := .rsi) (rb := rb16)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb17 hag17 => ?_
  have hr17 : ∀ r, rb17.readReg64 r = rb16.readReg64 r := fun r => agreeExcept_af_regs hag17 r
  have h17df : rb17.rflags.df = false := by
    have h := agreeExcept_af_df hag17; simp only [X86Regs.setRFlags, computeLogicFlags] at h
    exact h.trans h16df
  have hStrNe := execve_str_ptrs_ne_zero hv
  rw [bv64_add_ofNat]
  by_cases hargv : 0 < inputs.argv.length
  · -- Non-empty `argv`: `argv[0] ≠ 0`, `je 0xad` not taken
    have hne : execveArgv0 inputs ≠ 0#64 := hStrNe.2.1 hargv
    have hje : evalCond .e rb17.rflags = false := by
      have hzf := agreeExcept_af_zf hag17; dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, h16si, opSizeMask, bv64_and_mask64_ti]
      exact beq_eq_false_iff_ne.mpr hne
    have hs91 : X86.Reaches cfg (base + 0x91#64)
        (X86.codeAt (base + 0x91#64) [0x74#8, 0x1a#8] ∗ X86.regsOwn rb17)
        (fun pc' => ⌜pc' = base + 0x93#64⌝ ∗ X86.regsOwn rb17) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x91#64) (cc := .e) (disp := 0x1a#64)
        (bs := [0x74#8, 0x1a#8]) (rb := rb17) (hext _) (by decide) (by decide) rfl
      simpa [hje, bv64_add_ofNat] using h
    refine step_bind_c hc91 hs91 (by sep_perm) ?_
    have hCstr : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsTo (execveArgv0 inputs) .discarded (inputs.argv[0]'hargv ++ [0#8]) := by
      have h := ExecveStackLayout.argv_cstr_ptsTo (sp := sp) (inputs := inputs)
        (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr) hargv
      simp only [execveArgv0, hargv, ↓reduceDIte]; exact h
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗ _)) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hCstr) ?_
    have h93 := init_libc_stage_from93 hpl (cfg := cfg) (rbP := rb17)
      (strAddr := execveArgv0 inputs) (slice := slice) (cs := inputs.argv[0]'hargv)
      hext (hStrNe.2.2.2.1 hargv) ((hr17 .rsi).trans h16si) h17df hFchk hPchk
      hc93 hc9a hca1 hca4 hca7 hcab hcc5 hcc9 hccd hccf hcd1 hcd3 hcd5 hcd8
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame (u64Arr auxBase aux) h93)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.sepConj_mono_right _
        (X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
          (X86.sepExists_mono fun rbQ => by
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
              (X86.sepConj_mono ?_ (by sep_perm))
            exact X86.pure_elim fun h => X86.pure_intro
              ⟨h.1.trans ((hr17 .rsp).trans h16sp), h.2.1,
               h.2.2.1.trans (hr17 .rbx), h.2.2.2.1.trans (hr17 .rbp),
               h.2.2.2.2.1.trans (hr17 .r12), h.2.2.2.2.2.1.trans (hr17 .r13),
               h.2.2.2.2.2.2.1.trans (hr17 .r14), h.2.2.2.2.2.2.2.1.trans (hr17 .r15),
               h.2.2.2.2.2.2.2.2.trans (hr17 .r9)⟩)))
  · -- Empty `argv`: `argv[0] = 0`, `je 0xad` taken -> load `aux[31] = execveExecfnAddr inputs ≠ 0`
    have h0 : execveArgv0 inputs = 0#64 := by simp only [execveArgv0, hargv, ↓reduceDIte]
    have hje : evalCond .e rb17.rflags = true := by
      have hzf := agreeExcept_af_zf hag17; dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, h16si, h0]; decide
    have hs91 : X86.Reaches cfg (base + 0x91#64)
        (X86.codeAt (base + 0x91#64) [0x74#8, 0x1a#8] ∗ X86.regsOwn rb17)
        (fun pc' => ⌜pc' = base + 0xad#64⌝ ∗ X86.regsOwn rb17) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x91#64) (cc := .e) (disp := 0x1a#64)
        (bs := [0x74#8, 0x1a#8]) (rb := rb17) (hext _) (by decide) (by decide) rfl
      simpa [hje, bv64_add_ofNat] using h
    refine step_bind_c hc91 hs91 (by sep_perm) ?_
    -- 0xad: mov rsi, [rsp + 0x118] (`aux[31] = execveExecfnAddr inputs`)
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (u64Arr auxBase aux ∗ _)) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_focus auxBase aux 31 (by omega))) ?_
    let rb18 := rb17.writeReg64 .rsi (execveExecfnAddr inputs)
    have hsad : X86.Reaches cfg (base + 0xad#64)
        (X86.codeAt (base + 0xad#64) [0x48#8, 0x8b#8, 0xb4#8, 0x24#8, 0x18#8, 0x01#8, 0x00#8, 0x00#8] ∗
          X86.regsOwn rb17 ∗ X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 31)) .full (aux[31]'(by omega)))
        (fun pc' => ⌜pc' = base + 0xb5#64⌝ ∗ X86.regsOwn rb18 ∗
          X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 31)) .full (aux[31]'(by omega))) := by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0xad#64) (disp := 0x118#64)
        (bs := [0x48#8, 0x8b#8, 0xb4#8, 0x24#8, 0x18#8, 0x01#8, 0x00#8, 0x00#8])
        (dst := .rsi) (base := .rsp) (rb := rb17) (q := .full) (v := aux[31]'(by omega))
        (hext _) (by decide) (by decide) rfl
      have ha : rb17.readReg64 .rsp + 0x118#64 = auxBase + BitVec.ofNat 64 (8 * 31) := by
        rw [(hr17 .rsp).trans h16sp]; dsimp only [auxBase]; rw [BitVec.add_assoc]; congr 1
      dsimp only at h; rw [ha, haux31] at h; simpa [rb18, haux31, bv64_add_ofNat] using h
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
    refine step_bind_c hcad hsad (by sep_perm) ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 31)) .full (aux[31]'(by omega)) ∗
              (∀ₛ v', X86.ptsToU64 (auxBase + BitVec.ofNat 64 (8 * 31)) .full v' -∗
                u64Arr auxBase (aux.set 31 v'))) ∗ _)) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (u64Arr_restore_self auxBase aux 31 (by omega))) ?_
    -- 0xb5: lea rax, .LC0(%rip)
    let rb19 := rb18.writeReg64 .rax (pl.atomAddr init_libc_str1_1_off0AtomId)
    have hsb5 : X86.Reaches cfg (base + 0xb5#64)
        (X86.codeAt (base + 0xb5#64) [0x48#8, 0x8d#8, 0x05#8, lc0, lc1, lc2, lc3] ∗ X86.regsOwn rb18)
        (fun pc' => ⌜pc' = base + 0xbc#64⌝ ∗ X86.regsOwn rb19) := by
      have h := step_lea_rip (cfg := cfg) (pc := base + 0xb5#64)
        (disp := (X86.Obj.word32OfBytesLE [lc0, lc1, lc2, lc3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x05#8, lc0, lc1, lc2, lc3]) (dst := .rax) (rb := rb18)
        (hext _) (by simp) (by simp) (decode_lea_rax_rip lc0 lc1 lc2 lc3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [bv64_add_ofNat, hTgtStr0] at h; simpa [rb19] using h
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
    refine step_bind_c hcb5 hsb5 (by sep_perm) ?_
    -- 0xbc: test rsi, rsi
    refine step_bind_exists_pure_c hcbc (step_test_reg64_self (cfg := cfg) (pc := base + 0xbc#64)
      (bs := [0x48#8, 0x85#8, 0xf6#8]) (r := .rsi) (rb := rb19)
      (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb20 hag20 => ?_
    have hr20 : ∀ r, rb20.readReg64 r = rb19.readReg64 r := fun r => agreeExcept_af_regs hag20 r
    have h20df : rb20.rflags.df = false := by
      have h := agreeExcept_af_df hag20; simp only [X86Regs.setRFlags, computeLogicFlags, rb19, rb18] at h
      exact h.trans h17df
    have hcmov : evalCond .e rb20.rflags = false := by
      have hzf := agreeExcept_af_zf hag20
      have hr19s : rb19.readReg64 .rsi = execveExecfnAddr inputs := by
        simp only [rb19, rb18, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
          ne_eq, reduceCtorEq, not_false_eq_true]
      dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, hr19s, opSizeMask, bv64_and_mask64_ti]
      exact beq_eq_false_iff_ne.mpr hStrNe.2.2.1
    rw [bv64_add_ofNat]
    -- 0xbf: cmove rsi, rax (condition false -> rsi unchanged)
    have hsbf : X86.Reaches cfg (base + 0xbf#64)
        (X86.codeAt (base + 0xbf#64) [0x48#8, 0x0f#8, 0x44#8, 0xf0#8] ∗ X86.regsOwn rb20)
        (fun pc' => ⌜pc' = base + 0xc3#64⌝ ∗ X86.regsOwn rb20) := by
      have h := step_cmovcc_reg64_reg64 (cfg := cfg) (pc := base + 0xbf#64) (cc := .e)
        (bs := [0x48#8, 0x0f#8, 0x44#8, 0xf0#8]) (dst := .rsi) (src := .rax) (rb := rb20)
        (hext _) (by decide) (by decide) rfl
      simpa [hcmov, bv64_add_ofNat] using h
    refine step_bind_c hcbf hsbf (by sep_perm) ?_
    -- 0xc3: jmp 0x93
    have hsc3 : X86.Reaches cfg (base + 0xc3#64)
        (X86.codeAt (base + 0xc3#64) [0xeb#8, 0xce#8] ∗ X86.regsOwn rb20)
        (fun pc' => ⌜pc' = base + 0x93#64⌝ ∗ X86.regsOwn rb20) := by
      have h := step_jmp_rel (cfg := cfg) (pc := base + 0xc3#64) (disp := 0xffffffffffffffce#64)
        (bs := [0xeb#8, 0xce#8]) (rb := rb20) (hext _) (by decide) (by decide) rfl
      have hlen : ([0xeb#8, 0xce#8] : List (BitVec 8)).length = 2 := rfl
      have hpc : base + 0xc3#64 + 2#64 + 0xffffffffffffffce#64 = base + 0x93#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [hlen] at h; rw [hpc] at h; exact h
    refine step_bind_c hcc3 hsc3 (by sep_perm) ?_
    have hExecfn : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsTo (execveExecfnAddr inputs) .discarded (inputs.execfn ++ [0#8]) :=
      ExecveStackLayout.execfn_ptsTo
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗ _)) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hExecfn) ?_
    have h93 := init_libc_stage_from93 hpl (cfg := cfg) (rbP := rb20)
      (strAddr := execveExecfnAddr inputs) (slice := slice) (cs := inputs.execfn)
      hext hStrNe.2.2.2.2 (hr20 .rsi) h20df hFchk hPchk
      hc93 hc9a hca1 hca4 hca7 hcab hcc5 hcc9 hccd hccf hcd1 hcd3 hcd5 hcd8
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame (u64Arr auxBase aux) h93)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.sepConj_mono_right _
        (X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
          (X86.sepExists_mono fun rbQ => by
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
              (X86.sepConj_mono ?_ (by sep_perm))
            exact X86.pure_elim fun h => X86.pure_intro
              ⟨h.1.trans ((hr20 .rsp).trans ((hr17 .rsp).trans h16sp)), h.2.1,
               h.2.2.1.trans ((hr20 .rbx).trans (hr17 .rbx)),
               h.2.2.2.1.trans ((hr20 .rbp).trans (hr17 .rbp)),
               h.2.2.2.2.1.trans ((hr20 .r12).trans (hr17 .r12)),
               h.2.2.2.2.2.1.trans ((hr20 .r13).trans (hr17 .r13)),
               h.2.2.2.2.2.2.1.trans ((hr20 .r14).trans (hr17 .r14)),
               h.2.2.2.2.2.2.2.1.trans ((hr20 .r15).trans (hr17 .r15)),
               h.2.2.2.2.2.2.2.2.trans ((hr20 .r9).trans (hr17 .r9))⟩)))

/-- Parameterized `__init_libc` (`init_libcAtom`) theorem taking any `__init_tls` contract
    with `stackNeed := 64` (used for both no-`PT_TLS` and static `PT_TLS` binaries). -/
theorem init_libc_fnSpecAt_gen
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (hpl : MuslRustX86TlsPlacement pl)
    {tlsCtx tlsExtraPre tlsOut : X86.SepProp}
    (sp : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldFs : BitVec 64)
    (hInitTls : ∀ auxBase sysinfoVal : BitVec 64,
      FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr init_tlsAtomId) tlsCtx
        { cc := sysv6Cc
          stackNeed := 64
          spec :=
            { cc := ccSysv6
              pre := fun args =>
                match args with
                | .int .w64 auxPtr :: _ =>
                  ⌜auxPtr = auxBase⌝ ∗
                  X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
                  X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                  X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
                  X86.ptsTo phdrAddr .discarded phdrBytes ∗
                  RWDataAtomInit default_stacksizeAtom pl ∗
                  BssDataAtomInit main_tlsAtom pl ∗
                  BssDataAtomInit builtin_tlsAtom pl ∗
                  X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
                  X86.ptsTo (pl.symAddr "__libc" + 0x10#64) .full (List.replicate 0x20 0#8) ∗
                  X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
                  X86.fsBaseOwn oldFs ∗
                  tlsExtraPre
                | _ => ⌜False⌝
              post := fun _ _ =>
                X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
                X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
                tlsOut } }) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc")
      (initLibcCoreCodeBundle pl ∗ tlsCtx)
      (initLibcGenFnSpec pl sp inputs phdrAddr phnum entryAddr phdrBytes oldFs tlsExtraPre tlsOut) := by
  rw [hpl.init_libc_addr]
  intro rb retAddr cap halign hdf hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr init_libcAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x158#64
  let auxBase := rsp1 + 0x20#64
  let envp := execveEnvpPtr sp inputs
  let auxvPtr := execveAuxvPtr sp inputs
  dsimp only [initLibcGenFnSpec, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [readCallConvArgs_sysv6]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = envp ∧ rb.readReg64 .rsi = execveArgv0 inputs⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hrsi⟩ => ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ ExecveStackLayout.valid_and_sp) ?_
  refine X86.reaches_pure_elim fun ⟨hv, _, _⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  -- Split `MuslRustX86CrtGlobalsInit pl`
  dsimp only [initLibcCoreCodeBundle, MuslRustX86CrtGlobalsInit]
  have hLibcSplit : BssDataAtomInit libcAtom pl ⊢
      (X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
       X86.ptsTo (pl.symAddr "__libc" + 1#64) .full [0#8] ∗
       X86.ptsTo (pl.symAddr "__libc" + 2#64) .full [0#8, 0#8] ∗
       X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .full 0#64 ∗
       X86.ptsTo (pl.symAddr "__libc" + 0x10#64) .full (List.replicate 0x20 0#8) ∗
       X86.ptsToU64 (pl.symAddr "__libc" + 0x30#64) .full 0#64) := by
    rw [hpl.libc_addr]; exact X86.Entails.trans bssDataAtomInit_ptsTo (libc_bss_split _)
  have hSysInit : BssDataAtomInit sysinfoAtom pl ⊢ X86.ptsToU64 (pl.symAddr "__sysinfo") .full 0#64 := by
    rw [hpl.sysinfo_addr]; exact bss8_to_u64 rfl
  have hHwInit : BssDataAtomInit hwcapAtom pl ⊢ X86.ptsToU64 (pl.symAddr "__hwcap") .full 0#64 := by
    rw [hpl.hwcap_addr]; exact bss8_to_u64 rfl
  have hEnvInit : BssDataAtomInit environAtom pl ⊢ X86.ptsToU64 (pl.symAddr "__environ") .full 0#64 := by
    rw [hpl.environ_addr]; exact bss8_to_u64 rfl
  have hPnInit : BssDataAtomInit prognameAtom pl ⊢ X86.ptsToU64 (pl.symAddr "__progname") .full 0#64 := by
    rw [hpl.progname_addr]; exact bss8_to_u64 rfl
  have hPnfInit : BssDataAtomInit progname_fullAtom pl ⊢ X86.ptsToU64 (pl.symAddr "__progname_full") .full 0#64 := by
    rw [hpl.progname_full_addr]; exact bss8_to_u64 rfl
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (BssDataAtomInit libcAtom pl ∗ BssDataAtomInit sysinfoAtom pl ∗ BssDataAtomInit hwcapAtom pl ∗
           BssDataAtomInit environAtom pl ∗ BssDataAtomInit prognameAtom pl ∗
           BssDataAtomInit progname_fullAtom pl ∗ _)) ?_
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono hLibcSplit (X86.sepConj_mono hSysInit (X86.sepConj_mono hHwInit
      (X86.sepConj_mono hEnvInit (X86.sepConj_mono hPnInit (X86.sepConj_mono_left _ hPnfInit)))))) ?_
  -- Open `CodeAtomLoaded init_libcAtom pl`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded init_libcAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 413 := hb.1.trans init_libcAtom_len
  have mkNoReloc : ∀ (off len : Nat) (sub : List (BitVec 8)),
      sliceHasNoReloc init_libcAtom.relocs off len = true →
      off + len ≤ 413 →
      (init_libcAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub =>
      codeAt_atom_noReloc_eq hreal (off := off) (len := len) (sub := sub) hnr (init_libcAtom_len.symm ▸ hle) hsub
  have mkSub : ∀ (off len : Nat), off + len ≤ 413 →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) ((slice.drop off).take len) :=
    fun off len hle => codeAt_atom_subslice hreal (off := off) (len := len) (init_libcAtom_len.symm ▸ hle)
  have mkWord4 : ∀ (off : Nat), off + 4 ≤ 413 →
      ∃ b0 b1 b2 b3, (slice.drop off).take 4 = [b0, b1, b2, b3] ∧
        X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = X86.Obj.word32OfBytesLE slice off :=
    fun off hle => slice_word32_take4 (slice := slice) (off := off) (hlen.symm ▸ hle)
  have hrealBytes : codeAtomRealizesBytes pl base 0 init_libcAtom.bytes slice
      (sortRelocsByOffset init_libcAtom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  have hnotTls : ∀ r : RelocSite, notTlsPaired init_libcAtom.relocs r := fun _ r1 hr1 => by
    rw [init_libcAtom_relocs] at hr1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  -- GOT relocations (`__environ`, `__progname_full`, `__progname`)
  have hGotEnv : ∃ a0 a1 a2 s0 s1 s2 s3 s4 s5 s6,
      (init_libcAtom.bytes.drop 0x1c).take 3 = [a0, a1, a2] ∧
      (slice.drop 0x1c).take 7 = [s0, s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow7 .gotpcrel (base + 0x1f#64) (pl.codeTargetBase (.sym "__environ" false))
        (pl.gotSlot (.sym "__environ" false)) (-4) a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 = true := by
    have h := codeAtomRealizesBytes_got7 hrealBytes
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (r := { offset := 0x1f, kind := .gotpcrel, target := .sym "__environ" false, addend := -4 })
      (by rw [init_libcAtom_relocs]; decide) rfl
    exact h
  have hGotPnf : ∃ a0 a1 a2 s0 s1 s2 s3 s4 s5 s6,
      (init_libcAtom.bytes.drop 0x93).take 3 = [a0, a1, a2] ∧
      (slice.drop 0x93).take 7 = [s0, s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow7 .gotpcrel (base + 0x96#64) (pl.codeTargetBase (.sym "__progname_full" false))
        (pl.gotSlot (.sym "__progname_full" false)) (-4) a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 = true := by
    have h := codeAtomRealizesBytes_got7 hrealBytes
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (r := { offset := 0x96, kind := .gotpcrel, target := .sym "__progname_full" false, addend := -4 })
      (by rw [init_libcAtom_relocs]; decide) rfl
    exact h
  have hGotPn : ∃ a0 a1 a2 s0 s1 s2 s3 s4 s5 s6,
      (init_libcAtom.bytes.drop 0x9a).take 3 = [a0, a1, a2] ∧
      (slice.drop 0x9a).take 7 = [s0, s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow7 .gotpcrel (base + 0x9d#64) (pl.codeTargetBase (.sym "__progname" false))
        (pl.gotSlot (.sym "__progname" false)) (-4) a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 = true := by
    have h := codeAtomRealizesBytes_got7 hrealBytes
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (by rw [init_libcAtom_relocs]; decide)
      (r := { offset := 0x9d, kind := .gotpcrel, target := .sym "__progname" false, addend := -4 })
      (by rw [init_libcAtom_relocs]; decide) rfl
    exact h
  obtain ⟨ea0, ea1, ea2, es0, es1, es2, es3, es4, es5, es6, hEa, hEs, hEchk⟩ := hGotEnv
  obtain ⟨fa0, fa1, fa2, fs0, fs1, fs2, fs3, fs4, fs5, fs6, hFa, hFs, hFchk⟩ := hGotPnf
  obtain ⟨pa0, pa1, pa2, ps0, ps1, ps2, ps3, ps4, ps5, ps6, hPa, hPs, hPchk⟩ := hGotPn
  have hEaEq : [ea0, ea1, ea2] = [0x48#8, 0x8b#8, 0x05#8] := hEa.symm.trans rfl
  have hFaEq : [fa0, fa1, fa2] = [0x48#8, 0x8b#8, 0x05#8] := hFa.symm.trans rfl
  have hPaEq : [pa0, pa1, pa2] = [0x48#8, 0x8b#8, 0x15#8] := hPa.symm.trans rfl
  cases hEaEq; cases hFaEq; cases hPaEq
  -- PC32 / PLT32 relocations
  have hTgtLibc8 : (base + 0x40#64) + (X86.Obj.word32OfBytesLE slice 0x3c).signExtend 64 =
      pl.symAddr "__libc" + 8#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x3c, kind := .pc32, target := .sym "__libc" false, addend := 4 })
      (by rw [init_libcAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x40
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtHwcap : (base + 0x6e#64) + (X86.Obj.word32OfBytesLE slice 0x6a).signExtend 64 =
      pl.symAddr "__hwcap" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x6a, kind := .pc32, target := .sym "__hwcap" false, addend := -4 })
      (by rw [init_libcAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) hpl.hwcap_def 0x6e
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtSysinfo : (base + 0x82#64) + (X86.Obj.word32OfBytesLE slice 0x7e).signExtend 64 =
      pl.symAddr "__sysinfo" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x7e, kind := .pc32, target := .sym "__sysinfo" false, addend := -4 })
      (by rw [init_libcAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) hpl.sysinfo_def 0x82
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtLibc30 : (base + 0x8e#64) + (X86.Obj.word32OfBytesLE slice 0x8a).signExtend 64 =
      pl.symAddr "__libc" + 0x30#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x8a, kind := .pc32, target := .sym "__libc" false, addend := 44 })
      (by rw [init_libcAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x8e
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtStr0 : (base + 0xbc#64) + (X86.Obj.word32OfBytesLE slice 0xb8).signExtend 64 =
      pl.atomAddr init_libc_str1_1_off0AtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xb8, kind := .pc32, target := .atom init_libc_str1_1_off0AtomId 0, addend := -4 })
      (by rw [init_libcAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) rfl 0xbc
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtTls : (base + 0xe2#64) + (X86.Obj.word32OfBytesLE slice 0xde).signExtend 64 =
      pl.atomAddr init_tlsAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xde, kind := .plt32, target := .sym "__init_tls" false, addend := -4 })
      (by rw [init_libcAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inr rfl) (hnotTls _) hpl.init_tls_def 0xe2
    refine h.trans ?_; simp [LinkPlacement.targetBase, hpl.init_tls_addr]
  have hTgtSsp : (base + 0xef#64) + (X86.Obj.word32OfBytesLE slice 0xeb).signExtend 64 =
      pl.atomAddr init_sspAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xeb, kind := .plt32, target := .sym "__init_ssp" true, addend := -4 })
      (by rw [init_libcAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inr rfl) (hnotTls _) hpl.init_ssp_def 0xef
    refine h.trans ?_; simp [LinkPlacement.targetBase, hpl.init_ssp_addr]
  -- Extract 4-byte displacement slices
  obtain ⟨l80, l81, l82, l83, hL8Bs, hL8W⟩ := mkWord4 0x3c (by decide)
  obtain ⟨hw0, hw1, hw2, hw3, hHwBs, hHwW⟩ := mkWord4 0x6a (by decide)
  obtain ⟨sy0, sy1, sy2, sy3, hSyBs, hSyW⟩ := mkWord4 0x7e (by decide)
  obtain ⟨l30, l31, l32, l33, hL3Bs, hL3W⟩ := mkWord4 0x8a (by decide)
  obtain ⟨lc0, lc1, lc2, lc3, hLcBs, hLcW⟩ := mkWord4 0xb8 (by decide)
  obtain ⟨t0, t1, t2, t3, hTBs, hTW⟩ := mkWord4 0xde (by decide)
  obtain ⟨s0, s1, s2, s3, hSBs, hSW⟩ := mkWord4 0xeb (by decide)
  -- Code slices
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x81#8, 0xec#8, 0x58#8, 0x01#8, 0x00#8, 0x00#8] := by
    have h := mkNoReloc 0x0 7 _ rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7#64) [0x49#8, 0x89#8, 0xf8#8] :=
    mkNoReloc 0x7 3 _ rfl (by decide) rfl
  have hca : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa#64) [0x31#8, 0xc0#8] :=
    mkNoReloc 0xa 2 _ rfl (by decide) rfl
  have hcc : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc#64) [0xb9#8, 0x26#8, 0x00#8, 0x00#8, 0x00#8] :=
    mkNoReloc 0xc 5 _ rfl (by decide) rfl
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11#64) [0x4c#8, 0x8d#8, 0x4c#8, 0x24#8, 0x20#8] :=
    mkNoReloc 0x11 5 _ rfl (by decide) rfl
  have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x16#64) [0x4c#8, 0x89#8, 0xcf#8] :=
    mkNoReloc 0x16 3 _ rfl (by decide) rfl
  have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x19#64) [0xf3#8, 0x48#8, 0xab#8] :=
    mkNoReloc 0x19 3 _ rfl (by decide) rfl
  have hc1c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1c#64) [es0, es1, es2, es3, es4, es5, es6] := by
    have h := mkSub 0x1c 7 (by decide)
    rw [hEs] at h; exact h
  have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x23#64) [0x4c#8, 0x89#8, 0x00#8] :=
    mkNoReloc 0x23 3 _ rfl (by decide) rfl
  have hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x26#64) [0x31#8, 0xc0#8] :=
    mkNoReloc 0x26 2 _ rfl (by decide) rfl
  have hc35 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x35#64) [0x49#8, 0x8d#8, 0x04#8, 0xc0#8] :=
    mkNoReloc 0x35 4 _ rfl (by decide) rfl
  have hc39 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x39#64) [0x48#8, 0x89#8, 0x05#8, l80, l81, l82, l83] := by
    have h := mkSub 0x39 7 (by decide)
    have hsp := list_take_split slice 0x39 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x39) (len := 3) rfl
    rw [show (init_libcAtom.bytes.drop 0x39).take 3 = [0x48#8, 0x89#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hL8Bs] at h; exact h
  have hc40 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x40#64) [0xeb#8, 0x04#8] :=
    mkNoReloc 0x40 2 _ rfl (by decide) rfl
  have hc5f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x5f#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8] :=
    mkNoReloc 0x5f 8 _ rfl (by decide) rfl
  have hc67 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x67#64) [0x48#8, 0x89#8, 0x05#8, hw0, hw1, hw2, hw3] := by
    have h := mkSub 0x67 7 (by decide)
    have hsp := list_take_split slice 0x67 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x67) (len := 3) rfl
    rw [show (init_libcAtom.bytes.drop 0x67).take 3 = [0x48#8, 0x89#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hHwBs] at h; exact h
  have hc6e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x6e#64) [0x48#8, 0x8b#8, 0x84#8, 0x24#8, 0x20#8, 0x01#8, 0x00#8, 0x00#8] :=
    mkNoReloc 0x6e 8 _ rfl (by decide) rfl
  have hc76 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x76#64) [0x48#8, 0x85#8, 0xc0#8] :=
    mkNoReloc 0x76 3 _ rfl (by decide) rfl
  have hc79 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x79#64) [0x74#8, 0x07#8] :=
    mkNoReloc 0x79 2 _ rfl (by decide) rfl
  have hc7b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7b#64) [0x48#8, 0x89#8, 0x05#8, sy0, sy1, sy2, sy3] := by
    have h := mkSub 0x7b 7 (by decide)
    have hsp := list_take_split slice 0x7b 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x7b) (len := 3) rfl
    rw [show (init_libcAtom.bytes.drop 0x7b).take 3 = [0x48#8, 0x89#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hSyBs] at h; exact h
  have hc82 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x82#64) [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x50#8] :=
    mkNoReloc 0x82 5 _ rfl (by decide) rfl
  have hc87 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x87#64) [0x48#8, 0x89#8, 0x05#8, l30, l31, l32, l33] := by
    have h := mkSub 0x87 7 (by decide)
    have hsp := list_take_split slice 0x87 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x87) (len := 3) rfl
    rw [show (init_libcAtom.bytes.drop 0x87).take 3 = [0x48#8, 0x89#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hL3Bs] at h; exact h
  have hc8e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x8e#64) [0x48#8, 0x85#8, 0xf6#8] :=
    mkNoReloc 0x8e 3 _ rfl (by decide) rfl
  have hc91 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x91#64) [0x74#8, 0x1a#8] :=
    mkNoReloc 0x91 2 _ rfl (by decide) rfl
  have hc93 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x93#64) [fs0, fs1, fs2, fs3, fs4, fs5, fs6] := by
    have h := mkSub 0x93 7 (by decide)
    rw [hFs] at h; exact h
  have hc9a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x9a#64) [ps0, ps1, ps2, ps3, ps4, ps5, ps6] := by
    have h := mkSub 0x9a 7 (by decide)
    rw [hPs] at h; exact h
  have hca1 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa1#64) [0x48#8, 0x89#8, 0x30#8] :=
    mkNoReloc 0xa1 3 _ rfl (by decide) rfl
  have hca4 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa4#64) [0x48#8, 0x89#8, 0x32#8] :=
    mkNoReloc 0xa4 3 _ rfl (by decide) rfl
  have hca7 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa7#64) [0x48#8, 0x83#8, 0xc6#8, 0x01#8] :=
    mkNoReloc 0xa7 4 _ rfl (by decide) rfl
  have hcab : X86.codeAt base slice ⊢ X86.codeAt (base + 0xab#64) [0xeb#8, 0x1c#8] :=
    mkNoReloc 0xab 2 _ rfl (by decide) rfl
  have hcad : X86.codeAt base slice ⊢ X86.codeAt (base + 0xad#64) [0x48#8, 0x8b#8, 0xb4#8, 0x24#8, 0x18#8, 0x01#8, 0x00#8, 0x00#8] :=
    mkNoReloc 0xad 8 _ rfl (by decide) rfl
  have hcb5 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xb5#64) [0x48#8, 0x8d#8, 0x05#8, lc0, lc1, lc2, lc3] := by
    have h := mkSub 0xb5 7 (by decide)
    have hsp := list_take_split slice 0xb5 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xb5) (len := 3) rfl
    rw [show (init_libcAtom.bytes.drop 0xb5).take 3 = [0x48#8, 0x8d#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hLcBs] at h; exact h
  have hcbc : X86.codeAt base slice ⊢ X86.codeAt (base + 0xbc#64) [0x48#8, 0x85#8, 0xf6#8] :=
    mkNoReloc 0xbc 3 _ rfl (by decide) rfl
  have hcbf : X86.codeAt base slice ⊢ X86.codeAt (base + 0xbf#64) [0x48#8, 0x0f#8, 0x44#8, 0xf0#8] :=
    mkNoReloc 0xbf 4 _ rfl (by decide) rfl
  have hcc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc3#64) [0xeb#8, 0xce#8] :=
    mkNoReloc 0xc3 2 _ rfl (by decide) rfl
  -- Split 344 bytes of stack frame: `[rsp1..rsp1+32)` + `[auxBase..auxBase+304)` + `[rsp1+0x150..rsp)`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (by rw [X86.stackBytes_split_eq (frame := 344) (by omega) h264]; exact X86.Entails.rfl)) ?_
  have hFrameSplit : X86.ptsToUninit rsp1 344 =
      (X86.ptsToUninit rsp1 32 ∗ X86.ptsToUninit auxBase 304 ∗ X86.ptsToUninit (rsp1 + 0x150#64) 8) := by
    have h1 := X86.ptsToUninit_add (addr := rsp1) (n := 336) (m := 8) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp1) (n := 32) (m := 304) (by decide)
    have h32 : (32#64 : BitVec 64) = 0x20#64 := rfl
    have h336 : (336#64 : BitVec 64) = 0x150#64 := rfl
    dsimp only [auxBase]; rw [← h32, ← h336, h1, h2, X86.sepConj_assoc]
  have hRsp1Eq : rsp - BitVec.ofNat 64 344 = rsp1 := rfl
  rw [hRsp1Eq, hFrameSplit]
  -- Convert `ptsToUninit auxBase 304` to `ptsTo auxBase .full oldAuxBs` for `rep stosq`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToUninit auxBase 304 ∗ _)) ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo auxBase 304 fun oldAuxBs hOldAuxLen => ?_
  -- Stage 1 (`0x00..0x46`): prologue, `rep stosq`, `__environ`, `envp` loop, `__libc.auxv`
  have hStage1 := init_libc_stage_prologue_envp (cfg := cfg) hpl (sp := sp) (phdrAddr := phdrAddr)
    (entryAddr := entryAddr) (inputs := inputs) (phnum := phnum) (rb := rb) (slice := slice)
    (oldAuxBs := oldAuxBs) hext hv hdf hrdi hOldAuxLen hEchk (by rw [hL8W]; exact hTgtLibc8)
    hc0 hc7 hca hcc hc11 hc16 hc19 hc1c hc23 hc26
    (mkNoReloc 0x28 4 _ rfl (by decide) rfl)
    (mkNoReloc 0x2c 4 _ rfl (by decide) rfl)
    (mkNoReloc 0x30 3 _ rfl (by decide) rfl)
    (mkNoReloc 0x33 2 _ rfl (by decide) rfl)
    hc35 hc39 hc40
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hStage1)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb11 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨h11sp, h11df, h11bx, h11bp, h11r12, h11r13, h11r14, h11r15, h11si, h11r9, h11ax⟩ => ?_
  -- Stage 2 (`0x46..0x8e`): `auxv` loop, `__hwcap`, optional `__sysinfo`, `__libc.page_size`
  have hStage2 := init_libc_stage_auxv_globals (cfg := cfg) (pl := pl) (sp := sp) (phdrAddr := phdrAddr)
    (entryAddr := entryAddr) (rsp1 := rsp1) (inputs := inputs) (phnum := phnum) (rb11 := rb11) (slice := slice)
    hext hv h11sp h11df h11ax
    (by rw [hHwW]; exact hTgtHwcap) (by rw [hSyW]; exact hTgtSysinfo) (by rw [hL3W]; exact hTgtLibc30)
    (mkNoReloc 0x42 4 _ rfl (by decide) rfl)
    (mkNoReloc 0x46 3 _ rfl (by decide) rfl)
    (mkNoReloc 0x49 3 _ rfl (by decide) rfl)
    (mkNoReloc 0x4c 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x4e 4 _ rfl (by decide) rfl)
    (mkNoReloc 0x52 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x54 4 _ rfl (by decide) rfl)
    (mkNoReloc 0x58 5 _ rfl (by decide) rfl)
    (mkNoReloc 0x5d 2 _ rfl (by decide) rfl)
    hc5f hc67 hc6e hc76 hc79 hc7b hc82 hc87
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hStage2)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb16 => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun aux => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun sysVal => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨h16sp, h16df, h16bx, h16bp, h16r12, h16r13, h16r14, h16r15, h16si, h16r9,
      hauxLen, haux3q, haux4q, haux5q, hauxUidq, hauxGidq, hauxSecq, haux31q⟩ => ?_
  have haux3 : aux[3]'(by omega) = phdrAddr :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), haux3q])
  have haux4 : aux[4]'(by omega) = 56#64 :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), haux4q])
  have haux5 : aux[5]'(by omega) = BitVec.ofNat 64 phnum :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), haux5q])
  have hauxUid : aux[11]'(by omega) = aux[12]'(by omega) :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), ← List.getElem?_eq_getElem (by omega), hauxUidq])
  have hauxGid : aux[13]'(by omega) = aux[14]'(by omega) :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), ← List.getElem?_eq_getElem (by omega), hauxGidq])
  have hauxSec : aux[23]'(by omega) = 0#64 :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hauxSecq])
  have haux31 : aux[31]'(by omega) = execveExecfnAddr inputs :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), haux31q])
  -- Freeze `LibcPostInitCtx` and `__libc.threaded = 0` (`__libc + 1`) now via `bupd_left`!
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.symAddr "__libc" + 2#64) .full [0#8, 0#8] ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .full auxvPtr ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x30#64) .full 0x1000#64 ∗
            X86.ptsTo (pl.symAddr "__libc" + 1#64) .full [0#8]) ∗ _)) ?_
  have hFreezeLibc :
      (X86.ptsTo (pl.symAddr "__libc" + 2#64) .full [0#8, 0#8] ∗
       X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .full auxvPtr ∗
       X86.ptsToU64 (pl.symAddr "__libc" + 0x30#64) .full 0x1000#64 ∗
       X86.ptsTo (pl.symAddr "__libc" + 1#64) .full [0#8]) ⊢
      |==> (LibcPostInitCtx (pl.symAddr "__libc") auxvPtr 0#8 ∗
            X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8]) := by
    unfold LibcPostInitCtx X86.ptsToU64
    refine X86.Entails.trans
      (X86.sepConj_mono (X86.ptsTo_persist _ _ _)
        (X86.sepConj_mono (X86.ptsTo_persist _ _ _)
          (X86.sepConj_mono (X86.ptsTo_persist _ _ _) (X86.ptsTo_persist _ _ _)))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
    exact X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono (by sep_perm))
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ hFreezeLibc) (X86.bupd_frame_r _ _)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
  refine X86.Reaches.mono_post (fun pc' =>
      X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
        (X86.sepConj_mono_right _
          (X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
            (X86.sepExists_mono fun _ => by sep_perm))))
    (X86.Reaches.frame (X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8])
      (post := fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          tlsOut ∗ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr 0#8) ?_)
  -- Stage 3+4 (`0x8e..0xda`): `argv[0]` / `AT_EXECFN` dispatch + `__progname` scan
  have hStage34 := init_libc_stage_progname (cfg := cfg) hpl (sp := sp) (phdrAddr := phdrAddr)
    (entryAddr := entryAddr) (rsp1 := rsp1) (inputs := inputs) (phnum := phnum)
    (rb16 := rb16) (slice := slice) (aux := aux)
    hext hv (h16si.trans (h11si.trans hrsi)) h16sp h16df hauxLen haux31
    hFchk hPchk (by rw [hLcW]; exact hTgtStr0)
    hc8e hc91 hc93 hc9a hca1 hca4 hca7 hcab hcad hcb5 hcbc hcbf hcc3
    (mkNoReloc 0xc5 4 _ rfl (by decide) rfl)
    (mkNoReloc 0xc9 4 _ rfl (by decide) rfl)
    (mkNoReloc 0xcd 2 _ rfl (by decide) rfl)
    (mkNoReloc 0xcf 2 _ rfl (by decide) rfl)
    (mkNoReloc 0xd1 2 _ rfl (by decide) rfl)
    (mkNoReloc 0xd3 2 _ rfl (by decide) rfl)
    (mkNoReloc 0xd5 3 _ rfl (by decide) rfl)
    (mkNoReloc 0xd8 2 _ rfl (by decide) rfl)
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hStage34)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rbQ => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hQsp, hQdf, hQbx, hQbp, hQr12, hQr13, hQr14, hQr15, hQr9⟩ => ?_
  -- Stage 5 (`0xda..0x19c`): `__init_tls`, `__init_ssp`, security checks, `ret`
  have hAfter := init_libc_after_progname (onExit := onExit) (oom := oom) (onFault := onFault)
    hpl (tlsCtx := tlsCtx) (tlsExtraPre := tlsExtraPre) (tlsOut := tlsOut)
    (sp := sp) (phdrAddr := phdrAddr) (retAddr := retAddr)
    (oldFs := oldFs) (sysinfoVal := sysVal) (inputs := inputs) (phnum := phnum) (cap := cap)
    (slice := slice) (phdrBytes := phdrBytes) (aux := aux) (rb0 := rb) (rb := rbQ)
    halign hdf hcap hcapRsp h264 (hInitTls auxBase sysVal)
    hauxLen haux3 haux4 haux5 hauxUid hauxGid hauxSec
    hQsp hQdf (hQbx.trans (h16bx.trans h11bx)) (hQbp.trans (h16bp.trans h11bp))
    (hQr12.trans (h16r12.trans h11r12)) (hQr13.trans (h16r13.trans h11r13))
    (hQr14.trans (h16r14.trans h11r14)) (hQr15.trans (h16r15.trans h11r15))
    (hQr9.trans (h16r9.trans h11r9))
    (by rw [hTW]; exact hTgtTls) (by rw [hSW]; exact hTgtSsp)
    (mkNoReloc 0xda 3 _ rfl (by decide) rfl)
    (by
      have h := mkSub 0xdd 5 (by decide)
      have hsp := list_take_split slice 0xdd 1 4
      have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xdd) (len := 1) rfl
      rw [show (init_libcAtom.bytes.drop 0xdd).take 1 = [0xe8#8] from rfl] at hp
      rw [hsp, hp, hTBs] at h; exact h)
    (mkNoReloc 0xe2 8 _ rfl (by decide) rfl)
    (by
      have h := mkSub 0xea 5 (by decide)
      have hsp := list_take_split slice 0xea 1 4
      have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xea) (len := 1) rfl
      rw [show (init_libcAtom.bytes.drop 0xea).take 1 = [0xe8#8] from rfl] at hp
      rw [hsp, hp, hSBs] at h; exact h)
    (mkNoReloc 0xef 8 _ rfl (by decide) rfl)
    (mkNoReloc 0xf7 5 _ rfl (by decide) rfl)
    (mkNoReloc 0xfc 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x150 8 _ rfl (by decide) rfl)
    (mkNoReloc 0x158 8 _ rfl (by decide) rfl)
    (mkNoReloc 0x160 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x162 9 _ rfl (by decide) rfl)
    (mkNoReloc 0x16b 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x16d 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x195 7 _ rfl (by decide) rfl)
    (mkNoReloc 0x19c 1 _ rfl (by decide) rfl)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ tlsCtx ∗ CodeAtomLoaded init_sspAtom pl ∗
            X86.regsOwn rbQ ∗ X86.retSlot rsp retAddr ∗
            X86.stackBytes rsp1 (cap - 344) ∗
            X86.ptsToUninit rsp1 32 ∗
            u64Arr auxBase aux ∗
            X86.ptsToUninit (rsp1 + 0x150#64) 8 ∗
            X86.ptsTo phdrAddr .discarded phdrBytes ∗
            RWDataAtomInit default_stacksizeAtom pl ∗
            BssDataAtomInit main_tlsAtom pl ∗
            BssDataAtomInit builtin_tlsAtom pl ∗
            X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
            X86.ptsTo (pl.symAddr "__libc" + 0x10#64) .full (List.replicate 0x20 0#8) ∗
            X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysVal ∗
            X86.fsBaseOwn oldFs ∗ tlsExtraPre ∗
            LibcPostInitCtx (pl.symAddr "__libc") auxvPtr 0#8) ∗ _)) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hAfter

/-- `__init_libc` (`init_libcAtom`) satisfies `initLibcFnSpec` on static Rust-sysroot musl binaries
    without `PT_TLS` or `PT_DYNAMIC`. -/
theorem init_libc_fnSpecAt
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (hpl : MuslRustX86TlsPlacement pl)
    (sp : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldFs : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc")
      (initLibcCodeBundle pl)
      (initLibcFnSpec pl sp inputs phdrAddr phnum entryAddr phdrBytes oldFs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [initLibcFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [readCallConvArgs_sysv6]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rb.readReg64 .rsi = execveArgv0 inputs ∧
            phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧
            phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
            (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                          X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hrsi, hphnum, hphLen, hph264, hnoTlsDyn⟩ => ?_
  have hGen := init_libc_fnSpecAt_gen (onExit := onExit) (oom := oom) (onFault := onFault) hpl
    (tlsCtx := initTlsCodeBundle pl) (tlsExtraPre := X86.emp)
    (tlsOut := X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl))
    sp inputs phdrAddr phnum entryAddr phdrBytes oldFs
    (fun auxBase sysinfoVal rbT retT capT hA hD hC => by
      have hT := init_tls_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault) hpl
        auxBase phdrAddr phnum phdrBytes oldFs sysinfoVal rbT retT capT hA hD hC
      dsimp only [initTlsFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hT ⊢
      rw [readCallConvArgs_sysv6] at hT ⊢
      simp only [X86.emp_sepConj, X86.sepConj_emp] at hT ⊢
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rbT.readReg64 .rdi = auxBase⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hdi => ?_
      refine X86.Reaches.mono_pre ?_ hT
      have hP : rbT.readReg64 .rdi = auxBase ∧ phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧
          phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
          (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                        X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32) :=
        ⟨hdi, hphnum, hphLen, hph264, hnoTlsDyn⟩
      refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP)) (by sep_perm)))
    rb retAddr cap halign hdf hcap
  dsimp only [initLibcGenFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hGen
  rw [readCallConvArgs_sysv6] at hGen
  simp only [X86.emp_sepConj, X86.sepConj_emp] at hGen
  refine X86.Reaches.conseq ?_ (fun _ =>
    X86.sepConj_mono_right _ (X86.sepExists_mono fun _ =>
      X86.Entails.trans (by sep_perm : _ ⊢ (_ ∗ X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8]))
        (X86.sepConj_elim_left _ _))) hGen
  have hP0 : rb.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rb.readReg64 .rsi = execveArgv0 inputs :=
    ⟨hrdi, hrsi⟩
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP0)) ?_)
  unfold initLibcCodeBundle initLibcCoreCodeBundle; sep_perm

/-- Contract for `__init_libc(envp, argv0)` on a static binary without `PT_TLS` or `PT_DYNAMIC`,
    also preserving the frozen single-threaded byte `__libc.threaded = 0` (`__libc + 1`). -/
@[expose] def initLibcThreadedFnSpec (pl : LinkPlacement) (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldFs : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 480
  spec :=
    { cc := ccSysv6
      pre := (initLibcFnSpec pl sp inputs phdrAddr phnum entryAddr phdrBytes oldFs).spec.pre
      post := fun _ _ =>
        X86.fsBaseOwn (staticTp pl) ∗
        ErrnoOwn (staticTp pl) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] }

/-- `__init_libc` (`init_libcAtom`) on static binaries without `PT_TLS` or `PT_DYNAMIC`,
    preserving frozen `__libc.threaded = 0` (`__libc + 1`). -/
theorem init_libc_threaded_fnSpecAt
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (hpl : MuslRustX86TlsPlacement pl)
    (sp : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldFs : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc")
      (initLibcCodeBundle pl)
      (initLibcThreadedFnSpec pl sp inputs phdrAddr phnum entryAddr phdrBytes oldFs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [initLibcThreadedFnSpec, initLibcFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [readCallConvArgs_sysv6]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rb.readReg64 .rsi = execveArgv0 inputs ∧
            phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧
            phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
            (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                          X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hrsi, hphnum, hphLen, hph264, hnoTlsDyn⟩ => ?_
  have hGen := init_libc_fnSpecAt_gen (onExit := onExit) (oom := oom) (onFault := onFault) hpl
    (tlsCtx := initTlsCodeBundle pl) (tlsExtraPre := X86.emp)
    (tlsOut := X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl))
    sp inputs phdrAddr phnum entryAddr phdrBytes oldFs
    (fun auxBase sysinfoVal rbT retT capT hA hD hC => by
      have hT := init_tls_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault) hpl
        auxBase phdrAddr phnum phdrBytes oldFs sysinfoVal rbT retT capT hA hD hC
      dsimp only [initTlsFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hT ⊢
      rw [readCallConvArgs_sysv6] at hT ⊢
      simp only [X86.emp_sepConj, X86.sepConj_emp] at hT ⊢
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rbT.readReg64 .rdi = auxBase⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hdi => ?_
      refine X86.Reaches.mono_pre ?_ hT
      have hP : rbT.readReg64 .rdi = auxBase ∧ phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧
          phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
          (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                        X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32) :=
        ⟨hdi, hphnum, hphLen, hph264, hnoTlsDyn⟩
      refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP)) (by sep_perm)))
    rb retAddr cap halign hdf hcap
  dsimp only [initLibcGenFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hGen
  rw [readCallConvArgs_sysv6] at hGen
  simp only [X86.emp_sepConj, X86.sepConj_emp] at hGen
  refine X86.Reaches.conseq ?_ (fun _ =>
    X86.sepConj_mono_right _ (X86.sepExists_mono fun _ => by sep_perm)) hGen
  have hP0 : rb.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rb.readReg64 .rsi = execveArgv0 inputs :=
    ⟨hrdi, hrsi⟩
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP0)) ?_)
  unfold initLibcCodeBundle initLibcCoreCodeBundle; sep_perm

/-- Persistent code, `.rodata`, and GOT bundle for `__init_libc` on static binaries with `PT_TLS`. -/
@[expose] def initLibcWithTlsCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  initLibcCoreCodeBundle pl ∗ initTlsWithTlsCodeBundle pl

instance sepPersistent_initLibcWithTlsCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (initLibcWithTlsCodeBundle pl) := by
  unfold initLibcWithTlsCodeBundle; infer_instance

/-- Contract for `__init_libc(envp, argv0)` on a static binary carrying a single `PT_TLS` segment
    fitting in `builtin_tls`. -/
@[expose] def initLibcWithTlsFnSpec (pl : LinkPlacement) (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8))
    (tlsIdx : Nat) (tdataVaddr : BitVec 64) (tdataBytes : List (BitVec 8)) (memsz : Nat)
    (oldFs : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 480
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 envp :: .int .w64 pn :: _ =>
          ⌜envp = execveEnvpPtr sp inputs ∧ pn = execveArgv0 inputs ∧
           HasPtTls phdrBytes phnum phdrAddr tlsIdx tdataVaddr tdataBytes.length memsz ∧
           tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64⌝ ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗
          X86.ptsTo tdataVaddr .discarded tdataBytes ∗
          MuslRustX86CrtGlobalsInit pl ∗
          X86.fsBaseOwn oldFs
        | _ => ⌜False⌝
      post := fun _ _ =>
        let tp := staticTpWithTls pl memsz
        X86.fsBaseOwn tp ∗
        ErrnoOwn tp ∗
        X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
          (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] }

/-- `__init_libc` (`init_libcAtom`) on static Rust-sysroot musl binaries carrying a single `PT_TLS`
    segment fitting in `builtin_tls`. -/
theorem init_libc_fnSpecAt_with_tls
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (hpl : MuslRustX86PtTlsPlacement pl)
    (sp : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8))
    (tlsIdx : Nat) (tdataVaddr : BitVec 64) (tdataBytes : List (BitVec 8)) (memsz : Nat)
    (oldFs : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc")
      (initLibcWithTlsCodeBundle pl)
      (initLibcWithTlsFnSpec pl sp inputs phdrAddr phnum entryAddr phdrBytes tlsIdx tdataVaddr tdataBytes memsz oldFs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [initLibcWithTlsFnSpec, initLibcWithTlsCodeBundle, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [readCallConvArgs_sysv6]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rb.readReg64 .rsi = execveArgv0 inputs ∧
            HasPtTls phdrBytes phnum phdrAddr tlsIdx tdataVaddr tdataBytes.length memsz ∧
            tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hrsi, hpt, hsrcLim⟩ => ?_
  let tp := staticTpWithTls pl memsz
  have hGen := init_libc_fnSpecAt_gen (onExit := onExit) (oom := oom) (onFault := onFault)
    hpl.toMuslRustX86TlsPlacement
    (tlsCtx := initTlsWithTlsCodeBundle pl)
    (tlsExtraPre := X86.ptsTo tdataVaddr .discarded tdataBytes)
    (tlsOut := X86.fsBaseOwn tp ∗ ErrnoOwn tp ∗
      X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
        (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8))
    sp inputs phdrAddr phnum entryAddr phdrBytes oldFs
    (fun auxBase sysinfoVal rbT retT capT hA hD hC => by
      have hT := init_tls_with_tls_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault) hpl
        auxBase phdrAddr phnum phdrBytes tlsIdx tdataVaddr tdataBytes memsz oldFs sysinfoVal
        rbT retT capT hA hD hC
      dsimp only [initTlsWithTlsFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hT ⊢
      rw [readCallConvArgs_sysv6] at hT ⊢
      simp only [X86.emp_sepConj] at hT ⊢
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rbT.readReg64 .rdi = auxBase⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hdi => ?_
      refine X86.Reaches.mono_pre ?_ hT
      have hPt : rbT.readReg64 .rdi = auxBase ∧
          HasPtTls phdrBytes phnum phdrAddr tlsIdx tdataVaddr tdataBytes.length memsz ∧
          tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64 := ⟨hdi, hpt, hsrcLim⟩
      refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hPt)) (by sep_perm)))
    rb retAddr cap halign hdf hcap
  dsimp only [initLibcGenFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hGen
  rw [readCallConvArgs_sysv6] at hGen
  simp only [X86.emp_sepConj] at hGen
  refine X86.Reaches.conseq ?_ (fun _ =>
    X86.sepConj_mono_right _ (X86.sepExists_mono fun _ => by dsimp only [tp]; sep_perm)) hGen
  have hP0 : rb.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rb.readReg64 .rsi = execveArgv0 inputs :=
    ⟨hrdi, hrsi⟩
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP0)) (by sep_perm))

end VerifiedLibraries.MuslRustX86

end
