/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.TlsTp
import VerifiedLibraries.MuslRustX86.Proofs.TlsCopy
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.TlsHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl `__init_tls`
(`VerifiedLibraries.MuslRustX86.Proofs.TlsInitTls`)

Proves `init_tls_fnSpecAt` (`__init_tls` on static ELF binaries with no `PT_TLS` or `PT_DYNAMIC`
program header, allocating static TLS in `builtin_tls`, computing `staticTp pl`, and installing
`FS_BASE` + `ErrnoOwn (staticTp pl)` via `__copy_tls` and `__init_tp`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open VerifiedLibraries.MuslRustX86.TlsHelpers
open scoped X86.SepNotation


/-! ## 1. Specification & Split Helpers for `__init_tls` -/

/-- Contract for `__init_tls(aux)` on static binaries without `PT_TLS` or `PT_DYNAMIC`.
    Preserves `aux[3]`, `aux[4]`, `aux[5]` and installs `fsBaseOwn (staticTp pl)` and
    `ErrnoOwn (staticTp pl)`. -/
@[expose] def initTlsFnSpec (pl : LinkPlacement) (auxBase phdrAddr : BitVec 64) (phnum : Nat)
    (phdrBytes : List (BitVec 8)) (oldFs sysinfoVal : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 auxPtr :: _ =>
          ⌜auxPtr = auxBase ∧ phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧
           phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
           (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                         X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)⌝ ∗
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
          X86.fsBaseOwn oldFs
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.fsBaseOwn (staticTp pl) ∗
        ErrnoOwn (staticTp pl) }


private theorem readReg64_setRFlags_it (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

private theorem rflags_df_writeReg64_it (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem rflags_df_setRFlags_it (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags.df = rf.df := rfl

private theorem rflags_setRFlags_it (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem computeSub_df_it (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl

private theorem evalCond_ne_eq_not_e_it (rf : RFlags) :
    evalCond .ne rf = !evalCond .e rf := rfl

private theorem evalCond_e_computeSub_D32_eq_it (pType imm : BitVec 32) (df : Bool)
    (heq : pType = imm) :
    evalCond .e (computeSub .D32 (pType.zeroExtend 64) (imm.zeroExtend 64) false df).2 = true := by
  subst heq
  simp only [evalCond, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte,
    BitVec.sub_self, BitVec.zero_and, beq_self_eq_true]

private theorem evalCond_e_computeSub_D32_ne_it (pType imm : BitVec 32) (df : Bool)
    (hne : pType ≠ imm) :
    evalCond .e (computeSub .D32 (pType.zeroExtend 64) (imm.zeroExtend 64) false df).2 = false := by
  simp only [evalCond, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  apply beq_eq_false_iff_ne.mpr; intro h0
  apply hne
  have ht := congrArg (fun x => x.truncate 32) h0
  have h2 : ((((pType.zeroExtend 64 &&& 0xffffffff#64) - (imm.zeroExtend 64 &&& 0xffffffff#64)) &&& 0xffffffff#64).truncate 32) =
      pType - imm := by
    apply BitVec.eq_of_toNat_eq
    have hpLt := pType.isLt; have hcLt := imm.isLt
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h32 : (0xffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
    rw [h32, Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.and_two_pow_sub_one_eq_mod _ 32,
      Nat.and_two_pow_sub_one_eq_mod _ 32]
    omega
  rw [h2] at ht
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat ht
  have hpLt := pType.isLt; have hcLt := imm.isLt
  rw [BitVec.toNat_sub] at h1; change (2 ^ 32 - imm.toNat + pType.toNat) % 2 ^ 32 = 0 at h1; omega

private theorem reaches_abstract_regs_it {cfg : X86.RunCfg} {pc : BitVec 64}
    {C Frame : X86.SepProp} {Q : BitVec 64 → X86.SepProp} {PropRb : X86Regs → Prop}
    (rb : X86Regs) (hProp : PropRb rb)
    (h : ∀ rb' : X86Regs, PropRb rb' → X86.Reaches cfg pc (C ∗ X86.regsOwn rb' ∗ Frame) Q) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ Frame) Q :=
  h rb hProp

private theorem builtin_tls_split (base : BitVec 64) :
    X86.ptsTo base .full (List.replicate 336 0#8) ⊢
      (X86.ptsToU64 base .full 0#64 ∗
       X86.ptsToU64 (base + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x18#64 + 8#64) .full 0#64 ∗
       X86.ptsTo (base + 0x18#64 + 0x10#64) .full (List.replicate 0xb8 0#8)) := by
  have h1 := ptsTo_zero_split base (k := 8) (n := 336) (by decide) (by decide)
  have h2 := ptsTo_zero_split (base + 8#64) (k := 0x10) (n := 328) (by decide) (by decide)
  have h3 := ptsTo_zero_split (base + 0x18#64) (k := 8) (n := 312) (by decide) (by decide)
  have h4 := ptsTo_zero_split (base + 0x18#64 + 8#64) (k := 8) (n := 304) (by decide) (by decide)
  have h5 := ptsTo_zero_split (base + 0x18#64 + 0x10#64) (k := 0xb8) (n := 296) (by decide) (by decide)
  have ha2 : base + 8#64 + 0x10#64 = base + 0x18#64 := bv64_add_ofNat base 8 0x10
  have ha4 : base + 0x18#64 + 8#64 + 8#64 = base + 0x18#64 + 0x10#64 := bv64_add_ofNat (base + 0x18#64) 8 8
  rw [h1, h2, ha2, h3, h4, ha4, h5]
  rw [ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 base .full 0#64 ∗ X86.ptsToU64 (base + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (base + 0x18#64 + 8#64) .full 0#64 ∗
        X86.ptsTo (base + 0x18#64 + 0x10#64) .full (List.replicate 0xb8 0#8)) ∗ _))
    (X86.sepConj_elim_left _ _)

private theorem main_tls_split (base : BitVec 64) :
    X86.ptsTo base .full (List.replicate 48 0#8) ⊢
      (X86.ptsToU64 (base + 8#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x20#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x28#64) .full 0#64) := by
  have h1 := ptsTo_zero_split base (k := 8) (n := 48) (by decide) (by decide)
  have h2 := ptsTo_zero_split (base + 8#64) (k := 8) (n := 40) (by decide) (by decide)
  have h3 := ptsTo_zero_split (base + 0x10#64) (k := 8) (n := 32) (by decide) (by decide)
  have h4 := ptsTo_zero_split (base + 0x18#64) (k := 8) (n := 24) (by decide) (by decide)
  have h5 := ptsTo_zero_split (base + 0x20#64) (k := 8) (n := 16) (by decide) (by decide)
  have h6 := ptsTo_zero_split (base + 0x28#64) (k := 8) (n := 8) (by decide) (by decide)
  have ha2 : base + 8#64 + 8#64 = base + 0x10#64 := bv64_add_ofNat base 8 8
  have ha3 : base + 0x10#64 + 8#64 = base + 0x18#64 := bv64_add_ofNat base 0x10 8
  have ha4 : base + 0x18#64 + 8#64 = base + 0x20#64 := bv64_add_ofNat base 0x18 8
  have ha5 : base + 0x20#64 + 8#64 = base + 0x28#64 := bv64_add_ofNat base 0x20 8
  rw [h1, h2, ha2, h3, ha3, h4, ha4, h5, ha5, h6]
  rw [ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (base + 8#64) .full 0#64 ∗ X86.ptsToU64 (base + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (base + 0x20#64) .full 0#64 ∗ X86.ptsToU64 (base + 0x28#64) .full 0#64) ∗ _))
    (X86.sepConj_elim_left _ _)

private theorem libc_tls_fields_split (base : BitVec 64) :
    X86.ptsTo (base + 0x10#64) .full (List.replicate 0x20 0#8) ⊢
      (X86.ptsToU64 (base + 0x10#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x20#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x28#64) .full 0#64) := by
  have h1 := ptsTo_zero_split (base + 0x10#64) (k := 8) (n := 0x20) (by decide) (by decide)
  have h2 := ptsTo_zero_split (base + 0x18#64) (k := 8) (n := 0x18) (by decide) (by decide)
  have h3 := ptsTo_zero_split (base + 0x20#64) (k := 8) (n := 0x10) (by decide) (by decide)
  have ha1 : base + 0x10#64 + 8#64 = base + 0x18#64 := bv64_add_ofNat base 0x10 8
  have ha2 : base + 0x18#64 + 8#64 = base + 0x20#64 := bv64_add_ofNat base 0x18 8
  have ha3 : base + 0x20#64 + 8#64 = base + 0x28#64 := bv64_add_ofNat base 0x20 8
  rw [h1, ha1, h2, ha2, h3, ha3]
  rw [ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64]
  sep_perm


private theorem readReg64_setRFlags_tc (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

private theorem rflags_df_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem rflags_df_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags.df = rf.df := rfl

private theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl

private theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (computeAdd sz a b cin df).2.df = df := rfl

private theorem computeLogicFlags_df (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (computeLogicFlags sz v df).1.df = df := rfl


/-! ## 4. Program-Header Scan Loop & Proof of `init_tls_fnSpecAt` -/

private theorem phdr_loop_step_helper {cfg : RunCfg} {base phdrAddr auxBase dssAddr : BitVec 64}
    {slice phdrBytes : List (BitVec 8)} {phnum : Nat}
    {r9b0 r9b1 r9b2 r9b3 edb0 edb1 edb2 edb3 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (_hphnum : phnum < 2 ^ 64) (hphLen : phdrBytes.length = 56 * phnum)
    (hph264 : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hnoTlsDyn : ∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                               X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)
    (hTgtDssR : (base + BitVec.ofNat 64 0x6e) + (X86.Obj.word32OfBytesLE [r9b0, r9b1, r9b2, r9b3] 0).signExtend 64 = dssAddr)
    (hTgtDssW : (base + BitVec.ofNat 64 0x84) + (X86.Obj.word32OfBytesLE [edb0, edb1, edb2, edb3] 0).signExtend 64 = dssAddr)
    (hc1c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1c#64) [0x4c#8, 0x89#8, 0xd6#8])
    (hc1f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1f#64) [0x48#8, 0x2b#8, 0x70#8, 0x10#8])
    (hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x23#64) [0xeb#8, 0x08#8])
    (hc25 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x25#64) [0x83#8, 0xfa#8, 0x07#8])
    (hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x28#64) [0x75#8, 0x31#8])
    (hc2d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2d#64) [0x48#8, 0x83#8, 0xe9#8, 0x01#8])
    (hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x31#64) [0x48#8, 0x03#8, 0x47#8, 0x20#8])
    (hc35 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x35#64) [0x48#8, 0x85#8, 0xc9#8])
    (hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x38#64) [0x74#8, 0x4c#8])
    (hc3a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3a#64) [0x8b#8, 0x10#8])
    (hc3c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3c#64) [0x83#8, 0xfa#8, 0x06#8])
    (hc3f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3f#64) [0x74#8, 0xdb#8])
    (hc41 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x41#64) [0x83#8, 0xfa#8, 0x02#8])
    (hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x44#64) [0x75#8, 0xdf#8])
    (hc5b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x5b#64) [0x81#8, 0xfa#8, 0x51#8, 0xe5#8, 0x74#8, 0x64#8])
    (hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x61#64) [0x75#8, 0xca#8])
    (hc63 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x63#64) [0x48#8, 0x8b#8, 0x50#8, 0x28#8])
    (hc67 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x67#64) [0x44#8, 0x8b#8, 0x0d#8, r9b0, r9b1, r9b2, r9b3])
    (hc6e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x6e#64) [0x4c#8, 0x39#8, 0xca#8])
    (hc71 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x71#64) [0x76#8, 0xba#8])
    (hc73 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x73#64) [0x48#8, 0x81#8, 0xfa#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8])
    (hc7a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7a#64) [0x49#8, 0x0f#8, 0x47#8, 0xd3#8])
    (hc7e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7e#64) [0x89#8, 0x15#8, edb0, edb1, edb2, edb3])
    (hc84 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x84#64) [0xeb#8, 0xa7#8]) :
    ∀ (rem : Nat) (rb : X86Regs) (dss : BitVec 32),
      rem ≤ phnum →
      rb.readReg64 .rcx = BitVec.ofNat 64 rem →
      rb.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * (phnum - rem)) →
      rb.readReg64 .rdi = auxBase →
      rb.readReg64 .r8 = 0#64 →
      rb.readReg64 .r10 = phdrAddr →
      rb.readReg64 .r11 = 0x800000#64 →
      X86.Reaches cfg (base + 0x35#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗
          X86.ptsToU32 dssAddr .full dss)
        (fun pc' => ⌜pc' = base + 0x86#64⌝ ∗
          ∃ₛ rbOut : X86Regs, ∃ₛ dssOut : BitVec 32,
            ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
             rbOut.rflags.df = rb.rflags.df ∧
             rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
             rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
             rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
             rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
             rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
             rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
             rbOut.readReg64 .r8 = 0#64⌝ ∗
            X86.regsOwn rbOut ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
            X86.ptsToU32 dssAddr .full dssOut) := by
  intro rem
  induction rem with
  | zero =>
    intro rb dss _ hrcx _ _ hr8 _ _
    refine step_bind_exists_pure hc35 (step_test_reg64_self (cfg := cfg) (pc := base + 0x35#64)
      (bs := [0x48#8, 0x85#8, 0xc9#8]) (r := .rcx) (rb := rb)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb1 hag1 => ?_
    have hr1 : ∀ r, rb1.readReg64 r = rb.readReg64 r := fun r => agreeExcept_af_regs hag1 r
    have h1df : rb1.rflags.df = rb.rflags.df := by
      have h := agreeExcept_af_df hag1; simp only [X86Regs.setRFlags, computeLogicFlags] at h; exact h
    have hje : evalCond .e rb1.rflags = true := by
      have hzf := agreeExcept_af_zf hag1; dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, hrcx]; decide
    have hs38 : X86.Reaches cfg (base + 0x38#64)
        (X86.codeAt (base + 0x38#64) [0x74#8, 0x4c#8] ∗ X86.regsOwn rb1)
        (fun pc' => ⌜pc' = base + 0x86#64⌝ ∗ X86.regsOwn rb1) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x38#64) (disp := 0x4c#64)
        (bs := [0x74#8, 0x4c#8]) (cc := .e) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
      have hpc : base + 0x38#64 + 2#64 + 0x4c#64 = base + 0x86#64 := by
        rw [bv64_add_ofNat, bv64_add_ofNat]
      simpa [hje, hpc] using h
    rw [bv64_add_ofNat]
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame _ (step_with_code hc38 hs38))
    have hinv : rb1.readReg64 .rsp = rb.readReg64 .rsp ∧ rb1.rflags.df = rb.rflags.df ∧
        rb1.readReg64 .rbx = rb.readReg64 .rbx ∧ rb1.readReg64 .rbp = rb.readReg64 .rbp ∧
        rb1.readReg64 .r12 = rb.readReg64 .r12 ∧ rb1.readReg64 .r13 = rb.readReg64 .r13 ∧
        rb1.readReg64 .r14 = rb.readReg64 .r14 ∧ rb1.readReg64 .r15 = rb.readReg64 .r15 ∧
        rb1.readReg64 .r8 = 0#64 :=
      ⟨hr1 .rsp, h1df, hr1 .rbx, hr1 .rbp, hr1 .r12, hr1 .r13, hr1 .r14, hr1 .r15, (hr1 .r8).trans hr8⟩
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((⌜pc' = base + 0x86#64⌝ ∗
          (X86.regsOwn rb1 ∗ X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗ X86.ptsToU32 dssAddr .full dss)) ∗ _))
      (X86.Entails.trans (X86.sepConj_elim_left _ _)
        (X86.sepConj_mono_right _
          (X86.Entails.trans (X86.pure_sepConj_intro_left hinv X86.Entails.rfl)
            (X86.Entails.trans
              (X86.sepExists_intro (fun dssOut => ⌜_⌝ ∗ X86.regsOwn rb1 ∗
                X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗ X86.ptsToU32 dssAddr .full dssOut) dss)
              (X86.sepExists_intro (fun rbOut => ∃ₛ dssOut : BitVec 32,
                ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧ rbOut.rflags.df = rb.rflags.df ∧
                 rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧ rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
                 rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧ rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
                 rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧ rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
                 rbOut.readReg64 .r8 = 0#64⌝ ∗ X86.regsOwn rbOut ∗
                X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗ X86.ptsToU32 dssAddr .full dssOut) rb1)))))
  | succ k ih =>
    intro rb dss hle hrcx hrax hrdi hr8 hr10 hr11
    let idx := phnum - (k + 1)
    have hidxLt : idx < phnum := by omega
    have hph264' : phdrBytes.length ≤ 2 ^ 64 := by omega
    -- Tail helper at 0x2d: sub rcx, 1; add rax, [rdi + 0x20]; IH
    have hTail : ∀ (rbT : X86Regs) (dssT : BitVec 32),
        rbT.readReg64 .rcx = BitVec.ofNat 64 (k + 1) →
        rbT.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * idx) →
        rbT.readReg64 .rdi = auxBase →
        rbT.readReg64 .r8 = 0#64 →
        rbT.readReg64 .r10 = phdrAddr →
        rbT.readReg64 .r11 = 0x800000#64 →
        rbT.readReg64 .rsp = rb.readReg64 .rsp →
        rbT.rflags.df = rb.rflags.df →
        rbT.readReg64 .rbx = rb.readReg64 .rbx →
        rbT.readReg64 .rbp = rb.readReg64 .rbp →
        rbT.readReg64 .r12 = rb.readReg64 .r12 →
        rbT.readReg64 .r13 = rb.readReg64 .r13 →
        rbT.readReg64 .r14 = rb.readReg64 .r14 →
        rbT.readReg64 .r15 = rb.readReg64 .r15 →
        X86.Reaches cfg (base + 0x2d#64)
          (X86.codeAt base slice ∗ X86.regsOwn rbT ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
            X86.ptsTo phdrAddr .discarded phdrBytes ∗
            X86.ptsToU32 dssAddr .full dssT)
          (fun pc' => ⌜pc' = base + 0x86#64⌝ ∗
            ∃ₛ rbOut : X86Regs, ∃ₛ dssOut : BitVec 32,
              ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
               rbOut.rflags.df = rb.rflags.df ∧
               rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
               rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
               rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
               rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
               rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
               rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
               rbOut.readReg64 .r8 = 0#64⌝ ∗
              X86.regsOwn rbOut ∗
              X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
              X86.ptsToU32 dssAddr .full dssOut) := by
      intro rbT dssT hTrcx hTrax hTrdi hTr8 hTr10 hTr11 hTrsp hTdf hTrbx hTrbp hTr12 hTr13 hTr14 hTr15
      have hsubK : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]; omega
      let rbT1 := (rbT.writeReg64 .rcx (BitVec.ofNat 64 k)).setRFlags
        (computeSub .Q64 (rbT.readReg64 .rcx) 1#64 false rbT.rflags.df).2
      have hs2d : X86.Reaches cfg (base + 0x2d#64)
          (X86.codeAt (base + 0x2d#64) [0x48#8, 0x83#8, 0xe9#8, 0x01#8] ∗ X86.regsOwn rbT)
          (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗ X86.regsOwn rbT1) := by
        have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 0x2d#64) (imm := 1#64)
          (bs := [0x48#8, 0x83#8, 0xe9#8, 0x01#8]) (r := .rcx) (rb := rbT)
          (hext _) (by decide) (by decide) (by decide)
        rw [hTrcx, hsubK] at h; simpa [rbT1, hTrcx, bv64_add_ofNat] using h
      refine step_bind hc2d hs2d (by sep_perm) ?_
      have hNextA : phdrAddr + BitVec.ofNat 64 (56 * idx) + 56#64 =
          phdrAddr + BitVec.ofNat 64 (56 * (phnum - k)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h56a : 56 * idx < 2 ^ 64 := by omega
        have h56b : 56 * (phnum - k) < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h56a, Nat.mod_eq_of_lt h56b]; omega
      let rbT2 := (rbT1.writeReg64 .rax (phdrAddr + BitVec.ofNat 64 (56 * (phnum - k)))).setRFlags
        (computeAdd .Q64 (rbT1.readReg64 .rax) 56#64 false rbT1.rflags.df).2
      have hs31 : X86.Reaches cfg (base + 0x31#64)
          (X86.codeAt (base + 0x31#64) [0x48#8, 0x03#8, 0x47#8, 0x20#8] ∗ X86.regsOwn rbT1 ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64)
          (fun pc' => ⌜pc' = base + 0x35#64⌝ ∗ X86.regsOwn rbT2 ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64) := by
        have h := step_add_reg64_mem64 (cfg := cfg) (pc := base + 0x31#64) (disp := 0x20#64)
          (bs := [0x48#8, 0x03#8, 0x47#8, 0x20#8]) (dst := .rax) (base := .rdi) (rb := rbT1)
          (q := .full) (v := 56#64) (hext _) (by decide) (by decide) (by decide)
        have h1i : rbT1.readReg64 .rdi = auxBase := hTrdi
        have h1a : rbT1.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * idx) := hTrax
        rw [h1i, h1a, hNextA] at h; simpa [rbT2, h1a, bv64_add_ofNat] using h
      refine step_bind hc31 hs31 (by sep_perm) ?_
      have hih := ih rbT2 dssT (by omega) rfl rfl hTrdi hTr8 hTr10 hTr11
      have hT2df : rbT2.rflags.df = rb.rflags.df := by
        simp only [rbT2, rbT1, X86Regs.setRFlags, X86Regs.writeReg64, computeAdd, computeSub]; exact hTdf
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hih
      refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => X86.sepExists_elim fun dssOut =>
        X86.pure_sepConj_elim_left fun hp => ?_)
      have hp' : rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧ rbOut.rflags.df = rb.rflags.df ∧
          rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧ rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
          rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧ rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
          rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧ rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
          rbOut.readReg64 .r8 = 0#64 :=
        ⟨hp.1.trans hTrsp, hp.2.1.trans hT2df, hp.2.2.1.trans hTrbx, hp.2.2.2.1.trans hTrbp,
         hp.2.2.2.2.1.trans hTr12, hp.2.2.2.2.2.1.trans hTr13, hp.2.2.2.2.2.2.1.trans hTr14,
         hp.2.2.2.2.2.2.2.1.trans hTr15, hp.2.2.2.2.2.2.2.2⟩
      exact X86.Entails.trans (X86.pure_sepConj_intro_left hp' X86.Entails.rfl)
        (X86.Entails.trans
          (X86.sepExists_intro (fun dssOut => ⌜_⌝ ∗ X86.regsOwn rbOut ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗ X86.ptsToU32 dssAddr .full dssOut) dssOut)
          (X86.sepExists_intro (fun rbOut => ∃ₛ dssOut : BitVec 32,
            ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧ rbOut.rflags.df = rb.rflags.df ∧
             rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧ rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
             rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧ rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
             rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧ rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
             rbOut.readReg64 .r8 = 0#64⌝ ∗ X86.regsOwn rbOut ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗ X86.ptsToU32 dssAddr .full dssOut) rbOut))
    -- 0x35: test rcx, rcx (nonzero since k + 1 > 0)
    refine step_bind_exists_pure hc35 (step_test_reg64_self (cfg := cfg) (pc := base + 0x35#64)
      (bs := [0x48#8, 0x85#8, 0xc9#8]) (r := .rcx) (rb := rb)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb1 hag1 => ?_
    have hr1 : ∀ r, rb1.readReg64 r = rb.readReg64 r := fun r => agreeExcept_af_regs hag1 r
    have h1df : rb1.rflags.df = rb.rflags.df := by
      have h := agreeExcept_af_df hag1; simp only [X86Regs.setRFlags, computeLogicFlags] at h; exact h
    have hje : evalCond .e rb1.rflags = false := by
      have hzf := agreeExcept_af_zf hag1; dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, hrcx, opSizeMask]
      have hne : BitVec.ofNat 64 (k + 1) &&& 0xffffffffffffffff#64 ≠ 0#64 := by
        rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
        intro h0; have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      simp [hne]
    -- 0x38: je 0x86 (not taken)
    have hs38 : X86.Reaches cfg (base + 0x38#64)
        (X86.codeAt (base + 0x38#64) [0x74#8, 0x4c#8] ∗ X86.regsOwn rb1)
        (fun pc' => ⌜pc' = base + 0x3a#64⌝ ∗ X86.regsOwn rb1) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x38#64) (disp := 0x4c#64)
        (bs := [0x74#8, 0x4c#8]) (cc := .e) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
      simpa [hje, bv64_add_ofNat] using h
    rw [bv64_add_ofNat]
    refine step_bind hc38 hs38 (by sep_perm) ?_
    -- 0x3a: mov edx, [rax]  (p_type := word32OfBytesLE phdrBytes (56 * idx))
    let pType := X86.Obj.word32OfBytesLE phdrBytes (56 * idx)
    have hpTypeSlot : X86.ptsTo phdrAddr .discarded phdrBytes ⊢
        X86.ptsToU32 (phdrAddr + BitVec.ofNat 64 (56 * idx)) .discarded pType :=
      ptsTo_u32_of_discarded_slice (by omega) hph264'
    let rb2 := rb1.writeReg64 .rdx (pType.zeroExtend 64)
    have hs3a : X86.Reaches cfg (base + 0x3a#64)
        (X86.codeAt (base + 0x3a#64) [0x8b#8, 0x10#8] ∗ X86.regsOwn rb1 ∗
          X86.ptsToU32 (phdrAddr + BitVec.ofNat 64 (56 * idx)) .discarded pType)
        (fun pc' => ⌜pc' = base + 0x3c#64⌝ ∗ X86.regsOwn rb2 ∗
          X86.ptsToU32 (phdrAddr + BitVec.ofNat 64 (56 * idx)) .discarded pType) := by
      have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 0x3a#64) (disp := 0#64)
        (bs := [0x8b#8, 0x10#8]) (dst := .rdx) (base := .rax) (rb := rb1) (q := .discarded) (v := pType)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb1.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * idx) := (hr1 .rax).trans hrax
      rw [ha, BitVec.add_zero] at h; simpa [rb2, bv64_add_ofNat] using h
    refine dup_pers_pre (Q := X86.ptsTo phdrAddr .discarded phdrBytes) (by sep_perm) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hpTypeSlot) ?_
    refine step_bind hc3a hs3a (by sep_perm) ?_
    -- 0x3c: cmp edx, 6
    let rb3 := rb2.setRFlags (computeSub .D32 (pType.zeroExtend 64) 6#64 false rb2.rflags.df).2
    have htr2 : ((rb2.readReg64 .rdx).truncate 32).zeroExtend 64 = pType.zeroExtend 64 := by
      change ((pType.zeroExtend 64).truncate 32).zeroExtend 64 = pType.zeroExtend 64
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hs3c : X86.Reaches cfg (base + 0x3c#64)
        (X86.codeAt (base + 0x3c#64) [0x83#8, 0xfa#8, 0x06#8] ∗ X86.regsOwn rb2)
        (fun pc' => ⌜pc' = base + 0x3f#64⌝ ∗ X86.regsOwn rb3) := by
      have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x3c#64) (imm := 6#64)
        (bs := [0x83#8, 0xfa#8, 0x06#8]) (r := .rdx) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [htr2] at h; simpa [rb3, opSizeMask, bv64_add_ofNat] using h
    refine step_bind hc3c hs3c (by sep_perm) ?_
    have h3df : rb3.rflags.df = rb.rflags.df := by
      dsimp only [rb3, rb2]; rw [rflags_df_setRFlags_it, computeSub_df_it, rflags_df_writeReg64_it, h1df]
    have h3reg : ∀ r, r ≠ .rdx → rb3.readReg64 r = rb1.readReg64 r := by
      intro r hne; dsimp only [rb3, rb2]; rw [readReg64_setRFlags_it, readReg64_writeReg64_of_ne _ hne.symm]
    have h3tr : ((rb3.readReg64 .rdx).truncate 32).zeroExtend 64 = pType.zeroExtend 64 := by
      dsimp only [rb3]; rw [readReg64_setRFlags_it]; exact htr2
    have h3e_eq : pType = 6#32 → evalCond .e rb3.rflags = true := fun h6 => by
      dsimp only [rb3]; rw [rflags_setRFlags_it]
      exact evalCond_e_computeSub_D32_eq_it pType 6#32 rb2.rflags.df h6
    have h3e_ne : pType ≠ 6#32 → evalCond .e rb3.rflags = false := fun h6 => by
      dsimp only [rb3]; rw [rflags_setRFlags_it]
      exact evalCond_e_computeSub_D32_ne_it pType 6#32 rb2.rflags.df h6
    refine reaches_abstract_regs_it
      (PropRb := fun r =>
        (∀ reg, reg ≠ .rdx → r.readReg64 reg = rb1.readReg64 reg) ∧
        ((r.readReg64 .rdx).truncate 32).zeroExtend 64 = pType.zeroExtend 64 ∧
        r.rflags.df = rb.rflags.df ∧
        (pType = 6#32 → evalCond .e r.rflags = true) ∧
        (pType ≠ 6#32 → evalCond .e r.rflags = false))
      rb3 ⟨h3reg, h3tr, h3df, h3e_eq, h3e_ne⟩ fun rb3 ⟨h3reg, h3tr, h3df, h3e_eq, h3e_ne⟩ => ?_
    -- Case 1: pType = 6 (PT_PHDR)
    by_cases hp6 : pType = 6#32
    · have hje6 : evalCond .e rb3.rflags = true := h3e_eq hp6
      have hs3f : X86.Reaches cfg (base + 0x3f#64)
          (X86.codeAt (base + 0x3f#64) [0x74#8, 0xdb#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x1c#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x3f#64) (disp := 0xffffffffffffffdb#64)
          (bs := [0x74#8, 0xdb#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
        have hpc : base + 0x3f#64 + 2#64 + 0xffffffffffffffdb#64 = base + 0x1c#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simpa [hje6, hpc] using h
      refine step_bind hc3f hs3f (by sep_perm) ?_
      -- 0x1c: mov rsi, r10
      let rb4 := rb3.writeReg64 .rsi phdrAddr
      have hs1c : X86.Reaches cfg (base + 0x1c#64)
          (X86.codeAt (base + 0x1c#64) [0x4c#8, 0x89#8, 0xd6#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x1f#64⌝ ∗ X86.regsOwn rb4) := by
        have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x1c#64) (bs := [0x4c#8, 0x89#8, 0xd6#8])
          (dst := .rsi) (src := .r10) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
        have h10 : rb3.readReg64 .r10 = phdrAddr := (h3reg .r10 (by decide)).trans ((hr1 .r10).trans hr10)
        rw [h10] at h; simpa [rb4, bv64_add_ofNat] using h
      refine step_bind hc1c hs1c (by sep_perm) ?_
      -- 0x1f: sub rsi, [rax + 0x10]
      refine dup_pers_pre (Q := X86.ptsTo phdrAddr .discarded phdrBytes) (by sep_perm) ?_
      refine X86.Reaches.mono_pre
        (X86.sepConj_mono_left _ (ptsTo_u64_exists_of_discarded_slice (off := 56 * idx + 0x10) (by omega) hph264')) ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.reaches_exists_elim fun pvaddr => ?_
      have hpa10 : phdrAddr + BitVec.ofNat 64 (56 * idx) + 0x10#64 =
          phdrAddr + BitVec.ofNat 64 (56 * idx + 0x10) := bv64_add_ofNat phdrAddr (56 * idx) 0x10
      let rb5 := (rb4.writeReg64 .rsi (phdrAddr - pvaddr)).setRFlags
        (computeSub .Q64 phdrAddr pvaddr false rb4.rflags.df).2
      have hs1f : X86.Reaches cfg (base + 0x1f#64)
          (X86.codeAt (base + 0x1f#64) [0x48#8, 0x2b#8, 0x70#8, 0x10#8] ∗ X86.regsOwn rb4 ∗
            X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * idx + 0x10)) .discarded pvaddr)
          (fun pc' => ⌜pc' = base + 0x23#64⌝ ∗ X86.regsOwn rb5 ∗
            X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * idx + 0x10)) .discarded pvaddr) := by
        have h := step_sub_reg64_mem64 (cfg := cfg) (pc := base + 0x1f#64) (disp := 0x10#64)
          (bs := [0x48#8, 0x2b#8, 0x70#8, 0x10#8]) (dst := .rsi) (base := .rax) (rb := rb4)
          (q := .discarded) (v := pvaddr) (hext _) (by decide) (by decide) (by decide)
        dsimp only at h
        have ha4 : rb4.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * idx) := by
          dsimp only [rb4]; rw [readReg64_writeReg64_of_ne _ (by decide), h3reg .rax (by decide)]
          exact (hr1 .rax).trans hrax
        have hs4 : rb4.readReg64 .rsi = phdrAddr := readReg64_writeReg64_self _ _ _
        rw [ha4, hs4, hpa10] at h; simpa [rb5, bv64_add_ofNat] using h
      refine step_bind hc1f hs1f (by sep_perm) ?_
      -- 0x23: jmp 0x2d
      have hs23 : X86.Reaches cfg (base + 0x23#64)
          (X86.codeAt (base + 0x23#64) [0xeb#8, 0x08#8] ∗ X86.regsOwn rb5)
          (fun pc' => ⌜pc' = base + 0x2d#64⌝ ∗ X86.regsOwn rb5) := by
        have h := step_jmp_rel (cfg := cfg) (pc := base + 0x23#64) (disp := 8#64)
          (bs := [0xeb#8, 0x08#8]) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
        have hpc : base + 0x23#64 + 2#64 + 8#64 = base + 0x2d#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
        simpa [hpc] using h
      refine step_bind hc23 hs23 (by sep_perm) ?_
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb5 ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
            X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsToU32 dssAddr .full dss) ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
      have h5reg : ∀ r, r ≠ .rdx → r ≠ .rsi → rb5.readReg64 r = rb1.readReg64 r := by
        intro r hd hs; dsimp only [rb5, rb4]
        rw [readReg64_setRFlags_it, readReg64_writeReg64_of_ne _ hs.symm, readReg64_writeReg64_of_ne _ hs.symm, h3reg r hd]
      exact hTail rb5 dss
        ((h5reg .rcx (by decide) (by decide)).trans ((hr1 .rcx).trans hrcx))
        ((h5reg .rax (by decide) (by decide)).trans ((hr1 .rax).trans hrax))
        ((h5reg .rdi (by decide) (by decide)).trans ((hr1 .rdi).trans hrdi))
        ((h5reg .r8 (by decide) (by decide)).trans ((hr1 .r8).trans hr8))
        ((h5reg .r10 (by decide) (by decide)).trans ((hr1 .r10).trans hr10))
        ((h5reg .r11 (by decide) (by decide)).trans ((hr1 .r11).trans hr11))
        ((h5reg .rsp (by decide) (by decide)).trans (hr1 .rsp))
        (by dsimp only [rb5, rb4]; rw [rflags_df_setRFlags_it, computeSub_df_it, rflags_df_writeReg64_it, h3df])
        ((h5reg .rbx (by decide) (by decide)).trans (hr1 .rbx))
        ((h5reg .rbp (by decide) (by decide)).trans (hr1 .rbp))
        ((h5reg .r12 (by decide) (by decide)).trans (hr1 .r12))
        ((h5reg .r13 (by decide) (by decide)).trans (hr1 .r13))
        ((h5reg .r14 (by decide) (by decide)).trans (hr1 .r14))
        ((h5reg .r15 (by decide) (by decide)).trans (hr1 .r15))
    · -- pType ≠ 6
      have hje6 : evalCond .e rb3.rflags = false := h3e_ne hp6
      have hs3f : X86.Reaches cfg (base + 0x3f#64)
          (X86.codeAt (base + 0x3f#64) [0x74#8, 0xdb#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x41#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x3f#64) (disp := 0xffffffffffffffdb#64)
          (bs := [0x74#8, 0xdb#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
        simpa [hje6, bv64_add_ofNat] using h
      refine step_bind hc3f hs3f (by sep_perm) ?_
      -- 0x41: cmp edx, 2; 0x44: jne 0x25 (always taken since pType ≠ 2)
      let rb4 := rb3.setRFlags (computeSub .D32 (pType.zeroExtend 64) 2#64 false rb3.rflags.df).2
      have hs41 : X86.Reaches cfg (base + 0x41#64)
          (X86.codeAt (base + 0x41#64) [0x83#8, 0xfa#8, 0x02#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x44#64⌝ ∗ X86.regsOwn rb4) := by
        have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x41#64) (imm := 2#64)
          (bs := [0x83#8, 0xfa#8, 0x02#8]) (r := .rdx) (rb := rb3)
          (hext _) (by decide) (by decide) (by decide)
        dsimp only at h; rw [h3tr] at h; simpa [rb4, opSizeMask, bv64_add_ofNat] using h
      refine step_bind hc41 hs41 (by sep_perm) ?_
      have hne2 : evalCond .ne rb4.rflags = true := by
        dsimp only [rb4]; rw [rflags_setRFlags_it, evalCond_ne_eq_not_e_it]
        rw [show (2#64 : BitVec 64) = (2#32 : BitVec 32).zeroExtend 64 from rfl]
        rw [evalCond_e_computeSub_D32_ne_it pType 2#32 rb3.rflags.df (hnoTlsDyn idx hidxLt).2]; rfl
      have hs44 : X86.Reaches cfg (base + 0x44#64)
          (X86.codeAt (base + 0x44#64) [0x75#8, 0xdf#8] ∗ X86.regsOwn rb4)
          (fun pc' => ⌜pc' = base + 0x25#64⌝ ∗ X86.regsOwn rb4) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x44#64) (disp := 0xffffffffffffffdf#64)
          (bs := [0x75#8, 0xdf#8]) (cc := .ne) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
        have hpc : base + 0x44#64 + 2#64 + 0xffffffffffffffdf#64 = base + 0x25#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simpa [hne2, hpc] using h
      refine step_bind hc44 hs44 (by sep_perm) ?_
      -- 0x25: cmp edx, 7; 0x28: jne 0x5b (always taken since pType ≠ 7)
      let rb5 := rb4.setRFlags (computeSub .D32 (pType.zeroExtend 64) 7#64 false rb4.rflags.df).2
      have htr4 : ((rb4.readReg64 .rdx).truncate 32).zeroExtend 64 = pType.zeroExtend 64 := by
        dsimp only [rb4]; rw [readReg64_setRFlags_it]; exact h3tr
      have hs25 : X86.Reaches cfg (base + 0x25#64)
          (X86.codeAt (base + 0x25#64) [0x83#8, 0xfa#8, 0x07#8] ∗ X86.regsOwn rb4)
          (fun pc' => ⌜pc' = base + 0x28#64⌝ ∗ X86.regsOwn rb5) := by
        have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x25#64) (imm := 7#64)
          (bs := [0x83#8, 0xfa#8, 0x07#8]) (r := .rdx) (rb := rb4)
          (hext _) (by decide) (by decide) (by decide)
        dsimp only at h; rw [htr4] at h; simpa [rb5, opSizeMask, bv64_add_ofNat] using h
      refine step_bind hc25 hs25 (by sep_perm) ?_
      have hne7 : evalCond .ne rb5.rflags = true := by
        dsimp only [rb5]; rw [rflags_setRFlags_it, evalCond_ne_eq_not_e_it]
        rw [show (7#64 : BitVec 64) = (7#32 : BitVec 32).zeroExtend 64 from rfl]
        rw [evalCond_e_computeSub_D32_ne_it pType 7#32 rb4.rflags.df (hnoTlsDyn idx hidxLt).1]; rfl
      have hs28 : X86.Reaches cfg (base + 0x28#64)
          (X86.codeAt (base + 0x28#64) [0x75#8, 0x31#8] ∗ X86.regsOwn rb5)
          (fun pc' => ⌜pc' = base + 0x5b#64⌝ ∗ X86.regsOwn rb5) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x28#64) (disp := 0x31#64)
          (bs := [0x75#8, 0x31#8]) (cc := .ne) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
        have hpc : base + 0x28#64 + 2#64 + 0x31#64 = base + 0x5b#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
        simpa [hne7, hpc] using h
      refine step_bind hc28 hs28 (by sep_perm) ?_
      -- 0x5b: cmp edx, 0x6474e551 (PT_GNU_STACK)
      let rb6 := rb5.setRFlags (computeSub .D32 (pType.zeroExtend 64) 0x6474e551#64 false rb5.rflags.df).2
      have htr5 : ((rb5.readReg64 .rdx).truncate 32).zeroExtend 64 = pType.zeroExtend 64 := by
        dsimp only [rb5]; rw [readReg64_setRFlags_it]; exact htr4
      have hs5b : X86.Reaches cfg (base + 0x5b#64)
          (X86.codeAt (base + 0x5b#64) [0x81#8, 0xfa#8, 0x51#8, 0xe5#8, 0x74#8, 0x64#8] ∗ X86.regsOwn rb5)
          (fun pc' => ⌜pc' = base + 0x61#64⌝ ∗ X86.regsOwn rb6) := by
        have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x5b#64) (imm := 0x6474e551#64)
          (bs := [0x81#8, 0xfa#8, 0x51#8, 0xe5#8, 0x74#8, 0x64#8]) (r := .rdx) (rb := rb5)
          (hext _) (by decide) (by decide) (by decide)
        dsimp only at h; rw [htr5] at h; simpa [rb6, opSizeMask, bv64_add_ofNat] using h
      refine step_bind hc5b hs5b (by sep_perm) ?_
      have h6df : rb6.rflags.df = rb.rflags.df := by
        dsimp only [rb6, rb5, rb4]
        rw [rflags_df_setRFlags_it, computeSub_df_it, rflags_df_setRFlags_it, computeSub_df_it,
            rflags_df_setRFlags_it, computeSub_df_it, h3df]
      have h6reg : ∀ r, r ≠ .rdx → rb6.readReg64 r = rb1.readReg64 r := by
        intro r hne; dsimp only [rb6, rb5, rb4]
        rw [readReg64_setRFlags_it, readReg64_setRFlags_it, readReg64_setRFlags_it, h3reg r hne]
      have h6ne_eq : pType = 0x6474e551#32 → evalCond .ne rb6.rflags = false := fun hGnu => by
        dsimp only [rb6]; rw [rflags_setRFlags_it, evalCond_ne_eq_not_e_it]
        rw [show (0x6474e551#64 : BitVec 64) = (0x6474e551#32 : BitVec 32).zeroExtend 64 from rfl]
        rw [evalCond_e_computeSub_D32_eq_it pType 0x6474e551#32 rb5.rflags.df hGnu]; rfl
      have h6ne_ne : pType ≠ 0x6474e551#32 → evalCond .ne rb6.rflags = true := fun hGnu => by
        dsimp only [rb6]; rw [rflags_setRFlags_it, evalCond_ne_eq_not_e_it]
        rw [show (0x6474e551#64 : BitVec 64) = (0x6474e551#32 : BitVec 32).zeroExtend 64 from rfl]
        rw [evalCond_e_computeSub_D32_ne_it pType 0x6474e551#32 rb5.rflags.df hGnu]; rfl
      refine reaches_abstract_regs_it
        (PropRb := fun r =>
          (∀ reg, reg ≠ .rdx → r.readReg64 reg = rb1.readReg64 reg) ∧
          r.rflags.df = rb.rflags.df ∧
          (pType = 0x6474e551#32 → evalCond .ne r.rflags = false) ∧
          (pType ≠ 0x6474e551#32 → evalCond .ne r.rflags = true))
        rb6 ⟨h6reg, h6df, h6ne_eq, h6ne_ne⟩ fun rb6 ⟨h6reg, h6df, h6ne_eq, h6ne_ne⟩ => ?_
      by_cases hGnu : pType = 0x6474e551#32
      · have hneG : evalCond .ne rb6.rflags = false := h6ne_eq hGnu
        have hs61 : X86.Reaches cfg (base + 0x61#64)
            (X86.codeAt (base + 0x61#64) [0x75#8, 0xca#8] ∗ X86.regsOwn rb6)
            (fun pc' => ⌜pc' = base + 0x63#64⌝ ∗ X86.regsOwn rb6) := by
          have h := step_jcc_rel (cfg := cfg) (pc := base + 0x61#64) (disp := 0xffffffffffffffca#64)
            (bs := [0x75#8, 0xca#8]) (cc := .ne) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
          simpa [hneG, bv64_add_ofNat] using h
        refine step_bind hc61 hs61 (by sep_perm) ?_
        -- 0x63: mov rdx, [rax + 0x28]
        refine dup_pers_pre (Q := X86.ptsTo phdrAddr .discarded phdrBytes) (by sep_perm) ?_
        refine X86.Reaches.mono_pre
          (X86.sepConj_mono_left _ (ptsTo_u64_exists_of_discarded_slice (off := 56 * idx + 0x28) (by omega) hph264')) ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.reaches_exists_elim fun pmemsz => ?_
        have hpa28 : phdrAddr + BitVec.ofNat 64 (56 * idx) + 0x28#64 =
            phdrAddr + BitVec.ofNat 64 (56 * idx + 0x28) := bv64_add_ofNat phdrAddr (56 * idx) 0x28
        let rb7 := rb6.writeReg64 .rdx pmemsz
        have hs63 : X86.Reaches cfg (base + 0x63#64)
            (X86.codeAt (base + 0x63#64) [0x48#8, 0x8b#8, 0x50#8, 0x28#8] ∗ X86.regsOwn rb6 ∗
              X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * idx + 0x28)) .discarded pmemsz)
            (fun pc' => ⌜pc' = base + 0x67#64⌝ ∗ X86.regsOwn rb7 ∗
              X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * idx + 0x28)) .discarded pmemsz) := by
          have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x63#64) (disp := 0x28#64)
            (bs := [0x48#8, 0x8b#8, 0x50#8, 0x28#8]) (dst := .rdx) (base := .rax) (rb := rb6)
            (q := .discarded) (v := pmemsz) (hext _) (by decide) (by decide) (by decide)
          have ha6 : rb6.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * idx) :=
            (h6reg .rax (by decide)).trans ((hr1 .rax).trans hrax)
          rw [ha6, hpa28] at h; simpa [rb7, bv64_add_ofNat] using h
        refine step_bind hc63 hs63 (by sep_perm) ?_
        -- 0x67: mov r9d, [__default_stacksize]
        let rb8 := rb7.writeReg64 .r9 (dss.zeroExtend 64)
        have hs67 : X86.Reaches cfg (base + 0x67#64)
            (X86.codeAt (base + 0x67#64) [0x44#8, 0x8b#8, 0x0d#8, r9b0, r9b1, r9b2, r9b3] ∗
              X86.regsOwn rb7 ∗ X86.ptsToU32 dssAddr .full dss)
            (fun pc' => ⌜pc' = base + 0x6e#64⌝ ∗ X86.regsOwn rb8 ∗ X86.ptsToU32 dssAddr .full dss) := by
          have h := step_mov_reg32_rip_mem32 (cfg := cfg) (pc := base + 0x67#64)
            (disp := (X86.Obj.word32OfBytesLE [r9b0, r9b1, r9b2, r9b3] 0).signExtend 64)
            (bs := [0x44#8, 0x8b#8, 0x0d#8, r9b0, r9b1, r9b2, r9b3]) (dst := .r9) (rb := rb7)
            (q := .full) (v := dss) (hext _) (by simp) (by simp) (decode_mov_r9d_rip r9b0 r9b1 r9b2 r9b3)
          dsimp only [List.length_cons, List.length_nil] at h
          rw [bv64_add_ofNat, hTgtDssR] at h; simpa [rb8] using h
        refine step_bind hc67 hs67 (by sep_perm) ?_
        -- 0x6e: cmp rdx, r9
        let rb9 := rb8.setRFlags (computeSub .Q64 pmemsz (dss.zeroExtend 64) false rb8.rflags.df).2
        have hs6e : X86.Reaches cfg (base + 0x6e#64)
            (X86.codeAt (base + 0x6e#64) [0x4c#8, 0x39#8, 0xca#8] ∗ X86.regsOwn rb8)
            (fun pc' => ⌜pc' = base + 0x71#64⌝ ∗ X86.regsOwn rb9) := by
          have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x6e#64) (bs := [0x4c#8, 0x39#8, 0xca#8])
            (lhs := .rdx) (rhs := .r9) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
          have hd8 : rb8.readReg64 .rdx = pmemsz := by
            dsimp only [rb8, rb7]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
          have h98 : rb8.readReg64 .r9 = dss.zeroExtend 64 := readReg64_writeReg64_self _ _ _
          dsimp only at h; rw [hd8, h98] at h; simpa [rb9, bv64_add_ofNat] using h
        refine step_bind hc6e hs6e (by sep_perm) ?_
        have h9df : rb9.rflags.df = rb.rflags.df := by
          dsimp only [rb9, rb8, rb7]
          rw [rflags_df_setRFlags_it, computeSub_df_it, rflags_df_writeReg64_it, rflags_df_writeReg64_it, h6df]
        have h9reg : ∀ r, r ≠ .rdx → r ≠ .r9 → rb9.readReg64 r = rb1.readReg64 r := by
          intro r hd h9; dsimp only [rb9, rb8, rb7]
          rw [readReg64_setRFlags_it, readReg64_writeReg64_of_ne _ h9.symm, readReg64_writeReg64_of_ne _ hd.symm, h6reg r hd]
        have h9dx : rb9.readReg64 .rdx = pmemsz := by
          dsimp only [rb9, rb8, rb7]
          rw [readReg64_setRFlags_it, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
        refine reaches_abstract_regs_it
          (PropRb := fun r =>
            (∀ reg, reg ≠ .rdx → reg ≠ .r9 → r.readReg64 reg = rb1.readReg64 reg) ∧
            r.readReg64 .rdx = pmemsz ∧
            r.rflags.df = rb.rflags.df)
          rb9 ⟨h9reg, h9dx, h9df⟩ fun rb9 ⟨h9reg, h9dx, h9df⟩ => ?_
        -- 0x71: jbe 0x2d
        by_cases hjbe : evalCond .be rb9.rflags = true
        · have hs71 : X86.Reaches cfg (base + 0x71#64)
              (X86.codeAt (base + 0x71#64) [0x76#8, 0xba#8] ∗ X86.regsOwn rb9)
              (fun pc' => ⌜pc' = base + 0x2d#64⌝ ∗ X86.regsOwn rb9) := by
            have h := step_jcc_rel (cfg := cfg) (pc := base + 0x71#64) (disp := 0xffffffffffffffba#64)
              (bs := [0x76#8, 0xba#8]) (cc := .be) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
            have hpc : base + 0x71#64 + 2#64 + 0xffffffffffffffba#64 = base + 0x2d#64 := by
              rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
            simpa [hjbe, hpc] using h
          refine step_bind hc71 hs71 (by sep_perm) ?_
          refine X86.Reaches.mono_pre (by sep_perm :
              _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb9 ∗
                X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsToU32 dssAddr .full dss) ∗ _)) ?_
          refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
          exact hTail rb9 dss
            ((h9reg .rcx (by decide) (by decide)).trans ((hr1 .rcx).trans hrcx))
            ((h9reg .rax (by decide) (by decide)).trans ((hr1 .rax).trans hrax))
            ((h9reg .rdi (by decide) (by decide)).trans ((hr1 .rdi).trans hrdi))
            ((h9reg .r8 (by decide) (by decide)).trans ((hr1 .r8).trans hr8))
            ((h9reg .r10 (by decide) (by decide)).trans ((hr1 .r10).trans hr10))
            ((h9reg .r11 (by decide) (by decide)).trans ((hr1 .r11).trans hr11))
            ((h9reg .rsp (by decide) (by decide)).trans (hr1 .rsp)) h9df
            ((h9reg .rbx (by decide) (by decide)).trans (hr1 .rbx))
            ((h9reg .rbp (by decide) (by decide)).trans (hr1 .rbp))
            ((h9reg .r12 (by decide) (by decide)).trans (hr1 .r12))
            ((h9reg .r13 (by decide) (by decide)).trans (hr1 .r13))
            ((h9reg .r14 (by decide) (by decide)).trans (hr1 .r14))
            ((h9reg .r15 (by decide) (by decide)).trans (hr1 .r15))
        · have hjbeF : evalCond .be rb9.rflags = false := Bool.eq_false_iff.mpr hjbe
          have hs71 : X86.Reaches cfg (base + 0x71#64)
              (X86.codeAt (base + 0x71#64) [0x76#8, 0xba#8] ∗ X86.regsOwn rb9)
              (fun pc' => ⌜pc' = base + 0x73#64⌝ ∗ X86.regsOwn rb9) := by
            have h := step_jcc_rel (cfg := cfg) (pc := base + 0x71#64) (disp := 0xffffffffffffffba#64)
              (bs := [0x76#8, 0xba#8]) (cc := .be) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
            simpa [hjbeF, bv64_add_ofNat] using h
          refine step_bind hc71 hs71 (by sep_perm) ?_
          -- 0x73: cmp rdx, 0x800000
          let rb10 := rb9.setRFlags (computeSub .Q64 pmemsz 0x800000#64 false rb9.rflags.df).2
          have hs73 : X86.Reaches cfg (base + 0x73#64)
              (X86.codeAt (base + 0x73#64) [0x48#8, 0x81#8, 0xfa#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8] ∗
                X86.regsOwn rb9)
              (fun pc' => ⌜pc' = base + 0x7a#64⌝ ∗ X86.regsOwn rb10) := by
            have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x73#64) (imm := 0x800000#64)
              (bs := [0x48#8, 0x81#8, 0xfa#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8]) (r := .rdx) (rb := rb9)
              (hext _) (by decide) (by decide) (by decide)
            dsimp only at h; rw [h9dx] at h; simpa [rb10, bv64_add_ofNat] using h
          refine step_bind hc73 hs73 (by sep_perm) ?_
          -- 0x7a: cmova rdx, r11
          let rb11 := if evalCond .a rb10.rflags then rb10.writeReg64 .rdx (rb10.readReg64 .r11) else rb10
          have hs7a : X86.Reaches cfg (base + 0x7a#64)
              (X86.codeAt (base + 0x7a#64) [0x49#8, 0x0f#8, 0x47#8, 0xd3#8] ∗ X86.regsOwn rb10)
              (fun pc' => ⌜pc' = base + 0x7e#64⌝ ∗ X86.regsOwn rb11) := by
            have h := step_cmovcc_reg64_reg64 (cfg := cfg) (pc := base + 0x7a#64)
              (bs := [0x49#8, 0x0f#8, 0x47#8, 0xd3#8]) (cc := .a) (dst := .rdx) (src := .r11)
              (rb := rb10) (hext _) (by decide) (by decide) (by decide)
            simpa [rb11, bv64_add_ofNat] using h
          refine step_bind hc7a hs7a (by sep_perm) ?_
          have h11reg : ∀ r, r ≠ .rdx → r ≠ .r9 → rb11.readReg64 r = rb1.readReg64 r := by
            intro r hd h9; dsimp only [rb11]; split
            · rw [readReg64_writeReg64_of_ne _ hd.symm]; dsimp only [rb10]; rw [readReg64_setRFlags_it, h9reg r hd h9]
            · dsimp only [rb10]; rw [readReg64_setRFlags_it, h9reg r hd h9]
          have h11df : rb11.rflags.df = rb.rflags.df := by
            dsimp only [rb11]; split
            · dsimp only [rb10]; rw [rflags_df_writeReg64_it, rflags_df_setRFlags_it, computeSub_df_it, h9df]
            · dsimp only [rb10]; rw [rflags_df_setRFlags_it, computeSub_df_it, h9df]
          refine reaches_abstract_regs_it
            (PropRb := fun r =>
              (∀ reg, reg ≠ .rdx → reg ≠ .r9 → r.readReg64 reg = rb1.readReg64 reg) ∧
              r.rflags.df = rb.rflags.df)
            rb11 ⟨h11reg, h11df⟩ fun rb11 ⟨h11reg, h11df⟩ => ?_
          -- 0x7e: mov [__default_stacksize], edx
          let dss' := (rb11.readReg64 .rdx).truncate 32
          have hs7e : X86.Reaches cfg (base + 0x7e#64)
              (X86.codeAt (base + 0x7e#64) [0x89#8, 0x15#8, edb0, edb1, edb2, edb3] ∗
                X86.regsOwn rb11 ∗ X86.ptsToU32 dssAddr .full dss)
              (fun pc' => ⌜pc' = base + 0x84#64⌝ ∗ X86.regsOwn rb11 ∗ X86.ptsToU32 dssAddr .full dss') := by
            have h := step_mov_mem32_reg32_rip_ptsTo (cfg := cfg) (pc := base + 0x7e#64)
              (disp := (X86.Obj.word32OfBytesLE [edb0, edb1, edb2, edb3] 0).signExtend 64)
              (bs := [0x89#8, 0x15#8, edb0, edb1, edb2, edb3]) (src := .rdx) (rb := rb11) (vOld := dss)
              (hext _) (by simp) (by simp) (decode_mov_rip_edx edb0 edb1 edb2 edb3)
            dsimp only [List.length_cons, List.length_nil] at h
            rw [bv64_add_ofNat, hTgtDssW] at h; simpa [dss'] using h
          refine step_bind hc7e hs7e (by sep_perm) ?_
          -- 0x84: jmp 0x2d
          have hs84 : X86.Reaches cfg (base + 0x84#64)
              (X86.codeAt (base + 0x84#64) [0xeb#8, 0xa7#8] ∗ X86.regsOwn rb11)
              (fun pc' => ⌜pc' = base + 0x2d#64⌝ ∗ X86.regsOwn rb11) := by
            have h := step_jmp_rel (cfg := cfg) (pc := base + 0x84#64) (disp := 0xffffffffffffffa7#64)
              (bs := [0xeb#8, 0xa7#8]) (rb := rb11) (hext _) (by decide) (by decide) (by decide)
            have hpc : base + 0x84#64 + 2#64 + 0xffffffffffffffa7#64 = base + 0x2d#64 := by
              rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
            simpa [hpc] using h
          refine step_bind hc84 hs84 (by sep_perm) ?_
          refine X86.Reaches.mono_pre (by sep_perm :
              _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb11 ∗
                X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsToU32 dssAddr .full dss') ∗ _)) ?_
          refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
          exact hTail rb11 dss'
            ((h11reg .rcx (by decide) (by decide)).trans ((hr1 .rcx).trans hrcx))
            ((h11reg .rax (by decide) (by decide)).trans ((hr1 .rax).trans hrax))
            ((h11reg .rdi (by decide) (by decide)).trans ((hr1 .rdi).trans hrdi))
            ((h11reg .r8 (by decide) (by decide)).trans ((hr1 .r8).trans hr8))
            ((h11reg .r10 (by decide) (by decide)).trans ((hr1 .r10).trans hr10))
            ((h11reg .r11 (by decide) (by decide)).trans ((hr1 .r11).trans hr11))
            ((h11reg .rsp (by decide) (by decide)).trans (hr1 .rsp)) h11df
            ((h11reg .rbx (by decide) (by decide)).trans (hr1 .rbx))
            ((h11reg .rbp (by decide) (by decide)).trans (hr1 .rbp))
            ((h11reg .r12 (by decide) (by decide)).trans (hr1 .r12))
            ((h11reg .r13 (by decide) (by decide)).trans (hr1 .r13))
            ((h11reg .r14 (by decide) (by decide)).trans (hr1 .r14))
            ((h11reg .r15 (by decide) (by decide)).trans (hr1 .r15))
      · -- pType ≠ PT_GNU_STACK -> 0x61: jne 0x2d taken
        have hneG : evalCond .ne rb6.rflags = true := h6ne_ne hGnu
        have hs61 : X86.Reaches cfg (base + 0x61#64)
            (X86.codeAt (base + 0x61#64) [0x75#8, 0xca#8] ∗ X86.regsOwn rb6)
            (fun pc' => ⌜pc' = base + 0x2d#64⌝ ∗ X86.regsOwn rb6) := by
          have h := step_jcc_rel (cfg := cfg) (pc := base + 0x61#64) (disp := 0xffffffffffffffca#64)
            (bs := [0x75#8, 0xca#8]) (cc := .ne) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
          have hpc : base + 0x61#64 + 2#64 + 0xffffffffffffffca#64 = base + 0x2d#64 := by
            rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simpa [hneG, hpc] using h
        refine step_bind hc61 hs61 (by sep_perm) ?_
        refine X86.Reaches.mono_pre (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb6 ∗
              X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
              X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsToU32 dssAddr .full dss) ∗ _)) ?_
        refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
        exact hTail rb6 dss
          ((h6reg .rcx (by decide)).trans ((hr1 .rcx).trans hrcx))
          ((h6reg .rax (by decide)).trans ((hr1 .rax).trans hrax))
          ((h6reg .rdi (by decide)).trans ((hr1 .rdi).trans hrdi))
          ((h6reg .r8 (by decide)).trans ((hr1 .r8).trans hr8))
          ((h6reg .r10 (by decide)).trans ((hr1 .r10).trans hr10))
          ((h6reg .r11 (by decide)).trans ((hr1 .r11).trans hr11))
          ((h6reg .rsp (by decide)).trans (hr1 .rsp)) h6df
          ((h6reg .rbx (by decide)).trans (hr1 .rbx))
          ((h6reg .rbp (by decide)).trans (hr1 .rbp))
          ((h6reg .r12 (by decide)).trans (hr1 .r12))
          ((h6reg .r13 (by decide)).trans (hr1 .r13))
          ((h6reg .r14 (by decide)).trans (hr1 .r14))
          ((h6reg .r15 (by decide)).trans (hr1 .r15))

private theorem init_tlsAtom_len : init_tlsAtom.bytes.length = 391 := by decide +kernel

private theorem init_tlsAtom_relocs : init_tlsAtom.relocs = [
    { offset := 0x49, kind := X86.Obj.RelocKind.gotpcrel, target := .sym "_DYNAMIC" true, addend := (-4) },
    { offset := 0x6a, kind := X86.Obj.RelocKind.pc32, target := .sym "__default_stacksize" false, addend := (-4) },
    { offset := 0x80, kind := X86.Obj.RelocKind.pc32, target := .sym "__default_stacksize" false, addend := (-4) },
    { offset := 0x9a, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := (-4) },
    { offset := 0xa5, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 4 },
    { offset := 0xac, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 12 },
    { offset := 0xb7, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 32 },
    { offset := 0xc2, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 28 },
    { offset := 0xc9, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 12 },
    { offset := 0xe7, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 20 },
    { offset := 0xee, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 36 },
    { offset := 0xfb, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 24 },
    { offset := 0x114, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 28 },
    { offset := 0x11b, kind := X86.Obj.RelocKind.pc32, target := .atom builtin_tlsAtomId 0, addend := (-4) },
    { offset := 0x126, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 20 },
    { offset := 0x155, kind := X86.Obj.RelocKind.plt32, target := .sym "__copy_tls" false, addend := (-4) },
    { offset := 0x15d, kind := X86.Obj.RelocKind.plt32, target := .sym "__init_tp" false, addend := (-4) },
    { offset := 0x16d, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 20 },
    { offset := 0x174, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 4 },
    { offset := 0x17b, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 28 }
  ] := rfl

private theorem decode_neg_rsi :
    X86.decode [0x48#8, 0xf7#8, 0xde#8] = some (.unary .neg .Q64 (.reg .rsi), [0x48#8, 0xf7#8, 0xde#8].length) := rfl

private theorem init_tls_tail
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl)
    (auxBase phdrAddr : BitVec 64) (phnum : Nat)
    (oldFs sysinfoVal : BitVec 64)
    {rb rb25 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {cpb0 cpb1 cpb2 cpb3 tpb0 tpb1 tpb2 tpb3 : BitVec 8}
    (hdf : rb.rflags.df = false)
    (hcap : 64 ≤ cap) (_hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hAlign2 : ((rb.readReg64 .rsp - 8#64 - 8#64).toNat) % 16 = 8)
    (h25sp : rb25.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h25di : rb25.readReg64 .rdi = pl.atomAddr builtin_tlsAtomId)
    (h25df : rb25.rflags.df = false)
    (h25bx : rb25.readReg64 .rbx = rb.readReg64 .rbx)
    (h25bp : rb25.readReg64 .rbp = rb.readReg64 .rbp)
    (h25_12 : rb25.readReg64 .r12 = rb.readReg64 .r12)
    (h25_13 : rb25.readReg64 .r13 = rb.readReg64 .r13)
    (h25_14 : rb25.readReg64 .r14 = rb.readReg64 .r14)
    (h25_15 : rb25.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtCopy : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x159) +
      (X86.Obj.word32OfBytesLE [cpb0, cpb1, cpb2, cpb3] 0).signExtend 64 = pl.atomAddr copy_tlsAtomId)
    (hTgtTp : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x161) +
      (X86.Obj.word32OfBytesLE [tpb0, tpb1, tpb2, tpb3] 0).signExtend 64 = pl.atomAddr init_tpAtomId)
    (hc154 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3])
    (hc159 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x159#64) [0x48#8, 0x89#8, 0xc7#8])
    (hc15c : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3])
    (hc161 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x161#64) [0x85#8, 0xc0#8])
    (hc163 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x163#64) [0x78#8, 0x1f#8])
    (hc165 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc169 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x169#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr init_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let bTls := pl.atomAddr builtin_tlsAtomId
    let tp := staticTp pl
    X86.Reaches cfg (base + 0x154#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb25 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
          X86.fsBaseOwn tp ∗ ErrnoOwn tp) := by
  intro cfg base rsp rsp1 bTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let rsp2 := rsp1 - 8#64
  have hr2 : rsp1 - 8#64 = rsp2 := rfl
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  -- 0x154: call __copy_tls(bTls)
  let rb26 := rb25.writeReg64 .rsp rsp2
  have hs154 : X86.Reaches cfg (base + 0x154#64)
      (X86.codeAt (base + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3] ∗ X86.regsOwn rb25 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr copy_tlsAtomId⌝ ∗ X86.regsOwn rb26 ∗ X86.retSlot rsp2 (base + 0x159#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x154#64)
      (disp := (X86.Obj.word32OfBytesLE [cpb0, cpb1, cpb2, cpb3] 0).signExtend 64)
      (bs := [0xe8#8, cpb0, cpb1, cpb2, cpb3]) (rb := rb25) (hext _) (by simp) (by simp)
      (decode_callRel_5 cpb0 cpb1 cpb2 cpb3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h25sp, hr2, bv64_add_ofNat, hTgtCopy] at h; simpa [rb26, X86.retSlot] using h
  refine step_bind hc154 hs154 (by sep_perm) ?_
  have hCopy := copy_tls_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault) hpl
    rb26 (base + 0x159#64) (cap - 8 - 8) hAlign2 h25df (by change 40 ≤ _; omega)
  have h26sp : rb26.readReg64 .rsp = rsp2 := by simp only [rb26, readReg64_writeReg64_self]
  rw [h26sp] at hCopy
  dsimp only [copyTlsFnSpec, x86V4Arch, x86V4ArchWith, tlsRes] at hCopy
  rw [show readCallConvArgs sysv6Cc rb26 =
      [.int .w64 (rb26.readReg64 .rdi), .int .w64 (rb26.readReg64 .rsi),
       .int .w64 (rb26.readReg64 .rdx), .int .w64 (rb26.readReg64 .rcx),
       .int .w64 (rb26.readReg64 .r8), .int .w64 (rb26.readReg64 .r9)] from readCallConvArgs_sysv6 rb26] at hCopy
  dsimp only at hCopy
  have hCopyPre : X86.emp ⊢ ⌜rb26.readReg64 .rdi = bTls⌝ := X86.pure_intro (by
    simp only [rb26, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h25di, bTls])
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq
      (X86.Entails.trans (by sep_perm :
          _ ⊢ ((CodeAtomLoaded copy_tlsAtom pl ∗ X86.emp ∗ X86.emp ∗ X86.regsOwn rb26 ∗
            X86.retSlot rsp2 (base + 0x159#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
            (X86.emp ∗ X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
              X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64 ∗
              X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
              X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
              X86.ptsToU64 bTls .full 0#64 ∗ X86.ptsToU64 (tp + 8#64) .full 0#64)) ∗ _))
        (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hCopyPre)))))))))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hCopy)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb27 : X86Regs, ⌜SysvPreserved sysv6Cc rb26 rb27⌝ ∗ X86.regsOwn rb27 ∗
        X86.retSlot rsp2 (base + 0x159#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        ⌜readCallConvRets sysv6Cc rb27 = [.int .w64 tp]⌝) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb27 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜SysvPreserved sysv6Cc rb26 rb27⌝ ∗ ⌜readCallConvRets sysv6Cc rb27 = [.int .w64 tp]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres27 => ?_
  refine X86.reaches_pure_elim fun hret27 => ?_
  have h27ax : rb27.readReg64 .rax = tp := by
    dsimp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hret27
    injection hret27 with h1; injection h1
  have h27sp : rb27.readReg64 .rsp = rsp1 := by
    have h := hpres27.1; change rb27.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; exact BitVec.sub_add_cancel _ _
  have h27df : rb27.rflags.df = false := hpres27.2.1.trans h25df
  refine reclaim_pushed_slot (rsp := rsp1) (v := base + 0x159#64) (cap := cap - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; rw [hr2]; sep_perm) ?_
  -- 0x159: mov rdi, rax (= tp)
  let rb28 := rb27.writeReg64 .rdi tp
  have hs159 : X86.Reaches cfg (base + 0x159#64)
      (X86.codeAt (base + 0x159#64) [0x48#8, 0x89#8, 0xc7#8] ∗ X86.regsOwn rb27)
      (fun pc' => ⌜pc' = base + 0x15c#64⌝ ∗ X86.regsOwn rb28) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x159#64) (bs := [0x48#8, 0x89#8, 0xc7#8])
      (dst := .rdi) (src := .rax) (rb := rb27) (hext _) (by decide) (by decide) (by decide)
    rw [h27ax] at h; simpa [rb28, bv64_add_ofNat] using h
  refine step_bind hc159 hs159 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  -- 0x15c: call __init_tp(tp)
  let rb29 := rb28.writeReg64 .rsp rsp2
  have hs15c : X86.Reaches cfg (base + 0x15c#64)
      (X86.codeAt (base + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3] ∗ X86.regsOwn rb28 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr init_tpAtomId⌝ ∗ X86.regsOwn rb29 ∗ X86.retSlot rsp2 (base + 0x161#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x15c#64)
      (disp := (X86.Obj.word32OfBytesLE [tpb0, tpb1, tpb2, tpb3] 0).signExtend 64)
      (bs := [0xe8#8, tpb0, tpb1, tpb2, tpb3]) (rb := rb28) (hext _) (by simp) (by simp)
      (decode_callRel_5 tpb0 tpb1 tpb2 tpb3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h28sp : rb28.readReg64 .rsp = rsp1 := by
      simp only [rb28, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h27sp]
    rw [h28sp, hr2, bv64_add_ofNat, hTgtTp] at h; simpa [rb29, X86.retSlot] using h
  refine step_bind hc15c hs15c (by sep_perm) ?_
  have hTpVa : tp.toNat < X86.X86_USER_VA_LIMIT.toNat := by
    have hlt := hpl.builtin_tls_va
    have hlim : X86.X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    change (pl.atomAddr builtin_tlsAtomId + 0x18#64).toNat < X86.X86_USER_VA_LIMIT.toNat
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hTp := init_tp_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault) hpl tp oldFs sysinfoVal
    rb29 (base + 0x161#64) (cap - 8 - 8) hAlign2 h27df (by change 16 ≤ _; omega)
  have h29sp : rb29.readReg64 .rsp = rsp2 := by simp only [rb29, readReg64_writeReg64_self]
  rw [h29sp] at hTp
  dsimp only [initTpFnSpec, x86V4Arch, x86V4ArchWith, tlsRes] at hTp
  rw [show readCallConvArgs sysv6Cc rb29 =
      [.int .w64 (rb29.readReg64 .rdi), .int .w64 (rb29.readReg64 .rsi),
       .int .w64 (rb29.readReg64 .rdx), .int .w64 (rb29.readReg64 .rcx),
       .int .w64 (rb29.readReg64 .r8), .int .w64 (rb29.readReg64 .r9)] from readCallConvArgs_sysv6 rb29] at hTp
  dsimp only at hTp
  have hTpPre : X86.emp ⊢ ⌜rb29.readReg64 .rdi = tp ∧ tp.toNat < X86.X86_USER_VA_LIMIT.toNat⌝ :=
    X86.pure_intro ⟨by simp only [rb29, rb28, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
      ne_eq, reduceCtorEq, not_false_eq_true], hTpVa⟩
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq
      (X86.Entails.trans (by sep_perm :
          _ ⊢ (((CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl) ∗ X86.emp ∗ X86.emp ∗
            X86.regsOwn rb29 ∗ X86.retSlot rsp2 (base + 0x161#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
            (X86.emp ∗ X86.fsBaseOwn oldFs ∗
              X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
              X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
              X86.ptsToU64 tp .full 0#64 ∗
              X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8))) ∗ _))
        (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hTpPre)))))))))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hTp)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb30 : X86Regs, ⌜SysvPreserved sysv6Cc rb29 rb30⌝ ∗ X86.regsOwn rb30 ∗
        X86.retSlot rsp2 (base + 0x161#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        ⌜readCallConvRets sysv6Cc rb30 = [.int .w64 0#64]⌝ ∗ X86.fsBaseOwn tp ∗ ErrnoOwn tp) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb30 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜SysvPreserved sysv6Cc rb29 rb30⌝ ∗ ⌜readCallConvRets sysv6Cc rb30 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres30 => ?_
  refine X86.reaches_pure_elim fun hret30 => ?_
  have h30ax : rb30.readReg64 .rax = 0#64 := by
    dsimp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hret30
    injection hret30 with h1; injection h1
  have h30sp : rb30.readReg64 .rsp = rsp1 := by
    have h := hpres30.1; change rb30.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; exact BitVec.sub_add_cancel _ _
  have h30df : rb30.rflags.df = false := hpres30.2.1.trans h27df
  refine reclaim_pushed_slot (rsp := rsp1) (v := base + 0x161#64) (cap := cap - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; rw [hr2]; sep_perm) ?_
  -- 0x161: test eax, eax (= 0)
  refine step_bind_exists_pure hc161 (step_test_reg32_self (cfg := cfg) (pc := base + 0x161#64)
    (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rb30) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb31 hag31 => ?_
  have hr31 : ∀ r, rb31.readReg64 r = rb30.readReg64 r := fun r => agreeExcept_af_regs hag31 r
  have h31df : rb31.rflags.df = false := by
    have h := agreeExcept_af_df hag31; simp only [rflags_df_setRFlags, computeLogicFlags] at h; exact h.trans h30df
  have hjs31 : evalCond .s rb31.rflags = false := by
    have hsf := agreeExcept_af_sf hag31; dsimp only [evalCond]; rw [hsf]
    simp only [X86Regs.setRFlags, computeLogicFlags, h30ax]; decide
  -- 0x163: js 0x184 (not taken)
  have hs163 : X86.Reaches cfg (base + 0x163#64)
      (X86.codeAt (base + 0x163#64) [0x78#8, 0x1f#8] ∗ X86.regsOwn rb31)
      (fun pc' => ⌜pc' = base + 0x165#64⌝ ∗ X86.regsOwn rb31) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x163#64) (disp := 0x1f#64)
      (bs := [0x78#8, 0x1f#8]) (cc := .s) (rb := rb31) (hext _) (by decide) (by decide) (by decide)
    simpa [hjs31, bv64_add_ofNat] using h
  rw [bv64_add_ofNat]
  refine step_bind_c hc163 hs163 (by sep_perm) ?_
  -- 0x165: add rsp, 8
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  let rb32 := (rb31.writeReg64 .rsp rsp).setRFlags (computeAdd .Q64 rsp1 8#64 false false).2
  have hs165 : X86.Reaches cfg (base + 0x165#64)
      (X86.codeAt (base + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb31)
      (fun pc' => ⌜pc' = base + 0x169#64⌝ ∗ X86.regsOwn rb32) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x165#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb31)
      (hext _) (by decide) (by decide) (by decide)
    have h31sp : rb31.readReg64 .rsp = rsp1 := (hr31 .rsp).trans h30sp
    rw [h31sp, hrsp10, h31df] at h; simpa [rb32, bv64_add_ofNat] using h
  refine step_bind_c hc165 hs165 (by sep_perm) ?_
  refine join_uninit_slot (rsp := rsp) (cap := cap) (by omega) h264 (by sep_perm) ?_
  -- 0x169: ret
  let rb33 := rb32.writeReg64 .rsp (rsp + 8#64)
  have hret : X86.Reaches cfg (base + 0x169#64)
      (X86.codeAt (base + 0x169#64) [0xc3#8] ∗ X86.regsOwn rb32 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb33 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x169#64) (retAddr := retAddr) (rb := rb32)
      (q := .full) (hext _)
    have h32sp : rb32.readReg64 .rsp = rsp := by
      simp only [rb32, readReg64_setRFlags_tc, readReg64_writeReg64_self]
    dsimp only [X86.retSlot] at h ⊢; rw [h32sp] at h; exact h
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc169 hret))
  have hGpr : ∀ {r1 r2 : X86Regs}, SysvPreserved sysv6Cc r1 r2 →
      ∀ (r : Reg64), X86Loc.gpr r ∈ x86PreservedLocs → r2.readReg64 r = r1.readReg64 r := by
    intro r1 r2 hp r hr
    have heq := hp.2.2 (.gpr r) hr
    simp only [x86LocEnv] at heq; injection heq
  have hCalleeSaved : ∀ (r : Reg64), X86Loc.gpr r ∈ x86PreservedLocs →
      rb33.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hmem : r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 := by
      simp only [x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> injection h with h' <;> simp [h']
    have h30 : rb30.readReg64 r = rb27.readReg64 r := by
      refine (hGpr hpres30 r hr).trans ?_
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [rb29, rb28, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have h27 : rb27.readReg64 r = rb25.readReg64 r := by
      refine (hGpr hpres27 r hr).trans ?_
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [rb26, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have h33 : rb33.readReg64 r = rb30.readReg64 r := by
      have h1 : rb33.readReg64 r = rb31.readReg64 r := by
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [rb33, rb32, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      exact h1.trans (hr31 r)
    rw [h33, h30, h27]
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h25bx
    · exact h25bp
    · exact h25_12
    · exact h25_13
    · exact h25_14
    · exact h25_15
  have hpres33 : SysvPreserved sysv6Cc rb rb33 := by
    refine sysvPreserved_of_same_calleeSaved (by
      simp only [rb33, readReg64_writeReg64_self, rsp]) ?_
      (hCalleeSaved .rbx (by simp [x86PreservedLocs]))
      (hCalleeSaved .rbp (by simp [x86PreservedLocs]))
      (hCalleeSaved .r12 (by simp [x86PreservedLocs]))
      (hCalleeSaved .r13 (by simp [x86PreservedLocs]))
      (hCalleeSaved .r14 (by simp [x86PreservedLocs]))
      (hCalleeSaved .r15 (by simp [x86PreservedLocs]))
    simp only [rb33, rb32, rflags_df_writeReg64, rflags_df_setRFlags, computeAdd_df, hdf]
  refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.emp ∗ X86.regsOwn rb33 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.fsBaseOwn tp ∗ ErrnoOwn tp) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb33)
  exact X86.sepConj_mono_left _ (X86.pure_intro hpres33)

/-- Pure step core for `0xe1..0x131` (isolated from the 18 untouched frame conjuncts). -/
private theorem bv64_e7_and_neg8 :
    (0xe7#64 &&& 0xfffffffffffffff8#64 : BitVec 64) = 0xe0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  have hlt : i < 3 ∨ 3 ≤ i := by omega
  rcases hlt with h3 | h3
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  · have hmask : (0xfffffffffffffff8#64 : BitVec 64).getLsbD i = true := by
      rw [show (0xfffffffffffffff8#64 : BitVec 64) = ~~~7#64 from rfl]
      simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      have h7 : (7#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : (7#64 : BitVec 64).toNat < 2 ^ 3)
            (Nat.pow_le_pow_right (by decide) h3))
      rw [h7]; rfl
    rw [hmask, Bool.and_true]
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (0xe7 : Nat) / 2 ^ i = 0xe0 / 2 ^ i := by
      have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
        have h : 2 ^ (3 + (i - 3)) = 8 * 2 ^ (i - 3) := by rw [Nat.pow_add]
        rwa [show 3 + (i - 3) = i by omega] at h
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [hdiv]

private theorem init_tls_post_and_part1
    {cfg : RunCfg} {base mTls : BitVec 64}
    {rb rb17 : X86Regs} {slice : List (BitVec 8)}
    {m18b0 m18b1 m18b2 m18b3 m28b0 m28b1 m28b2 m28b3 m20b0 m20b1 m20b2 m20b3 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h17s : rb17.readReg64 .rsi = 0#64)
    (h17d : rb17.readReg64 .rdx = 0#64)
    (h17a : rb17.readReg64 .rax = 0#64)
    (h17sp : rb17.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h17df : rb17.rflags.df = false)
    (h17bx : rb17.readReg64 .rbx = rb.readReg64 .rbx)
    (h17bp : rb17.readReg64 .rbp = rb.readReg64 .rbp)
    (h17_12 : rb17.readReg64 .r12 = rb.readReg64 .r12)
    (h17_13 : rb17.readReg64 .r13 = rb.readReg64 .r13)
    (h17_14 : rb17.readReg64 .r14 = rb.readReg64 .r14)
    (h17_15 : rb17.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtMt18w : (base + BitVec.ofNat 64 0xeb) + (X86.Obj.word32OfBytesLE [m18b0, m18b1, m18b2, m18b3] 0).signExtend 64 = mTls + 0x18#64)
    (hTgtMt28w : (base + BitVec.ofNat 64 0xf2) + (X86.Obj.word32OfBytesLE [m28b0, m28b1, m28b2, m28b3] 0).signExtend 64 = mTls + 0x28#64)
    (hTgtMt20w : (base + BitVec.ofNat 64 0x103) + (X86.Obj.word32OfBytesLE [m20b0, m20b1, m20b2, m20b3] 0).signExtend 64 = mTls + 0x20#64)
    (hce1 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8])
    (hce4 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3])
    (hceb : X86.codeAt base slice ⊢ X86.codeAt (base + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3])
    (hcf2 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8])
    (hcf6 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf6#64) [0x77#8, 0x16#8])
    (hcf8 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf8#64) [0x48#8, 0xc7#8, 0x05#8, m20b0, m20b1, m20b2, m20b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc103 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x103#64) [0x41#8, 0xb9#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8])
    (hc109 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x109#64) [0xb8#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) :
    X86.Reaches cfg (base + 0xe1#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb17 ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x10e#64⌝ ∗
        ∃ₛ rb21 : X86Regs,
          ⌜rb21.readReg64 .rsi = 0#64 ∧
           rb21.readReg64 .r9 = 0xe7#64 ∧
           rb21.readReg64 .rax = 8#64 ∧
           rb21.rflags.df = false ∧
           rb21.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
           rb21.readReg64 .rbx = rb.readReg64 .rbx ∧
           rb21.readReg64 .rbp = rb.readReg64 .rbp ∧
           rb21.readReg64 .r12 = rb.readReg64 .r12 ∧
           rb21.readReg64 .r13 = rb.readReg64 .r13 ∧
           rb21.readReg64 .r14 = rb.readReg64 .r14 ∧
           rb21.readReg64 .r15 = rb.readReg64 .r15⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb21) := by
  -- 0xe1: add rsi, rdx (= 0)
  let rb18 := (rb17.writeReg64 .rsi 0#64).setRFlags (computeAdd .Q64 0#64 0#64 false false).2
  have hse1 : X86.Reaches cfg (base + 0xe1#64)
      (X86.codeAt (base + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8] ∗ X86.regsOwn rb17)
      (fun pc' => ⌜pc' = base + 0xe4#64⌝ ∗ X86.regsOwn rb18) := by
    have h := step_add_reg64_reg64 (cfg := cfg) (pc := base + 0xe1#64) (bs := [0x48#8, 0x01#8, 0xd6#8])
      (dst := .rsi) (src := .rdx) (rb := rb17) (hext _) (by decide) (by decide) rfl
    rw [h17s, h17d, h17df] at h; simpa [rb18, bv64_add_ofNat] using h
  refine step_bind_c hce1 hse1 (by sep_perm) ?_
  -- 0xe4: mov [main_tls + 0x18], rsi
  have hse4 : X86.Reaches cfg (base + 0xe4#64)
      (X86.codeAt (base + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3] ∗
        X86.regsOwn rb18 ∗ X86.ptsToU64 (mTls + 0x18#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xeb#64⌝ ∗ X86.regsOwn rb18 ∗ X86.ptsToU64 (mTls + 0x18#64) .full 0#64) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0xe4#64)
      (disp := (X86.Obj.word32OfBytesLE [m18b0, m18b1, m18b2, m18b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3]) (src := .rsi) (rb := rb18) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rsi m18b0 m18b1 m18b2 m18b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h18s : rb18.readReg64 .rsi = 0#64 := by simp only [rb18, readReg64_setRFlags_tc, readReg64_writeReg64_self]
    rw [h18s, bv64_add_ofNat, hTgtMt18w] at h; exact h
  refine step_bind_c hce4 hse4 (by sep_perm) ?_
  -- 0xeb: mov [main_tls + 0x28], rsi
  have hseb : X86.Reaches cfg (base + 0xeb#64)
      (X86.codeAt (base + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3] ∗
        X86.regsOwn rb18 ∗ X86.ptsToU64 (mTls + 0x28#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xf2#64⌝ ∗ X86.regsOwn rb18 ∗ X86.ptsToU64 (mTls + 0x28#64) .full 0#64) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0xeb#64)
      (disp := (X86.Obj.word32OfBytesLE [m28b0, m28b1, m28b2, m28b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3]) (src := .rsi) (rb := rb18) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rsi m28b0 m28b1 m28b2 m28b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h18s : rb18.readReg64 .rsi = 0#64 := by simp only [rb18, readReg64_setRFlags_tc, readReg64_writeReg64_self]
    rw [h18s, bv64_add_ofNat, hTgtMt28w] at h; exact h
  refine step_bind_c hceb hseb (by sep_perm) ?_
  -- 0xf2: cmp rax, 7 (rax = 0)
  have h18df : rb18.rflags.df = false := by simp only [rb18, rflags_df_setRFlags, computeAdd_df]
  let rb19 := rb18.setRFlags (computeSub .Q64 0#64 7#64 false false).2
  have hsf2 : X86.Reaches cfg (base + 0xf2#64)
      (X86.codeAt (base + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8] ∗ X86.regsOwn rb18)
      (fun pc' => ⌜pc' = base + 0xf6#64⌝ ∗ X86.regsOwn rb19) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0xf2#64) (imm := 7#64)
      (bs := [0x48#8, 0x83#8, 0xf8#8, 0x07#8]) (r := .rax) (rb := rb18)
      (hext _) (by decide) (by decide) rfl
    have h18a : rb18.readReg64 .rax = 0#64 := by
      simp only [rb18, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17a]
    rw [h18a, h18df] at h; simpa [rb19, bv64_add_ofNat] using h
  refine step_bind_c hcf2 hsf2 (by sep_perm) ?_
  -- 0xf6: ja 0x10e (not taken)
  have hja19 : evalCond .a rb19.rflags = false := by
    change evalCond .a (computeSub .Q64 0#64 7#64 false false).2 = false
    rw [evalCond_ja_subFlags]; decide
  have hsf6 : X86.Reaches cfg (base + 0xf6#64)
      (X86.codeAt (base + 0xf6#64) [0x77#8, 0x16#8] ∗ X86.regsOwn rb19)
      (fun pc' => ⌜pc' = base + 0xf8#64⌝ ∗ X86.regsOwn rb19) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0xf6#64) (disp := 0x16#64)
      (bs := [0x77#8, 0x16#8]) (cc := .a) (rb := rb19) (hext _) (by decide) (by decide) rfl
    simpa [hja19, bv64_add_ofNat] using h
  refine step_bind_c hcf6 hsf6 (by sep_perm) ?_
  -- 0xf8: movq $8, [main_tls + 0x20]
  have hsf8 : X86.Reaches cfg (base + 0xf8#64)
      (X86.codeAt (base + 0xf8#64) [0x48#8, 0xc7#8, 0x05#8, m20b0, m20b1, m20b2, m20b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb19 ∗ X86.ptsToU64 (mTls + 0x20#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x103#64⌝ ∗ X86.regsOwn rb19 ∗ X86.ptsToU64 (mTls + 0x20#64) .full 8#64) := by
    have h := step_mov_mem64_imm_rip_ptsTo (cfg := cfg) (pc := base + 0xf8#64)
      (disp := (X86.Obj.word32OfBytesLE [m20b0, m20b1, m20b2, m20b3] 0).signExtend 64)
      (imm := 8#64) (bs := [0x48#8, 0xc7#8, 0x05#8, m20b0, m20b1, m20b2, m20b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
      (rb := rb19) (vOld := 0#64) (hext _) (by simp) (by simp) (decode_mov_rip_imm64 m20b0 m20b1 m20b2 m20b3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtMt20w] at h; exact h
  refine step_bind_c hcf8 hsf8 (by sep_perm) ?_
  -- 0x103: mov r9d, 0xe7
  let rb20 := rb19.writeReg64 .r9 0xe7#64
  have hs103 : X86.Reaches cfg (base + 0x103#64)
      (X86.codeAt (base + 0x103#64) [0x41#8, 0xb9#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb19)
      (fun pc' => ⌜pc' = base + 0x109#64⌝ ∗ X86.regsOwn rb20) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x103#64) (imm := 0xe7#64)
      (bs := [0x41#8, 0xb9#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r9) (rb := rb19)
      (hext _) (by decide) (by decide) rfl
    simpa [rb20, bv64_add_ofNat] using h
  refine step_bind_c hc103 hs103 (by sep_perm) ?_
  -- 0x109: mov eax, 8
  let rb21 := rb20.writeReg64 .rax 8#64
  have hs109 : X86.Reaches cfg (base + 0x109#64)
      (X86.codeAt (base + 0x109#64) [0xb8#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb20)
      (fun pc' => ⌜pc' = base + 0x10e#64⌝ ∗ X86.regsOwn rb21) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x109#64) (imm := 8#64)
      (bs := [0xb8#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb20)
      (hext _) (by decide) (by decide) rfl
    simpa [rb21, bv64_add_ofNat] using h
  refine step_bind_c hc109 hs109 (by sep_perm) ?_
  have hinv : rb21.readReg64 .rsi = 0#64 ∧ rb21.readReg64 .r9 = 0xe7#64 ∧
      rb21.readReg64 .rax = 8#64 ∧ rb21.rflags.df = false ∧
      rb21.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
      rb21.readReg64 .rbx = rb.readReg64 .rbx ∧ rb21.readReg64 .rbp = rb.readReg64 .rbp ∧
      rb21.readReg64 .r12 = rb.readReg64 .r12 ∧ rb21.readReg64 .r13 = rb.readReg64 .r13 ∧
      rb21.readReg64 .r14 = rb.readReg64 .r14 ∧ rb21.readReg64 .r15 = rb.readReg64 .r15 :=
    ⟨by simp only [rb21, rb20, rb19, rb18, readReg64_setRFlags_tc, readReg64_writeReg64_self,
          readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
     by simp only [rb21, rb20, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
     by simp only [rb21, readReg64_writeReg64_self],
     by simp only [rb21, rb20, rb19, rflags_df_writeReg64, rflags_df_setRFlags, computeSub_df],
     by simp only [rb21, rb20, rb19, rb18, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17sp],
     by simp only [rb21, rb20, rb19, rb18, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17bx],
     by simp only [rb21, rb20, rb19, rb18, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17bp],
     by simp only [rb21, rb20, rb19, rb18, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17_12],
     by simp only [rb21, rb20, rb19, rb18, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17_13],
     by simp only [rb21, rb20, rb19, rb18, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17_14],
     by simp only [rb21, rb20, rb19, rb18, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17_15]⟩
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl cfg _ _)
  refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb21) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb21)
  exact X86.pure_sepConj_intro_left hinv X86.Entails.rfl

private theorem init_tls_post_and_part2
    {cfg : RunCfg} {base libcBase bTls : BitVec 64}
    {rb rb21 : X86Regs} {slice : List (BitVec 8)}
    {l20b0 l20b1 l20b2 l20b3 btb0 btb1 btb2 btb3 l18b0 l18b1 l18b2 l18b3 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h21s : rb21.readReg64 .rsi = 0#64)
    (h21r9 : rb21.readReg64 .r9 = 0xe7#64)
    (h21a : rb21.readReg64 .rax = 8#64)
    (h21df : rb21.rflags.df = false)
    (h21sp : rb21.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h21bx : rb21.readReg64 .rbx = rb.readReg64 .rbx)
    (h21bp : rb21.readReg64 .rbp = rb.readReg64 .rbp)
    (h21_12 : rb21.readReg64 .r12 = rb.readReg64 .r12)
    (h21_13 : rb21.readReg64 .r13 = rb.readReg64 .r13)
    (h21_14 : rb21.readReg64 .r14 = rb.readReg64 .r14)
    (h21_15 : rb21.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtLibc20 : (base + BitVec.ofNat 64 0x118) + (X86.Obj.word32OfBytesLE [l20b0, l20b1, l20b2, l20b3] 0).signExtend 64 = libcBase + 0x20#64)
    (hTgtBt : (base + BitVec.ofNat 64 0x11f) + (X86.Obj.word32OfBytesLE [btb0, btb1, btb2, btb3] 0).signExtend 64 = bTls)
    (hTgtLibc18 : (base + BitVec.ofNat 64 0x12a) + (X86.Obj.word32OfBytesLE [l18b0, l18b1, l18b2, l18b3] 0).signExtend 64 = libcBase + 0x18#64)
    (hc10e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8])
    (hc111 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3])
    (hc118 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3])
    (hc11f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11f#64) [0x48#8, 0x83#8, 0xe6#8, 0xf8#8])
    (hc123 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3])
    (hc12a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8])
    (hc131 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x131#64) [0x76#8, 0x21#8]) :
    X86.Reaches cfg (base + 0x10e#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb21 ∗
        X86.ptsToU64 (libcBase + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (libcBase + 0x20#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x154#64⌝ ∗
        ∃ₛ rb25 : X86Regs,
          ⌜rb25.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
           rb25.readReg64 .rdi = bTls ∧
           rb25.rflags.df = false ∧
           rb25.readReg64 .rbx = rb.readReg64 .rbx ∧
           rb25.readReg64 .rbp = rb.readReg64 .rbp ∧
           rb25.readReg64 .r12 = rb.readReg64 .r12 ∧
           rb25.readReg64 .r13 = rb.readReg64 .r13 ∧
           rb25.readReg64 .r14 = rb.readReg64 .r14 ∧
           rb25.readReg64 .r15 = rb.readReg64 .r15⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb25 ∗
          X86.ptsToU64 (libcBase + 0x18#64) .full 0xe0#64 ∗
          X86.ptsToU64 (libcBase + 0x20#64) .full 8#64) := by
  -- 0x10e: add rsi, r9 (0 + 0xe7 = 0xe7)
  let rb22 := (rb21.writeReg64 .rsi 0xe7#64).setRFlags (computeAdd .Q64 0#64 0xe7#64 false false).2
  have hs10e : X86.Reaches cfg (base + 0x10e#64)
      (X86.codeAt (base + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8] ∗ X86.regsOwn rb21)
      (fun pc' => ⌜pc' = base + 0x111#64⌝ ∗ X86.regsOwn rb22) := by
    have h := step_add_reg64_reg64 (cfg := cfg) (pc := base + 0x10e#64) (bs := [0x4c#8, 0x01#8, 0xce#8])
      (dst := .rsi) (src := .r9) (rb := rb21) (hext _) (by decide) (by decide) rfl
    dsimp only at h; rw [h21s, h21r9, h21df] at h; simpa [rb22, bv64_add_ofNat] using h
  refine step_bind_c hc10e hs10e (by sep_perm) ?_
  -- 0x111: mov [__libc + 0x20], rax (= 8)
  have hs111 : X86.Reaches cfg (base + 0x111#64)
      (X86.codeAt (base + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3] ∗
        X86.regsOwn rb22 ∗ X86.ptsToU64 (libcBase + 0x20#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x118#64⌝ ∗ X86.regsOwn rb22 ∗
        X86.ptsToU64 (libcBase + 0x20#64) .full 8#64) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0x111#64)
      (disp := (X86.Obj.word32OfBytesLE [l20b0, l20b1, l20b2, l20b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3]) (src := .rax) (rb := rb22) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rax l20b0 l20b1 l20b2 l20b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h22a : rb22.readReg64 .rax = 8#64 := by
      simp only [rb22, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, h21a]
    rw [h22a, bv64_add_ofNat, hTgtLibc20] at h; exact h
  refine step_bind_c hc111 hs111 (by sep_perm) ?_
  -- 0x118: lea rdi, [builtin_tls]
  let rb23 := rb22.writeReg64 .rdi bTls
  have hs118 : X86.Reaches cfg (base + 0x118#64)
      (X86.codeAt (base + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3] ∗ X86.regsOwn rb22)
      (fun pc' => ⌜pc' = base + 0x11f#64⌝ ∗ X86.regsOwn rb23) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 0x118#64)
      (disp := (X86.Obj.word32OfBytesLE [btb0, btb1, btb2, btb3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3]) (dst := .rdi) (rb := rb22)
      (hext _) (by simp) (by simp) (decode_lea_rdi_rip btb0 btb1 btb2 btb3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtBt] at h; simpa [rb23] using h
  refine step_bind_c hc118 hs118 (by sep_perm) ?_
  -- 0x11f: and rsi, -8 (0xe7 &&& -8 = 0xe0)
  refine step_bind_exists_pure_c hc11f (step_and_reg64_imm (cfg := cfg) (pc := base + 0x11f#64)
    (imm := 0xfffffffffffffff8#64) (bs := [0x48#8, 0x83#8, 0xe6#8, 0xf8#8]) (r := .rsi) (rb := rb23)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb24 hag24 => ?_
  have hr24 : ∀ r, rb24.readReg64 r = (rb23.writeReg64 .rsi 0xe0#64).readReg64 r := by
    intro r
    have h := agreeExcept_af_regs hag24 r
    have h23s : rb23.readReg64 .rsi = 0xe7#64 := by
      simp only [rb23, rb22, readReg64_setRFlags_tc, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true]
    rw [readReg64_setRFlags_tc, h23s, bv64_e7_and_neg8] at h; exact h
  have h24df : rb24.rflags.df = false := by
    have h := agreeExcept_af_df hag24
    simp only [rflags_df_setRFlags, computeLogicFlags] at h
    rw [h]; simp only [rb23, rb22, rflags_df_writeReg64, rflags_df_setRFlags, computeAdd_df]
  -- 0x123: mov [__libc + 0x18], rsi (= 0xe0)
  have hs123 : X86.Reaches cfg (base + 0x123#64)
      (X86.codeAt (base + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3] ∗
        X86.regsOwn rb24 ∗ X86.ptsToU64 (libcBase + 0x18#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x12a#64⌝ ∗ X86.regsOwn rb24 ∗
        X86.ptsToU64 (libcBase + 0x18#64) .full 0xe0#64) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0x123#64)
      (disp := (X86.Obj.word32OfBytesLE [l18b0, l18b1, l18b2, l18b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3]) (src := .rsi) (rb := rb24) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rsi l18b0 l18b1 l18b2 l18b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h24s : rb24.readReg64 .rsi = 0xe0#64 := by rw [hr24 .rsi]; simp only [readReg64_writeReg64_self]
    rw [h24s, bv64_add_ofNat, hTgtLibc18] at h; exact h
  rw [bv64_add_ofNat]
  refine step_bind_c hc123 hs123 (by sep_perm) ?_
  -- 0x12a: cmp rsi, 0x150 (0xe0 ≤ 0x150)
  let rb25 := rb24.setRFlags (computeSub .Q64 0xe0#64 0x150#64 false false).2
  have hs12a : X86.Reaches cfg (base + 0x12a#64)
      (X86.codeAt (base + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb24)
      (fun pc' => ⌜pc' = base + 0x131#64⌝ ∗ X86.regsOwn rb25) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x12a#64) (imm := 0x150#64)
      (bs := [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8]) (r := .rsi) (rb := rb24)
      (hext _) (by decide) (by decide) rfl
    have h24s : rb24.readReg64 .rsi = 0xe0#64 := by rw [hr24 .rsi]; simp only [readReg64_writeReg64_self]
    rw [h24s, h24df] at h; simpa [rb25, bv64_add_ofNat] using h
  refine step_bind_c hc12a hs12a (by sep_perm) ?_
  -- 0x131: jbe 0x154 (taken)
  have hjbe25 : evalCond .be rb25.rflags = true := by
    change evalCond .be (computeSub .Q64 0xe0#64 0x150#64 false false).2 = true
    rw [evalCond_jbe_subFlags]; decide
  have hs131 : X86.Reaches cfg (base + 0x131#64)
      (X86.codeAt (base + 0x131#64) [0x76#8, 0x21#8] ∗ X86.regsOwn rb25)
      (fun pc' => ⌜pc' = base + 0x154#64⌝ ∗ X86.regsOwn rb25) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x131#64) (disp := 0x21#64)
      (bs := [0x76#8, 0x21#8]) (cc := .be) (rb := rb25) (hext _) (by decide) (by decide) rfl
    have hpc : base + 0x131#64 + 2#64 + 0x21#64 = base + 0x154#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
    simpa [hjbe25, hpc] using h
  refine step_bind_c hc131 hs131 (by sep_perm) ?_
  have hinv : rb25.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
      rb25.readReg64 .rdi = bTls ∧ rb25.rflags.df = false ∧
      rb25.readReg64 .rbx = rb.readReg64 .rbx ∧ rb25.readReg64 .rbp = rb.readReg64 .rbp ∧
      rb25.readReg64 .r12 = rb.readReg64 .r12 ∧ rb25.readReg64 .r13 = rb.readReg64 .r13 ∧
      rb25.readReg64 .r14 = rb.readReg64 .r14 ∧ rb25.readReg64 .r15 = rb.readReg64 .r15 :=
    ⟨by simp only [rb25, readReg64_setRFlags_tc, hr24, rb23, rb22,
          readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h21sp],
     by simp only [rb25, readReg64_setRFlags_tc, hr24, rb23, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
          ne_eq, reduceCtorEq, not_false_eq_true],
     by simp only [rb25, rflags_df_setRFlags, computeSub_df],
     by simp only [rb25, readReg64_setRFlags_tc, hr24, rb23, rb22,
          readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h21bx],
     by simp only [rb25, readReg64_setRFlags_tc, hr24, rb23, rb22,
          readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h21bp],
     by simp only [rb25, readReg64_setRFlags_tc, hr24, rb23, rb22,
          readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h21_12],
     by simp only [rb25, readReg64_setRFlags_tc, hr24, rb23, rb22,
          readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h21_13],
     by simp only [rb25, readReg64_setRFlags_tc, hr24, rb23, rb22,
          readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h21_14],
     by simp only [rb25, readReg64_setRFlags_tc, hr24, rb23, rb22,
          readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h21_15]⟩
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl cfg _ _)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb25 ∗
        X86.ptsToU64 (libcBase + 0x18#64) .full 0xe0#64 ∗
        X86.ptsToU64 (libcBase + 0x20#64) .full 8#64) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb25)
  exact X86.pure_sepConj_intro_left hinv X86.Entails.rfl

private theorem init_tls_post_and_steps
    {cfg : RunCfg} {base mTls libcBase bTls : BitVec 64}
    {rb rb17 : X86Regs} {slice : List (BitVec 8)}
    {m18b0 m18b1 m18b2 m18b3 m28b0 m28b1 m28b2 m28b3 m20b0 m20b1 m20b2 m20b3
     l20b0 l20b1 l20b2 l20b3 btb0 btb1 btb2 btb3 l18b0 l18b1 l18b2 l18b3 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h17s : rb17.readReg64 .rsi = 0#64)
    (h17d : rb17.readReg64 .rdx = 0#64)
    (h17a : rb17.readReg64 .rax = 0#64)
    (h17sp : rb17.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h17df : rb17.rflags.df = false)
    (h17bx : rb17.readReg64 .rbx = rb.readReg64 .rbx)
    (h17bp : rb17.readReg64 .rbp = rb.readReg64 .rbp)
    (h17_12 : rb17.readReg64 .r12 = rb.readReg64 .r12)
    (h17_13 : rb17.readReg64 .r13 = rb.readReg64 .r13)
    (h17_14 : rb17.readReg64 .r14 = rb.readReg64 .r14)
    (h17_15 : rb17.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtMt18w : (base + BitVec.ofNat 64 0xeb) + (X86.Obj.word32OfBytesLE [m18b0, m18b1, m18b2, m18b3] 0).signExtend 64 = mTls + 0x18#64)
    (hTgtMt28w : (base + BitVec.ofNat 64 0xf2) + (X86.Obj.word32OfBytesLE [m28b0, m28b1, m28b2, m28b3] 0).signExtend 64 = mTls + 0x28#64)
    (hTgtMt20w : (base + BitVec.ofNat 64 0x103) + (X86.Obj.word32OfBytesLE [m20b0, m20b1, m20b2, m20b3] 0).signExtend 64 = mTls + 0x20#64)
    (hTgtLibc20 : (base + BitVec.ofNat 64 0x118) + (X86.Obj.word32OfBytesLE [l20b0, l20b1, l20b2, l20b3] 0).signExtend 64 = libcBase + 0x20#64)
    (hTgtBt : (base + BitVec.ofNat 64 0x11f) + (X86.Obj.word32OfBytesLE [btb0, btb1, btb2, btb3] 0).signExtend 64 = bTls)
    (hTgtLibc18 : (base + BitVec.ofNat 64 0x12a) + (X86.Obj.word32OfBytesLE [l18b0, l18b1, l18b2, l18b3] 0).signExtend 64 = libcBase + 0x18#64)
    (hce1 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8])
    (hce4 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3])
    (hceb : X86.codeAt base slice ⊢ X86.codeAt (base + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3])
    (hcf2 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8])
    (hcf6 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf6#64) [0x77#8, 0x16#8])
    (hcf8 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf8#64) [0x48#8, 0xc7#8, 0x05#8, m20b0, m20b1, m20b2, m20b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc103 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x103#64) [0x41#8, 0xb9#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8])
    (hc109 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x109#64) [0xb8#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc10e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8])
    (hc111 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3])
    (hc118 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3])
    (hc11f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11f#64) [0x48#8, 0x83#8, 0xe6#8, 0xf8#8])
    (hc123 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3])
    (hc12a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8])
    (hc131 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x131#64) [0x76#8, 0x21#8]) :
    X86.Reaches cfg (base + 0xe1#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb17 ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 (libcBase + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (libcBase + 0x20#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x154#64⌝ ∗
        ∃ₛ rb25 : X86Regs,
          ⌜rb25.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
           rb25.readReg64 .rdi = bTls ∧
           rb25.rflags.df = false ∧
           rb25.readReg64 .rbx = rb.readReg64 .rbx ∧
           rb25.readReg64 .rbp = rb.readReg64 .rbp ∧
           rb25.readReg64 .r12 = rb.readReg64 .r12 ∧
           rb25.readReg64 .r13 = rb.readReg64 .r13 ∧
           rb25.readReg64 .r14 = rb.readReg64 .r14 ∧
           rb25.readReg64 .r15 = rb.readReg64 .r15⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb25 ∗
          X86.ptsToU64 (libcBase + 0x18#64) .full 0xe0#64 ∗
          X86.ptsToU64 (libcBase + 0x20#64) .full 8#64) := by
  have hp1 := init_tls_post_and_part1 hext h17s h17d h17a h17sp h17df h17bx h17bp h17_12 h17_13 h17_14 h17_15
    hTgtMt18w hTgtMt28w hTgtMt20w hce1 hce4 hceb hcf2 hcf6 hcf8 hc103 hc109
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hp1)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb21 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨h21s, h21r9, h21a, h21df, h21sp, h21bx, h21bp, h21_12, h21_13, h21_14, h21_15⟩ => ?_
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb21 ∗
        X86.ptsToU64 (libcBase + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (libcBase + 0x20#64) .full 0#64) ∗ _)) (X86.sepConj_elim_left _ _)) ?_
  exact init_tls_post_and_part2 hext h21s h21r9 h21a h21df h21sp h21bx h21bp h21_12 h21_13 h21_14 h21_15
    hTgtLibc20 hTgtBt hTgtLibc18 hc10e hc111 hc118 hc11f hc123 hc12a hc131

private theorem init_tls_post_and
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl)
    (auxBase phdrAddr : BitVec 64) (phnum : Nat)
    (oldFs sysinfoVal : BitVec 64)
    {rb rb17 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {m18b0 m18b1 m18b2 m18b3 m28b0 m28b1 m28b2 m28b3 m20b0 m20b1 m20b2 m20b3
     l20b0 l20b1 l20b2 l20b3 btb0 btb1 btb2 btb3 l18b0 l18b1 l18b2 l18b3
     cpb0 cpb1 cpb2 cpb3 tpb0 tpb1 tpb2 tpb3 : BitVec 8}
    (hdf : rb.rflags.df = false)
    (hcap : 64 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hAlign2 : ((rb.readReg64 .rsp - 8#64 - 8#64).toNat) % 16 = 8)
    (h17s : rb17.readReg64 .rsi = 0#64)
    (h17d : rb17.readReg64 .rdx = 0#64)
    (h17a : rb17.readReg64 .rax = 0#64)
    (h17sp : rb17.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h17df : rb17.rflags.df = false)
    (h17bx : rb17.readReg64 .rbx = rb.readReg64 .rbx)
    (h17bp : rb17.readReg64 .rbp = rb.readReg64 .rbp)
    (h17_12 : rb17.readReg64 .r12 = rb.readReg64 .r12)
    (h17_13 : rb17.readReg64 .r13 = rb.readReg64 .r13)
    (h17_14 : rb17.readReg64 .r14 = rb.readReg64 .r14)
    (h17_15 : rb17.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtMt18w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xeb) + (X86.Obj.word32OfBytesLE [m18b0, m18b1, m18b2, m18b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x18#64)
    (hTgtMt28w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xf2) + (X86.Obj.word32OfBytesLE [m28b0, m28b1, m28b2, m28b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x28#64)
    (hTgtMt20w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x103) + (X86.Obj.word32OfBytesLE [m20b0, m20b1, m20b2, m20b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x20#64)
    (hTgtLibc20 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x118) + (X86.Obj.word32OfBytesLE [l20b0, l20b1, l20b2, l20b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x20#64)
    (hTgtBt : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x11f) + (X86.Obj.word32OfBytesLE [btb0, btb1, btb2, btb3] 0).signExtend 64 = pl.atomAddr builtin_tlsAtomId)
    (hTgtLibc18 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x12a) + (X86.Obj.word32OfBytesLE [l18b0, l18b1, l18b2, l18b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x18#64)
    (hTgtCopy : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x159) + (X86.Obj.word32OfBytesLE [cpb0, cpb1, cpb2, cpb3] 0).signExtend 64 = pl.atomAddr copy_tlsAtomId)
    (hTgtTp : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x161) + (X86.Obj.word32OfBytesLE [tpb0, tpb1, tpb2, tpb3] 0).signExtend 64 = pl.atomAddr init_tpAtomId)
    (hce1 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8])
    (hce4 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3])
    (hceb : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3])
    (hcf2 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8])
    (hcf6 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf6#64) [0x77#8, 0x16#8])
    (hcf8 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf8#64) [0x48#8, 0xc7#8, 0x05#8, m20b0, m20b1, m20b2, m20b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc103 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x103#64) [0x41#8, 0xb9#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8])
    (hc109 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x109#64) [0xb8#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc10e : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8])
    (hc111 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3])
    (hc118 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3])
    (hc11f : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x11f#64) [0x48#8, 0x83#8, 0xe6#8, 0xf8#8])
    (hc123 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3])
    (hc12a : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8])
    (hc131 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x131#64) [0x76#8, 0x21#8])
    (hc154 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3])
    (hc159 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x159#64) [0x48#8, 0x89#8, 0xc7#8])
    (hc15c : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3])
    (hc161 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x161#64) [0x85#8, 0xc0#8])
    (hc163 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x163#64) [0x78#8, 0x1f#8])
    (hc165 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc169 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x169#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr init_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let mTls := pl.atomAddr main_tlsAtomId
    let bTls := pl.atomAddr builtin_tlsAtomId
    let tp := staticTp pl
    X86.Reaches cfg (base + 0xe1#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb17 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
          X86.fsBaseOwn tp ∗ ErrnoOwn tp) := by
  intro cfg base rsp rsp1 mTls bTls tp
  have hSteps := init_tls_post_and_steps (cfg := cfg) (base := base) (mTls := mTls)
    (libcBase := pl.symAddr "__libc") (bTls := bTls) (rb := rb) (rb17 := rb17) (slice := slice)
    (fun _ => rfl) h17s h17d h17a h17sp h17df h17bx h17bp h17_12 h17_13 h17_14 h17_15
    hTgtMt18w hTgtMt28w hTgtMt20w hTgtLibc20 hTgtBt hTgtLibc18
    hce1 hce4 hceb hcf2 hcf6 hcf8 hc103 hc109 hc10e hc111 hc118 hc11f hc123 hc12a hc131
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hSteps)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb25 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨h25sp, h25di, h25df, h25bx, h25bp, h25_12, h25_13, h25_14, h25_15⟩ => ?_
  exact X86.Reaches.mono_pre (by sep_perm)
    (init_tls_tail hpl auxBase phdrAddr phnum oldFs sysinfoVal hdf hcap hcapRsp h264 hAlign2
      h25sp h25di h25df h25bx h25bp h25_12 h25_13 h25_14 h25_15
      hTgtCopy hTgtTp hc154 hc159 hc15c hc161 hc163 hc165 hc169)

private theorem decode_add_cd :
    X86.decode [0x48#8, 0x01#8, 0xd6#8] = some (.alu .add .Q64 (.reg .rsi) (.reg .rdx), 3) := by decide

private theorem decode_lea_d0 :
    X86.decode [0x48#8, 0x8d#8, 0x48#8, 0xff#8] = some (.lea .Q64 .rcx (baseDispAddr .rax 0xffffffffffffffff#64), 4) := by decide

private theorem decode_lea_d4 :
    X86.decode [0x4c#8, 0x8d#8, 0x88#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8] = some (.lea .Q64 .r9 (baseDispAddr .rax 0xdf#64), 7) := by decide

private theorem decode_and_de :
    X86.decode [0x48#8, 0x21#8, 0xce#8] = some (.alu .and .Q64 (.reg .rsi) (.reg .rcx), 3) := by decide

private theorem init_tls_post_jmp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl)
    (auxBase phdrAddr : BitVec 64) (phnum : Nat)
    (oldFs sysinfoVal : BitVec 64)
    {rb rb12 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {m18b0 m18b1 m18b2 m18b3 m28b0 m28b1 m28b2 m28b3 m20b0 m20b1 m20b2 m20b3
     l20b0 l20b1 l20b2 l20b3 btb0 btb1 btb2 btb3 l18b0 l18b1 l18b2 l18b3
     cpb0 cpb1 cpb2 cpb3 tpb0 tpb1 tpb2 tpb3 : BitVec 8}
    (hdf : rb.rflags.df = false)
    (hcap : 64 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hAlign2 : ((rb.readReg64 .rsp - 8#64 - 8#64).toNat) % 16 = 8)
    (h12s : rb12.readReg64 .rsi = 0#64)
    (h12d : rb12.readReg64 .rdx = 0#64)
    (h12a : rb12.readReg64 .rax = 0#64)
    (h12sp : rb12.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h12df : rb12.rflags.df = false)
    (h12bx : rb12.readReg64 .rbx = rb.readReg64 .rbx)
    (h12bp : rb12.readReg64 .rbp = rb.readReg64 .rbp)
    (h12_12 : rb12.readReg64 .r12 = rb.readReg64 .r12)
    (h12_13 : rb12.readReg64 .r13 = rb.readReg64 .r13)
    (h12_14 : rb12.readReg64 .r14 = rb.readReg64 .r14)
    (h12_15 : rb12.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtMt18w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xeb) + (X86.Obj.word32OfBytesLE [m18b0, m18b1, m18b2, m18b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x18#64)
    (hTgtMt28w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xf2) + (X86.Obj.word32OfBytesLE [m28b0, m28b1, m28b2, m28b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x28#64)
    (hTgtMt20w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x103) + (X86.Obj.word32OfBytesLE [m20b0, m20b1, m20b2, m20b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x20#64)
    (hTgtLibc20 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x118) + (X86.Obj.word32OfBytesLE [l20b0, l20b1, l20b2, l20b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x20#64)
    (hTgtBt : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x11f) + (X86.Obj.word32OfBytesLE [btb0, btb1, btb2, btb3] 0).signExtend 64 = pl.atomAddr builtin_tlsAtomId)
    (hTgtLibc18 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x12a) + (X86.Obj.word32OfBytesLE [l18b0, l18b1, l18b2, l18b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x18#64)
    (hTgtCopy : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x159) + (X86.Obj.word32OfBytesLE [cpb0, cpb1, cpb2, cpb3] 0).signExtend 64 = pl.atomAddr copy_tlsAtomId)
    (hTgtTp : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x161) + (X86.Obj.word32OfBytesLE [tpb0, tpb1, tpb2, tpb3] 0).signExtend 64 = pl.atomAddr init_tpAtomId)
    (hccd : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xcd#64) [0x48#8, 0x01#8, 0xd6#8])
    (hcd0 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xd0#64) [0x48#8, 0x8d#8, 0x48#8, 0xff#8])
    (hcd4 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xd4#64) [0x4c#8, 0x8d#8, 0x88#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8])
    (hcdb : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xdb#64) [0x48#8, 0xf7#8, 0xde#8])
    (hcde : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xde#64) [0x48#8, 0x21#8, 0xce#8])
    (hce1 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8])
    (hce4 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3])
    (hceb : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3])
    (hcf2 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8])
    (hcf6 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf6#64) [0x77#8, 0x16#8])
    (hcf8 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf8#64) [0x48#8, 0xc7#8, 0x05#8, m20b0, m20b1, m20b2, m20b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc103 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x103#64) [0x41#8, 0xb9#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8])
    (hc109 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x109#64) [0xb8#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc10e : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8])
    (hc111 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3])
    (hc118 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3])
    (hc11f : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x11f#64) [0x48#8, 0x83#8, 0xe6#8, 0xf8#8])
    (hc123 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3])
    (hc12a : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8])
    (hc131 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x131#64) [0x76#8, 0x21#8])
    (hc154 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3])
    (hc159 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x159#64) [0x48#8, 0x89#8, 0xc7#8])
    (hc15c : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3])
    (hc161 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x161#64) [0x85#8, 0xc0#8])
    (hc163 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x163#64) [0x78#8, 0x1f#8])
    (hc165 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc169 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x169#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr init_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let mTls := pl.atomAddr main_tlsAtomId
    let bTls := pl.atomAddr builtin_tlsAtomId
    let tp := staticTp pl
    X86.Reaches cfg (base + 0xcd#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb12 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
          X86.fsBaseOwn tp ∗ ErrnoOwn tp) := by
  intro cfg base rsp rsp1 mTls bTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  -- 0xcd: add rsi, rdx (0 + 0 = 0)
  let rb13 := (rb12.writeReg64 .rsi 0#64).setRFlags (computeAdd .Q64 0#64 0#64 false false).2
  have hscd : X86.Reaches cfg (base + 0xcd#64)
      (X86.codeAt (base + 0xcd#64) [0x48#8, 0x01#8, 0xd6#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 0xd0#64⌝ ∗ X86.regsOwn rb13) := by
    have h := step_add_reg64_reg64 (cfg := cfg) (pc := base + 0xcd#64) (bs := [0x48#8, 0x01#8, 0xd6#8])
      (dst := .rsi) (src := .rdx) (rb := rb12) (hext _) (by decide) (by decide) decode_add_cd
    dsimp only at h; rw [h12s, h12d, h12df] at h; simpa [rb13, bv64_add_ofNat] using h
  refine step_bind_c hccd hscd (by sep_perm) ?_
  -- 0xd0: lea rcx, [rax - 1] (= -1)
  let rb14 := rb13.writeReg64 .rcx 0xffffffffffffffff#64
  have hsd0 : X86.Reaches cfg (base + 0xd0#64)
      (X86.codeAt (base + 0xd0#64) [0x48#8, 0x8d#8, 0x48#8, 0xff#8] ∗ X86.regsOwn rb13)
      (fun pc' => ⌜pc' = base + 0xd4#64⌝ ∗ X86.regsOwn rb14) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0xd0#64) (disp := 0xffffffffffffffff#64)
      (bs := [0x48#8, 0x8d#8, 0x48#8, 0xff#8]) (dst := .rcx) (base := .rax) (rb := rb13)
      (hext _) (by decide) (by decide) decode_lea_d0
    have h13a : rb13.readReg64 .rax = 0#64 := by
      simp only [rb13, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12a]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h13a, BitVec.zero_add, bv64_add_ofNat] at h; exact h
  refine step_bind_c hcd0 hsd0 (by sep_perm) ?_
  -- 0xd4: lea r9, [rax + 0xdf] (= 0xdf)
  let rb15 := rb14.writeReg64 .r9 0xdf#64
  have hsd4 : X86.Reaches cfg (base + 0xd4#64)
      (X86.codeAt (base + 0xd4#64) [0x4c#8, 0x8d#8, 0x88#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb14)
      (fun pc' => ⌜pc' = base + 0xdb#64⌝ ∗ X86.regsOwn rb15) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0xd4#64) (disp := 0xdf#64)
      (bs := [0x4c#8, 0x8d#8, 0x88#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r9) (base := .rax)
      (rb := rb14) (hext _) (by decide) (by decide) decode_lea_d4
    have h14a : rb14.readReg64 .rax = 0#64 := by
      simp only [rb14, rb13, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12a]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h14a, BitVec.zero_add, bv64_add_ofNat] at h; exact h
  refine step_bind_c hcd4 hsd4 (by sep_perm) ?_
  -- 0xdb: neg rsi (= 0)
  have h15df : rb15.rflags.df = false := by
    simp only [rb15, rb14, rb13, rflags_df_writeReg64, rflags_df_setRFlags, computeAdd_df]
  let rb16 := (rb15.writeReg64 .rsi 0#64).setRFlags (computeSub .Q64 0#64 0#64 false false).2
  have hsdb : X86.Reaches cfg (base + 0xdb#64)
      (X86.codeAt (base + 0xdb#64) [0x48#8, 0xf7#8, 0xde#8] ∗ X86.regsOwn rb15)
      (fun pc' => ⌜pc' = base + 0xde#64⌝ ∗ X86.regsOwn rb16) := by
    have h := step_neg_reg64 (cfg := cfg) (pc := base + 0xdb#64) (bs := [0x48#8, 0xf7#8, 0xde#8])
      (r := .rsi) (rb := rb15) (hext _) (by decide) (by decide) decode_neg_rsi
    have h15s : rb15.readReg64 .rsi = 0#64 := by
      simp only [rb15, rb14, rb13, readReg64_setRFlags_tc, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h15s, h15df, BitVec.sub_zero, bv64_add_ofNat] at h; exact h
  refine step_bind_c hcdb hsdb (by sep_perm) ?_
  -- 0xde: and rsi, rcx (= 0)
  refine step_bind_exists_pure_c hcde (step_and_reg64_reg64 (cfg := cfg) (pc := base + 0xde#64)
    (bs := [0x48#8, 0x21#8, 0xce#8]) (dst := .rsi) (src := .rcx) (rb := rb16)
    (hext _) (by decide) (by decide) decode_and_de) (by sep_perm) fun rb17 hag17 => ?_
  have hr17 : ∀ r, rb17.readReg64 r = (rb16.writeReg64 .rsi 0#64).readReg64 r := by
    intro r
    have h := agreeExcept_af_regs hag17 r
    have h16s : rb16.readReg64 .rsi = 0#64 := by
      simp only [rb16, readReg64_setRFlags_tc, readReg64_writeReg64_self]
    have h16c : rb16.readReg64 .rcx = 0xffffffffffffffff#64 := by
      simp only [rb16, rb15, rb14, readReg64_setRFlags_tc, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true]
    rw [readReg64_setRFlags_tc, h16s, h16c, BitVec.zero_and] at h; exact h
  have h17df : rb17.rflags.df = false := by
    have h := agreeExcept_af_df hag17
    rw [rflags_df_setRFlags, computeLogicFlags_df] at h
    rw [h]; simp only [rb16, rflags_df_setRFlags, computeSub_df]
  have h17s : rb17.readReg64 .rsi = 0#64 := by
    rw [hr17 .rsi]; simp only [readReg64_writeReg64_self]
  have h17d : rb17.readReg64 .rdx = 0#64 := by
    rw [hr17 .rdx]
    simp only [rb16, rb15, rb14, rb13, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, h12d]
  have h17a : rb17.readReg64 .rax = 0#64 := by
    rw [hr17 .rax]
    simp only [rb16, rb15, rb14, rb13, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, h12a]
  have h17sp : rb17.readReg64 .rsp = rsp1 := by
    rw [hr17 .rsp]
    simp only [rb16, rb15, rb14, rb13, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, h12sp]; rfl
  rw [bv64_add_ofNat]
  exact X86.Reaches.mono_pre (by sep_perm)
    (init_tls_post_and hpl auxBase phdrAddr phnum oldFs sysinfoVal hdf hcap hcapRsp h264 hAlign2
      h17s h17d h17a h17sp h17df
      (by simp only [hr17, rb16, rb15, rb14, rb13, readReg64_setRFlags_tc,
        readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12bx])
      (by simp only [hr17, rb16, rb15, rb14, rb13, readReg64_setRFlags_tc,
        readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12bp])
      (by simp only [hr17, rb16, rb15, rb14, rb13, readReg64_setRFlags_tc,
        readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12_12])
      (by simp only [hr17, rb16, rb15, rb14, rb13, readReg64_setRFlags_tc,
        readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12_13])
      (by simp only [hr17, rb16, rb15, rb14, rb13, readReg64_setRFlags_tc,
        readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12_14])
      (by simp only [hr17, rb16, rb15, rb14, rb13, readReg64_setRFlags_tc,
        readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12_15])
      hTgtMt18w hTgtMt28w hTgtMt20w hTgtLibc20 hTgtBt hTgtLibc18 hTgtCopy hTgtTp
      hce1 hce4 hceb hcf2 hcf6 hcf8 hc103 hc109 hc10e hc111 hc118 hc11f hc123 hc12a hc131
      hc154 hc159 hc15c hc161 hc163 hc165 hc169)

private theorem init_tls_after_loop
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl)
    (auxBase phdrAddr : BitVec 64) (phnum : Nat)
    (oldFs sysinfoVal : BitVec 64)
    {rb rb8 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {r18b0 r18b1 r18b2 r18b3 r8b0 r8b1 r8b2 r8b3 r20b0 r20b1 r20b2 r20b3
     m18b0 m18b1 m18b2 m18b3 m28b0 m28b1 m28b2 m28b3 m20b0 m20b1 m20b2 m20b3
     l20b0 l20b1 l20b2 l20b3 btb0 btb1 btb2 btb3 l18b0 l18b1 l18b2 l18b3
     cpb0 cpb1 cpb2 cpb3 tpb0 tpb1 tpb2 tpb3 : BitVec 8}
    (hdf : rb.rflags.df = false)
    (hcap : 64 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hAlign2 : ((rb.readReg64 .rsp - 8#64 - 8#64).toNat) % 16 = 8)
    (hr8sp' : rb8.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hr8df' : rb8.rflags.df = false)
    (hr8_r8 : rb8.readReg64 .r8 = 0#64)
    (hr8bx : rb8.readReg64 .rbx = rb.readReg64 .rbx)
    (hr8bp : rb8.readReg64 .rbp = rb.readReg64 .rbp)
    (hr8_12 : rb8.readReg64 .r12 = rb.readReg64 .r12)
    (hr8_13 : rb8.readReg64 .r13 = rb.readReg64 .r13)
    (hr8_14 : rb8.readReg64 .r14 = rb.readReg64 .r14)
    (hr8_15 : rb8.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtMt18r : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x171) + (X86.Obj.word32OfBytesLE [r18b0, r18b1, r18b2, r18b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x18#64)
    (hTgtMt8r : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x178) + (X86.Obj.word32OfBytesLE [r8b0, r8b1, r8b2, r8b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 8#64)
    (hTgtMt20r : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x17f) + (X86.Obj.word32OfBytesLE [r20b0, r20b1, r20b2, r20b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x20#64)
    (hTgtMt18w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xeb) + (X86.Obj.word32OfBytesLE [m18b0, m18b1, m18b2, m18b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x18#64)
    (hTgtMt28w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xf2) + (X86.Obj.word32OfBytesLE [m28b0, m28b1, m28b2, m28b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x28#64)
    (hTgtMt20w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x103) + (X86.Obj.word32OfBytesLE [m20b0, m20b1, m20b2, m20b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x20#64)
    (hTgtLibc20 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x118) + (X86.Obj.word32OfBytesLE [l20b0, l20b1, l20b2, l20b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x20#64)
    (hTgtBt : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x11f) + (X86.Obj.word32OfBytesLE [btb0, btb1, btb2, btb3] 0).signExtend 64 = pl.atomAddr builtin_tlsAtomId)
    (hTgtLibc18 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x12a) + (X86.Obj.word32OfBytesLE [l18b0, l18b1, l18b2, l18b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x18#64)
    (hTgtCopy : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x159) + (X86.Obj.word32OfBytesLE [cpb0, cpb1, cpb2, cpb3] 0).signExtend 64 = pl.atomAddr copy_tlsAtomId)
    (hTgtTp : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x161) + (X86.Obj.word32OfBytesLE [tpb0, tpb1, tpb2, tpb3] 0).signExtend 64 = pl.atomAddr init_tpAtomId)
    (hc86 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x86#64) [0x4d#8, 0x85#8, 0xc0#8])
    (hc89 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x89#64) [0x0f#8, 0x84#8, 0xdb#8, 0x00#8, 0x00#8, 0x00#8])
    (hccd : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xcd#64) [0x48#8, 0x01#8, 0xd6#8])
    (hcd0 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xd0#64) [0x48#8, 0x8d#8, 0x48#8, 0xff#8])
    (hcd4 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xd4#64) [0x4c#8, 0x8d#8, 0x88#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8])
    (hcdb : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xdb#64) [0x48#8, 0xf7#8, 0xde#8])
    (hcde : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xde#64) [0x48#8, 0x21#8, 0xce#8])
    (hce1 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8])
    (hce4 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3])
    (hceb : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3])
    (hcf2 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8])
    (hcf6 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf6#64) [0x77#8, 0x16#8])
    (hcf8 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf8#64) [0x48#8, 0xc7#8, 0x05#8, m20b0, m20b1, m20b2, m20b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc103 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x103#64) [0x41#8, 0xb9#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8])
    (hc109 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x109#64) [0xb8#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc10e : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8])
    (hc111 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3])
    (hc118 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3])
    (hc11f : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x11f#64) [0x48#8, 0x83#8, 0xe6#8, 0xf8#8])
    (hc123 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3])
    (hc12a : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8])
    (hc131 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x131#64) [0x76#8, 0x21#8])
    (hc154 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3])
    (hc159 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x159#64) [0x48#8, 0x89#8, 0xc7#8])
    (hc15c : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3])
    (hc161 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x161#64) [0x85#8, 0xc0#8])
    (hc163 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x163#64) [0x78#8, 0x1f#8])
    (hc165 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc169 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x169#64) [0xc3#8])
    (hc16a : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x16a#64) [0x48#8, 0x8b#8, 0x15#8, r18b0, r18b1, r18b2, r18b3])
    (hc171 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x171#64) [0x48#8, 0x8b#8, 0x35#8, r8b0, r8b1, r8b2, r8b3])
    (hc178 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x178#64) [0x48#8, 0x8b#8, 0x05#8, r20b0, r20b1, r20b2, r20b3])
    (hc17f : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x17f#64) [0xe9#8, 0x49#8, 0xff#8, 0xff#8, 0xff#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr init_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let mTls := pl.atomAddr main_tlsAtomId
    let bTls := pl.atomAddr builtin_tlsAtomId
    let tp := staticTp pl
    X86.Reaches cfg (base + 0x86#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb8 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (mTls + 8#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
          X86.fsBaseOwn tp ∗ ErrnoOwn tp) := by
  intro cfg base rsp rsp1 mTls bTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  -- 0x86: test r8, r8 (= 0)
  refine step_bind_exists_pure_c hc86 (step_test_reg64_self (cfg := cfg) (pc := base + 0x86#64)
    (bs := [0x4d#8, 0x85#8, 0xc0#8]) (r := .r8) (rb := rb8)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb9 hag9 => ?_
  have hr9 : ∀ r, rb9.readReg64 r = rb8.readReg64 r := fun r => agreeExcept_af_regs hag9 r
  have h9df : rb9.rflags.df = false := by
    have h := agreeExcept_af_df hag9; simp only [X86Regs.setRFlags, computeLogicFlags] at h; exact h.trans hr8df'
  have hje9 : evalCond .e rb9.rflags = true := by
    have hzf := agreeExcept_af_zf hag9; dsimp only [evalCond]; rw [hzf]
    simp only [X86Regs.setRFlags, computeLogicFlags, hr8_r8]; decide
  -- 0x89: je 0x16a (taken)
  have hs89 : X86.Reaches cfg (base + 0x89#64)
      (X86.codeAt (base + 0x89#64) [0x0f#8, 0x84#8, 0xdb#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb9)
      (fun pc' => ⌜pc' = base + 0x16a#64⌝ ∗ X86.regsOwn rb9) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x89#64) (disp := 0xdb#64)
      (bs := [0x0f#8, 0x84#8, 0xdb#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb9)
      (hext _) (by decide) (by decide) (by decide)
    have hpc : base + 0x89#64 + 6#64 + 0xdb#64 = base + 0x16a#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
    simpa [hje9, hpc] using h
  rw [bv64_add_ofNat]
  refine step_bind_c hc89 hs89 (by sep_perm) ?_
  -- 0x16a: mov rdx, [main_tls + 0x18] (= 0)
  let rb10 := rb9.writeReg64 .rdx 0#64
  have hs16a : X86.Reaches cfg (base + 0x16a#64)
      (X86.codeAt (base + 0x16a#64) [0x48#8, 0x8b#8, 0x15#8, r18b0, r18b1, r18b2, r18b3] ∗
        X86.regsOwn rb9 ∗ X86.ptsToU64 (mTls + 0x18#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x171#64⌝ ∗ X86.regsOwn rb10 ∗ X86.ptsToU64 (mTls + 0x18#64) .full 0#64) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x16a#64)
      (disp := (X86.Obj.word32OfBytesLE [r18b0, r18b1, r18b2, r18b3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x15#8, r18b0, r18b1, r18b2, r18b3]) (dst := .rdx) (rb := rb9)
      (q := .full) (v := 0#64) (hext _) (by simp) (by simp) (decode_mov_rdx_rip r18b0 r18b1 r18b2 r18b3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtMt18r] at h; simpa [rb10] using h
  refine step_bind_c hc16a hs16a (by sep_perm) ?_
  -- 0x171: mov rsi, [main_tls + 8] (= 0)
  let rb11 := rb10.writeReg64 .rsi 0#64
  have hs171 : X86.Reaches cfg (base + 0x171#64)
      (X86.codeAt (base + 0x171#64) [0x48#8, 0x8b#8, 0x35#8, r8b0, r8b1, r8b2, r8b3] ∗
        X86.regsOwn rb10 ∗ X86.ptsToU64 (mTls + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x178#64⌝ ∗ X86.regsOwn rb11 ∗ X86.ptsToU64 (mTls + 8#64) .full 0#64) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x171#64)
      (disp := (X86.Obj.word32OfBytesLE [r8b0, r8b1, r8b2, r8b3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x35#8, r8b0, r8b1, r8b2, r8b3]) (dst := .rsi) (rb := rb10)
      (q := .full) (v := 0#64) (hext _) (by simp) (by simp) (decode_mov_rsi_rip r8b0 r8b1 r8b2 r8b3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtMt8r] at h; simpa [rb11] using h
  refine step_bind_c hc171 hs171 (by sep_perm) ?_
  -- 0x178: mov rax, [main_tls + 0x20] (= 0)
  let rb12 := rb11.writeReg64 .rax 0#64
  have hs178 : X86.Reaches cfg (base + 0x178#64)
      (X86.codeAt (base + 0x178#64) [0x48#8, 0x8b#8, 0x05#8, r20b0, r20b1, r20b2, r20b3] ∗
        X86.regsOwn rb11 ∗ X86.ptsToU64 (mTls + 0x20#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x17f#64⌝ ∗ X86.regsOwn rb12 ∗ X86.ptsToU64 (mTls + 0x20#64) .full 0#64) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x178#64)
      (disp := (X86.Obj.word32OfBytesLE [r20b0, r20b1, r20b2, r20b3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x05#8, r20b0, r20b1, r20b2, r20b3]) (dst := .rax) (rb := rb11)
      (q := .full) (v := 0#64) (hext _) (by simp) (by simp) (decode_mov_rax_rip r20b0 r20b1 r20b2 r20b3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtMt20r] at h; simpa [rb12] using h
  refine step_bind_c hc178 hs178 (by sep_perm) ?_
  -- 0x17f: jmp 0xcd
  have hs17f : X86.Reaches cfg (base + 0x17f#64)
      (X86.codeAt (base + 0x17f#64) [0xe9#8, 0x49#8, 0xff#8, 0xff#8, 0xff#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 0xcd#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 0x17f#64) (disp := 0xffffffffffffff49#64)
      (bs := [0xe9#8, 0x49#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rb12) (hext _) (by decide) (by decide) (by decide)
    have hpc : base + 0x17f#64 + 5#64 + 0xffffffffffffff49#64 = base + 0xcd#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
    simpa [hpc] using h
  refine step_bind_c hc17f hs17f (by sep_perm) ?_
  -- 0xcd..0x169 via init_tls_post_jmp
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb12 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
  exact init_tls_post_jmp hpl auxBase phdrAddr phnum oldFs sysinfoVal hdf hcap hcapRsp h264 hAlign2
    (by simp only [rb12, rb11, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by simp only [rb12, rb11, rb10, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by simp only [rb12, readReg64_writeReg64_self])
    (by simp only [rb12, rb11, rb10, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr9, hr8sp'])
    (by simp only [rb12, rb11, rb10, rflags_df_writeReg64, h9df])
    (by simp only [rb12, rb11, rb10, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr9, hr8bx])
    (by simp only [rb12, rb11, rb10, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr9, hr8bp])
    (by simp only [rb12, rb11, rb10, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr9, hr8_12])
    (by simp only [rb12, rb11, rb10, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr9, hr8_13])
    (by simp only [rb12, rb11, rb10, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr9, hr8_14])
    (by simp only [rb12, rb11, rb10, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr9, hr8_15])
    hTgtMt18w hTgtMt28w hTgtMt20w hTgtLibc20 hTgtBt hTgtLibc18 hTgtCopy hTgtTp
    hccd hcd0 hcd4 hcdb hcde
    hce1 hce4 hceb hcf2 hcf6 hcf8 hc103 hc109 hc10e hc111 hc118 hc11f hc123 hc12a hc131
    hc154 hc159 hc15c hc161 hc163 hc165 hc169

/-- Isolated prologue of `__init_tls` (`0x00..0x35`), framed away from untouched TLS/BSS resources. -/
private theorem init_tls_prologue
    {cfg : RunCfg} {base auxBase phdrAddr : BitVec 64} {phnum : Nat}
    {rb : X86Regs} {slice : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hdf : rb.rflags.df = false) (hrdi : rb.readReg64 .rdi = auxBase)
    (hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x08#8])
    (hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x4c#8, 0x8b#8, 0x57#8, 0x18#8])
    (hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0x48#8, 0x8b#8, 0x4f#8, 0x28#8])
    (hcc : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc#64) [0x31#8, 0xf6#8])
    (hce : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe#64) [0x45#8, 0x31#8, 0xc0#8])
    (hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11#64) [0x41#8, 0xbb#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8])
    (hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x17#64) [0x4c#8, 0x89#8, 0xd0#8])
    (hc1a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1a#64) [0xeb#8, 0x19#8]) :
    X86.Reaches cfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum))
      (fun pc' => ⌜pc' = base + 0x35#64⌝ ∗
        ∃ₛ rb7 : X86Regs,
          ⌜rb7.readReg64 .rcx = BitVec.ofNat 64 phnum ∧
           rb7.readReg64 .rax = phdrAddr ∧
           rb7.readReg64 .rdi = auxBase ∧
           rb7.readReg64 .r8 = 0#64 ∧
           rb7.readReg64 .r10 = phdrAddr ∧
           rb7.readReg64 .r11 = 0x800000#64 ∧
           rb7.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
           rb7.rflags.df = false ∧
           rb7.readReg64 .rbx = rb.readReg64 .rbx ∧
           rb7.readReg64 .rbp = rb.readReg64 .rbp ∧
           rb7.readReg64 .r12 = rb.readReg64 .r12 ∧
           rb7.readReg64 .r13 = rb.readReg64 .r13 ∧
           rb7.readReg64 .r14 = rb.readReg64 .r14 ∧
           rb7.readReg64 .r15 = rb.readReg64 .r15⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb7 ∗
          X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum)) := by
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  -- 0x0: sub rsp, 8
  let rb1 := (rb.writeReg64 .rsp rsp1).setRFlags (computeSub .Q64 rsp 8#64 false false).2
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb)
      (hext _) (by decide) (by decide) rfl
    rw [hdf] at h; simpa [rb1, rsp1, rsp] using h
  refine step_bind_c hc0 hs0 (by sep_perm) ?_
  -- 0x4: mov r10, [rdi + 0x18] (= phdrAddr)
  let rb2 := rb1.writeReg64 .r10 phdrAddr
  have hs4 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x4c#8, 0x8b#8, 0x57#8, 0x18#8] ∗ X86.regsOwn rb1 ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 4#64) (disp := 0x18#64)
      (bs := [0x4c#8, 0x8b#8, 0x57#8, 0x18#8]) (dst := .r10) (base := .rdi) (rb := rb1)
      (q := .full) (v := phdrAddr) (hext _) (by decide) (by decide) rfl
    have h1i : rb1.readReg64 .rdi = auxBase := by
      simp only [rb1, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrdi]
    rw [h1i] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind_c hc4 hs4 (by sep_perm) ?_
  -- 0x8: mov rcx, [rdi + 0x28] (= phnum)
  let rb3 := rb2.writeReg64 .rcx (BitVec.ofNat 64 phnum)
  have hs8 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0x48#8, 0x8b#8, 0x4f#8, 0x28#8] ∗ X86.regsOwn rb2 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum))
      (fun pc' => ⌜pc' = base + 0xc#64⌝ ∗ X86.regsOwn rb3 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum)) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 8#64) (disp := 0x28#64)
      (bs := [0x48#8, 0x8b#8, 0x4f#8, 0x28#8]) (dst := .rcx) (base := .rdi) (rb := rb2)
      (q := .full) (v := BitVec.ofNat 64 phnum) (hext _) (by decide) (by decide) rfl
    have h2i : rb2.readReg64 .rdi = auxBase := by
      simp only [rb2, rb1, readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrdi]
    rw [h2i] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind_c hc8 hs8 (by sep_perm) ?_
  -- 0xc: xor esi, esi
  refine step_bind_exists_pure_c hcc (step_xor_reg32_self (cfg := cfg) (pc := base + 0xc#64)
    (bs := [0x31#8, 0xf6#8]) (r := .rsi) (rb := rb3) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb4 hag4 => ?_
  have hr4 : ∀ r, rb4.readReg64 r = (rb3.writeReg64 .rsi 0#64).readReg64 r := fun r => agreeExcept_af_regs hag4 r
  have h4df : rb4.rflags.df = false := by
    have h := agreeExcept_af_df hag4
    simp only [rflags_df_setRFlags, computeLogicFlags] at h
    rw [h]; simp only [rb3, rb2, rb1, rflags_df_writeReg64, rflags_df_setRFlags, computeSub_df]
  -- 0xe: xor r8d, r8d
  rw [bv64_add_ofNat]
  refine step_bind_exists_pure_c hce (step_xor_reg32_self (cfg := cfg) (pc := base + 0xe#64)
    (bs := [0x45#8, 0x31#8, 0xc0#8]) (r := .r8) (rb := rb4) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb5 hag5 => ?_
  have hr5 : ∀ r, rb5.readReg64 r = (rb4.writeReg64 .r8 0#64).readReg64 r := fun r => agreeExcept_af_regs hag5 r
  have h5df : rb5.rflags.df = false := by
    have h := agreeExcept_af_df hag5
    simp only [rflags_df_setRFlags, computeLogicFlags] at h; exact h.trans h4df
  -- 0x11: mov r11d, 0x800000
  let rb6 := rb5.writeReg64 .r11 0x800000#64
  have hs11 : X86.Reaches cfg (base + 0x11#64)
      (X86.codeAt (base + 0x11#64) [0x41#8, 0xbb#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 0x17#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x11#64) (imm := 0x800000#64)
      (bs := [0x41#8, 0xbb#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8]) (dst := .r11) (rb := rb5)
      (hext _) (by decide) (by decide) rfl
    simpa [rb6, bv64_add_ofNat] using h
  rw [bv64_add_ofNat]
  refine step_bind_c hc11 hs11 (by sep_perm) ?_
  -- 0x17: mov rax, r10 (= phdrAddr)
  let rb7 := rb6.writeReg64 .rax phdrAddr
  have hs17 : X86.Reaches cfg (base + 0x17#64)
      (X86.codeAt (base + 0x17#64) [0x4c#8, 0x89#8, 0xd0#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 0x1a#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x17#64) (bs := [0x4c#8, 0x89#8, 0xd0#8])
      (dst := .rax) (src := .r10) (rb := rb6) (hext _) (by decide) (by decide) rfl
    have h6_10 : rb6.readReg64 .r10 = phdrAddr := by
      simp only [rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4,
        rb3, rb2, readReg64_writeReg64_self]
    rw [h6_10] at h; simpa [rb7, bv64_add_ofNat] using h
  refine step_bind_c hc17 hs17 (by sep_perm) ?_
  -- 0x1a: jmp 0x35
  have hs1a : X86.Reaches cfg (base + 0x1a#64)
      (X86.codeAt (base + 0x1a#64) [0xeb#8, 0x19#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x35#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 0x1a#64) (disp := 0x19#64)
      (bs := [0xeb#8, 0x19#8]) (rb := rb7) (hext _) (by decide) (by decide) rfl
    have hpc : base + 0x1a#64 + 2#64 + 0x19#64 = base + 0x35#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
    simpa [hpc] using h
  refine step_bind_c hc1a hs1a (by sep_perm) ?_
  have hinv : rb7.readReg64 .rcx = BitVec.ofNat 64 phnum ∧
      rb7.readReg64 .rax = phdrAddr ∧ rb7.readReg64 .rdi = auxBase ∧
      rb7.readReg64 .r8 = 0#64 ∧ rb7.readReg64 .r10 = phdrAddr ∧
      rb7.readReg64 .r11 = 0x800000#64 ∧ rb7.readReg64 .rsp = rsp1 ∧
      rb7.rflags.df = false ∧ rb7.readReg64 .rbx = rb.readReg64 .rbx ∧
      rb7.readReg64 .rbp = rb.readReg64 .rbp ∧ rb7.readReg64 .r12 = rb.readReg64 .r12 ∧
      rb7.readReg64 .r13 = rb.readReg64 .r13 ∧ rb7.readReg64 .r14 = rb.readReg64 .r14 ∧
      rb7.readReg64 .r15 = rb.readReg64 .r15 :=
    ⟨by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, readReg64_writeReg64_self],
     by simp only [rb7, readReg64_writeReg64_self],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_tc, hrdi],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, readReg64_writeReg64_self],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, readReg64_writeReg64_self],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_tc, readReg64_writeReg64_self],
     by simp only [rb7, rb6, rflags_df_writeReg64, h5df],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_tc],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_tc],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_tc],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_tc],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_tc],
     by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_tc]⟩
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl cfg _ _)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn rb7 ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum))) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb7)
  exact X86.pure_sepConj_intro_left hinv X86.Entails.rfl

set_option maxRecDepth 4096 in
theorem init_tls_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl)
    (auxBase phdrAddr : BitVec 64) (phnum : Nat) (phdrBytes : List (BitVec 8))
    (oldFs sysinfoVal : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault)
      (pl.atomAddr init_tlsAtomId)
      (initTlsCodeBundle pl)
      (initTlsFnSpec pl auxBase phdrAddr phnum phdrBytes oldFs sysinfoVal) := by
  intro rb retAddr cap halign hdf hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr init_tlsAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  let rsp2 := rsp1 - 8#64
  let mTls := pl.atomAddr main_tlsAtomId
  let bTls := pl.atomAddr builtin_tlsAtomId
  let tp := staticTp pl
  have hAlign1 : rspAligned16 rsp1 := by
    have h : rsp.toNat % 16 = 8 := halign
    have hlt := rsp.isLt
    unfold rspAligned16
    change (rsp - 8#64).toNat % 16 = 0
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    have hge : 8 ≤ rsp.toNat := by omega
    omega
  have hAlign2 : rspAlignedEntry rsp2 := by
    have h : rsp1.toNat % 16 = 0 := hAlign1
    have hlt := rsp1.isLt
    unfold rspAlignedEntry
    change (rsp1 - 8#64).toNat % 16 = 8
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    by_cases h0 : rsp1.toNat = 0
    · simp [h0]
    · have hge : 16 ≤ rsp1.toNat := by omega
      omega
  have hr2 : rsp1 - 8#64 = rsp2 := rfl
  dsimp only [initTlsFnSpec, initTlsCodeBundle, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [show readCallConvArgs sysv6Cc rb =
    [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
     .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
     .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] from readCallConvArgs_sysv6 rb]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = auxBase ∧ phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧
            phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
            (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                          X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hphnum, hphLen, hph264, hnoTlsDyn⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  -- Split BSS/data atoms
  have hDssInit : RWDataAtomInit default_stacksizeAtom pl ⊢
      X86.ptsToU32 (pl.symAddr "__default_stacksize") .full 0x20000#32 := by
    rw [hpl.default_stacksize_addr]
    refine X86.sepExists_elim fun s => X86.pure_sepConj_elim_left fun hr => ?_
    rw [X86.ObjLink.dataAtomRealizesSlice_noRelocs_eq hr rfl rfl]
    exact X86.Entails.rfl
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (RWDataAtomInit default_stacksizeAtom pl ∗ BssDataAtomInit main_tlsAtom pl ∗
           BssDataAtomInit builtin_tlsAtom pl ∗
           X86.ptsTo (pl.symAddr "__libc" + 0x10#64) .full (List.replicate 0x20 0#8) ∗ _)) ?_
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono hDssInit (X86.sepConj_mono (main_tls_split mTls)
      (X86.sepConj_mono (builtin_tls_split bTls)
        (X86.sepConj_mono_left _ (libc_tls_fields_split (pl.symAddr "__libc")))))) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded init_tlsAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 391 := hb.1.trans init_tlsAtom_len
  have mkNoReloc : ∀ (off len : Nat) (sub : List (BitVec 8)),
      sliceHasNoReloc init_tlsAtom.relocs off len = true →
      off + len ≤ 391 →
      (init_tlsAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub =>
      codeAt_atom_noReloc_eq hreal (off := off) (len := len) (sub := sub) hnr (init_tlsAtom_len.symm ▸ hle) hsub
  have mkSub : ∀ (off len : Nat), off + len ≤ 391 →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) ((slice.drop off).take len) :=
    fun off len hle => codeAt_atom_subslice hreal (off := off) (len := len) (init_tlsAtom_len.symm ▸ hle)
  have mkWord4 : ∀ (off : Nat), off + 4 ≤ 391 →
      ∃ b0 b1 b2 b3, (slice.drop off).take 4 = [b0, b1, b2, b3] ∧
        X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = X86.Obj.word32OfBytesLE slice off :=
    fun off hle => slice_word32_take4 (slice := slice) (off := off) (hlen.symm ▸ hle)
  have hnotTls : ∀ r : RelocSite, notTlsPaired init_tlsAtom.relocs r := fun _ r1 hr1 => by
    rw [init_tlsAtom_relocs] at hr1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  -- Relocations used along the non-PT_TLS / non-PT_DYNAMIC path
  have hTgtDssR : (base + BitVec.ofNat 64 0x6e) + (X86.Obj.word32OfBytesLE slice 0x6a).signExtend 64 =
      pl.symAddr "__default_stacksize" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x6a, kind := .pc32, target := .sym "__default_stacksize" false, addend := -4 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) hpl.default_stacksize_def 0x6e
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtDssW : (base + BitVec.ofNat 64 0x84) + (X86.Obj.word32OfBytesLE slice 0x80).signExtend 64 =
      pl.symAddr "__default_stacksize" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x80, kind := .pc32, target := .sym "__default_stacksize" false, addend := -4 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) hpl.default_stacksize_def 0x84
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtMt18w : (base + BitVec.ofNat 64 0xeb) + (X86.Obj.word32OfBytesLE slice 0xe7).signExtend 64 =
      mTls + 0x18#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xe7, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 0x14 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) rfl 0xeb
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtMt28w : (base + BitVec.ofNat 64 0xf2) + (X86.Obj.word32OfBytesLE slice 0xee).signExtend 64 =
      mTls + 0x28#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xee, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 0x24 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) rfl 0xf2
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtMt20w : (base + BitVec.ofNat 64 0x103) + (X86.Obj.word32OfBytesLE slice 0xfb).signExtend 64 =
      mTls + 0x20#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xfb, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 0x18 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) rfl 0x103
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtLibc20 : (base + BitVec.ofNat 64 0x118) + (X86.Obj.word32OfBytesLE slice 0x114).signExtend 64 =
      pl.symAddr "__libc" + 0x20#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x114, kind := .pc32, target := .sym "__libc" false, addend := 0x1c })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x118
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtBt : (base + BitVec.ofNat 64 0x11f) + (X86.Obj.word32OfBytesLE slice 0x11b).signExtend 64 = bTls := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x11b, kind := .pc32, target := .atom builtin_tlsAtomId 0, addend := -4 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) rfl 0x11f
    refine h.trans ?_; simp [LinkPlacement.targetBase, bTls]
  have hTgtLibc18 : (base + BitVec.ofNat 64 0x12a) + (X86.Obj.word32OfBytesLE slice 0x126).signExtend 64 =
      pl.symAddr "__libc" + 0x18#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x126, kind := .pc32, target := .sym "__libc" false, addend := 0x14 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x12a
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtCopy : (base + BitVec.ofNat 64 0x159) + (X86.Obj.word32OfBytesLE slice 0x155).signExtend 64 =
      pl.atomAddr copy_tlsAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x155, kind := .plt32, target := .sym "__copy_tls" false, addend := -4 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inr rfl) (hnotTls _) hpl.copy_tls_def 0x159
    refine h.trans ?_; simp [LinkPlacement.targetBase, hpl.copy_tls_addr]
  have hTgtTp : (base + BitVec.ofNat 64 0x161) + (X86.Obj.word32OfBytesLE slice 0x15d).signExtend 64 =
      pl.atomAddr init_tpAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x15d, kind := .plt32, target := .sym "__init_tp" false, addend := -4 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inr rfl) (hnotTls _) hpl.init_tp_def 0x161
    refine h.trans ?_; simp [LinkPlacement.targetBase, hpl.init_tp_addr]
  have hTgtMt18r : (base + BitVec.ofNat 64 0x171) + (X86.Obj.word32OfBytesLE slice 0x16d).signExtend 64 =
      mTls + 0x18#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x16d, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 0x14 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) rfl 0x171
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtMt8r : (base + BitVec.ofNat 64 0x178) + (X86.Obj.word32OfBytesLE slice 0x174).signExtend 64 =
      mTls + 8#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x174, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 4 })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) rfl 0x178
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtMt20r : (base + BitVec.ofNat 64 0x17f) + (X86.Obj.word32OfBytesLE slice 0x17b).signExtend 64 =
      mTls + 0x20#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x17b, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 0x1c })
      (by rw [init_tlsAtom_relocs]; simp only [List.mem_cons, true_or, or_true]) (Or.inl rfl) (hnotTls _) rfl 0x17f
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  -- Extract 4-byte displacement slices
  obtain ⟨r9b0, r9b1, r9b2, r9b3, hR9Bs, hR9W⟩ := mkWord4 0x6a (by decide)
  obtain ⟨edb0, edb1, edb2, edb3, hEdBs, hEdW⟩ := mkWord4 0x80 (by decide)
  obtain ⟨m18b0, m18b1, m18b2, m18b3, hM18Bs, hM18W⟩ := mkWord4 0xe7 (by decide)
  obtain ⟨m28b0, m28b1, m28b2, m28b3, hM28Bs, hM28W⟩ := mkWord4 0xee (by decide)
  obtain ⟨m20b0, m20b1, m20b2, m20b3, hM20Bs, hM20W⟩ := mkWord4 0xfb (by decide)
  obtain ⟨l20b0, l20b1, l20b2, l20b3, hL20Bs, hL20W⟩ := mkWord4 0x114 (by decide)
  obtain ⟨btb0, btb1, btb2, btb3, hBtBs, hBtW⟩ := mkWord4 0x11b (by decide)
  obtain ⟨l18b0, l18b1, l18b2, l18b3, hL18Bs, hL18W⟩ := mkWord4 0x126 (by decide)
  obtain ⟨cpb0, cpb1, cpb2, cpb3, hCpBs, hCpW⟩ := mkWord4 0x155 (by decide)
  obtain ⟨tpb0, tpb1, tpb2, tpb3, hTpBs, hTpW⟩ := mkWord4 0x15d (by decide)
  obtain ⟨r18b0, r18b1, r18b2, r18b3, hR18Bs, hR18W⟩ := mkWord4 0x16d (by decide)
  obtain ⟨r8b0, r8b1, r8b2, r8b3, hR8Bs, hR8W⟩ := mkWord4 0x174 (by decide)
  obtain ⟨r20b0, r20b1, r20b2, r20b3, hR20Bs, hR20W⟩ := mkWord4 0x17b (by decide)
  -- Instruction code slices
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x08#8] := by
    have h := mkNoReloc 0x0 4 [0x48#8, 0x83#8, 0xec#8, 0x08#8] rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x4c#8, 0x8b#8, 0x57#8, 0x18#8] :=
    mkNoReloc 0x4 4 _ rfl (by decide) rfl
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0x48#8, 0x8b#8, 0x4f#8, 0x28#8] :=
    mkNoReloc 0x8 4 _ rfl (by decide) rfl
  have hcc : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc#64) [0x31#8, 0xf6#8] :=
    mkNoReloc 0xc 2 _ rfl (by decide) rfl
  have hce : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe#64) [0x45#8, 0x31#8, 0xc0#8] :=
    mkNoReloc 0xe 3 _ rfl (by decide) rfl
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11#64) [0x41#8, 0xbb#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8] :=
    mkNoReloc 0x11 6 _ rfl (by decide) rfl
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x17#64) [0x4c#8, 0x89#8, 0xd0#8] :=
    mkNoReloc 0x17 3 _ rfl (by decide) rfl
  have hc1a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1a#64) [0xeb#8, 0x19#8] :=
    mkNoReloc 0x1a 2 _ rfl (by decide) rfl
  have hc67 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x67#64) [0x44#8, 0x8b#8, 0x0d#8, r9b0, r9b1, r9b2, r9b3] := by
    have h := mkSub 0x67 7 (by decide)
    have hsp := list_take_split slice 0x67 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x67) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x67).take 3 = [0x44#8, 0x8b#8, 0x0d#8] from rfl] at hp
    rw [hsp, hp, hR9Bs] at h; exact h
  have hc7e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7e#64) [0x89#8, 0x15#8, edb0, edb1, edb2, edb3] := by
    have h := mkSub 0x7e 6 (by decide)
    have hsp := list_take_split slice 0x7e 2 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x7e) (len := 2) rfl
    rw [show (init_tlsAtom.bytes.drop 0x7e).take 2 = [0x89#8, 0x15#8] from rfl] at hp
    rw [hsp, hp, hEdBs] at h; exact h
  have hc86 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x86#64) [0x4d#8, 0x85#8, 0xc0#8] :=
    mkNoReloc 0x86 3 _ rfl (by decide) rfl
  have hc89 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x89#64) [0x0f#8, 0x84#8, 0xdb#8, 0x00#8, 0x00#8, 0x00#8] :=
    mkNoReloc 0x89 6 _ rfl (by decide) rfl
  have hccd : X86.codeAt base slice ⊢ X86.codeAt (base + 0xcd#64) [0x48#8, 0x01#8, 0xd6#8] :=
    mkNoReloc 0xcd 3 _ rfl (by decide) rfl
  have hcd0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xd0#64) [0x48#8, 0x8d#8, 0x48#8, 0xff#8] :=
    mkNoReloc 0xd0 4 _ rfl (by decide) rfl
  have hcd4 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xd4#64) [0x4c#8, 0x8d#8, 0x88#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8] :=
    mkNoReloc 0xd4 7 _ rfl (by decide) rfl
  have hcdb : X86.codeAt base slice ⊢ X86.codeAt (base + 0xdb#64) [0x48#8, 0xf7#8, 0xde#8] :=
    mkNoReloc 0xdb 3 _ rfl (by decide) rfl
  have hcde : X86.codeAt base slice ⊢ X86.codeAt (base + 0xde#64) [0x48#8, 0x21#8, 0xce#8] :=
    mkNoReloc 0xde 3 _ rfl (by decide) rfl
  have hce1 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8] :=
    mkNoReloc 0xe1 3 _ rfl (by decide) rfl
  have hce4 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3] := by
    have h := mkSub 0xe4 7 (by decide)
    have hsp := list_take_split slice 0xe4 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xe4) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0xe4).take 3 = [0x48#8, 0x89#8, 0x35#8] from rfl] at hp
    rw [hsp, hp, hM18Bs] at h; exact h
  have hceb : X86.codeAt base slice ⊢ X86.codeAt (base + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3] := by
    have h := mkSub 0xeb 7 (by decide)
    have hsp := list_take_split slice 0xeb 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xeb) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0xeb).take 3 = [0x48#8, 0x89#8, 0x35#8] from rfl] at hp
    rw [hsp, hp, hM28Bs] at h; exact h
  have hcf2 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8] :=
    mkNoReloc 0xf2 4 _ rfl (by decide) rfl
  have hcf6 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf6#64) [0x77#8, 0x16#8] :=
    mkNoReloc 0xf6 2 _ rfl (by decide) rfl
  have hcf8 : X86.codeAt base slice ⊢
      X86.codeAt (base + 0xf8#64) [0x48#8, 0xc7#8, 0x05#8, m20b0, m20b1, m20b2, m20b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8] := by
    have h := mkSub 0xf8 11 (by decide)
    have hsp1 := list_take_split slice 0xf8 3 8
    have hsp2 := list_take_split slice 0xfb 4 4
    have hp1 := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xf8) (len := 3) rfl
    have hp2 := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xff) (len := 4) rfl
    rw [show (init_tlsAtom.bytes.drop 0xf8).take 3 = [0x48#8, 0xc7#8, 0x05#8] from rfl] at hp1
    rw [show (init_tlsAtom.bytes.drop 0xff).take 4 = [0x08#8, 0x00#8, 0x00#8, 0x00#8] from rfl] at hp2
    rw [hsp1, hsp2, hp1, hM20Bs, hp2] at h; exact h
  have hc103 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x103#64) [0x41#8, 0xb9#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8] :=
    mkNoReloc 0x103 6 _ rfl (by decide) rfl
  have hc109 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x109#64) [0xb8#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] :=
    mkNoReloc 0x109 5 _ rfl (by decide) rfl
  have hc10e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8] :=
    mkNoReloc 0x10e 3 _ rfl (by decide) rfl
  have hc111 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3] := by
    have h := mkSub 0x111 7 (by decide)
    have hsp := list_take_split slice 0x111 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x111) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x111).take 3 = [0x48#8, 0x89#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hL20Bs] at h; exact h
  have hc118 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3] := by
    have h := mkSub 0x118 7 (by decide)
    have hsp := list_take_split slice 0x118 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x118) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x118).take 3 = [0x48#8, 0x8d#8, 0x3d#8] from rfl] at hp
    rw [hsp, hp, hBtBs] at h; exact h
  have hc11f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11f#64) [0x48#8, 0x83#8, 0xe6#8, 0xf8#8] :=
    mkNoReloc 0x11f 4 _ rfl (by decide) rfl
  have hc123 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3] := by
    have h := mkSub 0x123 7 (by decide)
    have hsp := list_take_split slice 0x123 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x123) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x123).take 3 = [0x48#8, 0x89#8, 0x35#8] from rfl] at hp
    rw [hsp, hp, hL18Bs] at h; exact h
  have hc12a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8] :=
    mkNoReloc 0x12a 7 _ rfl (by decide) rfl
  have hc131 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x131#64) [0x76#8, 0x21#8] :=
    mkNoReloc 0x131 2 _ rfl (by decide) rfl
  have hc154 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3] := by
    have h := mkSub 0x154 5 (by decide)
    have hsp := list_take_split slice 0x154 1 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x154) (len := 1) rfl
    rw [show (init_tlsAtom.bytes.drop 0x154).take 1 = [0xe8#8] from rfl] at hp
    rw [hsp, hp, hCpBs] at h; exact h
  have hc159 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x159#64) [0x48#8, 0x89#8, 0xc7#8] :=
    mkNoReloc 0x159 3 _ rfl (by decide) rfl
  have hc15c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3] := by
    have h := mkSub 0x15c 5 (by decide)
    have hsp := list_take_split slice 0x15c 1 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x15c) (len := 1) rfl
    rw [show (init_tlsAtom.bytes.drop 0x15c).take 1 = [0xe8#8] from rfl] at hp
    rw [hsp, hp, hTpBs] at h; exact h
  have hc161 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x161#64) [0x85#8, 0xc0#8] :=
    mkNoReloc 0x161 2 _ rfl (by decide) rfl
  have hc163 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x163#64) [0x78#8, 0x1f#8] :=
    mkNoReloc 0x163 2 _ rfl (by decide) rfl
  have hc165 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] :=
    mkNoReloc 0x165 4 _ rfl (by decide) rfl
  have hc169 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x169#64) [0xc3#8] :=
    mkNoReloc 0x169 1 _ rfl (by decide) rfl
  have hc16a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x16a#64) [0x48#8, 0x8b#8, 0x15#8, r18b0, r18b1, r18b2, r18b3] := by
    have h := mkSub 0x16a 7 (by decide)
    have hsp := list_take_split slice 0x16a 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x16a) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x16a).take 3 = [0x48#8, 0x8b#8, 0x15#8] from rfl] at hp
    rw [hsp, hp, hR18Bs] at h; exact h
  have hc171 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x171#64) [0x48#8, 0x8b#8, 0x35#8, r8b0, r8b1, r8b2, r8b3] := by
    have h := mkSub 0x171 7 (by decide)
    have hsp := list_take_split slice 0x171 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x171) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x171).take 3 = [0x48#8, 0x8b#8, 0x35#8] from rfl] at hp
    rw [hsp, hp, hR8Bs] at h; exact h
  have hc178 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x178#64) [0x48#8, 0x8b#8, 0x05#8, r20b0, r20b1, r20b2, r20b3] := by
    have h := mkSub 0x178 7 (by decide)
    have hsp := list_take_split slice 0x178 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x178) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x178).take 3 = [0x48#8, 0x8b#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hR20Bs] at h; exact h
  have hc17f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x17f#64) [0xe9#8, 0x49#8, 0xff#8, 0xff#8, 0xff#8] :=
    mkNoReloc 0x17f 5 _ rfl (by decide) rfl
  -- Split 8-byte local frame + 8-byte call slot from stackBytes
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega) h264 ?_
  -- 0x0..0x35: isolated prologue
  have hPro := init_tls_prologue (cfg := cfg) (base := base) (auxBase := auxBase)
    (phdrAddr := phdrAddr) (phnum := phnum) (rb := rb) (slice := slice)
    hext hdf hrdi hc0 hc4 hc8 hcc hce hc11 hc17 hc1a
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hPro)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb7 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨h7cx, h7ax, h7di, h7r8, h7r10, h7r11, h7sp, h7df, h7bx, h7bp, h7_12, h7_13, h7_14, h7_15⟩ => ?_
  -- Run the program-header scan loop from 0x35 to 0x86
  have hLoop := phdr_loop_step_helper (cfg := cfg) (base := base) (phdrAddr := phdrAddr) (auxBase := auxBase)
    (dssAddr := pl.symAddr "__default_stacksize") (slice := slice) (phdrBytes := phdrBytes) (phnum := phnum)
    hext hphnum hphLen hph264 hnoTlsDyn
    (by rw [hR9W]; exact hTgtDssR) (by rw [hEdW]; exact hTgtDssW)
    (mkNoReloc 0x1c 3 _ rfl (by decide) rfl)
    (mkNoReloc 0x1f 4 _ rfl (by decide) rfl)
    (mkNoReloc 0x23 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x25 3 _ rfl (by decide) rfl)
    (mkNoReloc 0x28 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x2d 4 _ rfl (by decide) rfl)
    (mkNoReloc 0x31 4 _ rfl (by decide) rfl)
    (mkNoReloc 0x35 3 _ rfl (by decide) rfl)
    (mkNoReloc 0x38 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x3a 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x3c 3 _ rfl (by decide) rfl)
    (mkNoReloc 0x3f 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x41 3 _ rfl (by decide) rfl)
    (mkNoReloc 0x44 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x5b 6 _ rfl (by decide) rfl)
    (mkNoReloc 0x61 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x63 4 _ rfl (by decide) rfl)
    hc67
    (mkNoReloc 0x6e 3 _ rfl (by decide) rfl)
    (mkNoReloc 0x71 2 _ rfl (by decide) rfl)
    (mkNoReloc 0x73 7 _ rfl (by decide) rfl)
    (mkNoReloc 0x7a 4 _ rfl (by decide) rfl)
    hc7e
    (mkNoReloc 0x84 2 _ rfl (by decide) rfl)
    phnum rb7 0x20000#32 (Nat.le_refl _)
    h7cx
    (by rw [h7ax, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero phdrAddr).symm)
    h7di h7r8 h7r10 h7r11
  refine dup_pers_pre (Q := X86.codeAt base slice) (by sep_perm) ?_
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm)
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.frame _ hLoop)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb8 : X86Regs, ∃ₛ dssOut : BitVec 32,
        ⌜rb8.readReg64 .rsp = rb7.readReg64 .rsp ∧ rb8.rflags.df = rb7.rflags.df ∧
         rb8.readReg64 .rbx = rb7.readReg64 .rbx ∧ rb8.readReg64 .rbp = rb7.readReg64 .rbp ∧
         rb8.readReg64 .r12 = rb7.readReg64 .r12 ∧ rb8.readReg64 .r13 = rb7.readReg64 .r13 ∧
         rb8.readReg64 .r14 = rb7.readReg64 .r14 ∧ rb8.readReg64 .r15 = rb7.readReg64 .r15 ∧
         rb8.readReg64 .r8 = 0#64⌝ ∗ X86.regsOwn rb8 ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU32 (pl.symAddr "__default_stacksize") .full dssOut) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb8 => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun dssOut => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hr8sp, hr8df, hr8bx, hr8bp, hr8_12, hr8_13, hr8_14, hr8_15, hr8_r8⟩ => ?_
  -- 0x86..0x169 via init_tls_after_loop
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb8 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (mTls + 8#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
  exact init_tls_after_loop hpl auxBase phdrAddr phnum oldFs sysinfoVal hdf hcap hcapRsp h264 hAlign2
    (hr8sp.trans h7sp) (hr8df.trans h7df) hr8_r8
    (hr8bx.trans h7bx) (hr8bp.trans h7bp) (hr8_12.trans h7_12)
    (hr8_13.trans h7_13) (hr8_14.trans h7_14) (hr8_15.trans h7_15)
    (by rw [hR18W]; exact hTgtMt18r) (by rw [hR8W]; exact hTgtMt8r) (by rw [hR20W]; exact hTgtMt20r)
    (by rw [hM18W]; exact hTgtMt18w) (by rw [hM28W]; exact hTgtMt28w) (by rw [hM20W]; exact hTgtMt20w)
    (by rw [hL20W]; exact hTgtLibc20) (by rw [hBtW]; exact hTgtBt) (by rw [hL18W]; exact hTgtLibc18)
    (by rw [hCpW]; exact hTgtCopy) (by rw [hTpW]; exact hTgtTp)
    hc86 hc89 hccd hcd0 hcd4 hcdb hcde
    hce1 hce4 hceb hcf2 hcf6 hcf8 hc103 hc109 hc10e hc111 hc118 hc11f hc123 hc12a hc131
    hc154 hc159 hc15c hc161 hc163 hc165 hc169 hc16a hc171 hc178 hc17f

end VerifiedLibraries.MuslRustX86

end
