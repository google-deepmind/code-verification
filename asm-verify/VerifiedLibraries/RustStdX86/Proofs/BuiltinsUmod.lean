/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.BuiltinsDivHelpers

import ProofLib.Core.BV.Solve
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

/-!
# Verified `__umodti3` (`VerifiedLibraries.RustStdX86.Proofs.BuiltinsUmod`)

Placement-generic `FnSpecAt` proof for `__umodti3(aLo, aHi, bLo, bHi)` (`umodti3Atom`, 197 bytes),
reusing the Knuth 2-by-1 arithmetic and symbolic step rules from `BuiltinsDiv`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.ABI ProofLib.X86.V4
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

private theorem umodti3_noReloc {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice umodti3Atom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (hle : off + len ≤ umodti3Atom.bytes.length)
    (hsub : (umodti3Atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr umodti3Atom.id) slice ⊢
      X86.codeAt (pl.atomAddr umodti3Atom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_noReloc_eq hreal rfl hle hsub

private theorem umodti3_after48 {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb rb06 rb48 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {Drop3 : X86.SepProp}
    {aLo aHi bLo bHi : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice umodti3Atom pl slice = true)
    (hbHi0 : bHi ≠ 0#64)
    (hRdi06 : rb06.readReg64 .rdi = aLo) (hRsi06 : rb06.readReg64 .rsi = aHi)
    (hR8_06 : rb06.readReg64 .r8 = bLo)
    (hCallee06 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb06.readReg64 reg = rb.readReg64 reg)
    (hPres48 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
      rb48.readReg64 reg = rb06.readReg64 reg)
    (hR10_48 : rb48.readReg64 .r10 =
      BitVec.ofNat 64 ((((aHi ++ aLo).toNat / 2) / ((bHi ++ bLo).toNat / 2 ^ (bsr64 bHi + 1))) / 2 ^ bsr64 bHi))
    (hR11_48 : rb48.readReg64 .r11 = bHi)
    (hDf48 : rb48.rflags.df = rb.rflags.df) :
    let base := pl.atomAddr umodti3Atom.id
    let sp0 := rb.readReg64 .rsp
    X86.Reaches runCfg (base + 0x48#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb48 ∗ X86.retSlot sp0 retAddr ∗
       X86.stackBytes sp0 cap ∗ Drop3)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut =
            [.int .w64 ((umod128 aLo aHi bLo bHi).truncate 64),
             .int .w64 (((umod128 aLo aHi bLo bHi) >>> 64).truncate 64)]⌝) := by
  intro base sp0
  let r := bsr64 bHi
  let q0 := ((aHi ++ aLo).toNat / 2) / ((bHi ++ bLo).toNat / 2 ^ (r + 1))
  let q1 := q0 / 2 ^ r
  let q2 := if q1 = 0 then 0 else q1 - 1
  obtain ⟨hq0Lt, hq2Lt, hq2Ble, _, hqFinEq, hrFinEq, _⟩ := knuth_div128_correct (aLo := aLo) (aHi := aHi) (bLo := bLo) hbHi0
  -- 0x48: cmp r10, 1; 0x4c: adc r10, -1
  have h48 := step_cmp_reg64_imm (cfg := runCfg) (pc := base + 0x48#64) (r := .r10) (imm := 1#64)
    (bs := [0x49#8, 0x83#8, 0xfa#8, 0x01#8]) (rb := rb48) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x48 4 [0x49#8, 0x83#8, 0xfa#8, 0x01#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h48) (by sep_perm) ?_
  let rb4c := rb48.setRFlags (computeSub .Q64 (rb48.readReg64 .r10) 1#64 false rb48.rflags.df).2
  have h4c := step_adc_reg64_imm (cfg := runCfg) (pc := base + 0x4c#64) (dst := .r10) (imm := 0xffffffffffffffff#64)
    (bs := [0x49#8, 0x83#8, 0xd2#8, 0xff#8]) (rb := rb4c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x4c 4 [0x49#8, 0x83#8, 0xd2#8, 0xff#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h4c) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb50 hrb50 => ?_
  have hq1Lt : q1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hq0Lt
  let q2Bv : BitVec 64 := BitVec.ofNat 64 q2
  have hq2BvNat : q2Bv.toNat = q2 := by
    change (BitVec.ofNat 64 q2).toNat = q2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq2Lt]
  have hR10_50 : rb50.readReg64 .r10 = q2Bv := by
    rw [hrb50, readReg64_setRFlags, readReg64_writeReg64_self]
    simp only [rb4c, readReg64_setRFlags, rflags_setRFlags', hR10_48]
    have hdec := bv64_adc_neg1_dec (BitVec.ofNat 64 q1) rb48.rflags.df
    have hdf : (computeSub .Q64 (BitVec.ofNat 64 q1) 1#64 false rb48.rflags.df).2.df = rb48.rflags.df := rfl
    rw [hdf, hdec]; simp [q2Bv, q2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq1Lt]
  have hPres50 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
      rb50.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 => by
    rw [hrb50, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h5.symm]
    simp only [rb4c, readReg64_setRFlags]; exact hPres48 reg h1 h2 h3 h4 h5 h6
  have hR11_50 : rb50.readReg64 .r11 = bHi := by
    rw [hrb50, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
    simp only [rb4c, readReg64_setRFlags, hR11_48]
  have hDf50 : rb50.rflags.df = rb.rflags.df := by
    rw [hrb50, rflags_setRFlags']; simp only [computeAdd, rb4c, rflags_setRFlags', computeSub, hDf48]
  -- 0x50: mov rcx, r11; 0x53: mov rax, r8; 0x56: mul r10; 0x59: imul rcx, r10; 0x5d: add rdx, rcx
  have h50 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x50#64) (dst := .rcx) (src := .r11)
    (bs := [0x4c#8, 0x89#8, 0xd9#8]) (rb := rb50) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x50 3 [0x4c#8, 0x89#8, 0xd9#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h50) (by sep_perm) ?_
  let rb53 := rb50.writeReg64 .rcx (rb50.readReg64 .r11)
  have h53 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x53#64) (dst := .rax) (src := .r8)
    (bs := [0x4c#8, 0x89#8, 0xc0#8]) (rb := rb53) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x53 3 [0x4c#8, 0x89#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h53) (by sep_perm) ?_
  let rb56 := rb53.writeReg64 .rax (rb53.readReg64 .r8)
  have h56 := step_mul_reg64 (cfg := runCfg) (pc := base + 0x56#64) (src := .r10)
    (bs := [0x49#8, 0xf7#8, 0xe2#8]) (rb := rb56) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind_exists_pure (umodti3_noReloc hreal 0x56 3 [0x49#8, 0xf7#8, 0xe2#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h56) (by sep_perm) fun rb59 hAgree59 => ?_
  have h59 := step_imul2_reg64 (cfg := runCfg) (pc := base + 0x59#64) (dst := .rcx) (src := .r10)
    (bs := [0x49#8, 0x0f#8, 0xaf#8, 0xca#8]) (rb := rb59) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind_exists_pure (umodti3_noReloc hreal 0x59 4 [0x49#8, 0x0f#8, 0xaf#8, 0xca#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h59) (by sep_perm) fun rb5d hAgree5d => ?_
  have h5d := step_add_reg64_reg64 (cfg := runCfg) (pc := base + 0x5d#64) (dst := .rdx) (src := .rcx)
    (bs := [0x48#8, 0x01#8, 0xca#8]) (rb := rb5d) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x5d 3 [0x48#8, 0x01#8, 0xca#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h5d) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb60 hrb60 => ?_
  have hPres60 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
      rb60.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 => by
    rw [hrb60, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm,
      ← agree_gpr hAgree5d reg, readReg64_writeReg64_of_ne _ h3.symm,
      ← agree_gpr hAgree59 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm,
      readReg64_writeReg64_of_ne _ h1.symm]
    simp only [rb56, rb53, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h3.symm]
    exact hPres50 reg h1 h2 h3 h4 h5 h6
  have hRax56 : rb56.readReg64 .rax = bLo := by
    simp [rb56, rb53, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
    rw [hPres50 .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR8_06]
  have hR10_56 : rb56.readReg64 .r10 = q2Bv := by
    simp [rb56, rb53, readReg64_writeReg64_of_ne, hR10_50]
  have hRax60 : rb60.readReg64 .rax = BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat) := by
    rw [hrb60, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      ← agree_gpr hAgree5d .rax, readReg64_writeReg64_of_ne _ (by decide),
      ← agree_gpr hAgree59 .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self, hRax56, hR10_56]
  have hRdx60 : rb60.readReg64 .rdx = BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) + bHi * q2Bv := by
    rw [hrb60, readReg64_setRFlags, readReg64_writeReg64_self]
    have hd5d : rb5d.readReg64 .rdx = BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) := by
      rw [← agree_gpr hAgree5d .rdx, readReg64_writeReg64_of_ne _ (by decide),
        ← agree_gpr hAgree59 .rdx, readReg64_setRFlags, readReg64_writeReg64_self, hRax56, hR10_56]
    have hc5d : rb5d.readReg64 .rcx = bHi * q2Bv := by
      rw [← agree_gpr hAgree5d .rcx, readReg64_writeReg64_self,
        ← agree_gpr hAgree59 .rcx, ← agree_gpr hAgree59 .r10]
      simp [rb56, rb53, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        hR11_50, hR10_50]
    rw [hd5d, hc5d]
  have hR11_60 : rb60.readReg64 .r11 = bHi := by
    rw [hrb60, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      ← agree_gpr hAgree5d .r11, readReg64_writeReg64_of_ne _ (by decide),
      ← agree_gpr hAgree59 .r11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide)]
    simp [rb56, rb53, readReg64_writeReg64_of_ne, hR11_50]
  have hDf60 : rb60.rflags.df = rb.rflags.df := by
    rw [hrb60, rflags_setRFlags']; simp only [computeAdd]
    rw [← agree_df hAgree5d, rflags_writeReg64', ← agree_df hAgree59, rflags_setRFlags']
    simp only [rb56, rb53, rflags_writeReg64', hDf50]
  -- 0x60: sub rdi, rax; 0x63: sbb rsi, rdx; 0x66: xor eax, eax
  have h60 := step_sub_reg64_reg64 (cfg := runCfg) (pc := base + 0x60#64) (dst := .rdi) (src := .rax)
    (bs := [0x48#8, 0x29#8, 0xc7#8]) (rb := rb60) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x60 3 [0x48#8, 0x29#8, 0xc7#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h60) (by sep_perm) ?_
  let rb63 := (rb60.writeReg64 .rdi (rb60.readReg64 .rdi - rb60.readReg64 .rax)).setRFlags
    (computeSub .Q64 (rb60.readReg64 .rdi) (rb60.readReg64 .rax) false rb60.rflags.df).2
  have h63 := step_sbb_reg64_reg64 (cfg := runCfg) (pc := base + 0x63#64) (dst := .rsi) (src := .rdx)
    (bs := [0x48#8, 0x19#8, 0xd6#8]) (rb := rb63) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x63 3 [0x48#8, 0x19#8, 0xd6#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h63) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb66 hrb66 => ?_
  have h66 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x66#64) (r := .rax)
    (bs := [0x31#8, 0xc0#8]) (rb := rb66) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind_exists_pure (umodti3_noReloc hreal 0x66 2 [0x31#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h66) (by sep_perm) fun rb68 hAgree68 => ?_
  let pLo := BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)
  let pHi := BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) + bHi * q2Bv
  let subLo := computeSub .Q64 aLo pLo false rb.rflags.df
  let subHi := computeSub .Q64 aHi pHi subLo.2.cf rb.rflags.df
  have hRdi68 : rb68.readReg64 .rdi = subLo.1 := by
    rw [← agree_gpr hAgree68 .rdi, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      hrb66, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
    simp [rb63, readReg64_setRFlags, readReg64_writeReg64_self,
      hPres60 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hRdi06, hRax60, subLo, pLo, computeSub_Q64_val]
  have hRsi68 : rb68.readReg64 .rsi = subHi.1 := by
    rw [← agree_gpr hAgree68 .rsi, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      hrb66, readReg64_setRFlags, readReg64_writeReg64_self]
    simp [rb63, readReg64_setRFlags, rflags_setRFlags', readReg64_writeReg64_of_ne,
      hPres60 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hPres60 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hRsi06, hRdi06, hRax60, hRdx60, hDf60, subHi, subLo, pLo, pHi]
    rfl
  have hRax68 : rb68.readReg64 .rax = 0#64 := by
    rw [← agree_gpr hAgree68 .rax, readReg64_setRFlags, readReg64_writeReg64_self]
  have hR8_68 : rb68.readReg64 .r8 = bLo := by
    rw [← agree_gpr hAgree68 .r8, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      hrb66, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
    simp [rb63, readReg64_setRFlags, readReg64_writeReg64_of_ne]
    rw [hPres60 .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR8_06]
  have hR11_68 : rb68.readReg64 .r11 = bHi := by
    rw [← agree_gpr hAgree68 .r11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      hrb66, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
    simp [rb63, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR11_60]
  have hCal68 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb68.readReg64 reg = rb.readReg64 reg := fun reg hreg => by
    have h1 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h3 : .rcx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h4 : .r9 ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h5 : .r10 ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h6 : .r11 ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h7 : .rsi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h8 : .rdi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [← agree_gpr hAgree68 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1,
      hrb66, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h7]
    simp only [rb63, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h8]
    rw [hPres60 reg h1.symm h2.symm h3.symm h4.symm h5.symm h6.symm]
    exact hCallee06 reg hreg
  have hDf68 : rb68.rflags.df = rb.rflags.df := by
    rw [← agree_df hAgree68, rflags_setRFlags']; simp only [computeLogicFlags]
    rw [hrb66, rflags_setRFlags']; simp only [computeSub, rb63, rflags_setRFlags', hDf60]
  -- 0x68: cmp rdi, r8; 0x6b: mov rcx, rsi; 0x6e: sbb rcx, r11
  have h68 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x68#64) (r1 := .rdi) (r2 := .r8)
    (bs := [0x4c#8, 0x39#8, 0xc7#8]) (rb := rb68) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x68 3 [0x4c#8, 0x39#8, 0xc7#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h68) (by sep_perm) ?_
  let rb6b := rb68.setRFlags (computeSub .Q64 (rb68.readReg64 .rdi) (rb68.readReg64 .r8) false rb68.rflags.df).2
  have h6b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x6b#64) (dst := .rcx) (src := .rsi)
    (bs := [0x48#8, 0x89#8, 0xf1#8]) (rb := rb6b) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x6b 3 [0x48#8, 0x89#8, 0xf1#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h6b) (by sep_perm) ?_
  let rb6e := rb6b.writeReg64 .rcx (rb6b.readReg64 .rsi)
  have h6e := step_sbb_reg64_reg64 (cfg := runCfg) (pc := base + 0x6e#64) (dst := .rcx) (src := .r11)
    (bs := [0x4c#8, 0x19#8, 0xd9#8]) (rb := rb6e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x6e 3 [0x4c#8, 0x19#8, 0xd9#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h6e) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb71 hrb71 => ?_
  let cfCmp1 := (computeSub .Q64 subLo.1 bLo false rb.rflags.df).2.cf
  let cfCmp2 := (computeSub .Q64 subHi.1 bHi cfCmp1 rb.rflags.df).2.cf
  have hCf71 : rb71.rflags.cf = cfCmp2 := by
    rw [hrb71, rflags_setRFlags']
    simp [rb6e, rb6b, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
      readReg64_setRFlags, rflags_setRFlags', rflags_writeReg64', hRdi68, hRsi68, hR8_68, hR11_68, hDf68, cfCmp2, cfCmp1]
    rfl
  have hDf71 : rb71.rflags.df = rb.rflags.df := by
    rw [hrb71, rflags_setRFlags']; simp only [computeSub, rb6e, rflags_writeReg64', rb6b, rflags_setRFlags', hDf68]
  -- 0x71: cmovb r11, rax; 0x75: cmovb r8, rax; 0x79: sub rdi, r8; 0x7c: sbb rsi, r11
  have h71 := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x71#64) (cc := .b) (dst := .r11) (src := .rax)
    (bs := [0x4c#8, 0x0f#8, 0x42#8, 0xd8#8]) (rb := rb71) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x71 4 [0x4c#8, 0x0f#8, 0x42#8, 0xd8#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h71) (by sep_perm) ?_
  let rb75 := if X86.evalCond .b rb71.rflags then rb71.writeReg64 .r11 (rb71.readReg64 .rax) else rb71
  have h75 := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x75#64) (cc := .b) (dst := .r8) (src := .rax)
    (bs := [0x4c#8, 0x0f#8, 0x42#8, 0xc0#8]) (rb := rb75) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x75 4 [0x4c#8, 0x0f#8, 0x42#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h75) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb79 hrb79 => ?_
  have h79 := step_sub_reg64_reg64 (cfg := runCfg) (pc := base + 0x79#64) (dst := .rdi) (src := .r8)
    (bs := [0x4c#8, 0x29#8, 0xc7#8]) (rb := rb79) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x79 3 [0x4c#8, 0x29#8, 0xc7#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h79) (by sep_perm) ?_
  let rb7c := (rb79.writeReg64 .rdi (rb79.readReg64 .rdi - rb79.readReg64 .r8)).setRFlags
    (computeSub .Q64 (rb79.readReg64 .rdi) (rb79.readReg64 .r8) false rb79.rflags.df).2
  have h7c := step_sbb_reg64_reg64 (cfg := runCfg) (pc := base + 0x7c#64) (dst := .rsi) (src := .r11)
    (bs := [0x4c#8, 0x19#8, 0xde#8]) (rb := rb7c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x7c 3 [0x4c#8, 0x19#8, 0xde#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h7c) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb7f hrb7f => ?_
  -- 0x7f: mov rax, rdi; 0x82: mov rdx, rsi; 0x85: ret
  have h7f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x7f#64) (dst := .rax) (src := .rdi)
    (bs := [0x48#8, 0x89#8, 0xf8#8]) (rb := rb7f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x7f 3 [0x48#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h7f) (by sep_perm) ?_
  let rb82 := rb7f.writeReg64 .rax (rb7f.readReg64 .rdi)
  have h82 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x82#64) (dst := .rdx) (src := .rsi)
    (bs := [0x48#8, 0x89#8, 0xf2#8]) (rb := rb82) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x82 3 [0x48#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h82) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb85 hrb85 => ?_
  have hKnuth := bv64_mul_sub_sbb_knuth (aLo := aLo) (aHi := aHi) (bLo := bLo) (bHi := bHi)
    (q2 := q2Bv) (df1 := rb.rflags.df) (df2 := rb.rflags.df) (df3 := rb.rflags.df)
    (df4 := rb.rflags.df) (df5 := rb.rflags.df) (df6 := rb.rflags.df) (df7 := rb.rflags.df)
    (by rw [hq2BvNat]; exact hq2Ble)
  obtain ⟨_, _, _, hRemFinNat⟩ := hKnuth
  have hRdi79 : rb79.readReg64 .rdi = subLo.1 := by
    rw [hrb79]; cases X86.evalCond .b rb75.rflags <;> simp [readReg64_writeReg64_of_ne]
    all_goals (dsimp only [rb75]; cases X86.evalCond .b rb71.rflags <;> simp [hrb71, rb6e, rb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRdi68])
  have hRsi79 : rb79.readReg64 .rsi = subHi.1 := by
    rw [hrb79]; cases X86.evalCond .b rb75.rflags <;> simp [readReg64_writeReg64_of_ne]
    all_goals (dsimp only [rb75]; cases X86.evalCond .b rb71.rflags <;> simp [hrb71, rb6e, rb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsi68])
  have hRf75 : rb75.rflags = rb71.rflags := by
    dsimp only [rb75]; split <;> simp [rflags_writeReg64']
  have hR8_79 : rb79.readReg64 .r8 = if cfCmp2 then 0#64 else bLo := by
    rw [hrb79, show X86.evalCond .b rb75.rflags = cfCmp2 by simp [X86.evalCond, hRf75, hCf71]]
    by_cases hcf : cfCmp2 = true
    · simp only [hcf, ↓reduceIte, readReg64_writeReg64_self]
      dsimp only [rb75]; rw [show X86.evalCond .b rb71.rflags = true by simp [X86.evalCond, hCf71, hcf]]
      simp [hrb71, rb6e, rb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRax68]
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      dsimp only [rb75]; rw [show X86.evalCond .b rb71.rflags = false by simp [X86.evalCond, hCf71, hcf]]
      simp [hrb71, rb6e, rb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR8_68]
  have hR11_79 : rb79.readReg64 .r11 = if cfCmp2 then 0#64 else bHi := by
    rw [hrb79, show X86.evalCond .b rb75.rflags = cfCmp2 by simp [X86.evalCond, hRf75, hCf71]]
    by_cases hcf : cfCmp2 = true
    · simp [hcf, readReg64_writeReg64_of_ne]
      dsimp only [rb75]; rw [show X86.evalCond .b rb71.rflags = true by simp [X86.evalCond, hCf71, hcf]]
      simp [hrb71, rb6e, rb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, hRax68]
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      dsimp only [rb75]; rw [show X86.evalCond .b rb71.rflags = false by simp [X86.evalCond, hCf71, hcf]]
      simp [hrb71, rb6e, rb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR11_68]
  have hDf79 : rb79.rflags.df = rb.rflags.df := by
    rw [hrb79]; cases X86.evalCond .b rb75.rflags <;> simp [rflags_writeReg64', hRf75, hDf71]
  have hRax85 : rb85.readReg64 .rax = (computeSub .Q64 subLo.1 (if cfCmp2 then 0#64 else bLo) false rb.rflags.df).1 := by
    rw [hrb85, readReg64_writeReg64_of_ne _ (by decide)]; dsimp only [rb82]
    rw [readReg64_writeReg64_self, hrb7f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
    simp only [rb7c, readReg64_setRFlags, readReg64_writeReg64_self, hRdi79, hR8_79,
      computeSub_Q64_val, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  have hRdx85 : rb85.readReg64 .rdx = (computeSub .Q64 subHi.1 (if cfCmp2 then 0#64 else bHi)
      (computeSub .Q64 subLo.1 (if cfCmp2 then 0#64 else bLo) false rb.rflags.df).2.cf rb.rflags.df).1 := by
    rw [hrb85, readReg64_writeReg64_self]; dsimp only [rb82]
    rw [readReg64_writeReg64_of_ne _ (by decide), hrb7f, readReg64_setRFlags, readReg64_writeReg64_self]
    simp [rb7c, readReg64_setRFlags, rflags_setRFlags', readReg64_writeReg64_of_ne,
      hRsi79, hRdi79, hR8_79, hR11_79, hDf79]
    rfl
  have hRemLoHi : (umod128 aLo aHi bLo bHi).truncate 64 = rb85.readReg64 .rax ∧
      ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64 = rb85.readReg64 .rdx := by
    apply bv128_lo_hi_of_toNat
    have hModNat : (umod128 aLo aHi bLo bHi).toNat = (aHi ++ aLo).toNat % (bHi ++ bLo).toNat := by
      simp [umod128, BitVec.toNat_umod]
    rw [hModNat, hRax85, hRdx85]
    have hr' := hrFinEq
    have hq2' : (if (aHi ++ aLo).toNat / 2 / ((bHi ++ bLo).toNat / 2 ^ (bsr64 bHi + 1)) / 2 ^ bsr64 bHi = 0 then 0
        else (aHi ++ aLo).toNat / 2 / ((bHi ++ bLo).toNat / 2 ^ (bsr64 bHi + 1)) / 2 ^ bsr64 bHi - 1) = q2Bv.toNat :=
      hq2BvNat.symm
    rw [hq2'] at hr'
    exact hr'.symm.trans hRemFinNat.symm
  have hCal85 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb85.readReg64 reg = rb.readReg64 reg := fun reg hreg => by
    have h1 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h3 : .rsi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h4 : .rdi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h5 : .r8 ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h6 : .r11 ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h7 : .rcx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrb85, readReg64_writeReg64_of_ne _ h1]; dsimp only [rb82]
    rw [readReg64_writeReg64_of_ne _ h2, hrb7f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h3]
    simp only [rb7c, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h4]
    rw [hrb79]; cases X86.evalCond .b rb75.rflags <;> simp only [↓reduceIte, Bool.false_eq_true, readReg64_writeReg64_of_ne _ h5]
    all_goals (dsimp only [rb75]; cases X86.evalCond .b rb71.rflags <;>
      simp only [↓reduceIte, Bool.false_eq_true, readReg64_writeReg64_of_ne _ h6, hrb71, rb6e, rb6b,
        readReg64_setRFlags, readReg64_writeReg64_of_ne _ h7, hCal68 reg hreg])
  refine X86.Reaches.mono_pre (by sep_perm)
    (ret_sysv6Ret2_pure (base := base) (retAddr := retAddr) (off := 0x85) (cap := cap)
      (rb0 := rb) (rb := rb85)
      (qLo := (umod128 aLo aHi bLo bHi).truncate 64)
      (qHi := ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64) hNoExt
      (umodti3_noReloc hreal 0x85 1 [0xc3#8] (by decide +kernel) (by decide +kernel))
      (hCal85 .rsp (Or.inl rfl)) (hCal85 .rbp (Or.inr (Or.inl rfl)))
      (hCal85 .rbx (Or.inr (Or.inr (Or.inl rfl)))) (hCal85 .r12 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (hCal85 .r13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (hCal85 .r14 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      (hCal85 .r15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      (by rw [hrb85, rflags_writeReg64']; dsimp only [rb82]
          rw [rflags_writeReg64', hrb7f, rflags_setRFlags']
          simp only [computeSub, rb7c, rflags_setRFlags', hDf79])
      hRemLoHi.1.symm hRemLoHi.2.symm)

private theorem umodti3_after2e {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb rb06 rb2e : X86Regs} {retAddr : BitVec 64} {cap : Nat} {Drop2 : X86.SepProp}
    {aLo aHi bLo bHi : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice umodti3Atom pl slice = true)
    (hbHi0 : bHi ≠ 0#64)
    (hRdi06 : rb06.readReg64 .rdi = aLo) (hRsi06 : rb06.readReg64 .rsi = aHi)
    (hR8_06 : rb06.readReg64 .r8 = bLo)
    (hCallee06 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb06.readReg64 reg = rb.readReg64 reg)
    (hPres2e : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
      rb2e.readReg64 reg = rb06.readReg64 reg)
    (hR9_2e : rb2e.readReg64 .r9 = BitVec.ofNat 64 (bsr64 bHi))
    (hR10_2e : rb2e.readReg64 .r10 =
      if bsr64 bHi = 63 then bHi else (bHi <<< (64 - (bsr64 bHi + 1))) ||| (bLo >>> (bsr64 bHi + 1)))
    (hR11_2e : rb2e.readReg64 .r11 = bHi)
    (hDf2e : rb2e.rflags.df = rb.rflags.df) :
    let base := pl.atomAddr umodti3Atom.id
    let sp0 := rb.readReg64 .rsp
    X86.Reaches runCfg (base + 0x2e#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb2e ∗ X86.retSlot sp0 retAddr ∗
       X86.stackBytes sp0 cap ∗ Drop2)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut =
            [.int .w64 ((umod128 aLo aHi bLo bHi).truncate 64),
             .int .w64 (((umod128 aLo aHi bLo bHi) >>> 64).truncate 64)]⌝) := by
  intro base sp0
  obtain ⟨_, hrLt, _, _⟩ := highestSetBitAux_eq_some_bsr64 hbHi0
  let r := bsr64 bHi
  let d : BitVec 64 := if r = 63 then bHi else (bHi <<< (64 - (r + 1))) ||| (bLo >>> (r + 1))
  obtain ⟨hdEq, hdGe, _⟩ := bv64_shrd_bHi_eq_div (bLo := bLo) hbHi0
  have hdEq' : d.toNat = (bHi ++ bLo).toNat / 2 ^ (r + 1) := by
    simpa [d, r, bv64_and_mask64', BitVec.or_comm] using hdEq
  have hdGe' : 2 ^ 63 ≤ d.toNat := by
    simpa [d, r, bv64_and_mask64', BitVec.or_comm] using hdGe
  obtain ⟨hq0Lt, _, _, _, _, _, _⟩ := knuth_div128_correct (aLo := aLo) (aHi := aHi) (bLo := bLo) hbHi0
  -- 0x2e: mov rax, rsi; 0x31: shld rax, rdi, 0x3f; 0x36: mov rdx, rsi; 0x39: shr rdx, 1
  have h2e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x2e#64) (dst := .rax) (src := .rsi)
    (bs := [0x48#8, 0x89#8, 0xf0#8]) (rb := rb2e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x2e 3 [0x48#8, 0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h2e) (by sep_perm) ?_
  let rb31 := rb2e.writeReg64 .rax (rb2e.readReg64 .rsi)
  have h31 := step_shld_reg64_reg64_imm (cfg := runCfg) (pc := base + 0x31#64) (dst := .rax) (src := .rdi) (imm := 0x3f#8)
    (bs := [0x48#8, 0x0f#8, 0xa4#8, 0xf8#8, 0x3f#8]) (rb := rb31) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  refine step_bind_exists_pure (umodti3_noReloc hreal 0x31 5 [0x48#8, 0x0f#8, 0xa4#8, 0xf8#8, 0x3f#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h31) (by sep_perm) fun rb36 hAgree36 => ?_
  have h36 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x36#64) (dst := .rdx) (src := .rsi)
    (bs := [0x48#8, 0x89#8, 0xf2#8]) (rb := rb36) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x36 3 [0x48#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h36) (by sep_perm) ?_
  let rb39 := rb36.writeReg64 .rdx (rb36.readReg64 .rsi)
  have h39 := step_shr_reg64_one (cfg := runCfg) (pc := base + 0x39#64) (dst := .rdx)
    (bs := [0x48#8, 0xd1#8, 0xea#8]) (rb := rb39) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind_exists_pure (umodti3_noReloc hreal 0x39 3 [0x48#8, 0xd1#8, 0xea#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h39) (by sep_perm) fun rb3c hAgree3c => ?_
  have hPres3c : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
      rb3c.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 => by
    rw [← agree_gpr hAgree3c reg, readReg64_writeReg64_of_ne _ h2.symm]
    simp only [rb39, readReg64_writeReg64_of_ne _ h2.symm]
    rw [← agree_gpr hAgree36 reg, readReg64_writeReg64_of_ne _ h1.symm]
    simp only [rb31, readReg64_writeReg64_of_ne _ h1.symm]
    exact hPres2e reg h1 h2 h3 h4 h5 h6
  have hRax3c : rb3c.readReg64 .rax = (aHi <<< 63) ||| (aLo >>> 1) := by
    rw [← agree_gpr hAgree3c .rax, readReg64_writeReg64_of_ne _ (by decide)]
    dsimp only [rb39]; rw [readReg64_writeReg64_of_ne _ (by decide),
      ← agree_gpr hAgree36 .rax, readReg64_writeReg64_self]
    simp [rb31, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, bv64_and_mask64',
      hPres2e .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hPres2e .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hRsi06, hRdi06]
  have hRdx3c : rb3c.readReg64 .rdx = aHi >>> 1 := by
    rw [← agree_gpr hAgree3c .rdx, readReg64_writeReg64_self]
    dsimp only [rb39]; rw [readReg64_writeReg64_self,
      ← agree_gpr hAgree36 .rsi, readReg64_writeReg64_of_ne _ (by decide)]
    simp [rb31, readReg64_writeReg64_of_ne,
      hPres2e .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRsi06]
  have hR9_3c : rb3c.readReg64 .r9 = BitVec.ofNat 64 r := by
    rw [← agree_gpr hAgree3c .r9, readReg64_writeReg64_of_ne _ (by decide)]
    dsimp only [rb39]; rw [readReg64_writeReg64_of_ne _ (by decide),
      ← agree_gpr hAgree36 .r9, readReg64_writeReg64_of_ne _ (by decide)]
    simp [rb31, readReg64_writeReg64_of_ne, hR9_2e, r]
  have hR10_3c : rb3c.readReg64 .r10 = d := by
    rw [← agree_gpr hAgree3c .r10, readReg64_writeReg64_of_ne _ (by decide)]
    dsimp only [rb39]; rw [readReg64_writeReg64_of_ne _ (by decide),
      ← agree_gpr hAgree36 .r10, readReg64_writeReg64_of_ne _ (by decide)]
    simp [rb31, readReg64_writeReg64_of_ne, hR10_2e, d, r]
  have hR11_3c : rb3c.readReg64 .r11 = bHi := by
    rw [← agree_gpr hAgree3c .r11, readReg64_writeReg64_of_ne _ (by decide)]
    dsimp only [rb39]; rw [readReg64_writeReg64_of_ne _ (by decide),
      ← agree_gpr hAgree36 .r11, readReg64_writeReg64_of_ne _ (by decide)]
    simp [rb31, readReg64_writeReg64_of_ne, hR11_2e]
  have hDf3c : rb3c.rflags.df = rb.rflags.df := by
    rw [← agree_df hAgree3c, rflags_writeReg64']
    simp only [rb39, rflags_writeReg64']
    rw [← agree_df hAgree36, rflags_writeReg64']
    simp only [rb31, rflags_writeReg64', hDf2e]
  have hdNe : d ≠ 0#64 := fun h => by rw [h] at hdGe'; simp at hdGe'
  have hNumEq : (aHi >>> 1).toNat <<< 64 ||| ((aHi <<< 63) ||| (aLo >>> 1)).toNat = (aHi ++ aLo).toNat / 2 := by
    simpa [bv64_and_mask64'] using (bv64_shld63_div2 aLo aHi).1
  -- 0x3c: div r10; 0x3f: mov r10, rax; 0x42: mov ecx, r9d
  have h3c := step_div_reg64 (cfg := runCfg) (pc := base + 0x3c#64) (src := .r10)
    (bs := [0x49#8, 0xf7#8, 0xf2#8]) (rb := rb3c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    (by rw [hR10_3c]; exact hdNe) (by rw [hRdx3c, hRax3c, hR10_3c, hNumEq, hdEq']; exact hq0Lt)
  refine step_bind_exists_pure (umodti3_noReloc hreal 0x3c 3 [0x49#8, 0xf7#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h3c) (by sep_perm) fun rb3f hAgree3f => ?_
  have h3f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x3f#64) (dst := .r10) (src := .rax)
    (bs := [0x49#8, 0x89#8, 0xc2#8]) (rb := rb3f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x3f 3 [0x49#8, 0x89#8, 0xc2#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h3f) (by sep_perm) ?_
  let rb42 := rb3f.writeReg64 .r10 (rb3f.readReg64 .rax)
  have h42 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x42#64) (dst := .rcx) (src := .r9)
    (bs := [0x44#8, 0x89#8, 0xc9#8]) (rb := rb42) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (umodti3_noReloc hreal 0x42 3 [0x44#8, 0x89#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h42) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb45 hrb45 => ?_
  let q0 := ((aHi ++ aLo).toNat / 2) / ((bHi ++ bLo).toNat / 2 ^ (r + 1))
  let q1 := q0 / 2 ^ r
  let q2 := if q1 = 0 then 0 else q1 - 1
  have hR10_45 : rb45.readReg64 .r10 = BitVec.ofNat 64 q0 := by
    rw [hrb45]; simp [rb42, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    rw [← agree_gpr hAgree3f .rax, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
      hRdx3c, hRax3c, hR10_3c, hNumEq, hdEq']
  have hCl45 : (rb45.readReg8 .cl).toNat &&& 63 = r := by
    rw [hrb45, readReg8_cl, readReg64_writeReg64_self]
    dsimp only [rb42]
    rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree3f .r9,
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hR9_3c,
      bv64_trunc32_zext64_trunc8]
    have h1 : (BitVec.ofNat 64 r).truncate 8 = BitVec.ofNat 8 r := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 8 by omega)]
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 8 by omega)]
    have hand : r &&& 63 = r % 64 := by simpa using Nat.and_two_pow_sub_one_eq_mod r 6
    have hmod : r % 64 = r := Nat.mod_eq_of_lt hrLt
    omega
  have hPres45 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
      rb45.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 => by
    rw [hrb45]; simp only [rb42, readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h5.symm]
    rw [← agree_gpr hAgree3f reg, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm]
    exact hPres3c reg h1 h2 h3 h4 h5 h6
  have hR11_45 : rb45.readReg64 .r11 = bHi := by
    rw [hrb45]; simp [rb42, readReg64_writeReg64_of_ne]
    rw [← agree_gpr hAgree3f .r11, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hR11_3c]
  have hDf45 : rb45.rflags.df = rb.rflags.df := by
    rw [hrb45]; simp only [rb42, rflags_writeReg64']
    rw [← agree_df hAgree3f, rflags_writeReg64', rflags_writeReg64', hDf3c]
  -- Dispatch `0x45: shr r10, cl` (`r = 0` vs `r > 0`)
  by_cases hr0 : r = 0
  · have h45 := step_shr_reg64_cl_zero (cfg := runCfg) (pc := base + 0x45#64) (dst := .r10)
      (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb45) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      (by rw [hCl45, hr0])
    refine step_bind (umodti3_noReloc hreal 0x45 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h45) (by sep_perm) ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (umodti3_after48 (rb48 := rb45) hNoExt hreal hbHi0 hRdi06 hRsi06 hR8_06 hCallee06 hPres45
        (by rw [hR10_45]; dsimp only [q0]; simp only [r] at hr0 ⊢; rw [hr0]; simp) hR11_45 hDf45)
  · have h45 := step_shr_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x45#64) (dst := .r10) (c := r)
      (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb45) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      hCl45 (by omega) (by omega)
    refine step_bind_exists_pure (umodti3_noReloc hreal 0x45 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h45) (by sep_perm) fun rb48 hAgree48 => ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (umodti3_after48 (rb48 := rb48) hNoExt hreal hbHi0 hRdi06 hRsi06 hR8_06 hCallee06
        (fun reg h1 h2 h3 h4 h5 h6 => by
          rw [← agree_gpr hAgree48 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h5.symm]
          exact hPres45 reg h1 h2 h3 h4 h5 h6)
        (by rw [← agree_gpr hAgree48 .r10, readReg64_setRFlags, readReg64_writeReg64_self, hR10_45]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hq0Lt, Nat.shiftRight_eq_div_pow,
              Nat.mod_eq_of_lt (show q1 < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hq0Lt)])
        (by rw [← agree_gpr hAgree48 .r11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR11_45])
        (by rw [← agree_df hAgree48, rflags_setRFlags']; exact hDf45))

/-- Placement-generic `FnSpecAt` proof for `__umodti3` (`umodti3Atom`, 197 bytes). -/
public theorem umodti3_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (aLo aHi bLo bHi : BitVec 64)
    (hAddr : pl.symAddr umodti3Sym = pl.atomAddr umodti3Atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded umodti3Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.symAddr umodti3Sym) ctx (umodti3FnSpec aLo aHi bLo bHi tls) := by
  intro rb retAddr cap _hAlign _hDf _hCap
  rw [hAddr]
  dsimp only [umodti3FnSpec]
  rw [readCallConvArgs_sysv6Ret2]
  dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb.readReg64 .rdi = aLo ∧ rb.readReg64 .rsi = aHi ∧
          rb.readReg64 .rdx = bLo ∧ rb.readReg64 .rcx = bHi ∧ (bHi ++ bLo) ≠ 0#128⌝ ∗
         (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
  refine X86.reaches_pure_elim fun hArgs => ?_
  obtain ⟨hRdi0, hRsi0, hRdx0, hRcx0, hBne⟩ := hArgs
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hCode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  let base := pl.atomAddr umodti3Atom.id
  let sp0 := rb.readReg64 .rsp
  -- 0x00: mov r8, rdx (49 89 d0)
  have h00 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0#64) (dst := .r8) (src := .rdx)
    (bs := [0x49#8, 0x89#8, 0xd0#8]) (rb := rb) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  rw [BitVec.add_zero] at h00
  refine step_bind (by simpa using umodti3_noReloc hreal 0x0 3 [0x49#8, 0x89#8, 0xd0#8] (by decide +kernel) (by decide +kernel))
    h00 (by sep_perm) ?_
  let rb03 := rb.writeReg64 .r8 (rb.readReg64 .rdx)
  -- 0x03: test rcx, rcx (48 85 c9)
  have h03 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x3#64) (r1 := .rcx) (r2 := .rcx)
    (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb03) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind_exists_pure (umodti3_noReloc hreal 0x3 3 [0x48#8, 0x85#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h03) (by sep_perm) fun rb06 hAgree06 => ?_
  have hRdi06 : rb06.readReg64 .rdi = aLo := by
    have := agree_gpr hAgree06 .rdi; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRdi0] using this.symm
  have hRsi06 : rb06.readReg64 .rsi = aHi := by
    have := agree_gpr hAgree06 .rsi; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsi0] using this.symm
  have hR8_06 : rb06.readReg64 .r8 = bLo := by
    have := agree_gpr hAgree06 .r8; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_self, hRdx0] using this.symm
  have hRcx06 : rb06.readReg64 .rcx = bHi := by
    have := agree_gpr hAgree06 .rcx; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRcx0] using this.symm
  have hCallee06 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb06.readReg64 reg = rb.readReg64 reg := fun reg hreg => by
    have hne : .r8 ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have := agree_gpr hAgree06 reg; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne] using this.symm
  have hDf06 : rb06.rflags.df = rb.rflags.df := by
    have := agree_df hAgree06; simpa [rb03, rflags_setRFlags', rflags_writeReg64', computeLogicFlags] using this.symm
  have hZf06 : rb06.rflags.zf = (bHi == 0#64) := by
    have := agree_zf hAgree06
    simpa [rb03, rflags_setRFlags', computeLogicFlags, opSizeMask, bv64_and_mask64',
      readReg64_writeReg64_of_ne, hRcx0, BitVec.and_self] using this.symm
  -- 0x06: je 0x86 (74 7e)
  have h06 := step_jcc_rel (cfg := runCfg) (pc := base + 0x6#64) (cc := .e) (disp := 0x7e#64)
    (bs := [0x74#8, 0x7e#8]) (rb := rb06) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  by_cases hbHi0 : bHi = 0#64
  · -- Branch `bHi = 0` (`0x86..0xc4`)
    have hbLoNe : bLo ≠ 0#64 := by
      rcases (bv128_ne_zero_iff bHi bLo).mp hBne with h | h
      · exact absurd hbHi0 h
      · exact h
    rw [show X86.evalCond .e rb06.rflags = true by simp [X86.evalCond, hZf06, hbHi0]] at h06
    refine step_bind (umodti3_noReloc hreal 0x6 2 [0x74#8, 0x7e#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h06) (by sep_perm) ?_
    -- Shared join at `0xb9`: `xor esi, esi; mov rdi, rdx; mov rax, rdi; mov rdx, rsi; ret`
    have hJoinB9 : ∀ {DropJ : X86.SepProp} (rbB9 : X86Regs),
        (∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
          rbB9.readReg64 reg = rb.readReg64 reg) →
        rbB9.readReg64 .rdx = (umod128 aLo aHi bLo bHi).truncate 64 →
        ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64 = 0#64 →
        rbB9.rflags.df = rb.rflags.df →
        X86.Reaches runCfg (base + 0xb9#64)
          (X86.codeAt base slice ∗ X86.regsOwn rbB9 ∗ X86.retSlot sp0 retAddr ∗
           X86.stackBytes sp0 cap ∗ DropJ)
          (fun pc' => ⌜pc' = retAddr⌝ ∗
            ∃ₛ rbOut : X86Regs,
              ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
              X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
              ⌜readCallConvRets sysv6Ret2Cc rbOut =
                [.int .w64 ((umod128 aLo aHi bLo bHi).truncate 64),
                 .int .w64 (((umod128 aLo aHi bLo bHi) >>> 64).truncate 64)]⌝) := by
      intro DropJ rbB9 hCalB9 hRdxB9 hRemHi0 hDfB9
      have hb9 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xb9#64) (r := .rsi)
        (bs := [0x31#8, 0xf6#8]) (rb := rbB9) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (umodti3_noReloc hreal 0xb9 2 [0x31#8, 0xf6#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hb9) (by sep_perm) fun rbBB hAgreeBB => ?_
      have hbb := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xbb#64) (dst := .rdi) (src := .rdx)
        (bs := [0x48#8, 0x89#8, 0xd7#8]) (rb := rbBB) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (umodti3_noReloc hreal 0xbb 3 [0x48#8, 0x89#8, 0xd7#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hbb) (by sep_perm) ?_
      let rbBE := rbBB.writeReg64 .rdi (rbBB.readReg64 .rdx)
      have hbe := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xbe#64) (dst := .rax) (src := .rdi)
        (bs := [0x48#8, 0x89#8, 0xf8#8]) (rb := rbBE) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (umodti3_noReloc hreal 0xbe 3 [0x48#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hbe) (by sep_perm) ?_
      let rbC1 := rbBE.writeReg64 .rax (rbBE.readReg64 .rdi)
      have hc1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xc1#64) (dst := .rdx) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf2#8]) (rb := rbC1) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (umodti3_noReloc hreal 0xc1 3 [0x48#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hc1) (by sep_perm) ?_
      refine reaches_abstract_rb fun rbC4 hrbC4 => ?_
      have hCalC4 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
          rbC4.readReg64 reg = rb.readReg64 reg := fun reg hreg => by
        have h1 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h2 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h3 : .rdi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h4 : .rsi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hrbC4, readReg64_writeReg64_of_ne _ h1]; dsimp only [rbC1, rbBE]
        rw [readReg64_writeReg64_of_ne _ h2, readReg64_writeReg64_of_ne _ h3,
          ← agree_gpr hAgreeBB reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h4]
        exact hCalB9 reg hreg
      refine X86.Reaches.mono_pre (by sep_perm)
        (ret_sysv6Ret2_pure (base := base) (retAddr := retAddr) (off := 0xc4) (cap := cap)
          (rb0 := rb) (rb := rbC4)
          (qLo := (umod128 aLo aHi bLo bHi).truncate 64)
          (qHi := ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64) hNoExt
          (umodti3_noReloc hreal 0xc4 1 [0xc3#8] (by decide +kernel) (by decide +kernel))
          (hCalC4 .rsp (Or.inl rfl)) (hCalC4 .rbp (Or.inr (Or.inl rfl)))
          (hCalC4 .rbx (Or.inr (Or.inr (Or.inl rfl)))) (hCalC4 .r12 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          (hCalC4 .r13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          (hCalC4 .r14 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          (hCalC4 .r15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
          (by rw [hrbC4, rflags_writeReg64']; dsimp only [rbC1, rbBE]
              rw [rflags_writeReg64', rflags_writeReg64', ← agree_df hAgreeBB, rflags_setRFlags']
              simp only [computeLogicFlags, hDfB9])
          (by rw [hrbC4, readReg64_writeReg64_of_ne _ (by decide)]; dsimp only [rbC1, rbBE]
              rw [readReg64_writeReg64_self, readReg64_writeReg64_self, ← agree_gpr hAgreeBB .rdx,
                readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRdxB9])
          (by rw [hrbC4, readReg64_writeReg64_self]; dsimp only [rbC1, rbBE]
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                ← agree_gpr hAgreeBB .rsi, readReg64_setRFlags, readReg64_writeReg64_self, hRemHi0]))
    -- 0x86: cmp rsi, r8 (4c 39 c6)
    have h86 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x86#64) (r1 := .rsi) (r2 := .r8)
      (bs := [0x4c#8, 0x39#8, 0xc6#8]) (rb := rb06) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (umodti3_noReloc hreal 0x86 3 [0x4c#8, 0x39#8, 0xc6#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h86) (by sep_perm) ?_
    let rb89 := rb06.setRFlags (computeSub .Q64 (rb06.readReg64 .rsi) (rb06.readReg64 .r8) false rb06.rflags.df).2
    have hCf89 : rb89.rflags.cf = decide (aHi.toNat < bLo.toNat) := by
      simp [rb89, rflags_setRFlags', hRsi06, hR8_06, computeSub_Q64_cf]
    -- 0x89: jae 0x96 (73 0b)
    have h89 := step_jcc_rel (cfg := runCfg) (pc := base + 0x89#64) (cc := .ae) (disp := 0x0b#64)
      (bs := [0x73#8, 0x0b#8]) (rb := rb89) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    by_cases hlt : aHi.toNat < bLo.toNat
    · -- Sub-branch `aHi < bLo` (`0x8b..0x95` -> `0xb9`)
      rw [show X86.evalCond .ae rb89.rflags = false by simp [X86.evalCond, hCf89, hlt]] at h89
      refine step_bind (umodti3_noReloc hreal 0x89 2 [0x73#8, 0x0b#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h89) (by sep_perm) ?_
      have h8b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x8b#64) (dst := .rax) (src := .rdi)
        (bs := [0x48#8, 0x89#8, 0xf8#8]) (rb := rb89) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (umodti3_noReloc hreal 0x8b 3 [0x48#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h8b) (by sep_perm) ?_
      let rb8e := rb89.writeReg64 .rax (rb89.readReg64 .rdi)
      have h8e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x8e#64) (dst := .rdx) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf2#8]) (rb := rb8e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (umodti3_noReloc hreal 0x8e 3 [0x48#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h8e) (by sep_perm) ?_
      refine reaches_abstract_rb fun rb91 hrb91 => ?_
      have hRax91 : rb91.readReg64 .rax = aLo := by
        rw [hrb91]; simp [rb8e, rb89, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, readReg64_setRFlags, hRdi06]
      have hRdx91 : rb91.readReg64 .rdx = aHi := by
        rw [hrb91]; simp [rb8e, rb89, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, readReg64_setRFlags, hRsi06]
      have hR8_91 : rb91.readReg64 .r8 = bLo := by
        rw [hrb91]; simp [rb8e, rb89, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR8_06]
      obtain ⟨_, hqLt, _, _, hrLo, hrHi⟩ := div128_bHi_zero_lt (aLo := aLo) hbLoNe hlt
      have h91 := step_div_reg64 (cfg := runCfg) (pc := base + 0x91#64) (src := .r8)
        (bs := [0x49#8, 0xf7#8, 0xf0#8]) (rb := rb91) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [hR8_91]; exact hbLoNe) (by rw [hRdx91, hRax91, hR8_91]; exact hqLt)
      refine step_bind_exists_pure (umodti3_noReloc hreal 0x91 3 [0x49#8, 0xf7#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h91) (by sep_perm) fun rb94 hAgree94 => ?_
      have h94 := step_jmp_rel (cfg := runCfg) (pc := base + 0x94#64) (disp := 0x23#64)
        (bs := [0xeb#8, 0x23#8]) (rb := rb94) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (umodti3_noReloc hreal 0x94 2 [0xeb#8, 0x23#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h94) (by sep_perm) ?_
      subst hbHi0
      refine X86.Reaches.mono_pre (by sep_perm)
        (hJoinB9 rb94
          (fun reg hreg => by
            have h1 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h2 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [← agree_gpr hAgree94 reg, readReg64_writeReg64_of_ne _ h1, readReg64_writeReg64_of_ne _ h2, hrb91]
            simp only [rb8e, rb89, readReg64_writeReg64_of_ne _ h1, readReg64_writeReg64_of_ne _ h2, readReg64_setRFlags]
            exact hCallee06 reg hreg)
          (by rw [← agree_gpr hAgree94 .rdx, readReg64_writeReg64_self, hRdx91, hRax91, hR8_91]; exact hrLo.symm)
          hrHi
          (by rw [← agree_df hAgree94, rflags_writeReg64', rflags_writeReg64', hrb91]
              simp [rb8e, rb89, rflags_writeReg64', rflags_setRFlags', computeSub, hDf06]))
    · -- Sub-branch `aHi ≥ bLo` (`0x96..0xb8` -> `0xb9`)
      rw [show X86.evalCond .ae rb89.rflags = true by simp [X86.evalCond, hCf89, hlt]] at h89
      refine step_bind (umodti3_noReloc hreal 0x89 2 [0x73#8, 0x0b#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h89) (by sep_perm) ?_
      have h96 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x96#64) (dst := .rax) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf0#8]) (rb := rb89) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (umodti3_noReloc hreal 0x96 3 [0x48#8, 0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h96) (by sep_perm) ?_
      let rb99 := rb89.writeReg64 .rax (rb89.readReg64 .rsi)
      have h99 := step_or_reg64_reg64 (cfg := runCfg) (pc := base + 0x99#64) (dst := .rax) (src := .r8)
        (bs := [0x4c#8, 0x09#8, 0xc0#8]) (rb := rb99) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (umodti3_noReloc hreal 0x99 3 [0x4c#8, 0x09#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h99) (by sep_perm) fun rb9c hAgree9c => ?_
      have hRax9c : rb9c.readReg64 .rax = aHi ||| bLo := by
        have := agree_gpr hAgree9c .rax
        simpa [rb99, rb89, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, hRsi06, hR8_06] using this.symm
      have h9c := step_shr_reg64_imm32 (cfg := runCfg) (pc := base + 0x9c#64) (dst := .rax)
        (bs := [0x48#8, 0xc1#8, 0xe8#8, 0x20#8]) (rb := rb9c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (umodti3_noReloc hreal 0x9c 4 [0x48#8, 0xc1#8, 0xe8#8, 0x20#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h9c) (by sep_perm) fun rba0 hAgreeA0 => ?_
      have hZfA0 : rba0.rflags.zf = (((aHi ||| bLo) >>> 32) == 0#64) := by
        have := agree_zf hAgreeA0; simpa [rflags_setRFlags', hRax9c] using this.symm
      have hPresA0 : ∀ r : Reg64, r ≠ .rax → rba0.readReg64 r = rb06.readReg64 r := fun r hr => by
        rw [← agree_gpr hAgreeA0 r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hr.symm,
          ← agree_gpr hAgree9c r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hr.symm]
        simp [rb99, rb89, readReg64_writeReg64_of_ne _ hr.symm, readReg64_setRFlags]
      have hDfA0 : rba0.rflags.df = rb.rflags.df := by
        rw [← agree_df hAgreeA0, rflags_setRFlags']; dsimp only []
        rw [← agree_df hAgree9c, rflags_setRFlags']; simp only [computeLogicFlags]
        simp [rb99, rb89, rflags_writeReg64', rflags_setRFlags', computeSub, hDf06]
      obtain ⟨hqHiLt, hr1Lt, hqLoLt, _, _, _, hrLoEq, hrHiEq⟩ := div128_bHi_zero_ge (aLo := aLo) (aHi := aHi) hbLoNe
      -- Shared join at `0xb3`: `mov rax, rdi; div r8` -> `0xb9`
      have hJoinB3 : ∀ {DropK : X86.SepProp} (rbB3 : X86Regs),
          (∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
            rbB3.readReg64 reg = rb.readReg64 reg) →
          rbB3.readReg64 .rdi = aLo →
          rbB3.readReg64 .r8 = bLo →
          rbB3.readReg64 .rdx = BitVec.ofNat 64 (aHi.toNat % bLo.toNat) →
          rbB3.rflags.df = rb.rflags.df →
          X86.Reaches runCfg (base + 0xb3#64)
            (X86.codeAt base slice ∗ X86.regsOwn rbB3 ∗ X86.retSlot sp0 retAddr ∗
             X86.stackBytes sp0 cap ∗ DropK)
            (fun pc' => ⌜pc' = retAddr⌝ ∗
              ∃ₛ rbOut : X86Regs,
                ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
                X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
                ⌜readCallConvRets sysv6Ret2Cc rbOut =
                  [.int .w64 ((umod128 aLo aHi bLo bHi).truncate 64),
                   .int .w64 (((umod128 aLo aHi bLo bHi) >>> 64).truncate 64)]⌝) := by
        intro DropK rbB3 hCalB3 hRdiB3 hR8B3 hRdxB3 hDfB3
        have hb3 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xb3#64) (dst := .rax) (src := .rdi)
          (bs := [0x48#8, 0x89#8, 0xf8#8]) (rb := rbB3) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (umodti3_noReloc hreal 0xb3 3 [0x48#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hb3) (by sep_perm) ?_
        let rbB6 := rbB3.writeReg64 .rax (rbB3.readReg64 .rdi)
        have hRaxB6 : rbB6.readReg64 .rax = aLo := by simp [rbB6, readReg64_writeReg64_self, hRdiB3]
        have hRdxB6 : rbB6.readReg64 .rdx = BitVec.ofNat 64 (aHi.toNat % bLo.toNat) := by
          simp [rbB6, readReg64_writeReg64_of_ne, hRdxB3]
        have hR8B6 : rbB6.readReg64 .r8 = bLo := by simp [rbB6, readReg64_writeReg64_of_ne, hR8B3]
        have hRdxB6Nat : (rbB6.readReg64 .rdx).toNat = aHi.toNat % bLo.toNat := by
          rw [hRdxB6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1Lt]
        have hb6 := step_div_reg64 (cfg := runCfg) (pc := base + 0xb6#64) (src := .r8)
          (bs := [0x49#8, 0xf7#8, 0xf0#8]) (rb := rbB6) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR8B6]; exact hbLoNe)
          (by rw [hRdxB6Nat, hRaxB6, hR8B6]; exact hqLoLt)
        refine step_bind_exists_pure (umodti3_noReloc hreal 0xb6 3 [0x49#8, 0xf7#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hb6) (by sep_perm) fun rbB9 hAgreeB9 => ?_
        subst hbHi0
        refine X86.Reaches.mono_pre (by sep_perm)
          (hJoinB9 rbB9
            (fun reg hreg => by
              have h1 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h2 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [← agree_gpr hAgreeB9 reg, readReg64_writeReg64_of_ne _ h1, readReg64_writeReg64_of_ne _ h2]
              simp only [rbB6, readReg64_writeReg64_of_ne _ h2]; exact hCalB3 reg hreg)
            (by rw [← agree_gpr hAgreeB9 .rdx, readReg64_writeReg64_self, hRdxB6Nat, hRaxB6, hR8B6]; exact hrLoEq.symm)
            hrHiEq
            (by rw [← agree_df hAgreeB9, rflags_writeReg64', rflags_writeReg64']; simp [rbB6, rflags_writeReg64', hDfB3]))
      -- 0xa0: je 0xac (74 0a)
      have ha0 := step_jcc_rel (cfg := runCfg) (pc := base + 0xa0#64) (cc := .e) (disp := 0x0a#64)
        (bs := [0x74#8, 0x0a#8]) (rb := rba0) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      by_cases h32 : (aHi ||| bLo) >>> 32 = 0#64
      · -- 32-bit fast path (`0xac..0xb2` -> `0xb3`)
        obtain ⟨haHi32, hbLo32⟩ := bv64_or_shr32_zero h32
        rw [show X86.evalCond .e rba0.rflags = true by simp [X86.evalCond, hZfA0, h32]] at ha0
        refine step_bind (umodti3_noReloc hreal 0xa0 2 [0x74#8, 0x0a#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using ha0) (by sep_perm) ?_
        have hac := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0xac#64) (dst := .rax) (src := .rsi)
          (bs := [0x89#8, 0xf0#8]) (rb := rba0) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (umodti3_noReloc hreal 0xac 2 [0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hac) (by sep_perm) ?_
        let rbae := rba0.writeReg64 .rax (((rba0.readReg64 .rsi).truncate 32).zeroExtend 64)
        have hae := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xae#64) (r := .rdx)
          (bs := [0x31#8, 0xd2#8]) (rb := rbae) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (umodti3_noReloc hreal 0xae 2 [0x31#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hae) (by sep_perm) fun rbb0 hAgreeB0 => ?_
        have hRaxB0 : rbb0.readReg64 .rax = aHi := by
          rw [← agree_gpr hAgreeB0 .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rbae, readReg64_writeReg64_self, hPresA0 .rsi (by decide), hRsi06, haHi32]
        have hRdxB0 : rbb0.readReg64 .rdx = 0#64 := by
          rw [← agree_gpr hAgreeB0 .rdx, readReg64_setRFlags, readReg64_writeReg64_self]
        have hR8B0 : rbb0.readReg64 .r8 = bLo := by
          rw [← agree_gpr hAgreeB0 .r8, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rbae, readReg64_writeReg64_of_ne, hPresA0 .r8 (by decide), hR8_06]
        have haHiLt32 : aHi.toNat < 2 ^ 32 := by
          rw [← haHi32]; exact Nat.lt_of_lt_of_le (BitVec.isLt (aHi.truncate 32)) (by decide)
        have hbLoLt32 : bLo.toNat < 2 ^ 32 := by
          rw [← hbLo32]; exact Nat.lt_of_lt_of_le (BitVec.isLt (bLo.truncate 32)) (by decide)
        have hqHiLt32 : aHi.toNat / bLo.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haHiLt32
        have hr1Lt32 : aHi.toNat % bLo.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) haHiLt32
        have hb0 := step_div_reg32 (cfg := runCfg) (pc := base + 0xb0#64) (src := .r8)
          (bs := [0x41#8, 0xf7#8, 0xf0#8]) (rb := rbb0) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR8B0, hbLo32]; exact hbLoNe)
          (by rw [hRdxB0, hRaxB0, hR8B0, haHi32, hbLo32]; simpa using hqHiLt32)
        refine step_bind_exists_pure (umodti3_noReloc hreal 0xb0 3 [0x41#8, 0xf7#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hb0) (by sep_perm) fun rbb3 hAgreeB3 => ?_
        refine X86.Reaches.mono_pre (by sep_perm)
          (hJoinB3 rbb3
            (fun reg hreg => by
              have h1 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h2 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [← agree_gpr hAgreeB3 reg, readReg64_writeReg64_of_ne _ h1, readReg64_writeReg64_of_ne _ h2,
                ← agree_gpr hAgreeB0 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1]
              simp only [rbae, readReg64_writeReg64_of_ne _ h2]
              rw [hPresA0 reg h2.symm]; exact hCallee06 reg hreg)
            (by rw [← agree_gpr hAgreeB3 .rdi, readReg64_writeReg64_of_ne _ (by decide),
                  readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeB0 .rdi, readReg64_setRFlags,
                  readReg64_writeReg64_of_ne _ (by decide)]
                simp [rbae, readReg64_writeReg64_of_ne, hPresA0 .rdi (by decide), hRdi06])
            (by rw [← agree_gpr hAgreeB3 .r8, readReg64_writeReg64_of_ne _ (by decide),
                  readReg64_writeReg64_of_ne _ (by decide), hR8B0])
            (by rw [← agree_gpr hAgreeB3 .rdx, readReg64_writeReg64_self, hRdxB0, hRaxB0, hR8B0]
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haHiLt32,
                  Nat.mod_eq_of_lt hbLoLt32, Nat.mod_eq_of_lt aHi.isLt, Nat.mod_eq_of_lt bLo.isLt,
                  Nat.mod_eq_of_lt hr1Lt32, Nat.mod_eq_of_lt hr1Lt])
            (by rw [← agree_df hAgreeB3, rflags_writeReg64', rflags_writeReg64', ← agree_df hAgreeB0,
                  rflags_setRFlags']; simp only [computeLogicFlags, rbae, rflags_writeReg64', hDfA0]))
      · -- 64-bit path (`0xa2..0xab` -> `0xb3`)
        rw [show X86.evalCond .e rba0.rflags = false by simp [X86.evalCond, hZfA0, h32]] at ha0
        refine step_bind (umodti3_noReloc hreal 0xa0 2 [0x74#8, 0x0a#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using ha0) (by sep_perm) ?_
        have ha2 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa2#64) (dst := .rax) (src := .rsi)
          (bs := [0x48#8, 0x89#8, 0xf0#8]) (rb := rba0) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (umodti3_noReloc hreal 0xa2 3 [0x48#8, 0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using ha2) (by sep_perm) ?_
        let rba5 := rba0.writeReg64 .rax (rba0.readReg64 .rsi)
        have ha5 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xa5#64) (r := .rdx)
          (bs := [0x31#8, 0xd2#8]) (rb := rba5) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (umodti3_noReloc hreal 0xa5 2 [0x31#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using ha5) (by sep_perm) fun rba7 hAgreeA7 => ?_
        have hRaxA7 : rba7.readReg64 .rax = aHi := by
          rw [← agree_gpr hAgreeA7 .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rba5, readReg64_writeReg64_self, hPresA0 .rsi (by decide), hRsi06]
        have hRdxA7 : rba7.readReg64 .rdx = 0#64 := by
          rw [← agree_gpr hAgreeA7 .rdx, readReg64_setRFlags, readReg64_writeReg64_self]
        have hR8A7 : rba7.readReg64 .r8 = bLo := by
          rw [← agree_gpr hAgreeA7 .r8, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rba5, readReg64_writeReg64_of_ne, hPresA0 .r8 (by decide), hR8_06]
        have ha7 := step_div_reg64 (cfg := runCfg) (pc := base + 0xa7#64) (src := .r8)
          (bs := [0x49#8, 0xf7#8, 0xf0#8]) (rb := rba7) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR8A7]; exact hbLoNe) (by rw [hRdxA7, hRaxA7, hR8A7]; simpa using hqHiLt)
        refine step_bind_exists_pure (umodti3_noReloc hreal 0xa7 3 [0x49#8, 0xf7#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using ha7) (by sep_perm) fun rbaa hAgreeAA => ?_
        have haa := step_jmp_rel (cfg := runCfg) (pc := base + 0xaa#64) (disp := 0x07#64)
          (bs := [0xeb#8, 0x07#8]) (rb := rbaa) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (umodti3_noReloc hreal 0xaa 2 [0xeb#8, 0x07#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using haa) (by sep_perm) ?_
        refine X86.Reaches.mono_pre (by sep_perm)
          (hJoinB3 rbaa
            (fun reg hreg => by
              have h1 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h2 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [← agree_gpr hAgreeAA reg, readReg64_writeReg64_of_ne _ h1, readReg64_writeReg64_of_ne _ h2,
                ← agree_gpr hAgreeA7 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1]
              simp only [rba5, readReg64_writeReg64_of_ne _ h2]
              rw [hPresA0 reg h2.symm]; exact hCallee06 reg hreg)
            (by rw [← agree_gpr hAgreeAA .rdi, readReg64_writeReg64_of_ne _ (by decide),
                  readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeA7 .rdi, readReg64_setRFlags,
                  readReg64_writeReg64_of_ne _ (by decide)]
                simp [rba5, readReg64_writeReg64_of_ne, hPresA0 .rdi (by decide), hRdi06])
            (by rw [← agree_gpr hAgreeAA .r8, readReg64_writeReg64_of_ne _ (by decide),
                  readReg64_writeReg64_of_ne _ (by decide), hR8A7])
            (by rw [← agree_gpr hAgreeAA .rdx, readReg64_writeReg64_self, hRdxA7, hRaxA7, hR8A7]; simp)
            (by rw [← agree_df hAgreeAA, rflags_writeReg64', rflags_writeReg64', ← agree_df hAgreeA7,
                  rflags_setRFlags']; simp only [computeLogicFlags, rba5, rflags_writeReg64', hDfA0]))
  · -- Branch `bHi ≠ 0` (Knuth 2-by-1, `0x08..0x85`)
    rw [show X86.evalCond .e rb06.rflags = false by simp [X86.evalCond, hZf06, hbHi0]] at h06
    refine step_bind (umodti3_noReloc hreal 0x6 2 [0x74#8, 0x7e#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h06) (by sep_perm) ?_
    obtain ⟨hbsrSome, hrLt, _, _⟩ := highestSetBitAux_eq_some_bsr64 hbHi0
    let r := bsr64 bHi
    let d : BitVec 64 := if r = 63 then bHi else (bHi <<< (64 - (r + 1))) ||| (bLo >>> (r + 1))
    obtain ⟨hdEq, hdGe, _⟩ := bv64_shrd_bHi_eq_div (bLo := bLo) hbHi0
    have hdEq' : d.toNat = (bHi ++ bLo).toNat / 2 ^ (r + 1) := by
      simpa [d, r, bv64_and_mask64', BitVec.or_comm] using hdEq
    have hdGe' : 2 ^ 63 ≤ d.toNat := by
      simpa [d, r, bv64_and_mask64', BitVec.or_comm] using hdGe
    obtain ⟨hq0Lt, hq2Lt, hq2Ble, _, hqFinEq, hrFinEq, _⟩ := knuth_div128_correct (aLo := aLo) (aHi := aHi) (bLo := bLo) hbHi0
    -- 0x08: bsr r9, rcx (4c 0f bd c9)
    have h08 := step_bsr_reg64_some (cfg := runCfg) (pc := base + 0x8#64) (dst := .r9) (src := .rcx)
      (bs := [0x4c#8, 0x0f#8, 0xbd#8, 0xc9#8]) (rb := rb06) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      (by rw [hRcx06]; exact hbsrSome)
    refine step_bind_exists_pure (umodti3_noReloc hreal 0x8 4 [0x4c#8, 0x0f#8, 0xbd#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h08) (by sep_perm) fun rb0c hAgree0c => ?_
    have hR9_0c : rb0c.readReg64 .r9 = BitVec.ofNat 64 r := by
      have := agree_gpr hAgree0c .r9; simpa [readReg64_setRFlags, readReg64_writeReg64_self] using this.symm
    have hPres0c : ∀ reg : Reg64, reg ≠ .r9 → rb0c.readReg64 reg = rb06.readReg64 reg := fun reg hne => by
      have := agree_gpr hAgree0c reg; simpa [readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne.symm] using this.symm
    have hDf0c : rb0c.rflags.df = rb.rflags.df := by
      rw [← agree_df hAgree0c, rflags_setRFlags']; exact hDf06
    -- 0x0c: mov edx, r9d; 0x0f: xor edx, 0x3f; 0x12: mov al, 0x40; 0x14: sub al, dl
    have h0c := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0xc#64) (dst := .rdx) (src := .r9)
      (bs := [0x44#8, 0x89#8, 0xca#8]) (rb := rb0c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (umodti3_noReloc hreal 0xc 3 [0x44#8, 0x89#8, 0xca#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h0c) (by sep_perm) ?_
    let rb0f := rb0c.writeReg64 .rdx (((rb0c.readReg64 .r9).truncate 32).zeroExtend 64)
    have h0f := step_xor_reg32_imm (cfg := runCfg) (pc := base + 0xf#64) (dst := .rdx) (imm := 0x3f#64)
      (bs := [0x83#8, 0xf2#8, 0x3f#8]) (rb := rb0f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (umodti3_noReloc hreal 0xf 3 [0x83#8, 0xf2#8, 0x3f#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h0f) (by sep_perm) fun rb12 hAgree12 => ?_
    have hRdx12 : rb12.readReg64 .rdx = BitVec.ofNat 64 (63 - r) := by
      have := agree_gpr hAgree12 .rdx
      rw [← this, readReg64_setRFlags, readReg64_writeReg64_self]
      have h0fEq : rb0f.readReg64 .rdx = BitVec.ofNat 64 r := by
        simp only [rb0f, readReg64_writeReg64_self, hR9_0c]
        have hall : ∀ x : Fin 64, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x.val)) = BitVec.ofNat 64 x.val := by decide
        exact hall ⟨r, hrLt⟩
      rw [h0fEq]
      have hall : ∀ x : Fin 64,
          (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.val)) ^^^ 63#64) &&& 4294967295#64 =
            BitVec.ofNat 64 (63 - x.val) := by decide
      exact hall ⟨r, hrLt⟩
    have h12 := step_mov_reg8_imm (cfg := runCfg) (pc := base + 0x12#64) (dst := .al) (imm := 0x40#64)
      (bs := [0xb0#8, 0x40#8]) (rb := rb12) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (umodti3_noReloc hreal 0x12 2 [0xb0#8, 0x40#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h12) (by sep_perm) ?_
    let rb14 := rb12.writeReg8 .al ((0x40#64).truncate 8)
    have h14 := step_sub_reg8_reg8 (cfg := runCfg) (pc := base + 0x14#64) (dst := .al) (src := .dl)
      (bs := [0x28#8, 0xd0#8]) (rb := rb14) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (umodti3_noReloc hreal 0x14 2 [0x28#8, 0xd0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h14) (by sep_perm) ?_
    refine reaches_abstract_rb fun rb16 hrb16 => ?_
    have hDl14 : rb14.readReg8 .dl = BitVec.ofNat 8 (63 - r) := by
      rw [readReg8_dl]; dsimp only [rb14]
      rw [readReg64_writeReg8_al_of_ne _ _ (by decide), hRdx12]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_ofNat]
    have hAl14 : rb14.readReg8 .al = 0x40#8 := by dsimp only [rb14]; rw [readReg8_al_writeReg8_al]; rfl
    obtain ⟨hAlEq, hClEq, hTestZf⟩ := bv64_al_sub_clz hrLt rb14.rflags.df
    have hAl16 : rb16.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
      rw [hrb16, readReg8_al, readReg64_setRFlags, ← readReg8_al, readReg8_al_writeReg8_al, hAl14, hDl14]
      have hT8 : BitVec.ofNat 8 (63 - r) = (BitVec.ofNat 64 (63 - r)).truncate 8 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.toNat_ofNat]
      rw [hT8]; exact hAlEq
    have hPres16 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → rb16.readReg64 reg = rb0c.readReg64 reg := fun reg h1 h2 => by
      rw [hrb16, readReg64_setRFlags, readReg64_writeReg8_al_of_ne _ _ h1.symm]
      dsimp only [rb14]
      rw [readReg64_writeReg8_al_of_ne _ _ h1.symm, ← agree_gpr hAgree12 reg, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ h2.symm]
      simp [rb0f, readReg64_writeReg64_of_ne _ h2.symm]
    have hDf16 : rb16.rflags.df = rb.rflags.df := by
      rw [hrb16, rflags_setRFlags']; simp only [computeSub, rb14, rflags_writeReg8_al]
      rw [← agree_df hAgree12, rflags_setRFlags']; simp only [computeLogicFlags, rb0f, rflags_writeReg64', hDf0c]
    -- 0x16: mov rdx, r8; 0x19: mov r11, rcx; 0x1c: mov ecx, eax
    have h16 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x16#64) (dst := .rdx) (src := .r8)
      (bs := [0x4c#8, 0x89#8, 0xc2#8]) (rb := rb16) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (umodti3_noReloc hreal 0x16 3 [0x4c#8, 0x89#8, 0xc2#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h16) (by sep_perm) ?_
    let rb19 := rb16.writeReg64 .rdx (rb16.readReg64 .r8)
    have h19 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x19#64) (dst := .r11) (src := .rcx)
      (bs := [0x49#8, 0x89#8, 0xcb#8]) (rb := rb19) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (umodti3_noReloc hreal 0x19 3 [0x49#8, 0x89#8, 0xcb#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h19) (by sep_perm) ?_
    let rb1c := rb19.writeReg64 .r11 (rb19.readReg64 .rcx)
    have h1c := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x1c#64) (dst := .rcx) (src := .rax)
      (bs := [0x89#8, 0xc1#8]) (rb := rb1c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (umodti3_noReloc hreal 0x1c 2 [0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h1c) (by sep_perm) ?_
    refine reaches_abstract_rb fun rb1e hrb1e => ?_
    have hRdx1e : rb1e.readReg64 .rdx = bLo := by
      rw [hrb1e]; simp [rb1c, rb19, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        hPres16 .r8 (by decide) (by decide), hPres0c .r8 (by decide), hR8_06]
    have hR11_1e : rb1e.readReg64 .r11 = bHi := by
      rw [hrb1e]; simp [rb1c, rb19, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        hPres16 .rcx (by decide) (by decide), hPres0c .rcx (by decide), hRcx06]
    have hAl1e : rb1e.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
      rw [readReg8_al, hrb1e]; simp [rb1c, rb19, readReg64_writeReg64_of_ne]
      simpa [readReg8_al, BitVec.truncate] using hAl16
    have hCl1e : rb1e.readReg8 .cl = BitVec.ofNat 8 (r + 1) := by
      rw [readReg8_cl, hrb1e, readReg64_writeReg64_self, bv64_trunc32_zext64_trunc8]
      simp [rb1c, rb19, readReg64_writeReg64_of_ne]
      simpa [readReg8_al, BitVec.truncate] using hAl16
    have hR9_1e : rb1e.readReg64 .r9 = BitVec.ofNat 64 r := by
      rw [hrb1e]; simp [rb1c, rb19, readReg64_writeReg64_of_ne, hPres16 .r9 (by decide) (by decide), hR9_0c]
    have hPres1e : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r11 →
        rb1e.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 => by
      rw [hrb1e]; simp only [rb1c, rb19, readReg64_writeReg64_of_ne _ h3.symm,
        readReg64_writeReg64_of_ne _ h5.symm, readReg64_writeReg64_of_ne _ h2.symm]
      rw [hPres16 reg h1 h2, hPres0c reg h4]
    have hDf1e : rb1e.rflags.df = rb.rflags.df := by
      rw [hrb1e]; simp [rb1c, rb19, rflags_writeReg64', hDf16]
    -- Dispatch `0x1e..0x2e` (`r = 63` vs `r < 63`)
    by_cases hr63 : r = 63
    · have hClZero : (rb1e.readReg8 .cl).toNat &&& 63 = 0 := by
        rw [hCl1e, ← hAlEq, hClEq]; change (if r = 63 then 0 else r + 1) = 0; simp [hr63]
      have h1e := step_shrd_reg64_reg64_cl_zero (cfg := runCfg) (pc := base + 0x1e#64) (dst := .rdx) (src := .r11)
        (bs := [0x4c#8, 0x0f#8, 0xad#8, 0xda#8]) (rb := rb1e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide) hClZero
      refine step_bind (umodti3_noReloc hreal 0x1e 4 [0x4c#8, 0x0f#8, 0xad#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h1e) (by sep_perm) ?_
      have h22 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x22#64) (dst := .r10) (src := .r11)
        (bs := [0x4d#8, 0x89#8, 0xda#8]) (rb := rb1e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (umodti3_noReloc hreal 0x22 3 [0x4d#8, 0x89#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h22) (by sep_perm) ?_
      let rb25 := rb1e.writeReg64 .r10 (rb1e.readReg64 .r11)
      have h25 := step_shr_reg64_cl_zero (cfg := runCfg) (pc := base + 0x25#64) (dst := .r10)
        (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb25) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [readReg8_cl]; dsimp only [rb25]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hClZero)
      refine step_bind (umodti3_noReloc hreal 0x25 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h25) (by sep_perm) ?_
      have h28 := step_test_reg8_imm (cfg := runCfg) (pc := base + 0x28#64) (r := .al) (imm := 0x40#64)
        (bs := [0xa8#8, 0x40#8]) (rb := rb25) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      rw [show base + 0x28#64 + BitVec.ofNat 64 [0xa8#8, 0x40#8].length = base + 0x2a#64 by simp [bv64_add_ofNat]] at h28
      refine step_bind_exists_pure (umodti3_noReloc hreal 0x28 2 [0xa8#8, 0x40#8] (by decide +kernel) (by decide +kernel))
        h28 (by sep_perm) fun rb2a hAgree2a => ?_
      have h2a := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x2a#64) (cc := .e) (dst := .r10) (src := .rdx)
        (bs := [0x4c#8, 0x0f#8, 0x44#8, 0xd2#8]) (rb := rb2a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      have hEval2a : X86.evalCond .e rb2a.rflags = false := by
        simp only [X86.evalCond, ← agree_zf hAgree2a, rflags_setRFlags']
        have hal25 : rb25.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
          rw [readReg8_al]; dsimp only [rb25]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hAl1e
        rw [hal25, ← hAlEq]
        have hdfEq : rb25.rflags.df = rb14.rflags.df := by
          rw [show rb25.rflags.df = rb.rflags.df from by simp [rb25, rflags_writeReg64', hDf1e]]
          rw [← hDf16, hrb16, rflags_setRFlags']; simp only [computeSub]
        rw [hdfEq, hTestZf]; change decide (r ≠ 63) = false; simp [hr63]
      rw [hEval2a] at h2a
      refine step_bind (umodti3_noReloc hreal 0x2a 4 [0x4c#8, 0x0f#8, 0x44#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h2a) (by sep_perm) ?_
      refine X86.Reaches.mono_pre (by sep_perm)
        (umodti3_after2e (rb2e := rb2a) hNoExt hreal hbHi0 hRdi06 hRsi06 hR8_06 hCallee06
          (fun reg h1 h2 h3 h4 h5 h6 => by
            rw [← agree_gpr hAgree2a reg, readReg64_setRFlags]
            simp only [rb25, readReg64_writeReg64_of_ne _ h5.symm]; exact hPres1e reg h1 h2 h3 h4 h6)
          (by rw [← agree_gpr hAgree2a .r9, readReg64_setRFlags]
              dsimp only [rb25]; rw [readReg64_writeReg64_of_ne _ (by decide), hR9_1e])
          (by rw [← agree_gpr hAgree2a .r10, readReg64_setRFlags]
              dsimp only [rb25]; rw [readReg64_writeReg64_self, hR11_1e]; simp [r, hr63])
          (by rw [← agree_gpr hAgree2a .r11, readReg64_setRFlags]
              dsimp only [rb25]; rw [readReg64_writeReg64_of_ne _ (by decide), hR11_1e])
          (by rw [← agree_df hAgree2a, rflags_setRFlags']
              simp [computeLogicFlags, rb25, rflags_writeReg64', hDf1e]))
    · have hClVal : (rb1e.readReg8 .cl).toNat &&& 63 = r + 1 := by
        rw [hCl1e, ← hAlEq, hClEq]; change (if r = 63 then 0 else r + 1) = r + 1; simp [hr63]
      have h1e := step_shrd_reg64_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x1e#64) (dst := .rdx) (src := .r11)
        (bs := [0x4c#8, 0x0f#8, 0xad#8, 0xda#8]) (rb := rb1e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [hClVal]; omega)
      refine step_bind_exists_pure (umodti3_noReloc hreal 0x1e 4 [0x4c#8, 0x0f#8, 0xad#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h1e) (by sep_perm) fun rb22 hAgree22 => ?_
      have h22 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x22#64) (dst := .r10) (src := .r11)
        (bs := [0x4d#8, 0x89#8, 0xda#8]) (rb := rb22) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (umodti3_noReloc hreal 0x22 3 [0x4d#8, 0x89#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h22) (by sep_perm) ?_
      let rb25 := rb22.writeReg64 .r10 (rb22.readReg64 .r11)
      have hCl25 : (rb25.readReg8 .cl).toNat &&& 63 = r + 1 := by
        rw [readReg8_cl]; dsimp only [rb25]
        rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree22 .rcx,
          readReg64_writeReg64_of_ne _ (by decide)]; exact hClVal
      have h25 := step_shr_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x25#64) (dst := .r10) (c := r + 1)
        (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb25) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        hCl25 (by omega) (by omega)
      refine step_bind_exists_pure (umodti3_noReloc hreal 0x25 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h25) (by sep_perm) fun rb28 hAgree28 => ?_
      have h28 := step_test_reg8_imm (cfg := runCfg) (pc := base + 0x28#64) (r := .al) (imm := 0x40#64)
        (bs := [0xa8#8, 0x40#8]) (rb := rb28) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      rw [show base + 0x28#64 + BitVec.ofNat 64 [0xa8#8, 0x40#8].length = base + 0x2a#64 by simp [bv64_add_ofNat]] at h28
      refine step_bind_exists_pure (umodti3_noReloc hreal 0x28 2 [0xa8#8, 0x40#8] (by decide +kernel) (by decide +kernel))
        h28 (by sep_perm) fun rb2a hAgree2a => ?_
      have h2a := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x2a#64) (cc := .e) (dst := .r10) (src := .rdx)
        (bs := [0x4c#8, 0x0f#8, 0x44#8, 0xd2#8]) (rb := rb2a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      have hEval2a : X86.evalCond .e rb2a.rflags = true := by
        simp only [X86.evalCond, ← agree_zf hAgree2a, rflags_setRFlags']
        have hal28 : rb28.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
          rw [readReg8_al, ← agree_gpr hAgree28 .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb25]
          rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree22 .rax,
            readReg64_writeReg64_of_ne _ (by decide)]; exact hAl1e
        rw [hal28, ← hAlEq]
        have hdfEq : rb28.rflags.df = rb14.rflags.df := by
          rw [← agree_df hAgree28, rflags_setRFlags']; dsimp only []
          simp only [rb25, rflags_writeReg64']
          rw [← agree_df hAgree22, rflags_writeReg64', hDf1e, ← hDf16, hrb16, rflags_setRFlags']; simp only [computeSub]
        rw [hdfEq, hTestZf]; change decide (r ≠ 63) = true; simp [hr63]
      rw [hEval2a] at h2a
      refine step_bind (umodti3_noReloc hreal 0x2a 4 [0x4c#8, 0x0f#8, 0x44#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h2a) (by sep_perm) ?_
      refine X86.Reaches.mono_pre (by sep_perm)
        (umodti3_after2e (rb2e := rb2a.writeReg64 .r10 (rb2a.readReg64 .rdx)) hNoExt hreal hbHi0 hRdi06 hRsi06 hR8_06 hCallee06
          (fun reg h1 h2 h3 h4 h5 h6 => by
            rw [readReg64_writeReg64_of_ne _ h5.symm, ← agree_gpr hAgree2a reg, readReg64_setRFlags,
              ← agree_gpr hAgree28 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h5.symm]
            simp only [rb25, readReg64_writeReg64_of_ne _ h5.symm]
            rw [← agree_gpr hAgree22 reg, readReg64_writeReg64_of_ne _ h2.symm]
            exact hPres1e reg h1 h2 h3 h4 h6)
          (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree2a .r9, readReg64_setRFlags,
                ← agree_gpr hAgree28 .r9, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb25, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree22 .r9, readReg64_writeReg64_of_ne _ (by decide), hR9_1e])
          (by rw [readReg64_writeReg64_self, ← agree_gpr hAgree2a .rdx, readReg64_setRFlags,
                ← agree_gpr hAgree28 .rdx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb25, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree22 .rdx, readReg64_writeReg64_self, hClVal, hRdx1e, hR11_1e]
              simp [r, hr63, bv64_and_mask64', BitVec.or_comm])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree2a .r11, readReg64_setRFlags,
                ← agree_gpr hAgree28 .r11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb25, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree22 .r11, readReg64_writeReg64_of_ne _ (by decide), hR11_1e])
          (by rw [rflags_writeReg64', ← agree_df hAgree2a, rflags_setRFlags']; simp only [computeLogicFlags]
              rw [← agree_df hAgree28, rflags_setRFlags']; dsimp only []
              simp only [rb25, rflags_writeReg64']
              rw [← agree_df hAgree22, rflags_writeReg64', hDf1e]))

end VerifiedLibraries.RustStdX86
