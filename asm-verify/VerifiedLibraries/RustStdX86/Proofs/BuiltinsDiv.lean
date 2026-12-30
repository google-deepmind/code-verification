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
# Verified `__udivti3` (`VerifiedLibraries.RustStdX86.Proofs.BuiltinsDiv`)

Placement-generic `FnSpecAt` proof for `__udivti3(aLo, aHi, bLo, bHi)` (`udivti3Atom`, 190 bytes),
re-exporting the shared 128-bit division definitions and step lemmas from `BuiltinsDivHelpers`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.ABI ProofLib.X86.V4
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

private theorem bv64_add_ofNat (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem udivti3_noReloc {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice udivti3Atom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (hle : off + len ≤ udivti3Atom.bytes.length)
    (hsub : (udivti3Atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr udivti3Atom.id) slice ⊢
      X86.codeAt (pl.atomAddr udivti3Atom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_noReloc_eq hreal rfl hle hsub

/-- Placement-generic `FnSpecAt` proof for `__udivti3` (`udivti3Atom`, 190 bytes). -/
public theorem udivti3_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (aLo aHi bLo bHi : BitVec 64)
    (hAddr : pl.symAddr udivti3Sym = pl.atomAddr udivti3Atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded udivti3Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.symAddr udivti3Sym) ctx (udivti3FnSpec aLo aHi bLo bHi tls) := by
  intro rb retAddr cap _hAlign _hDf _hCap
  rw [hAddr]
  dsimp only [udivti3FnSpec]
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
  let base := pl.atomAddr udivti3Atom.id
  let sp0 := rb.readReg64 .rsp
  let Drop := tlsRes tls ∗ x86V4Arch.ditInv .erased
  -- 0x00: mov r8, rdx (49 89 d0)
  have h00 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0#64) (dst := .r8) (src := .rdx)
    (bs := [0x49#8, 0x89#8, 0xd0#8]) (rb := rb) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  rw [BitVec.add_zero] at h00
  refine step_bind (by simpa using udivti3_noReloc hreal 0x0 3 [0x49#8, 0x89#8, 0xd0#8] (by decide +kernel) (by decide +kernel))
    h00 (by sep_perm) ?_
  let rb03 := rb.writeReg64 .r8 (rb.readReg64 .rdx)
  -- 0x03: test rcx, rcx (48 85 c9)
  have h03 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x3#64) (r1 := .rcx) (r2 := .rcx)
    (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb03) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind_exists_pure (udivti3_noReloc hreal 0x3 3 [0x48#8, 0x85#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h03) (by sep_perm) fun rb06 hAgree06 => ?_
  have hRdi06 : rb06.readReg64 .rdi = aLo := by
    have := agree_gpr hAgree06 .rdi; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRdi0] using this.symm
  have hRsi06 : rb06.readReg64 .rsi = aHi := by
    have := agree_gpr hAgree06 .rsi; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsi0] using this.symm
  have hR8_06 : rb06.readReg64 .r8 = bLo := by
    have := agree_gpr hAgree06 .r8; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_self, hRdx0] using this.symm
  have hRcx06 : rb06.readReg64 .rcx = bHi := by
    have := agree_gpr hAgree06 .rcx; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRcx0] using this.symm
  have hRsp06 : rb06.readReg64 .rsp = sp0 := by
    have := agree_gpr hAgree06 .rsp; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, sp0] using this.symm
  have hRbp06 : rb06.readReg64 .rbp = rb.readReg64 .rbp := by
    have := agree_gpr hAgree06 .rbp; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne] using this.symm
  have hRbx06 : rb06.readReg64 .rbx = rb.readReg64 .rbx := by
    have := agree_gpr hAgree06 .rbx; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne] using this.symm
  have hR12_06 : rb06.readReg64 .r12 = rb.readReg64 .r12 := by
    have := agree_gpr hAgree06 .r12; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne] using this.symm
  have hR13_06 : rb06.readReg64 .r13 = rb.readReg64 .r13 := by
    have := agree_gpr hAgree06 .r13; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne] using this.symm
  have hR14_06 : rb06.readReg64 .r14 = rb.readReg64 .r14 := by
    have := agree_gpr hAgree06 .r14; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne] using this.symm
  have hR15_06 : rb06.readReg64 .r15 = rb.readReg64 .r15 := by
    have := agree_gpr hAgree06 .r15; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne] using this.symm
  have hDf06 : rb06.rflags.df = rb.rflags.df := by
    have := agree_df hAgree06; simpa [rb03, rflags_setRFlags', rflags_writeReg64', computeLogicFlags] using this.symm
  have hZf06 : rb06.rflags.zf = (bHi == 0#64) := by
    have := agree_zf hAgree06
    simpa [rb03, rflags_setRFlags', computeLogicFlags, opSizeMask, bv64_and_mask64',
      readReg64_writeReg64_of_ne, hRcx0, BitVec.and_self] using this.symm
  -- 0x06: je 0x79 (74 71)
  have h06 := step_jcc_rel (cfg := runCfg) (pc := base + 0x6#64) (cc := .e) (disp := 0x71#64)
    (bs := [0x74#8, 0x71#8]) (rb := rb06) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  by_cases hbHi0 : bHi = 0#64
  · -- Branch `bHi = 0`: jump to `0x79`
    have hbLoNe : bLo ≠ 0#64 := by
      rcases (bv128_ne_zero_iff bHi bLo).mp hBne with h | h
      · exact absurd hbHi0 h
      · exact h
    rw [show X86.evalCond .e rb06.rflags = true by simp [X86.evalCond, hZf06, hbHi0]] at h06
    refine step_bind (udivti3_noReloc hreal 0x6 2 [0x74#8, 0x71#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h06) (by sep_perm) ?_
    -- 0x79: cmp rsi, r8 (4c 39 c6)
    have h79 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x79#64) (r1 := .rsi) (r2 := .r8)
      (bs := [0x4c#8, 0x39#8, 0xc6#8]) (rb := rb06) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivti3_noReloc hreal 0x79 3 [0x4c#8, 0x39#8, 0xc6#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h79) (by sep_perm) ?_
    let rb7c := rb06.setRFlags (computeSub .Q64 (rb06.readReg64 .rsi) (rb06.readReg64 .r8) false rb06.rflags.df).2
    have hCf7c : rb7c.rflags.cf = decide (aHi.toNat < bLo.toNat) := by
      simp [rb7c, rflags_setRFlags', hRsi06, hR8_06, computeSub_Q64_cf]
    -- 0x7c: jae 0x8a (73 0c)
    have h7c := step_jcc_rel (cfg := runCfg) (pc := base + 0x7c#64) (cc := .ae) (disp := 0x0c#64)
      (bs := [0x73#8, 0x0c#8]) (rb := rb7c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    by_cases hlt : aHi.toNat < bLo.toNat
    · -- Sub-branch `aHi < bLo` (`0x7e..0x89`)
      rw [show X86.evalCond .ae rb7c.rflags = false by simp [X86.evalCond, hCf7c, hlt]] at h7c
      refine step_bind (udivti3_noReloc hreal 0x7c 2 [0x73#8, 0x0c#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h7c) (by sep_perm) ?_
      have h7e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x7e#64) (dst := .rax) (src := .rdi)
        (bs := [0x48#8, 0x89#8, 0xf8#8]) (rb := rb7c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivti3_noReloc hreal 0x7e 3 [0x48#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h7e) (by sep_perm) ?_
      let rb81 := rb7c.writeReg64 .rax (rb7c.readReg64 .rdi)
      have h81 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x81#64) (dst := .rdx) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf2#8]) (rb := rb81) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivti3_noReloc hreal 0x81 3 [0x48#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h81) (by sep_perm) ?_
      refine reaches_abstract_rb fun rb84 hrb84 => ?_
      have hRax84 : rb84.readReg64 .rax = aLo := by
        rw [hrb84]; simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, readReg64_setRFlags, hRdi06]
      have hRdx84 : rb84.readReg64 .rdx = aHi := by
        rw [hrb84]; simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, readReg64_setRFlags, hRsi06]
      have hR8_84 : rb84.readReg64 .r8 = bLo := by
        rw [hrb84]; simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR8_06]
      obtain ⟨_, hqLt, hqLo, hqHi, _, _⟩ := div128_bHi_zero_lt (aLo := aLo) hbLoNe hlt
      have h84 := step_div_reg64 (cfg := runCfg) (pc := base + 0x84#64) (src := .r8)
        (bs := [0x49#8, 0xf7#8, 0xf0#8]) (rb := rb84) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [hR8_84]; exact hbLoNe) (by rw [hRdx84, hRax84, hR8_84]; exact hqLt)
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x84 3 [0x49#8, 0xf7#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h84) (by sep_perm) fun rb87 hAgree87 => ?_
      have h87 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x87#64) (r := .rdx)
        (bs := [0x31#8, 0xd2#8]) (rb := rb87) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x87 2 [0x31#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h87) (by sep_perm) fun rb89 hAgree89 => ?_
      subst hbHi0
      refine X86.Reaches.mono_pre (by sep_perm)
        (ret_sysv6Ret2_pure (base := base) (retAddr := retAddr) (off := 0x89) (cap := cap)
          (rb0 := rb) (rb := rb89)
          (qLo := (udiv128 aLo aHi bLo 0#64).truncate 64)
          (qHi := ((udiv128 aLo aHi bLo 0#64) >>> 64).truncate 64) hNoExt
          (udivti3_noReloc hreal 0x89 1 [0xc3#8] (by decide +kernel) (by decide +kernel))
          (by have h1 := agree_gpr hAgree89 .rsp; have h2 := agree_gpr hAgree87 .rsp
              rw [← h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), ← h2]
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrb84]
              simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRsp06, sp0])
          (by have h1 := agree_gpr hAgree89 .rbp; have h2 := agree_gpr hAgree87 .rbp
              rw [← h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), ← h2]
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrb84]
              simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRbp06])
          (by have h1 := agree_gpr hAgree89 .rbx; have h2 := agree_gpr hAgree87 .rbx
              rw [← h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), ← h2]
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrb84]
              simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRbx06])
          (by have h1 := agree_gpr hAgree89 .r12; have h2 := agree_gpr hAgree87 .r12
              rw [← h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), ← h2]
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrb84]
              simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR12_06])
          (by have h1 := agree_gpr hAgree89 .r13; have h2 := agree_gpr hAgree87 .r13
              rw [← h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), ← h2]
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrb84]
              simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR13_06])
          (by have h1 := agree_gpr hAgree89 .r14; have h2 := agree_gpr hAgree87 .r14
              rw [← h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), ← h2]
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrb84]
              simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR14_06])
          (by have h1 := agree_gpr hAgree89 .r15; have h2 := agree_gpr hAgree87 .r15
              rw [← h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), ← h2]
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrb84]
              simp [rb81, rb7c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR15_06])
          (by have h1 := agree_df hAgree89; have h2 := agree_df hAgree87
              rw [← h1, rflags_setRFlags']; simp only [computeLogicFlags]
              rw [← h2, rflags_writeReg64', rflags_writeReg64', hrb84]
              simp [rb81, rb7c, rflags_writeReg64', rflags_setRFlags', computeSub, hDf06])
          (by have h1 := agree_gpr hAgree89 .rax; have h2 := agree_gpr hAgree87 .rax
              rw [← h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), ← h2]
              rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, hRdx84, hRax84, hR8_84]
              exact hqLo.symm)
          (by have h1 := agree_gpr hAgree89 .rdx
              rw [← h1, readReg64_setRFlags, readReg64_writeReg64_self, hqHi]))
    · -- Sub-branch `aHi ≥ bLo` (`0x8a..0xbd`)
      rw [show X86.evalCond .ae rb7c.rflags = true by simp [X86.evalCond, hCf7c, hlt]] at h7c
      refine step_bind (udivti3_noReloc hreal 0x7c 2 [0x73#8, 0x0c#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h7c) (by sep_perm) ?_
      have h8a := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x8a#64) (dst := .rax) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf0#8]) (rb := rb7c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivti3_noReloc hreal 0x8a 3 [0x48#8, 0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h8a) (by sep_perm) ?_
      let rb8d := rb7c.writeReg64 .rax (rb7c.readReg64 .rsi)
      have h8d := step_or_reg64_reg64 (cfg := runCfg) (pc := base + 0x8d#64) (dst := .rax) (src := .r8)
        (bs := [0x4c#8, 0x09#8, 0xc0#8]) (rb := rb8d) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x8d 3 [0x4c#8, 0x09#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h8d) (by sep_perm) fun rb90 hAgree90 => ?_
      have hRax90 : rb90.readReg64 .rax = aHi ||| bLo := by
        have := agree_gpr hAgree90 .rax
        simpa [rb8d, rb7c, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, hRsi06, hR8_06] using this.symm
      have h90 := step_shr_reg64_imm32 (cfg := runCfg) (pc := base + 0x90#64) (dst := .rax)
        (bs := [0x48#8, 0xc1#8, 0xe8#8, 0x20#8]) (rb := rb90) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x90 4 [0x48#8, 0xc1#8, 0xe8#8, 0x20#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h90) (by sep_perm) fun rb94 hAgree94 => ?_
      have hZf94 : rb94.rflags.zf = (((aHi ||| bLo) >>> 32) == 0#64) := by
        have := agree_zf hAgree94
        simpa [rflags_setRFlags', hRax90] using this.symm
      -- Common helper for preserved regs at `rb94`:
      have hPres94 : ∀ r : Reg64, r ≠ .rax → rb94.readReg64 r = rb06.readReg64 r := fun r hr => by
        have h1 := agree_gpr hAgree94 r; have h2 := agree_gpr hAgree90 r
        rw [← h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hr.symm, ← h2]
        rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ hr.symm]
        simp [rb8d, rb7c, readReg64_writeReg64_of_ne _ hr.symm, readReg64_setRFlags]
      have hDf94 : rb94.rflags.df = rb.rflags.df := by
        have h1 := agree_df hAgree94; have h2 := agree_df hAgree90
        rw [← h1, rflags_setRFlags']; dsimp only []
        rw [← h2, rflags_setRFlags']; simp only [computeLogicFlags]
        simp [rb8d, rb7c, rflags_writeReg64', rflags_setRFlags', computeSub, hDf06]
      obtain ⟨hqHiLt, hr1Lt, hqLoLt, _, hqLoEq, hqHiEq, _, _⟩ := div128_bHi_zero_ge (aLo := aLo) (aHi := aHi) hbLoNe
      have h94 := step_jcc_rel (cfg := runCfg) (pc := base + 0x94#64) (cc := .e) (disp := 0x15#64)
        (bs := [0x74#8, 0x15#8]) (rb := rb94) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      by_cases h32 : (aHi ||| bLo) >>> 32 = 0#64
      · -- 32-bit fast path (`0xab..0xbd`)
        obtain ⟨haHi32, hbLo32⟩ := bv64_or_shr32_zero h32
        rw [show X86.evalCond .e rb94.rflags = true by simp [X86.evalCond, hZf94, h32]] at h94
        refine step_bind (udivti3_noReloc hreal 0x94 2 [0x74#8, 0x15#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h94) (by sep_perm) ?_
        have hab := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0xab#64) (dst := .rax) (src := .rsi)
          (bs := [0x89#8, 0xf0#8]) (rb := rb94) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0xab 2 [0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hab) (by sep_perm) ?_
        let rbad := rb94.writeReg64 .rax (((rb94.readReg64 .rsi).truncate 32).zeroExtend 64)
        have had := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xad#64) (r := .rdx)
          (bs := [0x31#8, 0xd2#8]) (rb := rbad) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivti3_noReloc hreal 0xad 2 [0x31#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using had) (by sep_perm) fun rbaf hAgreeAf => ?_
        have hRaxAf : rbaf.readReg64 .rax = aHi := by
          have := agree_gpr hAgreeAf .rax
          rw [← this, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rbad, readReg64_writeReg64_self, hPres94 .rsi (by decide), hRsi06, haHi32]
        have hRdxAf : rbaf.readReg64 .rdx = 0#64 := by
          have := agree_gpr hAgreeAf .rdx
          rw [← this, readReg64_setRFlags, readReg64_writeReg64_self]
        have hR8Af : rbaf.readReg64 .r8 = bLo := by
          have := agree_gpr hAgreeAf .r8
          rw [← this, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rbad, readReg64_writeReg64_of_ne, hPres94 .r8 (by decide), hR8_06]
        have haHiLt32 : aHi.toNat < 2 ^ 32 := by
          rw [← haHi32]; exact Nat.lt_of_lt_of_le (BitVec.isLt (aHi.truncate 32)) (by decide)
        have hbLoLt32 : bLo.toNat < 2 ^ 32 := by
          rw [← hbLo32]; exact Nat.lt_of_lt_of_le (BitVec.isLt (bLo.truncate 32)) (by decide)
        have hqHiLt32 : aHi.toNat / bLo.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haHiLt32
        have hr1Lt32 : aHi.toNat % bLo.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) haHiLt32
        have haf := step_div_reg32 (cfg := runCfg) (pc := base + 0xaf#64) (src := .r8)
          (bs := [0x41#8, 0xf7#8, 0xf0#8]) (rb := rbaf) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR8Af, hbLo32]; exact hbLoNe)
          (by rw [hRdxAf, hRaxAf, hR8Af, haHi32, hbLo32]; simpa using hqHiLt32)
        refine step_bind_exists_pure (udivti3_noReloc hreal 0xaf 3 [0x41#8, 0xf7#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using haf) (by sep_perm) fun rbb2 hAgreeB2 => ?_
        have hRaxB2 : rbb2.readReg64 .rax = BitVec.ofNat 64 (aHi.toNat / bLo.toNat) := by
          have := agree_gpr hAgreeB2 .rax
          rw [← this, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
            hRdxAf, hRaxAf, hR8Af]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt haHiLt32, Nat.mod_eq_of_lt hbLoLt32,
            Nat.mod_eq_of_lt aHi.isLt, Nat.mod_eq_of_lt bLo.isLt,
            Nat.mod_eq_of_lt hqHiLt32, Nat.mod_eq_of_lt hqHiLt]
        have hRdxB2 : rbb2.readReg64 .rdx = BitVec.ofNat 64 (aHi.toNat % bLo.toNat) := by
          have := agree_gpr hAgreeB2 .rdx
          rw [← this, readReg64_writeReg64_self, hRdxAf, hRaxAf, hR8Af]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt haHiLt32, Nat.mod_eq_of_lt hbLoLt32,
            Nat.mod_eq_of_lt aHi.isLt, Nat.mod_eq_of_lt bLo.isLt,
            Nat.mod_eq_of_lt hr1Lt32, Nat.mod_eq_of_lt hr1Lt]
        have hb2 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0xb2#64) (dst := .rcx) (src := .rax)
          (bs := [0x89#8, 0xc1#8]) (rb := rbb2) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0xb2 2 [0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hb2) (by sep_perm) ?_
        let rbb4 := rbb2.writeReg64 .rcx (((rbb2.readReg64 .rax).truncate 32).zeroExtend 64)
        have hb4 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xb4#64) (dst := .rax) (src := .rdi)
          (bs := [0x48#8, 0x89#8, 0xf8#8]) (rb := rbb4) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0xb4 3 [0x48#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hb4) (by sep_perm) ?_
        refine reaches_abstract_rb fun rbb7 hrbb7 => ?_
        have hPresB7 : ∀ r : Reg64, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → rbb7.readReg64 r = rb06.readReg64 r :=
          fun r h1 h2 h3 => by
            rw [hrbb7]; simp only [rbb4, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h3.symm]
            have ha := agree_gpr hAgreeB2 r; have hb' := agree_gpr hAgreeAf r
            rw [← ha, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm, ← hb']
            rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm]
            simp [rbad, readReg64_writeReg64_of_ne _ h1.symm, hPres94 r h1]
        have hRaxB7 : rbb7.readReg64 .rax = aLo := by
          rw [hrbb7]; simp [rbb4, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
          have ha := agree_gpr hAgreeB2 .rdi; have hb' := agree_gpr hAgreeAf .rdi
          rw [← ha, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), ← hb']
          rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rbad, readReg64_writeReg64_of_ne, hPres94 .rdi (by decide), hRdi06]
        have hRdxB7 : rbb7.readReg64 .rdx = BitVec.ofNat 64 (aHi.toNat % bLo.toNat) := by
          rw [hrbb7]; simp [rbb4, readReg64_writeReg64_of_ne, hRdxB2]
        have hRcxB7 : rbb7.readReg64 .rcx = BitVec.ofNat 64 (aHi.toNat / bLo.toNat) := by
          rw [hrbb7]; simp [rbb4, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, hRaxB2]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hqHiLt32, Nat.mod_eq_of_lt hqHiLt]
        have hR8B7 : rbb7.readReg64 .r8 = bLo := by rw [hPresB7 .r8 (by decide) (by decide) (by decide), hR8_06]
        have hb7 := step_div_reg64 (cfg := runCfg) (pc := base + 0xb7#64) (src := .r8)
          (bs := [0x49#8, 0xf7#8, 0xf0#8]) (rb := rbb7) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR8B7]; exact hbLoNe)
          (by rw [hRdxB7, hRaxB7, hR8B7]; simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1Lt] using hqLoLt)
        refine step_bind_exists_pure (udivti3_noReloc hreal 0xb7 3 [0x49#8, 0xf7#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hb7) (by sep_perm) fun rbba hAgreeBa => ?_
        have hba := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xba#64) (dst := .rdx) (src := .rcx)
          (bs := [0x48#8, 0x89#8, 0xca#8]) (rb := rbba) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0xba 3 [0x48#8, 0x89#8, 0xca#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hba) (by sep_perm) ?_
        subst hbHi0
        refine X86.Reaches.mono_pre (by sep_perm)
          (ret_sysv6Ret2_pure (base := base) (retAddr := retAddr) (off := 0xbd) (cap := cap)
            (rb0 := rb) (rb := rbba.writeReg64 .rdx (rbba.readReg64 .rcx))
            (qLo := (udiv128 aLo aHi bLo 0#64).truncate 64)
            (qHi := ((udiv128 aLo aHi bLo 0#64) >>> 64).truncate 64) hNoExt
            (udivti3_noReloc hreal 0xbd 1 [0xc3#8] (by decide +kernel) (by decide +kernel))
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeBa .rsp,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresB7 .rsp (by decide) (by decide) (by decide), hRsp06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeBa .rbp,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresB7 .rbp (by decide) (by decide) (by decide), hRbp06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeBa .rbx,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresB7 .rbx (by decide) (by decide) (by decide), hRbx06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeBa .r12,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresB7 .r12 (by decide) (by decide) (by decide), hR12_06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeBa .r13,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresB7 .r13 (by decide) (by decide) (by decide), hR13_06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeBa .r14,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresB7 .r14 (by decide) (by decide) (by decide), hR14_06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeBa .r15,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresB7 .r15 (by decide) (by decide) (by decide), hR15_06])
            (by rw [rflags_writeReg64', ← agree_df hAgreeBa, rflags_writeReg64', rflags_writeReg64', hrbb7]
                simp only [rbb4, rflags_writeReg64']
                rw [← agree_df hAgreeB2, rflags_writeReg64', rflags_writeReg64', ← agree_df hAgreeAf, rflags_setRFlags']
                simp only [computeLogicFlags, rbad, rflags_writeReg64', hDf94])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeBa .rax,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
                  hRdxB7, hRaxB7, hR8B7]
                simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1Lt] using hqLoEq.symm)
            (by rw [readReg64_writeReg64_self, ← agree_gpr hAgreeBa .rcx,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hRcxB7, hqHiEq]))
      · -- 64-bit two-step path (`0x96..0xaa`)
        rw [show X86.evalCond .e rb94.rflags = false by simp [X86.evalCond, hZf94, beq_false_of_ne h32]] at h94
        refine step_bind (udivti3_noReloc hreal 0x94 2 [0x74#8, 0x15#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h94) (by sep_perm) ?_
        have h96 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x96#64) (dst := .rax) (src := .rsi)
          (bs := [0x48#8, 0x89#8, 0xf0#8]) (rb := rb94) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x96 3 [0x48#8, 0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h96) (by sep_perm) ?_
        let rb99 := rb94.writeReg64 .rax (rb94.readReg64 .rsi)
        have h99 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x99#64) (r := .rdx)
          (bs := [0x31#8, 0xd2#8]) (rb := rb99) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivti3_noReloc hreal 0x99 2 [0x31#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h99) (by sep_perm) fun rb9b hAgree9b => ?_
        have hRax9b : rb9b.readReg64 .rax = aHi := by
          have := agree_gpr hAgree9b .rax
          rw [← this, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb99, readReg64_writeReg64_self, hPres94 .rsi (by decide), hRsi06]
        have hRdx9b : rb9b.readReg64 .rdx = 0#64 := by
          have := agree_gpr hAgree9b .rdx
          rw [← this, readReg64_setRFlags, readReg64_writeReg64_self]
        have hR8_9b : rb9b.readReg64 .r8 = bLo := by
          have := agree_gpr hAgree9b .r8
          rw [← this, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb99, readReg64_writeReg64_of_ne, hPres94 .r8 (by decide), hR8_06]
        have h9b := step_div_reg64 (cfg := runCfg) (pc := base + 0x9b#64) (src := .r8)
          (bs := [0x49#8, 0xf7#8, 0xf0#8]) (rb := rb9b) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR8_9b]; exact hbLoNe)
          (by rw [hRdx9b, hRax9b, hR8_9b]; simpa using hqHiLt)
        refine step_bind_exists_pure (udivti3_noReloc hreal 0x9b 3 [0x49#8, 0xf7#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h9b) (by sep_perm) fun rb9e hAgree9e => ?_
        have h9e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x9e#64) (dst := .rcx) (src := .rax)
          (bs := [0x48#8, 0x89#8, 0xc1#8]) (rb := rb9e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x9e 3 [0x48#8, 0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h9e) (by sep_perm) ?_
        let rba1 := rb9e.writeReg64 .rcx (rb9e.readReg64 .rax)
        have ha1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa1#64) (dst := .rax) (src := .rdi)
          (bs := [0x48#8, 0x89#8, 0xf8#8]) (rb := rba1) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0xa1 3 [0x48#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using ha1) (by sep_perm) ?_
        refine reaches_abstract_rb fun rba4 hrba4 => ?_
        have hPresA4 : ∀ r : Reg64, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → rba4.readReg64 r = rb06.readReg64 r :=
          fun r h1 h2 h3 => by
            rw [hrba4]; simp only [rba1, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h3.symm]
            have ha := agree_gpr hAgree9e r; have hb' := agree_gpr hAgree9b r
            rw [← ha, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm, ← hb']
            rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm]
            simp [rb99, readReg64_writeReg64_of_ne _ h1.symm, hPres94 r h1]
        have hRaxA4 : rba4.readReg64 .rax = aLo := by
          rw [hrba4]; simp [rba1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
          have ha := agree_gpr hAgree9e .rdi; have hb' := agree_gpr hAgree9b .rdi
          rw [← ha, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), ← hb']
          rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb99, readReg64_writeReg64_of_ne, hPres94 .rdi (by decide), hRdi06]
        have hRdxA4 : rba4.readReg64 .rdx = BitVec.ofNat 64 (aHi.toNat % bLo.toNat) := by
          rw [hrba4]; simp [rba1, readReg64_writeReg64_of_ne]
          have ha := agree_gpr hAgree9e .rdx
          rw [← ha, readReg64_writeReg64_self, hRdx9b, hRax9b, hR8_9b]; simp
        have hRcxA4 : rba4.readReg64 .rcx = BitVec.ofNat 64 (aHi.toNat / bLo.toNat) := by
          rw [hrba4]; simp [rba1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
          have ha := agree_gpr hAgree9e .rax
          rw [← ha, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, hRdx9b, hRax9b, hR8_9b]; simp
        have hR8A4 : rba4.readReg64 .r8 = bLo := by rw [hPresA4 .r8 (by decide) (by decide) (by decide), hR8_06]
        have ha4 := step_div_reg64 (cfg := runCfg) (pc := base + 0xa4#64) (src := .r8)
          (bs := [0x49#8, 0xf7#8, 0xf0#8]) (rb := rba4) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR8A4]; exact hbLoNe)
          (by rw [hRdxA4, hRaxA4, hR8A4]; simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1Lt] using hqLoLt)
        refine step_bind_exists_pure (udivti3_noReloc hreal 0xa4 3 [0x49#8, 0xf7#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using ha4) (by sep_perm) fun rba7 hAgreeA7 => ?_
        have ha7 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa7#64) (dst := .rdx) (src := .rcx)
          (bs := [0x48#8, 0x89#8, 0xca#8]) (rb := rba7) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0xa7 3 [0x48#8, 0x89#8, 0xca#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using ha7) (by sep_perm) ?_
        subst hbHi0
        refine X86.Reaches.mono_pre (by sep_perm)
          (ret_sysv6Ret2_pure (base := base) (retAddr := retAddr) (off := 0xaa) (cap := cap)
            (rb0 := rb) (rb := rba7.writeReg64 .rdx (rba7.readReg64 .rcx))
            (qLo := (udiv128 aLo aHi bLo 0#64).truncate 64)
            (qHi := ((udiv128 aLo aHi bLo 0#64) >>> 64).truncate 64) hNoExt
            (udivti3_noReloc hreal 0xaa 1 [0xc3#8] (by decide +kernel) (by decide +kernel))
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeA7 .rsp,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresA4 .rsp (by decide) (by decide) (by decide), hRsp06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeA7 .rbp,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresA4 .rbp (by decide) (by decide) (by decide), hRbp06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeA7 .rbx,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresA4 .rbx (by decide) (by decide) (by decide), hRbx06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeA7 .r12,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresA4 .r12 (by decide) (by decide) (by decide), hR12_06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeA7 .r13,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresA4 .r13 (by decide) (by decide) (by decide), hR13_06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeA7 .r14,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresA4 .r14 (by decide) (by decide) (by decide), hR14_06])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeA7 .r15,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hPresA4 .r15 (by decide) (by decide) (by decide), hR15_06])
            (by rw [rflags_writeReg64', ← agree_df hAgreeA7, rflags_writeReg64', rflags_writeReg64', hrba4]
                simp only [rba1, rflags_writeReg64']
                rw [← agree_df hAgree9e, rflags_writeReg64', rflags_writeReg64', ← agree_df hAgree9b, rflags_setRFlags']
                simp only [computeLogicFlags, rb99, rflags_writeReg64', hDf94])
            (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeA7 .rax,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
                  hRdxA4, hRaxA4, hR8A4]
                simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1Lt] using hqLoEq.symm)
            (by rw [readReg64_writeReg64_self, ← agree_gpr hAgreeA7 .rcx,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  hRcxA4, hqHiEq]))
  · -- Branch `bHi ≠ 0`: Knuth 2-by-1 (`0x08..0x78`)
    rw [show X86.evalCond .e rb06.rflags = false by simp [X86.evalCond, hZf06, beq_false_of_ne hbHi0]] at h06
    refine step_bind (udivti3_noReloc hreal 0x6 2 [0x74#8, 0x71#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h06) (by sep_perm) ?_
    obtain ⟨hbsrSome, hrLt, _, _⟩ := highestSetBitAux_eq_some_bsr64 hbHi0
    let r := bsr64 bHi
    -- 0x08: bsr r9, rcx (4c 0f bd c9)
    have h08 := step_bsr_reg64_some (cfg := runCfg) (pc := base + 0x8#64) (dst := .r9) (src := .rcx)
      (idx := r) (bs := [0x4c#8, 0x0f#8, 0xbd#8, 0xc9#8]) (rb := rb06)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide) (by rw [hRcx06]; exact hbsrSome)
    refine step_bind_exists_pure (udivti3_noReloc hreal 0x8 4 [0x4c#8, 0x0f#8, 0xbd#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h08) (by sep_perm) fun rb0c hAgree0c => ?_
    -- 0x0c: mov edx, r9d (44 89 ca)
    have h0c := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0xc#64) (dst := .rdx) (src := .r9)
      (bs := [0x44#8, 0x89#8, 0xca#8]) (rb := rb0c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivti3_noReloc hreal 0xc 3 [0x44#8, 0x89#8, 0xca#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h0c) (by sep_perm) ?_
    let rb0f := rb0c.writeReg64 .rdx (((rb0c.readReg64 .r9).truncate 32).zeroExtend 64)
    -- 0x0f: xor edx, 0x3f (83 f2 3f)
    have h0f := step_xor_reg32_imm (cfg := runCfg) (pc := base + 0xf#64) (dst := .rdx) (imm := 0x3f#64)
      (bs := [0x83#8, 0xf2#8, 0x3f#8]) (rb := rb0f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (udivti3_noReloc hreal 0xf 3 [0x83#8, 0xf2#8, 0x3f#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h0f) (by sep_perm) fun rb12 hAgree12 => ?_
    have hRdx12 : rb12.readReg64 .rdx = BitVec.ofNat 64 (63 - r) := by
      have h1 := agree_gpr hAgree12 .rdx; have h2 := agree_gpr hAgree0c .r9
      rw [← h1, readReg64_setRFlags, readReg64_writeReg64_self]
      have hr9 : rb0c.readReg64 .r9 = BitVec.ofNat 64 r := by
        rw [← h2, readReg64_setRFlags, readReg64_writeReg64_self]
      have hr32 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 r)) = BitVec.ofNat 64 r := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show r < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
      have hxor : (BitVec.ofNat 64 r ^^^ 63#64) &&& 4294967295#64 = BitVec.ofNat 64 (63 - r) := by
        have hall : ∀ x : Fin 64, (BitVec.ofNat 64 x.val ^^^ 63#64) &&& 4294967295#64 = BitVec.ofNat 64 (63 - x.val) := by
          decide
        exact hall ⟨r, hrLt⟩
      simp only [rb0f, BitVec.truncate, BitVec.zeroExtend, readReg64_writeReg64_self, hr9, hr32, hxor]
    -- 0x12: mov al, 0x40 (b0 40)
    have h12 := step_mov_reg8_imm (cfg := runCfg) (pc := base + 0x12#64) (dst := .al) (imm := 0x40#64)
      (bs := [0xb0#8, 0x40#8]) (rb := rb12) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivti3_noReloc hreal 0x12 2 [0xb0#8, 0x40#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h12) (by sep_perm) ?_
    let rb14 := rb12.writeReg8 .al ((0x40#64).truncate 8)
    -- 0x14: sub al, dl (28 d0)
    have h14 := step_sub_reg8_reg8 (cfg := runCfg) (pc := base + 0x14#64) (dst := .al) (src := .dl)
      (bs := [0x28#8, 0xd0#8]) (rb := rb14) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivti3_noReloc hreal 0x14 2 [0x28#8, 0xd0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h14) (by sep_perm) ?_
    refine reaches_abstract_rb fun rb16 hrb16 => ?_
    obtain ⟨hAlEq, hClEq, hTestZf⟩ := bv64_al_sub_clz hrLt rb14.rflags.df
    have hAl16 : rb16.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
      have hal14 : rb14.readReg8 .al = 0x40#8 := by
        simpa [rb14] using readReg8_al_writeReg8_al rb12 ((0x40#64).truncate 8)
      have hdl14 : rb14.readReg8 .dl = (BitVec.ofNat 64 (63 - r)).truncate 8 := by
        rw [readReg8_dl, readReg64_writeReg8_al_of_ne _ _ (by decide), hRdx12]
      rw [hrb16, readReg8_al, readReg64_setRFlags]
      change ((rb14.writeReg8 .al _).readReg8 .al) = _
      rw [readReg8_al_writeReg8_al, hal14, hdl14]; exact hAlEq
    have hPres16 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .r9 →
        rb16.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 => by
      rw [hrb16, readReg64_setRFlags, readReg64_writeReg8_al_of_ne _ _ h1.symm]
      dsimp only [rb14]
      rw [readReg64_writeReg8_al_of_ne _ _ h1.symm, ← agree_gpr hAgree12 reg,
        readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm]
      simp only [rb0f, readReg64_writeReg64_of_ne _ h2.symm]
      rw [← agree_gpr hAgree0c reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h3.symm]
    have hR9_16 : rb16.readReg64 .r9 = BitVec.ofNat 64 r := by
      rw [hrb16, readReg64_setRFlags, readReg64_writeReg8_al_of_ne _ _ (by decide)]
      dsimp only [rb14]
      rw [readReg64_writeReg8_al_of_ne _ _ (by decide), ← agree_gpr hAgree12 .r9,
        readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
      dsimp only [rb0f]
      rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree0c .r9,
        readReg64_setRFlags, readReg64_writeReg64_self]
    have hDf16 : rb16.rflags.df = rb.rflags.df := by
      rw [hrb16, rflags_setRFlags']; simp only [computeSub, rb14, rflags_writeReg8_al]
      rw [← agree_df hAgree12, rflags_setRFlags']; simp only [computeLogicFlags, rb0f, rflags_writeReg64']
      rw [← agree_df hAgree0c, rflags_setRFlags']; exact hDf06
    -- 0x16: mov rdx, r8; 0x19: mov r11, rcx; 0x1c: mov ecx, eax
    have h16 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x16#64) (dst := .rdx) (src := .r8)
      (bs := [0x4c#8, 0x89#8, 0xc2#8]) (rb := rb16) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivti3_noReloc hreal 0x16 3 [0x4c#8, 0x89#8, 0xc2#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h16) (by sep_perm) ?_
    let rb19 := rb16.writeReg64 .rdx (rb16.readReg64 .r8)
    have h19 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x19#64) (dst := .r11) (src := .rcx)
      (bs := [0x49#8, 0x89#8, 0xcb#8]) (rb := rb19) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivti3_noReloc hreal 0x19 3 [0x49#8, 0x89#8, 0xcb#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h19) (by sep_perm) ?_
    let rb1c := rb19.writeReg64 .r11 (rb19.readReg64 .rcx)
    have h1c := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x1c#64) (dst := .rcx) (src := .rax)
      (bs := [0x89#8, 0xc1#8]) (rb := rb1c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivti3_noReloc hreal 0x1c 2 [0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h1c) (by sep_perm) ?_
    refine reaches_abstract_rb fun rb1e hrb1e => ?_
    have hPres1e : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r11 →
        rb1e.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 => by
      rw [hrb1e]; simp [rb1c, rb19, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h3.symm,
        readReg64_writeReg64_of_ne _ h5.symm, hPres16 reg h1 h2 h4]
    have hRdx1e : rb1e.readReg64 .rdx = bLo := by
      rw [hrb1e]; simp [rb1c, rb19, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        hPres16 .r8 (by decide) (by decide) (by decide), hR8_06]
    have hR11_1e : rb1e.readReg64 .r11 = bHi := by
      rw [hrb1e]; simp [rb1c, rb19, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        hPres16 .rcx (by decide) (by decide) (by decide), hRcx06]
    have hR9_1e : rb1e.readReg64 .r9 = BitVec.ofNat 64 r := by
      rw [hrb1e]; simp [rb1c, rb19, readReg64_writeReg64_of_ne, hR9_16]
    have hAl1e : rb1e.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
      rw [hrb1e, readReg8_al, readReg64_writeReg64_of_ne _ (by decide)]
      dsimp only [rb1c, rb19]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]; exact hAl16
    have hCl1e : rb1e.readReg8 .cl = BitVec.ofNat 8 (r + 1) := by
      rw [hrb1e, readReg8_cl, readReg64_writeReg64_self]
      dsimp only [rb1c, rb19]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        bv64_trunc32_zext64_trunc8]
      exact hAl16
    have hDf1e : rb1e.rflags.df = rb.rflags.df := by
      rw [hrb1e]; simp [rb1c, rb19, rflags_writeReg64', hDf16]
    -- 0x1e..0x2e: compute normalized divisor `r10 = d`!
    obtain ⟨hdEq, hdGe, hdNe⟩ := bv64_shrd_bHi_eq_div (bLo := bLo) hbHi0
    let d : BitVec 64 := if r = 63 then bHi else (((bLo >>> (r + 1)) ||| (bHi <<< (64 - (r + 1)))) &&& 0xffffffffffffffff#64)
    have hAfter2e : ∀ {Drop2 : X86.SepProp} (rb2e : X86Regs),
        (∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
          rb2e.readReg64 reg = rb06.readReg64 reg) →
        rb2e.readReg64 .r9 = BitVec.ofNat 64 r →
        rb2e.readReg64 .r10 = d →
        rb2e.readReg64 .r11 = bHi →
        rb2e.rflags.df = rb.rflags.df →
        X86.Reaches runCfg (base + 0x2e#64)
          (X86.codeAt base slice ∗ X86.regsOwn rb2e ∗ X86.retSlot sp0 retAddr ∗
           X86.stackBytes sp0 cap ∗ Drop2)
          (fun pc' => ⌜pc' = retAddr⌝ ∗
            ∃ₛ rbOut : X86Regs,
              ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
              X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
              ⌜readCallConvRets sysv6Ret2Cc rbOut =
                [.int .w64 ((udiv128 aLo aHi bLo bHi).truncate 64),
                 .int .w64 (((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64)]⌝) := by
      intro Drop2 rb2e hPres2e hR9_2e hR10_2e hR11_2e hDf2e
      -- 0x2e: mov rax, rsi; 0x31: shld rax, rdi, 0x3f; 0x36: mov rdx, rsi; 0x39: shr rdx, 1
      have h2e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x2e#64) (dst := .rax) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf0#8]) (rb := rb2e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivti3_noReloc hreal 0x2e 3 [0x48#8, 0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h2e) (by sep_perm) ?_
      let rb31 := rb2e.writeReg64 .rax (rb2e.readReg64 .rsi)
      have h31 := step_shld_reg64_reg64_imm (cfg := runCfg) (pc := base + 0x31#64) (dst := .rax) (src := .rdi)
        (imm := 0x3f#8) (bs := [0x48#8, 0x0f#8, 0xa4#8, 0xf8#8, 0x3f#8]) (rb := rb31)
        (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x31 5 [0x48#8, 0x0f#8, 0xa4#8, 0xf8#8, 0x3f#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h31) (by sep_perm) fun rb36 hAgree36 => ?_
      have h36 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x36#64) (dst := .rdx) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf2#8]) (rb := rb36) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivti3_noReloc hreal 0x36 3 [0x48#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h36) (by sep_perm) ?_
      let rb39 := rb36.writeReg64 .rdx (rb36.readReg64 .rsi)
      have h39 := step_shr_reg64_one (cfg := runCfg) (pc := base + 0x39#64) (dst := .rdx)
        (bs := [0x48#8, 0xd1#8, 0xea#8]) (rb := rb39) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x39 3 [0x48#8, 0xd1#8, 0xea#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h39) (by sep_perm) fun rb3c hAgree3c => ?_
      have hPres3c : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
          rb3c.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 => by
        rw [← agree_gpr hAgree3c reg, readReg64_writeReg64_of_ne _ h2.symm]
        simp only [rb39, readReg64_writeReg64_of_ne _ h2.symm]
        rw [← agree_gpr hAgree36 reg, readReg64_writeReg64_of_ne _ h1.symm]
        simp only [rb31, readReg64_writeReg64_of_ne _ h1.symm]
        exact hPres2e reg h1 h2 h3 h4 h5 h6
      have hRax3c : rb3c.readReg64 .rax = (((aHi <<< 63) ||| (aLo >>> 1)) &&& 0xffffffffffffffff#64) := by
        rw [← agree_gpr hAgree3c .rax, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb39, readReg64_writeReg64_of_ne]
        rw [← agree_gpr hAgree36 .rax, readReg64_writeReg64_self]
        simp [rb31, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
          hPres2e .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hPres2e .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRsi06, hRdi06]
      have hRdx3c : rb3c.readReg64 .rdx = aHi >>> 1 := by
        rw [← agree_gpr hAgree3c .rdx, readReg64_writeReg64_self]
        simp only [rb39, readReg64_writeReg64_self]
        rw [← agree_gpr hAgree36 .rsi, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb31, readReg64_writeReg64_of_ne,
          hPres2e .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRsi06]
      have hR10_3c : rb3c.readReg64 .r10 = d := by
        rw [← agree_gpr hAgree3c .r10, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb39, readReg64_writeReg64_of_ne]
        rw [← agree_gpr hAgree36 .r10, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb31, readReg64_writeReg64_of_ne, hR10_2e]
      have hR9_3c : rb3c.readReg64 .r9 = BitVec.ofNat 64 r := by
        rw [← agree_gpr hAgree3c .r9, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb39, readReg64_writeReg64_of_ne]
        rw [← agree_gpr hAgree36 .r9, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb31, readReg64_writeReg64_of_ne, hR9_2e]
      have hR11_3c : rb3c.readReg64 .r11 = bHi := by
        rw [← agree_gpr hAgree3c .r11, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb39, readReg64_writeReg64_of_ne]
        rw [← agree_gpr hAgree36 .r11, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb31, readReg64_writeReg64_of_ne, hR11_2e]
      have hDf3c : rb3c.rflags.df = rb.rflags.df := by
        rw [← agree_df hAgree3c, rflags_writeReg64']; simp only [rb39, rflags_writeReg64']
        rw [← agree_df hAgree36, rflags_writeReg64']; simp only [rb31, rflags_writeReg64']; exact hDf2e
      -- 0x3c: div r10 (49 f7 f2)
      obtain ⟨hNumEq, _⟩ := bv64_shld63_div2 aLo aHi
      obtain ⟨hq0Lt, hq2Lt, hq2Ble, hrem2Lt, hqFinEq, hrFinEq, hqFinLt⟩ :=
        knuth_div128_correct (aLo := aLo) (aHi := aHi) (bLo := bLo) hbHi0
      have hDivOvf : ((rb3c.readReg64 .rdx).toNat <<< 64 ||| (rb3c.readReg64 .rax).toNat) /
          (rb3c.readReg64 .r10).toNat < 2 ^ 64 := by
        rw [hRdx3c, hRax3c, hR10_3c, hNumEq, hdEq]; exact hq0Lt
      have h3c := step_div_reg64 (cfg := runCfg) (pc := base + 0x3c#64) (src := .r10)
        (bs := [0x49#8, 0xf7#8, 0xf2#8]) (rb := rb3c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [hR10_3c]; exact hdNe) hDivOvf
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x3c 3 [0x49#8, 0xf7#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h3c) (by sep_perm) fun rb3f hAgree3f => ?_
      -- 0x3f: mov r10, rax; 0x42: mov ecx, r9d
      have h3f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x3f#64) (dst := .r10) (src := .rax)
        (bs := [0x49#8, 0x89#8, 0xc2#8]) (rb := rb3f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivti3_noReloc hreal 0x3f 3 [0x49#8, 0x89#8, 0xc2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h3f) (by sep_perm) ?_
      let rb42 := rb3f.writeReg64 .r10 (rb3f.readReg64 .rax)
      have h42 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x42#64) (dst := .rcx) (src := .r9)
        (bs := [0x44#8, 0x89#8, 0xc9#8]) (rb := rb42) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivti3_noReloc hreal 0x42 3 [0x44#8, 0x89#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h42) (by sep_perm) ?_
      refine reaches_abstract_rb fun rb45 hrb45 => ?_
      let q0 := ((aHi ++ aLo).toNat / 2) / ((bHi ++ bLo).toNat / 2 ^ (r + 1))
      let q1 := q0 / 2 ^ r
      let q2 := if q1 = 0 then 0 else q1 - 1
      have hR10_45 : rb45.readReg64 .r10 = BitVec.ofNat 64 q0 := by
        rw [hrb45]; simp [rb42, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
        rw [← agree_gpr hAgree3f .rax, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
          hRdx3c, hRax3c, hR10_3c, hNumEq, hdEq]
      have hCl45 : (rb45.readReg8 .cl).toNat &&& 63 = r := by
        rw [hrb45, readReg8_cl, readReg64_writeReg64_self]
        dsimp only [rb42]
        rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree3f .r9,
          readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hR9_3c]
        rw [bv64_trunc32_zext64_trunc8]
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
      -- Continuation after `0x45: shr r10, cl` (`0x48..0x78`):
      have hAfter48 : ∀ {Drop3 : X86.SepProp} (rb48 : X86Regs),
          (∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
            rb48.readReg64 reg = rb06.readReg64 reg) →
          rb48.readReg64 .r10 = BitVec.ofNat 64 q1 →
          rb48.readReg64 .r11 = bHi →
          rb48.rflags.df = rb.rflags.df →
          X86.Reaches runCfg (base + 0x48#64)
            (X86.codeAt base slice ∗ X86.regsOwn rb48 ∗ X86.retSlot sp0 retAddr ∗
             X86.stackBytes sp0 cap ∗ Drop3)
            (fun pc' => ⌜pc' = retAddr⌝ ∗
              ∃ₛ rbOut : X86Regs,
                ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
                X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
                ⌜readCallConvRets sysv6Ret2Cc rbOut =
                  [.int .w64 ((udiv128 aLo aHi bLo bHi).truncate 64),
                   .int .w64 (((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64)]⌝) := by
        intro Drop3 rb48 hPres48 hR10_48 hR11_48 hDf48
        -- 0x48: cmp r10, 1; 0x4c: adc r10, -1
        have h48 := step_cmp_reg64_imm (cfg := runCfg) (pc := base + 0x48#64) (r := .r10) (imm := 1#64)
          (bs := [0x49#8, 0x83#8, 0xfa#8, 0x01#8]) (rb := rb48) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x48 4 [0x49#8, 0x83#8, 0xfa#8, 0x01#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h48) (by sep_perm) ?_
        let rb4c := rb48.setRFlags (computeSub .Q64 (rb48.readReg64 .r10) 1#64 false rb48.rflags.df).2
        have h4c := step_adc_reg64_imm (cfg := runCfg) (pc := base + 0x4c#64) (dst := .r10) (imm := 0xffffffffffffffff#64)
          (bs := [0x49#8, 0x83#8, 0xd2#8, 0xff#8]) (rb := rb4c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x4c 4 [0x49#8, 0x83#8, 0xd2#8, 0xff#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h4c) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb50 hrb50 => ?_
        have hq1Lt : q1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hq0Lt
        have hR10_50 : rb50.readReg64 .r10 = BitVec.ofNat 64 q2 := by
          rw [hrb50, readReg64_setRFlags, readReg64_writeReg64_self]
          simp only [rb4c, readReg64_setRFlags, rflags_setRFlags', hR10_48]
          have hdec := bv64_adc_neg1_dec (BitVec.ofNat 64 q1) rb48.rflags.df
          have hdf : (computeSub .Q64 (BitVec.ofNat 64 q1) 1#64 false rb48.rflags.df).2.df = rb48.rflags.df := rfl
          rw [hdf, hdec]
          simp [q2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq1Lt]
        have hPres50 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
            rb50.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 => by
          rw [hrb50, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h5.symm]
          simp only [rb4c, readReg64_setRFlags]; exact hPres48 reg h1 h2 h3 h4 h5 h6
        have hR11_50 : rb50.readReg64 .r11 = bHi := by
          rw [hrb50, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp only [rb4c, readReg64_setRFlags, hR11_48]
        have hDf50 : rb50.rflags.df = rb.rflags.df := by
          rw [hrb50, rflags_setRFlags']; simp only [computeAdd, rb4c, rflags_setRFlags', computeSub, hDf48]
        -- 0x50: mov r9, r11; 0x53: imul r9, r10; 0x57: mov rax, r8; 0x5a: mul r10
        have h50 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x50#64) (dst := .r9) (src := .r11)
          (bs := [0x4d#8, 0x89#8, 0xd9#8]) (rb := rb50) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x50 3 [0x4d#8, 0x89#8, 0xd9#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h50) (by sep_perm) ?_
        let rb53 := rb50.writeReg64 .r9 (rb50.readReg64 .r11)
        have h53 := step_imul2_reg64 (cfg := runCfg) (pc := base + 0x53#64) (dst := .r9) (src := .r10)
          (bs := [0x4d#8, 0x0f#8, 0xaf#8, 0xca#8]) (rb := rb53) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivti3_noReloc hreal 0x53 4 [0x4d#8, 0x0f#8, 0xaf#8, 0xca#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h53) (by sep_perm) fun rb57 hAgree57 => ?_
        have h57 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x57#64) (dst := .rax) (src := .r8)
          (bs := [0x4c#8, 0x89#8, 0xc0#8]) (rb := rb57) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x57 3 [0x4c#8, 0x89#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h57) (by sep_perm) ?_
        let rb5a := rb57.writeReg64 .rax (rb57.readReg64 .r8)
        have h5a := step_mul_reg64 (cfg := runCfg) (pc := base + 0x5a#64) (src := .r10)
          (bs := [0x49#8, 0xf7#8, 0xe2#8]) (rb := rb5a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivti3_noReloc hreal 0x5a 3 [0x49#8, 0xf7#8, 0xe2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h5a) (by sep_perm) fun rb5d hAgree5d => ?_
        -- 0x5d: mov rcx, rax; 0x60: mov rax, r10; 0x63: add rdx, r9
        have h5d := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x5d#64) (dst := .rcx) (src := .rax)
          (bs := [0x48#8, 0x89#8, 0xc1#8]) (rb := rb5d) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x5d 3 [0x48#8, 0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h5d) (by sep_perm) ?_
        let rb60 := rb5d.writeReg64 .rcx (rb5d.readReg64 .rax)
        have h60 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x60#64) (dst := .rax) (src := .r10)
          (bs := [0x4c#8, 0x89#8, 0xd0#8]) (rb := rb60) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x60 3 [0x4c#8, 0x89#8, 0xd0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h60) (by sep_perm) ?_
        let rb63 := rb60.writeReg64 .rax (rb60.readReg64 .r10)
        have h63 := step_add_reg64_reg64 (cfg := runCfg) (pc := base + 0x63#64) (dst := .rdx) (src := .r9)
          (bs := [0x4c#8, 0x01#8, 0xca#8]) (rb := rb63) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x63 3 [0x4c#8, 0x01#8, 0xca#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h63) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb66 hrb66 => ?_
        let q2Bv : BitVec 64 := BitVec.ofNat 64 q2
        have hq2BvNat : q2Bv.toNat = q2 := by
          change (BitVec.ofNat 64 q2).toNat = q2
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq2Lt]
        have hPres66 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 →
            rb66.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 => by
          rw [hrb66, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm]
          simp only [rb63, rb60, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h3.symm]
          rw [← agree_gpr hAgree5d reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm,
            readReg64_writeReg64_of_ne _ h1.symm]
          simp only [rb5a, readReg64_writeReg64_of_ne _ h1.symm]
          rw [← agree_gpr hAgree57 reg, readReg64_writeReg64_of_ne _ h4.symm]
          simp only [rb53, readReg64_writeReg64_of_ne _ h4.symm]
          exact hPres50 reg h1 h2 h3 h4 h5 h6
        have hRcx66 : rb66.readReg64 .rcx = BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat) := by
          rw [hrb66, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb63, rb60]
          rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
            ← agree_gpr hAgree5d .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_self]
          have ha : rb5a.readReg64 .rax = bLo := by
            simp only [rb5a, readReg64_writeReg64_self]
            rw [← agree_gpr hAgree57 .r8, readReg64_writeReg64_of_ne _ (by decide)]
            dsimp only [rb53]; rw [readReg64_writeReg64_of_ne _ (by decide)]
            rw [hPres50 .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR8_06]
          have h10 : rb5a.readReg64 .r10 = q2Bv := by
            dsimp only [rb5a]; rw [readReg64_writeReg64_of_ne _ (by decide),
              ← agree_gpr hAgree57 .r10, readReg64_writeReg64_of_ne _ (by decide)]
            dsimp only [rb53]; rw [readReg64_writeReg64_of_ne _ (by decide), hR10_50]
          rw [ha, h10]
        have hRdx66 : rb66.readReg64 .rdx = BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) + bHi * q2Bv := by
          rw [hrb66, readReg64_setRFlags, readReg64_writeReg64_self]
          have hrdx : rb63.readReg64 .rdx = BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) := by
            dsimp only [rb63, rb60]
            rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
              ← agree_gpr hAgree5d .rdx, readReg64_setRFlags, readReg64_writeReg64_self]
            have ha : rb5a.readReg64 .rax = bLo := by
              simp only [rb5a, readReg64_writeReg64_self]
              rw [← agree_gpr hAgree57 .r8, readReg64_writeReg64_of_ne _ (by decide)]
              dsimp only [rb53]; rw [readReg64_writeReg64_of_ne _ (by decide)]
              rw [hPres50 .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR8_06]
            have h10 : rb5a.readReg64 .r10 = q2Bv := by
              dsimp only [rb5a]; rw [readReg64_writeReg64_of_ne _ (by decide),
                ← agree_gpr hAgree57 .r10, readReg64_writeReg64_of_ne _ (by decide)]
              dsimp only [rb53]; rw [readReg64_writeReg64_of_ne _ (by decide), hR10_50]
            rw [ha, h10]
          have hr9 : rb63.readReg64 .r9 = bHi * q2Bv := by
            dsimp only [rb63, rb60]
            rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
              ← agree_gpr hAgree5d .r9, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide)]
            dsimp only [rb5a]; rw [readReg64_writeReg64_of_ne _ (by decide),
              ← agree_gpr hAgree57 .r9, readReg64_writeReg64_self]
            dsimp only [rb53]
            rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hR11_50, hR10_50]
          rw [hrdx, hr9]
        have hRax66 : rb66.readReg64 .rax = q2Bv := by
          rw [hrb66, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb63, rb60]
          rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide),
            ← agree_gpr hAgree5d .r10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb5a]
          rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree57 .r10,
            readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb53]; rw [readReg64_writeReg64_of_ne _ (by decide), hR10_50]
        have hR11_66 : rb66.readReg64 .r11 = bHi := by
          rw [hrb66, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb63, rb60]
          rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            ← agree_gpr hAgree5d .r11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb5a]
          rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree57 .r11,
            readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb53]; rw [readReg64_writeReg64_of_ne _ (by decide), hR11_50]
        have hDf66 : rb66.rflags.df = rb.rflags.df := by
          rw [hrb66, rflags_setRFlags']; simp only [computeAdd, rb63, rb60, rflags_writeReg64']
          rw [← agree_df hAgree5d, rflags_setRFlags']; simp only [rb5a, rflags_writeReg64']
          rw [← agree_df hAgree57, rflags_writeReg64']; simp only [rb53, rflags_writeReg64', hDf50]
        -- 0x66: sub rdi, rcx; 0x69: sbb rsi, rdx; 0x6c: cmp rdi, r8; 0x6f: sbb rsi, r11; 0x72: sbb rax, -1; 0x76: xor edx, edx; 0x78: ret
        have h66 := step_sub_reg64_reg64 (cfg := runCfg) (pc := base + 0x66#64) (dst := .rdi) (src := .rcx)
          (bs := [0x48#8, 0x29#8, 0xcf#8]) (rb := rb66) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x66 3 [0x48#8, 0x29#8, 0xcf#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h66) (by sep_perm) ?_
        let rb69 := (rb66.writeReg64 .rdi (rb66.readReg64 .rdi - rb66.readReg64 .rcx)).setRFlags
          (computeSub .Q64 (rb66.readReg64 .rdi) (rb66.readReg64 .rcx) false rb66.rflags.df).2
        have h69 := step_sbb_reg64_reg64 (cfg := runCfg) (pc := base + 0x69#64) (dst := .rsi) (src := .rdx)
          (bs := [0x48#8, 0x19#8, 0xd6#8]) (rb := rb69) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x69 3 [0x48#8, 0x19#8, 0xd6#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h69) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb6c hrb6c => ?_
        have h6c := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x6c#64) (r1 := .rdi) (r2 := .r8)
          (bs := [0x4c#8, 0x39#8, 0xc7#8]) (rb := rb6c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x6c 3 [0x4c#8, 0x39#8, 0xc7#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h6c) (by sep_perm) ?_
        let rb6f := rb6c.setRFlags (computeSub .Q64 (rb6c.readReg64 .rdi) (rb6c.readReg64 .r8) false rb6c.rflags.df).2
        have h6f := step_sbb_reg64_reg64 (cfg := runCfg) (pc := base + 0x6f#64) (dst := .rsi) (src := .r11)
          (bs := [0x4c#8, 0x19#8, 0xde#8]) (rb := rb6f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x6f 3 [0x4c#8, 0x19#8, 0xde#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h6f) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb72 hrb72 => ?_
        have h72 := step_sbb_reg64_imm (cfg := runCfg) (pc := base + 0x72#64) (dst := .rax) (imm := 0xffffffffffffffff#64)
          (bs := [0x48#8, 0x83#8, 0xd8#8, 0xff#8]) (rb := rb72) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivti3_noReloc hreal 0x72 4 [0x48#8, 0x83#8, 0xd8#8, 0xff#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h72) (by sep_perm) ?_
        let rb76 := (rb72.writeReg64 .rax (computeSub .Q64 (rb72.readReg64 .rax) 0xffffffffffffffff#64 rb72.rflags.cf rb72.rflags.df).1).setRFlags
          (computeSub .Q64 (rb72.readReg64 .rax) 0xffffffffffffffff#64 rb72.rflags.cf rb72.rflags.df).2
        have h76 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x76#64) (r := .rdx)
          (bs := [0x31#8, 0xd2#8]) (rb := rb76) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivti3_noReloc hreal 0x76 2 [0x31#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h76) (by sep_perm) fun rb78 hAgree78 => ?_
        -- Compute exact quotient in `rax`:
        obtain ⟨_, _, hqAdj, _⟩ := bv64_mul_sub_sbb_knuth (aLo := aLo) (aHi := aHi) (bLo := bLo) (bHi := bHi)
          (q2 := q2Bv) (df1 := rb66.rflags.df) (df2 := (computeSub .Q64 aLo (BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)) false rb66.rflags.df).2.df)
          (df3 := rb6c.rflags.df) (df4 := rb6f.rflags.df) (df5 := rb72.rflags.df) (df6 := false) (df7 := false)
          (by rw [hq2BvNat]; exact hq2Ble)
        have hqPair := bv128_lo_hi_of_toNat (udiv128 aLo aHi bLo bHi)
          (BitVec.ofNat 64 (if (aHi ++ aLo).toNat - q2 * (bHi ++ bLo).toNat < (bHi ++ bLo).toNat then q2 else q2 + 1))
          0#64 (by
            dsimp only [udiv128]
            rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hqFinLt, hqFinEq]
            simp)
        have hPres78 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rdi → reg ≠ .rsi →
            reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 → rb78.readReg64 reg = rb06.readReg64 reg :=
          fun reg h1 h2 h3 h4 h5 h6 h7 h8 => by
            rw [← agree_gpr hAgree78 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm]
            simp only [rb76, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm, hrb72,
              readReg64_writeReg64_of_ne _ h5.symm, rb6f, hrb6c, rb69, readReg64_writeReg64_of_ne _ h4.symm]
            exact hPres66 reg h1 h2 h3 h6 h7 h8
        have hRax78 : rb78.readReg64 .rax = (udiv128 aLo aHi bLo bHi).truncate 64 := by
          rw [← agree_gpr hAgree78 .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp only [rb76, readReg64_setRFlags, readReg64_writeReg64_self]
          have hrax72 : rb72.readReg64 .rax = q2Bv := by
            rw [hrb72, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
            simp [rb6f, readReg64_setRFlags, hrb6c, readReg64_writeReg64_of_ne,
              rb69, readReg64_writeReg64_of_ne, hRax66]
          have hcf72 : rb72.rflags.cf =
              (computeSub .Q64 (computeSub .Q64 aHi (BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) + bHi * q2Bv)
                (computeSub .Q64 aLo (BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)) false rb66.rflags.df).2.cf
                (computeSub .Q64 aLo (BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)) false rb66.rflags.df).2.df).1
                bHi
                (computeSub .Q64 (computeSub .Q64 aLo (BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)) false rb66.rflags.df).1
                  bLo false rb6c.rflags.df).2.cf
                rb6f.rflags.df).2.cf := by
            have hrdi66 : rb66.readReg64 .rdi = aLo := by
              rw [hPres66 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRdi06]
            have hrsi66 : rb66.readReg64 .rsi = aHi := by
              rw [hPres66 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRsi06]
            have hr8_66 : rb66.readReg64 .r8 = bLo := by
              rw [hPres66 .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR8_06]
            rw [hrb72, rflags_setRFlags']
            have h1 : rb6f.readReg64 .rsi = (computeSub .Q64 aHi (BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) + bHi * q2Bv)
                (computeSub .Q64 aLo (BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)) false rb66.rflags.df).2.cf
                (computeSub .Q64 aLo (BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)) false rb66.rflags.df).2.df).1 := by
              simp [rb6f, readReg64_setRFlags, hrb6c, readReg64_writeReg64_self,
                rb69, readReg64_writeReg64_of_ne, rflags_setRFlags', hrdi66, hrsi66, hRcx66, hRdx66]
            have h2 : rb6f.readReg64 .r11 = bHi := by
              simp [rb6f, readReg64_setRFlags, hrb6c, readReg64_writeReg64_of_ne,
                rb69, hR11_66]
            have h3 : rb6f.rflags.cf = (computeSub .Q64 (computeSub .Q64 aLo (BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)) false rb66.rflags.df).1
                  bLo false rb6c.rflags.df).2.cf := by
              simp only [rb6f, rflags_setRFlags']
              have hrdi6c : rb6c.readReg64 .rdi = (computeSub .Q64 aLo (BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)) false rb66.rflags.df).1 := by
                rw [computeSub_Q64_val]
                simp [hrb6c, readReg64_setRFlags, readReg64_writeReg64_of_ne,
                  rb69, readReg64_writeReg64_self, hrdi66, hRcx66]
              have hr8_6c : rb6c.readReg64 .r8 = bLo := by
                simp [hrb6c, readReg64_setRFlags, readReg64_writeReg64_of_ne,
                  rb69, hr8_66]
              rw [hrdi6c, hr8_6c]
            rw [h1, h2, h3]
          rw [hrax72, hcf72, hqAdj, hq2BvNat, hqPair.1]
        refine X86.Reaches.mono_pre (by sep_perm)
          (ret_sysv6Ret2_pure (base := base) (retAddr := retAddr) (off := 0x78) (cap := cap)
            (rb0 := rb) (rb := rb78)
            (qLo := (udiv128 aLo aHi bLo bHi).truncate 64)
            (qHi := ((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64) hNoExt
            (udivti3_noReloc hreal 0x78 1 [0xc3#8] (by decide +kernel) (by decide +kernel))
            (by rw [hPres78 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRsp06])
            (by rw [hPres78 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRbp06])
            (by rw [hPres78 .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRbx06])
            (by rw [hPres78 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR12_06])
            (by rw [hPres78 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR13_06])
            (by rw [hPres78 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR14_06])
            (by rw [hPres78 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR15_06])
            (by rw [← agree_df hAgree78, rflags_setRFlags']; simp only [computeLogicFlags, rb76, rflags_setRFlags', computeSub, hrb72, rb6f, hrb6c, rb69, hDf66])
            hRax78
            (by rw [← agree_gpr hAgree78 .rdx, readReg64_setRFlags, readReg64_writeReg64_self, hqPair.2]))
      -- Dispatch `0x45: shr r10, cl` (`r = 0` vs `r > 0`):
      by_cases hr0 : r = 0
      · have h45 := step_shr_reg64_cl_zero (cfg := runCfg) (pc := base + 0x45#64) (dst := .r10)
          (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb45) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hCl45, hr0])
        refine step_bind (udivti3_noReloc hreal 0x45 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h45) (by sep_perm) ?_
        exact X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.refl _)
          (hAfter48 rb45 hPres45 (by rw [hR10_45]; simp [q1, hr0]) hR11_45 hDf45)
      · have h45 := step_shr_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x45#64) (dst := .r10) (c := r)
          (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb45) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          hCl45 (by omega) hrLt
        refine step_bind_exists_pure (udivti3_noReloc hreal 0x45 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h45) (by sep_perm) fun rb48 hAgree48 => ?_
        refine X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.refl _) (hAfter48 rb48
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
    -- Dispatch `0x1e..0x2e` (`r = 63` vs `r < 63`):
    by_cases hr63 : r = 63
    · have hClZero : (rb1e.readReg8 .cl).toNat &&& 63 = 0 := by
        rw [hCl1e, ← hAlEq, hClEq]; change (if r = 63 then 0 else r + 1) = 0; simp [hr63]
      have h1e := step_shrd_reg64_reg64_cl_zero (cfg := runCfg) (pc := base + 0x1e#64) (dst := .rdx) (src := .r11)
        (bs := [0x4c#8, 0x0f#8, 0xad#8, 0xda#8]) (rb := rb1e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide) hClZero
      refine step_bind (udivti3_noReloc hreal 0x1e 4 [0x4c#8, 0x0f#8, 0xad#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h1e) (by sep_perm) ?_
      have h22 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x22#64) (dst := .r10) (src := .r11)
        (bs := [0x4d#8, 0x89#8, 0xda#8]) (rb := rb1e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivti3_noReloc hreal 0x22 3 [0x4d#8, 0x89#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h22) (by sep_perm) ?_
      let rb25 := rb1e.writeReg64 .r10 (rb1e.readReg64 .r11)
      have h25 := step_shr_reg64_cl_zero (cfg := runCfg) (pc := base + 0x25#64) (dst := .r10)
        (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb25) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [readReg8_cl]; dsimp only [rb25]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hClZero)
      refine step_bind (udivti3_noReloc hreal 0x25 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h25) (by sep_perm) ?_
      have h28 := step_test_reg8_imm (cfg := runCfg) (pc := base + 0x28#64) (r := .al) (imm := 0x40#64)
        (bs := [0xa8#8, 0x40#8]) (rb := rb25) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      have h28pc : base + 0x28#64 + BitVec.ofNat 64 [0xa8#8, 0x40#8].length = base + 0x2a#64 := by
        simp [bv64_add_ofNat]
      rw [h28pc] at h28
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x28 2 [0xa8#8, 0x40#8] (by decide +kernel) (by decide +kernel))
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
      refine step_bind (udivti3_noReloc hreal 0x2a 4 [0x4c#8, 0x0f#8, 0x44#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h2a) (by sep_perm) ?_
      refine X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.refl _)
        (hAfter2e rb2a
          (fun reg h1 h2 h3 h4 h5 h6 => by
            rw [← agree_gpr hAgree2a reg, readReg64_setRFlags]
            simp only [rb25, readReg64_writeReg64_of_ne _ h5.symm]; exact hPres1e reg h1 h2 h3 h4 h6)
          (by rw [← agree_gpr hAgree2a .r9, readReg64_setRFlags]
              dsimp only [rb25]; rw [readReg64_writeReg64_of_ne _ (by decide), hR9_1e])
          (by rw [← agree_gpr hAgree2a .r10, readReg64_setRFlags]
              dsimp only [rb25]; rw [readReg64_writeReg64_self, hR11_1e]; simp [d, hr63])
          (by rw [← agree_gpr hAgree2a .r11, readReg64_setRFlags]
              dsimp only [rb25]; rw [readReg64_writeReg64_of_ne _ (by decide), hR11_1e])
          (by rw [← agree_df hAgree2a, rflags_setRFlags']
              simp [computeLogicFlags, rb25, rflags_writeReg64', hDf1e]))
    · have hClVal : (rb1e.readReg8 .cl).toNat &&& 63 = r + 1 := by
        rw [hCl1e, ← hAlEq, hClEq]; change (if r = 63 then 0 else r + 1) = r + 1; simp [hr63]
      have h1e := step_shrd_reg64_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x1e#64) (dst := .rdx) (src := .r11)
        (bs := [0x4c#8, 0x0f#8, 0xad#8, 0xda#8]) (rb := rb1e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [hClVal]; omega)
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x1e 4 [0x4c#8, 0x0f#8, 0xad#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h1e) (by sep_perm) fun rb22 hAgree22 => ?_
      have h22 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x22#64) (dst := .r10) (src := .r11)
        (bs := [0x4d#8, 0x89#8, 0xda#8]) (rb := rb22) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivti3_noReloc hreal 0x22 3 [0x4d#8, 0x89#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h22) (by sep_perm) ?_
      let rb25 := rb22.writeReg64 .r10 (rb22.readReg64 .r11)
      have hCl25 : (rb25.readReg8 .cl).toNat &&& 63 = r + 1 := by
        rw [readReg8_cl]; dsimp only [rb25]
        rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree22 .rcx,
          readReg64_writeReg64_of_ne _ (by decide)]; exact hClVal
      have h25 := step_shr_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x25#64) (dst := .r10) (c := r + 1)
        (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb25) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        hCl25 (by omega) (by omega)
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x25 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h25) (by sep_perm) fun rb28 hAgree28 => ?_
      have h28 := step_test_reg8_imm (cfg := runCfg) (pc := base + 0x28#64) (r := .al) (imm := 0x40#64)
        (bs := [0xa8#8, 0x40#8]) (rb := rb28) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      have h28pc : base + 0x28#64 + BitVec.ofNat 64 [0xa8#8, 0x40#8].length = base + 0x2a#64 := by
        simp [bv64_add_ofNat]
      rw [h28pc] at h28
      refine step_bind_exists_pure (udivti3_noReloc hreal 0x28 2 [0xa8#8, 0x40#8] (by decide +kernel) (by decide +kernel))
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
      refine step_bind (udivti3_noReloc hreal 0x2a 4 [0x4c#8, 0x0f#8, 0x44#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h2a) (by sep_perm) ?_
      refine X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.refl _)
        (hAfter2e (rb2a.writeReg64 .r10 (rb2a.readReg64 .rdx))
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
              simp [d, hr63])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree2a .r11, readReg64_setRFlags,
                ← agree_gpr hAgree28 .r11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb25, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree22 .r11, readReg64_writeReg64_of_ne _ (by decide), hR11_1e])
          (by rw [rflags_writeReg64', ← agree_df hAgree2a, rflags_setRFlags']; simp only [computeLogicFlags]
              rw [← agree_df hAgree28, rflags_setRFlags']; dsimp only []
              simp only [rb25, rflags_writeReg64']
              rw [← agree_df hAgree22, rflags_writeReg64', hDf1e]))

end VerifiedLibraries.RustStdX86
