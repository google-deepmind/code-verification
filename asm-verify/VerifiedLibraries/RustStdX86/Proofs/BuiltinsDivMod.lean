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
public import VerifiedLibraries.RustStdX86.Proofs.BuiltinsDiv

import ProofLib.Core.BV.Solve
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

/-!
# Verified `__umodti3` & `__udivmodti4` (`VerifiedLibraries.RustStdX86.Proofs.BuiltinsDivMod`)

Placement-generic `FnSpecAt` proofs for the remaining two x86-64 128-bit unsigned division
`compiler_builtins` atoms, reusing the Knuth 2-by-1 arithmetic and symbolic step rules from
`VerifiedLibraries.RustStdX86.Proofs.BuiltinsDiv`:
- `umodti3_fnSpecAt`: `__umodti3(aLo, aHi, bLo, bHi)` (`umodti3Atom`, 197 bytes).
- `udivmodti4_fnSpecAt`: `__udivmodti4(aLo, aHi, bLo, bHi, remPtr)` (`udivmodti4Atom`, 229 bytes).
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

private theorem udivmodti4_noReloc {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice udivmodti4Atom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (hle : off + len ≤ udivmodti4Atom.bytes.length)
    (hsub : (udivmodti4Atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr udivmodti4Atom.id) slice ⊢
      X86.codeAt (pl.atomAddr udivmodti4Atom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_noReloc_eq hreal rfl hle hsub

private theorem le16_pow64_dm : 16 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 64))

/-! ## Section 1: `__umodti3` (`umodti3Atom`, 197 bytes) -/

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
    obtain ⟨hq0Lt, hq2Lt, hq2Ble, _, hqFinEq, hrFinEq, _⟩ := knuth_div128_correct (aLo := aLo) (aHi := aHi) hbHi0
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
    -- Shared continuation from `0x2e` to `0x85` (joins `r = 63` and `r < 63`):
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
                [.int .w64 ((umod128 aLo aHi bLo bHi).truncate 64),
                 .int .w64 (((umod128 aLo aHi bLo bHi) >>> 64).truncate 64)]⌝) := by
      intro Drop2 rb2e hPres2e hR9_2e hR10_2e hR11_2e hDf2e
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
        simp [rb31, readReg64_writeReg64_of_ne, hR9_2e]
      have hR10_3c : rb3c.readReg64 .r10 = d := by
        rw [← agree_gpr hAgree3c .r10, readReg64_writeReg64_of_ne _ (by decide)]
        dsimp only [rb39]; rw [readReg64_writeReg64_of_ne _ (by decide),
          ← agree_gpr hAgree36 .r10, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb31, readReg64_writeReg64_of_ne, hR10_2e]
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
      -- Continuation from `0x48` to `0x85`:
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
                  [.int .w64 ((umod128 aLo aHi bLo bHi).truncate 64),
                   .int .w64 (((umod128 aLo aHi bLo bHi) >>> 64).truncate 64)]⌝) := by
        intro Drop3 rb48 hPres48 hR10_48 hR11_48 hDf48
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
      -- Dispatch `0x45: shr r10, cl` (`r = 0` vs `r > 0`)
      by_cases hr0 : r = 0
      · have h45 := step_shr_reg64_cl_zero (cfg := runCfg) (pc := base + 0x45#64) (dst := .r10)
          (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb45) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hCl45, hr0])
        refine step_bind (umodti3_noReloc hreal 0x45 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h45) (by sep_perm) ?_
        refine X86.Reaches.mono_pre (by sep_perm)
          (hAfter48 rb45 hPres45 (by rw [hR10_45]; simp [q1, hr0]) hR11_45 hDf45)
      · have h45 := step_shr_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x45#64) (dst := .r10) (c := r)
          (bs := [0x49#8, 0xd3#8, 0xea#8]) (rb := rb45) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          hCl45 (by omega) (by omega)
        refine step_bind_exists_pure (umodti3_noReloc hreal 0x45 3 [0x49#8, 0xd3#8, 0xea#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h45) (by sep_perm) fun rb48 hAgree48 => ?_
        refine X86.Reaches.mono_pre (by sep_perm)
          (hAfter48 rb48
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
              simp [d, hr63, bv64_and_mask64', BitVec.or_comm])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree2a .r11, readReg64_setRFlags,
                ← agree_gpr hAgree28 .r11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb25, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree22 .r11, readReg64_writeReg64_of_ne _ (by decide), hR11_1e])
          (by rw [rflags_writeReg64', ← agree_df hAgree2a, rflags_setRFlags']; simp only [computeLogicFlags]
              rw [← agree_df hAgree28, rflags_setRFlags']; dsimp only []
              simp only [rb25, rflags_writeReg64']
              rw [← agree_df hAgree22, rflags_writeReg64', hDf1e]))

/-! ## Section 2: `__udivmodti4` (`udivmodti4Atom`, 229 bytes) -/

set_option maxHeartbeats 800000 in
/-- Placement-generic `FnSpecAt` proof for `__udivmodti4` (`udivmodti4Atom`, 229 bytes). -/
public theorem udivmodti4_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (aLo aHi bLo bHi remPtr : BitVec 64)
    (hAddr : pl.symAddr udivmodti4Sym = pl.atomAddr udivmodti4Atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded udivmodti4Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.symAddr udivmodti4Sym) ctx (udivmodti4FnSpec aLo aHi bLo bHi remPtr tls) := by
  intro rb retAddr cap _hAlign _hDf hCap
  rw [hAddr]
  dsimp only [udivmodti4FnSpec] at hCap ⊢
  rw [readCallConvArgs_sysv6Ret2]
  dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb.readReg64 .rdi = aLo ∧ rb.readReg64 .rsi = aHi ∧
          rb.readReg64 .rdx = bLo ∧ rb.readReg64 .rcx = bHi ∧
          rb.readReg64 .r8 = remPtr ∧ (bHi ++ bLo) ≠ 0#128⌝ ∗
         (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (if remPtr = 0#64 then X86.emp else X86.ptsToUninit remPtr 16)))) ?_
  refine X86.reaches_pure_elim fun hArgs => ?_
  obtain ⟨hRdi0, hRsi0, hRdx0, hRcx0, hR8_0, hBne⟩ := hArgs
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hCode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun _hCapLeRsp hCapLe64 => ?_
  let base := pl.atomAddr udivmodti4Atom.id
  let sp0 := rb.readReg64 .rsp
  let qLoFin := (udiv128 aLo aHi bLo bHi).truncate 64
  let qHiFin := ((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64
  let rLoFin := (umod128 aLo aHi bLo bHi).truncate 64
  let rHiFin := ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64
  let RemPost : X86.SepProp :=
    if remPtr = 0#64 then X86.emp
    else X86.ptsToU64 remPtr .full rLoFin ∗ X86.ptsToU64 (remPtr + 8#64) .full rHiFin
  -- Shared epilogue at `0x9b`: `mov rdx, rcx; ret` (used by both branches when `remPtr = 0` or after storing)
  have hTail9b : ∀ {DropT : X86.SepProp} (rb9b : X86Regs),
      (∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
        rb9b.readReg64 reg = rb.readReg64 reg) →
      rb9b.readReg64 .rax = qLoFin →
      rb9b.readReg64 .rcx = qHiFin →
      rb9b.rflags.df = rb.rflags.df →
      X86.Reaches runCfg (base + 0x9b#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb9b ∗ X86.retSlot sp0 retAddr ∗
         X86.stackBytes sp0 cap ∗ RemPost ∗ DropT)
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
            X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
            ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
    intro DropT rb9b hCal9b hRax9b hRcx9b hDf9b
    have h9b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x9b#64) (dst := .rdx) (src := .rcx)
      (bs := [0x48#8, 0x89#8, 0xca#8]) (rb := rb9b) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivmodti4_noReloc hreal 0x9b 3 [0x48#8, 0x89#8, 0xca#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h9b) (by sep_perm) ?_
    refine reaches_abstract_rb fun rb9e hrb9e => ?_
    have hCal9e : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
        rb9e.readReg64 reg = rb.readReg64 reg := fun reg hreg => by
      have hne : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hrb9e, readReg64_writeReg64_of_ne _ hne]; exact hCal9b reg hreg
    refine X86.Reaches.mono_pre (by sep_perm)
      (ret_sysv6Ret2 (base := base) (retAddr := retAddr) (off := 0x9e) (cap := cap)
        (rb0 := rb) (rb := rb9e) (Post := RemPost) (qLo := qLoFin) (qHi := qHiFin) hNoExt
        (udivmodti4_noReloc hreal 0x9e 1 [0xc3#8] (by decide +kernel) (by decide +kernel))
        (hCal9e .rsp (Or.inl rfl)) (hCal9e .rbp (Or.inr (Or.inl rfl)))
        (hCal9e .rbx (Or.inr (Or.inr (Or.inl rfl)))) (hCal9e .r12 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (hCal9e .r13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (hCal9e .r14 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        (hCal9e .r15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        (by rw [hrb9e, rflags_writeReg64', hDf9b])
        (by rw [hrb9e, readReg64_writeReg64_of_ne _ (by decide), hRax9b])
        (by rw [hrb9e, readReg64_writeReg64_self, hRcx9b]))
  -- Shared store-remainder tail at `0x94` (when `remPtr ≠ 0`): `mov [r8], rdi; mov [r8+8], rsi` -> `0x9b`
  have hTail94 : ∀ {DropT : X86.SepProp} (rb94 : X86Regs),
      remPtr ≠ 0#64 →
      (∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
        rb94.readReg64 reg = rb.readReg64 reg) →
      rb94.readReg64 .rax = qLoFin →
      rb94.readReg64 .rcx = qHiFin →
      rb94.readReg64 .rdi = rLoFin →
      rb94.readReg64 .rsi = rHiFin →
      rb94.readReg64 .r8 = remPtr →
      rb94.rflags.df = rb.rflags.df →
      X86.Reaches runCfg (base + 0x94#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb94 ∗ X86.retSlot sp0 retAddr ∗
         X86.stackBytes sp0 cap ∗ X86.ptsToUninit remPtr 16 ∗ DropT)
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
            X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
            ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
    intro DropT rb94 hRemNe hCal94 hRax94 hRcx94 hRdi94 hRsi94 hR8_94 hDf94
    have hSplit16 : X86.ptsToUninit remPtr 16 =
        (X86.ptsToUninit remPtr 8 ∗ X86.ptsToUninit (remPtr + 8#64) 8) := by
      rw [X86.ptsToUninit_add (addr := remPtr) (n := 8) (m := 8) le16_pow64_dm]
    have h94 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x94#64) (disp := 0#64)
      (bs := [0x49#8, 0x89#8, 0x38#8]) (base := .r8) (src := .rdi) (rb := rb94)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    dsimp only [List.length] at h94
    rw [hR8_94, BitVec.add_zero, hRdi94] at h94
    refine step_bind (udivmodti4_noReloc hreal 0x94 3 [0x49#8, 0x89#8, 0x38#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h94)
      (by rw [hSplit16]; sep_perm) ?_
    have h97 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x97#64) (disp := 8#64)
      (bs := [0x49#8, 0x89#8, 0x70#8, 0x08#8]) (base := .r8) (src := .rsi) (rb := rb94)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    dsimp only [List.length] at h97
    rw [hR8_94, hRsi94] at h97
    refine step_bind (udivmodti4_noReloc hreal 0x97 4 [0x49#8, 0x89#8, 0x70#8, 0x08#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h97) (by sep_perm) ?_
    refine X86.Reaches.mono_pre (by
      have hRemEq : RemPost = (X86.ptsToU64 remPtr .full rLoFin ∗ X86.ptsToU64 (remPtr + 8#64) .full rHiFin) := by
        simp [RemPost, hRemNe]
      rw [hRemEq]; sep_perm) (hTail9b rb94 hCal94 hRax94 hRcx94 hDf94)
  -- 0x00: mov r9, rdx (49 89 d1)
  have h00 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0#64) (dst := .r9) (src := .rdx)
    (bs := [0x49#8, 0x89#8, 0xd1#8]) (rb := rb) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  rw [BitVec.add_zero] at h00
  refine step_bind (by simpa using udivmodti4_noReloc hreal 0x0 3 [0x49#8, 0x89#8, 0xd1#8] (by decide +kernel) (by decide +kernel))
    h00 (by sep_perm) ?_
  let rb03 := rb.writeReg64 .r9 (rb.readReg64 .rdx)
  -- 0x03: test rcx, rcx (48 85 c9)
  have h03 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x3#64) (r1 := .rcx) (r2 := .rcx)
    (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb03) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x3 3 [0x48#8, 0x85#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h03) (by sep_perm) fun rb06 hAgree06 => ?_
  have hRdi06 : rb06.readReg64 .rdi = aLo := by
    have := agree_gpr hAgree06 .rdi; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRdi0] using this.symm
  have hRsi06 : rb06.readReg64 .rsi = aHi := by
    have := agree_gpr hAgree06 .rsi; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsi0] using this.symm
  have hR9_06 : rb06.readReg64 .r9 = bLo := by
    have := agree_gpr hAgree06 .r9; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_self, hRdx0] using this.symm
  have hRcx06 : rb06.readReg64 .rcx = bHi := by
    have := agree_gpr hAgree06 .rcx; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRcx0] using this.symm
  have hR8_06 : rb06.readReg64 .r8 = remPtr := by
    have := agree_gpr hAgree06 .r8; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR8_0] using this.symm
  have hCallee06 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb06.readReg64 reg = rb.readReg64 reg := fun reg hreg => by
    have hne : .r9 ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have := agree_gpr hAgree06 reg; simpa [rb03, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne] using this.symm
  have hDf06 : rb06.rflags.df = rb.rflags.df := by
    have := agree_df hAgree06; simpa [rb03, rflags_setRFlags', rflags_writeReg64', computeLogicFlags] using this.symm
  have hZf06 : rb06.rflags.zf = (bHi == 0#64) := by
    have := agree_zf hAgree06
    simpa [rb03, rflags_setRFlags', computeLogicFlags, opSizeMask, bv64_and_mask64',
      readReg64_writeReg64_of_ne, hRcx0, BitVec.and_self] using this.symm
  -- 0x06: je 0x9f (0f 84 93 00 00 00)
  have h06 := step_jcc_rel (cfg := runCfg) (pc := base + 0x6#64) (cc := .e) (disp := 0x93#64)
    (bs := [0x0f#8, 0x84#8, 0x93#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb06)
    (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  by_cases hbHi0 : bHi = 0#64
  · -- Branch `bHi = 0` (`0x9f..0xe3`)
    have hbLoNe : bLo ≠ 0#64 := by
      rcases (bv128_ne_zero_iff bHi bLo).mp hBne with h | h
      · exact absurd hbHi0 h
      · exact h
    rw [show X86.evalCond .e rb06.rflags = true by simp [X86.evalCond, hZf06, hbHi0]] at h06
    refine step_bind (udivmodti4_noReloc hreal 0x6 6 [0x0f#8, 0x84#8, 0x93#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h06) (by sep_perm) ?_
    -- Shared join at `0xd9`: `xor esi, esi; mov rdi, rdx; test r8, r8; jne 0x94; jmp 0x9b`
    have hJoinD9 : ∀ {DropJ : X86.SepProp} (rbD9 : X86Regs),
        (∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
          rbD9.readReg64 reg = rb.readReg64 reg) →
        rbD9.readReg64 .rax = qLoFin →
        rbD9.readReg64 .rcx = qHiFin →
        rbD9.readReg64 .rdx = rLoFin →
        rHiFin = 0#64 →
        rbD9.readReg64 .r8 = remPtr →
        rbD9.rflags.df = rb.rflags.df →
        X86.Reaches runCfg (base + 0xd9#64)
          (X86.codeAt base slice ∗ X86.regsOwn rbD9 ∗ X86.retSlot sp0 retAddr ∗
           X86.stackBytes sp0 cap ∗ (if remPtr = 0#64 then X86.emp else X86.ptsToUninit remPtr 16) ∗ DropJ)
          (fun pc' => ⌜pc' = retAddr⌝ ∗
            ∃ₛ rbOut : X86Regs,
              ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
              X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
              ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
      intro DropJ rbD9 hCalD9 hRaxD9 hRcxD9 hRdxD9 hRemHi0 hR8D9 hDfD9
      have hd9 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xd9#64) (r := .rsi)
        (bs := [0x31#8, 0xf6#8]) (rb := rbD9) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xd9 2 [0x31#8, 0xf6#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hd9) (by sep_perm) fun rbDB hAgreeDB => ?_
      have hdb := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xdb#64) (dst := .rdi) (src := .rdx)
        (bs := [0x48#8, 0x89#8, 0xd7#8]) (rb := rbDB) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0xdb 3 [0x48#8, 0x89#8, 0xd7#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hdb) (by sep_perm) ?_
      let rbDE := rbDB.writeReg64 .rdi (rbDB.readReg64 .rdx)
      have hde := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0xde#64) (r1 := .r8) (r2 := .r8)
        (bs := [0x4d#8, 0x85#8, 0xc0#8]) (rb := rbDE) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xde 3 [0x4d#8, 0x85#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hde) (by sep_perm) fun rbE1 hAgreeE1 => ?_
      have hCalE1 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
          rbE1.readReg64 reg = rb.readReg64 reg := fun reg hreg => by
        have h1 : .rdi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h2 : .rsi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [← agree_gpr hAgreeE1 reg, readReg64_setRFlags]; dsimp only [rbDE]
        rw [readReg64_writeReg64_of_ne _ h1, ← agree_gpr hAgreeDB reg, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ h2]; exact hCalD9 reg hreg
      have hRaxE1 : rbE1.readReg64 .rax = qLoFin := by
        rw [← agree_gpr hAgreeE1 .rax, readReg64_setRFlags]; dsimp only [rbDE]
        rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeDB .rax, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide), hRaxD9]
      have hRcxE1 : rbE1.readReg64 .rcx = qHiFin := by
        rw [← agree_gpr hAgreeE1 .rcx, readReg64_setRFlags]; dsimp only [rbDE]
        rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeDB .rcx, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide), hRcxD9]
      have hRdiE1 : rbE1.readReg64 .rdi = rLoFin := by
        rw [← agree_gpr hAgreeE1 .rdi, readReg64_setRFlags]; dsimp only [rbDE]
        rw [readReg64_writeReg64_self, ← agree_gpr hAgreeDB .rdx, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide), hRdxD9]
      have hRsiE1 : rbE1.readReg64 .rsi = rHiFin := by
        rw [← agree_gpr hAgreeE1 .rsi, readReg64_setRFlags]; dsimp only [rbDE]
        rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeDB .rsi, readReg64_setRFlags,
          readReg64_writeReg64_self, hRemHi0]
      have hR8E1 : rbE1.readReg64 .r8 = remPtr := by
        rw [← agree_gpr hAgreeE1 .r8, readReg64_setRFlags]; dsimp only [rbDE]
        rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeDB .r8, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide), hR8D9]
      have hDfE1 : rbE1.rflags.df = rb.rflags.df := by
        rw [← agree_df hAgreeE1, rflags_setRFlags']; simp only [computeLogicFlags, rbDE, rflags_writeReg64']
        rw [← agree_df hAgreeDB, rflags_setRFlags']; simp only [computeLogicFlags, hDfD9]
      have hZfE1 : rbE1.rflags.zf = (remPtr == 0#64) := by
        have hR8DE : rbDE.readReg64 .r8 = remPtr := by
          dsimp only [rbDE]; rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeDB .r8,
            readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR8D9]
        have := agree_zf hAgreeE1
        simpa [rflags_setRFlags', computeLogicFlags, opSizeMask, bv64_and_mask64', hR8DE, BitVec.and_self] using this.symm
      -- 0xe1: jne 0x94 (75 b1)
      have he1 := step_jcc_rel (cfg := runCfg) (pc := base + 0xe1#64) (cc := .ne) (disp := 0xffffffffffffffb1#64)
        (bs := [0x75#8, 0xb1#8]) (rb := rbE1) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      by_cases hRem0 : remPtr = 0#64
      · rw [show X86.evalCond .ne rbE1.rflags = false by simp [X86.evalCond, hZfE1, hRem0]] at he1
        refine step_bind (udivmodti4_noReloc hreal 0xe1 2 [0x75#8, 0xb1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using he1) (by sep_perm) ?_
        -- 0xe3: jmp 0x9b (eb b6)
        have he3 := step_jmp_rel (cfg := runCfg) (pc := base + 0xe3#64) (disp := 0xffffffffffffffb6#64)
          (bs := [0xeb#8, 0xb6#8]) (rb := rbE1) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        dsimp only [List.length] at he3
        rw [show base + 0xe3#64 + BitVec.ofNat 64 2 + 0xffffffffffffffb6#64 = base + 0x9b#64 from by bv_omega] at he3
        refine step_bind (udivmodti4_noReloc hreal 0xe3 2 [0xeb#8, 0xb6#8] (by decide +kernel) (by decide +kernel))
          he3 (by sep_perm) ?_
        have hR : RemPost = X86.emp := by simp [RemPost, hRem0]
        refine X86.Reaches.mono_pre (by
          simp only [hRem0, ↓reduceIte, hR, show pl.atomAddr udivmodti4Atom.id = base from rfl]; sep_perm)
          (hTail9b (DropT := X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
            X86.codeAt base slice ∗ X86.codeAt base slice ∗ DropJ) rbE1 hCalE1 hRaxE1 hRcxE1 hDfE1)
      · rw [show X86.evalCond .ne rbE1.rflags = true by simp [X86.evalCond, hZfE1, hRem0]] at he1
        dsimp only [List.length] at he1
        rw [show (if true = true then base + 0xe1#64 + BitVec.ofNat 64 2 + 0xffffffffffffffb1#64 else base + 0xe1#64 + BitVec.ofNat 64 2) = base + 0x94#64 from by simp only [↓reduceIte]; bv_omega] at he1
        refine step_bind (udivmodti4_noReloc hreal 0xe1 2 [0x75#8, 0xb1#8] (by decide +kernel) (by decide +kernel))
          he1 (by sep_perm) ?_
        refine X86.Reaches.mono_pre (by
          simp only [hRem0, ↓reduceIte, show pl.atomAddr udivmodti4Atom.id = base from rfl]; sep_perm)
          (hTail94 (DropT := X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
            X86.codeAt base slice ∗ DropJ) rbE1 hRem0 hCalE1 hRaxE1 hRcxE1 hRdiE1 hRsiE1 hR8E1 hDfE1)
    -- 0x9f: cmp rsi, r9 (4c 39 ce)
    have h9f := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x9f#64) (r1 := .rsi) (r2 := .r9)
      (bs := [0x4c#8, 0x39#8, 0xce#8]) (rb := rb06) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivmodti4_noReloc hreal 0x9f 3 [0x4c#8, 0x39#8, 0xce#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h9f) (by sep_perm) ?_
    let rbA2 := rb06.setRFlags (computeSub .Q64 (rb06.readReg64 .rsi) (rb06.readReg64 .r9) false rb06.rflags.df).2
    have hCfA2 : rbA2.rflags.cf = decide (aHi.toNat < bLo.toNat) := by
      simp [rbA2, rflags_setRFlags', hRsi06, hR9_06, computeSub_Q64_cf]
    -- 0xa2: jae 0xb1 (73 0d)
    have ha2 := step_jcc_rel (cfg := runCfg) (pc := base + 0xa2#64) (cc := .ae) (disp := 0x0d#64)
      (bs := [0x73#8, 0x0d#8]) (rb := rbA2) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    by_cases hlt : aHi.toNat < bLo.toNat
    · -- Sub-branch `aHi < bLo` (`0xa4..0xb0` -> `0xd9`)
      rw [show X86.evalCond .ae rbA2.rflags = false by simp [X86.evalCond, hCfA2, hlt]] at ha2
      refine step_bind (udivmodti4_noReloc hreal 0xa2 2 [0x73#8, 0x0d#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using ha2) (by sep_perm) ?_
      have ha4 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa4#64) (dst := .rax) (src := .rdi)
        (bs := [0x48#8, 0x89#8, 0xf8#8]) (rb := rbA2) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0xa4 3 [0x48#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using ha4) (by sep_perm) ?_
      let rbA7 := rbA2.writeReg64 .rax (rbA2.readReg64 .rdi)
      have ha7 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa7#64) (dst := .rdx) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf2#8]) (rb := rbA7) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0xa7 3 [0x48#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using ha7) (by sep_perm) ?_
      refine reaches_abstract_rb fun rbAA hrbAA => ?_
      have hRaxAA : rbAA.readReg64 .rax = aLo := by
        rw [hrbAA]; simp [rbA7, rbA2, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, readReg64_setRFlags, hRdi06]
      have hRdxAA : rbAA.readReg64 .rdx = aHi := by
        rw [hrbAA]; simp [rbA7, rbA2, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, readReg64_setRFlags, hRsi06]
      have hR9AA : rbAA.readReg64 .r9 = bLo := by
        rw [hrbAA]; simp [rbA7, rbA2, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR9_06]
      obtain ⟨_, hqLt, hqLo, hqHi, hrLo, hrHi⟩ := div128_bHi_zero_lt (aLo := aLo) hbLoNe hlt
      have haa := step_div_reg64 (cfg := runCfg) (pc := base + 0xaa#64) (src := .r9)
        (bs := [0x49#8, 0xf7#8, 0xf1#8]) (rb := rbAA) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [hR9AA]; exact hbLoNe) (by rw [hRdxAA, hRaxAA, hR9AA]; exact hqLt)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xaa 3 [0x49#8, 0xf7#8, 0xf1#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using haa) (by sep_perm) fun rbAD hAgreeAD => ?_
      have had := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xad#64) (r := .rcx)
        (bs := [0x31#8, 0xc9#8]) (rb := rbAD) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xad 2 [0x31#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using had) (by sep_perm) fun rbAF hAgreeAF => ?_
      have haf := step_jmp_rel (cfg := runCfg) (pc := base + 0xaf#64) (disp := 0x28#64)
        (bs := [0xeb#8, 0x28#8]) (rb := rbAF) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0xaf 2 [0xeb#8, 0x28#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using haf) (by sep_perm) ?_
      subst hbHi0
      refine X86.Reaches.mono_pre (by sep_perm)
        (hJoinD9 rbAF
          (fun reg hreg => by
            have h1 : .rcx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h2 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h3 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [← agree_gpr hAgreeAF reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1,
              ← agree_gpr hAgreeAD reg, readReg64_writeReg64_of_ne _ h2, readReg64_writeReg64_of_ne _ h3, hrbAA]
            simp only [rbA7, rbA2, readReg64_writeReg64_of_ne _ h2, readReg64_writeReg64_of_ne _ h3, readReg64_setRFlags]
            exact hCallee06 reg hreg)
          (by rw [← agree_gpr hAgreeAF .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                ← agree_gpr hAgreeAD .rax, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
                hRdxAA, hRaxAA, hR9AA]; exact hqLo.symm)
          (by rw [← agree_gpr hAgreeAF .rcx, readReg64_setRFlags, readReg64_writeReg64_self]; exact hqHi.symm)
          (by rw [← agree_gpr hAgreeAF .rdx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                ← agree_gpr hAgreeAD .rdx, readReg64_writeReg64_self, hRdxAA, hRaxAA, hR9AA]; exact hrLo.symm)
          hrHi
          (by rw [← agree_gpr hAgreeAF .r8, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                ← agree_gpr hAgreeAD .r8, readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_of_ne _ (by decide), hrbAA]
              simp [rbA7, rbA2, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR8_06])
          (by rw [← agree_df hAgreeAF, rflags_setRFlags']; simp only [computeLogicFlags]
              rw [← agree_df hAgreeAD, rflags_writeReg64', rflags_writeReg64', hrbAA]
              simp [rbA7, rbA2, rflags_writeReg64', rflags_setRFlags', computeSub, hDf06]))
    · -- Sub-branch `aHi ≥ bLo` (`0xb1..0xd8` -> `0xd9`)
      rw [show X86.evalCond .ae rbA2.rflags = true by simp [X86.evalCond, hCfA2, hlt]] at ha2
      refine step_bind (udivmodti4_noReloc hreal 0xa2 2 [0x73#8, 0x0d#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using ha2) (by sep_perm) ?_
      have hb1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xb1#64) (dst := .rax) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf0#8]) (rb := rbA2) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0xb1 3 [0x48#8, 0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hb1) (by sep_perm) ?_
      let rbB4 := rbA2.writeReg64 .rax (rbA2.readReg64 .rsi)
      have hb4 := step_or_reg64_reg64 (cfg := runCfg) (pc := base + 0xb4#64) (dst := .rax) (src := .r9)
        (bs := [0x4c#8, 0x09#8, 0xc8#8]) (rb := rbB4) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xb4 3 [0x4c#8, 0x09#8, 0xc8#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hb4) (by sep_perm) fun rbB7 hAgreeB7 => ?_
      have hRaxB7 : rbB7.readReg64 .rax = aHi ||| bLo := by
        have := agree_gpr hAgreeB7 .rax
        simpa [rbB4, rbA2, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, hRsi06, hR9_06] using this.symm
      have hb7 := step_shr_reg64_imm32 (cfg := runCfg) (pc := base + 0xb7#64) (dst := .rax)
        (bs := [0x48#8, 0xc1#8, 0xe8#8, 0x20#8]) (rb := rbB7) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xb7 4 [0x48#8, 0xc1#8, 0xe8#8, 0x20#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using hb7) (by sep_perm) fun rbBB hAgreeBB => ?_
      have hZfBB : rbBB.rflags.zf = (((aHi ||| bLo) >>> 32) == 0#64) := by
        have := agree_zf hAgreeBB; simpa [rflags_setRFlags', hRaxB7] using this.symm
      have hPresBB : ∀ r : Reg64, r ≠ .rax → rbBB.readReg64 r = rb06.readReg64 r := fun r hr => by
        rw [← agree_gpr hAgreeBB r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hr.symm,
          ← agree_gpr hAgreeB7 r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hr.symm]
        simp [rbB4, rbA2, readReg64_writeReg64_of_ne _ hr.symm, readReg64_setRFlags]
      have hDfBB : rbBB.rflags.df = rb.rflags.df := by
        rw [← agree_df hAgreeBB, rflags_setRFlags']; dsimp only []
        rw [← agree_df hAgreeB7, rflags_setRFlags']; simp only [computeLogicFlags]
        simp [rbB4, rbA2, rflags_writeReg64', rflags_setRFlags', computeSub, hDf06]
      obtain ⟨hqHiLt, hr1Lt, hqLoLt, _, hqLoEq, hqHiEq, hrLoEq, hrHiEq⟩ := div128_bHi_zero_ge (aLo := aLo) (aHi := aHi) hbLoNe
      -- Shared join at `0xd3`: `mov rax, rdi; div r9` -> `0xd9`
      have hJoinD3 : ∀ {DropK : X86.SepProp} (rbD3 : X86Regs),
          (∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
            rbD3.readReg64 reg = rb.readReg64 reg) →
          rbD3.readReg64 .rdi = aLo →
          rbD3.readReg64 .r9 = bLo →
          rbD3.readReg64 .r8 = remPtr →
          rbD3.readReg64 .rcx = BitVec.ofNat 64 (aHi.toNat / bLo.toNat) →
          rbD3.readReg64 .rdx = BitVec.ofNat 64 (aHi.toNat % bLo.toNat) →
          rbD3.rflags.df = rb.rflags.df →
          X86.Reaches runCfg (base + 0xd3#64)
            (X86.codeAt base slice ∗ X86.regsOwn rbD3 ∗ X86.retSlot sp0 retAddr ∗
             X86.stackBytes sp0 cap ∗ (if remPtr = 0#64 then X86.emp else X86.ptsToUninit remPtr 16) ∗ DropK)
            (fun pc' => ⌜pc' = retAddr⌝ ∗
              ∃ₛ rbOut : X86Regs,
                ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
                X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
                ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
        intro DropK rbD3 hCalD3 hRdiD3 hR9D3 hR8D3 hRcxD3 hRdxD3 hDfD3
        have hd3 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xd3#64) (dst := .rax) (src := .rdi)
          (bs := [0x48#8, 0x89#8, 0xf8#8]) (rb := rbD3) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0xd3 3 [0x48#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hd3) (by sep_perm) ?_
        let rbD6 := rbD3.writeReg64 .rax (rbD3.readReg64 .rdi)
        have hRaxD6 : rbD6.readReg64 .rax = aLo := by simp [rbD6, readReg64_writeReg64_self, hRdiD3]
        have hRdxD6 : rbD6.readReg64 .rdx = BitVec.ofNat 64 (aHi.toNat % bLo.toNat) := by
          simp [rbD6, readReg64_writeReg64_of_ne, hRdxD3]
        have hR9D6 : rbD6.readReg64 .r9 = bLo := by simp [rbD6, readReg64_writeReg64_of_ne, hR9D3]
        have hRdxD6Nat : (rbD6.readReg64 .rdx).toNat = aHi.toNat % bLo.toNat := by
          rw [hRdxD6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1Lt]
        have hd6 := step_div_reg64 (cfg := runCfg) (pc := base + 0xd6#64) (src := .r9)
          (bs := [0x49#8, 0xf7#8, 0xf1#8]) (rb := rbD6) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR9D6]; exact hbLoNe)
          (by rw [hRdxD6Nat, hRaxD6, hR9D6]; exact hqLoLt)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xd6 3 [0x49#8, 0xf7#8, 0xf1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hd6) (by sep_perm) fun rbD9 hAgreeD9 => ?_
        subst hbHi0
        refine X86.Reaches.mono_pre (by sep_perm)
          (hJoinD9 rbD9
            (fun reg hreg => by
              have h1 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h2 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [← agree_gpr hAgreeD9 reg, readReg64_writeReg64_of_ne _ h1, readReg64_writeReg64_of_ne _ h2]
              simp only [rbD6, readReg64_writeReg64_of_ne _ h2]; exact hCalD3 reg hreg)
            (by rw [← agree_gpr hAgreeD9 .rax, readReg64_writeReg64_of_ne _ (by decide),
                  readReg64_writeReg64_self, hRdxD6Nat, hRaxD6, hR9D6]; exact hqLoEq.symm)
            (by rw [← agree_gpr hAgreeD9 .rcx, readReg64_writeReg64_of_ne _ (by decide),
                  readReg64_writeReg64_of_ne _ (by decide)]
                simp [rbD6, readReg64_writeReg64_of_ne, hRcxD3]; exact hqHiEq.symm)
            (by rw [← agree_gpr hAgreeD9 .rdx, readReg64_writeReg64_self, hRdxD6Nat, hRaxD6, hR9D6]; exact hrLoEq.symm)
            hrHiEq
            (by rw [← agree_gpr hAgreeD9 .r8, readReg64_writeReg64_of_ne _ (by decide),
                  readReg64_writeReg64_of_ne _ (by decide)]
                simp [rbD6, readReg64_writeReg64_of_ne, hR8D3])
            (by rw [← agree_df hAgreeD9, rflags_writeReg64', rflags_writeReg64']; simp [rbD6, rflags_writeReg64', hDfD3]))
      -- 0xbb: je 0xca (74 0d)
      have hbb := step_jcc_rel (cfg := runCfg) (pc := base + 0xbb#64) (cc := .e) (disp := 0x0d#64)
        (bs := [0x74#8, 0x0d#8]) (rb := rbBB) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      by_cases h32 : (aHi ||| bLo) >>> 32 = 0#64
      · -- 32-bit fast path (`0xca..0xd2` -> `0xd3`)
        obtain ⟨haHi32, hbLo32⟩ := bv64_or_shr32_zero h32
        rw [show X86.evalCond .e rbBB.rflags = true by simp [X86.evalCond, hZfBB, h32]] at hbb
        refine step_bind (udivmodti4_noReloc hreal 0xbb 2 [0x74#8, 0x0d#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hbb) (by sep_perm) ?_
        have hca := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0xca#64) (dst := .rax) (src := .rsi)
          (bs := [0x89#8, 0xf0#8]) (rb := rbBB) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0xca 2 [0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hca) (by sep_perm) ?_
        let rbCC := rbBB.writeReg64 .rax (((rbBB.readReg64 .rsi).truncate 32).zeroExtend 64)
        have hcc := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xcc#64) (r := .rdx)
          (bs := [0x31#8, 0xd2#8]) (rb := rbCC) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xcc 2 [0x31#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hcc) (by sep_perm) fun rbCE hAgreeCE => ?_
        have hRaxCE : rbCE.readReg64 .rax = aHi := by
          rw [← agree_gpr hAgreeCE .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rbCC, readReg64_writeReg64_self, hPresBB .rsi (by decide), hRsi06, haHi32]
        have hRdxCE : rbCE.readReg64 .rdx = 0#64 := by
          rw [← agree_gpr hAgreeCE .rdx, readReg64_setRFlags, readReg64_writeReg64_self]
        have hR9CE : rbCE.readReg64 .r9 = bLo := by
          rw [← agree_gpr hAgreeCE .r9, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rbCC, readReg64_writeReg64_of_ne, hPresBB .r9 (by decide), hR9_06]
        have haHiLt32 : aHi.toNat < 2 ^ 32 := by
          rw [← haHi32]; exact Nat.lt_of_lt_of_le (BitVec.isLt (aHi.truncate 32)) (by decide)
        have hbLoLt32 : bLo.toNat < 2 ^ 32 := by
          rw [← hbLo32]; exact Nat.lt_of_lt_of_le (BitVec.isLt (bLo.truncate 32)) (by decide)
        have hqHiLt32 : aHi.toNat / bLo.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haHiLt32
        have hr1Lt32 : aHi.toNat % bLo.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) haHiLt32
        have hce := step_div_reg32 (cfg := runCfg) (pc := base + 0xce#64) (src := .r9)
          (bs := [0x41#8, 0xf7#8, 0xf1#8]) (rb := rbCE) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR9CE, hbLo32]; exact hbLoNe)
          (by rw [hRdxCE, hRaxCE, hR9CE, haHi32, hbLo32]; simpa using hqHiLt32)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xce 3 [0x41#8, 0xf7#8, 0xf1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hce) (by sep_perm) fun rbD1 hAgreeD1 => ?_
        have hd1 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0xd1#64) (dst := .rcx) (src := .rax)
          (bs := [0x89#8, 0xc1#8]) (rb := rbD1) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0xd1 2 [0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hd1) (by sep_perm) ?_
        refine reaches_abstract_rb fun rbD3 hrbD3 => ?_
        refine X86.Reaches.mono_pre (by sep_perm)
          (hJoinD3 rbD3
            (fun reg hreg => by
              have h1 : .rcx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h2 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h3 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [hrbD3, readReg64_writeReg64_of_ne _ h1, ← agree_gpr hAgreeD1 reg,
                readReg64_writeReg64_of_ne _ h2, readReg64_writeReg64_of_ne _ h3,
                ← agree_gpr hAgreeCE reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2]
              simp only [rbCC, readReg64_writeReg64_of_ne _ h3]
              rw [hPresBB reg h3.symm]; exact hCallee06 reg hreg)
            (by rw [hrbD3, readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeD1 .rdi,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  ← agree_gpr hAgreeCE .rdi, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
                simp [rbCC, readReg64_writeReg64_of_ne, hPresBB .rdi (by decide), hRdi06])
            (by rw [hrbD3, readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeD1 .r9,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hR9CE])
            (by rw [hrbD3, readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeD1 .r8,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  ← agree_gpr hAgreeCE .r8, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
                simp [rbCC, readReg64_writeReg64_of_ne, hPresBB .r8 (by decide), hR8_06])
            (by rw [hrbD3, readReg64_writeReg64_self, ← agree_gpr hAgreeD1 .rax,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, hRdxCE, hRaxCE, hR9CE]
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt haHiLt32, Nat.mod_eq_of_lt hbLoLt32, Nat.mod_eq_of_lt aHi.isLt,
                  Nat.mod_eq_of_lt bLo.isLt, Nat.mod_eq_of_lt hqHiLt32, Nat.mod_eq_of_lt hqHiLt])
            (by rw [hrbD3, readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeD1 .rdx,
                  readReg64_writeReg64_self, hRdxCE, hRaxCE, hR9CE]
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haHiLt32,
                  Nat.mod_eq_of_lt hbLoLt32, Nat.mod_eq_of_lt aHi.isLt, Nat.mod_eq_of_lt bLo.isLt,
                  Nat.mod_eq_of_lt hr1Lt32, Nat.mod_eq_of_lt hr1Lt])
            (by rw [hrbD3, rflags_writeReg64', ← agree_df hAgreeD1, rflags_writeReg64', rflags_writeReg64',
                  ← agree_df hAgreeCE, rflags_setRFlags']; simp only [computeLogicFlags, rbCC, rflags_writeReg64', hDfBB]))
      · -- 64-bit path (`0xbd..0xc9` -> `0xd3`)
        rw [show X86.evalCond .e rbBB.rflags = false by simp [X86.evalCond, hZfBB, h32]] at hbb
        refine step_bind (udivmodti4_noReloc hreal 0xbb 2 [0x74#8, 0x0d#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hbb) (by sep_perm) ?_
        have hbd := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xbd#64) (dst := .rax) (src := .rsi)
          (bs := [0x48#8, 0x89#8, 0xf0#8]) (rb := rbBB) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0xbd 3 [0x48#8, 0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hbd) (by sep_perm) ?_
        let rbC0 := rbBB.writeReg64 .rax (rbBB.readReg64 .rsi)
        have hc0 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xc0#64) (r := .rdx)
          (bs := [0x31#8, 0xd2#8]) (rb := rbC0) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xc0 2 [0x31#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hc0) (by sep_perm) fun rbC2 hAgreeC2 => ?_
        have hRaxC2 : rbC2.readReg64 .rax = aHi := by
          rw [← agree_gpr hAgreeC2 .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rbC0, readReg64_writeReg64_self, hPresBB .rsi (by decide), hRsi06]
        have hRdxC2 : rbC2.readReg64 .rdx = 0#64 := by
          rw [← agree_gpr hAgreeC2 .rdx, readReg64_setRFlags, readReg64_writeReg64_self]
        have hR9C2 : rbC2.readReg64 .r9 = bLo := by
          rw [← agree_gpr hAgreeC2 .r9, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rbC0, readReg64_writeReg64_of_ne, hPresBB .r9 (by decide), hR9_06]
        have hc2 := step_div_reg64 (cfg := runCfg) (pc := base + 0xc2#64) (src := .r9)
          (bs := [0x49#8, 0xf7#8, 0xf1#8]) (rb := rbC2) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hR9C2]; exact hbLoNe) (by rw [hRdxC2, hRaxC2, hR9C2]; simpa using hqHiLt)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xc2 3 [0x49#8, 0xf7#8, 0xf1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hc2) (by sep_perm) fun rbC5 hAgreeC5 => ?_
        have hc5 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xc5#64) (dst := .rcx) (src := .rax)
          (bs := [0x48#8, 0x89#8, 0xc1#8]) (rb := rbC5) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0xc5 3 [0x48#8, 0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hc5) (by sep_perm) ?_
        let rbC8 := rbC5.writeReg64 .rcx (rbC5.readReg64 .rax)
        have hc8 := step_jmp_rel (cfg := runCfg) (pc := base + 0xc8#64) (disp := 0x09#64)
          (bs := [0xeb#8, 0x09#8]) (rb := rbC8) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0xc8 2 [0xeb#8, 0x09#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using hc8) (by sep_perm) ?_
        refine X86.Reaches.mono_pre (by sep_perm)
          (hJoinD3 rbC8
            (fun reg hreg => by
              have h1 : .rcx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h2 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h3 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              dsimp only [rbC8]; rw [readReg64_writeReg64_of_ne _ h1, ← agree_gpr hAgreeC5 reg,
                readReg64_writeReg64_of_ne _ h2, readReg64_writeReg64_of_ne _ h3,
                ← agree_gpr hAgreeC2 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2]
              simp only [rbC0, readReg64_writeReg64_of_ne _ h3]
              rw [hPresBB reg h3.symm]; exact hCallee06 reg hreg)
            (by dsimp only [rbC8]; rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeC5 .rdi,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  ← agree_gpr hAgreeC2 .rdi, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
                simp [rbC0, readReg64_writeReg64_of_ne, hPresBB .rdi (by decide), hRdi06])
            (by dsimp only [rbC8]; rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeC5 .r9,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hR9C2])
            (by dsimp only [rbC8]; rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeC5 .r8,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                  ← agree_gpr hAgreeC2 .r8, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
                simp [rbC0, readReg64_writeReg64_of_ne, hPresBB .r8 (by decide), hR8_06])
            (by dsimp only [rbC8]; rw [readReg64_writeReg64_self, ← agree_gpr hAgreeC5 .rax,
                  readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, hRdxC2, hRaxC2, hR9C2]; simp)
            (by dsimp only [rbC8]; rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgreeC5 .rdx,
                  readReg64_writeReg64_self, hRdxC2, hRaxC2, hR9C2]; simp)
            (by dsimp only [rbC8]; rw [rflags_writeReg64', ← agree_df hAgreeC5, rflags_writeReg64', rflags_writeReg64',
                  ← agree_df hAgreeC2, rflags_setRFlags']; simp only [computeLogicFlags, rbC0, rflags_writeReg64', hDfBB]))
  · -- Branch `bHi ≠ 0` (`0x0c..0x9e`, pushes/pops `rbx`)
    rw [show X86.evalCond .e rb06.rflags = false by simp [X86.evalCond, hZf06, hbHi0]] at h06
    refine step_bind (udivmodti4_noReloc hreal 0x6 6 [0x0f#8, 0x84#8, 0x93#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h06) (by sep_perm) ?_
    obtain ⟨hbsrSome, hrLt, _, _⟩ := highestSetBitAux_eq_some_bsr64 hbHi0
    let r := bsr64 bHi
    let d : BitVec 64 := if r = 63 then bHi else (bHi <<< (64 - (r + 1))) ||| (bLo >>> (r + 1))
    obtain ⟨hdEq, hdGe, _⟩ := bv64_shrd_bHi_eq_div (bLo := bLo) hbHi0
    have hdEq' : d.toNat = (bHi ++ bLo).toNat / 2 ^ (r + 1) := by
      simpa [d, r, bv64_and_mask64', BitVec.or_comm] using hdEq
    have hdGe' : 2 ^ 63 ≤ d.toNat := by
      simpa [d, r, bv64_and_mask64', BitVec.or_comm] using hdGe
    obtain ⟨hq0Lt, hq2Lt, hq2Ble, _, hqFinEq, hrFinEq, hqFinLt⟩ := knuth_div128_correct (aLo := aLo) (aHi := aHi) hbHi0
    -- Split 8 bytes from `stackBytes sp0 cap` for `push rbx`
    have hStackSplit : X86.stackBytes sp0 cap ⊢
        X86.ptsToUninit (sp0 - 8#64) 8 ∗ X86.stackBytes (sp0 - 8#64) (cap - 8) := by
      have hsp := X86.stackBytes_split (rsp := sp0) (cap := cap) (frame := 8) hCap
      rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hsp
      exact X86.Entails.trans hsp (by sep_perm)
    -- 0x0c: push rbx (53)
    have h0c := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xc#64) (bs := [0x53#8]) (src := .rbx)
      (rb := rb06) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    dsimp only [List.length] at h0c
    rw [hCallee06 .rsp (Or.inl rfl), hCallee06 .rbx (Or.inr (Or.inr (Or.inl rfl)))] at h0c
    refine step_bind (udivmodti4_noReloc hreal 0xc 1 [0x53#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h0c)
      (X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes sp0 cap ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ hStackSplit) (by sep_perm))) ?_
    let rb0d := rb06.writeReg64 .rsp (sp0 - 8#64)
    -- 0x0d: bsr r10, rcx (4c 0f bd d1)
    have h0d := step_bsr_reg64_some (cfg := runCfg) (pc := base + 0xd#64) (dst := .r10) (src := .rcx)
      (bs := [0x4c#8, 0x0f#8, 0xbd#8, 0xd1#8]) (rb := rb0d) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      (by rw [show rb0d.readReg64 .rcx = bHi by simp [rb0d, readReg64_writeReg64_of_ne, hRcx06]]; exact hbsrSome)
    refine step_bind_exists_pure (udivmodti4_noReloc hreal 0xd 4 [0x4c#8, 0x0f#8, 0xbd#8, 0xd1#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h0d) (by sep_perm) fun rb11 hAgree11 => ?_
    have hR10_11 : rb11.readReg64 .r10 = BitVec.ofNat 64 r := by
      have := agree_gpr hAgree11 .r10; simpa [readReg64_setRFlags, readReg64_writeReg64_self] using this.symm
    have hPres11 : ∀ reg : Reg64, reg ≠ .r10 → reg ≠ .rsp → rb11.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 => by
      have := agree_gpr hAgree11 reg
      simpa [rb0d, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h2.symm] using this.symm
    have hRsp11 : rb11.readReg64 .rsp = sp0 - 8#64 := by
      have := agree_gpr hAgree11 .rsp
      simpa [rb0d, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self] using this.symm
    have hDf11 : rb11.rflags.df = rb.rflags.df := by
      rw [← agree_df hAgree11, rflags_setRFlags']; simp [rb0d, rflags_writeReg64', hDf06]
    -- 0x11: mov edx, r10d; 0x14: xor edx, 0x3f; 0x17: mov al, 0x40; 0x19: sub al, dl
    have h11 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x11#64) (dst := .rdx) (src := .r10)
      (bs := [0x44#8, 0x89#8, 0xd2#8]) (rb := rb11) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivmodti4_noReloc hreal 0x11 3 [0x44#8, 0x89#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h11) (by sep_perm) ?_
    let rb14 := rb11.writeReg64 .rdx (((rb11.readReg64 .r10).truncate 32).zeroExtend 64)
    have h14 := step_xor_reg32_imm (cfg := runCfg) (pc := base + 0x14#64) (dst := .rdx) (imm := 0x3f#64)
      (bs := [0x83#8, 0xf2#8, 0x3f#8]) (rb := rb14) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x14 3 [0x83#8, 0xf2#8, 0x3f#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h14) (by sep_perm) fun rb17 hAgree17 => ?_
    have hRdx17 : rb17.readReg64 .rdx = BitVec.ofNat 64 (63 - r) := by
      rw [← agree_gpr hAgree17 .rdx, readReg64_setRFlags, readReg64_writeReg64_self]
      have h14Eq : rb14.readReg64 .rdx = BitVec.ofNat 64 r := by
        simp only [rb14, readReg64_writeReg64_self, hR10_11]
        have hall : ∀ x : Fin 64, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x.val)) = BitVec.ofNat 64 x.val := by decide
        exact hall ⟨r, hrLt⟩
      rw [h14Eq]
      have hall : ∀ x : Fin 64,
          (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.val)) ^^^ 63#64) &&& 4294967295#64 =
            BitVec.ofNat 64 (63 - x.val) := by decide
      exact hall ⟨r, hrLt⟩
    have h17 := step_mov_reg8_imm (cfg := runCfg) (pc := base + 0x17#64) (dst := .al) (imm := 0x40#64)
      (bs := [0xb0#8, 0x40#8]) (rb := rb17) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivmodti4_noReloc hreal 0x17 2 [0xb0#8, 0x40#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h17) (by sep_perm) ?_
    let rb19 := rb17.writeReg8 .al ((0x40#64).truncate 8)
    have h19 := step_sub_reg8_reg8 (cfg := runCfg) (pc := base + 0x19#64) (dst := .al) (src := .dl)
      (bs := [0x28#8, 0xd0#8]) (rb := rb19) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivmodti4_noReloc hreal 0x19 2 [0x28#8, 0xd0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h19) (by sep_perm) ?_
    refine reaches_abstract_rb fun rb1b hrb1b => ?_
    have hDl19 : rb19.readReg8 .dl = BitVec.ofNat 8 (63 - r) := by
      rw [readReg8_dl]; dsimp only [rb19]
      rw [readReg64_writeReg8_al_of_ne _ _ (by decide), hRdx17]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_ofNat]
    have hAl19 : rb19.readReg8 .al = 0x40#8 := by dsimp only [rb19]; rw [readReg8_al_writeReg8_al]; rfl
    obtain ⟨hAlEq, hClEq, hTestZf⟩ := bv64_al_sub_clz hrLt rb19.rflags.df
    have hAl1b : rb1b.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
      rw [hrb1b, readReg8_al, readReg64_setRFlags, ← readReg8_al, readReg8_al_writeReg8_al, hAl19, hDl19]
      have hT8 : BitVec.ofNat 8 (63 - r) = (BitVec.ofNat 64 (63 - r)).truncate 8 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.toNat_ofNat]
      rw [hT8]; exact hAlEq
    have hPres1b : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → rb1b.readReg64 reg = rb11.readReg64 reg := fun reg h1 h2 => by
      rw [hrb1b, readReg64_setRFlags, readReg64_writeReg8_al_of_ne _ _ h1.symm]
      dsimp only [rb19]
      rw [readReg64_writeReg8_al_of_ne _ _ h1.symm, ← agree_gpr hAgree17 reg, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ h2.symm]
      simp [rb14, readReg64_writeReg64_of_ne _ h2.symm]
    have hDf1b : rb1b.rflags.df = rb.rflags.df := by
      rw [hrb1b, rflags_setRFlags']; simp only [computeSub, rb19, rflags_writeReg8_al]
      rw [← agree_df hAgree17, rflags_setRFlags']; simp only [computeLogicFlags, rb14, rflags_writeReg64', hDf11]
    -- 0x1b: mov rdx, r9; 0x1e: mov rbx, rcx; 0x21: mov ecx, eax
    have h1b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x1b#64) (dst := .rdx) (src := .r9)
      (bs := [0x4c#8, 0x89#8, 0xca#8]) (rb := rb1b) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivmodti4_noReloc hreal 0x1b 3 [0x4c#8, 0x89#8, 0xca#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h1b) (by sep_perm) ?_
    let rb1e := rb1b.writeReg64 .rdx (rb1b.readReg64 .r9)
    have h1e := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x1e#64) (dst := .rbx) (src := .rcx)
      (bs := [0x48#8, 0x89#8, 0xcb#8]) (rb := rb1e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivmodti4_noReloc hreal 0x1e 3 [0x48#8, 0x89#8, 0xcb#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h1e) (by sep_perm) ?_
    let rb21 := rb1e.writeReg64 .rbx (rb1e.readReg64 .rcx)
    have h21 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x21#64) (dst := .rcx) (src := .rax)
      (bs := [0x89#8, 0xc1#8]) (rb := rb21) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (udivmodti4_noReloc hreal 0x21 2 [0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h21) (by sep_perm) ?_
    refine reaches_abstract_rb fun rb23 hrb23 => ?_
    have hRdx23 : rb23.readReg64 .rdx = bLo := by
      rw [hrb23]; simp [rb21, rb1e, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        hPres1b .r9 (by decide) (by decide), hPres11 .r9 (by decide) (by decide), hR9_06]
    have hRbx23 : rb23.readReg64 .rbx = bHi := by
      rw [hrb23]; simp [rb21, rb1e, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        hPres1b .rcx (by decide) (by decide), hPres11 .rcx (by decide) (by decide), hRcx06]
    have hAl23 : rb23.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
      rw [readReg8_al, hrb23]; simp [rb21, rb1e, readReg64_writeReg64_of_ne]
      simpa [readReg8_al, BitVec.truncate] using hAl1b
    have hCl23 : rb23.readReg8 .cl = BitVec.ofNat 8 (r + 1) := by
      rw [readReg8_cl, hrb23, readReg64_writeReg64_self, bv64_trunc32_zext64_trunc8]
      simp [rb21, rb1e, readReg64_writeReg64_of_ne]
      simpa [readReg8_al, BitVec.truncate] using hAl1b
    have hR10_23 : rb23.readReg64 .r10 = BitVec.ofNat 64 r := by
      rw [hrb23]; simp [rb21, rb1e, readReg64_writeReg64_of_ne, hPres1b .r10 (by decide) (by decide), hR10_11]
    have hPres23 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rbx → reg ≠ .r10 → reg ≠ .rsp →
        rb23.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 => by
      rw [hrb23]; simp only [rb21, rb1e, readReg64_writeReg64_of_ne _ h3.symm,
        readReg64_writeReg64_of_ne _ h4.symm, readReg64_writeReg64_of_ne _ h2.symm]
      rw [hPres1b reg h1 h2, hPres11 reg h5 h6]
    have hRsp23 : rb23.readReg64 .rsp = sp0 - 8#64 := by
      rw [hrb23]; simp [rb21, rb1e, readReg64_writeReg64_of_ne, hPres1b .rsp (by decide) (by decide), hRsp11]
    have hDf23 : rb23.rflags.df = rb.rflags.df := by
      rw [hrb23]; simp [rb21, rb1e, rflags_writeReg64', hDf1b]
    -- Shared continuation from `0x33` to `0x9e`
    have hAfter33 : ∀ {Drop2 : X86.SepProp} (rb33 : X86Regs),
        (∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rbx → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp →
          rb33.readReg64 reg = rb06.readReg64 reg) →
        rb33.readReg64 .rsp = sp0 - 8#64 →
        rb33.readReg64 .r10 = BitVec.ofNat 64 r →
        rb33.readReg64 .r11 = d →
        rb33.readReg64 .rbx = bHi →
        rb33.rflags.df = rb.rflags.df →
        X86.Reaches runCfg (base + 0x33#64)
          (X86.codeAt base slice ∗ X86.regsOwn rb33 ∗ X86.retSlot sp0 retAddr ∗
           X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbx) ∗ X86.stackBytes (sp0 - 8#64) (cap - 8) ∗
           (if remPtr = 0#64 then X86.emp else X86.ptsToUninit remPtr 16) ∗ Drop2)
          (fun pc' => ⌜pc' = retAddr⌝ ∗
            ∃ₛ rbOut : X86Regs,
              ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
              X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
              ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
      intro Drop2 rb33 hPres33 hRsp33 hR10_33 hR11_33 hRbx33 hDf33
      -- 0x33: mov rax, rsi; 0x36: shld rax, rdi, 0x3f; 0x3b: mov rdx, rsi; 0x3e: shr rdx, 1
      have h33 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x33#64) (dst := .rax) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf0#8]) (rb := rb33) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0x33 3 [0x48#8, 0x89#8, 0xf0#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h33) (by sep_perm) ?_
      let rb36 := rb33.writeReg64 .rax (rb33.readReg64 .rsi)
      have h36 := step_shld_reg64_reg64_imm (cfg := runCfg) (pc := base + 0x36#64) (dst := .rax) (src := .rdi) (imm := 0x3f#8)
        (bs := [0x48#8, 0x0f#8, 0xa4#8, 0xf8#8, 0x3f#8]) (rb := rb36) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x36 5 [0x48#8, 0x0f#8, 0xa4#8, 0xf8#8, 0x3f#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h36) (by sep_perm) fun rb3b hAgree3b => ?_
      have h3b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x3b#64) (dst := .rdx) (src := .rsi)
        (bs := [0x48#8, 0x89#8, 0xf2#8]) (rb := rb3b) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0x3b 3 [0x48#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h3b) (by sep_perm) ?_
      let rb3e := rb3b.writeReg64 .rdx (rb3b.readReg64 .rsi)
      have h3e := step_shr_reg64_one (cfg := runCfg) (pc := base + 0x3e#64) (dst := .rdx)
        (bs := [0x48#8, 0xd1#8, 0xea#8]) (rb := rb3e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x3e 3 [0x48#8, 0xd1#8, 0xea#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h3e) (by sep_perm) fun rb41 hAgree41 => ?_
      have hPres41 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rbx → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp →
          rb41.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 h7 => by
        rw [← agree_gpr hAgree41 reg, readReg64_writeReg64_of_ne _ h2.symm]
        simp only [rb3e, readReg64_writeReg64_of_ne _ h2.symm]
        rw [← agree_gpr hAgree3b reg, readReg64_writeReg64_of_ne _ h1.symm]
        simp only [rb36, readReg64_writeReg64_of_ne _ h1.symm]
        exact hPres33 reg h1 h2 h3 h4 h5 h6 h7
      have hRsp41 : rb41.readReg64 .rsp = sp0 - 8#64 := by
        rw [← agree_gpr hAgree41 .rsp, readReg64_writeReg64_of_ne _ (by decide)]
        dsimp only [rb3e]; rw [readReg64_writeReg64_of_ne _ (by decide),
          ← agree_gpr hAgree3b .rsp, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb36, readReg64_writeReg64_of_ne, hRsp33]
      have hRax41 : rb41.readReg64 .rax = (aHi <<< 63) ||| (aLo >>> 1) := by
        rw [← agree_gpr hAgree41 .rax, readReg64_writeReg64_of_ne _ (by decide)]
        dsimp only [rb3e]; rw [readReg64_writeReg64_of_ne _ (by decide),
          ← agree_gpr hAgree3b .rax, readReg64_writeReg64_self]
        simp [rb36, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, bv64_and_mask64',
          hPres33 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hPres33 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hRsi06, hRdi06]
      have hRdx41 : rb41.readReg64 .rdx = aHi >>> 1 := by
        rw [← agree_gpr hAgree41 .rdx, readReg64_writeReg64_self]
        dsimp only [rb3e]; rw [readReg64_writeReg64_self,
          ← agree_gpr hAgree3b .rsi, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb36, readReg64_writeReg64_of_ne,
          hPres33 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRsi06]
      have hR10_41 : rb41.readReg64 .r10 = BitVec.ofNat 64 r := by
        rw [← agree_gpr hAgree41 .r10, readReg64_writeReg64_of_ne _ (by decide)]
        dsimp only [rb3e]; rw [readReg64_writeReg64_of_ne _ (by decide),
          ← agree_gpr hAgree3b .r10, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb36, readReg64_writeReg64_of_ne, hR10_33]
      have hR11_41 : rb41.readReg64 .r11 = d := by
        rw [← agree_gpr hAgree41 .r11, readReg64_writeReg64_of_ne _ (by decide)]
        dsimp only [rb3e]; rw [readReg64_writeReg64_of_ne _ (by decide),
          ← agree_gpr hAgree3b .r11, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb36, readReg64_writeReg64_of_ne, hR11_33]
      have hRbx41 : rb41.readReg64 .rbx = bHi := by
        rw [← agree_gpr hAgree41 .rbx, readReg64_writeReg64_of_ne _ (by decide)]
        dsimp only [rb3e]; rw [readReg64_writeReg64_of_ne _ (by decide),
          ← agree_gpr hAgree3b .rbx, readReg64_writeReg64_of_ne _ (by decide)]
        simp [rb36, readReg64_writeReg64_of_ne, hRbx33]
      have hDf41 : rb41.rflags.df = rb.rflags.df := by
        rw [← agree_df hAgree41, rflags_writeReg64']
        simp only [rb3e, rflags_writeReg64']
        rw [← agree_df hAgree3b, rflags_writeReg64']
        simp only [rb36, rflags_writeReg64', hDf33]
      have hdNe : d ≠ 0#64 := fun h => by rw [h] at hdGe'; simp at hdGe'
      have hNumEq : (aHi >>> 1).toNat <<< 64 ||| ((aHi <<< 63) ||| (aLo >>> 1)).toNat = (aHi ++ aLo).toNat / 2 := by
        simpa [bv64_and_mask64'] using (bv64_shld63_div2 aLo aHi).1
      -- 0x41: div r11; 0x44: mov r11, rax; 0x47: mov ecx, r10d
      have h41 := step_div_reg64 (cfg := runCfg) (pc := base + 0x41#64) (src := .r11)
        (bs := [0x49#8, 0xf7#8, 0xf3#8]) (rb := rb41) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [hR11_41]; exact hdNe) (by rw [hRdx41, hRax41, hR11_41, hNumEq, hdEq']; exact hq0Lt)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x41 3 [0x49#8, 0xf7#8, 0xf3#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h41) (by sep_perm) fun rb44 hAgree44 => ?_
      have h44 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x44#64) (dst := .r11) (src := .rax)
        (bs := [0x49#8, 0x89#8, 0xc3#8]) (rb := rb44) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0x44 3 [0x49#8, 0x89#8, 0xc3#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h44) (by sep_perm) ?_
      let rb47 := rb44.writeReg64 .r11 (rb44.readReg64 .rax)
      have h47 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x47#64) (dst := .rcx) (src := .r10)
        (bs := [0x44#8, 0x89#8, 0xd1#8]) (rb := rb47) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0x47 3 [0x44#8, 0x89#8, 0xd1#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h47) (by sep_perm) ?_
      refine reaches_abstract_rb fun rb4a hrb4a => ?_
      let q0 := ((aHi ++ aLo).toNat / 2) / ((bHi ++ bLo).toNat / 2 ^ (r + 1))
      let q1 := q0 / 2 ^ r
      let q2 := if q1 = 0 then 0 else q1 - 1
      have hR11_4a : rb4a.readReg64 .r11 = BitVec.ofNat 64 q0 := by
        rw [hrb4a]; simp [rb47, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
        rw [← agree_gpr hAgree44 .rax, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
          hRdx41, hRax41, hR11_41, hNumEq, hdEq']
      have hCl4a : (rb4a.readReg8 .cl).toNat &&& 63 = r := by
        rw [hrb4a, readReg8_cl, readReg64_writeReg64_self]
        dsimp only [rb47]
        rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree44 .r10,
          readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hR10_41,
          bv64_trunc32_zext64_trunc8]
        have h1 : (BitVec.ofNat 64 r).truncate 8 = BitVec.ofNat 8 r := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.truncate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 8 by omega)]
        rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 8 by omega)]
        have hand : r &&& 63 = r % 64 := by simpa using Nat.and_two_pow_sub_one_eq_mod r 6
        have hmod : r % 64 = r := Nat.mod_eq_of_lt hrLt
        omega
      have hPres4a : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rbx → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp →
          rb4a.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 h7 => by
        rw [hrb4a]; simp only [rb47, readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h6.symm]
        rw [← agree_gpr hAgree44 reg, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm]
        exact hPres41 reg h1 h2 h3 h4 h5 h6 h7
      have hRsp4a : rb4a.readReg64 .rsp = sp0 - 8#64 := by
        rw [hrb4a]; simp [rb47, readReg64_writeReg64_of_ne]
        rw [← agree_gpr hAgree44 .rsp, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRsp41]
      have hRbx4a : rb4a.readReg64 .rbx = bHi := by
        rw [hrb4a]; simp [rb47, readReg64_writeReg64_of_ne]
        rw [← agree_gpr hAgree44 .rbx, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRbx41]
      have hDf4a : rb4a.rflags.df = rb.rflags.df := by
        rw [hrb4a]; simp only [rb47, rflags_writeReg64']
        rw [← agree_df hAgree44, rflags_writeReg64', rflags_writeReg64', hDf41]
      -- Continuation from `0x4d` to `0x9e`
      have hAfter4d : ∀ {Drop3 : X86.SepProp} (rb4d : X86Regs),
          (∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rbx → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp →
            rb4d.readReg64 reg = rb06.readReg64 reg) →
          rb4d.readReg64 .rsp = sp0 - 8#64 →
          rb4d.readReg64 .r11 = BitVec.ofNat 64 q1 →
          rb4d.readReg64 .rbx = bHi →
          rb4d.rflags.df = rb.rflags.df →
          X86.Reaches runCfg (base + 0x4d#64)
            (X86.codeAt base slice ∗ X86.regsOwn rb4d ∗ X86.retSlot sp0 retAddr ∗
             X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbx) ∗ X86.stackBytes (sp0 - 8#64) (cap - 8) ∗
             (if remPtr = 0#64 then X86.emp else X86.ptsToUninit remPtr 16) ∗ Drop3)
            (fun pc' => ⌜pc' = retAddr⌝ ∗
              ∃ₛ rbOut : X86Regs,
                ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
                X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
                ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
        intro Drop3 rb4d hPres4d hRsp4d hR11_4d hRbx4d hDf4d
        -- 0x4d: cmp r11, 1; 0x51: adc r11, -1
        have h4d := step_cmp_reg64_imm (cfg := runCfg) (pc := base + 0x4d#64) (r := .r11) (imm := 1#64)
          (bs := [0x49#8, 0x83#8, 0xfb#8, 0x01#8]) (rb := rb4d) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x4d 4 [0x49#8, 0x83#8, 0xfb#8, 0x01#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h4d) (by sep_perm) ?_
        let rb51 := rb4d.setRFlags (computeSub .Q64 (rb4d.readReg64 .r11) 1#64 false rb4d.rflags.df).2
        have h51 := step_adc_reg64_imm (cfg := runCfg) (pc := base + 0x51#64) (dst := .r11) (imm := 0xffffffffffffffff#64)
          (bs := [0x49#8, 0x83#8, 0xd3#8, 0xff#8]) (rb := rb51) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x51 4 [0x49#8, 0x83#8, 0xd3#8, 0xff#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h51) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb55 hrb55 => ?_
        have hq1Lt : q1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hq0Lt
        let q2Bv : BitVec 64 := BitVec.ofNat 64 q2
        have hq2BvNat : q2Bv.toNat = q2 := by
          change (BitVec.ofNat 64 q2).toNat = q2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq2Lt]
        have hR11_55 : rb55.readReg64 .r11 = q2Bv := by
          rw [hrb55, readReg64_setRFlags, readReg64_writeReg64_self]
          simp only [rb51, readReg64_setRFlags, rflags_setRFlags', hR11_4d]
          have hdec := bv64_adc_neg1_dec (BitVec.ofNat 64 q1) rb4d.rflags.df
          have hdf : (computeSub .Q64 (BitVec.ofNat 64 q1) 1#64 false rb4d.rflags.df).2.df = rb4d.rflags.df := rfl
          rw [hdf, hdec]; simp [q2Bv, q2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq1Lt]
        have hPres55 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rbx → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp →
            rb55.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 h7 => by
          rw [hrb55, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h6.symm]
          simp only [rb51, readReg64_setRFlags]; exact hPres4d reg h1 h2 h3 h4 h5 h6 h7
        have hRsp55 : rb55.readReg64 .rsp = sp0 - 8#64 := by
          rw [hrb55, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; simp [rb51, readReg64_setRFlags, hRsp4d]
        have hRbx55 : rb55.readReg64 .rbx = bHi := by
          rw [hrb55, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; simp [rb51, readReg64_setRFlags, hRbx4d]
        have hDf55 : rb55.rflags.df = rb.rflags.df := by
          rw [hrb55, rflags_setRFlags']; simp only [computeAdd, rb51, rflags_setRFlags', computeSub, hDf4d]
        -- 0x55: mov r10, rbx; 0x58: imul r10, r11; 0x5c: mov rax, r9; 0x5f: mul r11
        -- 0x62: mov rcx, rax; 0x65: mov rax, r11; 0x68: add rdx, r10
        have h55 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x55#64) (dst := .r10) (src := .rbx)
          (bs := [0x49#8, 0x89#8, 0xda#8]) (rb := rb55) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x55 3 [0x49#8, 0x89#8, 0xda#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h55) (by sep_perm) ?_
        let rb58 := rb55.writeReg64 .r10 (rb55.readReg64 .rbx)
        have h58 := step_imul2_reg64 (cfg := runCfg) (pc := base + 0x58#64) (dst := .r10) (src := .r11)
          (bs := [0x4d#8, 0x0f#8, 0xaf#8, 0xd3#8]) (rb := rb58) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x58 4 [0x4d#8, 0x0f#8, 0xaf#8, 0xd3#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h58) (by sep_perm) fun rb5c hAgree5c => ?_
        have h5c := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x5c#64) (dst := .rax) (src := .r9)
          (bs := [0x4c#8, 0x89#8, 0xc8#8]) (rb := rb5c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x5c 3 [0x4c#8, 0x89#8, 0xc8#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h5c) (by sep_perm) ?_
        let rb5f := rb5c.writeReg64 .rax (rb5c.readReg64 .r9)
        have h5f := step_mul_reg64 (cfg := runCfg) (pc := base + 0x5f#64) (src := .r11)
          (bs := [0x49#8, 0xf7#8, 0xe3#8]) (rb := rb5f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x5f 3 [0x49#8, 0xf7#8, 0xe3#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h5f) (by sep_perm) fun rb62 hAgree62 => ?_
        have h62 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x62#64) (dst := .rcx) (src := .rax)
          (bs := [0x48#8, 0x89#8, 0xc1#8]) (rb := rb62) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x62 3 [0x48#8, 0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h62) (by sep_perm) ?_
        let rb65 := rb62.writeReg64 .rcx (rb62.readReg64 .rax)
        have h65 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x65#64) (dst := .rax) (src := .r11)
          (bs := [0x4c#8, 0x89#8, 0xd8#8]) (rb := rb65) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x65 3 [0x4c#8, 0x89#8, 0xd8#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h65) (by sep_perm) ?_
        let rb68 := rb65.writeReg64 .rax (rb65.readReg64 .r11)
        have h68 := step_add_reg64_reg64 (cfg := runCfg) (pc := base + 0x68#64) (dst := .rdx) (src := .r10)
          (bs := [0x4c#8, 0x01#8, 0xd2#8]) (rb := rb68) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x68 3 [0x4c#8, 0x01#8, 0xd2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h68) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb6b hrb6b => ?_
        have hRax5f : rb5f.readReg64 .rax = bLo := by
          simp [rb5f, readReg64_writeReg64_self, ← agree_gpr hAgree5c .r9, readReg64_writeReg64_of_ne, rb58]
          rw [hPres55 .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR9_06]
        have hR11_5f : rb5f.readReg64 .r11 = q2Bv := by
          dsimp only [rb5f]; rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree5c .r11,
            readReg64_writeReg64_of_ne _ (by decide)]; simp [rb58, readReg64_writeReg64_of_ne, hR11_55]
        have hPres6b : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rbx → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp →
            rb6b.readReg64 reg = rb06.readReg64 reg := fun reg h1 h2 h3 h4 h5 h6 h7 => by
          rw [hrb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm]
          simp only [rb68, rb65, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h3.symm]
          rw [← agree_gpr hAgree62 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm,
            readReg64_writeReg64_of_ne _ h1.symm]
          simp only [rb5f, readReg64_writeReg64_of_ne _ h1.symm]
          rw [← agree_gpr hAgree5c reg, readReg64_writeReg64_of_ne _ h5.symm]
          simp only [rb58, readReg64_writeReg64_of_ne _ h5.symm]
          exact hPres55 reg h1 h2 h3 h4 h5 h6 h7
        have hRsp6b : rb6b.readReg64 .rsp = sp0 - 8#64 := by
          rw [hrb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb68, rb65, readReg64_writeReg64_of_ne]
          rw [← agree_gpr hAgree62 .rsp, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb5f]; rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree5c .rsp,
            readReg64_writeReg64_of_ne _ (by decide)]; simp [rb58, readReg64_writeReg64_of_ne, hRsp55]
        have hRbx6b : rb6b.readReg64 .rbx = bHi := by
          rw [hrb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb68, rb65, readReg64_writeReg64_of_ne]
          rw [← agree_gpr hAgree62 .rbx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb5f]; rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree5c .rbx,
            readReg64_writeReg64_of_ne _ (by decide)]; simp [rb58, readReg64_writeReg64_of_ne, hRbx55]
        have hRax6b : rb6b.readReg64 .rax = q2Bv := by
          rw [hrb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb68, rb65, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
          rw [← agree_gpr hAgree62 .r11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), hR11_5f]
        have hRcx6b : rb6b.readReg64 .rcx = BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat) := by
          rw [hrb6b, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb68, rb65, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
          rw [← agree_gpr hAgree62 .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_self, hRax5f, hR11_5f]
        have hRdx6b : rb6b.readReg64 .rdx = BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) + bHi * q2Bv := by
          rw [hrb6b, readReg64_setRFlags, readReg64_writeReg64_self]
          have hd68 : rb68.readReg64 .rdx = BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) := by
            simp [rb68, rb65, readReg64_writeReg64_of_ne]
            rw [← agree_gpr hAgree62 .rdx, readReg64_setRFlags, readReg64_writeReg64_self, hRax5f, hR11_5f]
          have h10_68 : rb68.readReg64 .r10 = bHi * q2Bv := by
            simp [rb68, rb65, readReg64_writeReg64_of_ne]
            rw [← agree_gpr hAgree62 .r10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide)]
            dsimp only [rb5f]; rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree5c .r10,
              readReg64_writeReg64_self]
            simp [rb58, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, hRbx55, hR11_55]
          rw [hd68, h10_68]
        have hDf6b : rb6b.rflags.df = rb.rflags.df := by
          rw [hrb6b, rflags_setRFlags']; simp only [computeAdd, rb68, rb65, rflags_writeReg64']
          rw [← agree_df hAgree62, rflags_setRFlags']; dsimp only []
          simp only [rb5f, rflags_writeReg64']
          rw [← agree_df hAgree5c, rflags_writeReg64']; simp only [rb58, rflags_writeReg64', hDf55]
        -- 0x6b: sub rdi, rcx; 0x6e: sbb rsi, rdx; 0x71: xor ecx, ecx
        have h6b := step_sub_reg64_reg64 (cfg := runCfg) (pc := base + 0x6b#64) (dst := .rdi) (src := .rcx)
          (bs := [0x48#8, 0x29#8, 0xcf#8]) (rb := rb6b) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x6b 3 [0x48#8, 0x29#8, 0xcf#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h6b) (by sep_perm) ?_
        let rb6e := (rb6b.writeReg64 .rdi (rb6b.readReg64 .rdi - rb6b.readReg64 .rcx)).setRFlags
          (computeSub .Q64 (rb6b.readReg64 .rdi) (rb6b.readReg64 .rcx) false rb6b.rflags.df).2
        have h6e := step_sbb_reg64_reg64 (cfg := runCfg) (pc := base + 0x6e#64) (dst := .rsi) (src := .rdx)
          (bs := [0x48#8, 0x19#8, 0xd6#8]) (rb := rb6e) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x6e 3 [0x48#8, 0x19#8, 0xd6#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h6e) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb71 hrb71 => ?_
        have h71 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x71#64) (r := .rcx)
          (bs := [0x31#8, 0xc9#8]) (rb := rb71) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x71 2 [0x31#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h71) (by sep_perm) fun rb73 hAgree73 => ?_
        let pLo := BitVec.ofNat 64 (bLo.toNat * q2Bv.toNat)
        let pHi := BitVec.ofNat 64 ((bLo.toNat * q2Bv.toNat) >>> 64) + bHi * q2Bv
        let subLo := computeSub .Q64 aLo pLo false rb.rflags.df
        let subHi := computeSub .Q64 aHi pHi subLo.2.cf rb.rflags.df
        have hRdi73 : rb73.readReg64 .rdi = subLo.1 := by
          rw [← agree_gpr hAgree73 .rdi, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hrb71, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb6e, readReg64_setRFlags, readReg64_writeReg64_self,
            hPres6b .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hRdi06, hRcx6b, subLo, pLo, computeSub_Q64_val]
        have hRsi73 : rb73.readReg64 .rsi = subHi.1 := by
          rw [← agree_gpr hAgree73 .rsi, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hrb71, readReg64_setRFlags, readReg64_writeReg64_self]
          simp [rb6e, readReg64_setRFlags, rflags_setRFlags', readReg64_writeReg64_of_ne,
            hPres6b .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hPres6b .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hRsi06, hRdi06, hRcx6b, hRdx6b, hDf6b, subHi, subLo, pLo, pHi]; rfl
        have hRcx73 : rb73.readReg64 .rcx = 0#64 := by
          rw [← agree_gpr hAgree73 .rcx, readReg64_setRFlags, readReg64_writeReg64_self]
        have hRax73 : rb73.readReg64 .rax = q2Bv := by
          rw [← agree_gpr hAgree73 .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hrb71, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb6e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRax6b]
        have hR9_73 : rb73.readReg64 .r9 = bLo := by
          rw [← agree_gpr hAgree73 .r9, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hrb71, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb6e, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [hPres6b .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR9_06]
        have hR8_73 : rb73.readReg64 .r8 = remPtr := by
          rw [← agree_gpr hAgree73 .r8, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hrb71, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb6e, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [hPres6b .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR8_06]
        have hRbx73 : rb73.readReg64 .rbx = bHi := by
          rw [← agree_gpr hAgree73 .rbx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hrb71, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb6e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbx6b]
        have hRsp73 : rb73.readReg64 .rsp = sp0 - 8#64 := by
          rw [← agree_gpr hAgree73 .rsp, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hrb71, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb6e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp6b]
        have hCal73 : ∀ reg : Reg64, reg = .rbp ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
            rb73.readReg64 reg = rb.readReg64 reg := fun reg hreg => by
          have h1 : .rax ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> decide
          have h2 : .rdx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> decide
          have h3 : .rcx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> decide
          have h4 : .rbx ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> decide
          have h5 : .r10 ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> decide
          have h6 : .r11 ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> decide
          have h7 : .rsp ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> decide
          have h8 : .rsi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> decide
          have h9 : .rdi ≠ reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> decide
          rw [← agree_gpr hAgree73 reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h3,
            hrb71, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h8]
          simp only [rb6e, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h9]
          rw [hPres6b reg h1.symm h2.symm h3.symm h4.symm h5.symm h6.symm h7.symm]
          exact hCallee06 reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl <;> simp)
        have hDf73 : rb73.rflags.df = rb.rflags.df := by
          rw [← agree_df hAgree73, rflags_setRFlags']; simp only [computeLogicFlags]
          rw [hrb71, rflags_setRFlags']; simp only [computeSub, rb6e, rflags_setRFlags', hDf6b]
        -- 0x73: cmp rdi, r9; 0x76: mov rdx, rsi; 0x79: sbb rdx, rbx
        -- 0x7c: cmovb rbx, rcx; 0x80: cmovb r9, rcx; 0x84: sbb rax, -1; 0x88: sub rdi, r9; 0x8b: sbb rsi, rbx
        have h73 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x73#64) (r1 := .rdi) (r2 := .r9)
          (bs := [0x4c#8, 0x39#8, 0xcf#8]) (rb := rb73) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x73 3 [0x4c#8, 0x39#8, 0xcf#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h73) (by sep_perm) ?_
        let rb76 := rb73.setRFlags (computeSub .Q64 (rb73.readReg64 .rdi) (rb73.readReg64 .r9) false rb73.rflags.df).2
        have h76 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x76#64) (dst := .rdx) (src := .rsi)
          (bs := [0x48#8, 0x89#8, 0xf2#8]) (rb := rb76) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x76 3 [0x48#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h76) (by sep_perm) ?_
        let rb79 := rb76.writeReg64 .rdx (rb76.readReg64 .rsi)
        have h79 := step_sbb_reg64_reg64 (cfg := runCfg) (pc := base + 0x79#64) (dst := .rdx) (src := .rbx)
          (bs := [0x48#8, 0x19#8, 0xda#8]) (rb := rb79) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x79 3 [0x48#8, 0x19#8, 0xda#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h79) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb7c hrb7c => ?_
        let cfCmp1 := (computeSub .Q64 subLo.1 bLo false rb.rflags.df).2.cf
        let cfCmp2 := (computeSub .Q64 subHi.1 bHi cfCmp1 rb.rflags.df).2.cf
        have hCf7c : rb7c.rflags.cf = cfCmp2 := by
          rw [hrb7c, rflags_setRFlags']
          simp [rb79, rb76, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
            readReg64_setRFlags, rflags_setRFlags', rflags_writeReg64', hRdi73, hRsi73, hR9_73, hRbx73, hDf73, cfCmp2, cfCmp1]
          rfl
        have hDf7c : rb7c.rflags.df = rb.rflags.df := by
          rw [hrb7c, rflags_setRFlags']; simp only [computeSub, rb79, rflags_writeReg64', rb76, rflags_setRFlags', hDf73]
        have h7c := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x7c#64) (cc := .b) (dst := .rbx) (src := .rcx)
          (bs := [0x48#8, 0x0f#8, 0x42#8, 0xd9#8]) (rb := rb7c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x7c 4 [0x48#8, 0x0f#8, 0x42#8, 0xd9#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h7c) (by sep_perm) ?_
        let rb80 := if X86.evalCond .b rb7c.rflags then rb7c.writeReg64 .rbx (rb7c.readReg64 .rcx) else rb7c
        have h80 := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x80#64) (cc := .b) (dst := .r9) (src := .rcx)
          (bs := [0x4c#8, 0x0f#8, 0x42#8, 0xc9#8]) (rb := rb80) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x80 4 [0x4c#8, 0x0f#8, 0x42#8, 0xc9#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h80) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb84 hrb84 => ?_
        have h84 := step_sbb_reg64_imm (cfg := runCfg) (pc := base + 0x84#64) (dst := .rax) (imm := 0xffffffffffffffff#64)
          (bs := [0x48#8, 0x83#8, 0xd8#8, 0xff#8]) (rb := rb84) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x84 4 [0x48#8, 0x83#8, 0xd8#8, 0xff#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h84) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb88 hrb88 => ?_
        have h88 := step_sub_reg64_reg64 (cfg := runCfg) (pc := base + 0x88#64) (dst := .rdi) (src := .r9)
          (bs := [0x4c#8, 0x29#8, 0xcf#8]) (rb := rb88) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x88 3 [0x4c#8, 0x29#8, 0xcf#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h88) (by sep_perm) ?_
        let rb8b := (rb88.writeReg64 .rdi (rb88.readReg64 .rdi - rb88.readReg64 .r9)).setRFlags
          (computeSub .Q64 (rb88.readReg64 .rdi) (rb88.readReg64 .r9) false rb88.rflags.df).2
        have h8b := step_sbb_reg64_reg64 (cfg := runCfg) (pc := base + 0x8b#64) (dst := .rsi) (src := .rbx)
          (bs := [0x48#8, 0x19#8, 0xde#8]) (rb := rb8b) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind (udivmodti4_noReloc hreal 0x8b 3 [0x48#8, 0x19#8, 0xde#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h8b) (by sep_perm) ?_
        refine reaches_abstract_rb fun rb8e hrb8e => ?_
        -- Compute values before `pop rbx`
        have hRf80 : rb80.rflags = rb7c.rflags := by dsimp only [rb80]; split <;> simp [rflags_writeReg64']
        have hRf84 : rb84.rflags = rb7c.rflags := by
          rw [hrb84]; cases X86.evalCond .b rb80.rflags <;> simp [rflags_writeReg64', hRf80]
        have hPres84 : ∀ reg : Reg64, reg ≠ .rbx → reg ≠ .r9 → reg ≠ .rdx → rb84.readReg64 reg = rb73.readReg64 reg :=
          fun reg h1 h2 h3 => by
            rw [hrb84]; cases X86.evalCond .b rb80.rflags <;> simp only [↓reduceIte, Bool.false_eq_true, readReg64_writeReg64_of_ne _ h2.symm]
            all_goals (dsimp only [rb80]; cases X86.evalCond .b rb7c.rflags <;>
              simp [hrb7c, rb79, rb76, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h3.symm])
        have hR9_84 : rb84.readReg64 .r9 = if cfCmp2 then 0#64 else bLo := by
          rw [hrb84, show X86.evalCond .b rb80.rflags = cfCmp2 by simp [X86.evalCond, hRf80, hCf7c]]
          by_cases hcf : cfCmp2 = true
          · simp only [hcf, ↓reduceIte, readReg64_writeReg64_self]
            dsimp only [rb80]; rw [show X86.evalCond .b rb7c.rflags = true by simp [X86.evalCond, hCf7c, hcf]]
            simp [hrb7c, rb79, rb76, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRcx73]
          · simp only [hcf, Bool.false_eq_true, ↓reduceIte]
            dsimp only [rb80]; rw [show X86.evalCond .b rb7c.rflags = false by simp [X86.evalCond, hCf7c, hcf]]
            simp [hrb7c, rb79, rb76, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR9_73]
        have hRbx84 : rb84.readReg64 .rbx = if cfCmp2 then 0#64 else bHi := by
          rw [hrb84, show X86.evalCond .b rb80.rflags = cfCmp2 by simp [X86.evalCond, hRf80, hCf7c]]
          by_cases hcf : cfCmp2 = true
          · simp [hcf, readReg64_writeReg64_of_ne]
            dsimp only [rb80]; rw [show X86.evalCond .b rb7c.rflags = true by simp [X86.evalCond, hCf7c, hcf]]
            simp [hrb7c, rb79, rb76, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, hRcx73]
          · simp only [hcf, Bool.false_eq_true, ↓reduceIte]
            dsimp only [rb80]; rw [show X86.evalCond .b rb7c.rflags = false by simp [X86.evalCond, hCf7c, hcf]]
            simp [hrb7c, rb79, rb76, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbx73]
        have hKnuth := bv64_mul_sub_sbb_knuth (aLo := aLo) (aHi := aHi) (bLo := bLo) (bHi := bHi)
          (q2 := q2Bv) (df1 := rb.rflags.df) (df2 := rb.rflags.df) (df3 := rb.rflags.df)
          (df4 := rb.rflags.df) (df5 := rb.rflags.df) (df6 := rb.rflags.df) (df7 := rb.rflags.df)
          (by rw [hq2BvNat]; exact hq2Ble)
        obtain ⟨_, _, hqAdj, hRemFinNat⟩ := hKnuth
        have hq2' : (if (aHi ++ aLo).toNat / 2 / ((bHi ++ bLo).toNat / 2 ^ (bsr64 bHi + 1)) / 2 ^ bsr64 bHi = 0 then 0
            else (aHi ++ aLo).toNat / 2 / ((bHi ++ bLo).toNat / 2 ^ (bsr64 bHi + 1)) / 2 ^ bsr64 bHi - 1) = q2Bv.toNat :=
          hq2BvNat.symm
        have hqBound : (aHi ++ aLo).toNat / (bHi ++ bLo).toNat < 2 ^ 64 := by
          rw [← hqFinEq]; exact hqFinLt
        have hqLoHi : (udiv128 aLo aHi bLo bHi).truncate 64 = BitVec.ofNat 64 ((aHi ++ aLo).toNat / (bHi ++ bLo).toNat) ∧
            ((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64 = 0#64 :=
          bv128_lo_hi_of_toNat (udiv128 aLo aHi bLo bHi)
            (BitVec.ofNat 64 ((aHi ++ aLo).toNat / (bHi ++ bLo).toNat)) 0#64 (by
              simp only [udiv128, BitVec.toNat_udiv, BitVec.toNat_ofNat,
                show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
              exact (Nat.mod_eq_of_lt hqBound).symm)
        have hRax8e : rb8e.readReg64 .rax = qLoFin := by
          rw [hrb8e, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb8b, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [hrb88, readReg64_setRFlags, readReg64_writeReg64_self,
            hPres84 .rax (by decide) (by decide) (by decide), hRax73, hRf84, hCf7c, hDf7c]
          have hqEq : (computeSub .Q64 q2Bv 0xffffffffffffffff#64 cfCmp2 rb.rflags.df).1 =
              BitVec.ofNat 64 ((aHi ++ aLo).toNat / (bHi ++ bLo).toNat) := by
            have hq' := hqFinEq
            rw [hq2'] at hq'
            exact hqAdj.trans (congrArg (BitVec.ofNat 64) hq')
          rw [hqEq]
          exact hqLoHi.1.symm
        have hQHi0 : qHiFin = 0#64 := hqLoHi.2
        have hRcx8e : rb8e.readReg64 .rcx = qHiFin := by
          rw [hrb8e, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb8b, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [hrb88, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hPres84 .rcx (by decide) (by decide) (by decide), hRcx73, hQHi0]
        have hDf88 : rb88.rflags.df = rb.rflags.df := by
          rw [hrb88, rflags_setRFlags']; simp only [computeSub, hRf84, hDf7c]
        have hRdi8e : rb8e.readReg64 .rdi = (computeSub .Q64 subLo.1 (if cfCmp2 then 0#64 else bLo) false rb.rflags.df).1 := by
          rw [hrb8e, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb8b, readReg64_setRFlags, readReg64_writeReg64_self,
            hrb88, readReg64_writeReg64_of_ne,
            hPres84 .rdi (by decide) (by decide) (by decide), hRdi73, hR9_84, computeSub_Q64_val]
        have hRsi8e : rb8e.readReg64 .rsi = (computeSub .Q64 subHi.1 (if cfCmp2 then 0#64 else bHi)
            (computeSub .Q64 subLo.1 (if cfCmp2 then 0#64 else bLo) false rb.rflags.df).2.cf rb.rflags.df).1 := by
          rw [hrb8e, readReg64_setRFlags, readReg64_writeReg64_self]
          simp [rb8b, readReg64_setRFlags, rflags_setRFlags', readReg64_writeReg64_of_ne,
            hrb88, hPres84 .rsi (by decide) (by decide) (by decide), hPres84 .rdi (by decide) (by decide) (by decide),
            hRsi73, hRdi73, hR9_84, hRbx84]; rfl
        have hRem8e : rb8e.readReg64 .rdi = rLoFin ∧ rb8e.readReg64 .rsi = rHiFin := by
          have h := bv128_lo_hi_of_toNat (umod128 aLo aHi bLo bHi) (rb8e.readReg64 .rdi) (rb8e.readReg64 .rsi) (by
            have hModNat : (umod128 aLo aHi bLo bHi).toNat = (aHi ++ aLo).toNat % (bHi ++ bLo).toNat := by
              simp [umod128, BitVec.toNat_umod]
            rw [hModNat, hRdi8e, hRsi8e]
            have hr' := hrFinEq
            rw [hq2'] at hr'
            exact hr'.symm.trans hRemFinNat.symm)
          exact ⟨h.1.symm, h.2.symm⟩
        have hRsp8e : rb8e.readReg64 .rsp = sp0 - 8#64 := by
          rw [hrb8e, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb8b, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [hrb88, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hPres84 .rsp (by decide) (by decide) (by decide), hRsp73]
        have hR8_8e : rb8e.readReg64 .r8 = remPtr := by
          rw [hrb8e, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          simp [rb8b, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [hrb88, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hPres84 .r8 (by decide) (by decide) (by decide), hR8_73]
        have hDf8e : rb8e.rflags.df = rb.rflags.df := by
          rw [hrb8e, rflags_setRFlags']; simp only [computeSub, rb8b, rflags_setRFlags', hDf88]
        -- 0x8e: pop rbx (5b); 0x8f: test r8, r8 (4d 85 c0); 0x92: je 0x9b (74 07)
        have h8e := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x8e#64)
          (bs := [0x5b#8]) (dst := .rbx) (rb := rb8e) (v := rb.readReg64 .rbx)
          (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        dsimp only [List.length] at h8e; rw [hRsp8e] at h8e
        refine step_bind (udivmodti4_noReloc hreal 0x8e 1 [0x5b#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h8e) (by sep_perm) ?_
        -- Recombine `ptsToU64 (sp0 - 8) .full ...` back into `stackBytes sp0 cap` via `bupd_left`
        have hRecomb : X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbx) ∗ X86.stackBytes (sp0 - 8#64) (cap - 8) ⊢
            |==> X86.stackBytes sp0 cap := by
          have h1 : X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbx) ⊢ |==> X86.ptsToUninit (sp0 - 8#64) 8 :=
            ptsToU64_to_uninit (sp0 - 8#64) (rb.readReg64 .rbx)
          refine X86.Entails.trans (X86.sepConj_mono_left _ h1) ?_
          refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
          refine X86.bupd_mono ?_
          have hsp := X86.stackBytes_join_entails (rsp := sp0) (cap := cap) (frame := 8) hCap hCapLe64
          rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hsp
          exact X86.Entails.trans (by sep_perm) hsp
        refine X86.Reaches.bupd_left
          (X86.Entails.trans
            (by sep_perm : _ ⊢ ((X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbx) ∗ X86.stackBytes (sp0 - 8#64) (cap - 8)) ∗ _))
            (X86.Entails.trans (X86.sepConj_mono_left _ hRecomb) (X86.bupd_frame_r _ _))) ?_
        let rb8f := (rb8e.writeReg64 .rsp (sp0 - 8#64 + 8#64)).writeReg64 .rbx (rb.readReg64 .rbx)
        have h8f := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x8f#64) (r1 := .r8) (r2 := .r8)
          (bs := [0x4d#8, 0x85#8, 0xc0#8]) (rb := rb8f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x8f 3 [0x4d#8, 0x85#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h8f) (by sep_perm) fun rb92 hAgree92 => ?_
        have hR8_92 : rb92.readReg64 .r8 = remPtr := by
          rw [← agree_gpr hAgree92 .r8, readReg64_setRFlags]; simp [rb8f, readReg64_writeReg64_of_ne, hR8_8e]
        have hZf92 : rb92.rflags.zf = (remPtr == 0#64) := by
          have hR8f : rb8f.readReg64 .r8 = remPtr := by simp [rb8f, readReg64_writeReg64_of_ne, hR8_8e]
          have := agree_zf hAgree92
          simpa [rflags_setRFlags', computeLogicFlags, opSizeMask, bv64_and_mask64', hR8f, BitVec.and_self] using this.symm
        have hCal92 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
            rb92.readReg64 reg = rb.readReg64 reg := fun reg hreg => by
          rw [← agree_gpr hAgree92 reg, readReg64_setRFlags]
          rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [rb8f, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, sp0]; bv_omega
          · simp [rb8f, readReg64_writeReg64_of_ne, hrb8e, readReg64_setRFlags,
              rb8b, hrb88, hPres84 .rbp (by decide) (by decide) (by decide), hCal73 .rbp (Or.inl rfl)]
          · simp [rb8f, readReg64_writeReg64_self]
          · simp [rb8f, readReg64_writeReg64_of_ne, hrb8e, readReg64_setRFlags,
              rb8b, hrb88, hPres84 .r12 (by decide) (by decide) (by decide), hCal73 .r12 (Or.inr (Or.inl rfl))]
          · simp [rb8f, readReg64_writeReg64_of_ne, hrb8e, readReg64_setRFlags,
              rb8b, hrb88, hPres84 .r13 (by decide) (by decide) (by decide), hCal73 .r13 (Or.inr (Or.inr (Or.inl rfl)))]
          · simp [rb8f, readReg64_writeReg64_of_ne, hrb8e, readReg64_setRFlags,
              rb8b, hrb88, hPres84 .r14 (by decide) (by decide) (by decide), hCal73 .r14 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
          · simp [rb8f, readReg64_writeReg64_of_ne, hrb8e, readReg64_setRFlags,
              rb8b, hrb88, hPres84 .r15 (by decide) (by decide) (by decide), hCal73 .r15 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
        have hRax92 : rb92.readReg64 .rax = qLoFin := by
          rw [← agree_gpr hAgree92 .rax, readReg64_setRFlags]; simp [rb8f, readReg64_writeReg64_of_ne, hRax8e]
        have hRcx92 : rb92.readReg64 .rcx = qHiFin := by
          rw [← agree_gpr hAgree92 .rcx, readReg64_setRFlags]; simp [rb8f, readReg64_writeReg64_of_ne, hRcx8e]
        have hRdi92 : rb92.readReg64 .rdi = rLoFin := by
          rw [← agree_gpr hAgree92 .rdi, readReg64_setRFlags]; simp [rb8f, readReg64_writeReg64_of_ne, hRem8e.1]
        have hRsi92 : rb92.readReg64 .rsi = rHiFin := by
          rw [← agree_gpr hAgree92 .rsi, readReg64_setRFlags]; simp [rb8f, readReg64_writeReg64_of_ne, hRem8e.2]
        have hDf92 : rb92.rflags.df = rb.rflags.df := by
          rw [← agree_df hAgree92, rflags_setRFlags']; simp only [computeLogicFlags, rb8f, rflags_writeReg64', hDf8e]
        have h92 := step_jcc_rel (cfg := runCfg) (pc := base + 0x92#64) (cc := .e) (disp := 0x07#64)
          (bs := [0x74#8, 0x07#8]) (rb := rb92) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        by_cases hRem0 : remPtr = 0#64
        · rw [show X86.evalCond .e rb92.rflags = true by simp [X86.evalCond, hZf92, hRem0]] at h92
          refine step_bind (udivmodti4_noReloc hreal 0x92 2 [0x74#8, 0x07#8] (by decide +kernel) (by decide +kernel))
            (by simpa [bv64_add_ofNat] using h92) (by sep_perm) ?_
          refine X86.Reaches.mono_pre (by
            have hR : RemPost = X86.emp := by simp [RemPost, hRem0]
            simp only [hRem0, ↓reduceIte, hR]; sep_perm) (hTail9b rb92 hCal92 hRax92 hRcx92 hDf92)
        · rw [show X86.evalCond .e rb92.rflags = false by simp [X86.evalCond, hZf92, hRem0]] at h92
          refine step_bind (udivmodti4_noReloc hreal 0x92 2 [0x74#8, 0x07#8] (by decide +kernel) (by decide +kernel))
            (by simpa [bv64_add_ofNat] using h92) (by sep_perm) ?_
          refine X86.Reaches.mono_pre (by simp only [hRem0, ↓reduceIte]; sep_perm)
            (hTail94 rb92 hRem0 hCal92 hRax92 hRcx92 hRdi92 hRsi92 hR8_92 hDf92)
      -- Dispatch `0x4a: shr r11, cl` (`r = 0` vs `r > 0`)
      by_cases hr0 : r = 0
      · have h4a := step_shr_reg64_cl_zero (cfg := runCfg) (pc := base + 0x4a#64) (dst := .r11)
          (bs := [0x49#8, 0xd3#8, 0xeb#8]) (rb := rb4a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          (by rw [hCl4a, hr0])
        refine step_bind (udivmodti4_noReloc hreal 0x4a 3 [0x49#8, 0xd3#8, 0xeb#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h4a) (by sep_perm) ?_
        refine X86.Reaches.mono_pre (by sep_perm)
          (hAfter4d rb4a hPres4a hRsp4a (by rw [hR11_4a]; simp [q1, hr0]) hRbx4a hDf4a)
      · have h4a := step_shr_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x4a#64) (dst := .r11) (c := r)
          (bs := [0x49#8, 0xd3#8, 0xeb#8]) (rb := rb4a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
          hCl4a (by omega) (by omega)
        refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x4a 3 [0x49#8, 0xd3#8, 0xeb#8] (by decide +kernel) (by decide +kernel))
          (by simpa [bv64_add_ofNat] using h4a) (by sep_perm) fun rb4d hAgree4d => ?_
        refine X86.Reaches.mono_pre (by sep_perm)
          (hAfter4d rb4d
            (fun reg h1 h2 h3 h4 h5 h6 h7 => by
              rw [← agree_gpr hAgree4d reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h6.symm]
              exact hPres4a reg h1 h2 h3 h4 h5 h6 h7)
            (by rw [← agree_gpr hAgree4d .rsp, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRsp4a])
            (by rw [← agree_gpr hAgree4d .r11, readReg64_setRFlags, readReg64_writeReg64_self, hR11_4a]
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hq0Lt, Nat.shiftRight_eq_div_pow,
                  Nat.mod_eq_of_lt (show q1 < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hq0Lt)])
            (by rw [← agree_gpr hAgree4d .rbx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRbx4a])
            (by rw [← agree_df hAgree4d, rflags_setRFlags']; exact hDf4a))
    -- Dispatch `0x23..0x33` (`r = 63` vs `r < 63`)
    by_cases hr63 : r = 63
    · have hClZero : (rb23.readReg8 .cl).toNat &&& 63 = 0 := by
        rw [hCl23, ← hAlEq, hClEq]; change (if r = 63 then 0 else r + 1) = 0; simp [hr63]
      have h23 := step_shrd_reg64_reg64_cl_zero (cfg := runCfg) (pc := base + 0x23#64) (dst := .rdx) (src := .rbx)
        (bs := [0x48#8, 0x0f#8, 0xad#8, 0xda#8]) (rb := rb23) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide) hClZero
      refine step_bind (udivmodti4_noReloc hreal 0x23 4 [0x48#8, 0x0f#8, 0xad#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h23) (by sep_perm) ?_
      have h27 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x27#64) (dst := .r11) (src := .rbx)
        (bs := [0x49#8, 0x89#8, 0xdb#8]) (rb := rb23) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0x27 3 [0x49#8, 0x89#8, 0xdb#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h27) (by sep_perm) ?_
      let rb2a := rb23.writeReg64 .r11 (rb23.readReg64 .rbx)
      have h2a := step_shr_reg64_cl_zero (cfg := runCfg) (pc := base + 0x2a#64) (dst := .r11)
        (bs := [0x49#8, 0xd3#8, 0xeb#8]) (rb := rb2a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [readReg8_cl]; dsimp only [rb2a]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hClZero)
      refine step_bind (udivmodti4_noReloc hreal 0x2a 3 [0x49#8, 0xd3#8, 0xeb#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h2a) (by sep_perm) ?_
      have h2d := step_test_reg8_imm (cfg := runCfg) (pc := base + 0x2d#64) (r := .al) (imm := 0x40#64)
        (bs := [0xa8#8, 0x40#8]) (rb := rb2a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      rw [show base + 0x2d#64 + BitVec.ofNat 64 [0xa8#8, 0x40#8].length = base + 0x2f#64 by simp [bv64_add_ofNat]] at h2d
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x2d 2 [0xa8#8, 0x40#8] (by decide +kernel) (by decide +kernel))
        h2d (by sep_perm) fun rb2f hAgree2f => ?_
      have h2f := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x2f#64) (cc := .e) (dst := .r11) (src := .rdx)
        (bs := [0x4c#8, 0x0f#8, 0x44#8, 0xda#8]) (rb := rb2f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      have hEval2f : X86.evalCond .e rb2f.rflags = false := by
        simp only [X86.evalCond, ← agree_zf hAgree2f, rflags_setRFlags']
        have hal2a : rb2a.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
          rw [readReg8_al]; dsimp only [rb2a]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hAl23
        rw [hal2a, ← hAlEq]
        have hdfEq : rb2a.rflags.df = rb19.rflags.df := by
          rw [show rb2a.rflags.df = rb.rflags.df from by simp [rb2a, rflags_writeReg64', hDf23]]
          rw [← hDf1b, hrb1b, rflags_setRFlags']; simp only [computeSub]
        rw [hdfEq, hTestZf]; change decide (r ≠ 63) = false; simp [hr63]
      rw [hEval2f] at h2f
      refine step_bind (udivmodti4_noReloc hreal 0x2f 4 [0x4c#8, 0x0f#8, 0x44#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h2f) (by sep_perm) ?_
      refine X86.Reaches.mono_pre (by sep_perm)
        (hAfter33 rb2f
          (fun reg h1 h2 h3 h4 h5 h6 h7 => by
            rw [← agree_gpr hAgree2f reg, readReg64_setRFlags]
            simp only [rb2a, readReg64_writeReg64_of_ne _ h6.symm]; exact hPres23 reg h1 h2 h3 h4 h5 h7)
          (by rw [← agree_gpr hAgree2f .rsp, readReg64_setRFlags]
              dsimp only [rb2a]; rw [readReg64_writeReg64_of_ne _ (by decide), hRsp23])
          (by rw [← agree_gpr hAgree2f .r10, readReg64_setRFlags]
              dsimp only [rb2a]; rw [readReg64_writeReg64_of_ne _ (by decide), hR10_23])
          (by rw [← agree_gpr hAgree2f .r11, readReg64_setRFlags]
              dsimp only [rb2a]; rw [readReg64_writeReg64_self, hRbx23]; simp [d, hr63])
          (by rw [← agree_gpr hAgree2f .rbx, readReg64_setRFlags]
              dsimp only [rb2a]; rw [readReg64_writeReg64_of_ne _ (by decide), hRbx23])
          (by rw [← agree_df hAgree2f, rflags_setRFlags']
              simp [computeLogicFlags, rb2a, rflags_writeReg64', hDf23]))
    · have hClVal : (rb23.readReg8 .cl).toNat &&& 63 = r + 1 := by
        rw [hCl23, ← hAlEq, hClEq]; change (if r = 63 then 0 else r + 1) = r + 1; simp [hr63]
      have h23 := step_shrd_reg64_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x23#64) (dst := .rdx) (src := .rbx)
        (bs := [0x48#8, 0x0f#8, 0xad#8, 0xda#8]) (rb := rb23) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [hClVal]; omega)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x23 4 [0x48#8, 0x0f#8, 0xad#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h23) (by sep_perm) fun rb27 hAgree27 => ?_
      have h27 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x27#64) (dst := .r11) (src := .rbx)
        (bs := [0x49#8, 0x89#8, 0xdb#8]) (rb := rb27) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      refine step_bind (udivmodti4_noReloc hreal 0x27 3 [0x49#8, 0x89#8, 0xdb#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h27) (by sep_perm) ?_
      let rb2a := rb27.writeReg64 .r11 (rb27.readReg64 .rbx)
      have hCl2a : (rb2a.readReg8 .cl).toNat &&& 63 = r + 1 := by
        rw [readReg8_cl]; dsimp only [rb2a]
        rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree27 .rcx,
          readReg64_writeReg64_of_ne _ (by decide)]; exact hClVal
      have h2a := step_shr_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x2a#64) (dst := .r11) (c := r + 1)
        (bs := [0x49#8, 0xd3#8, 0xeb#8]) (rb := rb2a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
        hCl2a (by omega) (by omega)
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x2a 3 [0x49#8, 0xd3#8, 0xeb#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h2a) (by sep_perm) fun rb2d hAgree2d => ?_
      have h2d := step_test_reg8_imm (cfg := runCfg) (pc := base + 0x2d#64) (r := .al) (imm := 0x40#64)
        (bs := [0xa8#8, 0x40#8]) (rb := rb2d) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      rw [show base + 0x2d#64 + BitVec.ofNat 64 [0xa8#8, 0x40#8].length = base + 0x2f#64 by simp [bv64_add_ofNat]] at h2d
      refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x2d 2 [0xa8#8, 0x40#8] (by decide +kernel) (by decide +kernel))
        h2d (by sep_perm) fun rb2f hAgree2f => ?_
      have h2f := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x2f#64) (cc := .e) (dst := .r11) (src := .rdx)
        (bs := [0x4c#8, 0x0f#8, 0x44#8, 0xda#8]) (rb := rb2f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      have hEval2f : X86.evalCond .e rb2f.rflags = true := by
        simp only [X86.evalCond, ← agree_zf hAgree2f, rflags_setRFlags']
        have hal2d : rb2d.readReg8 .al = BitVec.ofNat 8 (r + 1) := by
          rw [readReg8_al, ← agree_gpr hAgree2d .rax, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
          dsimp only [rb2a]
          rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree27 .rax,
            readReg64_writeReg64_of_ne _ (by decide)]; exact hAl23
        rw [hal2d, ← hAlEq]
        have hdfEq : rb2d.rflags.df = rb19.rflags.df := by
          rw [← agree_df hAgree2d, rflags_setRFlags']; dsimp only []
          simp only [rb2a, rflags_writeReg64']
          rw [← agree_df hAgree27, rflags_writeReg64', hDf23, ← hDf1b, hrb1b, rflags_setRFlags']; simp only [computeSub]
        rw [hdfEq, hTestZf]; change decide (r ≠ 63) = true; simp [hr63]
      rw [hEval2f] at h2f
      refine step_bind (udivmodti4_noReloc hreal 0x2f 4 [0x4c#8, 0x0f#8, 0x44#8, 0xda#8] (by decide +kernel) (by decide +kernel))
        (by simpa [bv64_add_ofNat] using h2f) (by sep_perm) ?_
      refine X86.Reaches.mono_pre (by sep_perm)
        (hAfter33 (rb2f.writeReg64 .r11 (rb2f.readReg64 .rdx))
          (fun reg h1 h2 h3 h4 h5 h6 h7 => by
            rw [readReg64_writeReg64_of_ne _ h6.symm, ← agree_gpr hAgree2f reg, readReg64_setRFlags,
              ← agree_gpr hAgree2d reg, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h6.symm]
            simp only [rb2a, readReg64_writeReg64_of_ne _ h6.symm]
            rw [← agree_gpr hAgree27 reg, readReg64_writeReg64_of_ne _ h2.symm]
            exact hPres23 reg h1 h2 h3 h4 h5 h7)
          (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree2f .rsp, readReg64_setRFlags,
                ← agree_gpr hAgree2d .rsp, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb2a, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree27 .rsp, readReg64_writeReg64_of_ne _ (by decide), hRsp23])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree2f .r10, readReg64_setRFlags,
                ← agree_gpr hAgree2d .r10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb2a, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree27 .r10, readReg64_writeReg64_of_ne _ (by decide), hR10_23])
          (by rw [readReg64_writeReg64_self, ← agree_gpr hAgree2f .rdx, readReg64_setRFlags,
                ← agree_gpr hAgree2d .rdx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb2a, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree27 .rdx, readReg64_writeReg64_self, hClVal, hRdx23, hRbx23]
              simp [d, hr63, bv64_and_mask64', BitVec.or_comm])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree2f .rbx, readReg64_setRFlags,
                ← agree_gpr hAgree2d .rbx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb2a, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree27 .rbx, readReg64_writeReg64_of_ne _ (by decide), hRbx23])
          (by rw [rflags_writeReg64', ← agree_df hAgree2f, rflags_setRFlags']; simp only [computeLogicFlags]
              rw [← agree_df hAgree2d, rflags_setRFlags']; dsimp only []
              simp only [rb2a, rflags_writeReg64']
              rw [← agree_df hAgree27, rflags_writeReg64', hDf23]))

end VerifiedLibraries.RustStdX86
