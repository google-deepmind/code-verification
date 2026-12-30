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
public import VerifiedLibraries.RustStdX86.Proofs.BuiltinsUmod

import ProofLib.Core.BV.Solve
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

/-!
# Verified `__udivmodti4` (`VerifiedLibraries.RustStdX86.Proofs.BuiltinsDivMod`)

Placement-generic `FnSpecAt` proof for `__udivmodti4(aLo, aHi, bLo, bHi, remPtr)`
(`udivmodti4Atom`, 229 bytes), reusing the Knuth 2-by-1 arithmetic and symbolic step rules from
`VerifiedLibraries.RustStdX86.Proofs.BuiltinsDiv`. (`__umodti3` lives in `BuiltinsUmod`.)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.ABI ProofLib.X86.V4
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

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

private theorem udivmodti4_tail9b {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb rb9b : X86Regs} {retAddr : BitVec 64} {cap : Nat} {DropT : X86.SepProp}
    {aLo aHi bLo bHi remPtr : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice udivmodti4Atom pl slice = true)
    (hCal9b : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb9b.readReg64 reg = rb.readReg64 reg)
    (hRax9b : rb9b.readReg64 .rax = (udiv128 aLo aHi bLo bHi).truncate 64)
    (hRcx9b : rb9b.readReg64 .rcx = ((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64)
    (hDf9b : rb9b.rflags.df = rb.rflags.df) :
    let base := pl.atomAddr udivmodti4Atom.id
    let sp0 := rb.readReg64 .rsp
    let qLoFin := (udiv128 aLo aHi bLo bHi).truncate 64
    let qHiFin := ((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64
    let rLoFin := (umod128 aLo aHi bLo bHi).truncate 64
    let rHiFin := ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64
    let RemPost : X86.SepProp :=
      if remPtr = 0#64 then X86.emp
      else X86.ptsToU64 remPtr .full rLoFin ∗ X86.ptsToU64 (remPtr + 8#64) .full rHiFin
    X86.Reaches runCfg (base + 0x9b#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb9b ∗ X86.retSlot sp0 retAddr ∗
       X86.stackBytes sp0 cap ∗ RemPost ∗ DropT)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
  intro base sp0 qLoFin qHiFin rLoFin rHiFin RemPost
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

private theorem udivmodti4_tail94 {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb rb94 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {DropT : X86.SepProp}
    {aLo aHi bLo bHi remPtr : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice udivmodti4Atom pl slice = true)
    (hRemNe : remPtr ≠ 0#64)
    (hCal94 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb94.readReg64 reg = rb.readReg64 reg)
    (hRax94 : rb94.readReg64 .rax = (udiv128 aLo aHi bLo bHi).truncate 64)
    (hRcx94 : rb94.readReg64 .rcx = ((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64)
    (hRdi94 : rb94.readReg64 .rdi = (umod128 aLo aHi bLo bHi).truncate 64)
    (hRsi94 : rb94.readReg64 .rsi = ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64)
    (hR8_94 : rb94.readReg64 .r8 = remPtr)
    (hDf94 : rb94.rflags.df = rb.rflags.df) :
    let base := pl.atomAddr udivmodti4Atom.id
    let sp0 := rb.readReg64 .rsp
    let qLoFin := (udiv128 aLo aHi bLo bHi).truncate 64
    let qHiFin := ((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64
    let rLoFin := (umod128 aLo aHi bLo bHi).truncate 64
    let rHiFin := ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64
    let RemPost : X86.SepProp :=
      if remPtr = 0#64 then X86.emp
      else X86.ptsToU64 remPtr .full rLoFin ∗ X86.ptsToU64 (remPtr + 8#64) .full rHiFin
    X86.Reaches runCfg (base + 0x94#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb94 ∗ X86.retSlot sp0 retAddr ∗
       X86.stackBytes sp0 cap ∗ X86.ptsToUninit remPtr 16 ∗ DropT)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
  intro base sp0 qLoFin qHiFin rLoFin rHiFin RemPost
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
  refine X86.Reaches.mono_pre (by simp only [hRemNe, ↓reduceIte]; sep_perm)
    (udivmodti4_tail9b (rb9b := rb94) hNoExt hreal hCal94 hRax94 hRcx94 hDf94)

private theorem udivmodti4_after4d {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb rb06 rb4d : X86Regs} {retAddr : BitVec 64} {cap : Nat} {Drop3 : X86.SepProp}
    {aLo aHi bLo bHi remPtr : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice udivmodti4Atom pl slice = true)
    (hCap : 8 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64)
    (hbHi0 : bHi ≠ 0#64)
    (hRdi06 : rb06.readReg64 .rdi = aLo) (hRsi06 : rb06.readReg64 .rsi = aHi)
    (hR9_06 : rb06.readReg64 .r9 = bLo) (hR8_06 : rb06.readReg64 .r8 = remPtr)
    (hCallee06 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb06.readReg64 reg = rb.readReg64 reg)
    (hPres4d : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rbx → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp →
      rb4d.readReg64 reg = rb06.readReg64 reg)
    (hRsp4d : rb4d.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hR11_4d : rb4d.readReg64 .r11 =
      BitVec.ofNat 64 ((((aHi ++ aLo).toNat / 2) / ((bHi ++ bLo).toNat / 2 ^ (bsr64 bHi + 1))) / 2 ^ bsr64 bHi))
    (hRbx4d : rb4d.readReg64 .rbx = bHi)
    (hDf4d : rb4d.rflags.df = rb.rflags.df) :
    let base := pl.atomAddr udivmodti4Atom.id
    let sp0 := rb.readReg64 .rsp
    let qLoFin := (udiv128 aLo aHi bLo bHi).truncate 64
    let qHiFin := ((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64
    let rLoFin := (umod128 aLo aHi bLo bHi).truncate 64
    let rHiFin := ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64
    let RemPost : X86.SepProp :=
      if remPtr = 0#64 then X86.emp
      else X86.ptsToU64 remPtr .full rLoFin ∗ X86.ptsToU64 (remPtr + 8#64) .full rHiFin
    X86.Reaches runCfg (base + 0x4d#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb4d ∗ X86.retSlot sp0 retAddr ∗
       X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbx) ∗ X86.stackBytes (sp0 - 8#64) (cap - 8) ∗
       (if remPtr = 0#64 then X86.emp else X86.ptsToUninit remPtr 16) ∗ Drop3)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
  intro base sp0 qLoFin qHiFin rLoFin rHiFin RemPost
  let r := bsr64 bHi
  let q0 := ((aHi ++ aLo).toNat / 2) / ((bHi ++ bLo).toNat / 2 ^ (r + 1))
  let q1 := q0 / 2 ^ r
  let q2 := if q1 = 0 then 0 else q1 - 1
  obtain ⟨hq0Lt, hq2Lt, hq2Ble, _, hqFinEq, hrFinEq, hqFinLt⟩ := knuth_div128_correct (aLo := aLo) (aHi := aHi) (bLo := bLo) hbHi0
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
    rw [hrb55, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; simp [rb51, readReg64_setRFlags, hRsp4d, sp0]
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
    refine X86.Reaches.mono_pre (by simp only [hRem0, ↓reduceIte]; sep_perm)
      (udivmodti4_tail9b (rb9b := rb92) hNoExt hreal hCal92 hRax92 hRcx92 hDf92)
  · rw [show X86.evalCond .e rb92.rflags = false by simp [X86.evalCond, hZf92, hRem0]] at h92
    refine step_bind (udivmodti4_noReloc hreal 0x92 2 [0x74#8, 0x07#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h92) (by sep_perm) ?_
    refine X86.Reaches.mono_pre (by simp only [hRem0, ↓reduceIte]; sep_perm)
      (udivmodti4_tail94 (rb94 := rb92) hNoExt hreal hRem0 hCal92 hRax92 hRcx92 hRdi92 hRsi92 hR8_92 hDf92)

private theorem udivmodti4_after33 {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb rb06 rb33 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {Drop2 : X86.SepProp}
    {aLo aHi bLo bHi remPtr : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice udivmodti4Atom pl slice = true)
    (hCap : 8 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64)
    (hbHi0 : bHi ≠ 0#64)
    (hRdi06 : rb06.readReg64 .rdi = aLo) (hRsi06 : rb06.readReg64 .rsi = aHi)
    (hR9_06 : rb06.readReg64 .r9 = bLo) (hR8_06 : rb06.readReg64 .r8 = remPtr)
    (hCallee06 : ∀ reg : Reg64, reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
      rb06.readReg64 reg = rb.readReg64 reg)
    (hPres33 : ∀ reg : Reg64, reg ≠ .rax → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .rbx → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp →
      rb33.readReg64 reg = rb06.readReg64 reg)
    (hRsp33 : rb33.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hR10_33 : rb33.readReg64 .r10 = BitVec.ofNat 64 (bsr64 bHi))
    (hR11_33 : rb33.readReg64 .r11 =
      if bsr64 bHi = 63 then bHi else (bHi <<< (64 - (bsr64 bHi + 1))) ||| (bLo >>> (bsr64 bHi + 1)))
    (hRbx33 : rb33.readReg64 .rbx = bHi)
    (hDf33 : rb33.rflags.df = rb.rflags.df) :
    let base := pl.atomAddr udivmodti4Atom.id
    let sp0 := rb.readReg64 .rsp
    let qLoFin := (udiv128 aLo aHi bLo bHi).truncate 64
    let qHiFin := ((udiv128 aLo aHi bLo bHi) >>> 64).truncate 64
    let rLoFin := (umod128 aLo aHi bLo bHi).truncate 64
    let rHiFin := ((umod128 aLo aHi bLo bHi) >>> 64).truncate 64
    let RemPost : X86.SepProp :=
      if remPtr = 0#64 then X86.emp
      else X86.ptsToU64 remPtr .full rLoFin ∗ X86.ptsToU64 (remPtr + 8#64) .full rHiFin
    X86.Reaches runCfg (base + 0x33#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb33 ∗ X86.retSlot sp0 retAddr ∗
       X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbx) ∗ X86.stackBytes (sp0 - 8#64) (cap - 8) ∗
       (if remPtr = 0#64 then X86.emp else X86.ptsToUninit remPtr 16) ∗ Drop2)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLoFin, .int .w64 qHiFin]⌝ ∗ RemPost) := by
  intro base sp0 qLoFin qHiFin rLoFin rHiFin RemPost
  obtain ⟨_, hrLt, _, _⟩ := highestSetBitAux_eq_some_bsr64 hbHi0
  let r := bsr64 bHi
  let d : BitVec 64 := if r = 63 then bHi else (bHi <<< (64 - (r + 1))) ||| (bLo >>> (r + 1))
  obtain ⟨hdEq, hdGe, _⟩ := bv64_shrd_bHi_eq_div (bLo := bLo) hbHi0
  have hdEq' : d.toNat = (bHi ++ bLo).toNat / 2 ^ (r + 1) := by
    simpa [d, r, bv64_and_mask64', BitVec.or_comm] using hdEq
  have hdGe' : 2 ^ 63 ≤ d.toNat := by
    simpa [d, r, bv64_and_mask64', BitVec.or_comm] using hdGe
  obtain ⟨hq0Lt, _, _, _, _, _, _⟩ := knuth_div128_correct (aLo := aLo) (aHi := aHi) (bLo := bLo) hbHi0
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
    simp [rb36, readReg64_writeReg64_of_ne, hRsp33, sp0]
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
    simp [rb36, readReg64_writeReg64_of_ne, hR10_33, r]
  have hR11_41 : rb41.readReg64 .r11 = d := by
    rw [← agree_gpr hAgree41 .r11, readReg64_writeReg64_of_ne _ (by decide)]
    dsimp only [rb3e]; rw [readReg64_writeReg64_of_ne _ (by decide),
      ← agree_gpr hAgree3b .r11, readReg64_writeReg64_of_ne _ (by decide)]
    simp [rb36, readReg64_writeReg64_of_ne, hR11_33, d, r]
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
  -- Dispatch `0x4a: shr r11, cl` (`r = 0` vs `r > 0`)
  by_cases hr0 : r = 0
  · have h4a := step_shr_reg64_cl_zero (cfg := runCfg) (pc := base + 0x4a#64) (dst := .r11)
      (bs := [0x49#8, 0xd3#8, 0xeb#8]) (rb := rb4a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      (by rw [hCl4a, hr0])
    refine step_bind (udivmodti4_noReloc hreal 0x4a 3 [0x49#8, 0xd3#8, 0xeb#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h4a) (by sep_perm) ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (udivmodti4_after4d (rb4d := rb4a) hNoExt hreal hCap hCapLe64 hbHi0 hRdi06 hRsi06 hR9_06 hR8_06 hCallee06 hPres4a hRsp4a (by rw [hR11_4a]; dsimp only [q0]; simp only [r] at hr0 ⊢; rw [hr0]; simp) hRbx4a hDf4a)
  · have h4a := step_shr_reg64_cl_nonzero (cfg := runCfg) (pc := base + 0x4a#64) (dst := .r11) (c := r)
      (bs := [0x49#8, 0xd3#8, 0xeb#8]) (rb := rb4a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      hCl4a (by omega) (by omega)
    refine step_bind_exists_pure (udivmodti4_noReloc hreal 0x4a 3 [0x49#8, 0xd3#8, 0xeb#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h4a) (by sep_perm) fun rb4d hAgree4d => ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (udivmodti4_after4d (rb4d := rb4d) hNoExt hreal hCap hCapLe64 hbHi0 hRdi06 hRsi06 hR9_06 hR8_06 hCallee06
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
        refine X86.Reaches.mono_pre (by
          simp only [hRem0, ↓reduceIte, show pl.atomAddr udivmodti4Atom.id = base from rfl]; sep_perm)
          (udivmodti4_tail9b (DropT := X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
            X86.codeAt base slice ∗ X86.codeAt base slice ∗ DropJ) (rb9b := rbE1) hNoExt hreal hCalE1 hRaxE1 hRcxE1 hDfE1)
      · rw [show X86.evalCond .ne rbE1.rflags = true by simp [X86.evalCond, hZfE1, hRem0]] at he1
        dsimp only [List.length] at he1
        rw [show (if true = true then base + 0xe1#64 + BitVec.ofNat 64 2 + 0xffffffffffffffb1#64 else base + 0xe1#64 + BitVec.ofNat 64 2) = base + 0x94#64 from by simp only [↓reduceIte]; bv_omega] at he1
        refine step_bind (udivmodti4_noReloc hreal 0xe1 2 [0x75#8, 0xb1#8] (by decide +kernel) (by decide +kernel))
          he1 (by sep_perm) ?_
        refine X86.Reaches.mono_pre (by
          simp only [hRem0, ↓reduceIte, show pl.atomAddr udivmodti4Atom.id = base from rfl]; sep_perm)
          (udivmodti4_tail94 (DropT := X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
            X86.codeAt base slice ∗ DropJ) (rb94 := rbE1) hNoExt hreal hRem0 hCalE1 hRaxE1 hRcxE1 hRdiE1 hRsiE1 hR8E1 hDfE1)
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
    obtain ⟨hq0Lt, hq2Lt, hq2Ble, _, hqFinEq, hrFinEq, hqFinLt⟩ := knuth_div128_correct (aLo := aLo) (aHi := aHi) (bLo := bLo) hbHi0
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
        (udivmodti4_after33 (rb33 := rb2f) hNoExt hreal hCap hCapLe64 hbHi0 hRdi06 hRsi06 hR9_06 hR8_06 hCallee06
          (fun reg h1 h2 h3 h4 h5 h6 h7 => by
            rw [← agree_gpr hAgree2f reg, readReg64_setRFlags]
            simp only [rb2a, readReg64_writeReg64_of_ne _ h6.symm]; exact hPres23 reg h1 h2 h3 h4 h5 h7)
          (by rw [← agree_gpr hAgree2f .rsp, readReg64_setRFlags]
              dsimp only [rb2a]; rw [readReg64_writeReg64_of_ne _ (by decide), hRsp23])
          (by rw [← agree_gpr hAgree2f .r10, readReg64_setRFlags]
              dsimp only [rb2a]; rw [readReg64_writeReg64_of_ne _ (by decide), hR10_23])
          (by rw [← agree_gpr hAgree2f .r11, readReg64_setRFlags]
              dsimp only [rb2a]; rw [readReg64_writeReg64_self, hRbx23]; simp [r, hr63])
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
        (udivmodti4_after33 (rb33 := rb2f.writeReg64 .r11 (rb2f.readReg64 .rdx)) hNoExt hreal hCap hCapLe64 hbHi0 hRdi06 hRsi06 hR9_06 hR8_06 hCallee06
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
              simp [r, hr63, bv64_and_mask64', BitVec.or_comm])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), ← agree_gpr hAgree2f .rbx, readReg64_setRFlags,
                ← agree_gpr hAgree2d .rbx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]
              simp [rb2a, readReg64_writeReg64_of_ne]
              rw [← agree_gpr hAgree27 .rbx, readReg64_writeReg64_of_ne _ (by decide), hRbx23])
          (by rw [rflags_writeReg64', ← agree_df hAgree2f, rflags_setRFlags']; simp only [computeLogicFlags]
              rw [← agree_df hAgree2d, rflags_setRFlags']; dsimp only []
              simp only [rb2a, rflags_writeReg64']
              rw [← agree_df hAgree27, rflags_writeReg64', hDf23]))

end VerifiedLibraries.RustStdX86
