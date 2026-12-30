/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Core
public import ProofLib.X86.Logic.Hoare
public import ProofLib.X86.Logic.StackFrame
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.SymExec.StepShapes
public import ProofLib.X86.Lowering.Placement
public import VerifiedLibraries.MallocngX86.Proofs.Spec

import ProofLib.X86.Sep.Tactics

/-!
# Placement-Generic x86-64 Stepping Helpers for `__malloc_alloc_meta` (`AllocMetaSteps`)

Provides compact, placement-generic `X86.Reaches` stepping rules and `PC32`/`PLT32` code-slice
extractors tailored to `malloc_alloc_metaAtom` (which contains inline `SYS_brk` syscalls and
therefore cannot be lowered through `ProofLib.X86.Lowering.Cert`):
1. Uniform `codeAt` extractors (`allocMeta_code_noReloc`, `allocMeta_code_reloc`);
2. Generic addressing-mode-polymorphic memory load/store/ALU-mem rules (`step_mov_load64`,
   `step_mov_load32`, `step_mov_store64_*`, `step_mov_store32_*`, `step_cmp_mem64_*`,
   `step_alu_mem64_imm`);
3. Generic pure ALU/branch/setcc rules (`step_mov_r64_*`, `step_mov_r32_imm`, `step_xor_r32_self`,
   `step_lea_r64`, `step_alu_r64_imm`, `step_alu_r64_r64`, `step_neg_r64`, `step_and_r32_imm`,
   `step_shl_r64_imm`, `step_imul3_r64`, `step_test_*`, `step_cmp_*`, `step_sete_al`,
   `step_jmp_rel`, `step_jcc_rel`);
4. SysV AMD64 direct-call helper (`step_call_sysv6`) composing `X86.step_call_rel` with `FnSpecAt`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MallocngX86.AllocMetaSteps

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

/-! ## 1. BitVec, Addressing, & Register Helpers -/

theorem bv64_and_mask64 (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes

private theorem getLsbD_mask32 {i : Nat} (hi : i < 32) : (0xffffffff#64).getLsbD i = true := by
  rw [BitVec.getLsbD, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem getLsbD_mask8 {i : Nat} (hi : i < 8) : (0xff#64).getLsbD i = true := by
  rw [BitVec.getLsbD, show (0xff#64).toNat = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem getLsbD_of_ge {w : Nat} (v : BitVec w) {i : Nat} (hge : w ≤ i) :
    v.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hge))

theorem bv64_and_mask32_truncate (x : BitVec 64) :
    (x &&& 0xffffffff#64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_and, getLsbD_mask32 hi, Bool.and_true]

theorem bv32_truncate_zeroExtend (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

theorem bv64_zeroExtend32_and_mask32 (v : BitVec 32) :
    v.zeroExtend 64 &&& 0xffffffff#64 = v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  by_cases h32 : i < 32
  · rw [getLsbD_mask32 h32, Bool.and_true]
  · rw [getLsbD_of_ge v (by omega), Bool.false_and]

theorem bv64_zeroExtend8_and_mask8 (v : BitVec 8) :
    v.zeroExtend 64 &&& 0xff#64 = v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  by_cases h8 : i < 8
  · rw [getLsbD_mask8 h8, Bool.and_true]
  · rw [getLsbD_of_ge v (by omega), Bool.false_and]

theorem bv32_and_mask32_eq (a : BitVec 32) (b : BitVec 64) :
    (a.zeroExtend 64 &&& (b &&& 0xffffffff#64)) &&& 0xffffffff#64 =
      (a &&& b.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [getLsbD_mask32 h32, h32]
  · simp [getLsbD_of_ge a (Nat.le_of_not_lt h32)]

theorem bv32_append_eq_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  unfold X86.Obj.word32OfBytesLE
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

theorem readReg64_writeReg64_self (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by
  cases r <;> rfl

theorem readReg64_writeReg64_of_ne (rb : X86Regs) {r1 r2 : Reg64} (hne : r1 ≠ r2) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = rb.readReg64 r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

/-- Pure register-bundle counterpart of `X86.evalAddr` (for segment-less `ma.seg = .none`). -/
@[expose] def evalAddrRegs (pc : BitVec 64) (insnLen : Nat) (rb : X86Regs) (ma : MemAddr) :
    BitVec 64 :=
  let raw :=
    if ma.ripRel then
      pc + BitVec.ofNat 64 insnLen + ma.disp
    else
      let b := match ma.base with | some r => rb.readReg64 r | none => 0#64
      let i := match ma.index with | some (r, sc) => rb.readReg64 r <<< sc.shift | none => 0#64
      b + i + ma.disp
  if ma.addr32 then (raw.truncate 32).zeroExtend 64 else raw

theorem evalAddr_eq_evalAddrRegs {s : X86.State} {pc : BitVec 64} {insnLen : Nat} {rb : X86Regs}
    (hrip : s.rip = pc) (hrb : X86Regs.ofState s = rb) (ma : MemAddr) (hseg : ma.seg = .none) :
    X86.evalAddr s ma insnLen = evalAddrRegs pc insnLen rb ma := by
  subst hrip; subst hrb
  dsimp only [X86.evalAddr, X86.evalEffectiveOffset, evalAddrRegs]
  rw [hseg]
  cases ma.ripRel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases ma.base <;> cases ma.index <;> cases ma.addr32 <;> rfl
  · cases ma.addr32 <;> rfl

theorem read64_of_leBytes {s : X86.State} {addr v : BitVec 64}
    (hb : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      s.mem.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    s.mem.read64 addr = v := by
  have h0 := hb 0 (by simp [AsmCore.leBytes64]); have h1 := hb 1 (by simp [AsmCore.leBytes64])
  have h2 := hb 2 (by simp [AsmCore.leBytes64]); have h3 := hb 3 (by simp [AsmCore.leBytes64])
  have h4 := hb 4 (by simp [AsmCore.leBytes64]); have h5 := hb 5 (by simp [AsmCore.leBytes64])
  have h6 := hb 6 (by simp [AsmCore.leBytes64]); have h7 := hb 7 (by simp [AsmCore.leBytes64])
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h0 : i < 8
  · simp [h0, Nat.zero_add]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 16 + (i - 8 - 8) = i by omega]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · simp [h0, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, h4, show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, h5, 
                show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, h6, 
                  show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · have h7 : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                simp [h0, h1, h2, h3, h4, h5, h6, h7, 
                  show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

theorem read32_of_leBytes {s : X86.State} {addr : BitVec 64} {v : BitVec 32}
    (hb : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      s.mem.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    s.mem.read32 addr = v := by
  have h0 := hb 0 (by simp [AsmCore.leBytes32]); have h1 := hb 1 (by simp [AsmCore.leBytes32])
  have h2 := hb 2 (by simp [AsmCore.leBytes32]); have h3 := hb 3 (by simp [AsmCore.leBytes32])
  unfold AsmCore.Mem.read32
  rw [h0, h1, h2, h3]
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h0 : i < 8
  · simp [h0, Nat.zero_add]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 16 + (i - 8 - 8) = i by omega]
      · have h3 : i - 8 - 8 - 8 < 8 := by omega
        simp [h0, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega]

theorem elim_agreeExcept_zero {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbFinal⌝ ∗
      X86.regsOwn rbFinal) ∗ Q) ⊢ (P ∗ X86.regsOwn rb ∗ Q) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun _ =>
    X86.pure_sepConj_elim_left fun hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl))

theorem agreeExcept_af_preserves {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.regs = rb.regs ∧ rb'.xmms = rb.xmms ∧ rb'.mxcsr = rb.mxcsr ∧
    rb'.rflags.df = rb.rflags.df ∧ rb'.rflags.zf = rb.rflags.zf ∧
    rb'.rflags.sf = rb.rflags.sf ∧ rb'.rflags.cf = rb.rflags.cf ∧
    rb'.rflags.of = rb.rflags.of := by
  rcases h with ⟨hregs, hxmms, ⟨hcf, _, _, hzf, hsf, hof, hdf⟩, hmx, _⟩
  refine ⟨?_, hxmms, hmx, hdf.symm, (hzf rfl).symm, (hsf rfl).symm, (hcf rfl).symm, (hof rfl).symm⟩
  apply RegFile.ext
  all_goals first
    | exact (hregs .rax rfl).symm | exact (hregs .rcx rfl).symm | exact (hregs .rdx rfl).symm
    | exact (hregs .rbx rfl).symm | exact (hregs .rsp rfl).symm | exact (hregs .rbp rfl).symm
    | exact (hregs .rsi rfl).symm | exact (hregs .rdi rfl).symm | exact (hregs .r8 rfl).symm
    | exact (hregs .r9 rfl).symm | exact (hregs .r10 rfl).symm | exact (hregs .r11 rfl).symm
    | exact (hregs .r12 rfl).symm | exact (hregs .r13 rfl).symm | exact (hregs .r14 rfl).symm
    | exact (hregs .r15 rfl).symm

/-! ## 2. Uniform `CodeAtomLoaded` & `PC32`/`PLT32` Relocation Extractors -/

theorem reaches_of_codeAtomLoaded {cfg : RunCfg} {pc : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ slice : List (BitVec 8), codeAtomRealizesSlice atom pl slice = true →
      X86.Reaches cfg pc (X86.codeAt (pl.atomAddr atom.id) slice ∗ R) post) :
    X86.Reaches cfg pc (CodeAtomLoaded atom pl ∗ R) post := by
  have hsub : CodeAtomLoaded atom pl ⊢
      (∃ₛ slice, ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) ((slice.drop 0).take atom.bytes.length)) :=
    codeAtomLoaded_subslice (off := 0) (len := atom.bytes.length) (Nat.le_of_eq (Nat.zero_add _))
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hsub) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun slice => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) ((slice.drop 0).take atom.bytes.length) ∗ R))) ?_
  refine X86.reaches_pure_elim fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have htake : (slice.drop 0).take atom.bytes.length = slice := by
    rw [List.drop_zero, ← hb.1, List.take_length]
  have haddr : pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id := BitVec.add_zero _
  rw [htake, haddr]
  exact h slice hreal

theorem step_with_code {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R : X86.SepProp}
    [X86.SepPersistent C] (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)) :
    X86.Reaches cfg pc (C ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ C ∗ Q) := by
  have hdup : C ⊢ (C ∗ P) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C)) (X86.sepConj_mono_right _ hcode)
  refine X86.Reaches.conseq (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (fun _ => by sep_perm) (X86.Reaches.frame C hstep)

theorem step_bind {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R F Pre : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C] (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (C ∗ R ∗ F)) (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc Pre post :=
  X86.Reaches.bind_at (X86.Reaches.conseq (X86.Entails.trans hpre (by sep_perm))
    (fun _ => by sep_perm) (X86.Reaches.frame F (step_with_code hcode hstep))) hcont

/-- Extract any non-relocated instruction slice `[off .. off + len)` from `slice`. -/
theorem extract_noReloc_code {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off len : Nat} {bs : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hbound : off + len ≤ atom.bytes.length)
    (hnoRel : sliceHasNoReloc atom.relocs off len = true)
    (hbs : (atom.bytes.drop off).take len = bs) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢ X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) bs := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have hSlen : off + len ≤ slice.length := by rw [hb.1]; exact hbound
  have hS264 : slice.length ≤ 2 ^ 64 := by rw [hb.1]; have := hb.2.2; omega
  have heq : (slice.drop off).take len = bs :=
    (codeAtomRealizesSlice_slice_eq_of_bool hreal hnoRel).trans hbs
  rw [← heq]
  exact ProofLib.X86.Lowering.codeAt_subslice hSlen hS264

/-- Extract any `PC32` / `PLT32` relocated instruction `[off .. off + len)` split into
    `pfx` (pre-reloc bytes) ++ `[b0, b1, b2, b3]` (4-byte reloc at `relocOff`) ++ `sfx` (trailing
    immediate bytes), together with the exact RIP-relative target equation. -/
theorem extract_pc32_plt32_insn {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off relocOff len : Nat} {r : RelocSite} {pfx sfx : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hrel : r ∈ atom.relocs) (hroff : r.offset = relocOff)
    (hkind : r.kind = .pc32 ∨ r.kind = .plt32)
    (hnotTls : notTlsPaired atom.relocs r)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hlo : off ≤ relocOff) (hhi : relocOff + 4 ≤ off + len)
    (hbound : off + len ≤ atom.bytes.length)
    (hnoPfx : sliceHasNoReloc atom.relocs off (relocOff - off) = true)
    (hnoSfx : sliceHasNoReloc atom.relocs (relocOff + 4) (off + len - (relocOff + 4)) = true)
    (hpfx : (atom.bytes.drop off).take (relocOff - off) = pfx)
    (hsfx : (atom.bytes.drop (relocOff + 4)).take (off + len - (relocOff + 4)) = sfx) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr atom.id) slice ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pfx ++ [b0, b1, b2, b3] ++ sfx)) ∧
      (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len)) +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.targetBase r.target + BitVec.ofInt 64 (r.addend + (((off + len : Nat) : Int) - (relocOff : Int))) := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have hSlen : off + len ≤ slice.length := by rw [hb.1]; exact hbound
  have hRelAll := codeAtomRealizesSlice_pc32_plt32 hreal hrel hkind hnotTls
  have hDispEq : X86.Obj.word32OfBytesLE slice relocOff =
      X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 relocOff)
        (pl.targetBase r.target) r.addend := by
    have h1 := hRelAll.2.2.1
    rw [hroff] at h1
    simpa [LinkPlacement.codeTargetBase, hdef] using h1
  have hRelLen : relocOff + 4 ≤ slice.length := by rw [← hroff]; exact hRelAll.1
  let b0 := slice.getD relocOff 0#8
  let b1 := slice.getD (relocOff + 1) 0#8
  let b2 := slice.getD (relocOff + 2) 0#8
  let b3 := slice.getD (relocOff + 3) 0#8
  have hTake4 : (slice.drop relocOff).take 4 = [b0, b1, b2, b3] := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      have hj4 : j < 4 := by simp at hj2; exact hj2
      simp only [List.getElem_take, List.getElem_drop]
      have hget : ∀ k (hk : relocOff + k < slice.length), slice[relocOff + k]'hk = slice.getD (relocOff + k) 0#8 := by
        intro k hk; simp [List.getD, List.getElem?_eq_getElem hk]
      match j, hj4 with
      | 0, _ => simpa [b0] using hget 0 (by omega)
      | 1, _ => simpa [b1] using hget 1 (by omega)
      | 2, _ => simpa [b2] using hget 2 (by omega)
      | 3, _ => simpa [b3] using hget 3 (by omega)
  have hPfxEq : (slice.drop off).take (relocOff - off) = pfx :=
    (codeAtomRealizesSlice_slice_eq_of_bool hreal hnoPfx).trans hpfx
  have hSfxEq : (slice.drop (relocOff + 4)).take (off + len - (relocOff + 4)) = sfx :=
    (codeAtomRealizesSlice_slice_eq_of_bool hreal hnoSfx).trans hsfx
  refine ⟨b0, b1, b2, b3, ?_, ?_⟩
  · have hSliceSplit : (slice.drop off).take len = pfx ++ [b0, b1, b2, b3] ++ sfx := by
      have h1 : len = (relocOff - off) + (4 + (off + len - (relocOff + 4))) := by omega
      rw [h1, List.take_add, hPfxEq, List.drop_drop,
          show off + (relocOff - off) = relocOff by omega,
          List.take_add, hTake4, List.drop_drop, hSfxEq, List.append_assoc]
    rw [← hSliceSplit]
    have hS264 : slice.length ≤ 2 ^ 64 := by rw [hb.1]; have := hb.2.2; omega
    exact ProofLib.X86.Lowering.codeAt_subslice hSlen hS264
  · have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = X86.Obj.word32OfBytesLE slice relocOff := by
      unfold X86.Obj.word32OfBytesLE
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ]
      rfl
    rw [hw]
    have hTgt := codeAtomRealizesSlice_pc32_plt32_targetBase hreal hrel hkind hnotTls hdef (off + len)
    rw [hroff] at hTgt
    exact hTgt

/-! ## 3. Generic Memory Load, Store, & Mem-ALU Step Rules -/

theorem step_mov_load64 {cfg : RunCfg} {pc addr : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {ma : MemAddr} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem ma), bs.length))
    (haddr : evalAddrRegs pc bs.length rb ma = addr)
    (hseg : ma.seg = .none := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsToU64 addr q v) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have ha : X86.evalAddr s ma bs.length = addr := (evalAddr_eq_evalAddrRegs hrip hrb ma hseg).trans haddr
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem ma)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readOpSize, writeRmOperand,
      CpuState.writeRegSize, OpSize.bytes]
    rw [ha, hcr8, hr64, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  subst hrb; rfl

theorem step_mov_load32 {cfg : RunCfg} {pc addr : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {ma : MemAddr} {rb : X86Regs} {q : Dfrac} {v : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem ma), bs.length))
    (haddr : evalAddrRegs pc bs.length rb ma = addr)
    (hseg : ma.seg = .none := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗ X86.ptsToU32 addr q v) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.zeroExtend 64)) (q := q)
      (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  have hr32 : s.mem.read32 addr = v := read32_of_leBytes hbytes
  have hcr4 : s.mem.canRead addr 4 = true := hcr
  have ha : X86.evalAddr s ma bs.length = addr := (evalAddr_eq_evalAddrRegs hrip hrb ma hseg).trans haddr
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.mem ma)) bs.length s =
      EvalResult.pure ((s.writeReg32 dst v).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readOpSize, writeRmOperand,
      CpuState.writeRegSize, OpSize.bytes]
    rw [ha, hcr4, hr32, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv32_truncate_zeroExtend]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  subst hrb; rfl

theorem step_mov_store64_full {cfg : RunCfg} {pc addr : BitVec 64} {bs : List (BitVec 8)}
    {ma : MemAddr} {src : Operand} {rb : X86Regs} {oldVal newVal : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem ma) src, bs.length))
    (haddr : evalAddrRegs pc bs.length rb ma = addr)
    (hsrc : (match src with | .reg r => rb.readReg64 r | .imm k => k | _ => 0#64) = newVal)
    (hsrcKind : (∃ r, src = .reg r) ∨ (∃ k, src = .imm k))
    (hseg : ma.seg = .none := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full newVal) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (bs := bs) (rb := rb) (rb' := rb)
      (bsOld := AsmCore.leBytes64 oldVal) (bsNew := AsmCore.leBytes64 newVal)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl
      fun s hrun hrip hrb hcw _ _ => ?_)
  have ha : X86.evalAddr s ma bs.length = addr := (evalAddr_eq_evalAddrRegs hrip hrb ma hseg).trans haddr
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hRead : X86.readOperand s .Q64 src bs.length = Except.ok newVal := by
    rcases hsrcKind with ⟨r, rfl⟩ | ⟨k, rfl⟩
    · subst hrb; dsimp only at hsrc; dsimp only [readOperand, CpuState.readRegSize]; rw [← hsrc]; rfl
    · dsimp only at hsrc; dsimp only [readOperand, opSizeMask]; rw [bv64_and_mask64, hsrc]
  have hres : X86.execInstPure (.mov .Q64 (.mem ma) src) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 newVal))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, writeRmOperand, writeOpSize, OpSize.bytes]
    rw [hRead, ha, hcw8, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes]
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a, mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout, rfl, rfl, rfl, rfl, rfl⟩
  subst hrb; rfl

theorem step_mov_store64_uninit {cfg : RunCfg} {pc addr : BitVec 64} {bs : List (BitVec 8)}
    {ma : MemAddr} {src : Operand} {rb : X86Regs} {newVal : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem ma) src, bs.length))
    (haddr : evalAddrRegs pc bs.length rb ma = addr)
    (hsrc : (match src with | .reg r => rb.readReg64 r | .imm k => k | _ => 0#64) = newVal)
    (hsrcKind : (∃ r, src = .reg r) ∨ (∃ k, src = .imm k))
    (hseg : ma.seg = .none := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full newVal) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (bs := bs) (rb := rb) (rb' := rb) (bsNew := AsmCore.leBytes64 newVal)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec
      fun s hrun hrip hrb hcw => ?_)
  have ha : X86.evalAddr s ma bs.length = addr := (evalAddr_eq_evalAddrRegs hrip hrb ma hseg).trans haddr
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hRead : X86.readOperand s .Q64 src bs.length = Except.ok newVal := by
    rcases hsrcKind with ⟨r, rfl⟩ | ⟨k, rfl⟩
    · subst hrb; dsimp only at hsrc; dsimp only [readOperand, CpuState.readRegSize]; rw [← hsrc]; rfl
    · dsimp only at hsrc; dsimp only [readOperand, opSizeMask]; rw [bv64_and_mask64, hsrc]
  have hres : X86.execInstPure (.mov .Q64 (.mem ma) src) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 newVal))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, writeRmOperand, writeOpSize, OpSize.bytes]
    rw [hRead, ha, hcw8, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes]
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a, mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout, rfl, rfl, rfl, rfl, rfl⟩
  subst hrb; rfl

theorem step_mov_store32_imm_full {cfg : RunCfg} {pc addr imm : BitVec 64} {bs : List (BitVec 8)}
    {ma : MemAddr} {rb : X86Regs} {oldVal : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem ma) (.imm imm), bs.length))
    (haddr : evalAddrRegs pc bs.length rb ma = addr)
    (hseg : ma.seg = .none := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full (imm.truncate 32)) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (bs := bs) (rb := rb) (rb' := rb)
      (bsOld := AsmCore.leBytes32 oldVal) (bsNew := AsmCore.leBytes32 (imm.truncate 32))
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl
      fun s hrun hrip hrb hcw _ _ => ?_)
  have ha : X86.evalAddr s ma bs.length = addr := (evalAddr_eq_evalAddrRegs hrip hrb ma hseg).trans haddr
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem ma) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 (imm.truncate 32)))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, writeOpSize, OpSize.bytes]
    rw [ha, hcw4, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, opSizeMask, bv64_and_mask32_truncate,
      mem_write32_eq_writeBytes]
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 (imm.truncate 32)).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a, mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout, rfl, rfl, rfl, rfl, rfl⟩
  subst hrb; rfl

theorem step_mov_store32_imm_uninit {cfg : RunCfg} {pc addr imm : BitVec 64} {bs : List (BitVec 8)}
    {ma : MemAddr} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem ma) (.imm imm), bs.length))
    (haddr : evalAddrRegs pc bs.length rb ma = addr)
    (hseg : ma.seg = .none := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 4)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full (imm.truncate 32)) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (bs := bs) (rb := rb) (rb' := rb) (bsNew := AsmCore.leBytes32 (imm.truncate 32))
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec
      fun s hrun hrip hrb hcw => ?_)
  have ha : X86.evalAddr s ma bs.length = addr := (evalAddr_eq_evalAddrRegs hrip hrb ma hseg).trans haddr
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem ma) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 (imm.truncate 32)))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, writeOpSize, OpSize.bytes]
    rw [ha, hcw4, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, opSizeMask, bv64_and_mask32_truncate,
      mem_write32_eq_writeBytes]
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 (imm.truncate 32)).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a, mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout, rfl, rfl, rfl, rfl, rfl⟩
  subst hrb; rfl

theorem step_cmp_mem64_imm {cfg : RunCfg} {pc addr imm : BitVec 64} {bs : List (BitVec 8)}
    {ma : MemAddr} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.mem ma) (.imm imm), bs.length))
    (haddr : evalAddrRegs pc bs.length rb ma = addr)
    (hseg : ma.seg = .none := by rfl) :
    let rf := (computeSub .Q64 v imm false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr q v) := by
  intro rf
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have ha : X86.evalAddr s ma bs.length = addr := (evalAddr_eq_evalAddrRegs hrip hrb ma hseg).trans haddr
  have hres : X86.execInstPure (.alu .cmp .Q64 (.mem ma) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags (computeSub .Q64 v imm false s.rflags.df).2).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize,
      OpSize.bytes, opSizeMask]
    rw [ha, hcr8, hr64, hrip, bv64_and_mask64]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  subst hrb; rfl

theorem step_cmp_reg64_mem64 {cfg : RunCfg} {pc addr : BitVec 64} {bs : List (BitVec 8)}
    {lhs : Reg64} {ma : MemAddr} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg lhs) (.mem ma), bs.length))
    (haddr : evalAddrRegs pc bs.length rb ma = addr)
    (hseg : ma.seg = .none := by rfl) :
    let rf := (computeSub .Q64 (rb.readReg64 lhs) v false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr q v) := by
  intro rf
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have ha : X86.evalAddr s ma bs.length = addr := (evalAddr_eq_evalAddrRegs hrip hrb ma hseg).trans haddr
  have hres : X86.execInstPure (.alu .cmp .Q64 (.reg lhs) (.mem ma)) bs.length s =
      EvalResult.pure ((s.setRFlags (computeSub .Q64 (s.readReg64 lhs) v false s.rflags.df).2).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize,
      CpuState.readRegSize, OpSize.bytes]
    rw [ha, hcr8, hr64, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  subst hrb; rfl

theorem step_addsub_mem64_imm {cfg : RunCfg} {pc addr imm : BitVec 64} {bs : List (BitVec 8)}
    {op : AluOp} {ma : MemAddr} {rb : X86Regs} {oldVal : BitVec 64}
    (hop : op = .add ∨ op = .sub)
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu op .Q64 (.mem ma) (.imm imm), bs.length))
    (haddr : evalAddrRegs pc bs.length rb ma = addr)
    (hseg : ma.seg = .none := by rfl) :
    let res := match op with
      | .add => computeAdd .Q64 oldVal imm false rb.rflags.df
      | _ => computeSub .Q64 oldVal imm false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags res.2) ∗
        X86.ptsToU64 addr .full (if op = .add then oldVal + imm else oldVal - imm)) := by
  intro res
  have hValEq : res.1 = (if op = .add then oldVal + imm else oldVal - imm) := by
    rcases hop with rfl | rfl
    · dsimp only [res, computeAdd, opSizeMask]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    · dsimp only [res, computeSub, opSizeMask]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64, reduceCtorEq]
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (bs := bs) (rb := rb) (rb' := rb.setRFlags res.2)
      (bsOld := AsmCore.leBytes64 oldVal)
      (bsNew := AsmCore.leBytes64 (if op = .add then oldVal + imm else oldVal - imm))
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl
      fun s hrun hrip hrb hcw hcr hbytes => ?_)
  have hr64 : s.mem.read64 addr = oldVal := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have ha : X86.evalAddr s ma bs.length = addr := (evalAddr_eq_evalAddrRegs hrip hrb ma hseg).trans haddr
  have hres : X86.execInstPure (.alu op .Q64 (.mem ma) (.imm imm)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr
          (AsmCore.leBytes64 (if op = .add then oldVal + imm else oldVal - imm)))).setRFlags
          res.2).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    subst hrb
    rcases hop with rfl | rfl
    · dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize,
        writeRmOperand, writeOpSize, OpSize.bytes, opSizeMask]
      rw [ha, hcr8, hr64, hcw8, hrip, bv64_and_mask64]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes]
      have hv : (computeAdd .Q64 oldVal imm false s.rflags.df).1 = oldVal + imm := hValEq
      rw [hv]; rfl
    · dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize,
        writeRmOperand, writeOpSize, OpSize.bytes, opSizeMask]
      rw [ha, hcr8, hr64, hcw8, hrip, bv64_and_mask64]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes]
      have hv : (computeSub .Q64 oldVal imm false s.rflags.df).1 = oldVal - imm := hValEq
      rw [hv]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 (if op = .add then oldVal + imm else oldVal - imm)).length ≤ 2 ^ 64 := by
    simp [AsmCore.leBytes64]
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a, mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout, rfl, rfl, rfl, rfl, rfl⟩
  subst hrb; rfl

/-! ## 4. Generic Pure ALU, Branch, & `call` Step Rules -/

theorem step_mov_r64_r64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 src))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.readRegSize,
    CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_r32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst ((imm.truncate 32).zeroExtend 64))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.writeRegSize, opSizeMask]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv64_and_mask32_truncate]; rfl

theorem step_xor_r32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .D32 0#64 rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg64 r 0#64).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hxor : ((s.readReg32 r).zeroExtend 64 ^^^ (s.readReg32 r).zeroExtend 64) &&& opSizeMask .D32 = 0#64 := by
    rw [BitVec.xor_self]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  rw [hxor]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_lea_r64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {ma : MemAddr} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst ma, bs.length))
    (hseg : ma.seg = .none := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (evalAddrRegs pc bs.length rb ma))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have ha := evalAddr_eq_evalAddrRegs (insnLen := bs.length) hrip hrb ma hseg
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, CpuState.writeRegSize]
  dsimp only [X86.evalAddr] at ha; rw [hseg] at ha
  rw [← ha]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_addsub_r64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {op : AluOp} {r : Reg64} {rb : X86Regs}
    (hop : op = .add ∨ op = .sub)
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu op .Q64 (.reg r) (.imm imm), bs.length)) :
    let res := match op with
      | .add => computeAdd .Q64 (rb.readReg64 r) imm false rb.rflags.df
      | _ => computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 r (if op = .add then rb.readReg64 r + imm else rb.readReg64 r - imm)).setRFlags res.2)) := by
  intro res
  have hValEq : res.1 = (if op = .add then rb.readReg64 r + imm else rb.readReg64 r - imm) := by
    rcases hop with rfl | rfl
    · dsimp only [res, computeAdd, opSizeMask]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    · dsimp only [res, computeSub, opSizeMask]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64, reduceCtorEq]
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  rcases hop with rfl | rfl
  · dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
    rw [bv64_and_mask64]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change X86Regs.ofState ((s.writeReg64 r res.1).setRFlags res.2) = _
    rw [hValEq]; rfl
  · dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
    rw [bv64_and_mask64]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change X86Regs.ofState ((s.writeReg64 r res.1).setRFlags res.2) = _
    rw [hValEq]; rfl

theorem step_add_r64_r64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length)) :
    let res := computeAdd .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst (rb.readReg64 dst + rb.readReg64 src)).setRFlags res.2)) := by
  intro res
  have hValEq : res.1 = rb.readReg64 dst + rb.readReg64 src := by
    dsimp only [res, computeAdd, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState ((s.writeReg64 dst res.1).setRFlags res.2) = _
  rw [hValEq]; rfl

theorem step_neg_r64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .neg .Q64 (.reg r), bs.length)) :
    let res := computeSub .Q64 0#64 (rb.readReg64 r) false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 r (0#64 - rb.readReg64 r)).setRFlags res.2)) := by
  intro res
  have hValEq : res.1 = 0#64 - rb.readReg64 r := by
    dsimp only [res, computeSub, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64]
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState ((s.writeReg64 r res.1).setRFlags res.2) = _
  rw [hValEq]; rfl

theorem step_and_r32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .D32 (.reg r) (.imm imm), bs.length)) :
    let v32 := rb.readReg32 r &&& imm.truncate 32
    let rf := (computeLogicFlags .D32 (v32.zeroExtend 64) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            ((rb.writeReg64 r (v32.zeroExtend 64)).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro v32 rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv32_and_mask32_eq]
  simp only [bv32_truncate_zeroExtend]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_shl_r64_imm {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {cnt : BitVec 8} {rb : X86Regs}
    (hcnt : 1 ≤ cnt.toNat ∧ cnt.toNat < 64)
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg r) (.imm cnt), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.regs = (rb.writeReg64 r (rb.readReg64 r <<< cnt.toNat)).regs ∧
           rb'.rflags.df = rb.rflags.df⌝ ∗
          X86.regsOwn rb') := by
  have hMod : (cnt.toNat &&& 63) = cnt.toNat := by
    have : cnt.toNat % 64 = cnt.toNat := Nat.mod_eq_of_lt hcnt.2
    simpa [Nat.and_two_pow_sub_one_eq_mod _ 6] using this
  have hNz : (cnt.toNat == 0) = false := beq_false_of_ne (by omega)
  have hGe : ¬ (cnt.toNat ≥ 64) := by omega
  have hLe : cnt.toNat ≤ 64 := by omega
  let resV := rb.readReg64 r <<< cnt.toNat
  let cfV := (rb.readReg64 r).getLsbD (64 - cnt.toNat)
  let ofV := if (cnt.toNat == 1) = true then (resV.getLsbD 63 != cfV) else false
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := (rb.writeReg64 r resV).setRFlags
        { cf := cfV, pf := parity8 (resV.truncate 8), af := false,
          zf := (resV == 0#64), sf := resV.getLsbD 63, of := ofV, df := rb.rflags.df })
      (ug := 0#16)
      (uf := { cf := false, af := true, of := cnt.toNat != 1 })
      hext hpos hle15 hdec fun s hrun hrip hrb => ?_)
  · refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbFinal =>
      X86.pure_sepConj_elim_left fun hag => ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbFinal)
    refine X86.pure_sepConj_intro_left ⟨?_, hag.2.2.1.2.2.2.2.2.2.symm⟩ X86.Entails.rfl
    apply RegFile.ext
    all_goals first
      | exact (hag.1 .rax rfl).symm | exact (hag.1 .rcx rfl).symm | exact (hag.1 .rdx rfl).symm
      | exact (hag.1 .rbx rfl).symm | exact (hag.1 .rsp rfl).symm | exact (hag.1 .rbp rfl).symm
      | exact (hag.1 .rsi rfl).symm | exact (hag.1 .rdi rfl).symm | exact (hag.1 .r8 rfl).symm
      | exact (hag.1 .r9 rfl).symm | exact (hag.1 .r10 rfl).symm | exact (hag.1 .r11 rfl).symm
      | exact (hag.1 .r12 rfl).symm | exact (hag.1 .r13 rfl).symm | exact (hag.1 .r14 rfl).symm
      | exact (hag.1 .r15 rfl).symm
  · subst hrb; subst hrip
    dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
      readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
    have hq64 : (OpSize.Q64 == OpSize.Q64) = true := rfl
    simp only [hq64, ↓reduceIte, hMod, hNz, Bool.false_eq_true, hGe, hLe, bv64_and_mask64,
      decide_false]
    refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> first | rfl | trivial

theorem step_imul3_r64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.imul3 .Q64 dst (.reg src) imm, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.regs = (rb.writeReg64 dst (BitVec.ofInt 64 (sInt .Q64 (rb.readReg64 src) * sInt .Q64 imm))).regs ∧
           rb'.rflags.df = rb.rflags.df⌝ ∗
          X86.regsOwn rb') := by
  let prod : Int := sInt .Q64 (rb.readReg64 src) * sInt .Q64 imm
  let res64 : BitVec 64 := BitVec.ofInt 64 prod
  let ov : Bool := prod != sInt .Q64 res64
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := (rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := ov, of := ov })
      (ug := 0#16)
      (uf := mulUndefFlags)
      hext hpos hle15 hdec fun s hrun hrip hrb => ?_)
  · refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbFinal =>
      X86.pure_sepConj_elim_left fun hag => ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbFinal)
    refine X86.pure_sepConj_intro_left ⟨?_, hag.2.2.1.2.2.2.2.2.2.symm⟩ X86.Entails.rfl
    apply RegFile.ext
    all_goals first
      | exact (hag.1 .rax rfl).symm | exact (hag.1 .rcx rfl).symm | exact (hag.1 .rdx rfl).symm
      | exact (hag.1 .rbx rfl).symm | exact (hag.1 .rsp rfl).symm | exact (hag.1 .rbp rfl).symm
      | exact (hag.1 .rsi rfl).symm | exact (hag.1 .rdi rfl).symm | exact (hag.1 .r8 rfl).symm
      | exact (hag.1 .r9 rfl).symm | exact (hag.1 .r10 rfl).symm | exact (hag.1 .r11 rfl).symm
      | exact (hag.1 .r12 rfl).symm | exact (hag.1 .r13 rfl).symm | exact (hag.1 .r14 rfl).symm
      | exact (hag.1 .r15 rfl).symm
  · subst hrb; subst hrip
    dsimp only [execInstPure, execInstWithSvc, evalImul3, evalImulBin, readRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
    rw [bv64_and_mask64, bv64_and_mask64]
    exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_r64_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .Q64 (rb.readReg64 r) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  rw [BitVec.and_self, bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_r32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .D32 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .D32 ((rb.readReg32 r).zeroExtend 64) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  rw [BitVec.and_self, bv64_zeroExtend32_and_mask32]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_r32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .D32 (.reg r) (.imm imm), bs.length)) :
    let rf := (computeLogicFlags .D32 ((rb.readReg32 r &&& imm.truncate 32).zeroExtend 64) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  rw [bv32_and_mask32_eq]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_al_al {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    let rf := (computeLogicFlags .B8 ((rb.readReg8 .al).zeroExtend 64) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc [0x84#8, 0xc0#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro rf
  refine X86.Reaches.step_pure hext (by decide) (by decide)
    (inst := .test .B8 (.reg8 .al) (.reg8 .al)) (by decide) fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, opSizeMask]
  rw [BitVec.and_self, bv64_zeroExtend8_and_mask8]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_r64_r64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {lhs rhs : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg lhs) (.reg rhs), bs.length)) :
    let rf := (computeSub .Q64 (rb.readReg64 lhs) (rb.readReg64 rhs) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_r64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {lhs : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg lhs) (.imm imm), bs.length)) :
    let rf := (computeSub .Q64 (rb.readReg64 lhs) imm false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  rw [bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_sete_al {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    X86.Reaches cfg pc (X86.codeAt pc [0x0f#8, 0x94#8, 0xc0#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗
        X86.regsOwn (rb.writeReg8 .al (if rb.rflags.zf then 1#8 else 0#8))) := by
  refine X86.Reaches.step_pure_det hext (by decide) (by decide)
    (inst := .setcc .e (.reg8 .al)) (by decide) fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalCond, writeRmOperand]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have htr : BitVec.truncate 8 (if s.rflags.zf = true then 1#64 else 0#64) =
      if s.rflags.zf = true then 1#8 else 0#8 := by cases s.rflags.zf <;> rfl
  change X86Regs.ofState ((s.writeReg8 .al (BitVec.truncate 8 (if s.rflags.zf = true then 1#64 else 0#64))).setRip _) = _
  rw [htr]; rfl

theorem step_jmp_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpRel disp, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length + disp⌝ ∗ X86.regsOwn rb) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hrun hrip hrb => by
    subst hrip; subst hrb; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jcc_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = if evalCond cc rb.rflags then pc + BitVec.ofNat 64 bs.length + disp
                         else pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hrun hrip hrb => by
    subst hrip; subst hrb; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem computeSub_Q64_zf (a b : BitVec 64) (df : Bool) :
    (computeSub .Q64 a b false df).2.zf = (a == b) := by
  dsimp only [computeSub, opSizeMask]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64]
  by_cases h : a = b
  · subst h; simp [BitVec.sub_self]
  · have hne : a - b ≠ 0#64 := fun heq => h (by bv_omega)
    rw [beq_false_of_ne hne, beq_false_of_ne h]

theorem computeLogicFlags_Q64_zf (v : BitVec 64) (df : Bool) :
    (computeLogicFlags .Q64 v df).1.zf = (v == 0#64) := by
  dsimp only [computeLogicFlags, opSizeMask]; rw [bv64_and_mask64]

theorem computeLogicFlags_D32_zf (v : BitVec 32) (df : Bool) :
    (computeLogicFlags .D32 (v.zeroExtend 64) df).1.zf = (v == 0#32) := by
  dsimp only [computeLogicFlags, opSizeMask]
  rw [bv64_zeroExtend32_and_mask32]
  by_cases h : v = 0#32
  · subst h; decide
  · have h64 : v.zeroExtend 64 ≠ 0#64 := fun heq => h (by
      have := congrArg (BitVec.truncate 32) heq; simpa [bv32_truncate_zeroExtend] using this)
    rw [beq_false_of_ne h64, beq_false_of_ne h]

theorem computeLogicFlags_B8_zf (v : BitVec 8) (df : Bool) :
    (computeLogicFlags .B8 (v.zeroExtend 64) df).1.zf = (v == 0#8) := by
  dsimp only [computeLogicFlags, opSizeMask]
  rw [bv64_zeroExtend8_and_mask8]
  by_cases h : v = 0#8
  · subst h; decide
  · have h64 : v.zeroExtend 64 ≠ 0#64 := fun heq => h (by
      have := congrArg (BitVec.truncate 8) heq
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbit := congrArg (fun x : BitVec 8 => x.getLsbD i) this
      simpa [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi] using hbit)
    rw [beq_false_of_ne h64, beq_false_of_ne h]

/-! ## 5. Direct SysV AMD64 Call Combinator (`step_call_sysv6`) -/

/-- Execute a 5-byte `call rel32` instruction targeting `target` with a `FnSpecAt` contract
    (`cc := sysv6Cc`, `lm := .erased`, `tls := none`), reclaiming the 8-byte return slot into
    `stackBytes` upon return. -/
theorem step_call_sysv6 {cfg : RunCfg} {pc target : BitVec 64} {b0 b1 b2 b3 : BitVec 8}
    {ctx F : X86.SepProp} [X86.SepPersistent ctx] {rb : X86Regs} {cap : Nat}
    {spec : FnSpec} {post : BitVec 64 → X86.SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcc : spec.cc = sysv6Cc) (hlm : spec.lm = .erased) (htls : spec.tls = none)
    (htgt : pc + 5#64 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = target)
    (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign : rspAlignedEntry (rb.readReg64 .rsp - 8#64))
    (hdf : rb.rflags.df = false)
    (hcapSpec : spec.stackNeed ≤ cap - 8)
    (hcallee : FnSpecAt cfg target ctx spec)
    (hcont : ∀ rbOut : X86Regs,
      SysvPreserved sysv6Cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rbOut →
      X86.Reaches cfg (pc + 5#64)
        (ctx ∗ X86.regsOwn rbOut ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
         spec.spec.post (readCallConvArgs sysv6Cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)))
           (readCallConvRets sysv6Cc rbOut) ∗ F) post) :
    X86.Reaches cfg pc
      (X86.codeAt pc [0xe8#8, b0, b1, b2, b3] ∗ ctx ∗ X86.regsOwn rb ∗
       X86.stackBytes (rb.readReg64 .rsp) cap ∗
       spec.spec.pre (readCallConvArgs sysv6Cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64))) ∗ F)
      post := by
  have hdec : X86.decode [0xe8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
    rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hsplit := X86.stackBytes_split_eq (rsp := rb.readReg64 .rsp) (cap := cap) hcap8 hcap264
  have hstep := X86.step_call_rel (cfg := cfg) (pc := pc)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3]) (rb := rb) hext (by simp) (by simp) hdec
  have hlen5 : BitVec.ofNat 64 ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 := rfl
  rw [hlen5] at hstep
  dsimp only at hstep
  rw [htgt] at hstep
  refine X86.Reaches.bind_at (nextPc := target)
    (X86.Reaches.conseq
      (by rw [hsplit]; sep_perm)
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame
        (ctx ∗ X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
         spec.spec.pre (readCallConvArgs sysv6Cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64))) ∗ F)
        hstep)) ?_
  have hdupCtx : ctx ⊢ (ctx ∗ ctx) := X86.Entails.of_eq (X86.pers_dup ctx)
  let rbCall := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
  have hrspCall : rbCall.readReg64 .rsp = rb.readReg64 .rsp - 8#64 :=
    readReg64_writeReg64_self rb .rsp _
  have hdfCall : rbCall.rflags.df = false := hdf
  have hcall := hcallee rbCall (pc + 5#64) (cap - 8)
    (by rw [hrspCall]; exact hspAlign) hdfCall hcapSpec
  rw [hrspCall, hcc, hlm, htls] at hcall
  have hcallFramed := X86.Reaches.frame (ctx ∗ F) hcall
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre
      (by
        dsimp only [tlsRes, x86V4Arch, x86V4ArchWith, X86.retSlot]
        refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCtx) ?_
        simp only [X86.emp_sepConj]
        sep_perm)
      hcallFramed) fun pc1 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hpc1 => ?_; subst hpc1
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rbOut => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜SysvPreserved sysv6Cc rbCall rbOut⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres => ?_
  -- Reclaim `retSlot` + `stackBytes (rsp - 8) (cap - 8)` back into `stackBytes rsp cap`
  refine X86.Reaches.bupd_left
    (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
              X86.retSlot (rb.readReg64 .rsp - 8#64) (pc + 5#64)) ∗ _)) ?_
      refine X86.Entails.trans
        (X86.sepConj_mono_left _ (X86.retSlot_pop_join (rsp := rb.readReg64 .rsp)
          (retAddr := pc + 5#64) hcap8 hcap264)) ?_
      exact X86.bupd_frame_r _ _) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ X86.regsOwn rbOut ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
         spec.spec.post (readCallConvArgs sysv6Cc rbCall) (readCallConvRets sysv6Cc rbOut) ∗ F)) ?_
  exact hcont rbOut hpres

end VerifiedLibraries.MallocngX86.AllocMetaSteps
