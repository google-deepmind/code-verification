/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.SepProp
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Core.Decode
import ProofLib.X86.Sep.Tactics

/-!
# x86-64 Adversarial Separation-Logic Conformance Stubs (`ProofLib.X86.Testing.AdversarialShapes`)

Untrusted verification test suite (`ProofLib.X86.Testing`, zero `Arm64` imports) exercising all
8 x86-64 architectural shapes over concrete machine bytes and `X86.Reaches` with arbitrary frames `F`:
1. RMW `add [rdi], eax` (`01 07`); 2. partial-register `mov al, bl` (`88 D8`);
3. flag tri-state (`inc`, `imul`, `bsf`, `shl` count `= 0` / `≠ 0`);
4. self-looping `rep movsq` (`F3 48 A5`) single-step + `n`-iteration inductive loop;
5. implicit-stack `push`/`pop` and `call`/`ret`; 6. faulting 128/64 `div rcx` (`48 F7 F1`);
7. aligned/unaligned 128-bit SSE loads (`movaps`, `movdqa`); 8. 6-arg `syscall` (`0F 05`).
-/

set_option autoImplicit false

namespace X86.Testing

open AtomSep (Dfrac)
open scoped X86.SepNotation

/-! ## Concrete Instruction Encodings -/

@[expose] public def addMemRdiEaxBytes : List (BitVec 8) := [0x01#8, 0x07#8]
@[expose] public def movAlBlBytes : List (BitVec 8) := [0x88#8, 0xD8#8]
@[expose] public def incRaxBytes : List (BitVec 8) := [0x48#8, 0xFF#8, 0xC0#8]
@[expose] public def imulRaxRbxBytes : List (BitVec 8) := [0x48#8, 0x0F#8, 0xAF#8, 0xC3#8]
@[expose] public def bsfRaxRbxBytes : List (BitVec 8) := [0x48#8, 0x0F#8, 0xBC#8, 0xC3#8]
@[expose] public def shlRaxClBytes : List (BitVec 8) := [0x48#8, 0xD3#8, 0xE0#8]
@[expose] public def repMovsqCode : List (BitVec 8) := [0xF3#8, 0x48#8, 0xA5#8]
@[expose] public def pushPopRbxBytes : List (BitVec 8) := [0x53#8, 0x5B#8]
@[expose] public def callRel16Bytes : List (BitVec 8) := [0xE8#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8]
@[expose] public def retBytes : List (BitVec 8) := [0xC3#8]
@[expose] public def divRcxBytes : List (BitVec 8) := [0x48#8, 0xF7#8, 0xF1#8]
@[expose] public def movapsXmm0RdiBytes : List (BitVec 8) := [0x0F#8, 0x28#8, 0x07#8]
@[expose] public def movdqaXmm0RdiBytes : List (BitVec 8) := [0x66#8, 0x0F#8, 0x6F#8, 0x07#8]
@[expose] public def syscallCode : List (BitVec 8) := [0x0F#8, 0x05#8]

/-! ## Private Arithmetic, Register, & Framing Helpers -/

private theorem regFile_set_get_self (rf : RegFile) (r : Reg64) : rf.set r (rf.get r) = rf := by cases r <;> rfl
private theorem writeReg64_readReg64_self (rb : X86Regs) (r : Reg64) : rb.writeReg64 r (rb.readReg64 r) = rb := by
  cases rb; simp [X86Regs.writeReg64, X86Regs.readReg64, regFile_set_get_self]
private theorem writeReg64_overwrite (rb : X86Regs) (r : Reg64) (v1 v2 : BitVec 64) :
    (rb.writeReg64 r v1).writeReg64 r v2 = rb.writeReg64 r v2 := by cases rb; cases r <;> rfl
private theorem rsp_sub8_add8_cancel (rb : X86Regs) :
    (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)).writeReg64 .rsp ((rb.readReg64 .rsp - 8#64) + 8#64) = rb := by
  rw [show (rb.readReg64 .rsp - 8#64) + 8#64 = rb.readReg64 .rsp by bv_omega,
    writeReg64_overwrite, writeReg64_readReg64_self]

private theorem computeAdd_d32_truncate (a b : BitVec 32) (df : Bool) :
    (computeAdd .D32 (a.zeroExtend 64) (b.zeroExtend 64) false df).1.truncate 32 = a + b := by
  have h32 : ∀ n : Nat, n &&& 4294967295 = n % 2 ^ 32 := fun n => Nat.and_two_pow_sub_one_eq_mod n 32
  apply BitVec.eq_of_toNat_eq
  simp only [computeAdd, opSizeMask, OpSize.bits, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
    BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h32]
  have := a.isLt; have := b.isLt; omega

private theorem maskLow8_getLsbD (k : Nat) (hk : k < 64) :
    (0xffffffffffffff00#64).getLsbD k = decide (8 ≤ k) := by
  change Nat.testBit 0xffffffffffffff00 k = decide (8 ≤ k)
  rw [show (0xffffffffffffff00 : Nat) = (2 ^ 56 - 1) <<< 8 by decide, Nat.testBit_shiftLeft]
  by_cases h8 : 8 ≤ k
  · simp only [ge_iff_le, h8, decide_true, Bool.true_and]
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  · simp [h8]

private theorem cl_mask63_iff (b : BitVec 8) : (b &&& 0x3F#8 = 0#8) ↔ ((b.toNat &&& 63) = 0) :=
  ⟨fun h => by simpa [BitVec.toNat_and] using congrArg BitVec.toNat h,
   fun h => BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_and] using h)⟩

private theorem ofNat64_succ_ne_zero (n : Nat) (hlt : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro h0; have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hlt] at this; omega

private theorem div128_lt_two_pow_64 (hi lo d : BitVec 64) (hd : d ≠ 0#64) (hlt : hi < d) :
    ((hi.toNat <<< 64) ||| lo.toNat) / d.toNat < 2 ^ 64 := by
  have hd_pos : 0 < d.toNat := by have : d.toNat ≠ 0 := fun h0 => hd (BitVec.eq_of_toNat_eq h0); omega
  have hlo := lo.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq, Nat.div_lt_iff_lt_mul hd_pos]
  have := Nat.mul_le_mul_right (2 ^ 64) (BitVec.lt_def.mp hlt); omega

private theorem div128_ge_two_pow_64 (hi lo d : BitVec 64) (hd : d ≠ 0#64) (hge : hi ≥ d) :
    ((hi.toNat <<< 64) ||| lo.toNat) / d.toNat ≥ 2 ^ 64 := by
  have hd_pos : 0 < d.toNat := by have : d.toNat ≠ 0 := fun h0 => hd (BitVec.eq_of_toNat_eq h0); omega
  show 2 ^ 64 ≤ _
  rw [← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq, Nat.le_div_iff_mul_le hd_pos]
  have := Nat.mul_le_mul_right (2 ^ 64) (BitVec.le_def.mp hge); rw [Nat.mul_comm] at *; omega

private theorem frame_reaches2 {cfg : RunCfg} {pc : BitVec 64} {P Q F : SepProp}
    {R S : BitVec 64 → SepProp} (h : Reaches cfg pc (P ∗ Q) (fun pc' => R pc' ∗ S pc')) :
    Reaches cfg pc (P ∗ Q ∗ F) (fun pc' => R pc' ∗ S pc' ∗ F) :=
  reaches_conseq (by rw [sepConj_assoc]; exact Entails.refl _)
    (fun _ => by rw [sepConj_assoc]; exact Entails.refl _) (reaches_frame F h)

private theorem frame_reaches3 {cfg : RunCfg} {pc : BitVec 64} {P Q M F : SepProp}
    {R S T : BitVec 64 → SepProp} (h : Reaches cfg pc (P ∗ Q ∗ M) (fun pc' => R pc' ∗ S pc' ∗ T pc')) :
    Reaches cfg pc (P ∗ Q ∗ M ∗ F) (fun pc' => R pc' ∗ S pc' ∗ T pc' ∗ F) :=
  reaches_conseq (by simp only [sepConj_assoc]; exact Entails.refl _)
    (fun _ => by simp only [sepConj_assoc]; exact Entails.refl _) (reaches_frame F h)

private theorem frame_fault {cfg : RunCfg} {pc : BitVec 64} {P Q F : SepProp}
    {post : BitVec 64 → SepProp} (h : Reaches cfg pc (P ∗ Q) post) : Reaches cfg pc (P ∗ Q ∗ F) post :=
  reaches_conseq (by rw [sepConj_assoc]; exact Entails.refl _) (fun _ => sepConj_elim_left _ _) (reaches_frame F h)

/-! ## Shape 1: Multi-Effect Single Step (`add [rdi], eax` — `01 07`) -/

public theorem decode_addMemRdiEaxBytes :
    X86.decode addMemRdiEaxBytes =
      some (.alu .add .D32 (.mem { base := some .rdi, disp := 0#64 }) (.reg .rax), 2) := by
  decide +kernel

/-- Shape 1: RMW `add [rdi], eax` (`01 07`) loads `[rdi]`, adds `eax`, stores the 32-bit sum,
    updates `rflags` deterministically, and preserves frame `F`. -/
public theorem shape1_add_mem_rdi_eax {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {vOld : BitVec 32} {F : SepProp} (hext : cfg.prog.externAt? pc = none) :
    let addr := rb.readReg64 .rdi
    let af := computeAdd .D32 (vOld.zeroExtend 64) ((rb.readReg32 .rax).zeroExtend 64) false rb.rflags.df
    Reaches cfg pc (codeAt pc addMemRdiEaxBytes ∗ regsOwn rb ∗ ptsToU32 addr .full vOld ∗ F)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        regsOwn (rb.setRFlags af.2) ∗ ptsToU32 addr .full (vOld + rb.readReg32 .rax) ∗ F) := by
  dsimp only
  have h := frame_reaches3 (F := F) (step_add_mem32_reg32 (cfg := cfg) (pc := pc) (disp := 0#64)
    (bs := addMemRdiEaxBytes) (base := .rdi) (src := .rax) (rb := rb) (vOld := vOld)
    hext (by decide) (by decide) decode_addMemRdiEaxBytes)
  simp only [BitVec.add_zero, computeAdd_d32_truncate] at h; exact h

/-! ## Shape 2: Partial-Register 8-Bit Write (`mov al, bl` — `88 D8`) -/

public theorem decode_movAlBlBytes :
    X86.decode movAlBlBytes = some (.mov .B8 (.reg8 .al) (.reg8 .bl), 2) := by decide +kernel

/-- L2-style low-8-bit read-after-write fold: writing `al` then reading `al` returns the byte. -/
public theorem writeReg8_al_readReg8_al (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .al v).readReg8 .al = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [X86Regs.readReg8, X86Regs.writeReg8, Reg8.toReg64, Reg8.isHigh, Bool.false_eq_true,
    ↓reduceIte, RegFile.get, RegFile.set, BitVec.getLsbD_extractLsb', Nat.zero_add,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    maskLow8_getLsbD i (by omega), show ¬ (8 ≤ i) by omega, decide_false, Bool.and_false,
    Bool.false_or, hi, show i < 64 by omega, decide_true, Bool.true_and]

/-- L2-style `zext8 (insertLow8 ...)` fold: zero-extending `readReg8 .al` after writing `al`. -/
public theorem writeReg8_al_zext64_fold (rb : X86Regs) (v : BitVec 8) :
    ((rb.writeReg8 .al v).readReg8 .al).zeroExtend 64 = v.zeroExtend 64 := by
  rw [writeReg8_al_readReg8_al]

/-- Upper 56 bits `[63:8]` of `rax` are preserved verbatim by an 8-bit write to `al`. -/
public theorem writeReg8_al_preserves_upper56 (rb : X86Regs) (v : BitVec 8) :
    ((rb.writeReg8 .al v).readReg64 .rax).extractLsb' 8 56 =
      (rb.readReg64 .rax).extractLsb' 8 56 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hv : v.getLsbD (8 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  simp only [X86Regs.readReg64, X86Regs.writeReg8, Reg8.toReg64, Reg8.isHigh, Bool.false_eq_true,
    ↓reduceIte, RegFile.get, RegFile.set, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    maskLow8_getLsbD (8 + i) (by omega), show 8 ≤ 8 + i by omega, show 8 + i < 64 by omega,
    hi, decide_true, Bool.and_true, Bool.true_and, hv, Bool.or_false]

/-- Shape 2: `mov al, bl` (`88 D8`) merges `bl` into `[7:0]` of `rax`, preserving `[63:8]` and
    flags, with `readReg8 .al = readReg8 .bl` and frame `F`. -/
public theorem shape2_mov_al_bl {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) :
    let rb' := rb.writeReg8 .al (rb.readReg8 .bl)
    Reaches cfg pc (codeAt pc movAlBlBytes ∗ regsOwn rb ∗ F)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ⌜rb'.readReg8 .al = rb.readReg8 .bl ∧
          (rb'.readReg64 .rax).extractLsb' 8 56 = (rb.readReg64 .rax).extractLsb' 8 56 ∧
          rb'.rflags = rb.rflags⌝ ∗
        regsOwn rb' ∗ F) := by
  dsimp only
  have hfr := frame_reaches2 (F := F) (step_mov_reg8_reg8 (cfg := cfg) (pc := pc)
    (bs := movAlBlBytes) (dst := .al) (src := .bl) (rb := rb) hext (by decide) (by decide)
    decode_movAlBlBytes)
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (pure_sepConj_intro_left
    ⟨writeReg8_al_readReg8_al rb _, writeReg8_al_preserves_upper56 rb _, rfl⟩ (Entails.refl _))) hfr

/-! ## Shape 3: Flag Tri-State (`inc`, `imul`, `bsf`, `shl`) -/

public theorem decode_incRaxBytes :
    X86.decode incRaxBytes = some (.unary .inc .Q64 (.reg .rax), 3) := by decide +kernel
public theorem decode_imulRaxRbxBytes :
    X86.decode imulRaxRbxBytes = some (.imul2 .Q64 .rax (.reg .rbx), 4) := by decide +kernel
public theorem decode_bsfRaxRbxBytes :
    X86.decode bsfRaxRbxBytes = some (.bsf .Q64 .rax (.reg .rbx), 4) := by decide +kernel
public theorem decode_shlRaxClBytes :
    X86.decode shlRaxClBytes = some (.shift .shl .Q64 (.reg .rax) .cl, 3) := by decide +kernel

/-- Shape 3a (Preserved flag): `inc rax` (`48 FF C0`) strictly preserves `rflags.cf`. -/
public theorem shape3_inc_rax {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) :
    let rf := computeAdd .Q64 (rb.readReg64 .rax) 1#64 false rb.rflags.df
    let rb' := (rb.writeReg64 .rax rf.1).setRFlags { rf.2 with cf := rb.rflags.cf }
    Reaches cfg pc (codeAt pc incRaxBytes ∗ regsOwn rb ∗ F)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ ⌜rb'.rflags.cf = rb.rflags.cf⌝ ∗ regsOwn rb' ∗ F) := by
  dsimp only
  have hfr := frame_reaches2 (F := F) (step_inc_reg (cfg := cfg) (pc := pc) (bs := incRaxBytes)
    (sz := .Q64) (dst := .rax) (rb := rb) hext (by decide) (by decide) decode_incRaxBytes)
  exact Reaches.mono_post
    (fun _ => sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))) hfr

/-- Shape 3b (Undefined flags — `imul`): `imul rax, rbx` (`48 0F AF C3`) handles universal
    `agreeExcept` over `mulUndefFlags` (`SF, ZF, AF, PF`) while preserving `rax`, `CF`, `OF`, `DF`. -/
public theorem shape3_imul_rax_rbx {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) :
    let prod : Int := sInt .Q64 (rb.readReg64 .rax) * sInt .Q64 (rb.readReg64 .rbx)
    let res : BitVec 64 := BitVec.ofInt 64 prod &&& opSizeMask .Q64
    let ovf : Bool := prod != sInt .Q64 res
    let rb' := (rb.writeReg64 .rax res).setRFlags { rb.rflags with cf := ovf, of := ovf }
    Reaches cfg pc (codeAt pc imulRaxRbxBytes ∗ regsOwn rb ∗ F)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ rbFinal : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 mulUndefFlags rb' rbFinal ∧
            rbFinal.readReg64 .rax = res ∧ rbFinal.rflags.cf = ovf ∧
            rbFinal.rflags.of = ovf ∧ rbFinal.rflags.df = rb.rflags.df⌝ ∗
          regsOwn rbFinal) ∗ F) := by
  dsimp only
  have hfr := frame_reaches2 (F := F) (step_imul2_reg (cfg := cfg) (pc := pc)
    (bs := imulRaxRbxBytes) (sz := .Q64) (dst := .rax) (src := .rbx) (rb := rb)
    hext (by decide) (by decide) decode_imulRaxRbxBytes)
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepConj_mono_left F
    (sepExists_mono fun _ => pure_sepConj_elim_left fun hagree =>
      pure_sepConj_intro_left ⟨hagree, (hagree.1 .rax rfl).symm, (hagree.2.2.1.1 rfl).symm,
        (hagree.2.2.1.2.2.2.2.2.1 rfl).symm, hagree.2.2.1.2.2.2.2.2.2.symm⟩ (Entails.refl _)))) hfr

/-- Shape 3c (Undefined flags — `bsf`): `bsf rax, rbx` (`48 0F BC C3`) handles universal
    `agreeExcept` over `bsfBsrUndefFlags` (`CF, OF, SF, AF, PF`) while preserving `ZF` and `DF`. -/
public theorem shape3_bsf_rax_rbx {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) :
    let rb' := match lowestSetBitAux (rb.readReg64 .rbx) 64 64 with
      | none     => rb.setRFlags { rb.rflags with zf := true }
      | some idx => (rb.writeReg64 .rax (BitVec.ofNat 64 idx)).setRFlags { rb.rflags with zf := false }
    Reaches cfg pc (codeAt pc bsfRaxRbxBytes ∗ regsOwn rb ∗ F)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ rbFinal : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 bsfBsrUndefFlags rb' rbFinal ∧
            rbFinal.rflags.zf = rb'.rflags.zf ∧ rbFinal.rflags.df = rb.rflags.df⌝ ∗
          regsOwn rbFinal) ∗ F) := by
  dsimp only
  have hfr := frame_reaches2 (F := F) (step_bsf_reg (cfg := cfg) (pc := pc) (bs := bsfRaxRbxBytes)
    (sz := .Q64) (dst := .rax) (src := .rbx) (rb := rb)
    hext (by decide) (by decide) decode_bsfRaxRbxBytes)
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepConj_mono_left F
    (sepExists_mono fun rbFinal => pure_sepConj_elim_left fun hagree => by
      have hdf : rbFinal.rflags.df = rb.rflags.df := by
        have h1 := hagree.2.2.1.2.2.2.2.2.2.symm
        dsimp only [X86Regs.readRegSize, OpSize.bits] at h1
        generalize lowestSetBitAux (rb.readReg64 .rbx) 64 64 = m at h1
        cases m <;> exact h1
      exact pure_sepConj_intro_left ⟨hagree, (hagree.2.2.1.2.2.2.1 rfl).symm, hdf⟩
        (Entails.refl _)))) hfr

/-- Shape 3d (Conditionally unchanged — count = 0): `shl rax, cl` (`48 D3 E0`) with
    `cl &&& 0x3F = 0` leaves `rax` and ALL flags strictly unchanged. -/
public theorem shape3_shl_rax_cl_zero {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) (hcnt0 : (rb.readReg8 .cl &&& 0x3F#8) = 0#8) :
    Reaches cfg pc (codeAt pc shlRaxClBytes ∗ regsOwn rb ∗ F)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ regsOwn rb ∗ F) :=
  frame_reaches2 (step_shl64_reg_cl_zero (cfg := cfg) (pc := pc) (bs := shlRaxClBytes)
    (dst := .rax) (rb := rb) hext (by decide) (by decide) decode_shlRaxClBytes
    ((cl_mask63_iff _).mp hcnt0))

/-- Shape 3e (Conditionally unchanged — count ≠ 0): `shl rax, cl` (`48 D3 E0`) with
    `cl &&& 0x3F ≠ 0` shifts `rax` left by `count` and exposes conditional `undefFlags`. -/
public theorem shape3_shl_rax_cl_nonzero {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {F : SepProp} (hext : cfg.prog.externAt? pc = none)
    (hcntNz : (rb.readReg8 .cl &&& 0x3F#8) ≠ 0#8) :
    let count := (rb.readReg8 .cl).toNat &&& 63
    let a := rb.readReg64 .rax
    let r := if count ≥ 64 then 0#64 else (a <<< count) &&& opSizeMask .Q64
    let cf := if count ≤ 64 then a.getLsbD (64 - count) else false
    let of := if count == 1 then (r.getLsbD 63 != cf) else false
    let flags : RFlags :=
      { cf, pf := parity8 (r.truncate 8), af := false, zf := r == 0#64,
        sf := r.getLsbD 63, of, df := rb.rflags.df }
    let uf : RFlagsMask := { cf := count ≥ 64, af := true, of := count != 1 }
    let rb' := (rb.writeReg64 .rax r).setRFlags flags
    Reaches cfg pc (codeAt pc shlRaxClBytes ∗ regsOwn rb ∗ F)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗ F) :=
  frame_reaches2 (step_shl64_reg_cl_nonzero (cfg := cfg) (pc := pc) (bs := shlRaxClBytes)
    (dst := .rax) (rb := rb) hext (by decide) (by decide) decode_shlRaxClBytes
    (fun h => hcntNz ((cl_mask63_iff _).mpr h)))

/-! ## Shape 4: Self-Looping String Op (`rep movsq` — `F3 48 A5`) -/

/-- Contiguous array of 64-bit little-endian qwords starting at `addr`. -/
@[expose] public def ptsToU64List (addr : BitVec 64) (q : Dfrac) : List (BitVec 64) → SepProp
  | []      => emp
  | v :: vs => ptsToU64 addr q v ∗ ptsToU64List (addr + 8#64) q vs

/-- Shape 4a: single-step zero-count `rep movsq` (`rcx = 0`) exits immediately to `pc + 3`. -/
public theorem shape4_rep_movsq_zero {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) (hrcx : rb.readReg64 .rcx = 0#64) :
    Reaches cfg pc (codeAt pc repMovsqCode ∗ regsOwn rb ∗ F)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ regsOwn rb ∗ F) :=
  frame_reaches2 (step_rep_movsq_zero (cfg := cfg) (pc := pc) (rb := rb) hext hrcx)

/-- Shape 4b: single-step forward (`df = false`) `rep movsq` (`rcx ≠ 0`) copies one qword and
    self-loops to `pc` (if `rcx - 1 ≠ 0`) or exits to `pc + 3` (if `rcx - 1 = 0`). -/
public theorem shape4_rep_movsq_step {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {q : Dfrac} {val oldDst : BitVec 64} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) (hdf : rb.rflags.df = false)
    (hrcx : rb.readReg64 .rcx ≠ 0#64) :
    let rsi := rb.readReg64 .rsi; let rdi := rb.readReg64 .rdi
    let rcx' := rb.readReg64 .rcx - 1#64
    let nextPc := if rcx' == 0#64 then pc + 3#64 else pc
    let rb' := ((rb.writeReg64 .rsi (rsi + 8#64)).writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx rcx'
    Reaches cfg pc
      (codeAt pc repMovsqCode ∗ regsOwn rb ∗ ptsToU64 rsi q val ∗ ptsToU64 rdi .full oldDst ∗ F)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsToU64 rsi q val ∗ ptsToU64 rdi .full val ∗ F) := by
  dsimp only
  exact reaches_conseq (by simp only [sepConj_assoc]; exact Entails.refl _)
    (fun _ => by simp only [sepConj_assoc]; exact Entails.refl _)
    (reaches_frame F (step_rep_movsq_step (cfg := cfg) (pc := pc) (rb := rb)
      (q := q) (val := val) (oldDst := oldDst) hext hdf hrcx))

/-- Shape 4c (`n`-iteration inductive self-loop): forward (`df = false`) `rep movsq` (`F3 48 A5`)
    copies `n = srcVals.length` qwords in a 1-block self-loop and exits at `pc + 3`. -/
public theorem shape4_rep_movsq_loop {cfg : RunCfg} {pc : BitVec 64} {q : Dfrac}
    (srcVals : List (BitVec 64)) :
    ∀ {dstOld : List (BitVec 64)} {rb : X86Regs} {F : SepProp},
      cfg.prog.externAt? pc = none → rb.rflags.df = false →
      srcVals.length = dstOld.length → srcVals.length < 2 ^ 64 →
      rb.readReg64 .rcx = BitVec.ofNat 64 srcVals.length →
      Reaches cfg pc
        (codeAt pc repMovsqCode ∗ regsOwn rb ∗
          ptsToU64List (rb.readReg64 .rsi) q srcVals ∗ ptsToU64List (rb.readReg64 .rdi) .full dstOld ∗ F)
        (fun pc' => ⌜pc' = pc + 3#64⌝ ∗
          regsOwn (((rb.writeReg64 .rsi (rb.readReg64 .rsi + BitVec.ofNat 64 (8 * srcVals.length))).writeReg64
            .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (8 * srcVals.length))).writeReg64 .rcx 0#64) ∗
          ptsToU64List (rb.readReg64 .rsi) q srcVals ∗ ptsToU64List (rb.readReg64 .rdi) .full srcVals ∗ F) := by
  induction srcVals with
  | nil =>
    intro dstOld rb F hext _ hlen _ hrcx
    cases dstOld with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, ptsToU64List, emp_sepConj]
      have hrcx0 : rb.readReg64 .rcx = 0#64 := by simpa using hrcx
      rw [writeReg64_readReg64_self, writeReg64_readReg64_self, ← hrcx0, writeReg64_readReg64_self]
      exact shape4_rep_movsq_zero hext hrcx0
  | cons v vs ih =>
    intro dstOld rb F hext hdf hlen hlt hrcx
    cases dstOld with
    | nil => simp at hlen
    | cons old olds =>
      have hlen' : vs.length = olds.length := by simpa using hlen
      have hlt' : vs.length < 2 ^ 64 := by simp at hlt; omega
      have hrcxNz : rb.readReg64 .rcx ≠ 0#64 := by
        rw [hrcx]; exact ofNat64_succ_ne_zero vs.length (by simpa using hlt)
      have hrcxSub : rb.readReg64 .rcx - 1#64 = BitVec.ofNat 64 vs.length := by
        rw [hrcx]; apply BitVec.eq_of_toNat_eq
        simp only [List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show vs.length + 1 < 2 ^ 64 by simpa using hlt), Nat.mod_eq_of_lt hlt']; omega
      let rsi := rb.readReg64 .rsi; let rdi := rb.readReg64 .rdi
      let rb1 := ((rb.writeReg64 .rsi (rsi + 8#64)).writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx (BitVec.ofNat 64 vs.length)
      let tailF : SepProp :=
        codeAt pc repMovsqCode ∗ ptsToU64List (rsi + 8#64) q vs ∗ ptsToU64List (rdi + 8#64) .full olds ∗ F
      have hstep := shape4_rep_movsq_step (cfg := cfg) (pc := pc) (rb := rb) (q := q) (val := v)
        (oldDst := old) (F := tailF) hext hdf hrcxNz
      rw [hrcxSub] at hstep
      have hpre :
          (codeAt pc repMovsqCode ∗ regsOwn rb ∗
            ptsToU64List rsi q (v :: vs) ∗ ptsToU64List rdi .full (old :: olds) ∗ F) ⊢
          (codeAt pc repMovsqCode ∗ regsOwn rb ∗ ptsToU64 rsi q v ∗ ptsToU64 rdi .full old ∗ tailF) := by
        dsimp only [ptsToU64List, tailF]
        rw [pers_dup_left (codeAt pc repMovsqCode)]; exact Entails.of_eq (by sep_perm)
      cases vs with
      | nil =>
        cases olds with
        | cons _ _ => simp at hlen'
        | nil =>
          refine reaches_conseq hpre (fun _ => by
            dsimp only [ptsToU64List, tailF]
            simp only [List.length_nil, beq_self_eq_true, ↓reduceIte, emp_sepConj, sepConj_emp]
            exact sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_right _ _))))) hstep
      | cons v2 vs2 =>
        have hnz2 : (BitVec.ofNat 64 (v2 :: vs2).length == 0#64) = false :=
          beq_false_of_ne (ofNat64_succ_ne_zero vs2.length (by simpa using hlt'))
        simp only [hnz2, Bool.false_eq_true, ↓reduceIte] at hstep
        have hih := ih (dstOld := olds) (rb := rb1)
          (F := ptsToU64 rsi q v ∗ ptsToU64 rdi .full v ∗ F) hext hdf hlen' hlt' rfl
        refine Reaches.mono_post (fun _ => by
          have hadd : ∀ a : BitVec 64,
              a + 8#64 + BitVec.ofNat 64 (8 * (v2 :: vs2).length) =
              a + BitVec.ofNat 64 (8 * (v :: v2 :: vs2).length) := by
            intro a; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [← Nat.add_mod, show 8 + 8 * (vs2.length + 1) = 8 * (vs2.length + 1 + 1) by omega]
          have hfinalRb :
              ((rb1.writeReg64 .rsi (rb1.readReg64 .rsi + BitVec.ofNat 64 (8 * (v2 :: vs2).length))).writeReg64
                .rdi (rb1.readReg64 .rdi + BitVec.ofNat 64 (8 * (v2 :: vs2).length))).writeReg64 .rcx 0#64 =
              ((rb.writeReg64 .rsi (rb.readReg64 .rsi + BitVec.ofNat 64 (8 * (v :: v2 :: vs2).length))).writeReg64
                .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (8 * (v :: v2 :: vs2).length))).writeReg64 .rcx 0#64 := by
            cases rb with | mk regs _ _ _ =>
              cases regs
              simp only [rb1, rsi, rdi, X86Regs.writeReg64, X86Regs.readReg64, RegFile.set, RegFile.get, hadd]
          rw [hfinalRb]; dsimp only [ptsToU64List, rb1, rsi, rdi]; exact Entails.of_eq (by sep_perm))
          (Reaches.bind_at (nextPc := pc)
            (reaches_conseq hpre (fun _ => by dsimp only [tailF, rb1, rsi, rdi]; exact Entails.of_eq (by sep_perm)) hstep)
            hih)

/-! ## Shape 5: Implicit-Stack Operations (`push`/`pop` and `call`/`ret`) -/

public theorem decode_pushRbxBytes : X86.decode [0x53#8] = some (.push .Q64 (.reg .rbx), 1) := by decide +kernel
public theorem decode_popRbxBytes : X86.decode [0x5B#8] = some (.pop .Q64 (.reg .rbx), 1) := by decide +kernel
public theorem decode_callRel16Bytes : X86.decode callRel16Bytes = some (.callRel 0x10#64, 5) := by decide +kernel

/-- Shape 5a: `push rbx; pop rbx` (`53 5B`) spills `rbx` to `[rsp - 8]` and pops it back,
    restoring `rb` identically and preserving frame `F`. -/
public theorem shape5_push_pop_rbx {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    (hext0 : cfg.prog.externAt? pc = none) (hext1 : cfg.prog.externAt? (pc + 1#64) = none) :
    let slot := rb.readReg64 .rsp - 8#64
    Reaches cfg pc (codeAt pc pushPopRbxBytes ∗ regsOwn rb ∗ ptsToUninit slot 8 ∗ F)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ regsOwn rb ∗ ptsToU64 slot .full (rb.readReg64 .rbx) ∗ F) := by
  dsimp only
  let slot := rb.readReg64 .rsp - 8#64; let rb1 := rb.writeReg64 .rsp slot
  have hcodeSplit : codeAt pc pushPopRbxBytes = (codeAt pc [0x53#8] ∗ codeAt (pc + 1#64) [0x5B#8]) :=
    codeAt_append (bs1 := [0x53#8]) (bs2 := [0x5B#8]) (by decide)
  refine Reaches.bind_at (nextPc := pc + 1#64)
    (Q := codeAt (pc + 1#64) [0x5B#8] ∗ regsOwn rb1 ∗ ptsToU64 (rb1.readReg64 .rsp) .full (rb.readReg64 .rbx) ∗ F)
    (reaches_conseq (by rw [hcodeSplit]; exact Entails.of_eq (by sep_perm))
      (fun _ => by dsimp only [rb1, slot]; simp only [List.length_singleton]; exact Entails.of_eq (by sep_perm))
      (reaches_frame (codeAt (pc + 1#64) [0x5B#8] ∗ F)
        (step_push_reg64 (cfg := cfg) (pc := pc) (bs := [0x53#8]) (src := .rbx) (rb := rb)
          hext0 (by decide) (by decide) decode_pushRbxBytes)))
    (reaches_conseq (by simp only [sepConj_assoc]; exact Entails.refl _) (fun _ => by
      have hpc : pc + 1#64 + 1#64 = pc + 2#64 := by bv_omega
      have hrb2 : (rb1.writeReg64 .rsp (rb1.readReg64 .rsp + 8#64)).writeReg64 .rbx (rb.readReg64 .rbx) = rb := by
        change ((rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)).writeReg64 .rsp
          ((rb.readReg64 .rsp - 8#64) + 8#64)).writeReg64 .rbx (rb.readReg64 .rbx) = rb
        rw [rsp_sub8_add8_cancel, writeReg64_readReg64_self]
      rw [hrb2]; simp only [List.length_singleton, hpc, sepConj_assoc]; exact Entails.refl _)
      (reaches_frame F (step_pop_reg64 (cfg := cfg) (pc := pc + 1#64) (bs := [0x5B#8]) (dst := .rbx)
        (rb := rb1) (q := .full) (v := rb.readReg64 .rbx) hext1 (by decide) (by decide) decode_popRbxBytes)))

/-- Shape 5b: `call rel32` (`E8 10 00 00 00`) into `ret` (`C3`) at `pc + 21` demonstrates the
    implicit `[rsp - 8]` return-address round-trip, restoring `rb` and preserving frame `F`. -/
public theorem shape5_call_ret_roundtrip {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {F : SepProp} (hextCall : cfg.prog.externAt? pc = none)
    (hextRet : cfg.prog.externAt? (pc + 21#64) = none) :
    let slot := rb.readReg64 .rsp - 8#64
    Reaches cfg pc
      (codeAt pc callRel16Bytes ∗ codeAt (pc + 21#64) retBytes ∗ regsOwn rb ∗ ptsToUninit slot 8 ∗ F)
      (fun pc' => ⌜pc' = pc + 5#64⌝ ∗ regsOwn rb ∗ ptsToU64 slot .full (pc + 5#64) ∗ F) := by
  dsimp only
  let slot := rb.readReg64 .rsp - 8#64; let rb1 := rb.writeReg64 .rsp slot
  refine Reaches.bind_at (nextPc := pc + 21#64)
    (Q := codeAt (pc + 21#64) retBytes ∗ regsOwn rb1 ∗ ptsToU64 (rb1.readReg64 .rsp) .full (pc + 5#64) ∗ F)
    (reaches_conseq (Entails.of_eq (by sep_perm)) (fun _ => by
      have hpc : pc + 5#64 + 0x10#64 = pc + 21#64 := by bv_omega
      dsimp only [rb1, slot]; simp only [callRel16Bytes, List.length_cons, List.length_nil, Nat.reduceAdd, hpc]
      exact Entails.of_eq (by sep_perm))
      (reaches_frame (codeAt (pc + 21#64) retBytes ∗ F)
        (step_call_rel (cfg := cfg) (pc := pc) (disp := 0x10#64) (bs := callRel16Bytes) (rb := rb)
          hextCall (by decide) (by decide) decode_callRel16Bytes)))
    (reaches_conseq (by simp only [sepConj_assoc]; exact Entails.refl _) (fun _ => by
      have hrb2 : rb1.writeReg64 .rsp (rb1.readReg64 .rsp + 8#64) = rb := rsp_sub8_add8_cancel rb
      rw [hrb2]; simp only [sepConj_assoc]; exact Entails.refl _)
      (reaches_frame F (step_ret (cfg := cfg) (pc := pc + 21#64) (retAddr := pc + 5#64) (rb := rb1)
        (q := .full) hextRet)))

/-! ## Shape 6: Faulting 128-by-64 `div rcx` (`48 F7 F1`) -/

public theorem decode_divRcxBytes : X86.decode divRcxBytes = some (.mulDiv .div .Q64 (.reg .rcx), 3) := by decide +kernel

/-- Shape 6a (Valid division): `div rcx` (`48 F7 F1`) when `rcx ≠ 0 ∧ rdx < rcx`. -/
public theorem shape6_div_rcx_ok {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) (hne0 : rb.readReg64 .rcx ≠ 0#64) (hlt : rb.readReg64 .rdx < rb.readReg64 .rcx) :
    let dividend : Nat := ((rb.readReg64 .rdx).toNat <<< 64) ||| (rb.readReg64 .rax).toNat
    let d : Nat := (rb.readReg64 .rcx).toNat
    let rb' := (rb.writeReg64 .rax (BitVec.ofNat 64 (dividend / d))).writeReg64 .rdx (BitVec.ofNat 64 (dividend % d))
    Reaches cfg pc (codeAt pc divRcxBytes ∗ regsOwn rb ∗ F)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗ F) :=
  frame_reaches2 (step_div_reg64_ok (cfg := cfg) (pc := pc) (bs := divRcxBytes) (src := .rcx) (rb := rb)
    hext (by decide) (by decide) decode_divRcxBytes hne0 (div128_lt_two_pow_64 _ _ _ hne0 hlt))

/-- Shape 6b (`#DE` division by zero): `div rcx` (`48 F7 F1`) when `rcx = 0` faults. -/
public theorem shape6_div_rcx_zero_fault {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    {post : BitVec 64 → SepProp} (hext : cfg.prog.externAt? pc = none)
    (hzero : rb.readReg64 .rcx = 0#64) (hfault : cfg.onFault "#DE: division by zero") :
    Reaches cfg pc (codeAt pc divRcxBytes ∗ regsOwn rb ∗ F) post :=
  frame_fault (step_div_reg64_zero_fault (cfg := cfg) (pc := pc) (bs := divRcxBytes) (src := .rcx)
    (rb := rb) (post := post) hext (by decide) (by decide) decode_divRcxBytes hzero hfault)

/-- Shape 6c (`#DE` quotient overflow): `div rcx` (`48 F7 F1`) when `rcx ≠ 0 ∧ rdx ≥ rcx` faults. -/
public theorem shape6_div_rcx_overflow_fault {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {F : SepProp}
    {post : BitVec 64 → SepProp} (hext : cfg.prog.externAt? pc = none) (hne0 : rb.readReg64 .rcx ≠ 0#64)
    (hge : rb.readReg64 .rdx ≥ rb.readReg64 .rcx) (hfault : cfg.onFault "#DE: unsigned division quotient overflow") :
    Reaches cfg pc (codeAt pc divRcxBytes ∗ regsOwn rb ∗ F) post :=
  frame_fault (step_div_reg64_overflow_fault (cfg := cfg) (pc := pc) (bs := divRcxBytes) (src := .rcx)
    (rb := rb) (post := post) hext (by decide) (by decide) decode_divRcxBytes hne0
    (div128_ge_two_pow_64 _ _ _ hne0 hge) hfault)

/-! ## Shape 7: Aligned 128-Bit SSE Loads (`movaps` & `movdqa`) -/

public theorem decode_movapsXmm0RdiBytes :
    X86.decode movapsXmm0RdiBytes = some (.sseMove128 .movaps (.xmm .xmm0) (.mem { base := some .rdi, disp := 0#64 }), 3) := by decide +kernel
public theorem decode_movdqaXmm0RdiBytes :
    X86.decode movdqaXmm0RdiBytes = some (.sseMove128 .movdqa (.xmm .xmm0) (.mem { base := some .rdi, disp := 0#64 }), 4) := by decide +kernel

/-- Shape 7a: aligned `movaps xmm0, [rdi]` (`0F 28 07`) loads 16 bytes into `xmm0`. -/
public theorem shape7_movaps_xmm0_rdi_aligned {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {q : Dfrac} {v : BitVec 128} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) (halign : (rb.readReg64 .rdi &&& 15#64) = 0#64) :
    let addr := rb.readReg64 .rdi
    Reaches cfg pc (codeAt pc movapsXmm0RdiBytes ∗ regsOwn rb ∗ ptsToU128 addr q v ∗ F)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ regsOwn (rb.writeXmm .xmm0 v) ∗ ptsToU128 addr q v ∗ F) := by
  dsimp only
  have h := frame_reaches3 (F := F) (step_sse_load128_aligned (cfg := cfg) (pc := pc) (disp := 0#64)
    (bs := movapsXmm0RdiBytes) (kind := .movaps) (dst := .xmm0) (base := .rdi) (rb := rb) (q := q) (v := v)
    hext (by decide) (by decide) decode_movapsXmm0RdiBytes (by simpa [BitVec.add_zero] using halign))
  simp only [BitVec.add_zero] at h; exact h

/-- Shape 7b: unaligned `movaps xmm0, [rdi]` (`0F 28 07`) faults with `#GP`. -/
public theorem shape7_movaps_xmm0_rdi_unaligned_fault {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {F : SepProp} {post : BitVec 64 → SepProp} (hext : cfg.prog.externAt? pc = none)
    (hunalign : (rb.readReg64 .rdi &&& 15#64) ≠ 0#64) (hfault : cfg.onFault "#GP: unaligned 128-bit SSE memory load") :
    Reaches cfg pc (codeAt pc movapsXmm0RdiBytes ∗ regsOwn rb ∗ F) post :=
  frame_fault (step_sse_load128_unaligned_fault (cfg := cfg) (pc := pc) (disp := 0#64) (bs := movapsXmm0RdiBytes)
    (kind := .movaps) (dst := .xmm0) (base := .rdi) (rb := rb) (post := post) hext (by decide) (by decide)
    decode_movapsXmm0RdiBytes (Or.inl rfl) (by simpa [BitVec.add_zero] using hunalign) hfault)

/-- Shape 7c: aligned `movdqa xmm0, [rdi]` (`66 0F 6F 07`) loads 16 bytes into `xmm0`. -/
public theorem shape7_movdqa_xmm0_rdi_aligned {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {q : Dfrac} {v : BitVec 128} {F : SepProp}
    (hext : cfg.prog.externAt? pc = none) (halign : (rb.readReg64 .rdi &&& 15#64) = 0#64) :
    let addr := rb.readReg64 .rdi
    Reaches cfg pc (codeAt pc movdqaXmm0RdiBytes ∗ regsOwn rb ∗ ptsToU128 addr q v ∗ F)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn (rb.writeXmm .xmm0 v) ∗ ptsToU128 addr q v ∗ F) := by
  dsimp only
  have h := frame_reaches3 (F := F) (step_sse_load128_aligned (cfg := cfg) (pc := pc) (disp := 0#64)
    (bs := movdqaXmm0RdiBytes) (kind := .movdqa) (dst := .xmm0) (base := .rdi) (rb := rb) (q := q) (v := v)
    hext (by decide) (by decide) decode_movdqaXmm0RdiBytes (by simpa [BitVec.add_zero] using halign))
  simp only [BitVec.add_zero] at h; exact h

/-- Shape 7d: unaligned `movdqa xmm0, [rdi]` (`66 0F 6F 07`) faults with `#GP`. -/
public theorem shape7_movdqa_xmm0_rdi_unaligned_fault {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {F : SepProp} {post : BitVec 64 → SepProp} (hext : cfg.prog.externAt? pc = none)
    (hunalign : (rb.readReg64 .rdi &&& 15#64) ≠ 0#64) (hfault : cfg.onFault "#GP: unaligned 128-bit SSE memory load") :
    Reaches cfg pc (codeAt pc movdqaXmm0RdiBytes ∗ regsOwn rb ∗ F) post :=
  frame_fault (step_sse_load128_unaligned_fault (cfg := cfg) (pc := pc) (disp := 0#64) (bs := movdqaXmm0RdiBytes)
    (kind := .movdqa) (dst := .xmm0) (base := .rdi) (rb := rb) (post := post) hext (by decide) (by decide)
    decode_movdqaXmm0RdiBytes (Or.inr rfl) (by simpa [BitVec.add_zero] using hunalign) hfault)

/-! ## Shape 8: `syscall` (`0F 05`) Killing `rcx` & `r11` + 6 Args → 1 Result -/

public theorem decode_syscallCode : X86.decode syscallCode = some (.syscall, 2) := by decide +kernel

/-- Shape 8: `syscall` (`0F 05`) dispatches 6 args `(rdi, rsi, rdx, r10, r8, r9, rsp)`, writes
    `rax := ret`, nondeterministically havocs `rcx` and `r11`, and preserves `F`. -/
public theorem shape8_syscall_6arg_ret {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {h : AsmCore.SyscallHandler} {ret : BitVec 64} {F : SepProp} (hext : cfg.prog.externAt? pc = none)
    (hsvc : ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      ∀ sRaw : X86.State, cfg.prog.svc (X86.syscallPreState 2 s) sRaw ↔
        sRaw = X86.liftHandler h (X86.syscallPreState 2 s))
    (hret : ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      h X86.x86Abi
        { a0 := rb.readReg64 .rdi, a1 := rb.readReg64 .rsi, a2 := rb.readReg64 .rdx,
          a3 := rb.readReg64 .r10, a4 := rb.readReg64 .r8,  a5 := rb.readReg64 .r9,
          sp := rb.readReg64 .rsp }
        s.mem s.os = AsmCore.SyscallResult.retVal s.mem s.os ret) :
    Reaches cfg pc (codeAt pc syscallCode ∗ regsOwn rb ∗ F)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ rcx' r11' : BitVec 64,
          let rb' := Reaches.afterSyscallRegs rb rcx' r11' ret
          ⌜rb'.readReg64 .rcx = rcx' ∧ rb'.readReg64 .r11 = r11' ∧
            rb'.readReg64 .rax = ret ∧ rb'.readReg64 .rdi = rb.readReg64 .rdi ∧
            rb'.readReg64 .rsi = rb.readReg64 .rsi ∧ rb'.readReg64 .rdx = rb.readReg64 .rdx ∧
            rb'.readReg64 .r10 = rb.readReg64 .r10 ∧ rb'.readReg64 .r8 = rb.readReg64 .r8 ∧
            rb'.readReg64 .r9 = rb.readReg64 .r9 ∧ rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
            rb'.rflags = rb.rflags⌝ ∗ regsOwn rb' ∗ F) := by
  have hfr := frame_reaches2 (F := F) (step_syscall_6arg_ret (cfg := cfg) (pc := pc) (rb := rb)
    (h := h) (ret := ret) hext hsvc hret)
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) hfr
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rcx' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun r11' => ?_
  rcases afterSyscallRegs_effects rb rcx' r11' ret with
    ⟨hrax, hrcx, hr11, hrdi, hrsi, hrdx, hr10, hr8, hr9, hrsp, hrf, _, _⟩
  refine Entails.trans ?_ (sepExists_intro _ rcx')
  refine Entails.trans ?_ (sepExists_intro _ r11')
  exact pure_sepConj_intro_left
    ⟨hrcx, hr11, hrax, hrdi, hrsi, hrdx, hr10, hr8, hr9, hrsp, hrf⟩ (Entails.refl _)

end X86.Testing
