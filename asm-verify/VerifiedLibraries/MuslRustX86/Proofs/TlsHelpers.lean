/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Instruction-Stepping & Memory-Slice Helpers for Static TLS / `__init_libc`
(`VerifiedLibraries.MuslRustX86.Proofs.TlsHelpers`)

Shared single-step rules (`mov` RIP-relative stores/loads, `neg`, `and`, `lea` SIB, `add`/`sub`
from memory, SIB8 load/store, `movzbl`, `test al, al`, `cmp` against memory, `rep stosq` zeroing
loop) and persistent/mutable array-slice helpers used by `TlsCopy` and `TlsInit`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86.TlsHelpers

open AtomSep (Dfrac)
open X86 X86.ObjLink
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Internal Helpers & Additional Decode Lemmas -/

private theorem elim_agreeExcept_zero_tls {rb' : X86Regs} {P Q : X86.SepProp} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb' rbF⌝ ∗
      X86.regsOwn rbF) ∗ Q) ⊢ (P ∗ X86.regsOwn rb' ∗ Q) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun _ =>
    X86.pure_sepConj_elim_left fun hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl))

private theorem bv64_and_mask64_tls (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes

private theorem le_pow64_of_le16_tls {n : Nat} (h : n ≤ 16) : n ≤ 2 ^ 64 :=
  Nat.le_trans h (by decide)

private theorem bv32_tr_zext (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem read32_of_leBytes_tls {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have hlen : (AsmCore.leBytes32 v).length = 4 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  unfold AsmCore.Mem.read32
  rw [h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
              show 16 + (i - 8 - 8) = i by omega]
      · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
              show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem read64_of_leBytes_tls {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hlen : (AsmCore.leBytes64 v).length = 8 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
              show 16 + (i - 8 - 8) = i by omega]
      · by_cases c3 : i < 32
        · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases c4 : i < 40
          · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
                  show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases c5 : i < 48
            · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                    show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                    show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                    show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c6 : i < 56
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

theorem decode_mov_rax_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0xc0#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rax) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rdx_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x15#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rdx) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rdx_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0xc2#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rdx) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rsi_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x35#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rsi) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_r12_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .r12) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_r9d_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x44#8, 0x8b#8, 0x0d#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .r9) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rip_rax (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .rax), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rip_rsi (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x35#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .rsi), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rip_edx (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x89#8, 0x15#8, b0, b1, b2, b3] =
      some (.mov .D32 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .rdx), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rip_imm64 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x05#8, b0, b1, b2, b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.imm 8#64), 11) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

/-! ## 2. Additional Single-Step Instruction Rules -/

theorem step_mov_mem64_reg64_rip_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs} {vOld : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { ripRel := true, disp := disp }) (.reg src), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let val := rb.readReg64 src
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU64 addr .full val) := by
  intro addr val
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes64 vOld) (bsNew := AsmCore.leBytes64 val)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AtomSep.Pure.leBytes64_length])
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure (.mov .Q64 (.mem { ripRel := true, disp := disp }) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 val))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcw8' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hcw8
    rw [hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 val).length ≤ 2 ^ 64 :=
    le_pow64_of_le16_tls (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_imm_rip_ptsTo {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {rb : X86Regs} {vOld : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { ripRel := true, disp := disp }) (.imm imm), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU64 addr .full imm) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes64 vOld) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AtomSep.Pure.leBytes64_length])
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure (.mov .Q64 (.mem { ripRel := true, disp := disp }) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand,
      writeRmOperand, evalAddr, evalEffectiveOffset, writeOpSize, opSizeMask, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64_tls]
    have hcw8' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hcw8
    rw [hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 :=
    le_pow64_of_le16_tls (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg32_rip_mem32 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem { ripRel := true, disp := disp }), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗ ptsToU32 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.zeroExtend 64)) (q := q)
      (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr32 : s.mem.read32 addr = v := read32_of_leBytes_tls hbytes
  have hcr4 : s.mem.canRead addr 4 = true := hcr
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.mem { ripRel := true, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg32 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcr4' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hcr4
    have hr32' : s.mem.read32 (s.rip + BitVec.ofNat 64 bs.length + disp) = v := hr32
    simp only [hcr4', hr32', Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv32_tr_zext]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem32_reg32_rip_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs} {vOld : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem { ripRel := true, disp := disp }) (.reg src), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let vNew := (rb.readReg64 src).truncate 32
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU32 addr .full vNew) := by
  intro addr vNew
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes32 vOld) (bsNew := AsmCore.leBytes32 vNew)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AtomSep.Pure.leBytes32_length])
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem { ripRel := true, disp := disp }) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 vNew))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcw4' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hcw4
    rw [hcw4', bv32_tr_zext, mem_write32_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 vNew).length ≤ 2 ^ 64 :=
    le_pow64_of_le16_tls (by rw [AtomSep.Pure.leBytes32_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_neg_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .neg .Q64 (.reg r), bs.length)) :
    let res := 0#64 - rb.readReg64 r
    let rf := (computeSub .Q64 0#64 (rb.readReg64 r) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeSub .Q64 0#64 (s.readReg64 r) false s.rflags.df).1 = res := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64_tls, res]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 r (computeSub .Q64 0#64 (s.readReg64 r) false s.rflags.df).1).setRFlags
    (computeSub .Q64 0#64 (s.readReg64 r) false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres]; rfl

theorem step_and_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .Q64 (.reg dst) (.reg src), bs.length)) :
    let v := rb.readReg64 dst &&& rb.readReg64 src
    let rf := (computeLogicFlags .Q64 v rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbF : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg64 dst v).setRFlags rf) rbF⌝ ∗
          regsOwn rbF) := by
  intro v rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64_tls]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_lea_sib {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {sc : Scale} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.lea .Q64 dst { base := some base, index := some (idx, sc), disp := disp }, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 base + (rb.readReg64 idx <<< sc.shift) + disp))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_add_reg64_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let res := rb.readReg64 dst + v
    let rf := (computeAdd .Q64 (rb.readReg64 dst) v false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 dst res).setRFlags rf) ∗ ptsToU64 addr q v) := by
  intro addr res rf
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := (rb.writeReg64 dst res).setRFlags rf) (q := q)
      (memBs := AsmCore.leBytes64 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes_tls hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres1 : (computeAdd .Q64 (s.readReg64 dst) v false s.rflags.df).1 = res := by
    unfold computeAdd opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64_tls, res]; rfl
  have hres : X86.execInstPure (.alu .add .Q64 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure (((s.writeReg64 dst res).setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, evalAlu, writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcr8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcr8
    have hr64' : s.mem.read64 (s.readReg64 base + disp) = v := hr64
    simp only [hcr8', hr64', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres1]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_sub_reg64_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let res := rb.readReg64 dst - v
    let rf := (computeSub .Q64 (rb.readReg64 dst) v false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 dst res).setRFlags rf) ∗ ptsToU64 addr q v) := by
  intro addr res rf
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := (rb.writeReg64 dst res).setRFlags rf) (q := q)
      (memBs := AsmCore.leBytes64 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes_tls hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres1 : (computeSub .Q64 (s.readReg64 dst) v false s.rflags.df).1 = res := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64_tls, res]; rfl
  have hres : X86.execInstPure (.alu .sub .Q64 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure (((s.writeReg64 dst res).setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, evalAlu, writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcr8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcr8
    have hr64' : s.mem.read64 (s.readReg64 base + disp) = v := hr64
    simp only [hcr8', hr64', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres1]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg64_sib8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.mov .Q64 (.reg dst) (.mem { base := some base, index := some (idx, .s8), disp := disp }), bs.length)) :
    let addr := rb.readReg64 base + (rb.readReg64 idx <<< 3) + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst v) ∗ ptsToU64 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := q)
      (memBs := AsmCore.leBytes64 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes_tls hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres : X86.execInstPure
      (.mov .Q64 (.reg dst) (.mem { base := some base, index := some (idx, .s8), disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      Scale.shift, readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcr8' : s.mem.canRead (s.readReg64 base + (s.readReg64 idx <<< 3) + disp) 8 = true := hcr8
    have hr64' : s.mem.read64 (s.readReg64 base + (s.readReg64 idx <<< 3) + disp) = v := hr64
    rw [hcr8', hr64']; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_sib8_reg64_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base idx src : Reg64} {rb : X86Regs} {vOld : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.mov .Q64 (.mem { base := some base, index := some (idx, .s8), disp := disp }) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + (rb.readReg64 idx <<< 3) + disp
    let val := rb.readReg64 src
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU64 addr .full val) := by
  intro addr val
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes64 vOld) (bsNew := AsmCore.leBytes64 val)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AtomSep.Pure.leBytes64_length])
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure
      (.mov .Q64 (.mem { base := some base, index := some (idx, .s8), disp := disp }) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 val))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, Scale.shift, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcw8' : s.mem.canWrite (s.readReg64 base + (s.readReg64 idx <<< 3) + disp) 8 = true := hcw8
    rw [hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 val).length ≤ 2 ^ 64 :=
    le_pow64_of_le16_tls (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_movzx_reg32_mem8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {b : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr q [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗ ptsTo addr q [b]) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (b.zeroExtend 64)) (q := q)
      (memBs := [b]) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr8 : s.mem.read8 addr = b := by simpa [BitVec.add_zero] using hbytes 0 (by simp)
  have hcr1 : s.mem.canRead addr 1 = true := hcr
  have hzext : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have hb := b.isLt
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
    omega
  have hres : X86.execInstPure (.movzx .D32 .B8 dst (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (b.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, CpuState.writeRegSize, CpuState.writeReg32, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcr1' : s.mem.canRead (s.readReg64 base + disp) 1 = true := hcr1
    have hr8' : s.mem.read8 (s.readReg64 base + disp) = b := hr8
    simp only [hcr1', hr8', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hzext]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_reg8_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg r) (.reg r), bs.length)) :
    let v := ((rb.readReg64 r).truncate 8).zeroExtend 64
    let rf := (computeLogicFlags .B8 v rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbF : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rbF⌝ ∗
          regsOwn rbF) := by
  intro v rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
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

theorem step_cmp_mem64_reg64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf := (computeSub .Q64 v (rb.readReg64 src) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags rf) ∗ ptsToU64 addr q v) := by
  intro addr rf
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := q)
      (memBs := AsmCore.leBytes64 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes_tls hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres : X86.execInstPure (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, readOpSize, CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcr8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcr8
    have hr64' : s.mem.read64 (s.readReg64 base + disp) = v := hr64
    rw [hcr8', hr64']; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_mem64_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf := (computeSub .Q64 v imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags rf) ∗ ptsToU64 addr q v) := by
  intro addr rf
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := q)
      (memBs := AsmCore.leBytes64 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes_tls hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres : X86.execInstPure (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, readOpSize, opSizeMask, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv64_and_mask64_tls]
    have hcr8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcr8
    have hr64' : s.mem.read64 (s.readReg64 base + disp) = v := hr64
    rw [hcr8', hr64']; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. `rep stosq` Zeroing Loop (`f3 48 ab`) -/

private theorem step_rep_stosq_zero_step {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {old8 : List (BitVec 8)}
    (hext : cfg.prog.externAt? pc = none) (hdf : rb.rflags.df = false)
    (hrax : rb.readReg64 .rax = 0#64) (hrcx : rb.readReg64 .rcx ≠ 0#64) (hlen : old8.length = 8) :
    let rdi := rb.readReg64 .rdi
    let rcx' := rb.readReg64 .rcx - 1#64
    let rb' := (rb.writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx rcx'
    let nextPc := if rcx' = 0#64 then pc + 3#64 else pc
    X86.Reaches cfg pc (X86.codeAt pc [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb ∗ X86.ptsTo rdi .full old8)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsToU64 rdi .full 0#64) := by
  intro rdi rcx' rb' nextPc
  have hdec : X86.decode [0xf3#8, 0x48#8, 0xab#8] = some (.stos .Q64 .rep, 3) := by decide
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_tls)
    (X86.Reaches.step_mem_write_ptsTo (inst := .stos .Q64 .rep) (nextPc := nextPc) (rb' := rb')
      (addr := rdi) (bsOld := old8) (bsNew := AsmCore.leBytes64 0#64)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) hdec (by simp [hlen, AtomSep.Pure.leBytes64_length])
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite rdi 8 = true := by simpa [hlen] using hcw
  have hrcxNe : (s.readReg64 .rcx == 0#64) = false := by
    cases h : (s.readReg64 .rcx == 0#64)
    · rfl
    · exfalso; exact hrcx (eq_of_beq h)
  have hres : X86.execInstPure (.stos .Q64 .rep) 3 s =
      EvalResult.pure
        ((((s.setMem (s.mem.writeBytes rdi (AsmCore.leBytes64 0#64))).writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx rcx').setRip nextPc) := by
    dsimp only [X86.execInstPure, X86.execInstWithSvc, X86.writeOpSize, X86.stringStepDelta,
      X86.CpuState.readRegSize, OpSize.bytes]
    have hdf' : s.rflags.df = false := hdf
    have hrax' : s.readReg64 .rax = 0#64 := hrax
    have hcw8' : s.mem.canWrite (s.readReg64 .rdi) 8 = true := hcw8
    have hrep : (RepPrefix.rep != RepPrefix.none) = true := rfl
    simp only [hrep, Bool.true_and, hrcxNe, hdf', hrax', Bool.false_eq_true, ↓reduceIte]
    rw [hcw8', mem_write64_eq_writeBytes]
    dsimp only [rdi, rcx', nextPc, CpuState.readReg64, CpuState.writeReg64, CpuState.setMem]
    have hrcxEq : (s.regs.set .rdi (s.regs.get .rdi + 8#64)).get .rcx = s.regs.get .rcx := rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrcxEq]
    by_cases hz : s.regs.get .rcx - 1#64 = 0#64
    · simp only [X86Regs.ofState, X86Regs.readReg64, beq_iff_eq, hz, ↓reduceIte]
    · simp only [X86Regs.ofState, X86Regs.readReg64, beq_iff_eq, hz, ↓reduceIte]
  dsimp only [List.length_cons, List.length_nil] at hres ⊢; rw [hres]
  have hlen8 : (AsmCore.leBytes64 0#64).length ≤ 2 ^ 64 := by decide
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `n`-iteration forward `rep stosq` zeroing loop (`n > 0`, `rax = 0`, `df = false`, `rcx = n`):
    zeroes `8 * n` bytes at `rdi` and advances `rdi` by `8 * n`, `rcx := 0`, `rip := pc + 3`. -/
theorem rep_stosq_zero_loop {cfg : RunCfg} {pc : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) :
    ∀ (n : Nat) (rb : X86Regs) (oldBs : List (BitVec 8)),
      0 < n → 8 * n ≤ 2 ^ 64 → oldBs.length = 8 * n →
      rb.readReg64 .rax = 0#64 → rb.readReg64 .rcx = BitVec.ofNat 64 n →
      rb.rflags.df = false →
      X86.Reaches cfg pc
        (X86.codeAt pc [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb ∗ X86.ptsTo (rb.readReg64 .rdi) .full oldBs)
        (fun pc' => ⌜pc' = pc + 3#64⌝ ∗
          X86.regsOwn ((rb.writeReg64 .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (8 * n))).writeReg64 .rcx 0#64) ∗
          X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate (8 * n) 0#8)) := by
  intro n
  induction n with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro rb oldBs _ h8n hlen hrax hrcx hdf
    have hrcxNe : rb.readReg64 .rcx ≠ 0#64 := by
      rw [hrcx]; intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at ht
      have hlt : m + 1 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt] at ht; omega
    have hsplit : X86.ptsTo (rb.readReg64 .rdi) .full oldBs =
        (X86.ptsTo (rb.readReg64 .rdi) .full (oldBs.take 8) ∗
         X86.ptsTo (rb.readReg64 .rdi + 8#64) .full (oldBs.drop 8)) := by
      have happ : oldBs.take 8 ++ oldBs.drop 8 = oldBs := List.take_append_drop 8 oldBs
      have hpa := X86.ptsTo_append (addr := rb.readReg64 .rdi) (q := .full)
        (bs1 := oldBs.take 8) (bs2 := oldBs.drop 8) (by rw [List.length_take, List.length_drop]; omega)
      rw [happ, List.length_take, Nat.min_eq_left (by omega)] at hpa
      exact hpa
    have hstep := step_rep_stosq_zero_step (cfg := cfg) (pc := pc) (rb := rb)
      (old8 := oldBs.take 8) hext hdf hrax hrcxNe (by rw [List.length_take]; omega)
    have hrcxSub : rb.readReg64 .rcx - 1#64 = BitVec.ofNat 64 m := by
      rw [hrcx]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hlt1 : m + 1 < 2 ^ 64 := by omega
      have hlt2 : m < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
    cases m with
    | zero =>
      have hnil : oldBs.drop 8 = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [hsplit, hnil, X86.ptsTo_nil, X86.sepConj_emp]
      simp only [hrcxSub, ↓reduceIte] at hstep ⊢
      exact hstep
    | succ k =>
      have hmNe : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
        intro h; have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at ht
        have hlt : k + 1 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt] at ht; omega
      simp only [hrcxSub, hmNe, ↓reduceIte] at hstep
      let rb1 := (rb.writeReg64 .rdi (rb.readReg64 .rdi + 8#64)).writeReg64 .rcx (BitVec.ofNat 64 (k + 1))
      refine X86.Reaches.mono_pre (by rw [hsplit]; sep_perm) ?_
      refine step_bind X86.Entails.rfl hstep (by sep_perm) ?_
      have hih := ih rb1 (oldBs.drop 8) (by omega) (by omega)
        (by rw [List.length_drop]; omega)
        (by change rb.readReg64 .rax = 0#64; exact hrax)
        rfl (by exact hdf)
      have hrb1Rdi : rb1.readReg64 .rdi = rb.readReg64 .rdi + 8#64 := rfl
      have hrb1Eq : (rb1.writeReg64 .rdi (rb1.readReg64 .rdi + BitVec.ofNat 64 (8 * (k + 1)))).writeReg64 .rcx 0#64 =
          (rb.writeReg64 .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (8 * (k + 1 + 1)))).writeReg64 .rcx 0#64 := by
        have haddr : rb1.readReg64 .rdi + BitVec.ofNat 64 (8 * (k + 1)) =
            rb.readReg64 .rdi + BitVec.ofNat 64 (8 * (k + 1 + 1)) := by
          rw [hrb1Rdi, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [haddr]
        simp only [rb1, X86Regs.writeReg64]
        congr 1
      rw [hrb1Eq, hrb1Rdi] at hih
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsToU64 (rb.readReg64 .rdi) .full 0#64) hih)
      have hjoin : (X86.ptsTo (rb.readReg64 .rdi + 8#64) .full (List.replicate (8 * (k + 1)) 0#8) ∗
          X86.ptsToU64 (rb.readReg64 .rdi) .full 0#64) =
          X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate (8 * (k + 1 + 1)) 0#8) := by
        rw [X86.sepConj_comm]
        have hrep : List.replicate (8 * (k + 1 + 1)) (0#8 : BitVec 8) =
            AsmCore.leBytes64 0#64 ++ List.replicate (8 * (k + 1)) 0#8 := by
          rw [show 8 * (k + 1 + 1) = 8 * (k + 1) + 8 by omega]; rfl
        have hpa := X86.ptsTo_append (addr := rb.readReg64 .rdi) (q := .full)
          (bs1 := AsmCore.leBytes64 0#64) (bs2 := List.replicate (8 * (k + 1)) 0#8)
          (by simp [AtomSep.Pure.leBytes64_length]; omega)
        rw [← hrep] at hpa
        simpa [X86.ptsToU64, AtomSep.Pure.leBytes64_length] using hpa.symm
      rw [← hjoin]
      sep_perm

/-! ## 4. Persistent Byte-Slice & Mutable Qword-Array Helpers -/

/-- Extract a persistent subslice `ptsTo (base + off) .discarded ((bs.drop off).take len)` from
    `ptsTo base .discarded bs`. -/
theorem ptsTo_subslice_discarded {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hoff : off + len ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo base .discarded bs ⊢
      X86.ptsTo (base + BitVec.ofNat 64 off) .discarded ((bs.drop off).take len) := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have h2 : bs.drop off = (bs.drop off).take len ++ (bs.drop off).drop len :=
    (List.take_append_drop len (bs.drop off)).symm
  have hp1 := X86.ptsTo_append (addr := base) (q := .discarded) (bs1 := bs.take off) (bs2 := bs.drop off)
    (by rw [List.length_take, List.length_drop]; omega)
  rw [← h1, List.length_take, Nat.min_eq_left (by omega)] at hp1
  have hp2 := X86.ptsTo_append (addr := base + BitVec.ofNat 64 off) (q := .discarded)
    (bs1 := (bs.drop off).take len) (bs2 := (bs.drop off).drop len)
    (by simp only [List.length_take, List.length_drop]; omega)
  rw [← h2] at hp2
  rw [hp1, hp2]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

private theorem extractLsb'_append_lo {n m : Nat} (a : BitVec n) (b : BitVec m) :
    (a ++ b).extractLsb' 0 m = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_append, hi]

private theorem extractLsb'_append_hi {n m k l : Nat} (a : BitVec n) (b : BitVec m) :
    (a ++ b).extractLsb' (m + k) l = a.extractLsb' k l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show ¬ (m + k + i) < m by omega, ↓reduceIte, show m + k + i - m = k + i by omega]

private theorem extractLsb'_self {n : Nat} (a : BitVec n) : a.extractLsb' 0 n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- Extract a persistent `ptsToU32` at offset `off` from `ptsTo base .discarded bs`. -/
theorem ptsTo_u32_of_discarded_slice {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hoff : off + 4 ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo base .discarded bs ⊢
      X86.ptsToU32 (base + BitVec.ofNat 64 off) .discarded (X86.Obj.word32OfBytesLE bs off) := by
  have hsub := ptsTo_subslice_discarded (base := base) (bs := bs) (off := off) (len := 4) hoff h264
  have heq : (bs.drop off).take 4 = AsmCore.leBytes32 (X86.Obj.word32OfBytesLE bs off) := by
    obtain ⟨b0, b1, b2, b3, htake, hw⟩ := slice_word32_take4 (slice := bs) (off := off) hoff
    rw [htake, ← hw, ← bv32_append_eq_word32OfBytesLE b0 b1 b2 b3]
    simp only [AsmCore.leBytes32]
    have e0 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 := extractLsb'_append_lo _ b0
    have e1 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 :=
      (extractLsb'_append_hi (k := 0) (b3 ++ b2 ++ b1) b0).trans (extractLsb'_append_lo _ b1)
    have e2 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 :=
      (extractLsb'_append_hi (k := 8) (b3 ++ b2 ++ b1) b0).trans
        ((extractLsb'_append_hi (k := 0) (b3 ++ b2) b1).trans (extractLsb'_append_lo _ b2))
    have e3 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 :=
      (extractLsb'_append_hi (k := 16) (b3 ++ b2 ++ b1) b0).trans
        ((extractLsb'_append_hi (k := 8) (b3 ++ b2) b1).trans
          ((extractLsb'_append_hi (k := 0) b3 b2).trans (extractLsb'_self b3)))
    rw [e0, e1, e2, e3]
  rw [heq] at hsub; exact hsub

private theorem leBytes64_of_8bytes (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AsmCore.leBytes64 (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simp only [AsmCore.leBytes64]
  have e0 : (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 :=
    extractLsb'_append_lo _ b0
  have e1 : (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 :=
    (extractLsb'_append_hi (k := 0) _ b0).trans (extractLsb'_append_lo _ b1)
  have e2 : (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 :=
    (extractLsb'_append_hi (k := 8) _ b0).trans ((extractLsb'_append_hi (k := 0) _ b1).trans (extractLsb'_append_lo _ b2))
  have e3 : (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 :=
    (extractLsb'_append_hi (k := 16) _ b0).trans ((extractLsb'_append_hi (k := 8) _ b1).trans
      ((extractLsb'_append_hi (k := 0) _ b2).trans (extractLsb'_append_lo _ b3)))
  have e4 : (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 32 8 = b4 :=
    (extractLsb'_append_hi (k := 24) _ b0).trans ((extractLsb'_append_hi (k := 16) _ b1).trans
      ((extractLsb'_append_hi (k := 8) _ b2).trans ((extractLsb'_append_hi (k := 0) _ b3).trans (extractLsb'_append_lo _ b4))))
  have e5 : (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 40 8 = b5 :=
    (extractLsb'_append_hi (k := 32) _ b0).trans ((extractLsb'_append_hi (k := 24) _ b1).trans
      ((extractLsb'_append_hi (k := 16) _ b2).trans ((extractLsb'_append_hi (k := 8) _ b3).trans
        ((extractLsb'_append_hi (k := 0) _ b4).trans (extractLsb'_append_lo _ b5)))))
  have e6 : (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 48 8 = b6 :=
    (extractLsb'_append_hi (k := 40) _ b0).trans ((extractLsb'_append_hi (k := 32) _ b1).trans
      ((extractLsb'_append_hi (k := 24) _ b2).trans ((extractLsb'_append_hi (k := 16) _ b3).trans
        ((extractLsb'_append_hi (k := 8) _ b4).trans ((extractLsb'_append_hi (k := 0) _ b5).trans (extractLsb'_append_lo _ b6))))))
  have e7 : (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 56 8 = b7 :=
    (extractLsb'_append_hi (k := 48) _ b0).trans ((extractLsb'_append_hi (k := 40) _ b1).trans
      ((extractLsb'_append_hi (k := 32) _ b2).trans ((extractLsb'_append_hi (k := 24) _ b3).trans
        ((extractLsb'_append_hi (k := 16) _ b4).trans ((extractLsb'_append_hi (k := 8) _ b5).trans
          ((extractLsb'_append_hi (k := 0) b7 b6).trans (extractLsb'_self b7)))))))
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

/-- Extract a persistent `ptsToU64` (with an existential value) at offset `off` from `ptsTo base .discarded bs`. -/
theorem ptsTo_u64_exists_of_discarded_slice {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hoff : off + 8 ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo base .discarded bs ⊢
      ∃ₛ v : BitVec 64, X86.ptsToU64 (base + BitVec.ofNat 64 off) .discarded v := by
  have hsub := ptsTo_subslice_discarded (base := base) (bs := bs) (off := off) (len := 8) hoff h264
  have hlen : ((bs.drop off).take 8).length = 8 := by rw [List.length_take, List.length_drop]; omega
  rcases ht : (bs.drop off).take 8 with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [ht] at hlen
  · simp [ht] at hlen
  · simp [ht] at hlen
  · simp [ht] at hlen
  · simp [ht] at hlen
  · simp [ht] at hlen
  · simp [ht] at hlen
  · simp [ht] at hlen
  · cases rest with
    | cons _ _ => simp [ht] at hlen
    | nil =>
      let v : BitVec 64 := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
      rw [ht, ← leBytes64_of_8bytes b0 b1 b2 b3 b4 b5 b6 b7] at hsub
      exact X86.Entails.trans hsub
        (X86.sepExists_intro (fun v => X86.ptsToU64 (base + BitVec.ofNat 64 off) .discarded v) v)

/-- Mutable contiguous array of 64-bit words `vals` at `base`. -/
@[expose] def u64Arr (base : BitVec 64) : List (BitVec 64) → X86.SepProp
  | [] => X86.emp
  | v :: rest => X86.ptsToU64 base .full v ∗ u64Arr (base + 8#64) rest

theorem u64Arr_of_zero_bytes (base : BitVec 64) :
    ∀ (n : Nat), 8 * n ≤ 2 ^ 64 →
      X86.ptsTo base .full (List.replicate (8 * n) 0#8) = u64Arr base (List.replicate n 0#64) := by
  intro n
  induction n generalizing base with
  | zero => intro _; simp [u64Arr, X86.ptsTo_nil]
  | succ k ih =>
    intro hle
    have hrep : List.replicate (8 * (k + 1)) (0#8 : BitVec 8) =
        AsmCore.leBytes64 0#64 ++ List.replicate (8 * k) 0#8 := by
      rw [show 8 * (k + 1) = 8 * k + 8 by omega]; rfl
    have hpa := X86.ptsTo_append (addr := base) (q := .full)
      (bs1 := AsmCore.leBytes64 0#64) (bs2 := List.replicate (8 * k) 0#8)
      (by simp [AtomSep.Pure.leBytes64_length]; omega)
    rw [← hrep] at hpa
    simp only [List.replicate_succ, u64Arr, X86.ptsToU64, AtomSep.Pure.leBytes64_length] at hpa ⊢
    rw [hpa, ih (base + 8#64) (by omega)]

theorem u64Arr_to_uninit (base : BitVec 64) :
    ∀ (vals : List (BitVec 64)), 8 * vals.length ≤ 2 ^ 64 →
      u64Arr base vals ⊢ |==> X86.ptsToUninit base (8 * vals.length) := by
  intro vals
  induction vals generalizing base with
  | nil => intro _; simp [u64Arr, X86.ptsToUninit_zero]; exact X86.bupd_intro _
  | cons v rest ih =>
    intro hle
    simp only [u64Arr, List.length_cons] at hle ⊢
    refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit base (AsmCore.leBytes64 v))
      (ih (base + 8#64) (by omega))) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_bind ?_)
    refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
    have hadd := X86.ptsToUninit_add (addr := base) (n := 8) (m := 8 * rest.length) (by omega)
    rw [show 8 + 8 * rest.length = 8 * (rest.length + 1) by omega] at hadd
    simpa [AtomSep.Pure.leBytes64_length] using X86.Entails.of_eq hadd.symm

theorem u64Arr_focus (base : BitVec 64) :
    ∀ (vals : List (BitVec 64)) (i : Nat) (hi : i < vals.length),
      u64Arr base vals ⊢
        (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full (vals[i]'hi) ∗
          (∀ₛ v' : BitVec 64,
            X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full v' -∗
              u64Arr base (vals.set i v'))) := by
  intro vals
  induction vals generalizing base with
  | nil => intro i hi; simp at hi
  | cons v rest ih =>
    intro i hi
    cases i with
    | zero =>
      have h0 : base + BitVec.ofNat 64 (8 * 0) = base := BitVec.add_zero _
      simp only [h0, List.getElem_cons_zero, u64Arr]
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepForall_intro fun v' => X86.sepImp_intro ?_
      simp only [List.set, u64Arr]; sep_perm
    | succ k =>
      have hk : k < rest.length := by simpa using hi
      simp only [List.getElem_cons_succ, u64Arr]
      have hih := ih (base + 8#64) k hk
      have haddr : base + 8#64 + BitVec.ofNat 64 (8 * k) = base + BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr] at hih
      refine X86.Entails.trans (X86.sepConj_mono_right _ hih) ?_
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * (k + 1))) .full (rest[k]'hk) ∗
            (X86.ptsToU64 base .full v ∗
              ∀ₛ v' : BitVec 64, X86.ptsToU64 (base + BitVec.ofNat 64 (8 * (k + 1))) .full v' -∗
                u64Arr (base + 8#64) (rest.set k v')))) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepForall_intro fun v' => X86.sepImp_intro ?_
      simp only [List.set, u64Arr]
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToU64 base .full v ∗
            ((∀ₛ v'' : BitVec 64, X86.ptsToU64 (base + BitVec.ofNat 64 (8 * (k + 1))) .full v'' -∗
                u64Arr (base + 8#64) (rest.set k v'')) ∗
              X86.ptsToU64 (base + BitVec.ofNat 64 (8 * (k + 1))) .full v'))) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepForall_elim _ v')) ?_
      exact X86.sepImp_mp _ _

/-! ## 5. Non-Duplicating `codeAt` Step Combinators -/

/-- Like `step_bind`, but peels the persistent code assertion `C` off the front of the precondition
    directly before running `sep_perm` on `Rest ⊢ R ∗ F`, preventing `sep_perm` from accumulating
    duplicate persistent copies of `C` across long instruction sequences. -/
theorem step_bind_c {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C P Q R F Rest : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Rest ⊢ (R ∗ F))
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc (C ∗ Rest) post :=
  step_bind hcode hstep (X86.sepConj_mono_right _ hpre) hcont

/-- Non-duplicating variant of `step_bind_exists_pure` keeping persistent `C` at the head. -/
theorem step_bind_exists_pure_c {cfg : RunCfg} {pc pcNext : BitVec 64} {α : Type}
    {C Csub P F Rest : X86.SepProp} {p : α → Prop} {Q : α → X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg pc (Csub ∗ P) (fun pc' => ⌜pc' = pcNext⌝ ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Q x))
    (hpre : Rest ⊢ (P ∗ F))
    (hk : ∀ x : α, p x → X86.Reaches cfg pcNext (C ∗ Q x ∗ F) post) :
    X86.Reaches cfg pc (C ∗ Rest) post :=
  step_bind_exists_pure hc hstep (X86.sepConj_mono_right _ hpre) hk

end VerifiedLibraries.MuslRustX86.TlsHelpers

end
