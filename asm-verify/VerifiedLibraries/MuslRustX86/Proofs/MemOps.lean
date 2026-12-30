/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl Memory Operations (`VerifiedLibraries.MuslRustX86.Proofs.MemOps`)

Proves canonical `ProofLib.X86.ABI.FnSpecAt` contracts for musl's x86-64 assembly memory
primitives (`memcpy` / `__memcpy_fwd`, `memmove`, `memset`) over both initialized (`ptsTo`)
and uninitialized (`ptsToUninit`) destination buffers.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Placement, Code Bundle, & Uninitialized Contracts -/

/-- Link-placement obligations for `memcpy` (`__memcpy_fwd`), `memmove`, and `memset`. -/
structure MuslRustX86MemPlacement (pl : LinkPlacement) : Prop where
  memcpy_addr : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId
  memcpy_fwd_addr : pl.symAddr "__memcpy_fwd" = pl.atomAddr memcpyAtomId
  memcpy_fwd_def : pl.isUndefWeakTarget (.sym "__memcpy_fwd" false) = false
  memmove_addr : pl.symAddr "memmove" = pl.atomAddr memmoveAtomId
  memset_addr : pl.symAddr "memset" = pl.atomAddr memsetAtomId

/-- Persistent code bundle for `memcpy`, `memmove`, and `memset`. -/
@[expose] def memCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded memmoveAtom pl ∗
  CodeAtomLoaded memsetAtom pl

instance sepPersistent_memCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (memCodeBundle pl) := by
  unfold memCodeBundle; infer_instance

/-- Uninitialized-destination contract for `memcpy(dst, src, n)`. -/
@[expose] def memcpyUninitFnSpec (dst src : BitVec 64) (qSrc : Dfrac) (srcBs : List (BitVec 8)) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 d :: .int .w64 s :: .int .w64 len :: _ =>
          ⌜d = dst ∧ s = src ∧ len.toNat = srcBs.length ∧
           dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit dst srcBs.length ∗ X86.ptsTo src qSrc srcBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs }

/-- Uninitialized-destination contract for `memmove(dst, src, n)` on disjoint buffers. -/
@[expose] def memmoveUninitFnSpec (dst src : BitVec 64) (qSrc : Dfrac) (srcBs : List (BitVec 8)) :
    FnSpec :=
  memcpyUninitFnSpec dst src qSrc srcBs

/-- Uninitialized-destination contract for `memset(dst, c, n)`. -/
@[expose] def memsetUninitFnSpec (dst : BitVec 64) (c : BitVec 8) (len : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 byte :: .int .w64 n :: _ =>
          ⌜p = dst ∧ byte.truncate 8 = c ∧ n.toNat = len ∧ dst.toNat + len ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit dst len
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate len c) }

/-! ## 2. Pure & Stepping Helpers for String/Memory Primitives -/

private theorem reaches_pure_mid {cfg : RunCfg} {pc : BitVec 64} {φ : Prop}
    {A B : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : φ → X86.Reaches cfg pc (A ∗ B) post) :
    X86.Reaches cfg pc (A ∗ ⌜φ⌝ ∗ B) post := by
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.pure_left h)
  rw [← X86.sepConj_assoc, X86.sepConj_comm A ⌜φ⌝, X86.sepConj_assoc]
  exact X86.Entails.rfl

private theorem step_movabs_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movabs dst imm, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst imm)) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem elim_agreeExcept_zero {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbF⌝ ∗ X86.regsOwn rbF) ∗ Q) ⊢
      (P ∗ X86.regsOwn rb ∗ Q) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun _ =>
    X86.pure_sepConj_elim_left fun hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl))

private theorem leBytes64_word64OfBytesLE (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AsmCore.leBytes64 (X86.Obj.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only [X86.Obj.word64OfBytesLE, X86.Obj.word32OfBytesLE, AsmCore.leBytes64,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [List.cons.injEq, and_true]
  have h1 : ∀ (a b c d : BitVec 8),
      BitVec.extractLsb' 0 8 (a ++ b ++ c ++ d) = d ∧
      BitVec.extractLsb' 8 8 (a ++ b ++ c ++ d) = c ∧
      BitVec.extractLsb' 16 8 (a ++ b ++ c ++ d) = b ∧
      BitVec.extractLsb' 24 8 (a ++ b ++ c ++ d) = a := fun a b c d => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
        Nat.zero_add, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
        show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
        show ¬ (16 + i < 8) by omega, show 16 + i - 8 = 8 + i by omega,
        show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
        show ¬ (24 + i < 8) by omega, show 24 + i - 8 = 16 + i by omega,
        show ¬ (16 + i < 8) by omega, show 16 + i - 8 = 8 + i by omega,
        show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega, ↓reduceIte]
  have hlo : ∀ (hi lo : BitVec 32) (k : Nat), k ≤ 24 →
      BitVec.extractLsb' k 8 (hi ++ lo) = BitVec.extractLsb' k 8 lo := fun hi lo k hk => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true, Bool.true_and,
      show k + i < 32 by omega, ↓reduceIte]
  have hhi : ∀ (hi lo : BitVec 32) (k : Nat), 32 ≤ k →
      BitVec.extractLsb' k 8 (hi ++ lo) = BitVec.extractLsb' (k - 32) 8 hi := fun hi lo k hk => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true, Bool.true_and,
      show ¬ (k + i < 32) by omega, ↓reduceIte, show k + i - 32 = k - 32 + i by omega]
  have ⟨l0, l1, l2, l3⟩ := h1 b3 b2 b1 b0
  have ⟨u0, u1, u2, u3⟩ := h1 b7 b6 b5 b4
  exact ⟨(hlo _ _ 0 (by decide)).trans l0, (hlo _ _ 8 (by decide)).trans l1,
    (hlo _ _ 16 (by decide)).trans l2, (hlo _ _ 24 (by decide)).trans l3,
    (hhi _ _ 32 (by decide)).trans u0, (hhi _ _ 40 (by decide)).trans u1,
    (hhi _ _ 48 (by decide)).trans u2, (hhi _ _ 56 (by decide)).trans u3⟩

private theorem bv64_mask32_and7 (x : BitVec 64) :
    (((x.truncate 32).zeroExtend 64 &&& (7#64 &&& opSizeMask .D32)) &&& opSizeMask .D32) =
      BitVec.ofNat 64 (x.toNat % 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : ∀ k : Fin 64, ((7#64 &&& opSizeMask .D32) &&& opSizeMask .D32).getLsbD k.val = decide (k.val < 3) := by
    decide +kernel
  have h1 : (((x.truncate 32).zeroExtend 64 &&& (7#64 &&& opSizeMask .D32)) &&& opSizeMask .D32).getLsbD i =
      (x.getLsbD i && decide (i < 3)) := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have hm := hmask ⟨i, hi⟩
    simp only [BitVec.getLsbD_and] at hm
    by_cases h3 : i < 3
    · have h32 : i < 32 := by omega
      simp [h3, h32, Bool.and_assoc, hm]
    · simp [h3, Bool.and_assoc, hm]
  rw [h1]
  rw [BitVec.getLsbD_ofNat]
  by_cases h3 : i < 3
  · simp only [h3, decide_true, Bool.and_true]
    rw [BitVec.getLsbD, show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]
    simp [h3, hi]
  · simp only [h3, decide_false, Bool.and_false]
    rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]
    simp [h3]

private theorem decode_jccRel32_ae_6 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x0f#8, 0x83#8, b0, b1, b2, b3] =
      some (.jccRel .ae ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 6) := by
  have h1 : X86.decode [0x0f#8, 0x83#8, b0, b1, b2, b3] =
      some (.jccRel .ae ((b3 ++ b2 ++ b1 ++ b0).signExtend 64), 6) := by
    rfl
  rw [h1, bv32_append_eq_word32OfBytesLE]

/-- Forward 1-byte `movsb` (`0xa4`, `df = false`): copies `[rsi]` to `[rdi]`, advancing both by `1`. -/
private theorem step_movsb_fwd {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {q : Dfrac} {val oldDst : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hdf : rb.rflags.df = false) :
    let rsi := rb.readReg64 .rsi
    let rdi := rb.readReg64 .rdi
    let rb' := (rb.writeReg64 .rsi (rsi + 1#64)).writeReg64 .rdi (rdi + 1#64)
    X86.Reaches cfg pc (X86.codeAt pc [0xa4#8] ∗ X86.regsOwn rb ∗
        X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [oldDst])
      (fun pc' => ⌜pc' = pc + 1#64⌝ ∗ X86.regsOwn rb' ∗
        X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [val]) := by
  intro rsi rdi rb'
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read_write_ptsTo (inst := .movs .B8 .none) (nextPc := pc + 1#64) (rb' := rb')
      (readAddr := rsi) (writeAddr := rdi) (readBs := [val]) (bsOld := [oldDst]) (bsNew := [val])
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) (by decide) rfl
      fun s hrun hrip hrb hcrR hbytesR _ hcwW _ => ?_)
  subst hrb; subst hrip
  have hr8 : s.mem.read8 (s.readReg64 .rsi) = val := by
    have h0 : s.mem.read8 (s.readReg64 .rsi + 0#64) = val := hbytesR 0 (by simp)
    simpa [BitVec.add_zero] using h0
  have hcw1 : s.mem.canWrite (s.readReg64 .rdi) 1 = true := hcwW
  have hcr1 : s.mem.canRead (s.readReg64 .rsi) 1 = true := hcrR
  have hdf' : s.rflags.df = false := hdf
  have htr : (val.zeroExtend 64).truncate 8 = val := by bv_omega
  have hw1 : s.mem.write8 (s.readReg64 .rdi) val = s.mem.writeBytes (s.readReg64 .rdi) [val] := rfl
  have hres : X86.execInstPure (.movs .B8 .none) 1 s =
      EvalResult.pure ((((s.setMem (s.mem.writeBytes (s.readReg64 .rdi) [val])).writeReg64 .rsi
        (s.readReg64 .rsi + 1#64)).writeReg64 .rdi (s.readReg64 .rdi + 1#64)).setRip (s.rip + 1#64)) := by
    dsimp only [execInstPure, execInstWithSvc, readOpSize, writeOpSize]
    rw [hcr1, hr8, hcw1, hdf']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (RepPrefix.none != RepPrefix.none) = false from rfl, Bool.false_and,
      show stringStepDelta .B8 false = 1#64 from rfl]
    rw [htr, hw1]
  dsimp only [List.length_cons, List.length_nil]; rw [hres]
  refine ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in s.mem (s.readReg64 .rdi) [val] (by simp),
    fun a hout => X86.mem_writeBytes_cells_out s.mem (s.readReg64 .rdi) [val] (by simp) hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Zero-count `rep movsb` (`f3 a4`, `rcx = 0`): exits immediately to `pc + 2`. -/
private theorem step_rep_movsb_zero {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hrcx : rb.readReg64 .rcx = 0#64) :
    X86.Reaches cfg pc (X86.codeAt pc [0xf3#8, 0xa4#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det (inst := .movs .B8 .rep) hext (by decide) (by decide) (by decide) fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hrcx' : s.readReg64 .rcx = 0#64 := hrcx
  dsimp only [execInstPure, execInstWithSvc]
  rw [hrcx']
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-iteration backward (`df = true`) `rep movsb` (`f3 a4`, `rcx ≠ 0`). -/
private theorem step_rep_movsb_bwd_step {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {q : Dfrac} {val oldDst : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hdf : rb.rflags.df = true)
    (hrcx : rb.readReg64 .rcx ≠ 0#64) :
    let rsi := rb.readReg64 .rsi
    let rdi := rb.readReg64 .rdi
    let rcx' := rb.readReg64 .rcx - 1#64
    let nextPc := if rcx' == 0#64 then pc + 2#64 else pc
    let rb' := ((rb.writeReg64 .rsi (rsi - 1#64)).writeReg64 .rdi (rdi - 1#64)).writeReg64 .rcx rcx'
    X86.Reaches cfg pc (X86.codeAt pc [0xf3#8, 0xa4#8] ∗ X86.regsOwn rb ∗
        X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [oldDst])
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗
        X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [val]) := by
  intro rsi rdi rcx' nextPc rb'
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read_write_ptsTo (inst := .movs .B8 .rep) (nextPc := nextPc) (rb' := rb')
      (readAddr := rsi) (writeAddr := rdi) (readBs := [val]) (bsOld := [oldDst]) (bsNew := [val])
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) (by decide) rfl
      fun s hrun hrip hrb hcrR hbytesR _ hcwW _ => ?_)
  subst hrb; subst hrip
  have hr8 : s.mem.read8 (s.readReg64 .rsi) = val := by
    have h0 : s.mem.read8 (s.readReg64 .rsi + 0#64) = val := hbytesR 0 (by simp)
    simpa [BitVec.add_zero] using h0
  have hne0 : (s.readReg64 .rcx == 0#64) = false := beq_false_of_ne hrcx
  have hcr1 : s.mem.canRead (s.readReg64 .rsi) 1 = true := hcrR
  have hcw1 : s.mem.canWrite (s.readReg64 .rdi) 1 = true := hcwW
  have hdf' : s.rflags.df = true := hdf
  have htr : (val.zeroExtend 64).truncate 8 = val := by bv_omega
  have hsub : ∀ x : BitVec 64, x + 0xffffffffffffffff#64 = x - 1#64 := fun x => by bv_omega
  have hrcxKeep : ∀ m', (((s.setMem m').writeReg64 .rsi (rsi - 1#64)).writeReg64 .rdi (rdi - 1#64)).readReg64 .rcx =
      s.readReg64 .rcx := fun _ => rfl
  have hw1 : s.mem.write8 (s.readReg64 .rdi) val = s.mem.writeBytes (s.readReg64 .rdi) [val] := rfl
  have hres : X86.execInstPure (.movs .B8 .rep) 2 s =
      EvalResult.pure (((((s.setMem (s.mem.writeBytes (s.readReg64 .rdi) [val])).writeReg64 .rsi (rsi - 1#64)).writeReg64
        .rdi (rdi - 1#64)).writeReg64 .rcx rcx').setRip nextPc) := by
    dsimp only [execInstPure, execInstWithSvc, readOpSize, writeOpSize]
    rw [hne0, hcr1, hr8, hcw1, hdf']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (RepPrefix.rep != RepPrefix.none) = true from rfl, Bool.true_and,
      show stringStepDelta .B8 true = 0xffffffffffffffff#64 from rfl,
      hsub]
    rw [htr, hw1]
    rfl
  dsimp only [List.length_cons, List.length_nil]; rw [hres]
  refine ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in s.mem (s.readReg64 .rdi) [val] (by simp),
    fun a hout => X86.mem_writeBytes_cells_out s.mem (s.readReg64 .rdi) [val] (by simp) hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Zero-count `rep stosq` (`f3 48 ab`, `rcx = 0`): exits immediately to `pc + 3`. -/
private theorem step_rep_stosq_zero {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hrcx : rb.readReg64 .rcx = 0#64) :
    X86.Reaches cfg pc (X86.codeAt pc [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det (inst := .stos .Q64 .rep) hext (by decide) (by decide) (by decide) fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hrcx' : s.readReg64 .rcx = 0#64 := hrcx
  dsimp only [execInstPure, execInstWithSvc]
  rw [hrcx']
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-iteration forward (`df = false`) `rep stosq` (`f3 48 ab`, `rcx ≠ 0`). -/
private theorem step_rep_stosq_step {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {oldBs : List (BitVec 8)} (hlen8 : oldBs.length = 8)
    (hext : cfg.prog.externAt? pc = none) (hdf : rb.rflags.df = false)
    (hrcx : rb.readReg64 .rcx ≠ 0#64) :
    let rdi := rb.readReg64 .rdi
    let rax := rb.readReg64 .rax
    let rcx' := rb.readReg64 .rcx - 1#64
    let nextPc := if rcx' == 0#64 then pc + 3#64 else pc
    let rb' := (rb.writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx rcx'
    X86.Reaches cfg pc (X86.codeAt pc [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb ∗
        X86.ptsTo rdi .full oldBs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗
        X86.ptsTo rdi .full (AsmCore.leBytes64 rax)) := by
  intro rdi rax rcx' nextPc rb'
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_ptsTo (inst := .stos .Q64 .rep) (nextPc := nextPc) (rb' := rb')
      (addr := rdi) (bsOld := oldBs) (bsNew := AsmCore.leBytes64 rax)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) (by decide) (by rw [hlen8]; rfl)
      fun s hrun hrip hrb hcwW _ _ => ?_)
  subst hrb; subst hrip
  have hne0 : (s.readReg64 .rcx == 0#64) = false := beq_false_of_ne hrcx
  have hcw8 : s.mem.canWrite (s.readReg64 .rdi) 8 = true := hcwW
  have hdf' : s.rflags.df = false := hdf
  have hrcxKeep : ∀ m', ((s.setMem m').writeReg64 .rdi (rdi + 8#64)).readReg64 .rcx =
      s.readReg64 .rcx := fun _ => rfl
  have hres : X86.execInstPure (.stos .Q64 .rep) 3 s =
      EvalResult.pure ((((s.setMem (s.mem.writeBytes (s.readReg64 .rdi) (AsmCore.leBytes64 rax))).writeReg64
        .rdi (rdi + 8#64)).writeReg64 .rcx rcx').setRip nextPc) := by
    dsimp only [execInstPure, execInstWithSvc, writeOpSize, CpuState.readRegSize]
    rw [hne0, hcw8, hdf', X86.mem_write64_eq_writeBytes]
    simp only [show (RepPrefix.rep != RepPrefix.none) = true from rfl, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, show stringStepDelta .Q64 false = 8#64 from rfl]
    rfl
  dsimp only [List.length_cons, List.length_nil]; rw [hres]
  refine ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in s.mem (s.readReg64 .rdi) (AsmCore.leBytes64 rax) (by simp [AsmCore.leBytes64]),
    fun a hout => X86.mem_writeBytes_cells_out s.mem (s.readReg64 .rdi) (AsmCore.leBytes64 rax) (by simp [AsmCore.leBytes64]) hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. `memcpy` (`memcpyAtom`) -/

/-- Alignment byte-copy loop (`0x11..0x1b`): copies `k` bytes forward with `movsb`,
    exiting to `base + 0x1d` when `(rdi + k) &&& 7 = 0`. -/
private theorem memcpy_align_loop {cfg : RunCfg} {base : BitVec 64} {slice : List (BitVec 8)}
    {qSrc : Dfrac}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11#64) [0xa4#8])
    (hc12 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x12#64) [0x48#8, 0xff#8, 0xca#8])
    (hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x15#64) [0xf7#8, 0xc7#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8])
    (hc1b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1b#64) [0x75#8, 0xf4#8]) :
    ∀ (k : Nat) (rb : X86Regs) (srcBs dstOld : List (BitVec 8)),
      0 < k → k ≤ 7 →
      srcBs.length = k → dstOld.length = k →
      rb.rflags.df = false →
      k ≤ (rb.readReg64 .rdx).toNat →
      ((rb.readReg64 .rdi).toNat + k) % 8 = 0 →
      (rb.readReg64 .rdi).toNat + k ≤ 2 ^ 64 →
      (rb.readReg64 .rsi).toNat + k ≤ 2 ^ 64 →
      X86.Reaches cfg (base + 0x11#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗
          X86.ptsTo (rb.readReg64 .rdi) .full dstOld ∗
          X86.ptsTo (rb.readReg64 .rsi) qSrc srcBs)
        (fun pc' => ⌜pc' = base + 0x1d#64⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜rb'.readReg64 .rdi = rb.readReg64 .rdi + BitVec.ofNat 64 k ∧
             rb'.readReg64 .rsi = rb.readReg64 .rsi + BitVec.ofNat 64 k ∧
             rb'.readReg64 .rdx = rb.readReg64 .rdx - BitVec.ofNat 64 k ∧
             rb'.readReg64 .rax = rb.readReg64 .rax ∧
             rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
             rb'.rflags.df = false ∧
             (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
               rb'.readReg64 r = rb.readReg64 r)⌝ ∗
            X86.regsOwn rb' ∗
            X86.ptsTo (rb.readReg64 .rdi) .full srcBs ∗
            X86.ptsTo (rb.readReg64 .rsi) qSrc srcBs) := by
  intro k
  induction k with
  | zero => intro _ _ _ hpos; omega
  | succ k' ih =>
    intro rb srcBs dstOld _ hle7 hsrc hdst hdf hkRdx hmod hdiLim hsiLim
    rcases srcBs with _ | ⟨sb, sRest⟩; · simp at hsrc
    rcases dstOld with _ | ⟨db, dRest⟩; · simp at hdst
    have hsLen : sRest.length = k' := by simpa using hsrc
    have hdLen : dRest.length = k' := by simpa using hdst
    have hspDst : X86.ptsTo (rb.readReg64 .rdi) .full (db :: dRest) =
        X86.ptsTo (rb.readReg64 .rdi) .full [db] ∗
        X86.ptsTo (rb.readReg64 .rdi + 1#64) .full dRest := by
      have h := X86.ptsTo_append (addr := rb.readReg64 .rdi) (q := .full) (bs1 := [db]) (bs2 := dRest) (by simp [hdLen]; omega)
      simpa using h
    have hspSrc : X86.ptsTo (rb.readReg64 .rsi) qSrc (sb :: sRest) =
        X86.ptsTo (rb.readReg64 .rsi) qSrc [sb] ∗
        X86.ptsTo (rb.readReg64 .rsi + 1#64) qSrc sRest := by
      have h := X86.ptsTo_append (addr := rb.readReg64 .rsi) (q := qSrc) (bs1 := [sb]) (bs2 := sRest) (by simp [hsLen]; omega)
      simpa using h
    have hjoinDst : X86.ptsTo (rb.readReg64 .rdi) .full (sb :: sRest) =
        X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗
        X86.ptsTo (rb.readReg64 .rdi + 1#64) .full sRest := by
      have h := X86.ptsTo_append (addr := rb.readReg64 .rdi) (q := .full) (bs1 := [sb]) (bs2 := sRest) (by simp [hsLen]; omega)
      simpa using h
    refine X86.Reaches.mono_pre (by rw [hspDst, hspSrc]; exact X86.Entails.rfl) ?_
    -- 11: movsb
    let rb1 := (rb.writeReg64 .rsi (rb.readReg64 .rsi + 1#64)).writeReg64 .rdi (rb.readReg64 .rdi + 1#64)
    have hs11 := step_movsb_fwd (cfg := cfg) (pc := base + 0x11#64) (rb := rb) (q := qSrc)
      (val := sb) (oldDst := db) (hext _) hdf
    refine step_bind hc11 (by simpa [rb1, bv64_add_ofNat] using hs11) (by sep_perm) ?_
    -- 12: dec %rdx
    let rb2 := (rb1.writeReg64 .rdx (rb1.readReg64 .rdx - 1#64)).setRFlags
      (let (_, rf) := computeSub .Q64 (rb1.readReg64 .rdx) 1#64 false rb1.rflags.df
       { rf with cf := rb1.rflags.cf })
    have hs12 := step_dec_reg64 (cfg := cfg) (pc := base + 0x12#64) (bs := [0x48#8, 0xff#8, 0xca#8])
      (r := .rdx) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    refine step_bind hc12 (by simpa [rb2, bv64_add_ofNat] using hs12) (by sep_perm) ?_
    -- 15: test $7, %edi
    have hrdi2 : rb2.readReg64 .rdi = rb.readReg64 .rdi + 1#64 := rfl
    have hs15 := step_test_reg32_imm (cfg := cfg) (pc := base + 0x15#64) (imm := 7#64)
      (bs := [0xf7#8, 0xc7#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rdi) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrdi2] at hs15
    refine step_bind_exists_pure hc15 (by simpa [bv64_add_ofNat] using hs15) (by sep_perm)
      fun rb3 hag3 => ?_
    have hdf3 : rb3.rflags.df = false := by
      have h2 : rb2.rflags.df = false := by
        change (computeSub .Q64 (rb1.readReg64 .rdx) 1#64 false rb1.rflags.df).2.df = false
        unfold computeSub; exact hdf
      have h := agreeExcept_af_df hag3
      change rb3.rflags.df = (computeLogicFlags .D32 _ rb2.rflags.df).1.df at h
      unfold computeLogicFlags at h; exact h.trans h2
    have hreg3 : ∀ r, rb3.readReg64 r = rb2.readReg64 r := fun r => agreeExcept_af_regs hag3 r
    have hrdi3 : rb3.readReg64 .rdi = rb.readReg64 .rdi + 1#64 := (hreg3 .rdi).trans hrdi2
    have hrsi3 : rb3.readReg64 .rsi = rb.readReg64 .rsi + 1#64 := (hreg3 .rsi).trans rfl
    have hrdx3 : rb3.readReg64 .rdx = rb.readReg64 .rdx - 1#64 := (hreg3 .rdx).trans rfl
    have hrax3 : rb3.readReg64 .rax = rb.readReg64 .rax := (hreg3 .rax).trans rfl
    have hrsp3 : rb3.readReg64 .rsp = rb.readReg64 .rsp := (hreg3 .rsp).trans rfl
    have hcal3 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
        rb3.readReg64 r = rb.readReg64 r := by
      intro r hr
      rw [hreg3]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hmod7 : (((rb.readReg64 .rdi + 1#64).truncate 32).zeroExtend 64 &&& (7#64 &&& opSizeMask .D32)) &&& opSizeMask .D32 =
        BitVec.ofNat 64 (((rb.readReg64 .rdi).toNat + 1) % 8) := by
      rw [bv64_mask32_and7]
      congr 1
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hpow : (2 ^ 64 : Nat) % 8 = 0 := by decide
      omega
    cases k' with
    | zero =>
      -- Done! ((rdi + 1) % 8 = 0), so jne 0x11 is not taken -> exit to 0x1d
      have hmod0 : ((rb.readReg64 .rdi).toNat + 1) % 8 = 0 := hmod
      have hjne : evalCond .ne rb3.rflags = false := by
        have hzf : rb3.rflags.zf = true := by
          rw [agreeExcept_af_zf hag3]
          dsimp only [X86Regs.setRFlags]
          rw [hmod7, hmod0]; rfl
        simp [evalCond, hzf]
      have hs1b : X86.Reaches cfg (base + 0x1b#64)
          (X86.codeAt (base + 0x1b#64) [0x75#8, 0xf4#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x1d#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x1b#64) (disp := 0xfffffffffffffff4#64)
          (bs := [0x75#8, 0xf4#8]) (cc := .ne) (rb := rb3)
          (hext _) (by decide) (by decide) (by decide)
        simpa [hjne, bv64_add_ofNat] using h
      cases sRest with
      | cons _ _ => simp at hsLen
      | nil =>
        cases dRest with
        | cons _ _ => simp at hdLen
        | nil =>
          refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
            (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc [sb])
              (step_with_code hc1b hs1b))
          refine X86.Entails.trans (by
              sep_perm :
              _ ⊢ (⌜pc' = base + 0x1d#64⌝ ∗
                ((X86.regsOwn rb3 ∗ X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗
                  X86.ptsTo (rb.readReg64 .rsi) qSrc [sb]) ∗ X86.codeAt base slice))) ?_
          refine X86.sepConj_mono_right _ ?_
          refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb3)
          exact X86.pure_sepConj_intro_left ⟨hrdi3, hrsi3, hrdx3, hrax3, hrsp3, hdf3, hcal3⟩ X86.Entails.rfl
    | succ k'' =>
      -- Not yet aligned: ((rdi + 1) % 8 ≠ 0), so jne 0x11 is taken -> apply IH
      have hdi1_nat : (rb.readReg64 .rdi + 1#64).toNat = (rb.readReg64 .rdi).toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hmodNe : ((rb.readReg64 .rdi).toNat + 1) % 8 ≠ 0 := by omega
      have hjne : evalCond .ne rb3.rflags = true := by
        have hzf : rb3.rflags.zf = false := by
          rw [agreeExcept_af_zf hag3]
          dsimp only [X86Regs.setRFlags]
          rw [hmod7]
          have hnz : (BitVec.ofNat 64 (((rb.readReg64 .rdi).toNat + 1) % 8) &&& opSizeMask .D32) ≠ 0#64 := by
            have hc : ((rb.readReg64 .rdi).toNat + 1) % 8 = 1 ∨ ((rb.readReg64 .rdi).toNat + 1) % 8 = 2 ∨
                ((rb.readReg64 .rdi).toNat + 1) % 8 = 3 ∨ ((rb.readReg64 .rdi).toNat + 1) % 8 = 4 ∨
                ((rb.readReg64 .rdi).toNat + 1) % 8 = 5 ∨ ((rb.readReg64 .rdi).toNat + 1) % 8 = 6 ∨
                ((rb.readReg64 .rdi).toNat + 1) % 8 = 7 := by omega
            rcases hc with h | h | h | h | h | h | h <;> (rw [h]; decide)
          simp [computeLogicFlags, hnz]
        simp [evalCond, hzf]
      have hs1b : X86.Reaches cfg (base + 0x1b#64)
          (X86.codeAt (base + 0x1b#64) [0x75#8, 0xf4#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x11#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x1b#64) (disp := 0xfffffffffffffff4#64)
          (bs := [0x75#8, 0xf4#8]) (cc := .ne) (rb := rb3)
          (hext _) (by decide) (by decide) (by decide)
        have ha : (base + 0x1b#64) + BitVec.ofNat 64 2 + 0xfffffffffffffff4#64 = base + 0x11#64 := by bv_omega
        dsimp only [List.length_cons, List.length_nil] at h; rw [hjne, ha] at h; exact h
      refine step_bind hc1b hs1b (by sep_perm) ?_
      have hsi1_nat : (rb.readReg64 .rsi + 1#64).toNat = (rb.readReg64 .rsi).toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hrdx3_nat : (rb3.readReg64 .rdx).toNat = (rb.readReg64 .rdx).toNat - 1 := by
        rw [hrdx3]; exact bv64_toNat_sub_of_le (by omega)
      have hrec := ih rb3 sRest dRest (by omega) (by omega) hsLen hdLen hdf3 (by omega)
        (by rw [hrdi3, hdi1_nat]; omega) (by rw [hrdi3, hdi1_nat]; omega) (by rw [hrsi3, hsi1_nat]; omega)
      rw [hrdi3, hrsi3] at hrec
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc [sb]) hrec)
      refine X86.Entails.trans (by
          sep_perm : _ ⊢ (⌜pc' = base + 0x1d#64⌝ ∗
            ((∃ₛ rb' : X86Regs,
              ⌜rb'.readReg64 .rdi = (rb.readReg64 .rdi + 1#64) + BitVec.ofNat 64 (k'' + 1) ∧
               rb'.readReg64 .rsi = (rb.readReg64 .rsi + 1#64) + BitVec.ofNat 64 (k'' + 1) ∧
               rb'.readReg64 .rdx = rb3.readReg64 .rdx - BitVec.ofNat 64 (k'' + 1) ∧
               rb'.readReg64 .rax = rb3.readReg64 .rax ∧
               rb'.readReg64 .rsp = rb3.readReg64 .rsp ∧
               rb'.rflags.df = false ∧
               (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
                 rb'.readReg64 r = rb3.readReg64 r)⌝ ∗
              X86.regsOwn rb' ∗
              X86.ptsTo (rb.readReg64 .rdi + 1#64) .full sRest ∗
              X86.ptsTo (rb.readReg64 .rsi + 1#64) qSrc sRest) ∗
            (X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc [sb])))) ?_
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rb' => ?_
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜rb'.readReg64 .rdi = (rb.readReg64 .rdi + 1#64) + BitVec.ofNat 64 (k'' + 1) ∧
                rb'.readReg64 .rsi = (rb.readReg64 .rsi + 1#64) + BitVec.ofNat 64 (k'' + 1) ∧
                rb'.readReg64 .rdx = rb3.readReg64 .rdx - BitVec.ofNat 64 (k'' + 1) ∧
                rb'.readReg64 .rax = rb3.readReg64 .rax ∧
                rb'.readReg64 .rsp = rb3.readReg64 .rsp ∧
                rb'.rflags.df = false ∧
                (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
                  rb'.readReg64 r = rb3.readReg64 r)⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      refine X86.pure_sepConj_intro_left ⟨?_, ?_, ?_, h4.trans hrax3, h5.trans hrsp3, h6,
          fun r hr => (h7 r hr).trans (hcal3 r hr)⟩ ?_
      · rw [h1, bv64_add_ofNat]; congr 1; bv_omega
      · rw [h2, bv64_add_ofNat]; congr 1; bv_omega
      · rw [h3, hrdx3, BitVec.sub_sub]; congr 1; bv_omega
      · rw [hjoinDst, hspSrc]; sep_perm

/-- `rep movsq` loop (`0x24`): copies `q * 8` bytes forward from `[rsi]` to `[rdi]`. -/
private theorem memcpy_movsq_loop {cfg : RunCfg} {base : BitVec 64} {slice : List (BitVec 8)}
    {qSrc : Dfrac}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x24#64) repMovsqBytes) :
    ∀ (q : Nat) (rb : X86Regs) (srcBs dstOld : List (BitVec 8)),
      rb.readReg64 .rcx = BitVec.ofNat 64 q →
      q * 8 < 2 ^ 64 →
      srcBs.length = q * 8 → dstOld.length = q * 8 →
      rb.rflags.df = false →
      (rb.readReg64 .rdi).toNat + q * 8 ≤ 2 ^ 64 →
      (rb.readReg64 .rsi).toNat + q * 8 ≤ 2 ^ 64 →
      X86.Reaches cfg (base + 0x24#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗
          X86.ptsTo (rb.readReg64 .rdi) .full dstOld ∗
          X86.ptsTo (rb.readReg64 .rsi) qSrc srcBs)
        (fun pc' => ⌜pc' = base + 0x27#64⌝ ∗
          X86.regsOwn (((rb.writeReg64 .rsi (rb.readReg64 .rsi + BitVec.ofNat 64 (q * 8))).writeReg64
            .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (q * 8))).writeReg64 .rcx 0#64) ∗
          X86.ptsTo (rb.readReg64 .rdi) .full srcBs ∗
          X86.ptsTo (rb.readReg64 .rsi) qSrc srcBs) := by
  intro q
  induction q with
  | zero =>
    intro rb srcBs dstOld hrcx _ hsrc hdst _ _ _
    have hs : srcBs = [] := List.eq_nil_of_length_eq_zero hsrc
    have hd : dstOld = [] := List.eq_nil_of_length_eq_zero hdst
    subst hs; subst hd
    have hstep := step_rep_movsq_zero (cfg := cfg) (pc := base + 0x24#64) (rb := rb) (hext _) hrcx
    have hrb : (((rb.writeReg64 .rsi (rb.readReg64 .rsi + 0#64)).writeReg64
        .rdi (rb.readReg64 .rdi + 0#64)).writeReg64 .rcx 0#64) = rb := by
      cases rb with | mk regs rf xmm =>
      cases regs
      simp only [X86Regs.writeReg64, X86Regs.readReg64, RegFile.set, RegFile.get, BitVec.add_zero] at hrcx ⊢
      congr 1; congr 1; exact hrcx.symm
    rw [show 0 * 8 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, hrb]
    have hstep' : X86.Reaches cfg (base + 0x24#64) (X86.codeAt (base + 0x24#64) repMovsqBytes ∗ X86.regsOwn rb)
        (fun pc' => ⌜pc' = base + 0x27#64⌝ ∗ X86.regsOwn rb) := by
      simpa [bv64_add_ofNat] using hstep
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi) .full [] ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc [])
        (step_with_code hc24 hstep'))
    refine X86.Entails.trans (by
        sep_perm :
        _ ⊢ (⌜pc' = base + 0x27#64⌝ ∗
          ((X86.regsOwn rb ∗ X86.ptsTo (rb.readReg64 .rdi) .full [] ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc []) ∗
            X86.codeAt base slice))) ?_
    exact X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)
  | succ q' ih =>
    intro rb srcBs dstOld hrcx hqLt hsrc hdst hdf hdiLim hsiLim
    have hne : rb.readReg64 .rcx ≠ 0#64 := by
      rw [hrcx]; intro h
      have h1 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at h1
      have : q' + 1 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this] at h1; omega
    let sHead := srcBs.take 8
    let sTail := srcBs.drop 8
    let dHead := dstOld.take 8
    let dTail := dstOld.drop 8
    have hsH : sHead.length = 8 := List.length_take_of_le (by omega)
    have hdH : dHead.length = 8 := List.length_take_of_le (by omega)
    let vSrc : BitVec 64 := X86.Obj.word64OfBytesLE sHead 0
    let vDst : BitVec 64 := X86.Obj.word64OfBytesLE dHead 0
    have hsBytes : AsmCore.leBytes64 vSrc = sHead := by
      rcases sHead with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        try (simp at hsH)
      cases rest with
      | cons _ _ => simp at hsH
      | nil => exact leBytes64_word64OfBytesLE b0 b1 b2 b3 b4 b5 b6 b7
    have hdBytes : AsmCore.leBytes64 vDst = dHead := by
      rcases dHead with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        try (simp at hdH)
      cases rest with
      | cons _ _ => simp at hdH
      | nil => exact leBytes64_word64OfBytesLE b0 b1 b2 b3 b4 b5 b6 b7
    have hspDst : X86.ptsTo (rb.readReg64 .rdi) .full dstOld =
        X86.ptsToU64 (rb.readReg64 .rdi) .full vDst ∗
        X86.ptsTo (rb.readReg64 .rdi + 8#64) .full dTail := by
      have h := X86.ptsTo_split (addr := rb.readReg64 .rdi) (q := .full) (bs := dstOld) (k := 8) (by omega) (by omega)
      dsimp only [X86.ptsToU64]; rw [hdBytes]; exact h
    have hspSrc : X86.ptsTo (rb.readReg64 .rsi) qSrc srcBs =
        X86.ptsToU64 (rb.readReg64 .rsi) qSrc vSrc ∗
        X86.ptsTo (rb.readReg64 .rsi + 8#64) qSrc sTail := by
      have h := X86.ptsTo_split (addr := rb.readReg64 .rsi) (q := qSrc) (bs := srcBs) (k := 8) (by omega) (by omega)
      dsimp only [X86.ptsToU64]; rw [hsBytes]; exact h
    have hjoinDst : X86.ptsTo (rb.readReg64 .rdi) .full srcBs =
        X86.ptsToU64 (rb.readReg64 .rdi) .full vSrc ∗
        X86.ptsTo (rb.readReg64 .rdi + 8#64) .full sTail := by
      have h := X86.ptsTo_split (addr := rb.readReg64 .rdi) (q := .full) (bs := srcBs) (k := 8) (by omega) (by omega)
      dsimp only [X86.ptsToU64]; rw [hsBytes]; exact h
    refine X86.Reaches.mono_pre (by rw [hspDst, hspSrc]; exact X86.Entails.rfl) ?_
    have hstep := step_rep_movsq_step (cfg := cfg) (pc := base + 0x24#64) (rb := rb)
      (q := qSrc) (val := vSrc) (oldDst := vDst) (hext _) hdf hne
    have hrcxSub : rb.readReg64 .rcx - 1#64 = BitVec.ofNat 64 q' := by
      rw [hrcx]; bv_omega
    cases q' with
    | zero =>
      -- 1 iteration: exits directly to base + 0x27!
      have hs0 : sTail = [] := List.eq_nil_of_length_eq_zero (by simp [sTail, hsrc])
      have hd0 : dTail = [] := List.eq_nil_of_length_eq_zero (by simp [dTail, hdst])
      have hrbEq : ((rb.writeReg64 .rsi (rb.readReg64 .rsi + 8#64)).writeReg64
          .rdi (rb.readReg64 .rdi + 8#64)).writeReg64 .rcx (rb.readReg64 .rcx - 1#64) =
          ((rb.writeReg64 .rsi (rb.readReg64 .rsi + BitVec.ofNat 64 (1 * 8))).writeReg64
          .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (1 * 8))).writeReg64 .rcx 0#64 := by
        rw [hrcxSub]
      dsimp only at hstep
      rw [hrcxSub, show (BitVec.ofNat 64 0 == 0#64) = true from rfl] at hstep
      simp only [↓reduceIte, bv64_add_ofNat, show BitVec.ofNat 64 (36 + 3) = 0x27#64 from rfl,
        
        show (8#64 : BitVec 64) = BitVec.ofNat 64 (1 * 8) from rfl] at hstep
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi + 8#64) .full dTail ∗
          X86.ptsTo (rb.readReg64 .rsi + 8#64) qSrc sTail) (step_with_code hc24 hstep))
      rw [hs0, hd0, hjoinDst, hspSrc, hs0]
      refine X86.Entails.trans (by
          sep_perm :
          _ ⊢ (⌜pc' = base + 0x27#64⌝ ∗
            ((X86.regsOwn (((rb.writeReg64 .rsi (rb.readReg64 .rsi + BitVec.ofNat 64 (1 * 8))).writeReg64
                .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (1 * 8))).writeReg64 .rcx 0#64) ∗
              (X86.ptsToU64 (rb.readReg64 .rdi) .full vSrc ∗ X86.ptsTo (rb.readReg64 .rdi + 8#64) .full []) ∗
              (X86.ptsToU64 (rb.readReg64 .rsi) qSrc vSrc ∗ X86.ptsTo (rb.readReg64 .rsi + 8#64) qSrc [])) ∗
              X86.codeAt base slice))) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)
    | succ q'' =>
      -- >1 iterations: self-loops to base + 0x24 and applies IH
      have hne' : (BitVec.ofNat 64 (q'' + 1) == 0#64) = false := by
        refine beq_false_of_ne fun h => ?_
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at h1
        have : q'' + 1 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this] at h1; omega
      let rb1 := ((rb.writeReg64 .rsi (rb.readReg64 .rsi + 8#64)).writeReg64
        .rdi (rb.readReg64 .rdi + 8#64)).writeReg64 .rcx (BitVec.ofNat 64 (q'' + 1))
      dsimp only at hstep; rw [hrcxSub, hne'] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      refine step_bind hc24 (by exact hstep) (by sep_perm) ?_
      have hdi8_nat : (rb.readReg64 .rdi + 8#64).toNat = (rb.readReg64 .rdi).toNat + 8 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hsi8_nat : (rb.readReg64 .rsi + 8#64).toNat = (rb.readReg64 .rsi).toNat + 8 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hrec := ih rb1 sTail dTail rfl (by omega) (by simp [sTail, hsrc]; omega) (by simp [dTail, hdst]; omega)
        hdf (by change (rb.readReg64 .rdi + 8#64).toNat + _ ≤ _; rw [hdi8_nat]; omega)
        (by change (rb.readReg64 .rsi + 8#64).toNat + _ ≤ _; rw [hsi8_nat]; omega)
      have hrbFinal :
          (((rb1.writeReg64 .rsi (rb1.readReg64 .rsi + BitVec.ofNat 64 ((q'' + 1) * 8))).writeReg64
            .rdi (rb1.readReg64 .rdi + BitVec.ofNat 64 ((q'' + 1) * 8))).writeReg64 .rcx 0#64) =
          (((rb.writeReg64 .rsi (rb.readReg64 .rsi + BitVec.ofNat 64 ((q'' + 2) * 8))).writeReg64
            .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 ((q'' + 2) * 8))).writeReg64 .rcx 0#64) := by
        have h1 : rb.readReg64 .rsi + 8#64 + BitVec.ofNat 64 ((q'' + 1) * 8) =
            rb.readReg64 .rsi + BitVec.ofNat 64 ((q'' + 2) * 8) := by
          rw [bv64_add_ofNat]; congr 1; bv_omega
        have h2 : rb.readReg64 .rdi + 8#64 + BitVec.ofNat 64 ((q'' + 1) * 8) =
            rb.readReg64 .rdi + BitVec.ofNat 64 ((q'' + 2) * 8) := by
          rw [bv64_add_ofNat]; congr 1; bv_omega
        cases rb with | mk regs rf xmm =>
        cases regs
        simp only [rb1, X86Regs.writeReg64, X86Regs.readReg64, RegFile.set, RegFile.get] at h1 h2 ⊢
        congr 1; congr 1 <;> first | exact h1 | exact h2
      dsimp only [rb1] at hrec ⊢
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsToU64 (rb.readReg64 .rdi) .full vSrc ∗
          X86.ptsToU64 (rb.readReg64 .rsi) qSrc vSrc) hrec)
      rw [hrbFinal, hjoinDst, hspSrc]
      sep_perm

/-- Tail byte-copy loop (`0x2c..0x2f`): copies `r` (`1 ≤ r ≤ 7`) remaining bytes forward. -/
private theorem memcpy_tail_loop {cfg : RunCfg} {base : BitVec 64} {slice : List (BitVec 8)}
    {qSrc : Dfrac}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hc2c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2c#64) [0xa4#8])
    (hc2d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2d#64) [0xff#8, 0xca#8])
    (hc2f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2f#64) [0x75#8, 0xfb#8]) :
    ∀ (r : Nat) (rb : X86Regs) (srcBs dstOld : List (BitVec 8)),
      0 < r → r ≤ 7 →
      rb.readReg64 .rdx = BitVec.ofNat 64 r →
      srcBs.length = r → dstOld.length = r →
      rb.rflags.df = false →
      (rb.readReg64 .rdi).toNat + r ≤ 2 ^ 64 →
      (rb.readReg64 .rsi).toNat + r ≤ 2 ^ 64 →
      X86.Reaches cfg (base + 0x2c#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗
          X86.ptsTo (rb.readReg64 .rdi) .full dstOld ∗
          X86.ptsTo (rb.readReg64 .rsi) qSrc srcBs)
        (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜rb'.readReg64 .rax = rb.readReg64 .rax ∧
             rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
             rb'.rflags.df = false ∧
             (∀ reg ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
               rb'.readReg64 reg = rb.readReg64 reg)⌝ ∗
            X86.regsOwn rb' ∗
            X86.ptsTo (rb.readReg64 .rdi) .full srcBs ∗
            X86.ptsTo (rb.readReg64 .rsi) qSrc srcBs) := by
  intro r
  induction r with
  | zero => intro _ _ _ hpos; omega
  | succ r' ih =>
    intro rb srcBs dstOld _ hle7 hrdx hsrc hdst hdf hdiLim hsiLim
    rcases srcBs with _ | ⟨sb, sRest⟩; · simp at hsrc
    rcases dstOld with _ | ⟨db, dRest⟩; · simp at hdst
    have hsLen : sRest.length = r' := by simpa using hsrc
    have hdLen : dRest.length = r' := by simpa using hdst
    have hspDst : X86.ptsTo (rb.readReg64 .rdi) .full (db :: dRest) =
        X86.ptsTo (rb.readReg64 .rdi) .full [db] ∗ X86.ptsTo (rb.readReg64 .rdi + 1#64) .full dRest := by
      simpa using X86.ptsTo_append (addr := rb.readReg64 .rdi) (q := .full) (bs1 := [db]) (bs2 := dRest) (by simp [hdLen]; omega)
    have hspSrc : X86.ptsTo (rb.readReg64 .rsi) qSrc (sb :: sRest) =
        X86.ptsTo (rb.readReg64 .rsi) qSrc [sb] ∗ X86.ptsTo (rb.readReg64 .rsi + 1#64) qSrc sRest := by
      simpa using X86.ptsTo_append (addr := rb.readReg64 .rsi) (q := qSrc) (bs1 := [sb]) (bs2 := sRest) (by simp [hsLen]; omega)
    have hjoinDst : X86.ptsTo (rb.readReg64 .rdi) .full (sb :: sRest) =
        X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗ X86.ptsTo (rb.readReg64 .rdi + 1#64) .full sRest := by
      simpa using X86.ptsTo_append (addr := rb.readReg64 .rdi) (q := .full) (bs1 := [sb]) (bs2 := sRest) (by simp [hsLen]; omega)
    refine X86.Reaches.mono_pre (by rw [hspDst, hspSrc]; exact X86.Entails.rfl) ?_
    -- 2c: movsb
    let rb1 := (rb.writeReg64 .rsi (rb.readReg64 .rsi + 1#64)).writeReg64 .rdi (rb.readReg64 .rdi + 1#64)
    have hs2c := step_movsb_fwd (cfg := cfg) (pc := base + 0x2c#64) (rb := rb) (q := qSrc)
      (val := sb) (oldDst := db) (hext _) hdf
    refine step_bind hc2c (by simpa [rb1, bv64_add_ofNat] using hs2c) (by sep_perm) ?_
    -- 2d: dec %edx
    let res32 := ((BitVec.ofNat 64 (r' + 1)).truncate 32 - 1#32).zeroExtend 64
    let rf2 :=
      let (_, rf) := computeSub .D32 (((BitVec.ofNat 64 (r' + 1)).truncate 32).zeroExtend 64) 1#64 false rb1.rflags.df
      { rf with cf := rb1.rflags.cf }
    let rb2 := (rb1.writeReg64 .rdx res32).setRFlags rf2
    have hs2d := step_dec_reg32 (cfg := cfg) (pc := base + 0x2d#64) (bs := [0xff#8, 0xca#8])
      (r := .rdx) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    have hrdx1 : rb1.readReg64 .rdx = BitVec.ofNat 64 (r' + 1) := hrdx
    rw [hrdx1] at hs2d
    obtain ⟨rb2', hrb2'⟩ : ∃ x, x = rb2 := ⟨rb2, rfl⟩
    have hs2d' : X86.Reaches cfg (base + 0x2d#64)
        (X86.codeAt (base + 0x2d#64) [0xff#8, 0xca#8] ∗ X86.regsOwn rb1)
        (fun pc' => ⌜pc' = base + 0x2f#64⌝ ∗ X86.regsOwn rb2') := by
      rw [hrb2']; simpa [rb2, res32, rf2, bv64_add_ofNat] using hs2d
    refine step_bind hc2d hs2d' (by sep_perm) ?_
    have hdf2 : rb2'.rflags.df = false := by
      rw [hrb2']; dsimp only [rb2, rf2, computeSub]; exact hdf
    have hrax2 : rb2'.readReg64 .rax = rb.readReg64 .rax := by rw [hrb2']; rfl
    have hrsp2 : rb2'.readReg64 .rsp = rb.readReg64 .rsp := by rw [hrb2']; rfl
    have hcal2 : ∀ reg ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
        rb2'.readReg64 reg = rb.readReg64 reg := by
      intro reg hr; rw [hrb2']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    cases r' with
    | zero =>
      have hjne : evalCond .ne rb2'.rflags = false := by
        have hzf : rb2'.rflags.zf = true := by
          rw [hrb2']; dsimp only [rb2, rf2, computeSub, X86Regs.setRFlags]; rfl
        simp [evalCond, hzf]
      have hs2f : X86.Reaches cfg (base + 0x2f#64)
          (X86.codeAt (base + 0x2f#64) [0x75#8, 0xfb#8] ∗ X86.regsOwn rb2')
          (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗ X86.regsOwn rb2') := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x2f#64) (disp := 0xfffffffffffffffb#64)
          (bs := [0x75#8, 0xfb#8]) (cc := .ne) (rb := rb2')
          (hext _) (by decide) (by decide) (by decide)
        simpa [hjne, bv64_add_ofNat] using h
      cases sRest with
      | cons _ _ => simp at hsLen
      | nil =>
        cases dRest with
        | cons _ _ => simp at hdLen
        | nil =>
          refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
            (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc [sb])
              (step_with_code hc2f hs2f))
          refine X86.Entails.trans (by
              sep_perm :
              _ ⊢ (⌜pc' = base + 0x31#64⌝ ∗
                ((X86.regsOwn rb2' ∗ X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗
                  X86.ptsTo (rb.readReg64 .rsi) qSrc [sb]) ∗ X86.codeAt base slice))) ?_
          refine X86.sepConj_mono_right _ ?_
          refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb2')
          exact X86.pure_sepConj_intro_left ⟨hrax2, hrsp2, hdf2, hcal2⟩ X86.Entails.rfl
    | succ r'' =>
      have hjne : evalCond .ne rb2'.rflags = true := by
        have hzf : rb2'.rflags.zf = false := by
          rw [hrb2']
          have hcases : r'' = 0 ∨ r'' = 1 ∨ r'' = 2 ∨ r'' = 3 ∨ r'' = 4 ∨ r'' = 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only [rb2, rf2, X86Regs.setRFlags, computeSub]; decide)
        simp [evalCond, hzf]
      have hs2f : X86.Reaches cfg (base + 0x2f#64)
          (X86.codeAt (base + 0x2f#64) [0x75#8, 0xfb#8] ∗ X86.regsOwn rb2')
          (fun pc' => ⌜pc' = base + 0x2c#64⌝ ∗ X86.regsOwn rb2') := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x2f#64) (disp := 0xfffffffffffffffb#64)
          (bs := [0x75#8, 0xfb#8]) (cc := .ne) (rb := rb2')
          (hext _) (by decide) (by decide) (by decide)
        have ha : (base + 0x2f#64) + BitVec.ofNat 64 2 + 0xfffffffffffffffb#64 = base + 0x2c#64 := by bv_omega
        dsimp only [List.length_cons, List.length_nil] at h; rw [hjne, ha] at h; exact h
      refine step_bind hc2f hs2f (by sep_perm) ?_
      have hrdi2 : rb2'.readReg64 .rdi = rb.readReg64 .rdi + 1#64 := by rw [hrb2']; rfl
      have hrsi2 : rb2'.readReg64 .rsi = rb.readReg64 .rsi + 1#64 := by rw [hrb2']; rfl
      have hrdx2 : rb2'.readReg64 .rdx = BitVec.ofNat 64 (r'' + 1) := by
        rw [hrb2']
        have hcases : r'' = 0 ∨ r'' = 1 ∨ r'' = 2 ∨ r'' = 3 ∨ r'' = 4 ∨ r'' = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hdi1_nat : (rb.readReg64 .rdi + 1#64).toNat = (rb.readReg64 .rdi).toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hsi1_nat : (rb.readReg64 .rsi + 1#64).toNat = (rb.readReg64 .rsi).toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hrec := ih rb2' sRest dRest (by omega) (by omega) hrdx2 hsLen hdLen hdf2
        (by rw [hrdi2, hdi1_nat]; omega) (by rw [hrsi2, hsi1_nat]; omega)
      rw [hrdi2, hrsi2] at hrec
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc [sb]) hrec)
      refine X86.Entails.trans (by
          sep_perm : _ ⊢ (⌜pc' = base + 0x31#64⌝ ∗
            ((∃ₛ rb' : X86Regs,
              ⌜rb'.readReg64 .rax = rb2'.readReg64 .rax ∧
               rb'.readReg64 .rsp = rb2'.readReg64 .rsp ∧
               rb'.rflags.df = false ∧
               (∀ reg ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
                 rb'.readReg64 reg = rb2'.readReg64 reg)⌝ ∗
              X86.regsOwn rb' ∗
              X86.ptsTo (rb.readReg64 .rdi + 1#64) .full sRest ∗
              X86.ptsTo (rb.readReg64 .rsi + 1#64) qSrc sRest) ∗
            (X86.ptsTo (rb.readReg64 .rdi) .full [sb] ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc [sb])))) ?_
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rb' => ?_
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜rb'.readReg64 .rax = rb2'.readReg64 .rax ∧
                rb'.readReg64 .rsp = rb2'.readReg64 .rsp ∧
                rb'.rflags.df = false ∧
                (∀ reg ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
                  rb'.readReg64 reg = rb2'.readReg64 reg)⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      refine X86.pure_sepConj_intro_left ⟨h1.trans hrax2, h2.trans hrsp2, h3,
          fun reg hr => (h4 reg hr).trans (hcal2 reg hr)⟩ ?_
      rw [hjoinDst, hspSrc]; sep_perm

/-- Verified `memcpy(dst, src, n)` (`memcpyAtom`): copies `srcBs` into disjoint `dst` and returns `dst`. -/
theorem memcpy_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (dst src : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr memcpyAtomId) (CodeAtomLoaded memcpyAtom pl)
      (memcpyFnSpec dst src qSrc srcBs dstOld) := by
  intro rb retAddr cap _ hdf _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr memcpyAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [memcpyFnSpec]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hdstEq, hsrcEq, hlenEq, hdstLen, hdstLim, hsrcLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded memcpyAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 50 → sliceHasNoReloc memcpyAtom.relocs off len = true →
      (memcpyAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
    rw [heq, hsub] at h; exact h
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xf8#8] := by
    have h := hno 0 3 [0x48#8, 0x89#8, 0xf8#8] (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hc03 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x83#8, 0xfa#8, 0x08#8] :=
    hno 3 4 _ (by decide) (by decide) (by decide)
  have hc07 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x72#8, 0x14#8] :=
    hno 7 2 _ (by decide) (by decide) (by decide)
  have hc09 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0xf7#8, 0xc7#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8] :=
    hno 9 6 _ (by decide) (by decide) (by decide)
  have hc0f : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf#64) [0x74#8, 0x0c#8] :=
    hno 0xf 2 _ (by decide) (by decide) (by decide)
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11#64) [0xa4#8] :=
    hno 0x11 1 _ (by decide) (by decide) (by decide)
  have hc12 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x12#64) [0x48#8, 0xff#8, 0xca#8] :=
    hno 0x12 3 _ (by decide) (by decide) (by decide)
  have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x15#64) [0xf7#8, 0xc7#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8] :=
    hno 0x15 6 _ (by decide) (by decide) (by decide)
  have hc1b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1b#64) [0x75#8, 0xf4#8] :=
    hno 0x1b 2 _ (by decide) (by decide) (by decide)
  have hc1d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1d#64) [0x48#8, 0x89#8, 0xd1#8] :=
    hno 0x1d 3 _ (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x20#64) [0x48#8, 0xc1#8, 0xe9#8, 0x03#8] :=
    hno 0x20 4 _ (by decide) (by decide) (by decide)
  have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x24#64) repMovsqBytes :=
    hno 0x24 3 _ (by decide) (by decide) (by decide)
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x27#64) [0x83#8, 0xe2#8, 0x07#8] :=
    hno 0x27 3 _ (by decide) (by decide) (by decide)
  have hc2a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2a#64) [0x74#8, 0x05#8] :=
    hno 0x2a 2 _ (by decide) (by decide) (by decide)
  have hc2c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2c#64) [0xa4#8] :=
    hno 0x2c 1 _ (by decide) (by decide) (by decide)
  have hc2d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2d#64) [0xff#8, 0xca#8] :=
    hno 0x2d 2 _ (by decide) (by decide) (by decide)
  have hc2f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2f#64) [0x75#8, 0xfb#8] :=
    hno 0x2f 2 _ (by decide) (by decide) (by decide)
  have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x31#64) [0xc3#8] :=
    hno 0x31 1 _ (by decide) (by decide) (by decide)
  -- Shared continuation from `0x1d` (`rep movsq` + tail loop + `ret`)
  have hFrom1d : ∀ (rbM : X86Regs) (sM dM : List (BitVec 8)) (dPre sPre : X86.SepProp),
      rbM.readReg64 .rax = dst →
      rbM.readReg64 .rsp = rsp →
      rbM.rflags.df = false →
      (rbM.readReg64 .rdx).toNat = sM.length →
      dM.length = sM.length →
      (rbM.readReg64 .rdi).toNat + sM.length ≤ 2 ^ 64 →
      (rbM.readReg64 .rsi).toNat + sM.length ≤ 2 ^ 64 →
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rbM.readReg64 r = rb.readReg64 r) →
      (dPre ∗ X86.ptsTo (rbM.readReg64 .rdi) .full sM ⊢ X86.ptsTo dst .full srcBs) →
      (sPre ∗ X86.ptsTo (rbM.readReg64 .rsi) qSrc sM ⊢ X86.ptsTo src qSrc srcBs) →
      X86.Reaches cfg (base + 0x1d#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbM ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          dPre ∗ X86.ptsTo (rbM.readReg64 .rdi) .full dM ∗
          sPre ∗ X86.ptsTo (rbM.readReg64 .rsi) qSrc sM)
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
            X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
            ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 dst]⌝ ∗
            X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs) := by
    intro rbM sM dM dPre sPre hraxM hrspM hdfM hrdxM hdMLen hdiMLim hsiMLim hcalM hjoinD hjoinS
    let q := sM.length / 8
    let rem := sM.length % 8
    have hq8 : q * 8 ≤ sM.length := Nat.div_mul_le_self _ _
    have hqrem : q * 8 + rem = sM.length := by omega
    -- 1d: mov %rdx, %rcx
    let rbA := rbM.writeReg64 .rcx (rbM.readReg64 .rdx)
    refine step_bind hc1d (step_mov64_eq (rb := rbM) (rb' := rbA) (dst := .rcx) (src := .rdx) (hext _) (by decide) (by decide)
      (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
    -- 20: shr $3, %rcx
    have hs20 := step_shr_reg64_imm (cfg := cfg) (pc := base + 0x20#64) (cnt := 3#8)
      (bs := [0x48#8, 0xc1#8, 0xe9#8, 0x03#8]) (r := .rcx) (rb := rbA)
      (hext _) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine step_bind_exists_pure hc20 (by simpa [bv64_add_ofNat] using hs20) (by sep_perm)
      fun rbB hB => ?_
    rcases hB with ⟨hregB, hdfB_eq⟩
    have hdfB : rbB.rflags.df = false := hdfB_eq.trans hdfM
    have hrcxB : rbB.readReg64 .rcx = BitVec.ofNat 64 q := by
      rw [hregB]
      change ((rbM.readReg64 .rdx) >>> 3) = BitVec.ofNat 64 q
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      have h8 : (2 ^ 3 : Nat) = 8 := by decide
      rw [h8, hrdxM]
      exact (Nat.mod_eq_of_lt (by have := (rbM.readReg64 .rdx).isLt; omega)).symm
    have hrdiB : rbB.readReg64 .rdi = rbM.readReg64 .rdi := by rw [hregB]; rfl
    have hrsiB : rbB.readReg64 .rsi = rbM.readReg64 .rsi := by rw [hregB]; rfl
    have hrdxB : rbB.readReg64 .rdx = rbM.readReg64 .rdx := by rw [hregB]; rfl
    -- Split sM and dM at q * 8
    have hspDM : X86.ptsTo (rbM.readReg64 .rdi) .full dM =
        X86.ptsTo (rbM.readReg64 .rdi) .full (dM.take (q * 8)) ∗
        X86.ptsTo (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8)) .full (dM.drop (q * 8)) :=
      X86.ptsTo_split (by omega) (by omega)
    have hspSM : X86.ptsTo (rbM.readReg64 .rsi) qSrc sM =
        X86.ptsTo (rbM.readReg64 .rsi) qSrc (sM.take (q * 8)) ∗
        X86.ptsTo (rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8)) qSrc (sM.drop (q * 8)) :=
      X86.ptsTo_split (by omega) (by omega)
    have hjoinDM : X86.ptsTo (rbM.readReg64 .rdi) .full sM =
        X86.ptsTo (rbM.readReg64 .rdi) .full (sM.take (q * 8)) ∗
        X86.ptsTo (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8)) .full (sM.drop (q * 8)) :=
      X86.ptsTo_split (by omega) (by omega)
    refine X86.Reaches.mono_pre (by rw [hspDM, hspSM]; exact X86.Entails.rfl) ?_
    -- 24: rep movsq
    have hmovsq := memcpy_movsq_loop (qSrc := qSrc) hext hc24 q rbB (sM.take (q * 8)) (dM.take (q * 8))
      hrcxB (by have := (rbM.readReg64 .rdx).isLt; omega)
      (List.length_take_of_le hq8) (List.length_take_of_le (by omega)) hdfB
      (by rw [hrdiB]; omega) (by rw [hrsiB]; omega)
    rw [hrdiB, hrsiB] at hmovsq
    let rbC := ((rbB.writeReg64 .rsi (rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8))).writeReg64
      .rdi (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8))).writeReg64 .rcx 0#64
    refine X86.Reaches.trans
      (X86.Reaches.mono_pre (by sep_perm)
        (X86.Reaches.frame
          (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
            dPre ∗ X86.ptsTo (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8)) .full (dM.drop (q * 8)) ∗
            sPre ∗ X86.ptsTo (rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8)) qSrc (sM.drop (q * 8)))
          hmovsq))
      (fun pc1 => ?_)
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc1 = base + 0x27#64⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hpc1 => ?_; subst hpc1
    -- 27: and $7, %edx
    have hs27 := step_and_reg32_imm (cfg := cfg) (pc := base + 0x27#64) (imm := 7#64)
      (bs := [0x83#8, 0xe2#8, 0x07#8]) (r := .rdx) (rb := rbC)
      (hext _) (by decide) (by decide) (by decide)
    refine step_bind_exists_pure hc27 (by simpa [bv64_add_ofNat] using hs27) (by sep_perm)
      fun rbD hagD => ?_
    have hremEq : (((rbC.readReg64 .rdx).truncate 32).zeroExtend 64 &&& (7#64 &&& opSizeMask .D32)) &&& opSizeMask .D32 =
        BitVec.ofNat 64 rem := by
      have hrdxC : rbC.readReg64 .rdx = rbM.readReg64 .rdx := hrdxB
      rw [hrdxC, bv64_mask32_and7, hrdxM]
    have hdfD : rbD.rflags.df = false := by
      have h := agreeExcept_af_df hagD
      change rbD.rflags.df = (computeLogicFlags .D32 _ rbC.rflags.df).1.df at h
      unfold computeLogicFlags at h; exact h.trans hdfB
    have hraxD : rbD.readReg64 .rax = dst := by
      rw [agreeExcept_af_regs hagD]; change rbB.readReg64 .rax = _; rw [hregB]; exact hraxM
    have hrspD : rbD.readReg64 .rsp = rsp := by
      rw [agreeExcept_af_regs hagD]; change rbB.readReg64 .rsp = _; rw [hregB]; exact hrspM
    have hcalD : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rbD.readReg64 r = rb.readReg64 r := by
      intro r hr
      have hm := hcalM r hr
      have hb := hregB r
      rw [agreeExcept_af_regs hagD]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hb.trans hm
    -- 2a: je 31
    by_cases hrem0 : rem = 0
    · -- No tail bytes
      have hje : evalCond .e rbD.rflags = true := by
        have hzf : rbD.rflags.zf = true := by
          rw [agreeExcept_af_zf hagD]; dsimp only [X86Regs.setRFlags]; rw [hremEq, hrem0]; rfl
        simp [evalCond, hzf]
      have hs2a : X86.Reaches cfg (base + 0x2a#64)
          (X86.codeAt (base + 0x2a#64) [0x74#8, 0x05#8] ∗ X86.regsOwn rbD)
          (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗ X86.regsOwn rbD) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x2a#64) (disp := 5#64)
          (bs := [0x74#8, 0x05#8]) (cc := .e) (rb := rbD)
          (hext _) (by decide) (by decide) (by decide)
        simpa [hje, bv64_add_ofNat] using h
      refine step_bind hc2a hs2a (by sep_perm) ?_
      -- 31: ret
      let rbOut := rbD.writeReg64 .rsp (rsp + 8#64)
      have hs31 : X86.Reaches cfg (base + 0x31#64)
          (X86.codeAt (base + 0x31#64) [0xc3#8] ∗ X86.regsOwn rbD ∗ X86.retSlot rsp retAddr)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
        have h := step_ret (cfg := cfg) (pc := base + 0x31#64) (retAddr := retAddr) (rb := rbD)
          (q := .full) (hext _)
        dsimp only [X86.retSlot]; rw [hrspD] at h; exact h
      have hsDrop : sM.drop (q * 8) = [] := List.eq_nil_of_length_eq_zero (by simp; omega)
      have hdDrop : dM.drop (q * 8) = [] := List.eq_nil_of_length_eq_zero (by simp; omega)
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame
          (X86.stackBytes rsp cap ∗ dPre ∗ X86.ptsTo (rbM.readReg64 .rdi) .full (sM.take (q * 8)) ∗
            X86.ptsTo (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8)) .full (dM.drop (q * 8)) ∗
            sPre ∗ X86.ptsTo (rbM.readReg64 .rsi) qSrc (sM.take (q * 8)) ∗
            X86.ptsTo (rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8)) qSrc (sM.drop (q * 8)))
          (step_with_code hc31 hs31))
      have hpres : SysvPreserved sysv6Cc rb rbOut :=
        sysvPreserved_of_same_calleeSaved rfl (hdfD.trans hdf.symm)
          (hcalD .rbx (by simp)) (hcalD .rbp (by simp)) (hcalD .r12 (by simp))
          (hcalD .r13 (by simp)) (hcalD .r14 (by simp)) (hcalD .r15 (by simp))
      have hrets : readCallConvRets sysv6Cc rbOut = [.int .w64 dst] := by
        rw [readCallConvRets_sysv6]; change [Val.int .w64 (rbD.readReg64 .rax)] = _; rw [hraxD]
      refine X86.Entails.trans (by
          rw [hdDrop, hsDrop]
          sep_perm :
          _ ⊢ (⌜pc' = retAddr⌝ ∗
            ((X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
              (dPre ∗ (X86.ptsTo (rbM.readReg64 .rdi) .full (sM.take (q * 8)) ∗
                X86.ptsTo (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8)) .full [])) ∗
              (sPre ∗ (X86.ptsTo (rbM.readReg64 .rsi) qSrc (sM.take (q * 8)) ∗
                X86.ptsTo (rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8)) qSrc []))) ∗
              X86.codeAt base slice))) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      refine X86.pure_sepConj_intro_left hpres ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      refine X86.pure_sepConj_intro_left hrets ?_
      rw [← hsDrop, ← hjoinDM, ← hspSM]
      exact X86.sepConj_mono hjoinD hjoinS
    · -- 1 ≤ rem ≤ 7 tail bytes -> run `memcpy_tail_loop` then `ret`
      have hje : evalCond .e rbD.rflags = false := by
        have hzf : rbD.rflags.zf = false := by
          rw [agreeExcept_af_zf hagD]; dsimp only [X86Regs.setRFlags]; rw [hremEq]
          have hcases : rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 := by omega
          rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> rfl
        simp [evalCond, hzf]
      have hs2a : X86.Reaches cfg (base + 0x2a#64)
          (X86.codeAt (base + 0x2a#64) [0x74#8, 0x05#8] ∗ X86.regsOwn rbD)
          (fun pc' => ⌜pc' = base + 0x2c#64⌝ ∗ X86.regsOwn rbD) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x2a#64) (disp := 5#64)
          (bs := [0x74#8, 0x05#8]) (cc := .e) (rb := rbD)
          (hext _) (by decide) (by decide) (by decide)
        simpa [hje, bv64_add_ofNat] using h
      refine step_bind hc2a hs2a (by sep_perm) ?_
      have hrdiD : rbD.readReg64 .rdi = rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8) := by
        rw [agreeExcept_af_regs hagD]; rfl
      have hrsiD : rbD.readReg64 .rsi = rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8) := by
        rw [agreeExcept_af_regs hagD]; rfl
      have hrdxD : rbD.readReg64 .rdx = BitVec.ofNat 64 rem := by
        rw [agreeExcept_af_regs hagD]; exact hremEq
      have hdiQ_nat : (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8)).toNat = (rbM.readReg64 .rdi).toNat + q * 8 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hsiQ_nat : (rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8)).toNat = (rbM.readReg64 .rsi).toNat + q * 8 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have htail := memcpy_tail_loop (qSrc := qSrc) hext hc2c hc2d hc2f rem rbD (sM.drop (q * 8)) (dM.drop (q * 8))
        (by omega) (by omega) hrdxD (by simp; omega) (by simp; omega) hdfD
        (by rw [hrdiD, hdiQ_nat]; omega) (by rw [hrsiD, hsiQ_nat]; omega)
      rw [hrdiD, hrsiD] at htail
      refine X86.Reaches.trans
        (X86.Reaches.mono_pre (by sep_perm)
          (X86.Reaches.frame
            (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
              dPre ∗ X86.ptsTo (rbM.readReg64 .rdi) .full (sM.take (q * 8)) ∗
              sPre ∗ X86.ptsTo (rbM.readReg64 .rsi) qSrc (sM.take (q * 8)))
            htail))
        (fun pc1 => ?_)
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc1 = base + 0x31#64⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hpc1 => ?_; subst hpc1
      refine X86.Reaches.mono_pre (by
          sep_perm : _ ⊢ ((∃ₛ rbE : X86Regs,
            ⌜rbE.readReg64 .rax = rbD.readReg64 .rax ∧
             rbE.readReg64 .rsp = rbD.readReg64 .rsp ∧
             rbE.rflags.df = false ∧
             (∀ reg ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
               rbE.readReg64 reg = rbD.readReg64 reg)⌝ ∗
            X86.regsOwn rbE ∗
            X86.ptsTo (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8)) .full (sM.drop (q * 8)) ∗
            X86.ptsTo (rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8)) qSrc (sM.drop (q * 8))) ∗ _)) ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.Reaches.exists_left fun rbE => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ (⌜rbE.readReg64 .rax = rbD.readReg64 .rax ∧
                rbE.readReg64 .rsp = rbD.readReg64 .rsp ∧
                rbE.rflags.df = false ∧
                (∀ reg ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
                  rbE.readReg64 reg = rbD.readReg64 reg)⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun ⟨hraxE, hrspE, hdfE, hcalE⟩ => ?_
      let rbOut := rbE.writeReg64 .rsp (rsp + 8#64)
      have hs31 : X86.Reaches cfg (base + 0x31#64)
          (X86.codeAt (base + 0x31#64) [0xc3#8] ∗ X86.regsOwn rbE ∗ X86.retSlot rsp retAddr)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
        have h := step_ret (cfg := cfg) (pc := base + 0x31#64) (retAddr := retAddr) (rb := rbE)
          (q := .full) (hext _)
        dsimp only [X86.retSlot]; rw [hrspE, hrspD] at h; exact h
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame
          (X86.stackBytes rsp cap ∗ dPre ∗ X86.ptsTo (rbM.readReg64 .rdi) .full (sM.take (q * 8)) ∗
            X86.ptsTo (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8)) .full (sM.drop (q * 8)) ∗
            sPre ∗ X86.ptsTo (rbM.readReg64 .rsi) qSrc (sM.take (q * 8)) ∗
            X86.ptsTo (rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8)) qSrc (sM.drop (q * 8)))
          (step_with_code hc31 hs31))
      have hpres : SysvPreserved sysv6Cc rb rbOut :=
        sysvPreserved_of_same_calleeSaved rfl (hdfE.trans hdf.symm)
          ((hcalE .rbx (by simp)).trans (hcalD .rbx (by simp)))
          ((hcalE .rbp (by simp)).trans (hcalD .rbp (by simp)))
          ((hcalE .r12 (by simp)).trans (hcalD .r12 (by simp)))
          ((hcalE .r13 (by simp)).trans (hcalD .r13 (by simp)))
          ((hcalE .r14 (by simp)).trans (hcalD .r14 (by simp)))
          ((hcalE .r15 (by simp)).trans (hcalD .r15 (by simp)))
      have hrets : readCallConvRets sysv6Cc rbOut = [.int .w64 dst] := by
        rw [readCallConvRets_sysv6]; change [Val.int .w64 (rbE.readReg64 .rax)] = _; rw [hraxE, hraxD]
      refine X86.Entails.trans (by
          sep_perm :
          _ ⊢ (⌜pc' = retAddr⌝ ∗
            ((X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
              (dPre ∗ (X86.ptsTo (rbM.readReg64 .rdi) .full (sM.take (q * 8)) ∗
                X86.ptsTo (rbM.readReg64 .rdi + BitVec.ofNat 64 (q * 8)) .full (sM.drop (q * 8)))) ∗
              (sPre ∗ (X86.ptsTo (rbM.readReg64 .rsi) qSrc (sM.take (q * 8)) ∗
                X86.ptsTo (rbM.readReg64 .rsi + BitVec.ofNat 64 (q * 8)) qSrc (sM.drop (q * 8))))) ∗
              X86.codeAt base slice))) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      refine X86.pure_sepConj_intro_left hpres ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      refine X86.pure_sepConj_intro_left hrets ?_
      rw [← hjoinDM, ← hspSM]
      exact X86.sepConj_mono hjoinD hjoinS
  -- 00: mov %rdi, %rax
  let rb1 := rb.writeReg64 .rax dst
  refine step_bind hc00 (step_mov64_eq (rb := rb) (rb' := rb1) (dst := .rax) (src := .rdi) (hext _) (by decide) (by decide)
    (by decide) rfl hdstEq rfl) (by sep_perm) ?_
  -- 03: cmp $8, %rdx
  let rf2 := (computeSub .Q64 (rb1.readReg64 .rdx) 8#64 false rb1.rflags.df).2
  let rb2 := rb1.setRFlags rf2
  have hs03 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64) [0x48#8, 0x83#8, 0xfa#8, 0x08#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 3#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xfa#8, 0x08#8]) (r := .rdx) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    simpa [rb2, rf2, bv64_add_ofNat] using h
  refine step_bind hc03 hs03 (by sep_perm) ?_
  have hdf2 : rb2.rflags.df = false := by
    change (computeSub .Q64 (rb.readReg64 .rdx) 8#64 false rb1.rflags.df).2.df = false
    unfold computeSub; exact hdf
  -- 07: jb 1d
  by_cases hlt8 : srcBs.length < 8
  · -- Small copy (< 8 bytes): jump straight to 0x1d
    have hjb : evalCond .b rb2.rflags = true := by
      change evalCond .b (computeSub .Q64 (rb.readReg64 .rdx) 8#64 false rb1.rflags.df).2 = true
      rw [evalCond_jb_subFlags]
      exact decide_eq_true (by rw [BitVec.lt_def, hlenEq]; exact hlt8)
    have hs07 : X86.Reaches cfg (base + 7#64)
        (X86.codeAt (base + 7#64) [0x72#8, 0x14#8] ∗ X86.regsOwn rb2)
        (fun pc' => ⌜pc' = base + 0x1d#64⌝ ∗ X86.regsOwn rb2) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 7#64) (disp := 0x14#64)
        (bs := [0x72#8, 0x14#8]) (cc := .b) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      simpa [hjb, bv64_add_ofNat] using h
    refine step_bind hc07 hs07 (by sep_perm) ?_
    have hgo := hFrom1d rb2 srcBs dstOld X86.emp X86.emp rfl rfl hdf2 hlenEq hdstLen
      (by change (rb.readReg64 .rdi).toNat + _ ≤ _; rw [hdstEq]; exact hdstLim)
      (by change (rb.readReg64 .rsi).toNat + _ ≤ _; rw [hsrcEq]; exact hsrcLim)
      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by change X86.emp ∗ X86.ptsTo (rb.readReg64 .rdi) .full srcBs ⊢ _; rw [hdstEq, X86.emp_sepConj]; exact X86.Entails.rfl)
      (by change X86.emp ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc srcBs ⊢ _; rw [hsrcEq, X86.emp_sepConj]; exact X86.Entails.rfl)
    refine X86.Reaches.mono_pre (by
        change _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes rsp cap ∗ X86.emp ∗ X86.ptsTo (rb.readReg64 .rdi) .full dstOld ∗
          X86.emp ∗ X86.ptsTo (rb.readReg64 .rsi) qSrc srcBs)
        rw [hdstEq, hsrcEq, X86.emp_sepConj, X86.emp_sepConj]
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp retAddr ∗
              X86.stackBytes rsp cap ∗ X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs) ∗ _)) ?_
        exact X86.sepConj_elim_left _ _) hgo
  · -- Large copy (≥ 8 bytes): test $7, %edi
    have hjb : evalCond .b rb2.rflags = false := by
      change evalCond .b (computeSub .Q64 (rb.readReg64 .rdx) 8#64 false rb1.rflags.df).2 = false
      rw [evalCond_jb_subFlags]
      exact decide_eq_false (by rw [BitVec.lt_def, hlenEq]; simp only [BitVec.toNat_ofNat]; omega)
    have hs07 : X86.Reaches cfg (base + 7#64)
        (X86.codeAt (base + 7#64) [0x72#8, 0x14#8] ∗ X86.regsOwn rb2)
        (fun pc' => ⌜pc' = base + 9#64⌝ ∗ X86.regsOwn rb2) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 7#64) (disp := 0x14#64)
        (bs := [0x72#8, 0x14#8]) (cc := .b) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      simpa [hjb, bv64_add_ofNat] using h
    refine step_bind hc07 hs07 (by sep_perm) ?_
    -- 09: test $7, %edi
    have hrdi2 : rb2.readReg64 .rdi = dst := hdstEq
    have hs09 := step_test_reg32_imm (cfg := cfg) (pc := base + 9#64) (imm := 7#64)
      (bs := [0xf7#8, 0xc7#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rdi) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrdi2] at hs09
    refine step_bind_exists_pure hc09 (by simpa [bv64_add_ofNat] using hs09) (by sep_perm)
      fun rb3 hag3 => ?_
    have hdf3 : rb3.rflags.df = false := by
      have h := agreeExcept_af_df hag3
      change rb3.rflags.df = (computeLogicFlags .D32 _ rb2.rflags.df).1.df at h
      unfold computeLogicFlags at h; exact h.trans hdf2
    have hmod7 : ((dst.truncate 32).zeroExtend 64 &&& (7#64 &&& opSizeMask .D32)) &&& opSizeMask .D32 =
        BitVec.ofNat 64 (dst.toNat % 8) := bv64_mask32_and7 dst
    have hrdi3 : rb3.readReg64 .rdi = dst := (agreeExcept_af_regs hag3 .rdi).trans hrdi2
    have hrsi3 : rb3.readReg64 .rsi = src := (agreeExcept_af_regs hag3 .rsi).trans hsrcEq
    have hrdx3 : rb3.readReg64 .rdx = rb.readReg64 .rdx := agreeExcept_af_regs hag3 .rdx
    have hrax3 : rb3.readReg64 .rax = dst := agreeExcept_af_regs hag3 .rax
    have hrsp3 : rb3.readReg64 .rsp = rsp := agreeExcept_af_regs hag3 .rsp
    have hcal3 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb3.readReg64 r = rb.readReg64 r := by
      intro r hr; rw [agreeExcept_af_regs hag3]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    -- 0f: je 1d
    by_cases hmod0 : dst.toNat % 8 = 0
    · -- Already 8-byte aligned -> jump to 0x1d
      have hje : evalCond .e rb3.rflags = true := by
        have hzf : rb3.rflags.zf = true := by
          rw [agreeExcept_af_zf hag3]; dsimp only [X86Regs.setRFlags]; rw [hmod7, hmod0]; rfl
        simp [evalCond, hzf]
      have hs0f : X86.Reaches cfg (base + 0xf#64)
          (X86.codeAt (base + 0xf#64) [0x74#8, 0x0c#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x1d#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0xf#64) (disp := 0xc#64)
          (bs := [0x74#8, 0x0c#8]) (cc := .e) (rb := rb3)
          (hext _) (by decide) (by decide) (by decide)
        simpa [hje, bv64_add_ofNat] using h
      refine step_bind hc0f hs0f (by sep_perm) ?_
      have hgo := hFrom1d rb3 srcBs dstOld X86.emp X86.emp hrax3 hrsp3 hdf3 (by rw [hrdx3]; exact hlenEq) hdstLen
        (by rw [hrdi3]; exact hdstLim) (by rw [hrsi3]; exact hsrcLim) hcal3
        (by rw [hrdi3, X86.emp_sepConj]; exact X86.Entails.rfl)
        (by rw [hrsi3, X86.emp_sepConj]; exact X86.Entails.rfl)
      rw [hrdi3, hrsi3, X86.emp_sepConj, X86.emp_sepConj] at hgo
      refine X86.Reaches.mono_pre (by
          refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr ∗
                X86.stackBytes rsp cap ∗ X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs) ∗ _)) ?_
          exact X86.sepConj_elim_left _ _) hgo
    · -- Misaligned: run `memcpy_align_loop` for k = 8 - dst % 8 bytes, then `hFrom1d`
      have hje : evalCond .e rb3.rflags = false := by
        have hzf : rb3.rflags.zf = false := by
          rw [agreeExcept_af_zf hag3]; dsimp only [X86Regs.setRFlags]; rw [hmod7]
          have hcases : dst.toNat % 8 = 1 ∨ dst.toNat % 8 = 2 ∨ dst.toNat % 8 = 3 ∨
              dst.toNat % 8 = 4 ∨ dst.toNat % 8 = 5 ∨ dst.toNat % 8 = 6 ∨ dst.toNat % 8 = 7 := by omega
          rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> rfl
        simp [evalCond, hzf]
      have hs0f : X86.Reaches cfg (base + 0xf#64)
          (X86.codeAt (base + 0xf#64) [0x74#8, 0x0c#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x11#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0xf#64) (disp := 0xc#64)
          (bs := [0x74#8, 0x0c#8]) (cc := .e) (rb := rb3)
          (hext _) (by decide) (by decide) (by decide)
        simpa [hje, bv64_add_ofNat] using h
      refine step_bind hc0f hs0f (by sep_perm) ?_
      let k := 8 - dst.toNat % 8
      have hkPos : 0 < k := by omega
      have hkLe7 : k ≤ 7 := by omega
      have hkLeLen : k ≤ srcBs.length := by omega
      have hspD : X86.ptsTo dst .full dstOld =
          X86.ptsTo dst .full (dstOld.take k) ∗ X86.ptsTo (dst + BitVec.ofNat 64 k) .full (dstOld.drop k) :=
        X86.ptsTo_split (by omega) (by omega)
      have hspS : X86.ptsTo src qSrc srcBs =
          X86.ptsTo src qSrc (srcBs.take k) ∗ X86.ptsTo (src + BitVec.ofNat 64 k) qSrc (srcBs.drop k) :=
        X86.ptsTo_split (by omega) (by omega)
      have hjoinD : X86.ptsTo dst .full srcBs =
          X86.ptsTo dst .full (srcBs.take k) ∗ X86.ptsTo (dst + BitVec.ofNat 64 k) .full (srcBs.drop k) :=
        X86.ptsTo_split (by omega) (by omega)
      refine X86.Reaches.mono_pre (by rw [hspD, hspS]; exact X86.Entails.rfl) ?_
      have halign := memcpy_align_loop (qSrc := qSrc) hext hc11 hc12 hc15 hc1b k rb3 (srcBs.take k) (dstOld.take k)
        hkPos hkLe7 (List.length_take_of_le hkLeLen) (List.length_take_of_le (by omega)) hdf3
        (by rw [hrdx3, hlenEq]; omega) (by rw [hrdi3]; omega)
        (by rw [hrdi3]; omega) (by rw [hrsi3]; omega)
      rw [hrdi3, hrsi3] at halign
      refine X86.Reaches.trans
        (X86.Reaches.mono_pre (by sep_perm)
          (X86.Reaches.frame
            (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
              X86.ptsTo (dst + BitVec.ofNat 64 k) .full (dstOld.drop k) ∗
              X86.ptsTo (src + BitVec.ofNat 64 k) qSrc (srcBs.drop k))
            halign))
        (fun pc1 => ?_)
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc1 = base + 0x1d#64⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hpc1 => ?_; subst hpc1
      refine X86.Reaches.mono_pre (by
          sep_perm : _ ⊢ ((∃ₛ rb4 : X86Regs,
            ⌜rb4.readReg64 .rdi = dst + BitVec.ofNat 64 k ∧
             rb4.readReg64 .rsi = src + BitVec.ofNat 64 k ∧
             rb4.readReg64 .rdx = rb3.readReg64 .rdx - BitVec.ofNat 64 k ∧
             rb4.readReg64 .rax = rb3.readReg64 .rax ∧
             rb4.readReg64 .rsp = rb3.readReg64 .rsp ∧
             rb4.rflags.df = false ∧
             (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
               rb4.readReg64 r = rb3.readReg64 r)⌝ ∗
            X86.regsOwn rb4 ∗
            X86.ptsTo dst .full (srcBs.take k) ∗
            X86.ptsTo src qSrc (srcBs.take k)) ∗ _)) ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.Reaches.exists_left fun rb4 => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ (⌜rb4.readReg64 .rdi = dst + BitVec.ofNat 64 k ∧
                rb4.readReg64 .rsi = src + BitVec.ofNat 64 k ∧
                rb4.readReg64 .rdx = rb3.readReg64 .rdx - BitVec.ofNat 64 k ∧
                rb4.readReg64 .rax = rb3.readReg64 .rax ∧
                rb4.readReg64 .rsp = rb3.readReg64 .rsp ∧
                rb4.rflags.df = false ∧
                (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
                  rb4.readReg64 r = rb3.readReg64 r)⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun ⟨hrdi4, hrsi4, hrdx4, hrax4, hrsp4, hdf4, hcal4⟩ => ?_
      have hdi4_nat : (dst + BitVec.ofNat 64 k).toNat = dst.toNat + k := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hsi4_nat : (src + BitVec.ofNat 64 k).toNat = src.toNat + k := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hrdx4_nat : (rb4.readReg64 .rdx).toNat = (srcBs.drop k).length := by
        rw [hrdx4, hrdx3, bv64_toNat_sub_of_le (by rw [hlenEq]; omega), hlenEq]; simp
      have hgo := hFrom1d rb4 (srcBs.drop k) (dstOld.drop k)
        (X86.ptsTo dst .full (srcBs.take k)) (X86.ptsTo src qSrc (srcBs.take k))
        (hrax4.trans hrax3) (hrsp4.trans hrsp3) hdf4 hrdx4_nat (by simp [hdstLen])
        (by rw [hrdi4, hdi4_nat]; simp; omega) (by rw [hrsi4, hsi4_nat]; simp; omega)
        (fun r hr => (hcal4 r hr).trans (hcal3 r hr))
        (by rw [hrdi4, ← hjoinD]; exact X86.Entails.rfl)
        (by rw [hrsi4, ← hspS]; exact X86.Entails.rfl)
      rw [hrdi4, hrsi4] at hgo
      refine X86.Reaches.mono_pre (by sep_perm) hgo

/-- Uninitialized-destination `memcpy(dst, src, n)` derived via `materialize_uninit`. -/
theorem memcpy_uninit_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (dst src : BitVec 64) (qSrc : Dfrac) (srcBs : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr memcpyAtomId) (CodeAtomLoaded memcpyAtom pl)
      (memcpyUninitFnSpec dst src qSrc srcBs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [memcpyUninitFnSpec]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hd, hs, hlen, hdLim, hsLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToUninit dst srcBs.length ∗ _)) ?_
  refine X86.Reaches.materialize_uninit dst srcBs.length fun dstOld hdstLen => ?_
  have h := memcpy_fnSpecAt (pl := pl) dst src qSrc srcBs dstOld hprog rb retAddr cap halign hdf hcap
  dsimp only [memcpyFnSpec] at h
  rw [readCallConvArgs_sysv6] at h; dsimp only [] at h
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (CodeAtomLoaded memcpyAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
            X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs)) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (⟨hd, hs, hlen, hdstLen, hdLim, hsLim⟩ :
          rb.readReg64 .rdi = dst ∧ rb.readReg64 .rsi = src ∧
          (rb.readReg64 .rdx).toNat = srcBs.length ∧ dstOld.length = srcBs.length ∧
          dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64)
        X86.Entails.rfl) ?_
      sep_perm) h

/-! ## 4. `memmove` (`memmoveAtom`) -/

/-- Backward `rep movsb` loop (`0x1d`, `df = true`): copies `n` bytes from `[rsi - (n-1) .. rsi]`
    to `[rdi - (n-1) .. rdi]`, decrementing `rdi` and `rsi` by `n` and `rcx` to `0`. -/
private theorem memmove_bwd_loop {cfg : RunCfg} {base : BitVec 64} {slice : List (BitVec 8)}
    {qSrc : Dfrac}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hc1d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1d#64) [0xf3#8, 0xa4#8]) :
    ∀ (n : Nat) (dstBase srcBase : BitVec 64) (rb : X86Regs) (srcBs dstOld : List (BitVec 8)),
      n < 2 ^ 64 →
      rb.readReg64 .rcx = BitVec.ofNat 64 n →
      rb.readReg64 .rdi = dstBase + BitVec.ofNat 64 n - 1#64 →
      rb.readReg64 .rsi = srcBase + BitVec.ofNat 64 n - 1#64 →
      srcBs.length = n → dstOld.length = n →
      rb.rflags.df = true →
      dstBase.toNat + n ≤ 2 ^ 64 → srcBase.toNat + n ≤ 2 ^ 64 →
      X86.Reaches cfg (base + 0x1d#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗
          X86.ptsTo dstBase .full dstOld ∗ X86.ptsTo srcBase qSrc srcBs)
        (fun pc' => ⌜pc' = base + 0x1f#64⌝ ∗
          X86.regsOwn (((rb.writeReg64 .rsi (srcBase - 1#64)).writeReg64
            .rdi (dstBase - 1#64)).writeReg64 .rcx 0#64) ∗
          X86.ptsTo dstBase .full srcBs ∗ X86.ptsTo srcBase qSrc srcBs) := by
  intro n
  induction n with
  | zero =>
    intro dstBase srcBase rb srcBs dstOld _ hrcx hrdi hrsi hsrc hdst _ _ _
    have hs : srcBs = [] := List.eq_nil_of_length_eq_zero hsrc
    have hd : dstOld = [] := List.eq_nil_of_length_eq_zero hdst
    subst hs; subst hd
    have hstep := step_rep_movsb_zero (cfg := cfg) (pc := base + 0x1d#64) (rb := rb) (hext _) hrcx
    have hrdi0 : rb.readReg64 .rdi = dstBase - 1#64 := by simpa using hrdi
    have hrsi0 : rb.readReg64 .rsi = srcBase - 1#64 := by simpa using hrsi
    have hrb : (((rb.writeReg64 .rsi (srcBase - 1#64)).writeReg64
        .rdi (dstBase - 1#64)).writeReg64 .rcx 0#64) = rb := by
      cases rb with | mk regs rf xmm =>
      cases regs
      simp only [X86Regs.writeReg64, X86Regs.readReg64, RegFile.set, RegFile.get] at hrcx hrdi0 hrsi0 ⊢
      congr 1; congr 1 <;> first | exact hrcx.symm | exact hrdi0.symm | exact hrsi0.symm
    rw [hrb]
    have hstep' : X86.Reaches cfg (base + 0x1d#64) (X86.codeAt (base + 0x1d#64) [0xf3#8, 0xa4#8] ∗ X86.regsOwn rb)
        (fun pc' => ⌜pc' = base + 0x1f#64⌝ ∗ X86.regsOwn rb) := by
      simpa [bv64_add_ofNat] using hstep
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame (X86.ptsTo dstBase .full [] ∗ X86.ptsTo srcBase qSrc [])
        (step_with_code hc1d hstep'))
    refine X86.Entails.trans (by
        sep_perm :
        _ ⊢ (⌜pc' = base + 0x1f#64⌝ ∗
          ((X86.regsOwn rb ∗ X86.ptsTo dstBase .full [] ∗ X86.ptsTo srcBase qSrc []) ∗ X86.codeAt base slice))) ?_
    exact X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)
  | succ n' ih =>
    intro dstBase srcBase rb srcBs dstOld hnLt hrcx hrdi hrsi hsrc hdst hdf hdiLim hsiLim
    have hne : rb.readReg64 .rcx ≠ 0#64 := by
      rw [hrcx]; intro h
      have h1 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt hnLt] at h1; omega
    let sPre := srcBs.take n'
    let dPre := dstOld.take n'
    let sLast := srcBs[n']'(by omega)
    let dLast := dstOld[n']'(by omega)
    have hsLast : srcBs.drop n' = [sLast] := by
      have h1 : (srcBs.drop n').length = 1 := by simp [hsrc]
      rcases h2 : srcBs.drop n' with _ | ⟨x, rest⟩; · simp [h2] at h1
      cases rest with
      | cons _ _ => simp [h2] at h1
      | nil =>
      have hx : x = sLast := by
        have h0 := congrArg (·[0]?) h2
        simp [List.getElem?_drop, show n' < srcBs.length by omega] at h0
        exact h0.symm
      rw [hx]
    have hdLast : dstOld.drop n' = [dLast] := by
      have h1 : (dstOld.drop n').length = 1 := by simp [hdst]
      rcases h2 : dstOld.drop n' with _ | ⟨x, rest⟩; · simp [h2] at h1
      cases rest with
      | cons _ _ => simp [h2] at h1
      | nil =>
      have hx : x = dLast := by
        have h0 := congrArg (·[0]?) h2
        simp [List.getElem?_drop, show n' < dstOld.length by omega] at h0
        exact h0.symm
      rw [hx]
    have hspD : X86.ptsTo dstBase .full dstOld =
        X86.ptsTo dstBase .full dPre ∗ X86.ptsTo (dstBase + BitVec.ofNat 64 n') .full [dLast] := by
      have h := X86.ptsTo_split (addr := dstBase) (q := .full) (bs := dstOld) (k := n') (by omega) (by omega)
      rw [hdLast] at h; exact h
    have hspS : X86.ptsTo srcBase qSrc srcBs =
        X86.ptsTo srcBase qSrc sPre ∗ X86.ptsTo (srcBase + BitVec.ofNat 64 n') qSrc [sLast] := by
      have h := X86.ptsTo_split (addr := srcBase) (q := qSrc) (bs := srcBs) (k := n') (by omega) (by omega)
      rw [hsLast] at h; exact h
    have hjoinD : X86.ptsTo dstBase .full srcBs =
        X86.ptsTo dstBase .full sPre ∗ X86.ptsTo (dstBase + BitVec.ofNat 64 n') .full [sLast] := by
      have h := X86.ptsTo_split (addr := dstBase) (q := .full) (bs := srcBs) (k := n') (by omega) (by omega)
      rw [hsLast] at h; exact h
    have hrdiEq : rb.readReg64 .rdi = dstBase + BitVec.ofNat 64 n' := by
      rw [hrdi]; bv_omega
    have hrsiEq : rb.readReg64 .rsi = srcBase + BitVec.ofNat 64 n' := by
      rw [hrsi]; bv_omega
    have hrcxSub : rb.readReg64 .rcx - 1#64 = BitVec.ofNat 64 n' := by
      rw [hrcx]; bv_omega
    refine X86.Reaches.mono_pre (by rw [hspD, hspS]; exact X86.Entails.rfl) ?_
    have hstep := step_rep_movsb_bwd_step (cfg := cfg) (pc := base + 0x1d#64) (rb := rb)
      (q := qSrc) (val := sLast) (oldDst := dLast) (hext _) hdf hne
    dsimp only at hstep; rw [hrdiEq, hrsiEq, hrcxSub] at hstep
    cases n' with
    | zero =>
      have hs0 : sPre = [] := List.eq_nil_of_length_eq_zero (by simp [sPre])
      have hd0 : dPre = [] := List.eq_nil_of_length_eq_zero (by simp [dPre])
      rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl] at hstep
      simp only [↓reduceIte, bv64_add_ofNat, BitVec.add_zero,
        show BitVec.ofNat 64 (29 + 2) = 0x1f#64 from rfl,
        ] at hstep
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsTo dstBase .full dPre ∗ X86.ptsTo srcBase qSrc sPre)
          (step_with_code hc1d hstep))
      rw [hs0, hd0, hjoinD, hspS, hs0]
      simp only [BitVec.add_zero]
      refine X86.Entails.trans (by
          sep_perm :
          _ ⊢ (⌜pc' = base + 0x1f#64⌝ ∗
            ((X86.regsOwn (((rb.writeReg64 .rsi (srcBase - 1#64)).writeReg64
                .rdi (dstBase - 1#64)).writeReg64 .rcx 0#64) ∗
              (X86.ptsTo dstBase .full [] ∗ X86.ptsTo dstBase .full [sLast]) ∗
              (X86.ptsTo srcBase qSrc [] ∗ X86.ptsTo srcBase qSrc [sLast])) ∗ X86.codeAt base slice))) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)
    | succ n'' =>
      have hne' : (BitVec.ofNat 64 (n'' + 1) == 0#64) = false := by
        refine beq_false_of_ne fun h => ?_
        have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h1
        rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      rw [hne'] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      let rb1 := ((rb.writeReg64 .rsi (srcBase + BitVec.ofNat 64 (n'' + 1) - 1#64)).writeReg64
        .rdi (dstBase + BitVec.ofNat 64 (n'' + 1) - 1#64)).writeReg64 .rcx (BitVec.ofNat 64 (n'' + 1))
      refine step_bind hc1d (by exact hstep) (by sep_perm) ?_
      have hrec := ih dstBase srcBase rb1 sPre dPre (by omega) rfl rfl rfl
        (List.length_take_of_le (by omega)) (List.length_take_of_le (by omega)) hdf (by omega) (by omega)
      have hrbFinal :
          (((rb1.writeReg64 .rsi (srcBase - 1#64)).writeReg64
            .rdi (dstBase - 1#64)).writeReg64 .rcx 0#64) =
          (((rb.writeReg64 .rsi (srcBase - 1#64)).writeReg64
            .rdi (dstBase - 1#64)).writeReg64 .rcx 0#64) := by
        cases rb with | mk regs rf xmm =>
        cases regs; rfl
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsTo (dstBase + BitVec.ofNat 64 (n'' + 1)) .full [sLast] ∗
          X86.ptsTo (srcBase + BitVec.ofNat 64 (n'' + 1)) qSrc [sLast]) hrec)
      rw [hrbFinal, hjoinD, hspS]; sep_perm

/-- Verified `memmove(dst, src, n)` (`memmoveAtom`) on disjoint buffers, covering both
    the forward jump to `__memcpy_fwd` and the backward `std; rep movsb; cld` path. -/
theorem memmove_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (dst src : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86MemPlacement pl) :
    FnSpecAt cfg (pl.atomAddr memmoveAtomId)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveFnSpec dst src qSrc srcBs dstOld) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr memmoveAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [memmoveFnSpec, memcpyFnSpec]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hdstEq, hsrcEq, hlenEq, hdstLen, hdstLim, hsrcLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded memmoveAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlenSlice : slice.length = 37 := hb.1
  have hTgtFwd : (base + BitVec.ofNat 64 0xf) + (X86.Obj.word32OfBytesLE slice 0xb).signExtend 64 =
      pl.atomAddr memcpyAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xb, kind := .plt32, target := .sym "__memcpy_fwd" false, addend := -4 })
      (by simp [memmoveAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [memmoveAtom] at hr1; subst hr1; decide)
      hpl.memcpy_fwd_def 0xf
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__memcpy_fwd" + 0#64 = _
    rw [BitVec.add_zero, hpl.memcpy_fwd_addr]
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0xb) (by omega)
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 37 → sliceHasNoReloc memmoveAtom.relocs off len = true →
      (memmoveAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
    rw [heq, hsub] at h; exact h
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xf8#8] := by
    have h := hno 0 3 [0x48#8, 0x89#8, 0xf8#8] (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hc03 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x29#8, 0xf0#8] :=
    hno 3 3 _ (by decide) (by decide) (by decide)
  have hc06 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x48#8, 0x39#8, 0xd0#8] :=
    hno 6 3 _ (by decide) (by decide) (by decide)
  have hc09 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x0f#8, 0x83#8, r0, r1, r2, r3] := by
    have h := codeAt_atom_subslice hreal (off := 9) (len := 6) (by omega)
    have hsp := list_take_split slice 9 2 4
    have hbyte : (memmoveAtom.bytes.drop 9).take 2 = [0x0f#8, 0x83#8] := by decide
    have hop : (slice.drop 9).take 2 = [0x0f#8, 0x83#8] :=
      (codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 9) (len := 2) (by decide)).trans hbyte
    rw [hsp, hop, hRBs] at h; exact h
  have hc0f : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf#64) [0x48#8, 0x89#8, 0xd1#8] :=
    hno 0xf 3 _ (by decide) (by decide) (by decide)
  have hc12 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x12#64) [0x48#8, 0x8d#8, 0x7c#8, 0x17#8, 0xff#8] :=
    hno 0x12 5 _ (by decide) (by decide) (by decide)
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x17#64) [0x48#8, 0x8d#8, 0x74#8, 0x16#8, 0xff#8] :=
    hno 0x17 5 _ (by decide) (by decide) (by decide)
  have hc1c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1c#64) [0xfd#8] :=
    hno 0x1c 1 _ (by decide) (by decide) (by decide)
  have hc1d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1d#64) [0xf3#8, 0xa4#8] :=
    hno 0x1d 2 _ (by decide) (by decide) (by decide)
  have hc1f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1f#64) [0xfc#8] :=
    hno 0x1f 1 _ (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x20#64) [0x48#8, 0x8d#8, 0x47#8, 0x01#8] :=
    hno 0x20 4 _ (by decide) (by decide) (by decide)
  have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x24#64) [0xc3#8] :=
    hno 0x24 1 _ (by decide) (by decide) (by decide)
  -- 00: mov %rdi, %rax
  let rb1 := rb.writeReg64 .rax dst
  refine step_bind hc00 (step_mov64_eq (rb := rb) (rb' := rb1) (dst := .rax) (src := .rdi) (hext _) (by decide) (by decide)
    (by decide) rfl hdstEq rfl) (by sep_perm) ?_
  -- 03: sub %rsi, %rax
  let rf2 := (computeSub .Q64 dst src false rb1.rflags.df).2
  let rb2 := (rb1.writeReg64 .rax (dst - src)).setRFlags rf2
  have hs03 := step_sub_reg64_reg64 (cfg := cfg) (pc := base + 3#64) (bs := [0x48#8, 0x29#8, 0xf0#8])
    (dst := .rax) (src := .rsi) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  have hrax1 : rb1.readReg64 .rax = dst := rfl
  have hrsi1 : rb1.readReg64 .rsi = src := hsrcEq
  dsimp only at hs03; rw [hrax1, hrsi1] at hs03
  refine step_bind hc03 (by simpa [rb2, rf2, bv64_add_ofNat] using hs03) (by sep_perm) ?_
  have hdf2 : rb2.rflags.df = false := by
    dsimp only [rb2, rf2, computeSub]; exact hdf
  -- 06: cmp %rdx, %rax
  have hrax2 : rb2.readReg64 .rax = dst - src := rfl
  have hrdx2 : rb2.readReg64 .rdx = rb.readReg64 .rdx := rfl
  let rf3 := (computeSub .Q64 (dst - src) (rb.readReg64 .rdx) false rb2.rflags.df).2
  let rb3 := rb2.setRFlags rf3
  have hs06 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0x48#8, 0x39#8, 0xd0#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 9#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 6#64) (bs := [0x48#8, 0x39#8, 0xd0#8])
      (lhs := .rax) (rhs := .rdx) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [hrax2, hrdx2] at h; simpa [rb3, rf3, bv64_add_ofNat] using h
  refine step_bind hc06 hs06 (by sep_perm) ?_
  have hdf3 : rb3.rflags.df = false := by
    change (computeSub .Q64 (dst - src) (rb.readReg64 .rdx) false rb2.rflags.df).2.df = false
    unfold computeSub; exact hdf2
  have hcal3 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb3.readReg64 r = rb.readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hrdi3 : rb3.readReg64 .rdi = dst := hdstEq
  have hrsi3 : rb3.readReg64 .rsi = src := hsrcEq
  have hrdx3 : rb3.readReg64 .rdx = rb.readReg64 .rdx := hrdx2
  have hrsp3 : rb3.readReg64 .rsp = rsp := rfl
  -- 09: jae __memcpy_fwd
  by_cases hge : rb.readReg64 .rdx ≤ dst - src
  · -- Forward path: tail-jump to `memcpy_fnSpecAt`
    have hjae : evalCond .ae rb3.rflags = true := by
      change evalCond .ae (computeSub .Q64 (dst - src) (rb.readReg64 .rdx) false rb2.rflags.df).2 = true
      rw [evalCond_jae_subFlags]; exact decide_eq_true hge
    have hs09 : X86.Reaches cfg (base + 9#64)
        (X86.codeAt (base + 9#64) [0x0f#8, 0x83#8, r0, r1, r2, r3] ∗ X86.regsOwn rb3)
        (fun pc' => ⌜pc' = pl.atomAddr memcpyAtomId⌝ ∗ X86.regsOwn rb3) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 9#64)
        (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
        (bs := [0x0f#8, 0x83#8, r0, r1, r2, r3]) (cc := .ae) (rb := rb3)
        (hext _) (by simp) (by simp) (decode_jccRel32_ae_6 r0 r1 r2 r3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hjae, bv64_add_ofNat, hRW] at h
      have hf : base + BitVec.ofNat 64 (9 + 6) = base + BitVec.ofNat 64 0xf := rfl
      rw [hf, hTgtFwd] at h; simpa using h
    refine step_bind hc09 hs09 (by sep_perm) ?_
    have hm := memcpy_fnSpecAt (pl := pl) dst src qSrc srcBs dstOld hprog rb3 retAddr cap
      (by rw [hrsp3]; exact halign) hdf3 hcap
    dsimp only [memcpyFnSpec] at hm
    rw [readCallConvArgs_sysv6] at hm; dsimp only [] at hm
    rw [hrsp3] at hm
    refine X86.Reaches.conseq (by
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((CodeAtomLoaded memcpyAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
              X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
              X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left (⟨hrdi3, hrsi3, by rw [hrdx3]; exact hlenEq, hdstLen, hdstLim, hsrcLim⟩ :
            rb3.readReg64 .rdi = dst ∧ rb3.readReg64 .rsi = src ∧
            (rb3.readReg64 .rdx).toNat = srcBs.length ∧ dstOld.length = srcBs.length ∧
            dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64)
          X86.Entails.rfl) ?_
        sep_perm)
      (fun pc' => ?_) hm
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.pure_sepConj_elim_left fun hpres3 => ?_
    have hpres : SysvPreserved sysv6Cc rb rbOut := by
      refine ⟨hpres3.1.trans (congrArg (· + 8#64) hrsp3), hpres3.2.1.trans (hdf3.trans hdf.symm),
        fun loc hloc => (hpres3.2.2 loc hloc).trans ?_⟩
      simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
      rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact congrArg (Val.int .w64) (hcal3 _ (by simp))
    exact X86.pure_sepConj_intro_left hpres X86.Entails.rfl
  · -- Backward path: `std; rep movsb; cld; lea 1(%rdi), %rax; ret`
    have hjae : evalCond .ae rb3.rflags = false := by
      change evalCond .ae (computeSub .Q64 (dst - src) (rb.readReg64 .rdx) false rb2.rflags.df).2 = false
      rw [evalCond_jae_subFlags]; exact decide_eq_false hge
    have hs09 : X86.Reaches cfg (base + 9#64)
        (X86.codeAt (base + 9#64) [0x0f#8, 0x83#8, r0, r1, r2, r3] ∗ X86.regsOwn rb3)
        (fun pc' => ⌜pc' = base + 0xf#64⌝ ∗ X86.regsOwn rb3) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 9#64)
        (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
        (bs := [0x0f#8, 0x83#8, r0, r1, r2, r3]) (cc := .ae) (rb := rb3)
        (hext _) (by simp) (by simp) (decode_jccRel32_ae_6 r0 r1 r2 r3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hjae, bv64_add_ofNat] at h; simpa using h
    refine step_bind hc09 hs09 (by sep_perm) ?_
    -- 0f: mov %rdx, %rcx
    let rb4 := rb3.writeReg64 .rcx (BitVec.ofNat 64 srcBs.length)
    have hrdx3Eq : rb3.readReg64 .rdx = BitVec.ofNat 64 srcBs.length := by
      rw [hrdx3]; apply BitVec.eq_of_toNat_eq; rw [hlenEq]
      simp only [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by rw [← hlenEq]; exact (rb.readReg64 .rdx).isLt)).symm
    refine step_bind hc0f (step_mov64_eq (dst := .rcx) (src := .rdx) (hext _) (by decide) (by decide)
      (by decide) (bv64_add_ofNat _ _ _) hrdx3Eq rfl) (by sep_perm) ?_
    -- 12: lea -1(%rdi, %rdx, 1), %rdi
    let rb5 := rb4.writeReg64 .rdi (dst + BitVec.ofNat 64 srcBs.length - 1#64)
    have hs12 : X86.Reaches cfg (base + 0x12#64)
        (X86.codeAt (base + 0x12#64) [0x48#8, 0x8d#8, 0x7c#8, 0x17#8, 0xff#8] ∗ X86.regsOwn rb4)
        (fun pc' => ⌜pc' = base + 0x17#64⌝ ∗ X86.regsOwn rb5) := by
      have h := step_lea_sib1 (cfg := cfg) (pc := base + 0x12#64) (disp := 0xffffffffffffffff#64)
        (bs := [0x48#8, 0x8d#8, 0x7c#8, 0x17#8, 0xff#8]) (dst := .rdi) (base := .rdi) (idx := .rdx) (rb := rb4)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb4.readReg64 .rdi + (rb4.readReg64 .rdx <<< 0) + 0xffffffffffffffff#64 =
          dst + BitVec.ofNat 64 srcBs.length - 1#64 := by
        simp only [BitVec.shiftLeft_zero]
        change rb3.readReg64 .rdi + rb3.readReg64 .rdx + _ = _; rw [hrdi3, hrdx3Eq]; bv_omega
      rw [ha] at h; simpa [rb5, bv64_add_ofNat] using h
    refine step_bind hc12 hs12 (by sep_perm) ?_
    -- 17: lea -1(%rsi, %rdx, 1), %rsi
    let rb6 := rb5.writeReg64 .rsi (src + BitVec.ofNat 64 srcBs.length - 1#64)
    have hs17 : X86.Reaches cfg (base + 0x17#64)
        (X86.codeAt (base + 0x17#64) [0x48#8, 0x8d#8, 0x74#8, 0x16#8, 0xff#8] ∗ X86.regsOwn rb5)
        (fun pc' => ⌜pc' = base + 0x1c#64⌝ ∗ X86.regsOwn rb6) := by
      have h := step_lea_sib1 (cfg := cfg) (pc := base + 0x17#64) (disp := 0xffffffffffffffff#64)
        (bs := [0x48#8, 0x8d#8, 0x74#8, 0x16#8, 0xff#8]) (dst := .rsi) (base := .rsi) (idx := .rdx) (rb := rb5)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb5.readReg64 .rsi + (rb5.readReg64 .rdx <<< 0) + 0xffffffffffffffff#64 =
          src + BitVec.ofNat 64 srcBs.length - 1#64 := by
        simp only [BitVec.shiftLeft_zero]
        change rb3.readReg64 .rsi + rb3.readReg64 .rdx + _ = _; rw [hrsi3, hrdx3Eq]; bv_omega
      rw [ha] at h; simpa [rb6, bv64_add_ofNat] using h
    refine step_bind hc17 hs17 (by sep_perm) ?_
    -- 1c: std
    let rb7 := rb6.setRFlags { rb6.rflags with df := true }
    have hs1c := step_std (cfg := cfg) (pc := base + 0x1c#64) (rb := rb6) (hext _)
    refine step_bind hc1c (by simpa [rb7, bv64_add_ofNat] using hs1c) (by sep_perm) ?_
    -- 1d: rep movsb (backward)
    have hloop := memmove_bwd_loop (qSrc := qSrc) hext hc1d srcBs.length dst src rb7 srcBs dstOld
      (by rw [← hlenEq]; exact (rb.readReg64 .rdx).isLt) rfl rfl rfl rfl hdstLen rfl hdstLim hsrcLim
    let rb8 := ((rb7.writeReg64 .rsi (src - 1#64)).writeReg64 .rdi (dst - 1#64)).writeReg64 .rcx 0#64
    refine X86.Reaches.trans
      (X86.Reaches.mono_pre (by sep_perm)
        (X86.Reaches.frame
          (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap) hloop))
      (fun pc1 => ?_)
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc1 = base + 0x1f#64⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hpc1 => ?_; subst hpc1
    -- 1f: cld
    let rb9 := rb8.setRFlags { rb8.rflags with df := false }
    have hs1f := step_cld (cfg := cfg) (pc := base + 0x1f#64) (rb := rb8) (hext _)
    refine step_bind hc1f (by simpa [rb9, bv64_add_ofNat] using hs1f) (by sep_perm) ?_
    -- 20: lea 1(%rdi), %rax
    let rb10 := rb9.writeReg64 .rax dst
    have hs20 : X86.Reaches cfg (base + 0x20#64)
        (X86.codeAt (base + 0x20#64) [0x48#8, 0x8d#8, 0x47#8, 0x01#8] ∗ X86.regsOwn rb9)
        (fun pc' => ⌜pc' = base + 0x24#64⌝ ∗ X86.regsOwn rb10) := by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x20#64) (disp := 1#64)
        (bs := [0x48#8, 0x8d#8, 0x47#8, 0x01#8]) (dst := .rax) (base := .rdi) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb9.readReg64 .rdi + 1#64 = dst := by change (dst - 1#64) + 1#64 = dst; bv_omega
      rw [ha] at h; simpa [rb10, bv64_add_ofNat] using h
    refine step_bind hc20 hs20 (by sep_perm) ?_
    -- 24: ret
    let rbOut := rb10.writeReg64 .rsp (rsp + 8#64)
    have hs24 : X86.Reaches cfg (base + 0x24#64)
        (X86.codeAt (base + 0x24#64) [0xc3#8] ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
      have h := step_ret (cfg := cfg) (pc := base + 0x24#64) (retAddr := retAddr) (rb := rb10)
        (q := .full) (hext _)
      dsimp only [X86.retSlot]; rw [show rb10.readReg64 .rsp = rsp from hrsp3] at h; exact h
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame
        (X86.stackBytes rsp cap ∗ X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs)
        (step_with_code hc24 hs24))
    have hpres : SysvPreserved sysv6Cc rb rbOut :=
      sysvPreserved_of_same_calleeSaved rfl hdf.symm
        (hcal3 .rbx (by simp)) (hcal3 .rbp (by simp)) (hcal3 .r12 (by simp))
        (hcal3 .r13 (by simp)) (hcal3 .r14 (by simp)) (hcal3 .r15 (by simp))
    have hrets : readCallConvRets sysv6Cc rbOut = [.int .w64 dst] := rfl
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜pc' = retAddr⌝ ∗
          ((X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
            X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs) ∗ X86.codeAt base slice))) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.pure_sepConj_intro_left hpres ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    exact X86.pure_sepConj_intro_left hrets X86.Entails.rfl

/-- Uninitialized-destination `memmove(dst, src, n)` derived via `materialize_uninit`. -/
theorem memmove_uninit_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (dst src : BitVec 64) (qSrc : Dfrac) (srcBs : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem) (hpl : MuslRustX86MemPlacement pl) :
    FnSpecAt cfg (pl.atomAddr memmoveAtomId)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveUninitFnSpec dst src qSrc srcBs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [memmoveUninitFnSpec, memcpyUninitFnSpec]
  rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨hd, hs, hlen, hdLim, hsLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToUninit dst srcBs.length ∗ _)) ?_
  refine X86.Reaches.materialize_uninit dst srcBs.length fun dstOld hdstLen => ?_
  have h := memmove_fnSpecAt dst src qSrc srcBs dstOld hprog hpl rb retAddr cap halign hdf hcap
  dsimp only [memmoveFnSpec, memcpyFnSpec] at h
  rw [readCallConvArgs_sysv6] at h; dsimp only [] at h
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
            tlsRes none ∗ x86V4Arch.ditInv .erased ∗
            X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs)) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (⟨hd, hs, hlen, hdstLen, hdLim, hsLim⟩ :
          rb.readReg64 .rdi = dst ∧ rb.readReg64 .rsi = src ∧
          (rb.readReg64 .rdx).toNat = srcBs.length ∧ dstOld.length = srcBs.length ∧
          dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64)
        X86.Entails.rfl) ?_
      sep_perm) h

end VerifiedLibraries.MuslRustX86
