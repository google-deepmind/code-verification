/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.MuslRustX86.Generated.MuslRustX86Atoms
public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.MemOps
import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves

/-!
# Musl `sigaction` & `signal` (`VerifiedLibraries.MuslRustX86.Proofs.Sigaction`)

Proves musl's signal-disposition management leaves on x86-64:
- `MuslSigactionGlobals` and `muslSigactionGlobals_init` over `.bss` atoms
  `handler_setAtom`, `unmask_doneAtom`, and `eintr_valid_flagAtom`;
- `__libc_sigaction` (`libc_sigactionAtom`, `357` bytes, `stackNeed := 144`): query (`NULL`/`oldact`
  uninit/owned/initialized) and set (`NULL`/`oldact` uninit/initialized) for both `SIG_DFL`/`SIG_IGN`
  and custom `SIGSEGV`/`SIGBUS` handlers (including `handler_set`, one-time `rt_sigprocmask`
  unblock of musl internal signals, `__eintr_valid_flag`, and `a_barrier()`);
- `__sigaction` / `sigaction` (`sigactionAtom`, `136` bytes, `stackNeed := 192`): valid non-`SIGABRT`
  signal dispatch directly to `__libc_sigaction`;
- `signal` / `__sysv_signal` / `bsd_signal` (`sysv_signalAtom`, `88` bytes, `stackNeed := 544`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Local Arithmetic, Decode, & Single-Step Helpers -/

private theorem bv64_add_ofNat_sa (a b : BitVec 64) (n : Nat) :
    a + b + BitVec.ofNat 64 n = a + (b + BitVec.ofNat 64 n) :=
  BitVec.add_assoc a b (BitVec.ofNat 64 n)

private theorem bv64_add2_sa (a b c d : BitVec 64) (h : b + c = d) : a + b + c = a + d := by
  rw [BitVec.add_assoc, h]

private theorem bv64_add3_sa (a b c d e : BitVec 64) (h : b + c + d = e) :
    a + b + c + d = a + e := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc b c d, h]

private theorem bv64_sub_sub_sa (r a b c : BitVec 64) (h : a + b = c) :
    (r - a) - b = r - c := by
  rw [BitVec.sub_sub, h]

private theorem bv64_sub_add_sub_sa (r a b c : BitVec 64) (h : c + b = a) :
    (r - a) + b = r - c := by
  rw [← h, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem computeSub_Q64_fst (a b : BitVec 64) (df : Bool) :
    (computeSub .Q64 a b false df).1 = a - b := by
  dsimp only [computeSub, opSizeMask, OpSize.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
      BitVec.and_allOnes, BitVec.and_allOnes, BitVec.and_allOnes]

private theorem computeAdd_Q64_fst (a b : BitVec 64) (df : Bool) :
    (computeAdd .Q64 a b false df).1 = a + b := by
  dsimp only [computeAdd, opSizeMask, OpSize.bits]
  rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
      BitVec.and_allOnes, BitVec.and_allOnes, BitVec.and_allOnes]
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_ofNat, BitVec.toNat_add]

private theorem bv64_sub58_add (r a b : BitVec 64) (h : a + b = 0x58#64) :
    (r - 0x58#64) + a + b = r := by rw [BitVec.add_assoc, h, BitVec.sub_add_cancel]

private theorem bv64_sub58_add40 (r : BitVec 64) : (r - 0x58#64) + 0x40#64 = r - 0x18#64 :=
  bv64_sub_add_sub_sa r 0x58#64 0x40#64 0x18#64 rfl
private theorem bv64_sub18_add8 (r : BitVec 64) : (r - 0x18#64) + 8#64 = r - 0x10#64 :=
  bv64_sub_add_sub_sa r 0x18#64 8#64 0x10#64 rfl
private theorem bv64_sub10_add8 (r : BitVec 64) : (r - 0x10#64) + 8#64 = r - 8#64 :=
  bv64_sub_add_sub_sa r 0x10#64 8#64 8#64 rfl
private theorem bv64_sub8_add8_sa (r : BitVec 64) : (r - 8#64) + 8#64 = r :=
  BitVec.sub_add_cancel r 8#64
private theorem bv64_sub58_sub8 (r : BitVec 64) : (r - 0x58#64) - 8#64 = r - 0x60#64 :=
  bv64_sub_sub_sa r 0x58#64 8#64 0x60#64 rfl
private theorem bv64_sub60_add8 (r : BitVec 64) : (r - 0x60#64) + 8#64 = r - 0x58#64 :=
  bv64_sub_add_sub_sa r 0x60#64 8#64 0x58#64 rfl
private theorem bv64_sub28_add20 (r : BitVec 64) : (r - 0x28#64) + 0x20#64 = r - 8#64 :=
  bv64_sub_add_sub_sa r 0x28#64 0x20#64 8#64 rfl
private theorem bv64_sub28_sub8 (r : BitVec 64) : (r - 0x28#64) - 8#64 = r - 0x30#64 :=
  bv64_sub_sub_sa r 0x28#64 8#64 0x30#64 rfl
private theorem bv64_sub30_add8 (r : BitVec 64) : (r - 0x30#64) + 8#64 = r - 0x28#64 :=
  bv64_sub_add_sub_sa r 0x30#64 8#64 0x28#64 rfl
private theorem bv64_sub148_sub8 (r : BitVec 64) : (r - 0x148#64) - 8#64 = r - 0x150#64 :=
  bv64_sub_sub_sa r 0x148#64 8#64 0x150#64 rfl
private theorem bv64_sub150_add8 (r : BitVec 64) : (r - 0x150#64) + 8#64 = r - 0x148#64 :=
  bv64_sub_add_sub_sa r 0x150#64 8#64 0x148#64 rfl

private theorem reaches_abstract_regs_sa {cfg : X86.RunCfg} {pc : BitVec 64}
    {C Frame : X86.SepProp} {Q : BitVec 64 → X86.SepProp} {PropRb : X86Regs → Prop}
    (rb : X86Regs) (hProp : PropRb rb)
    (h : ∀ rb' : X86Regs, PropRb rb' → X86.Reaches cfg pc (C ∗ X86.regsOwn rb' ∗ Frame) Q) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ Frame) Q :=
  h rb hProp
private theorem bv64_sub148_add148 (r : BitVec 64) : (r - 0x148#64) + 0x148#64 = r :=
  BitVec.sub_add_cancel r 0x148#64
private theorem bv64_sub148_add_a0_88 (r : BitVec 64) :
    (r - 0x148#64) + 0xa0#64 + 0x88#64 = (r - 0x148#64) + 0x128#64 :=
  bv64_add2_sa _ _ _ _ rfl

private theorem bv64_sub_ne_zero {rsp : BitVec 64} {k : Nat}
    (_hk : 0 < k) (hle : k ≤ rsp.toNat) (_hk64 : k < 2 ^ 64) :
    rsp - BitVec.ofNat 64 k ≠ 0#64 ∨ rsp.toNat = k := by
  by_cases heq : rsp.toNat = k
  · exact Or.inr heq
  · left
    intro h0
    have hto : (rsp - BitVec.ofNat 64 k).toNat = 0 := by rw [h0]; rfl
    have hsub : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := bv64_toNat_sub_of_le hle
    omega

private theorem rsp_sub_add_ne_zero {rsp : BitVec 64} {d a : Nat}
    (hd : d ≤ rsp.toNat) (hgt : d > a) (ha : a > 0) (_hd64 : d < 2 ^ 64) :
    (rsp - BitVec.ofNat 64 d) + BitVec.ofNat 64 a ≠ 0#64 := by
  intro h0
  have hsub : (rsp - BitVec.ofNat 64 d).toNat = rsp.toNat - d := bv64_toNat_sub_of_le hd
  have hlt := rsp.isLt
  have hadd : ((rsp - BitVec.ofNat 64 d) + BitVec.ofNat 64 a).toNat = rsp.toNat - d + a := by
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat]
    have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
    rw [ha']; exact Nat.mod_eq_of_lt (by omega)
  have hz : ((rsp - BitVec.ofNat 64 d) + BitVec.ofNat 64 a).toNat = 0 := by rw [h0]; rfl
  omega

private theorem rsp_sub_add_bound {rsp : BitVec 64} {d a m : Nat}
    (hd : d ≤ rsp.toNat) (hm : a + m ≤ d) (_hd64 : d < 2 ^ 64) :
    ((rsp - BitVec.ofNat 64 d) + BitVec.ofNat 64 a).toNat + m ≤ 2 ^ 64 := by
  have hsub : (rsp - BitVec.ofNat 64 d).toNat = rsp.toNat - d := bv64_toNat_sub_of_le hd
  have hlt := rsp.isLt
  have hadd : ((rsp - BitVec.ofNat 64 d) + BitVec.ofNat 64 a).toNat = rsp.toNat - d + a := by
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat]
    have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
    rw [ha']; exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem readReg64_afterSyscallRegs_ne_sa (rb : X86Regs) (rcx' r11' retVal : BitVec 64) (r : Reg64)
    (hne1 : r ≠ .rax) (hne2 : r ≠ .rcx) (hne3 : r ≠ .r11) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' retVal).readReg64 r = rb.readReg64 r := by
  cases r <;> first | exact absurd rfl hne1 | exact absurd rfl hne2 | exact absurd rfl hne3 | rfl

private theorem readReg64_writeReg64_self_sa (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by
  cases r <;> rfl

private theorem readReg64_writeReg64_ne_sa {r1 r2 : Reg64} (rb : X86Regs) (hne : r2 ≠ r1) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = rb.readReg64 r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem readReg64_setRFlags_sa (rb : X86Regs) (f : RFlags) (r : Reg64) :
    (rb.setRFlags f).readReg64 r = rb.readReg64 r := rfl

private theorem rflags_writeReg64_sa (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags_sa (rb : X86Regs) (f : RFlags) :
    (rb.setRFlags f).rflags = f := rfl

private theorem df_computeSub_Q64_sa (a b : BitVec 64) (df : Bool) :
    (computeSub .Q64 a b false df).2.df = df := rfl

private theorem df_computeAdd_Q64_sa (a b : BitVec 64) (df : Bool) :
    (computeAdd .Q64 a b false df).2.df = df := rfl

private theorem reaches_pure_mid_sa {cfg : RunCfg} {pc : BitVec 64} {φ : Prop}
    {A B : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : φ → X86.Reaches cfg pc (A ∗ B) post) :
    X86.Reaches cfg pc (A ∗ ⌜φ⌝ ∗ B) post :=
  X86.Reaches.mono_pre (by sep_perm) (X86.reaches_pure_elim fun hφ => h hφ)

private theorem elim_agreeExcept_zero_sa {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbF⌝ ∗ X86.regsOwn rbF) ∗ Q) ⊢
      (P ∗ X86.regsOwn rb ∗ Q) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun _ =>
    X86.pure_sepConj_elim_left fun hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl))

private theorem reclaim_ptsTo_sa {cfg : RunCfg} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : X86.Reaches cfg pc (X86.ptsToUninit addr bs.length ∗ P) post) :
    X86.Reaches cfg pc (X86.ptsTo addr .full bs ∗ P) post :=
  X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left P (X86.ptsTo_to_uninit addr bs))
      (X86.bupd_frame_r _ _)) h

private theorem reclaim_ptsToU64_sa {cfg : RunCfg} {pc addr v : BitVec 64}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : X86.Reaches cfg pc (X86.ptsToUninit addr 8 ∗ P) post) :
    X86.Reaches cfg pc (X86.ptsToU64 addr .full v ∗ P) post :=
  reclaim_ptsTo_sa (bs := AsmCore.leBytes64 v) h

private theorem reclaim_retSlot_sa {cfg : RunCfg} {pc addr v : BitVec 64}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : X86.Reaches cfg pc (X86.ptsToUninit addr 8 ∗ P) post) :
    X86.Reaches cfg pc (X86.retSlot addr v ∗ P) post :=
  reclaim_ptsTo_sa (bs := AsmCore.leBytes64 v) h

private theorem step_add_reg64_imm_eq {cfg : RunCfg} {pc nextPc imm res : BitVec 64}
    {bs : List (BitVec 8)} {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg r) (.imm imm), bs.length))
    (hpc : pc + BitVec.ofNat 64 bs.length = nextPc)
    (hres : rb.readReg64 r + imm = res) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        X86.regsOwn ((rb.writeReg64 r res).setRFlags (computeAdd .Q64 (rb.readReg64 r) imm false rb.rflags.df).2)) := by
  have h := step_add_reg64_imm (cfg := cfg) (pc := pc) (imm := imm) (bs := bs) (r := r) (rb := rb)
    hext hpos hle15 hdec
  dsimp only at h
  rw [hres, hpc] at h
  exact h

private theorem step_push_reg64_eq {cfg : RunCfg} {pc nextPc newRsp v : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb rb' : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.push .Q64 (.reg src), bs.length))
    (hpc : pc + BitVec.ofNat 64 bs.length = nextPc)
    (hsp : rb.readReg64 .rsp - 8#64 = newRsp)
    (hval : rb.readReg64 src = v)
    (hrb' : rb.writeReg64 .rsp newRsp = rb') :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsToU64 newRsp .full v) := by
  have h := step_push_reg64 (cfg := cfg) (pc := pc) (bs := bs) (src := src) (rb := rb)
    hext hpos hle15 hdec
  dsimp only at h
  rw [hsp, hval, hpc, hrb'] at h
  exact h

private theorem step_pop_reg64_eq {cfg : RunCfg} {pc nextPc curRsp newRsp v : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb rb' : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.pop .Q64 (.reg dst), bs.length))
    (hpc : pc + BitVec.ofNat 64 bs.length = nextPc)
    (hsp : rb.readReg64 .rsp = curRsp)
    (hsp' : curRsp + 8#64 = newRsp)
    (hrb' : (rb.writeReg64 .rsp newRsp).writeReg64 dst v = rb') :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 curRsp q v)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsToU64 curRsp q v) := by
  have h := step_pop_reg64 (cfg := cfg) (pc := pc) (bs := bs) (dst := dst) (rb := rb) (q := q) (v := v)
    hext hpos hle15 hdec
  dsimp only at h
  rw [hsp, hsp', hpc, hrb'] at h
  exact h

private theorem step_mov_reg32_reg32_eq {cfg : RunCfg} {pc nextPc : BitVec 64}
    {bs : List (BitVec 8)} {dst src : Reg64} {rb rb' : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length))
    (hpc : pc + BitVec.ofNat 64 bs.length = nextPc)
    (hrb' : rb.writeReg64 dst (((rb.readReg64 src).truncate 32).zeroExtend 64) = rb') :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb') := by
  have h := step_mov_reg32_reg32 (cfg := cfg) (pc := pc) (bs := bs) (dst := dst) (src := src) (rb := rb)
    hext hpos hle15 hdec
  rw [hpc, hrb'] at h
  exact h

private theorem step_sub_reg64_imm_eq {cfg : RunCfg} {pc nextPc imm res : BitVec 64}
    {bs : List (BitVec 8)} {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg r) (.imm imm), bs.length))
    (hpc : pc + BitVec.ofNat 64 bs.length = nextPc)
    (hres : rb.readReg64 r - imm = res) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        X86.regsOwn ((rb.writeReg64 r res).setRFlags (computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df).2)) := by
  have h := step_sub_reg64_imm (cfg := cfg) (pc := pc) (imm := imm) (bs := bs) (r := r) (rb := rb)
    hext hpos hle15 hdec
  dsimp only at h
  rw [hres, hpc] at h
  exact h

private theorem codeAt_from_chunk {base : BitVec 64} {slice chunk sub : List (BitVec 8)}
    {baseOff relOff len : Nat} {off64 : BitVec 64}
    (hchunk : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 baseOff) chunk)
    (hle : relOff + len ≤ chunk.length) (h264 : chunk.length ≤ 2 ^ 64)
    (heq : (chunk.drop relOff).take len = sub)
    (hoff : BitVec.ofNat 64 baseOff + BitVec.ofNat 64 relOff = off64) :
    X86.codeAt base slice ⊢ X86.codeAt (base + off64) sub := by
  refine X86.Entails.trans hchunk ?_
  have h := codeAt_subslice_eq (base := base + BitVec.ofNat 64 baseOff) (bs := chunk)
    (off := relOff) (len := len) hle h264 heq
  rw [BitVec.add_assoc, hoff] at h
  exact h

private theorem decode_cmp_rip_mem8_imm0 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x80#8, 0x3d#8, b0, b1, b2, b3, 0x00#8] =
      some (.alu .cmp .B8 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 })
        (.imm 0#64), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_mov_eax_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x8b#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rax) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_mov_rip_mem32_imm1 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xc7#8, 0x05#8, b0, b1, b2, b3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .D32 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 })
        (.imm 1#64), 10) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_mov_rip_mem32_eax (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x89#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .D32 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 })
        (.reg .rax), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem read32_of_leBytes_sa {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have hlen : (AsmCore.leBytes32 v).length = 4 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  unfold AsmCore.Mem.read32; rw [h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
              show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem read64_of_leBytes_sa {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hlen : (AsmCore.leBytes64 v).length = 8 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64; rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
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
                    show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c6 : i < 56
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem step_lea32_baseDisp {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .D32 dst (baseDispAddr base disp), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (((rb.readReg64 base + disp).truncate 32).zeroExtend 64))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, baseDispAddr,
    CpuState.writeRegSize, CpuState.writeReg32]
  simp only [BitVec.add_zero]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cdqe {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    X86.Reaches cfg pc (X86.codeAt pc [0x48#8, 0x98#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        X86.regsOwn (rb.writeReg64 .rax (((rb.readReg64 .rax).truncate 32).signExtend 64))) := by
  refine X86.Reaches.step_pure_det (inst := .signExt .cdqe) hext (by decide) (by decide) rfl
    fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, CpuState.readReg32]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_movabs_reg64_imm_sa {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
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

/-- `shl %cl, %dst` (`48 d3 e2`): updates `dst` to some 64-bit value, preserves all other GPRs and `df`. -/
private theorem step_shl_reg64_cl_any {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg dst) .cl, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ (v : BitVec 64) (rb' : X86Regs),
          ⌜(∀ r, rb'.readReg64 r = (rb.writeReg64 dst v).readReg64 r) ∧
            rb'.rflags.df = rb.rflags.df⌝ ∗
          X86.regsOwn rb') := by
  let a := rb.readReg64 dst
  let count := (BitVec.extractLsb' 0 8 (rb.regs.get .rcx)).toNat &&& 63
  by_cases hc0 : count = 0
  · have hstep : X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
        (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.writeReg64 dst a)) := by
      refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
      subst hrb; subst hrip
      dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, readShiftCount,
        writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg8,
        Reg8.isHigh, Reg8.toReg64]
      have hcc : (((BitVec.extractLsb' 0 8 (s.regs.get .rcx)).toNat &&& 63) == 0) = true := beq_iff_eq.mpr hc0
      simp only [Bool.false_eq_true, show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte, hcc]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine X86.Reaches.mono_post (fun pc' => ?_) hstep
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ a)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb.writeReg64 dst a))
    exact X86.pure_sepConj_intro_left ⟨fun _ => rfl, rfl⟩ X86.Entails.rfl
  · let r := if count ≥ 64 then 0#64 else (a <<< count) &&& opSizeMask .Q64
    let cf := if count ≤ 64 then a.getLsbD (64 - count) else false
    let of := if count == 1 then (r.getLsbD 63 != cf) else false
    let f : RFlags := {
      cf := cf, pf := parity8 (r.truncate 8), af := false,
      zf := r == 0#64, sf := r.getLsbD 63, of := of, df := rb.rflags.df
    }
    let u : RFlagsMask := { cf := count ≥ 64, af := true, of := count != 1 }
    have hstep : X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
        (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜X86Regs.agreeExcept 0#16 u ((rb.writeReg64 dst r).setRFlags f) rb'⌝ ∗
            X86.regsOwn rb') := by
      refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
      subst hrb; subst hrip
      dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, readShiftCount,
        writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg8,
        Reg8.isHigh, Reg8.toReg64, OpSize.bits]
      have hne0 : (((BitVec.extractLsb' 0 8 (s.regs.get .rcx)).toNat &&& 63) == 0) = false := beq_false_of_ne hc0
      simp only [Bool.false_eq_true, show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte, hne0]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl⟩
    refine X86.Reaches.mono_post (fun pc' => ?_) hstep
    refine X86.sepConj_mono_right _ ?_
    refine X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hag => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ r)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    refine X86.pure_sepConj_intro_left ⟨?_, ?_⟩ X86.Entails.rfl
    · intro reg
      have h := hag.1 reg (by simp)
      exact h.symm
    · exact hag.2.2.1.2.2.2.2.2.2.symm

/-- `lock or %src, (%base)` (`f0 48 09 10`): updates `ptsToU64` at `(base)` to `vOld ||| val`. -/
private theorem step_lock_or_mem64_reg64 {cfg : RunCfg} {pc vOld : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockAlu .or .Q64 (baseDispAddr base 0#64) (.reg src), bs.length)) :
    let addr := rb.readReg64 base
    let vNew := vOld ||| rb.readReg64 src
    let rf := (computeLogicFlags .Q64 vNew rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗ X86.regsOwn rb') ∗
        X86.ptsToU64 addr .full vNew) := by
  intro addr vNew rf
  have hvNew : (vOld ||| rb.readReg64 src) &&& opSizeMask .Q64 = vNew := BitVec.and_allOnes
  refine X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
    (addr := addr) (rb' := rb.setRFlags rf)
    (bsOld := AsmCore.leBytes64 vOld) (bsNew := AsmCore.leBytes64 vNew)
    (ug := 0#16) (uf := { af := true })
    hext hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hcw hcr hbytes => ?_
  subst hrb; subst hrip
  have hr64 : s.mem.read64 (s.readReg64 base) = vOld := read64_of_leBytes_sa hbytes
  have hcr8' : s.mem.canRead (s.readReg64 base) 8 = true := hcr
  have hcw8' : s.mem.canWrite (s.readReg64 base) 8 = true := hcw
  have hres : X86.execInstPure (.lockAlu .or .Q64 (baseDispAddr base 0#64) (.reg src)) bs.length s =
      { state := ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 vNew))).setRFlags rf).setRip
          (s.rip + BitVec.ofNat 64 bs.length)
        undefFlags := { af := true }
        undefGpr := 0#16 } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, writeOpSize, OpSize.bytes,
      CpuState.readRegSize]
    simp only [BitVec.add_zero, Bool.false_eq_true, ↓reduceIte]
    have hvNew' : (vOld ||| s.readReg64 src) &&& opSizeMask .Q64 = vNew := hvNew
    rw [hcr8', hr64]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hvNew', hcw8', X86.mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 vNew).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `lock orl $0, (%base)` (`f0 83 0c 24 00`, musl `a_barrier()`): leaves `ptsToU32` unchanged. -/
private theorem step_lock_or_mem32_imm0 {cfg : RunCfg} {pc : BitVec 64} {vOld : BitVec 32}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockAlu .or .D32 (baseDispAddr base 0#64) (.imm 0#64), bs.length)) :
    let addr := rb.readReg64 base
    let rf := (computeLogicFlags .D32 (vOld.zeroExtend 64) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗ X86.regsOwn rb') ∗
        X86.ptsToU32 addr .full vOld) := by
  intro addr rf
  have hvEq : (vOld.zeroExtend 64 ||| (0#64 &&& opSizeMask .D32)) &&& opSizeMask .D32 = vOld.zeroExtend 64 := by
    have hz : 0#64 &&& opSizeMask .D32 = 0#64 := rfl
    have hmask : ∀ i : Fin 32, (0xffffffff#64 : BitVec 64).getLsbD i.val = true := by decide
    rw [hz, BitVec.or_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 64 vOld &&& 0xffffffff#64).getLsbD i = (BitVec.setWidth 64 vOld).getLsbD i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32
    · simp [h32, hmask ⟨i, h32⟩]
    · have hlt := vOld.isLt
      have htb : vOld.getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [htb]
  have htr : (vOld.zeroExtend 64).truncate 32 = vOld := truncate32_zeroExtend64 vOld
  refine X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
    (addr := addr) (rb' := rb.setRFlags rf)
    (bsOld := AsmCore.leBytes32 vOld) (bsNew := AsmCore.leBytes32 vOld)
    (ug := 0#16) (uf := { af := true })
    hext hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hcw hcr hbytes => ?_
  subst hrb; subst hrip
  have hr32 : s.mem.read32 (s.readReg64 base) = vOld := read32_of_leBytes_sa hbytes
  have hcr4' : s.mem.canRead (s.readReg64 base) 4 = true := hcr
  have hcw4' : s.mem.canWrite (s.readReg64 base) 4 = true := hcw
  have hres : X86.execInstPure (.lockAlu .or .D32 (baseDispAddr base 0#64) (.imm 0#64)) bs.length s =
      { state := ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 vOld))).setRFlags rf).setRip
          (s.rip + BitVec.ofNat 64 bs.length)
        undefFlags := { af := true }
        undefGpr := 0#16 } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, writeOpSize, OpSize.bytes]
    simp only [BitVec.add_zero, Bool.false_eq_true, ↓reduceIte]
    rw [hcr4', hr32]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hvEq, hcw4', htr, X86.mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 vOld).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `cmpb $imm, disp(%rip)` (`80 3d xx xx xx xx 00`): compares RIP-relative byte with `imm`. -/
private theorem step_cmp_rip_mem8_imm {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs} {q : Dfrac} {b : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.mem { ripRel := true, disp := disp }) (.imm imm), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let rf := (computeSub .B8 (b.zeroExtend 64) (imm &&& opSizeMask .B8) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsTo addr q [b]) := by
  intro addr rf
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_sa)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := q) (memBs := [b]) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr8 : s.mem.read8 (s.rip + BitVec.ofNat 64 bs.length + disp) = b := by
    have h0 := hbytes 0 (by simp); simpa [BitVec.add_zero] using h0
  have hcr1' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 1 = true := hcr
  have hres : X86.execInstPure (.alu .cmp .B8 (.mem { ripRel := true, disp := disp }) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, evalAddr,
      evalEffectiveOffset, readOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcr1', hr8]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `mov disp(%rip), %dst32` (`8b 05 xx xx xx xx`): zero-extends 32-bit RIP-relative load into `dst`. -/
private theorem step_mov_reg32_rip_mem32 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem { ripRel := true, disp := disp }), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗ X86.ptsToU32 addr q v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_sa)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.zeroExtend 64))
      (q := q) (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr32 : s.mem.read32 (s.rip + BitVec.ofNat 64 bs.length + disp) = v := read32_of_leBytes_sa hbytes
  have hcr4' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hcr
  have htr : (v.zeroExtend 64).truncate 32 = v := truncate32_zeroExtend64 v
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.mem { ripRel := true, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (v.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, readOpSize, OpSize.bytes, CpuState.writeRegSize, CpuState.writeReg32]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcr4', hr32]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [htr]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `movl $imm, disp(%rip)` (`c7 05 xx xx xx xx 01 00 00 00`): stores 32-bit immediate to RIP-relative slot. -/
private theorem step_mov_rip_mem32_imm_ptsTo {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs} {vOld : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem { ripRel := true, disp := disp }) (.imm imm), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let vNew := imm.truncate 32
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full vNew) := by
  intro addr vNew
  have htr : (imm &&& opSizeMask .D32).truncate 32 = vNew := by
    have hmask : ∀ i : Fin 32, (0xffffffff#64 : BitVec 64).getLsbD i.val = true := by decide
    dsimp only [vNew]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (imm &&& 0xffffffff#64)).getLsbD i = (BitVec.setWidth 32 imm).getLsbD i
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, hmask ⟨i, hi⟩, Bool.and_true, decide_true]
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_sa)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb)
      (bsOld := AsmCore.leBytes32 vOld) (bsNew := AsmCore.leBytes32 vNew)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw4' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem { ripRel := true, disp := disp }) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 vNew))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcw4', htr, X86.mem_write32_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 vNew).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `mov %src32, disp(%rip)` (`89 05 xx xx xx xx`): stores low 32 bits of `src` to RIP-relative slot. -/
private theorem step_mov_rip_mem32_reg32_ptsTo {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs} {vOld : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem { ripRel := true, disp := disp }) (.reg src), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let vNew := (rb.readReg64 src).truncate 32
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full vNew) := by
  intro addr vNew
  have htr : (((rb.readReg64 src).truncate 32).zeroExtend 64).truncate 32 = vNew :=
    truncate32_zeroExtend64 _
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_sa)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb)
      (bsOld := AsmCore.leBytes32 vOld) (bsNew := AsmCore.leBytes32 vNew)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw4' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem { ripRel := true, disp := disp }) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 vNew))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, writeOpSize, OpSize.bytes, CpuState.readRegSize, CpuState.readReg32]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htr' : (((s.regs.get src).truncate 32).zeroExtend 64).truncate 32 = vNew := htr
    rw [hcw4', htr', X86.mem_write32_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 vNew).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `cmovcc disp(%base), %dst` (`48 0f 49 04 24`): loads 64-bit value from memory and conditionally writes `dst`. -/
private theorem step_cmovcc_reg64_mem64 {cfg : RunCfg} {pc disp v : BitVec 64}
    {bs : List (BitVec 8)} {cc : CondCode} {dst base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .Q64 dst (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rb' := if evalCond cc rb.rflags then rb.writeReg64 dst v else rb
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb' ∗ X86.ptsToU64 addr q v) := by
  intro addr rb'
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_sa)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb') (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr64 : s.mem.read64 (s.readReg64 base + disp) = v := read64_of_leBytes_sa hbytes
  have hcr8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcr
  have hres : X86.execInstPure (.cmovcc cc .Q64 dst (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((if evalCond cc s.rflags then s.writeReg64 dst v else s).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, OpSize.bytes, CpuState.writeRegSize]
    simp only [BitVec.add_zero, show (OpSize.Q64 == OpSize.D32) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [hcr8', hr64]; rfl
  dsimp only; rw [hres]
  cases hcc : evalCond cc s.rflags
  · have hcc' : evalCond cc (X86Regs.ofState s).rflags = false := hcc
    simp only [hcc', Bool.false_eq_true, ↓reduceIte, rb']
    exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hcc' : evalCond cc (X86Regs.ofState s).rflags = true := hcc
    simp only [hcc', ↓reduceIte, rb']
    exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-iteration forward `rep stosq` (`f3 48 ab`, `rcx ≠ 0`) writing `rax = 0`. -/
private theorem step_rep_stosq_zero_step {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {oldBs : List (BitVec 8)} (hlen8 : oldBs.length = 8)
    (hext : cfg.prog.externAt? pc = none) (hdf : rb.rflags.df = false)
    (hrax : rb.readReg64 .rax = 0#64) (hrcx : rb.readReg64 .rcx ≠ 0#64) :
    let rdi := rb.readReg64 .rdi
    let rcx' := rb.readReg64 .rcx - 1#64
    let nextPc := if rcx' == 0#64 then pc + 3#64 else pc
    let rb' := (rb.writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx rcx'
    X86.Reaches cfg pc (X86.codeAt pc [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb ∗
        X86.ptsTo rdi .full oldBs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗
        X86.ptsTo rdi .full (List.replicate 8 0#8)) := by
  intro rdi rcx' nextPc rb'
  have hrep8 : AsmCore.leBytes64 0#64 = List.replicate 8 0#8 := rfl
  rw [← hrep8]
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_sa)
    (X86.Reaches.step_mem_write_ptsTo (inst := .stos .Q64 .rep) (nextPc := nextPc) (rb' := rb')
      (addr := rdi) (bsOld := oldBs) (bsNew := AsmCore.leBytes64 0#64)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) rfl (by rw [hlen8]; rfl)
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hne0 : (s.readReg64 .rcx == 0#64) = false := beq_false_of_ne hrcx
  have hcw8 : s.mem.canWrite (s.readReg64 .rdi) 8 = true := hcw
  have hdf' : s.rflags.df = false := hdf
  have hrax' : s.readReg64 .rax = 0#64 := hrax
  have hres : X86.execInstPure (.stos .Q64 .rep) 3 s =
      EvalResult.pure ((((s.setMem (s.mem.writeBytes (s.readReg64 .rdi) (AsmCore.leBytes64 0#64))).writeReg64
        .rdi (rdi + 8#64)).writeReg64 .rcx rcx').setRip nextPc) := by
    dsimp only [execInstPure, execInstWithSvc, writeOpSize, CpuState.readRegSize]
    rw [hne0, hrax', hcw8, hdf', X86.mem_write64_eq_writeBytes]
    simp only [show (RepPrefix.rep != RepPrefix.none) = true from rfl, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, show stringStepDelta .Q64 false = 8#64 from rfl]
    rfl
  dsimp only [List.length_cons, List.length_nil]; rw [hres]
  refine ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in s.mem (s.readReg64 .rdi) (AsmCore.leBytes64 0#64) (by simp [AsmCore.leBytes64]),
    fun a hout => X86.mem_writeBytes_cells_out s.mem (s.readReg64 .rdi) (AsmCore.leBytes64 0#64) (by simp [AsmCore.leBytes64]) hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `n`-iteration forward `rep stosq` zeroing loop (`n > 0`, `rax = 0`, `df = false`). -/
private theorem rep_stosq_zero_loop {cfg : RunCfg} {pc : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) :
    ∀ (n : Nat) (rb : X86Regs) (oldBs : List (BitVec 8)),
      0 < n → n * 8 < 2 ^ 64 →
      oldBs.length = n * 8 →
      rb.readReg64 .rax = 0#64 →
      rb.readReg64 .rcx = BitVec.ofNat 64 n →
      rb.rflags.df = false →
      (rb.readReg64 .rdi).toNat + n * 8 ≤ 2 ^ 64 →
      X86.Reaches cfg pc
        (X86.codeAt pc [0xf3#8, 0x48#8, 0xab#8] ∗ X86.regsOwn rb ∗
          X86.ptsTo (rb.readReg64 .rdi) .full oldBs)
        (fun pc' => ⌜pc' = pc + 3#64⌝ ∗
          X86.regsOwn ((rb.writeReg64 .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 (n * 8))).writeReg64 .rcx 0#64) ∗
          X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate (n * 8) 0#8)) := by
  intro n
  induction n with
  | zero => intro _ _ hpos; omega
  | succ k ih =>
    intro rb oldBs _ hlt hlen hrax hrcx hdf hlim
    have hne : rb.readReg64 .rcx ≠ 0#64 := by
      rw [hrcx]; intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have hsp : X86.ptsTo (rb.readReg64 .rdi) .full oldBs =
        X86.ptsTo (rb.readReg64 .rdi) .full (oldBs.take 8) ∗
        X86.ptsTo (rb.readReg64 .rdi + 8#64) .full (oldBs.drop 8) := by
      have h := X86.ptsTo_append (addr := rb.readReg64 .rdi) (q := .full)
        (bs1 := oldBs.take 8) (bs2 := oldBs.drop 8)
        (by rw [List.length_take, List.length_drop]; omega)
      rw [List.take_append_drop, show (oldBs.take 8).length = 8 by rw [List.length_take]; omega] at h
      exact h
    have hsub1 : rb.readReg64 .rcx - 1#64 = BitVec.ofNat 64 k := by
      have hadd : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by rw [BitVec.ofNat_add]
      rw [hrcx, hadd, BitVec.add_sub_cancel]
    have hstep := step_rep_stosq_zero_step (cfg := cfg) (pc := pc) (rb := rb)
      (oldBs := oldBs.take 8) (by rw [List.length_take]; omega) hext hdf hrax hne
    dsimp only at hstep
    rw [hsub1] at hstep
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, beq_self_eq_true, ↓reduceIte] at hstep ⊢
      have hdrop : oldBs.drop 8 = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      have htk : oldBs.take 8 = oldBs := List.take_of_length_le (by omega)
      rw [htk] at hstep
      exact hstep
    | succ m =>
      have hkpos : 0 < m + 1 := by omega
      have hbeq : (BitVec.ofNat 64 (m + 1) == 0#64) = false := by
        refine beq_false_of_ne fun h0 => ?_
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
      let rb1 := (rb.writeReg64 .rdi (rb.readReg64 .rdi + 8#64)).writeReg64 .rcx (BitVec.ofNat 64 (m + 1))
      have hrec := ih rb1 (oldBs.drop 8) hkpos (by omega) (by rw [List.length_drop]; omega)
        (by change rb.readReg64 .rax = 0#64; exact hrax) rfl hdf
        (by
          change (rb.readReg64 .rdi + 8#64).toNat + (m + 1) * 8 ≤ 2 ^ 64
          rw [BitVec.toNat_add]; change ((rb.readReg64 .rdi).toNat + 8) % 2 ^ 64 + (m + 1) * 8 ≤ 2 ^ 64
          rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hrbEq :
          ((rb1.writeReg64 .rdi (rb1.readReg64 .rdi + BitVec.ofNat 64 ((m + 1) * 8))).writeReg64 .rcx 0#64) =
          ((rb.writeReg64 .rdi (rb.readReg64 .rdi + BitVec.ofNat 64 ((m + 1 + 1) * 8))).writeReg64 .rcx 0#64) := by
        have haddr : rb.readReg64 .rdi + 8#64 + BitVec.ofNat 64 ((m + 1) * 8) =
            rb.readReg64 .rdi + BitVec.ofNat 64 ((m + 1 + 1) * 8) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        cases rb
        dsimp only [rb1, X86Regs.readReg64, X86Regs.writeReg64, RegFile.set, RegFile.get] at haddr ⊢
        simp only [haddr]
      have hjoin :
          X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate ((m + 1 + 1) * 8) 0#8) =
          X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate 8 0#8) ∗
          X86.ptsTo (rb.readReg64 .rdi + 8#64) .full (List.replicate ((m + 1) * 8) 0#8) := by
        have h := X86.ptsTo_append (addr := rb.readReg64 .rdi) (q := .full)
          (bs1 := List.replicate 8 (0#8 : BitVec 8))
          (bs2 := List.replicate ((m + 1) * 8) (0#8 : BitVec 8))
          (by simp only [List.length_replicate]; omega)
        have hrep : List.replicate 8 (0#8 : BitVec 8) ++ List.replicate ((m + 1) * 8) 0#8 =
            List.replicate ((m + 1 + 1) * 8) 0#8 := by
          rw [List.eq_replicate_iff]
          refine ⟨by simp [List.length_replicate]; omega, fun x hx => ?_⟩
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.eq_of_mem_replicate h1
          · exact List.eq_of_mem_replicate h2
        rw [hrep, List.length_replicate] at h; exact h
      have hrdi1 : rb1.readReg64 .rdi = rb.readReg64 .rdi + 8#64 := rfl
      rw [hrdi1] at hrec hrbEq
      rw [hsp]
      refine step_bind X86.Entails.rfl hstep (by sep_perm) ?_
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsTo (rb.readReg64 .rdi) .full (List.replicate 8 0#8)) hrec)
      rw [hrbEq, hjoin]; sep_perm

/-! ## 2. `MuslSigactionGlobals`, Validity Predicates, & Placement -/

public section

/-- Pure value invariant on musl's `sigaction` `.bss` globals
    (`handler_set`, `unmask_done`, `__eintr_valid_flag`). -/
@[expose] def MuslSigactionGlobalsInv (_hs : BitVec 64) (unmask eintr : BitVec 32) : Prop :=
  (unmask = 0#32 ∨ unmask = 1#32) ∧ (eintr = 0#32 ∨ eintr = 1#32)

theorem MuslSigactionGlobalsInv_init : MuslSigactionGlobalsInv 0#64 0#32 0#32 :=
  ⟨Or.inl rfl, Or.inl rfl⟩

/-- Spatial ownership of musl's `sigaction` `.bss` globals (`handler_setAtom`,
    `unmask_doneAtom`, `eintr_valid_flagAtom`) together with `MuslSigactionGlobalsInv`. -/
@[expose] def MuslSigactionGlobals (pl : LinkPlacement) : X86.SepProp :=
  ∃ₛ (hs : BitVec 64) (unmask eintr : BitVec 32),
    ⌜MuslSigactionGlobalsInv hs unmask eintr⌝ ∗
    X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs ∗
    X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask ∗
    X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full eintr

/-- Initialize `MuslSigactionGlobals pl` from the zero-initialized `.bss` atoms. -/
theorem muslSigactionGlobals_init (pl : LinkPlacement) :
    (BssDataAtomInit handler_setAtom pl ∗
      BssDataAtomInit unmask_doneAtom pl ∗
      BssDataAtomInit eintr_valid_flagAtom pl) ⊢
      MuslSigactionGlobals pl := by
  dsimp only [BssDataAtomInit, AtomSep.ObjLink.BssDataAtomInitG, x86RelocArch,
    MuslSigactionGlobals, X86.ptsToU64, X86.ptsToU32, X86.ptsTo]
  have hsz_hs : handler_setAtom.size = 8 := rfl
  have hsz_un : unmask_doneAtom.size = 4 := rfl
  have hsz_ei : eintr_valid_flagAtom.size = 4 := rfl
  have hid_hs : handler_setAtom.id = handler_setAtomId := rfl
  have hid_un : unmask_doneAtom.id = unmask_doneAtomId := rfl
  have hid_ei : eintr_valid_flagAtom.id = eintr_valid_flagAtomId := rfl
  have hrep8 : List.replicate 8 (0#8 : BitVec 8) = AsmCore.leBytes64 0#64 := rfl
  have hrep4 : List.replicate 4 (0#8 : BitVec 8) = AsmCore.leBytes32 0#32 := rfl
  rw [hsz_hs, hsz_un, hsz_ei, hid_hs, hid_un, hid_ei, hrep8, hrep4]
  change (X86.ptsTo (pl.atomAddr handler_setAtomId) .full (AsmCore.leBytes64 0#64) ∗
    X86.ptsTo (pl.atomAddr unmask_doneAtomId) .full (AsmCore.leBytes32 0#32) ∗
    X86.ptsTo (pl.atomAddr eintr_valid_flagAtomId) .full (AsmCore.leBytes32 0#32)) ⊢ _
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (0#64 : BitVec 64))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (0#32 : BitVec 32))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (0#32 : BitVec 32))
  exact X86.pure_sepConj_intro_left MuslSigactionGlobalsInv_init (by sep_perm)

/-- Valid changeable non-`SIGABRT` musl signal number (`1..31` or `35..64`, excluding `SIGABRT = 6`,
    `SIGKILL = 9`, `SIGSTOP = 19`, and musl-internal signals `32..34`). -/
@[expose] def ValidMuslSignum (signum : BitVec 32) : Prop :=
  1 ≤ signum.toNat ∧
  signum.toNat ≤ 64 ∧
  signum ≠ AsmCore.LINUX_SIGABRT ∧
  signum ≠ AsmCore.LINUX_SIGKILL ∧
  signum ≠ AsmCore.LINUX_SIGSTOP ∧
  (signum.toNat < 32 ∨ 35 ≤ signum.toNat)

/-- User-space and kernel validity for `sigaction(signum, act, oldact)` (`act ≠ 0`):
    `actBs` is a 152-byte musl `struct sigaction` (`sa_handler` at `+0`, `sa_mask` at `+8`,
    `sa_flags` at `+0x88`), `signum` satisfies `ValidMuslSignum`, and `sa_handler` is
    `SIG_DFL` (`0`), `SIG_IGN` (`1`), or a custom handler on `SIGSEGV` (`11`) / `SIGBUS` (`7`). -/
@[expose] def ValidMuslSigactionSet (signum : BitVec 32) (actBs : List (BitVec 8)) : Prop :=
  actBs.length = 152 ∧
  ValidMuslSignum signum ∧
  (AsmCore.word64OfBytesLE actBs 0 = AsmCore.SIG_DFL ∨
   AsmCore.word64OfBytesLE actBs 0 = AsmCore.SIG_IGN ∨
   signum = AsmCore.LINUX_SIGSEGV ∨
   signum = AsmCore.LINUX_SIGBUS)

/-- Write the kernel-returned `oldSa` fields (`sa_handler` at `+0`, `sa_mask[0..8)` at `+8`,
    `sa_flags` at `+0x88`) into an existing 152-byte musl `struct sigaction` buffer `oldBs`. -/
@[expose] def muslWriteOldSigaction (oldBs : List (BitVec 8)) (oldSa : AsmCore.SigAction) :
    List (BitVec 8) :=
  AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice oldBs 0 (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask))
    0x88 (AsmCore.leBytes32 (oldSa.flags.truncate 32))

@[simp] theorem length_muslWriteOldSigaction {oldBs : List (BitVec 8)} (oldSa : AsmCore.SigAction)
    (hlen : oldBs.length = 152) :
    (muslWriteOldSigaction oldBs oldSa).length = 152 := by
  unfold muslWriteOldSigaction
  have h16 : (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask).length = 16 := rfl
  have h4 : (AsmCore.leBytes32 (oldSa.flags.truncate 32)).length = 4 := rfl
  have hw1 : (AtomSep.Pure.writeSlice oldBs 0
      (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask)).length = 152 := by
    rw [AtomSep.Pure.writeSlice_length (by omega), hlen]
  rw [AtomSep.Pure.writeSlice_length (by omega), hw1]

theorem ValidMuslSignum.sle_zero_false {signum : BitVec 32} (h : ValidMuslSignum signum) :
    signum.sle 0#32 = false := by
  obtain ⟨hlo, hhi, _⟩ := h
  have hmsb : signum.msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [decide_eq_false_iff_not]; omega
  have hm0 : (0#32 : BitVec 32).msb = false := rfl
  have ht0 : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [BitVec.sle_eq_decide]
  simp only [BitVec.toInt_eq_msb_cond, hmsb, hm0, ht0, Bool.false_eq_true, ↓reduceIte,
    decide_eq_false_iff_not]
  omega

private theorem word64OfBytesLE_append_leBytes64_zero_sa (v : BitVec 64) (rest : List (BitVec 8)) :
    AsmCore.word64OfBytesLE (AsmCore.leBytes64 v ++ rest) 0 = v := by
  have h := AtomSep.Pure.word64OfBytesLE_leBytes64 v
  unfold AsmCore.word64OfBytesLE at h ⊢
  simp only [Nat.zero_add, AsmCore.leBytes64, List.cons_append, List.nil_append] at h ⊢
  exact h

theorem ValidMuslSigactionSet.toKernel {signum : BitVec 32} {actBs : List (BitVec 8)}
    (h : ValidMuslSigactionSet signum actBs)
    (flags64 restorer mask64 : BitVec 64) :
    AtomSep.ValidRtSigactionSet signum
      (AsmCore.leBytes64 (AsmCore.word64OfBytesLE actBs 0) ++ AsmCore.leBytes64 flags64 ++
        AsmCore.leBytes64 restorer ++ AsmCore.leBytes64 mask64) := by
  obtain ⟨_, hsig, hdisp⟩ := h
  refine ⟨rfl, hsig.sle_zero_false, hsig.2.1, hsig.2.2.2.1, hsig.2.2.2.2.1, ?_⟩
  have hw0 : AsmCore.word64OfBytesLE
      (AsmCore.leBytes64 (AsmCore.word64OfBytesLE actBs 0) ++ AsmCore.leBytes64 flags64 ++
        AsmCore.leBytes64 restorer ++ AsmCore.leBytes64 mask64) 0 = AsmCore.word64OfBytesLE actBs 0 := by
    simp only [List.append_assoc, word64OfBytesLE_append_leBytes64_zero_sa]
  rw [hw0]; exact hdisp

/-- Link-placement requirements for `__libc_sigaction`, `__sigaction`/`sigaction`, and `signal`. -/
structure MuslRustX86SigactionPlacement (pl : LinkPlacement) : Prop where
  hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false
  hEintrAddr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtomId
  hEintrDef : pl.isUndefWeakTarget (.sym "__eintr_valid_flag" false) = false
  hRestoreRtDef : pl.isUndefWeakTarget (.sym "__restore_rt" false) = false
  hMemcpyAddr : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId
  hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false
  hSyscallRetAddr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId
  hSyscallRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false
  hLibcSigactionAddr : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtomId
  hLibcSigactionDef : pl.isUndefWeakTarget (.sym "__libc_sigaction" false) = false
  hSigactionAddr : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtomId
  hSigactionDef : pl.isUndefWeakTarget (.sym "__sigaction" false) = false

/-- Persistent code bundle for `__libc_sigaction`. -/
@[expose] def libcSigactionCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded libc_sigactionAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance sepPersistent_libcSigactionCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (libcSigactionCodeBundle pl) := by
  unfold libcSigactionCodeBundle; infer_instance

/-- Persistent code bundle for `__sigaction` / `sigaction`. -/
@[expose] def sigactionCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded sigactionAtom pl ∗ libcSigactionCodeBundle pl

instance sepPersistent_sigactionCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (sigactionCodeBundle pl) := by
  unfold sigactionCodeBundle; infer_instance

/-- Persistent code bundle for `signal` / `__sysv_signal` / `bsd_signal`. -/
@[expose] def sysvSignalCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded sysv_signalAtom pl ∗ sigactionCodeBundle pl

instance sepPersistent_sysvSignalCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (sysvSignalCodeBundle pl) := by
  unfold sysvSignalCodeBundle; infer_instance

/-! ## 3. `__libc_sigaction` Specifications (`stackNeed := 144`) -/

/-- `__libc_sigaction(sig, NULL, NULL)` (`act = 0`, `oldact = 0`). -/
@[expose] def libcSigactionQueryNullFnSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 144
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sig :: .int .w64 act :: .int .w64 old :: _ =>
            ⌜ValidMuslSignum (sig.truncate 32) ∧ act = 0#64 ∧ old = 0#64⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ }

/-- `__libc_sigaction(sig, NULL, oldact)` over uninitialized `oldact` slices (`+0..16`, `+0x88..0x8c`). -/
@[expose] def libcSigactionQueryOldUninitFnSpec (oldPtr : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 144
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sig :: .int .w64 act :: .int .w64 old :: _ =>
            ⌜ValidMuslSignum (sig.truncate 32) ∧ act = 0#64 ∧
              old = oldPtr ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64⌝ ∗
            X86.ptsToUninit oldPtr 16 ∗ X86.ptsToUninit (oldPtr + 0x88#64) 4
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ oldSa : AsmCore.SigAction,
          ⌜rets = [.int .w64 0#64]⌝ ∗
          X86.ptsTo oldPtr .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
          X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32)) }

/-- `__libc_sigaction(sig, NULL, oldact)` over uninitialized `oldact` slices under `sigActionsOwn acts`. -/
@[expose] def libcSigactionQueryOldOwnUninitFnSpec (oldPtr : BitVec 64)
    (acts : BitVec 32 → AsmCore.SigAction) : FnSpec where
  cc := sysv6Cc
  stackNeed := 144
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sig :: .int .w64 act :: .int .w64 old :: _ =>
            ⌜ValidMuslSignum (sig.truncate 32) ∧ act = 0#64 ∧
              old = oldPtr ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64⌝ ∗
            X86.sigActionsOwn acts ∗
            X86.ptsToUninit oldPtr 16 ∗ X86.ptsToUninit (oldPtr + 0x88#64) 4
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | .int .w64 sig :: _ =>
            ⌜rets = [.int .w64 0#64]⌝ ∗
            X86.sigActionsOwn acts ∗
            X86.ptsTo oldPtr .full (AsmCore.leBytes64 (acts (sig.truncate 32)).handler ++
              AsmCore.leBytes64 (acts (sig.truncate 32)).mask) ∗
            X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 ((acts (sig.truncate 32)).flags.truncate 32))
        | _ => ⌜False⌝ }

/-- `__libc_sigaction(sig, NULL, oldact)` over an initialized 152-byte `oldBs` buffer. -/
@[expose] def libcSigactionQueryOldFnSpec (oldPtr : BitVec 64) (oldBs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 144
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sig :: .int .w64 act :: .int .w64 old :: _ =>
            ⌜ValidMuslSignum (sig.truncate 32) ∧ act = 0#64 ∧
              old = oldPtr ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64 ∧ oldBs.length = 152⌝ ∗
            X86.ptsTo oldPtr .full oldBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ oldSa : AsmCore.SigAction,
          ⌜rets = [.int .w64 0#64]⌝ ∗
          X86.ptsTo oldPtr .full (muslWriteOldSigaction oldBs oldSa) }

/-- `__libc_sigaction(sig, act, NULL)` (`act ≠ 0`, `oldact = 0`). -/
@[expose] def libcSigactionSetNullFnSpec (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction)
    (actPtr : BitVec 64) (actBs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 144
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sig :: .int .w64 act :: .int .w64 old :: _ =>
            ⌜act = actPtr ∧ actPtr ≠ 0#64 ∧ actPtr.toNat + 152 ≤ 2 ^ 64 ∧ old = 0#64 ∧
              ValidMuslSigactionSet (sig.truncate 32) actBs⌝ ∗
            X86.sigActionsOwn acts ∗
            X86.sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            X86.ptsTo actPtr dqAct actBs
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | .int .w64 sig :: _ =>
            ⌜rets = [.int .w64 0#64]⌝ ∗
            (∃ₛ newSa : AsmCore.SigAction,
              X86.sigActionsOwn (AtomSep.updateSigActions acts (sig.truncate 32) newSa)) ∗
            X86.sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            X86.ptsTo actPtr dqAct actBs
        | _ => ⌜False⌝ }

/-- `__libc_sigaction(sig, act, oldact)` (`act ≠ 0`, `oldact ≠ 0`) over uninitialized `oldact` slices. -/
@[expose] def libcSigactionSetOldUninitFnSpec (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction)
    (actPtr oldPtr : BitVec 64) (actBs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 144
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sig :: .int .w64 act :: .int .w64 old :: _ =>
            ⌜act = actPtr ∧ actPtr ≠ 0#64 ∧ actPtr.toNat + 152 ≤ 2 ^ 64 ∧
              old = oldPtr ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64 ∧
              ValidMuslSigactionSet (sig.truncate 32) actBs⌝ ∗
            X86.sigActionsOwn acts ∗
            X86.sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            X86.ptsTo actPtr dqAct actBs ∗
            X86.ptsToUninit oldPtr 16 ∗
            X86.ptsToUninit (oldPtr + 0x88#64) 4
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | .int .w64 sig :: _ =>
            ∃ₛ newSa : AsmCore.SigAction,
              ⌜rets = [.int .w64 0#64]⌝ ∗
              X86.sigActionsOwn (AtomSep.updateSigActions acts (sig.truncate 32) newSa) ∗
              X86.sigMaskOwn 0#64 ∗
              MuslSigactionGlobals pl ∗
              X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              X86.ptsTo actPtr dqAct actBs ∗
              X86.ptsTo oldPtr .full (AsmCore.leBytes64 (acts (sig.truncate 32)).handler ++
                AsmCore.leBytes64 (acts (sig.truncate 32)).mask) ∗
              X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 ((acts (sig.truncate 32)).flags.truncate 32))
        | _ => ⌜False⌝ }

/-- `__libc_sigaction(sig, act, oldact)` (`act ≠ 0`, `oldact ≠ 0`) over a 152-byte `oldBs` buffer. -/
@[expose] def libcSigactionSetOldFnSpec (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction)
    (actPtr oldPtr : BitVec 64) (actBs oldBs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 144
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sig :: .int .w64 act :: .int .w64 old :: _ =>
            ⌜act = actPtr ∧ actPtr ≠ 0#64 ∧ actPtr.toNat + 152 ≤ 2 ^ 64 ∧
              old = oldPtr ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64 ∧
              oldBs.length = 152 ∧
              ValidMuslSigactionSet (sig.truncate 32) actBs⌝ ∗
            X86.sigActionsOwn acts ∗
            X86.sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            X86.ptsTo actPtr dqAct actBs ∗
            X86.ptsTo oldPtr .full oldBs
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | .int .w64 sig :: _ =>
            ∃ₛ newSa : AsmCore.SigAction,
              ⌜rets = [.int .w64 0#64]⌝ ∗
              X86.sigActionsOwn (AtomSep.updateSigActions acts (sig.truncate 32) newSa) ∗
              X86.sigMaskOwn 0#64 ∗
              MuslSigactionGlobals pl ∗
              X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              X86.ptsTo actPtr dqAct actBs ∗
              X86.ptsTo oldPtr .full (muslWriteOldSigaction oldBs (acts (sig.truncate 32)))
        | _ => ⌜False⌝ }

end -- public section

/-! ## 4. Shared `__libc_sigaction` Proof Helpers -/

private theorem libc_sigaction_relocs_eq :
    libc_sigactionAtom.relocs = [
      { offset := 0x32, kind := .pc32, target := .atom handler_setAtomId 0, addend := (-4) },
      { offset := 0x4d, kind := .pc32, target := .sym "__libc" false, addend := (-4) },
      { offset := 0x56, kind := .pc32, target := .atom unmask_doneAtomId 0, addend := (-4) },
      { offset := 0x83, kind := .pc32, target := .atom unmask_doneAtomId 0, addend := (-8) },
      { offset := 0xa5, kind := .pc32, target := .sym "__eintr_valid_flag" false, addend := (-4) },
      { offset := 0xde, kind := .pc32, target := .sym "__restore_rt" false, addend := (-4) },
      { offset := 0xe8, kind := .plt32, target := .sym "memcpy" false, addend := (-4) },
      { offset := 0x11b, kind := .plt32, target := .sym "__syscall_ret" false, addend := (-4) },
      { offset := 0x151, kind := .plt32, target := .sym "memcpy" false, addend := (-4) }] := by
  decide +kernel

private theorem libc_sigaction_notTls (r : RelocSite) :
    notTlsPaired libc_sigactionAtom.relocs r := by
  intro r1 hr1
  rw [libc_sigaction_relocs_eq] at hr1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
  rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

private theorem libc_sigaction_len : libc_sigactionAtom.bytes.length = 357 := by decide +kernel

private theorem split_musl_old_ptsTo (oldPtr : BitVec 64) (oldBs : List (BitVec 8))
    (hlen : oldBs.length = 152) (hlim : oldPtr.toNat + 152 ≤ 2 ^ 64) :
    X86.ptsTo oldPtr .full oldBs =
      X86.ptsTo oldPtr .full (oldBs.take 16) ∗
      X86.ptsTo (oldPtr + 16#64) .full ((oldBs.drop 16).take 120) ∗
      X86.ptsTo (oldPtr + 0x88#64) .full ((oldBs.drop 136).take 4) ∗
      X86.ptsTo (oldPtr + 0x8c#64) .full (oldBs.drop 140) := by
  have h1 := X86.ptsTo_append (addr := oldPtr) (q := .full)
    (bs1 := oldBs.take 16) (bs2 := oldBs.drop 16)
    (by rw [List.length_take, List.length_drop]; omega)
  rw [List.take_append_drop, show (oldBs.take 16).length = 16 by rw [List.length_take]; omega] at h1
  have h2 := X86.ptsTo_append (addr := oldPtr + 16#64) (q := .full)
    (bs1 := (oldBs.drop 16).take 120) (bs2 := (oldBs.drop 16).drop 120)
    (by simp only [List.length_take, List.length_drop, hlen]
        have h16 : (oldPtr + 16#64).toNat = oldPtr.toNat + 16 := by
          rw [BitVec.toNat_add]; change (oldPtr.toNat + 16) % 2 ^ 64 = oldPtr.toNat + 16
          exact Nat.mod_eq_of_lt (by omega)
        omega)
  rw [List.take_append_drop, List.drop_drop,
      show ((oldBs.drop 16).take 120).length = 120 by rw [List.length_take, List.length_drop]; omega,
      show oldPtr + 16#64 + BitVec.ofNat 64 120 = oldPtr + 0x88#64 from bv64_add2_sa _ _ _ _ rfl,
      show 120 + 16 = 136 by decide] at h2
  have h3 := X86.ptsTo_append (addr := oldPtr + 0x88#64) (q := .full)
    (bs1 := (oldBs.drop 136).take 4) (bs2 := (oldBs.drop 136).drop 4)
    (by simp only [List.length_take, List.length_drop, hlen]
        have h88 : (oldPtr + 0x88#64).toNat = oldPtr.toNat + 136 := by
          rw [BitVec.toNat_add]; change (oldPtr.toNat + 136) % 2 ^ 64 = oldPtr.toNat + 136
          exact Nat.mod_eq_of_lt (by omega)
        omega)
  rw [List.take_append_drop, List.drop_drop,
      show ((oldBs.drop 136).take 4).length = 4 by rw [List.length_take, List.length_drop]; omega,
      show oldPtr + 0x88#64 + BitVec.ofNat 64 4 = oldPtr + 0x8c#64 from bv64_add2_sa _ _ _ _ rfl,
      show 4 + 136 = 140 by decide] at h3
  rw [h1, h2, h3]

private theorem muslWriteOldSigaction_eq_append (oldBs : List (BitVec 8)) (oldSa : AsmCore.SigAction)
    (_hlen : oldBs.length = 152) :
    muslWriteOldSigaction oldBs oldSa =
      (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ++
      ((oldBs.drop 16).take 120 ++
        (AsmCore.leBytes32 (oldSa.flags.truncate 32) ++ oldBs.drop 140)) := by
  unfold muslWriteOldSigaction AtomSep.Pure.writeSlice
  have h16 : (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask).length = 16 := rfl
  have h4 : (AsmCore.leBytes32 (oldSa.flags.truncate 32)).length = 4 := rfl
  simp only [List.take_zero, List.nil_append, Nat.zero_add, h16, h4]
  have hd : ((AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ++ oldBs.drop 16).drop 140 =
      oldBs.drop 140 := by
    rw [List.drop_append, h16, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
  have ht : ((AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ++ oldBs.drop 16).take 136 =
      (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ++ (oldBs.drop 16).take 120 := by
    rw [List.take_append, h16, List.take_of_length_le (by omega)]
  rw [show (0x88 : Nat) = 136 from rfl, show (136 + 4 : Nat) = 140 from rfl, hd, ht]
  simp only [List.append_assoc]

private theorem join_musl_old_ptsTo (oldPtr : BitVec 64) (oldBs : List (BitVec 8))
    (oldSa : AsmCore.SigAction) (hlen : oldBs.length = 152) (hlim : oldPtr.toNat + 152 ≤ 2 ^ 64) :
    (X86.ptsTo oldPtr .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
      X86.ptsTo (oldPtr + 16#64) .full ((oldBs.drop 16).take 120) ∗
      X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32)) ∗
      X86.ptsTo (oldPtr + 0x8c#64) .full (oldBs.drop 140)) =
      X86.ptsTo oldPtr .full (muslWriteOldSigaction oldBs oldSa) := by
  symm; rw [muslWriteOldSigaction_eq_append oldBs oldSa hlen]
  have h16 : (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask).length = 16 := rfl
  have h120 : ((oldBs.drop 16).take 120).length = 120 := by rw [List.length_take, List.length_drop]; omega
  have h4 : (AsmCore.leBytes32 (oldSa.flags.truncate 32)).length = 4 := rfl
  have h12 : (oldBs.drop 140).length = 12 := by rw [List.length_drop]; omega
  have h1 := X86.ptsTo_append (addr := oldPtr) (q := .full)
    (bs1 := AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask)
    (bs2 := (oldBs.drop 16).take 120 ++ (AsmCore.leBytes32 (oldSa.flags.truncate 32) ++ oldBs.drop 140))
    (by simp only [List.length_append, h16, h120, h4, h12]; omega)
  rw [h16] at h1
  have h2 := X86.ptsTo_append (addr := oldPtr + 16#64) (q := .full)
    (bs1 := (oldBs.drop 16).take 120)
    (bs2 := AsmCore.leBytes32 (oldSa.flags.truncate 32) ++ oldBs.drop 140)
    (by simp only [List.length_append, h120, h4, h12]
        have h16a : (oldPtr + 16#64).toNat = oldPtr.toNat + 16 := by
          rw [BitVec.toNat_add]; change (oldPtr.toNat + 16) % 2 ^ 64 = oldPtr.toNat + 16
          exact Nat.mod_eq_of_lt (by omega)
        omega)
  rw [h120, show oldPtr + 16#64 + BitVec.ofNat 64 120 = oldPtr + 0x88#64 from bv64_add2_sa _ _ _ _ rfl] at h2
  have h3 := X86.ptsTo_append (addr := oldPtr + 0x88#64) (q := .full)
    (bs1 := AsmCore.leBytes32 (oldSa.flags.truncate 32))
    (bs2 := oldBs.drop 140)
    (by simp only [h4, h12]
        have h88a : (oldPtr + 0x88#64).toNat = oldPtr.toNat + 136 := by
          rw [BitVec.toNat_add]; change (oldPtr.toNat + 136) % 2 ^ 64 = oldPtr.toNat + 136
          exact Nat.mod_eq_of_lt (by omega)
        omega)
  rw [h4, show oldPtr + 0x88#64 + BitVec.ofNat 64 4 = oldPtr + 0x8c#64 from bv64_add2_sa _ _ _ _ rfl] at h3
  rw [h1, h2, h3]

private theorem sigAction_toBytes_split (addr : BitVec 64) (sa : AsmCore.SigAction)
    (hlim : addr.toNat + 32 ≤ 2 ^ 64) :
    X86.ptsTo addr .full (AsmCore.SigAction.toBytes sa) =
      X86.ptsToU64 addr .full sa.handler ∗
      X86.ptsToU64 (addr + 8#64) .full sa.flags ∗
      X86.ptsToU64 (addr + 0x10#64) .full sa.restorer ∗
      X86.ptsTo (addr + 0x18#64) .full (AsmCore.leBytes64 sa.mask) := by
  dsimp only [AsmCore.SigAction.toBytes, X86.ptsToU64]
  have h8 : ∀ v : BitVec 64, (AsmCore.leBytes64 v).length = 8 := fun _ => rfl
  simp only [List.append_assoc]
  have h1 := X86.ptsTo_append (addr := addr) (q := .full)
    (bs1 := AsmCore.leBytes64 sa.handler)
    (bs2 := AsmCore.leBytes64 sa.flags ++ (AsmCore.leBytes64 sa.restorer ++ AsmCore.leBytes64 sa.mask))
    (by simp only [List.length_append, h8]; omega)
  have h2 := X86.ptsTo_append (addr := addr + 8#64) (q := .full)
    (bs1 := AsmCore.leBytes64 sa.flags)
    (bs2 := AsmCore.leBytes64 sa.restorer ++ AsmCore.leBytes64 sa.mask)
    (by simp only [List.length_append, h8]
        have ha : (addr + 8#64).toNat = addr.toNat + 8 := by
          rw [BitVec.toNat_add]; change (addr.toNat + 8) % 2 ^ 64 = addr.toNat + 8
          exact Nat.mod_eq_of_lt (by omega)
        omega)
  have h3 := X86.ptsTo_append (addr := addr + 0x10#64) (q := .full)
    (bs1 := AsmCore.leBytes64 sa.restorer) (bs2 := AsmCore.leBytes64 sa.mask)
    (by simp only [h8]
        have ha : (addr + 0x10#64).toNat = addr.toNat + 16 := by
          rw [BitVec.toNat_add]; change (addr.toNat + 16) % 2 ^ 64 = addr.toNat + 16
          exact Nat.mod_eq_of_lt (by omega)
        omega)
  rw [h8] at h1 h2 h3
  rw [show addr + 8#64 + 8#64 = addr + 0x10#64 from bv64_add2_sa _ _ _ _ rfl] at h2
  rw [show addr + 0x10#64 + 8#64 = addr + 0x18#64 from bv64_add2_sa _ _ _ _ rfl] at h3
  rw [h1, h2, h3]

private theorem split_musl_act_ptsTo (actPtr : BitVec 64) (qAct : Dfrac) (actBs : List (BitVec 8))
    (hlen : actBs.length = 152) (hlim : actPtr.toNat + 152 ≤ 2 ^ 64) :
    X86.ptsTo actPtr qAct actBs =
      X86.ptsToU64 actPtr qAct (AsmCore.word64OfBytesLE actBs 0) ∗
      X86.ptsTo (actPtr + 8#64) qAct ((actBs.drop 8).take 8) ∗
      X86.ptsTo (actPtr + 16#64) qAct ((actBs.drop 16).take 120) ∗
      X86.ptsToU32 (actPtr + 0x88#64) qAct (AsmCore.word32OfBytesLE actBs 0x88) ∗
      X86.ptsTo (actPtr + 0x8c#64) qAct (actBs.drop 140) := by
  have htk8 : AsmCore.leBytes64 (AsmCore.word64OfBytesLE actBs 0) = actBs.take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (off := 0) (by omega)
  have htk4 : AsmCore.leBytes32 (AsmCore.word32OfBytesLE actBs 0x88) = (actBs.drop 136).take 4 :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (off := 0x88) (by omega)
  dsimp only [X86.ptsToU64, X86.ptsToU32]; rw [htk8, htk4]
  have h1 := X86.ptsTo_append (addr := actPtr) (q := qAct)
    (bs1 := actBs.take 8) (bs2 := actBs.drop 8)
    (by simp only [List.length_take, List.length_drop, hlen]; omega)
  rw [List.take_append_drop, show (actBs.take 8).length = 8 by rw [List.length_take]; omega] at h1
  have h2 := X86.ptsTo_append (addr := actPtr + 8#64) (q := qAct)
    (bs1 := (actBs.drop 8).take 8) (bs2 := (actBs.drop 8).drop 8)
    (by simp only [List.length_take, List.length_drop, hlen]
        have ha : (actPtr + 8#64).toNat = actPtr.toNat + 8 := by
          rw [BitVec.toNat_add]; change (actPtr.toNat + 8) % 2 ^ 64 = actPtr.toNat + 8
          exact Nat.mod_eq_of_lt (by omega)
        omega)
  rw [List.take_append_drop, List.drop_drop,
      show ((actBs.drop 8).take 8).length = 8 by rw [List.length_take, List.length_drop]; omega,
      show actPtr + 8#64 + 8#64 = actPtr + 16#64 from bv64_add2_sa _ _ _ _ rfl] at h2
  have h3 := X86.ptsTo_append (addr := actPtr + 16#64) (q := qAct)
    (bs1 := (actBs.drop 16).take 120) (bs2 := (actBs.drop 16).drop 120)
    (by simp only [List.length_take, List.length_drop, hlen]
        have ha : (actPtr + 16#64).toNat = actPtr.toNat + 16 := by
          rw [BitVec.toNat_add]; change (actPtr.toNat + 16) % 2 ^ 64 = actPtr.toNat + 16
          exact Nat.mod_eq_of_lt (by omega)
        omega)
  rw [List.take_append_drop, List.drop_drop,
      show ((actBs.drop 16).take 120).length = 120 by rw [List.length_take, List.length_drop]; omega,
      show actPtr + 16#64 + BitVec.ofNat 64 120 = actPtr + 0x88#64 from bv64_add2_sa _ _ _ _ rfl,
      show 120 + 16 = 136 by decide] at h3
  have h4 := X86.ptsTo_append (addr := actPtr + 0x88#64) (q := qAct)
    (bs1 := (actBs.drop 136).take 4) (bs2 := (actBs.drop 136).drop 4)
    (by simp only [List.length_take, List.length_drop, hlen]
        have ha : (actPtr + 0x88#64).toNat = actPtr.toNat + 136 := by
          rw [BitVec.toNat_add]; change (actPtr.toNat + 136) % 2 ^ 64 = actPtr.toNat + 136
          exact Nat.mod_eq_of_lt (by omega)
        omega)
  rw [List.take_append_drop, List.drop_drop,
      show ((actBs.drop 136).take 4).length = 4 by rw [List.length_take, List.length_drop]; omega,
      show actPtr + 0x88#64 + 4#64 = actPtr + 0x8c#64 from bv64_add2_sa _ _ _ _ rfl,
      show 4 + 136 = 140 by decide] at h4
  rw [h1, h2, h3, h4]

private theorem codeAt_libc_chunk {pl : LinkPlacement} {slice chunk : List (BitVec 8)}
    {off len : Nat} (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hchunk : sliceHasNoReloc libc_sigactionAtom.relocs off len = true ∧
      (libc_sigactionAtom.bytes.drop off).take len = chunk)
    (hle : off + len ≤ 357) :
    X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ⊢
      X86.codeAt (pl.atomAddr libc_sigactionAtomId + BitVec.ofNat 64 off) chunk :=
  codeAt_atom_noReloc_eq hreal hchunk.1 (by rw [libc_sigaction_len]; exact hle) hchunk.2

private theorem libc_sigaction_chunk_00 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0 0x0e = true ∧
    (libc_sigactionAtom.bytes.drop 0).take 0x0e =
      [0x41#8, 0x54#8, 0x41#8, 0x89#8, 0xfc#8, 0x55#8, 0x48#8, 0x89#8, 0xd5#8, 0x53#8,
       0x48#8, 0x83#8, 0xec#8, 0x40#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_chunk_0e :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x0e 0x19 = true ∧
    (libc_sigactionAtom.bytes.drop 0x0e).take 0x19 =
      [0x48#8, 0x85#8, 0xf6#8,
       0x0f#8, 0x84#8, 0x40#8, 0x01#8, 0x00#8, 0x00#8,
       0x48#8, 0x8b#8, 0x16#8,
       0x49#8, 0x89#8, 0xf0#8,
       0x48#8, 0x83#8, 0xfa#8, 0x01#8,
       0x0f#8, 0x86#8, 0x8a#8, 0x00#8, 0x00#8, 0x00#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_chunk_5a :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x5a 0x27 = true ∧
    (libc_sigactionAtom.bytes.drop 0x5a).take 0x27 =
      [0x85#8, 0xc0#8,
       0x75#8, 0x2d#8,
       0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x20#8,
       0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8,
       0x31#8, 0xd2#8,
       0x48#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8,
       0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x20#8,
       0xb8#8, 0x0e#8, 0x00#8, 0x00#8, 0x00#8,
       0x0f#8, 0x05#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_chunk_8b :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x8b 0x18 = true ∧
    (libc_sigactionAtom.bytes.drop 0x8b).take 0x18 =
      [0x41#8, 0x8b#8, 0x80#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8,
       0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x10#8,
       0x74#8, 0x05#8,
       0x49#8, 0x8b#8, 0x10#8,
       0xeb#8, 0x1a#8,
       0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_chunk_a9 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0xa9 0x32 = true ∧
    (libc_sigactionAtom.bytes.drop 0xa9).take 0x32 =
      [0xf0#8, 0x83#8, 0x0c#8, 0x24#8, 0x00#8,
       0x49#8, 0x8b#8, 0x10#8,
       0x41#8, 0x8b#8, 0x80#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8,
       0x0d#8, 0x00#8, 0x00#8, 0x00#8, 0x04#8,
       0x48#8, 0x89#8, 0x14#8, 0x24#8,
       0x49#8, 0x8d#8, 0x70#8, 0x08#8,
       0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8,
       0x48#8, 0x98#8,
       0x48#8, 0x8d#8, 0x7c#8, 0x24#8, 0x18#8,
       0xbb#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
       0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_chunk_ec :
    sliceHasNoReloc libc_sigactionAtom.relocs 0xec 0x1d = true ∧
    (libc_sigactionAtom.bytes.drop 0xec).take 0x1d =
      [0x48#8, 0x8d#8, 0x54#8, 0x24#8, 0x20#8,
       0x48#8, 0x85#8, 0xed#8,
       0x48#8, 0x89#8, 0xe6#8,
       0x48#8, 0x0f#8, 0x44#8, 0xd3#8,
       0x49#8, 0x63#8, 0xfc#8,
       0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8,
       0xb8#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_chunk_10b :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x10b 0x0c = true ∧
    (libc_sigactionAtom.bytes.drop 0x10b).take 0x0c =
      [0x48#8, 0x89#8, 0xc3#8,
       0x48#8, 0x85#8, 0xed#8,
       0x74#8, 0x04#8,
       0x85#8, 0xc0#8,
       0x74#8, 0x17#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_chunk_128 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x128 0x28 = true ∧
    (libc_sigactionAtom.bytes.drop 0x128).take 0x28 =
      [0x31#8, 0xd2#8,
       0x31#8, 0xf6#8,
       0xeb#8, 0xcd#8,
       0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x20#8,
       0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x38#8,
       0x48#8, 0x8d#8, 0x7d#8, 0x08#8,
       0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8,
       0x48#8, 0x89#8, 0x45#8, 0x00#8,
       0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x28#8,
       0x89#8, 0x85#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_chunk_155 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x155 0x10 = true ∧
    (libc_sigactionAtom.bytes.drop 0x155).take 0x10 =
      [0xeb#8, 0xc0#8,
       0x48#8, 0x85#8, 0xd2#8,
       0x74#8, 0xcc#8,
       0x48#8, 0x8d#8, 0x54#8, 0x24#8, 0x20#8,
       0x31#8, 0xf6#8,
       0xeb#8, 0x96#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem decode_push_r12 : X86.decode [0x41#8, 0x54#8] = some (.push .Q64 (.reg .r12), 2) := rfl
private theorem decode_mov_r12d_edi : X86.decode [0x41#8, 0x89#8, 0xfc#8] = some (.mov .D32 (.reg .r12) (.reg .rdi), 3) := rfl
private theorem decode_push_rbp : X86.decode [0x55#8] = some (.push .Q64 (.reg .rbp), 1) := rfl
private theorem decode_mov_rbp_rdx : X86.decode [0x48#8, 0x89#8, 0xd5#8] = some (.mov .Q64 (.reg .rbp) (.reg .rdx), 3) := rfl
private theorem decode_push_rbx : X86.decode [0x53#8] = some (.push .Q64 (.reg .rbx), 1) := rfl
private theorem decode_sub_rsp_40 : X86.decode [0x48#8, 0x83#8, 0xec#8, 0x40#8] = some (.alu .sub .Q64 (.reg .rsp) (.imm 0x40#64), 4) := rfl
private theorem decode_pop_rbx : X86.decode [0x5b#8] = some (.pop .Q64 (.reg .rbx), 1) := rfl
private theorem decode_pop_rbp : X86.decode [0x5d#8] = some (.pop .Q64 (.reg .rbp), 1) := rfl
private theorem decode_pop_r12 : X86.decode [0x41#8, 0x5c#8] = some (.pop .Q64 (.reg .r12), 2) := rfl

private theorem libc_sigaction_prologue_core {cfg : RunCfg} {base : BitVec 64}
    {slice : List (BitVec 8)} {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x54#8])
    (hc02 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0x41#8, 0x89#8, 0xfc#8])
    (hc05 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0x55#8])
    (hc06 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x48#8, 0x89#8, 0xd5#8])
    (hc09 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x53#8])
    (hc0a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x0a#64) [0x48#8, 0x83#8, 0xec#8, 0x40#8])
    (hcont : ∀ (rb0e : X86Regs),
      let rsp := rb.readReg64 .rsp
      rb0e.readReg64 .rdi = rb.readReg64 .rdi →
      rb0e.readReg64 .rsi = rb.readReg64 .rsi →
      rb0e.readReg64 .rdx = rb.readReg64 .rdx →
      rb0e.readReg64 .rbp = rb.readReg64 .rdx →
      rb0e.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64 →
      rb0e.readReg64 .rsp = rsp - 0x58#64 →
      rb0e.rflags.df = rb.rflags.df →
      rb0e.readReg64 .r13 = rb.readReg64 .r13 →
      rb0e.readReg64 .r14 = rb.readReg64 .r14 →
      rb0e.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 0x0e#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb0e ∗
          X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ F) post) :
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToUninit (rsp - 0x18#64) 8 ∗
        X86.ptsToUninit (rsp - 0x10#64) 8 ∗
        X86.ptsToUninit (rsp - 8#64) 8 ∗ F) post := by
  intro rsp
  let rsp1 := rsp - 0x58#64
  -- 00: push %r12
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  refine step_bind hc00 (step_push_reg64_eq (rb := rb) (rb' := rb1) (src := .r12)
    (newRsp := rsp - 8#64) (v := rb.readReg64 .r12)
    (hext _) (by decide) (by decide) decode_push_r12 rfl rfl rfl rfl) (by sep_perm) ?_
  -- 02: mov %edi, %r12d
  let rb2 := rb1.writeReg64 .r12 (((rb.readReg64 .rdi).truncate 32).zeroExtend 64)
  have hrb2_eq : rb1.writeReg64 .r12 (((rb1.readReg64 .rdi).truncate 32).zeroExtend 64) = rb2 := by
    dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne_sa _ (by decide)]
  refine step_bind hc02 (step_mov_reg32_reg32_eq (rb := rb1) (rb' := rb2) (dst := .r12) (src := .rdi)
    (hext _) (by decide) (by decide) decode_mov_r12d_edi (bv64_add2_sa _ _ _ _ rfl) hrb2_eq) (by sep_perm) ?_
  -- 05: push %rbp
  let rb3 := rb2.writeReg64 .rsp (rsp - 0x10#64)
  have hsp2 : rb2.readReg64 .rsp - 8#64 = rsp - 0x10#64 := by
    dsimp only [rb2, rb1]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
    exact bv64_sub_sub_sa rsp 8#64 8#64 0x10#64 rfl
  have hbp2 : rb2.readReg64 .rbp = rb.readReg64 .rbp := by
    dsimp only [rb2, rb1]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide)]
  refine step_bind hc05 (step_push_reg64_eq (rb := rb2) (rb' := rb3) (src := .rbp)
    (newRsp := rsp - 0x10#64) (v := rb.readReg64 .rbp)
    (hext _) (by decide) (by decide) decode_push_rbp (bv64_add2_sa _ _ _ _ rfl) hsp2 hbp2 rfl) (by sep_perm) ?_
  -- 06: mov %rdx, %rbp
  let rb4 := rb3.writeReg64 .rbp (rb.readReg64 .rdx)
  have hdx3 : rb3.readReg64 .rdx = rb.readReg64 .rdx := by
    dsimp only [rb3, rb2, rb1]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_ne_sa _ (by decide)]
  refine step_bind hc06 (step_mov64_eq (rb := rb3) (rb' := rb4) (dst := .rbp) (src := .rdx)
    (hext _) (by decide) (by decide) decode_mov_rbp_rdx (bv64_add2_sa _ _ _ _ rfl) hdx3 rfl) (by sep_perm) ?_
  -- 09: push %rbx
  let rb5 := rb4.writeReg64 .rsp (rsp - 0x18#64)
  have hsp4 : rb4.readReg64 .rsp - 8#64 = rsp - 0x18#64 := by
    dsimp only [rb4, rb3]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
    exact bv64_sub_sub_sa rsp 0x10#64 8#64 0x18#64 rfl
  have hbx4 : rb4.readReg64 .rbx = rb.readReg64 .rbx := by
    dsimp only [rb4, rb3, rb2, rb1]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide)]
  refine step_bind hc09 (step_push_reg64_eq (rb := rb4) (rb' := rb5) (src := .rbx)
    (newRsp := rsp - 0x18#64) (v := rb.readReg64 .rbx)
    (hext _) (by decide) (by decide) decode_push_rbx (bv64_add2_sa _ _ _ _ rfl) hsp4 hbx4 rfl) (by sep_perm) ?_
  -- 0a: sub $0x40, %rsp
  let rb0e := (rb5.writeReg64 .rsp rsp1).setRFlags
    (computeSub .Q64 (rb5.readReg64 .rsp) 0x40#64 false rb5.rflags.df).2
  have hsp5 : rb5.readReg64 .rsp - 0x40#64 = rsp1 := by
    dsimp only [rb5, rsp1]
    rw [readReg64_writeReg64_self_sa]
    exact bv64_sub_sub_sa rsp 0x18#64 0x40#64 0x58#64 rfl
  refine step_bind hc0a (step_sub_reg64_imm_eq (rb := rb5) (r := .rsp) (imm := 0x40#64) (res := rsp1)
    (hext _) (by decide) (by decide) decode_sub_rsp_40 (bv64_add2_sa _ _ _ _ rfl) hsp5) (by sep_perm) ?_
  have hreg_other : ∀ r : Reg64, r ≠ .rsp → r ≠ .rbp → r ≠ .r12 → rb0e.readReg64 r = rb.readReg64 r := by
    intro r h1 h2 h3
    dsimp only [rb0e, rb5, rb4, rb3, rb2, rb1]
    rw [readReg64_setRFlags_sa,
      readReg64_writeReg64_ne_sa _ h1, readReg64_writeReg64_ne_sa _ h1,
      readReg64_writeReg64_ne_sa _ h2, readReg64_writeReg64_ne_sa _ h1,
      readReg64_writeReg64_ne_sa _ h3, readReg64_writeReg64_ne_sa _ h1]
  have hbp0e : rb0e.readReg64 .rbp = rb.readReg64 .rdx := by
    dsimp only [rb0e, rb5, rb4]
    rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
  have hr120e : rb0e.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64 := by
    dsimp only [rb0e, rb5, rb4, rb3, rb2]
    rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
  have hsp0e : rb0e.readReg64 .rsp = rsp1 := by
    dsimp only [rb0e]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_self_sa]
  have hdf0e : rb0e.rflags.df = rb.rflags.df := by
    dsimp only [rb0e, rb5, rb4, rb3, rb2, rb1]
    rw [rflags_setRFlags_sa, df_computeSub_Q64_sa,
      rflags_writeReg64_sa, rflags_writeReg64_sa, rflags_writeReg64_sa,
      rflags_writeReg64_sa, rflags_writeReg64_sa]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
      (X86.codeAt base slice ∗ X86.regsOwn rb0e ∗
        X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ F)) ?_
  exact hcont rb0e
    (hreg_other .rdi (by decide) (by decide) (by decide))
    (hreg_other .rsi (by decide) (by decide) (by decide))
    (hreg_other .rdx (by decide) (by decide) (by decide))
    hbp0e hr120e hsp0e hdf0e
    (hreg_other .r13 (by decide) (by decide) (by decide))
    (hreg_other .r14 (by decide) (by decide) (by decide))
    (hreg_other .r15 (by decide) (by decide) (by decide))

/-- `__libc_sigaction` prologue (`0x00..0x0e`): saves `r12`, `rbp`, `rbx`, sets `r12 := edi`,
    `rbp := rdx`, allocates 64 bytes of local stack (`rsp1 := rsp - 0x58`). -/
private theorem libc_sigaction_prologue {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hcap : 144 ≤ cap) (_hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hcont : ∀ (rb0e : X86Regs),
      let rsp := rb.readReg64 .rsp
      let rsp1 := rsp - 0x58#64
      rb0e.readReg64 .rdi = rb.readReg64 .rdi →
      rb0e.readReg64 .rsi = rb.readReg64 .rsi →
      rb0e.readReg64 .rdx = rb.readReg64 .rdx →
      rb0e.readReg64 .rbp = rb.readReg64 .rdx →
      rb0e.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64 →
      rb0e.readReg64 .rsp = rsp1 →
      rb0e.rflags.df = rb.rflags.df →
      rb0e.readReg64 .r13 = rb.readReg64 .r13 →
      rb0e.readReg64 .r14 = rb.readReg64 .r14 →
      rb0e.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x0e#64)
        (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
          X86.regsOwn rb0e ∗
          X86.retSlot rsp retAddr ∗
          X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗
          X86.ptsToUninit rsp1 0x20 ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ P)
        post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ P)
      post := by
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hch := codeAt_atom_noReloc_eq hreal libc_sigaction_chunk_00.1 (by rw [libc_sigaction_len]; decide)
    libc_sigaction_chunk_00.2
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x54#8] := by
    have h := codeAt_from_chunk hch (relOff := 0) (len := 2) (off64 := 0#64) (by decide) (by decide) rfl rfl
    rw [BitVec.add_zero] at h; exact h
  have hc02 := codeAt_from_chunk hch (relOff := 2) (len := 3) (off64 := 2#64) (by decide) (by decide) rfl rfl
  have hc05 := codeAt_from_chunk hch (relOff := 5) (len := 1) (off64 := 5#64) (by decide) (by decide) rfl rfl
  have hc06 := codeAt_from_chunk hch (relOff := 6) (len := 3) (off64 := 6#64) (by decide) (by decide) rfl rfl
  have hc09 := codeAt_from_chunk hch (relOff := 9) (len := 1) (off64 := 9#64) (by decide) (by decide) rfl rfl
  have hc0a := codeAt_from_chunk hch (relOff := 0x0a) (len := 4) (off64 := 0x0a#64) (by decide) (by decide) rfl rfl
  have hstk : X86.stackBytes rsp cap ⊢
      (X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
        X86.ptsToUninit (rsp - 0x60#64) 8 ∗
        X86.ptsToUninit rsp1 0x20 ∗
        X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
        X86.ptsToUninit (rsp - 0x18#64) 8 ∗
        X86.ptsToUninit (rsp - 0x10#64) 8 ∗
        X86.ptsToUninit (rsp - 8#64) 8) := by
    have h1 := X86.stackBytes_split (rsp := rsp) (frame := 0x60) (cap := cap) (by omega)
    refine X86.Entails.trans h1 (X86.sepConj_mono_right _ ?_)
    have ha1 := X86.ptsToUninit_add (addr := rsp - 0x60#64) (n := 8) (m := 0x58) (by decide)
    have ha2 := X86.ptsToUninit_add (addr := rsp1) (n := 0x20) (m := 0x38) (by decide)
    have ha3 := X86.ptsToUninit_add (addr := rsp1 + 0x20#64) (n := 0x20) (m := 0x18) (by decide)
    have ha4 := X86.ptsToUninit_add (addr := rsp - 0x18#64) (n := 8) (m := 0x10) (by decide)
    have ha5 := X86.ptsToUninit_add (addr := rsp - 0x10#64) (n := 8) (m := 8) (by decide)
    rw [bv64_sub_add_sub_sa rsp 0x60#64 8#64 0x58#64 rfl] at ha1
    rw [show rsp1 + 0x20#64 + 0x20#64 = rsp - 0x18#64 by
        dsimp only [rsp1]; rw [BitVec.add_assoc]; exact bv64_sub_add_sub_sa rsp 0x58#64 0x40#64 0x18#64 rfl] at ha3
    rw [bv64_sub_add_sub_sa rsp 0x18#64 8#64 0x10#64 rfl] at ha4
    rw [bv64_sub_add_sub_sa rsp 0x10#64 8#64 8#64 rfl] at ha5
    rw [show (0x60 : Nat) = 8 + 0x58 from rfl, ha1, show (0x58 : Nat) = 0x20 + 0x38 from rfl, ha2,
        show (0x38 : Nat) = 0x20 + 0x18 from rfl, ha3, show (0x18 : Nat) = 8 + 0x10 from rfl, ha4,
        show (0x10 : Nat) = 8 + 8 from rfl, ha5]
    sep_perm
  let F : X86.SepProp :=
    X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
    X86.ptsToUninit (rsp - 0x60#64) 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
    X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗ P
  refine X86.Reaches.mono_pre ?_
    (libc_sigaction_prologue_core (cfg := cfg) (base := base) (rb := rb) (F := F) hext hc00 hc02 hc05 hc06 hc09 hc0a
      fun rb0e hdi hsi hdx hbp hr12 hsp hdf hr13 hr14 hr15 => ?_)
  · exact X86.Entails.trans
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left P hstk))))
      (by dsimp only [F, rsp, base]; sep_perm)
  · refine X86.Reaches.mono_pre ?_ (hcont rb0e hdi hsi hdx hbp hr12 hsp hdf hr13 hr14 hr15)
    dsimp only [F, rsp, rsp1, base]; sep_perm

private theorem libc_sigaction_slice_117 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x117 3 = true ∧
    (libc_sigactionAtom.bytes.drop 0x117).take 3 = [0x48#8, 0x63#8, 0xfb#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_slice_11f :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x11f 4 = true ∧
    (libc_sigactionAtom.bytes.drop 0x11f).take 4 = [0x48#8, 0x83#8, 0xc4#8, 0x40#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_slice_123 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x123 1 = true ∧
    (libc_sigactionAtom.bytes.drop 0x123).take 1 = [0x5b#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_slice_124 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x124 1 = true ∧
    (libc_sigactionAtom.bytes.drop 0x124).take 1 = [0x5d#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_slice_125 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x125 2 = true ∧
    (libc_sigactionAtom.bytes.drop 0x125).take 2 = [0x41#8, 0x5c#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_slice_127 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x127 1 = true ∧
    (libc_sigactionAtom.bytes.drop 0x127).take 1 = [0xc3#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_slice_11a_op :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x11a 1 = true ∧
    (libc_sigactionAtom.bytes.drop 0x11a).take 1 = [0xe8#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem libc_sigaction_epilogue_pops_core {cfg : RunCfg} {base : BitVec 64}
    {slice : List (BitVec 8)} {rb rb3 : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hc123 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x123#64) [0x5b#8])
    (hc124 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x124#64) [0x5d#8])
    (hc125 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x125#64) [0x41#8, 0x5c#8])
    (hsp3 : rb3.readReg64 .rsp = rb.readReg64 .rsp - 0x18#64)
    (hcont : ∀ (rb6 : X86Regs),
      let rsp := rb.readReg64 .rsp
      rb6.readReg64 .rax = rb3.readReg64 .rax →
      rb6.readReg64 .rsp = rsp →
      rb6.readReg64 .rbx = rb.readReg64 .rbx →
      rb6.readReg64 .rbp = rb.readReg64 .rbp →
      rb6.readReg64 .r12 = rb.readReg64 .r12 →
      rb6.readReg64 .r13 = rb3.readReg64 .r13 →
      rb6.readReg64 .r14 = rb3.readReg64 .r14 →
      rb6.readReg64 .r15 = rb3.readReg64 .r15 →
      rb6.rflags.df = rb3.rflags.df →
      X86.Reaches cfg (base + 0x127#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb6 ∗
          X86.ptsToUninit (rsp - 0x18#64) 8 ∗
          X86.ptsToUninit (rsp - 0x10#64) 8 ∗
          X86.ptsToUninit (rsp - 8#64) 8 ∗ F) post) :
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg (base + 0x123#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb3 ∗
        X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ F) post := by
  intro rsp
  -- 123: pop %rbx
  let rb4 := (rb3.writeReg64 .rsp (rsp - 0x10#64)).writeReg64 .rbx (rb.readReg64 .rbx)
  refine step_bind hc123 (step_pop_reg64_eq (rb := rb3) (rb' := rb4) (dst := .rbx) (q := .full)
    (curRsp := rsp - 0x18#64) (newRsp := rsp - 0x10#64) (v := rb.readReg64 .rbx)
    (hext _) (by decide) (by decide) decode_pop_rbx
    (bv64_add2_sa _ _ _ _ rfl) hsp3 (bv64_sub_add_sub_sa rsp 0x18#64 8#64 0x10#64 rfl) rfl) (by sep_perm) ?_
  -- 124: pop %rbp
  let rb5 := (rb4.writeReg64 .rsp (rsp - 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  have hsp4 : rb4.readReg64 .rsp = rsp - 0x10#64 := by
    dsimp only [rb4]; rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
  refine step_bind hc124 (step_pop_reg64_eq (rb := rb4) (rb' := rb5) (dst := .rbp) (q := .full)
    (curRsp := rsp - 0x10#64) (newRsp := rsp - 8#64) (v := rb.readReg64 .rbp)
    (hext _) (by decide) (by decide) decode_pop_rbp
    (bv64_add2_sa _ _ _ _ rfl) hsp4 (bv64_sub_add_sub_sa rsp 0x10#64 8#64 8#64 rfl) rfl) (by sep_perm) ?_
  -- 125: pop %r12
  let rb6 := (rb5.writeReg64 .rsp rsp).writeReg64 .r12 (rb.readReg64 .r12)
  have hsp5 : rb5.readReg64 .rsp = rsp - 8#64 := by
    dsimp only [rb5]; rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
  refine step_bind hc125 (step_pop_reg64_eq (rb := rb5) (rb' := rb6) (dst := .r12) (q := .full)
    (curRsp := rsp - 8#64) (newRsp := rsp) (v := rb.readReg64 .r12)
    (hext _) (by decide) (by decide) decode_pop_r12
    (bv64_add2_sa _ _ _ _ rfl) hsp5 (BitVec.sub_add_cancel rsp 8#64) rfl) (by sep_perm) ?_
  -- Reclaim the 3 popped slots back to `ptsToUninit` (only 5 atoms in goal!)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗ _)) ?_
  refine reclaim_ptsToU64_sa ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗ _)) ?_
  refine reclaim_ptsToU64_sa ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ _)) ?_
  refine reclaim_ptsToU64_sa ?_
  have hreg_other : ∀ r : Reg64, r ≠ .rsp → r ≠ .rbx → r ≠ .rbp → r ≠ .r12 → rb6.readReg64 r = rb3.readReg64 r := by
    intro r h1 h2 h3 h4
    dsimp only [rb6, rb5, rb4]
    rw [readReg64_writeReg64_ne_sa _ h4, readReg64_writeReg64_ne_sa _ h1,
      readReg64_writeReg64_ne_sa _ h3, readReg64_writeReg64_ne_sa _ h1,
      readReg64_writeReg64_ne_sa _ h2, readReg64_writeReg64_ne_sa _ h1]
  have hsp6 : rb6.readReg64 .rsp = rsp := by
    dsimp only [rb6]; rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
  have hbx6 : rb6.readReg64 .rbx = rb.readReg64 .rbx := by
    dsimp only [rb6, rb5, rb4]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_self_sa]
  have hbp6 : rb6.readReg64 .rbp = rb.readReg64 .rbp := by
    dsimp only [rb6, rb5]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_self_sa]
  have hr12_6 : rb6.readReg64 .r12 = rb.readReg64 .r12 := by
    dsimp only [rb6]; rw [readReg64_writeReg64_self_sa]
  have hdf6 : rb6.rflags.df = rb3.rflags.df := by
    dsimp only [rb6, rb5, rb4]
    rw [rflags_writeReg64_sa, rflags_writeReg64_sa, rflags_writeReg64_sa,
      rflags_writeReg64_sa, rflags_writeReg64_sa, rflags_writeReg64_sa]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
      (X86.codeAt base slice ∗ X86.regsOwn rb6 ∗
        X86.ptsToUninit (rsp - 0x18#64) 8 ∗
        X86.ptsToUninit (rsp - 0x10#64) 8 ∗
        X86.ptsToUninit (rsp - 8#64) 8 ∗ F)) ?_
  exact hcont rb6
    (hreg_other .rax (by decide) (by decide) (by decide) (by decide))
    hsp6 hbx6 hbp6 hr12_6
    (hreg_other .r13 (by decide) (by decide) (by decide) (by decide))
    (hreg_other .r14 (by decide) (by decide) (by decide) (by decide))
    (hreg_other .r15 (by decide) (by decide) (by decide) (by decide))
    hdf6

private theorem libc_sigaction_epilogue_pops {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb3 : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {Q : X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hdfRb : rb.rflags.df = false)
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hax3 : rb3.readReg64 .rax = 0#64)
    (hsp3 : rb3.readReg64 .rsp = rb.readReg64 .rsp - 0x18#64)
    (hdf3 : rb3.rflags.df = false)
    (hr13 : rb3.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb3.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rb3.readReg64 .r15 = rb.readReg64 .r15) :
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 0x58#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x123#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
        X86.regsOwn rb3 ∗
        X86.retSlot rsp retAddr ∗
        X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
        X86.ptsToUninit (rsp - 0x60#64) 8 ∗
        X86.ptsToUninit rsp1 0x20 ∗
        X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
        X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q) := by
  intro rsp rsp1
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  let rspCall := rsp - 0x60#64
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hno : ∀ off len sub, off + len ≤ 357 → sliceHasNoReloc libc_sigactionAtom.relocs off len = true →
      (libc_sigactionAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub =>
      codeAt_atom_noReloc_eq hreal hdisj (by rw [libc_sigaction_len]; exact hle) hsub
  have hc123 := hno 0x123 1 [0x5b#8] (by decide) libc_sigaction_slice_123.1 libc_sigaction_slice_123.2
  have hc124 := hno 0x124 1 [0x5d#8] (by decide) libc_sigaction_slice_124.1 libc_sigaction_slice_124.2
  have hc125 := hno 0x125 2 [0x41#8, 0x5c#8] (by decide) libc_sigaction_slice_125.1 libc_sigaction_slice_125.2
  have hc127 := hno 0x127 1 [0xc3#8] (by decide) libc_sigaction_slice_127.1 libc_sigaction_slice_127.2
  let F : X86.SepProp :=
    X86.retSlot rsp retAddr ∗ X86.stackBytes rspCall (cap - 0x60) ∗
    X86.ptsToUninit rspCall 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
    X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗ Q
  refine X86.Reaches.mono_pre ?_
    (libc_sigaction_epilogue_pops_core (cfg := cfg) (base := base) (rb := rb) (rb3 := rb3) (F := F) hext hc123 hc124 hc125 hsp3
      fun rb6 hax6 hsp6 hbx6 hbp6 hr12_6 hr13_6 hr14_6 hr15_6 hdf6 => ?_)
  · dsimp only [F, rspCall]; sep_perm
  -- 127: ret
  let rbOut := rb6.writeReg64 .rsp (rsp + 8#64)
  have hs127 : X86.Reaches cfg (base + 0x127#64)
      (X86.codeAt (base + 0x127#64) [0xc3#8] ∗ X86.regsOwn rb6 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x127#64) (retAddr := retAddr) (rb := rb6)
      (q := .full) (hext _)
    dsimp only [X86.retSlot]
    rw [hsp6] at h; exact h
  have hstkJoin :
      (X86.stackBytes rspCall (cap - 0x60) ∗ X86.ptsToUninit rspCall 8 ∗
        X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
        X86.ptsToUninit (rsp - 0x18#64) 8 ∗ X86.ptsToUninit (rsp - 0x10#64) 8 ∗
        X86.ptsToUninit (rsp - 8#64) 8) ⊢ X86.stackBytes rsp cap := by
    have ha1 := X86.ptsToUninit_add (addr := rspCall) (n := 8) (m := 0x58) (by decide)
    have ha2 := X86.ptsToUninit_add (addr := rsp1) (n := 0x20) (m := 0x38) (by decide)
    have ha3 := X86.ptsToUninit_add (addr := rsp1 + 0x20#64) (n := 0x20) (m := 0x18) (by decide)
    have ha4 := X86.ptsToUninit_add (addr := rsp - 0x18#64) (n := 8) (m := 0x10) (by decide)
    have ha5 := X86.ptsToUninit_add (addr := rsp - 0x10#64) (n := 8) (m := 8) (by decide)
    rw [bv64_sub_add_sub_sa rsp 0x60#64 8#64 0x58#64 rfl] at ha1
    rw [show rsp1 + 0x20#64 + 0x20#64 = rsp - 0x18#64 by
        dsimp only [rsp1]; rw [BitVec.add_assoc]; exact bv64_sub_add_sub_sa rsp 0x58#64 0x40#64 0x18#64 rfl] at ha3
    rw [bv64_sub_add_sub_sa rsp 0x18#64 8#64 0x10#64 rfl] at ha4
    rw [bv64_sub_add_sub_sa rsp 0x10#64 8#64 8#64 rfl] at ha5
    have hjoin := X86.stackBytes_join_entails (rsp := rsp) (frame := 0x60) (cap := cap) (by omega)
      (Nat.le_trans hcapRsp (Nat.le_of_lt rsp.isLt))
    refine X86.Entails.trans ?_ hjoin
    rw [show (0x60 : Nat) = 8 + 0x58 from rfl, ha1, show (0x58 : Nat) = 0x20 + 0x38 from rfl, ha2,
        show (0x38 : Nat) = 0x20 + 0x18 from rfl, ha3, show (0x18 : Nat) = 8 + 0x10 from rfl, ha4,
        show (0x10 : Nat) = 8 + 8 from rfl, ha5]
    sep_perm
  -- Join stack BEFORE framing `step_ret`, so `ret` frame is just `stackBytes rsp cap ∗ Q`!
  refine X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [F]; sep_perm : _ ⊢
      ((X86.stackBytes rspCall (cap - 0x60) ∗ X86.ptsToUninit rspCall 8 ∗
        X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
        X86.ptsToUninit (rsp - 0x18#64) 8 ∗ X86.ptsToUninit (rsp - 0x10#64) 8 ∗
        X86.ptsToUninit (rsp - 8#64) 8) ∗
       (X86.codeAt base slice ∗ X86.regsOwn rb6 ∗ X86.retSlot rsp retAddr ∗ Q)))
      (X86.sepConj_mono_left _ hstkJoin)) ?_
  refine X86.Reaches.conseq (by sep_perm : _ ⊢
      ((X86.codeAt base slice ∗ X86.regsOwn rb6 ∗ X86.retSlot rsp retAddr) ∗
        (X86.stackBytes rsp cap ∗ Q))) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ Q) (step_with_code hc127 hs127))
  have hpresOut : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved rfl ((hdf6.trans hdf3).trans hdfRb.symm)
      hbx6 hbp6 hr12_6 (hr13_6.trans hr13) (hr14_6.trans hr14) (hr15_6.trans hr15)
  have hretsOut : readCallConvRets sysv6Cc rbOut = [.int .w64 0#64] := by
    rw [readCallConvRets_sysv6]; change [Val.int .w64 (rb6.readReg64 .rax)] = [Val.int .w64 0#64]
    rw [hax6, hax3]
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hretsOut X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hpresOut X86.Entails.rfl) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
      ((⌜pc' = retAddr⌝ ∗
        (⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes rsp cap ∗ ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q)) ∗
        X86.codeAt base slice)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut))
  exact X86.Entails.rfl

/-- `__libc_sigaction` return epilogue from `0x117`: `movslq %ebx, %rdi; call __syscall_ret;
    add $0x40, %rsp; pop %rbx; pop %rbp; pop %r12; ret`. -/
private theorem libc_sigaction_ret_from_117 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb117 : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {Q : X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdfRb : rb.rflags.df = false)
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hbx : rb117.readReg64 .rbx = 0#64)
    (hsp : rb117.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf : rb117.rflags.df = false)
    (hr13 : rb117.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb117.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rb117.readReg64 .r15 = rb.readReg64 .r15) :
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 0x58#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x117#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
        CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rb117 ∗
        X86.retSlot rsp retAddr ∗
        X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
        X86.ptsToUninit (rsp - 0x60#64) 8 ∗
        X86.ptsToUninit rsp1 0x20 ∗
        X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
        X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q) := by
  intro rsp rsp1
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hlen : slice.length = 357 := by
    rw [(codeAtomRealizesSlice_bounds hreal).1, libc_sigaction_len]
  have hno : ∀ off len sub, off + len ≤ 357 → sliceHasNoReloc libc_sigactionAtom.relocs off len = true →
      (libc_sigactionAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub =>
      codeAt_atom_noReloc_eq hreal hdisj (by rw [libc_sigaction_len]; exact hle) hsub
  have hc117 := hno 0x117 3 [0x48#8, 0x63#8, 0xfb#8] (by decide) libc_sigaction_slice_117.1 libc_sigaction_slice_117.2
  have hc11f := hno 0x11f 4 [0x48#8, 0x83#8, 0xc4#8, 0x40#8] (by decide) libc_sigaction_slice_11f.1 libc_sigaction_slice_11f.2
  have hTgtRet : (base + 0x11f#64) + (X86.Obj.word32OfBytesLE slice 0x11b).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x11b, kind := .plt32, target := .sym "__syscall_ret" false, addend := (-4) })
      (by rw [libc_sigaction_relocs_eq]; decide) (Or.inr rfl)
      (libc_sigaction_notTls _) hpl.hSyscallRetDef 0x11f
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hpl.hSyscallRetAddr]
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0x11b) (by omega)
  have hc11a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11a#64) [0xe8#8, r0, r1, r2, r3] := by
    have h := codeAt_atom_subslice hreal (off := 0x11a) (len := 5) (by rw [libc_sigaction_len]; decide)
    have hop : (slice.drop 0x11a).take 1 = [0xe8#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x11a) (len := 1) libc_sigaction_slice_11a_op.1]
      exact libc_sigaction_slice_11a_op.2
    rw [list_take_split slice 0x11a 1 4, hop, hRBs] at h; exact h
  -- 117: movslq %ebx, %rdi
  let rb1 := rb117.writeReg64 .rdi 0#64
  refine step_bind hc117 (by
      have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0x117#64)
        (bs := [0x48#8, 0x63#8, 0xfb#8]) (dst := .rdi) (src := .rbx) (rb := rb117)
        (hext _) (by decide) (by decide) rfl
      have h0 : ((rb117.readReg64 .rbx).truncate 32).signExtend 64 = 0#64 := by rw [hbx]; decide
      rw [h0] at h; simpa [rb1, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  -- 11a: call __syscall_ret
  let rspCall := rsp - 0x60#64
  let rbCall := rb1.writeReg64 .rsp rspCall
  have hs11a : X86.Reaches cfg (base + 0x11a#64)
      (X86.codeAt (base + 0x11a#64) [0xe8#8, r0, r1, r2, r3] ∗ X86.regsOwn rb1 ∗ X86.ptsToUninit rspCall 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0x11f#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x11a#64)
      (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
      (bs := [0xe8#8, r0, r1, r2, r3]) (rb := rb1) (hext _) (by simp) (by simp) (decode_callRel_5 r0 r1 r2 r3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp' : rb1.readReg64 .rsp - 8#64 = rspCall := by
      change rb117.readReg64 .rsp - 8#64 = _; rw [hsp]; exact bv64_sub58_sub8 rsp
    rw [hsp', hRW, show base + 0x11a#64 + BitVec.ofNat 64 5 = base + 0x11f#64 from bv64_add2_sa _ _ _ _ rfl, hTgtRet] at h
    exact (show X86.Reaches cfg (base + 0x11a#64) _
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0x11f#64)) from h)
  refine step_bind hc11a hs11a (by sep_perm) ?_
  have hAlignCall : X86.rspAlignedEntry rspCall := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have hsub : rspCall.toNat = rsp.toNat - 0x60 :=
      bv64_toNat_sub_of_le (by dsimp only [rsp]; omega)
    rw [hsub]; dsimp only [rsp] at halign ⊢; omega
  have hRetCall := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := 0#64) rfl
    rbCall (base + 0x11f#64) (cap - 0x60) hAlignCall hdf (Nat.zero_le _)
  dsimp only [syscallRetOkFnSpec] at hRetCall
  rw [readCallConvArgs_sysv6] at hRetCall; dsimp only [] at hRetCall
  have hspCall : rbCall.readReg64 .rsp = rspCall := rfl
  rw [hspCall] at hRetCall
  have hRetCall' : X86.Reaches cfg (pl.atomAddr syscall_retAtomId)
      (CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0x11f#64) ∗ X86.stackBytes rspCall (cap - 0x60))
      (fun pc' => ⌜pc' = base + 0x11f#64⌝ ∗
        ∃ₛ rb2 : X86Regs, ⌜SysvPreserved sysv6Cc rbCall rb2⌝ ∗
          X86.regsOwn rb2 ∗ X86.retSlot rspCall (base + 0x11f#64) ∗ X86.stackBytes rspCall (cap - 0x60) ∗
          ⌜readCallConvRets sysv6Cc rb2 = [.int .w64 0#64]⌝) := by
    refine X86.Reaches.mono_pre ?_ (X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _
      (X86.sepExists_mono fun rb2 => ?_)) hRetCall)
    · have hrdiCall : rbCall.readReg64 .rdi = 0#64 ∧ (0#64 : BitVec 64) < syscallErrThreshold :=
        ⟨rfl, by decide⟩
      refine X86.Entails.trans (X86.pure_sepConj_intro_left hrdiCall X86.Entails.rfl) ?_
      dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
    · refine X86.Entails.trans (by sep_perm : _ ⊢
        ((⌜SysvPreserved sysv6Cc rbCall rb2⌝ ∗ X86.regsOwn rb2 ∗ X86.retSlot rspCall (base + 0x11f#64) ∗
          X86.stackBytes rspCall (cap - 0x60) ∗ ⌜readCallConvRets sysv6Cc rb2 = [.int .w64 0#64]⌝) ∗ _))
        (X86.sepConj_elim_left _ _)
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (((CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rbCall ∗
            X86.retSlot rspCall (base + 0x11f#64) ∗ X86.stackBytes rspCall (cap - 0x60)) ∗
          (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗
            X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
            X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
            X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
            X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q)) ∗ _))
        (X86.sepConj_elim_left _ _)) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame
      (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗
        X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
        X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q) hRetCall')) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb2 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall rb2⌝ ∗ ⌜readCallConvRets sysv6Cc rb2 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres2 => X86.reaches_pure_elim fun hrets2 => ?_
  have hsp2 : rb2.readReg64 .rsp = rsp1 := by
    have h := hpres2.1; rw [hspCall] at h; rw [h]; exact bv64_sub60_add8 rsp
  have hdf2 : rb2.rflags.df = false := hpres2.2.1.trans hdf
  have hax2 : rb2.readReg64 .rax = 0#64 := by
    rw [readCallConvRets_sysv6] at hrets2
    exact eq_of_heq (Val.int.inj (List.cons.inj hrets2).1).2
  have hcal2 : ∀ r ∈ ([.r13, .r14, .r15] : List Reg64), rb2.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hmem : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
    have h := hpres2.2.2 (X86Loc.gpr r) hmem
    change Val.int .w64 (rb2.readReg64 r) = Val.int .w64 (rbCall.readReg64 r) at h
    have heq : rb2.readReg64 r = rbCall.readReg64 r := eq_of_heq (Val.int.inj h).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact heq.trans hr13
    · exact heq.trans hr14
    · exact heq.trans hr15
  -- Reclaim call return slot at `rspCall` back to `ptsToUninit rspCall 8`
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.retSlot rspCall (base + 0x11f#64) ∗ _)) ?_
  refine reclaim_retSlot_sa ?_
  -- 11f: add $0x40, %rsp
  have hadd : rb2.readReg64 .rsp + 0x40#64 = rsp - 0x18#64 := by
    rw [hsp2]; exact bv64_sub_add_sub_sa rsp 0x58#64 0x40#64 0x18#64 rfl
  let rb3 := (rb2.writeReg64 .rsp (rsp - 0x18#64)).setRFlags
    (computeAdd .Q64 (rb2.readReg64 .rsp) 0x40#64 false rb2.rflags.df).2
  refine step_bind hc11f (step_add_reg64_imm_eq (rb := rb2) (r := .rsp) (imm := 0x40#64) (res := rsp - 0x18#64)
    (hext _) (by decide) (by decide) rfl (bv64_add2_sa _ _ _ _ rfl) hadd) (by sep_perm) ?_
  exact X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.codeAt base slice ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes rspCall (cap - 0x60) ∗ X86.ptsToUninit rspCall 8 ∗
          X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q) ∗ _))
        (X86.sepConj_elim_left _ _))
    (libc_sigaction_epilogue_pops (rb := rb) (rb3 := rb3) (retAddr := retAddr) (Q := Q)
      hreal hdfRb hcap hcapRsp
      (by dsimp only [rb3]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide)]; exact hax2)
      (by dsimp only [rb3]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_self_sa])
      (by dsimp only [rb3]; rw [rflags_setRFlags_sa, df_computeAdd_Q64_sa]; exact hdf2)
      (by dsimp only [rb3]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide)]; exact hcal2 .r13 (by simp))
      (by dsimp only [rb3]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide)]; exact hcal2 .r14 (by simp))
      (by dsimp only [rb3]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide)]; exact hcal2 .r15 (by simp)))

/-- `__libc_sigaction` post-syscall tail (`0x10b..ret`) when `oldPtr = 0`. -/
private theorem libc_sigaction_post_null {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb10b : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {Q : X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdfRb : rb.rflags.df = false)
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hax : rb10b.readReg64 .rax = 0#64)
    (hbp : rb10b.readReg64 .rbp = 0#64)
    (hsp : rb10b.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf : rb10b.rflags.df = false)
    (hr13 : rb10b.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb10b.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rb10b.readReg64 .r15 = rb.readReg64 .r15) :
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 0x58#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x10b#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
        CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rb10b ∗
        X86.retSlot rsp retAddr ∗
        X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
        X86.ptsToUninit (rsp - 0x60#64) 8 ∗
        X86.ptsToUninit rsp1 0x20 ∗
        X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
        X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q) := by
  intro rsp rsp1
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hch10b := codeAt_libc_chunk hreal libc_sigaction_chunk_10b (by decide)
  have hc10b := codeAt_from_chunk hch10b (relOff := 0) (len := 3) (sub := [0x48#8, 0x89#8, 0xc3#8]) (off64 := 0x10b#64) (by decide) (by decide) rfl rfl
  have hc10e := codeAt_from_chunk hch10b (relOff := 3) (len := 3) (sub := [0x48#8, 0x85#8, 0xed#8]) (off64 := 0x10e#64) (by decide) (by decide) rfl rfl
  have hc111 := codeAt_from_chunk hch10b (relOff := 6) (len := 2) (sub := [0x74#8, 0x04#8]) (off64 := 0x111#64) (by decide) (by decide) rfl rfl
  -- 10b: mov %rax, %rbx
  let rb1 := rb10b.writeReg64 .rbx 0#64
  refine step_bind hc10b (step_mov64_eq (rb := rb10b) (rb' := rb1) (dst := .rbx) (src := .rax)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat_sa _ _ _) hax rfl) (by sep_perm) ?_
  -- 10e: test %rbp, %rbp
  have hs10e := step_test_reg64_self (cfg := cfg) (pc := base + 0x10e#64)
    (bs := [0x48#8, 0x85#8, 0xed#8]) (r := .rbp) (rb := rb1) (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hc10e (by simpa [bv64_add_ofNat_sa] using hs10e) (by sep_perm)
    fun rb2 hag2 => ?_
  have hreg2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => agreeExcept_af_regs hag2 r
  have hdf2 : rb2.rflags.df = false := hag2.2.2.1.2.2.2.2.2.2.symm.trans hdf
  have hje : evalCond .e rb2.rflags = true := by
    have hzf : rb2.rflags.zf = true := by
      rw [← hag2.2.2.1.2.2.2.1 (by decide)]
      have hbp1 : rb1.readReg64 .rbp = 0#64 := hbp
      rw [hbp1]; rfl
    simp [evalCond, hzf]
  -- 111: je 117
  refine step_bind hc111 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x111#64) (disp := 4#64)
        (bs := [0x74#8, 0x04#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) rfl
      have ha : base + 0x111#64 + BitVec.ofNat 64 2 + 4#64 = base + 0x117#64 := bv64_add3_sa _ _ _ _ _ rfl
      dsimp only [List.length_cons, List.length_nil] at h; simp only [hje, ↓reduceIte, ha] at h; exact h)
    (by sep_perm) ?_
  exact X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb2 ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q) ∗ _))
        (X86.sepConj_elim_left _ _))
    (libc_sigaction_ret_from_117 hreal hpl halign hdfRb hcap hcapRsp
      (hreg2 .rbx) ((hreg2 .rsp).trans hsp) hdf2 ((hreg2 .r13).trans hr13)
      ((hreg2 .r14).trans hr14) ((hreg2 .r15).trans hr15))

/-- `__libc_sigaction` post-syscall tail (`0x10b..ret`) when `oldPtr ≠ 0`: unpacks `oldSa` from
    `0x20(%rsp)` into uninitialized `oldPtr` slices (`+0..16`, `+0x88..0x8c`), reclaims `0x20(%rsp)`. -/
private theorem libc_sigaction_post_old_uninit {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb10b : X86Regs} {retAddr oldPtr : BitVec 64} {cap : Nat}
    {oldSa : AsmCore.SigAction} {Q : X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdfRb : rb.rflags.df = false)
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (holdNe : oldPtr ≠ 0#64) (holdLim : oldPtr.toNat + 152 ≤ 2 ^ 64)
    (hax : rb10b.readReg64 .rax = 0#64)
    (hbp : rb10b.readReg64 .rbp = oldPtr)
    (hsp : rb10b.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf : rb10b.rflags.df = false)
    (hr13 : rb10b.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb10b.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rb10b.readReg64 .r15 = rb.readReg64 .r15) :
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 0x58#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x10b#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
        CodeAtomLoaded memcpyAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rb10b ∗
        X86.retSlot rsp retAddr ∗
        X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
        X86.ptsToUninit (rsp - 0x60#64) 8 ∗
        X86.ptsToUninit rsp1 0x20 ∗
        X86.ptsTo (rsp1 + 0x20#64) .full (AsmCore.SigAction.toBytes oldSa) ∗
        X86.ptsToUninit oldPtr 16 ∗
        X86.ptsToUninit (oldPtr + 0x88#64) 4 ∗
        X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
          X86.ptsTo oldPtr .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
          X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32)) ∗ Q) := by
  intro rsp rsp1
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hlen : slice.length = 357 := by
    rw [(codeAtomRealizesSlice_bounds hreal).1, libc_sigaction_len]
  have hch10b := codeAt_libc_chunk hreal libc_sigaction_chunk_10b (by decide)
  have hch128 := codeAt_libc_chunk hreal libc_sigaction_chunk_128 (by decide)
  have hch155 := codeAt_libc_chunk hreal libc_sigaction_chunk_155 (by decide)
  have hc10b := codeAt_from_chunk hch10b (relOff := 0) (len := 3) (sub := [0x48#8, 0x89#8, 0xc3#8]) (off64 := 0x10b#64) (by decide) (by decide) rfl rfl
  have hc10e := codeAt_from_chunk hch10b (relOff := 3) (len := 3) (sub := [0x48#8, 0x85#8, 0xed#8]) (off64 := 0x10e#64) (by decide) (by decide) rfl rfl
  have hc111 := codeAt_from_chunk hch10b (relOff := 6) (len := 2) (sub := [0x74#8, 0x04#8]) (off64 := 0x111#64) (by decide) (by decide) rfl rfl
  have hc113 := codeAt_from_chunk hch10b (relOff := 8) (len := 2) (sub := [0x85#8, 0xc0#8]) (off64 := 0x113#64) (by decide) (by decide) rfl rfl
  have hc115 := codeAt_from_chunk hch10b (relOff := 10) (len := 2) (sub := [0x74#8, 0x17#8]) (off64 := 0x115#64) (by decide) (by decide) rfl rfl
  have hc12e := codeAt_from_chunk hch128 (relOff := 6) (len := 5) (sub := [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x20#8]) (off64 := 0x12e#64) (by decide) (by decide) rfl rfl
  have hc133 := codeAt_from_chunk hch128 (relOff := 11) (len := 5) (sub := [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x38#8]) (off64 := 0x133#64) (by decide) (by decide) rfl rfl
  have hc138 := codeAt_from_chunk hch128 (relOff := 16) (len := 4) (sub := [0x48#8, 0x8d#8, 0x7d#8, 0x08#8]) (off64 := 0x138#64) (by decide) (by decide) rfl rfl
  have hc13c := codeAt_from_chunk hch128 (relOff := 20) (len := 5) (sub := [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x13c#64) (by decide) (by decide) rfl rfl
  have hc141 := codeAt_from_chunk hch128 (relOff := 25) (len := 4) (sub := [0x48#8, 0x89#8, 0x45#8, 0x00#8]) (off64 := 0x141#64) (by decide) (by decide) rfl rfl
  have hc145 := codeAt_from_chunk hch128 (relOff := 29) (len := 5) (sub := [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x28#8]) (off64 := 0x145#64) (by decide) (by decide) rfl rfl
  have hc14a := codeAt_from_chunk hch128 (relOff := 34) (len := 6) (sub := [0x89#8, 0x85#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x14a#64) (by decide) (by decide) rfl rfl
  have hc155 := codeAt_from_chunk hch155 (relOff := 0) (len := 2) (sub := [0xeb#8, 0xc0#8]) (off64 := 0x155#64) (by decide) (by decide) rfl rfl
  have hTgtMc : (base + 0x155#64) + (X86.Obj.word32OfBytesLE slice 0x151).signExtend 64 =
      pl.atomAddr memcpyAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x151, kind := .plt32, target := .sym "memcpy" false, addend := (-4) })
      (by rw [libc_sigaction_relocs_eq]; decide) (Or.inr rfl)
      (libc_sigaction_notTls _) hpl.hMemcpyDef 0x155
    dsimp only at h; refine h.trans ?_; change pl.symAddr "memcpy" + 0#64 = _
    rw [BitVec.add_zero, hpl.hMemcpyAddr]
  obtain ⟨m0, m1, m2, m3, hMBs, hMW⟩ := slice_word32_take4 (slice := slice) (off := 0x151) (by omega)
  have hc150 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x150#64) [0xe8#8, m0, m1, m2, m3] := by
    have h := codeAt_atom_subslice hreal (off := 0x150) (len := 5) (by rw [libc_sigaction_len]; decide)
    have hop : (slice.drop 0x150).take 1 = [0xe8#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x150) (len := 1) (by decide)]
      decide
    rw [list_take_split slice 0x150 1 4, hop, hMBs] at h; exact h
  -- Split `oldSa` at `rsp1 + 0x20` and `ptsToUninit oldPtr 16` into `+0..8` and `+8..16`
  have hlim20 : (rsp1 + 0x20#64).toNat + 32 ≤ 2 ^ 64 :=
    rsp_sub_add_bound (d := 0x58) (a := 0x20) (m := 32) (by dsimp only [rsp]; omega) (by decide) (by decide)
  have hspOldSa := sigAction_toBytes_split (rsp1 + 0x20#64) oldSa hlim20
  rw [show rsp1 + 0x20#64 + 8#64 = rsp1 + 0x28#64 from bv64_add2_sa _ _ _ _ rfl,
      show rsp1 + 0x20#64 + 0x10#64 = rsp1 + 0x30#64 from bv64_add2_sa _ _ _ _ rfl,
      show rsp1 + 0x20#64 + 0x18#64 = rsp1 + 0x38#64 from bv64_add2_sa _ _ _ _ rfl] at hspOldSa
  have hspU16 : X86.ptsToUninit oldPtr 16 = X86.ptsToUninit oldPtr 8 ∗ X86.ptsToUninit (oldPtr + 8#64) 8 :=
    X86.ptsToUninit_add (addr := oldPtr) (n := 8) (m := 8) (by decide)
  rw [hspOldSa, hspU16]
  -- 10b: mov %rax, %rbx; 10e: test %rbp, %rbp; 111: je 117 (not taken); 113: test %eax, %eax; 115: je 12e (taken)
  let rb1 := rb10b.writeReg64 .rbx 0#64
  refine step_bind hc10b (step_mov64_eq (rb := rb10b) (rb' := rb1) (dst := .rbx) (src := .rax)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat_sa _ _ _) hax rfl) (by sep_perm) ?_
  have hs10e := step_test_reg64_self (cfg := cfg) (pc := base + 0x10e#64)
    (bs := [0x48#8, 0x85#8, 0xed#8]) (r := .rbp) (rb := rb1) (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hc10e (by simpa [bv64_add_ofNat_sa] using hs10e) (by sep_perm)
    fun rb2 hag2 => ?_
  have hreg2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => agreeExcept_af_regs hag2 r
  have hdf2 : rb2.rflags.df = false := hag2.2.2.1.2.2.2.2.2.2.symm.trans hdf
  have hje111 : evalCond .e rb2.rflags = false := by
    have hzf : rb2.rflags.zf = false := by
      rw [← hag2.2.2.1.2.2.2.1 (by decide)]
      have hbp1 : rb1.readReg64 .rbp = oldPtr := hbp
      rw [hbp1]; dsimp only [X86Regs.setRFlags, computeLogicFlags, opSizeMask]
      rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
      exact beq_false_of_ne holdNe
    simp [evalCond, hzf]
  refine step_bind hc111 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x111#64) (disp := 4#64)
        (bs := [0x74#8, 0x04#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      simp only [hje111, Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat_sa] at h; exact h)
    (by sep_perm) ?_
  have hs113 := step_test_reg32_self (cfg := cfg) (pc := base + 0x113#64)
    (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rb2) (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hc113 (by simpa [bv64_add_ofNat_sa] using hs113) (by sep_perm)
    fun rb3 hag3 => ?_
  have hreg3 : ∀ r, rb3.readReg64 r = rb2.readReg64 r := fun r => agreeExcept_af_regs hag3 r
  have hdf3 : rb3.rflags.df = false := hag3.2.2.1.2.2.2.2.2.2.symm.trans hdf2
  have hje115 : evalCond .e rb3.rflags = true := by
    have hzf : rb3.rflags.zf = true := by
      rw [← hag3.2.2.1.2.2.2.1 (by decide)]
      have hax2 : rb2.readReg64 .rax = 0#64 := (hreg2 .rax).trans hax
      rw [hax2]; rfl
    simp [evalCond, hzf]
  refine step_bind hc115 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x115#64) (disp := 0x17#64)
        (bs := [0x74#8, 0x17#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) rfl
      have ha : base + 0x115#64 + BitVec.ofNat 64 2 + 0x17#64 = base + 0x12e#64 := bv64_add3_sa _ _ _ _ _ rfl
      dsimp only [List.length_cons, List.length_nil] at h; simp only [hje115, ↓reduceIte, ha] at h; exact h)
    (by sep_perm) ?_
  -- 12e..14a: load handler, lea rsi/rdi, mov $8, %edx, store handler, load flags, store flags
  have hsp3 : rb3.readReg64 .rsp = rsp1 := (hreg3 .rsp).trans ((hreg2 .rsp).trans hsp)
  have hbp3 : rb3.readReg64 .rbp = oldPtr := (hreg3 .rbp).trans ((hreg2 .rbp).trans hbp)
  let rb4 := rb3.writeReg64 .rax oldSa.handler
  refine step_bind hc12e (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x12e#64) (disp := 0x20#64)
        (bs := [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x20#8]) (dst := .rax) (base := .rsp)
        (rb := rb3) (q := .full) (v := oldSa.handler) (hext _) (by decide) (by decide) rfl
      simpa [rb4, hsp3, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rsi (rsp1 + 0x38#64)
  refine step_bind hc133 (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x133#64) (disp := 0x38#64)
        (bs := [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x38#8]) (dst := .rsi) (base := .rsp) (rb := rb4)
        (hext _) (by decide) (by decide) rfl
      have hsp4 : rb4.readReg64 .rsp = rsp1 := hsp3
      simpa [rb5, hsp4, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rdi (oldPtr + 8#64)
  refine step_bind hc138 (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x138#64) (disp := 8#64)
        (bs := [0x48#8, 0x8d#8, 0x7d#8, 0x08#8]) (dst := .rdi) (base := .rbp) (rb := rb5)
        (hext _) (by decide) (by decide) rfl
      have hbp5 : rb5.readReg64 .rbp = oldPtr := hbp3
      simpa [rb6, hbp5, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rdx 8#64
  refine step_bind hc13c (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x13c#64) (imm := 8#64)
        (bs := [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdx) (rb := rb6)
        (hext _) (by decide) (by decide) rfl
      simpa [rb7, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  refine step_bind hc141 (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x141#64) (disp := 0#64)
        (bs := [0x48#8, 0x89#8, 0x45#8, 0x00#8]) (base := .rbp) (src := .rax) (rb := rb7)
        (hext _) (by decide) (by decide) rfl
      have hbp' : rb7.readReg64 .rbp + 0#64 = oldPtr := by change rb3.readReg64 .rbp + 0#64 = _; rw [hbp3, BitVec.add_zero]
      have hax' : rb7.readReg64 .rax = oldSa.handler := rfl
      simpa [hbp', hax', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rax oldSa.flags
  refine step_bind hc145 (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x145#64) (disp := 0x28#64)
        (bs := [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x28#8]) (dst := .rax) (base := .rsp)
        (rb := rb7) (q := .full) (v := oldSa.flags) (hext _) (by decide) (by decide) rfl
      have hsp' : rb7.readReg64 .rsp = rsp1 := hsp3
      simpa [rb8, hsp', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  refine step_bind hc14a (by
      have h := step_mov_mem32_reg32_uninit (cfg := cfg) (pc := base + 0x14a#64) (disp := 0x88#64)
        (bs := [0x89#8, 0x85#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rbp) (src := .rax) (rb := rb8)
        (hext _) (by decide) (by decide) rfl
      have hbp' : rb8.readReg64 .rbp = oldPtr := hbp3
      have hax' : (rb8.readReg64 .rax).truncate 32 = oldSa.flags.truncate 32 := rfl
      simpa [hbp', hax', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  -- 150: call memcpy(oldPtr + 8, rsp1 + 0x38, 8)
  let rspCall := rsp - 0x60#64
  let rbCall := rb8.writeReg64 .rsp rspCall
  have hs150 : X86.Reaches cfg (base + 0x150#64)
      (X86.codeAt (base + 0x150#64) [0xe8#8, m0, m1, m2, m3] ∗ X86.regsOwn rb8 ∗ X86.ptsToUninit rspCall 8)
      (fun pc' => ⌜pc' = pl.atomAddr memcpyAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0x155#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x150#64)
      (disp := (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64)
      (bs := [0xe8#8, m0, m1, m2, m3]) (rb := rb8) (hext _) (by simp) (by simp) (decode_callRel_5 m0 m1 m2 m3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp' : rb8.readReg64 .rsp - 8#64 = rspCall := by
      change rb3.readReg64 .rsp - 8#64 = _; rw [hsp3]; exact bv64_sub58_sub8 rsp
    rw [hsp', hMW, show base + 0x150#64 + BitVec.ofNat 64 5 = base + 0x155#64 from bv64_add2_sa _ _ _ _ rfl, hTgtMc] at h
    exact (show X86.Reaches cfg (base + 0x150#64) _
      (fun pc' => ⌜pc' = pl.atomAddr memcpyAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0x155#64)) from h)
  refine step_bind hc150 hs150 (by sep_perm) ?_
  have hAlignCall : X86.rspAlignedEntry rspCall := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have hsub : rspCall.toNat = rsp.toNat - 0x60 :=
      bv64_toNat_sub_of_le (by dsimp only [rsp]; omega)
    rw [hsub]; dsimp only [rsp] at halign ⊢; omega
  have hMc := memcpy_uninit_fnSpecAt (cfg := cfg) (pl := pl)
    (oldPtr + 8#64) (rsp1 + 0x38#64) .full (AsmCore.leBytes64 oldSa.mask) rfl
    rbCall (base + 0x155#64) (cap - 0x60) hAlignCall hdf3 (Nat.zero_le _)
  dsimp only [memcpyUninitFnSpec] at hMc
  rw [readCallConvArgs_sysv6] at hMc; dsimp only [] at hMc
  have hspCall : rbCall.readReg64 .rsp = rspCall := rfl
  rw [hspCall, AtomSep.Pure.leBytes64_length oldSa.mask] at hMc
  have hMc' : X86.Reaches cfg (pl.atomAddr memcpyAtomId)
      (CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0x155#64) ∗ X86.stackBytes rspCall (cap - 0x60) ∗
        X86.ptsToUninit (oldPtr + 8#64) 8 ∗ X86.ptsTo (rsp1 + 0x38#64) .full (AsmCore.leBytes64 oldSa.mask))
      (fun pc' => ⌜pc' = base + 0x155#64⌝ ∗
        ∃ₛ rb9 : X86Regs, ⌜SysvPreserved sysv6Cc rbCall rb9⌝ ∗
          X86.regsOwn rb9 ∗ X86.retSlot rspCall (base + 0x155#64) ∗ X86.stackBytes rspCall (cap - 0x60) ∗
          X86.ptsTo (oldPtr + 8#64) .full (AsmCore.leBytes64 oldSa.mask) ∗
          X86.ptsTo (rsp1 + 0x38#64) .full (AsmCore.leBytes64 oldSa.mask)) := by
    have hpure : rbCall.readReg64 .rdi = oldPtr + 8#64 ∧
        rbCall.readReg64 .rsi = rsp1 + 0x38#64 ∧
        (rbCall.readReg64 .rdx).toNat = 8 ∧
        (oldPtr + 8#64).toNat + 8 ≤ 2 ^ 64 ∧
        (rsp1 + 0x38#64).toNat + 8 ≤ 2 ^ 64 := by
      refine ⟨rfl, rfl, rfl, ?_,
        rsp_sub_add_bound (d := 0x58) (a := 0x38) (m := 8) (by dsimp only [rsp]; omega) (by decide) (by decide)⟩
      rw [BitVec.toNat_add]; change (oldPtr.toNat + 8) % 2 ^ 64 + 8 ≤ 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine X86.Reaches.mono_pre (by
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hpure X86.Entails.rfl) ?_
        dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm)
      (X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _
        (X86.sepExists_mono fun rb9 => by
          refine X86.Entails.trans (by sep_perm : _ ⊢
            ((⌜SysvPreserved sysv6Cc rbCall rb9⌝ ∗ X86.regsOwn rb9 ∗
              X86.retSlot rspCall (base + 0x155#64) ∗ X86.stackBytes rspCall (cap - 0x60) ∗
              X86.ptsTo (oldPtr + 8#64) .full (AsmCore.leBytes64 oldSa.mask) ∗
              X86.ptsTo (rsp1 + 0x38#64) .full (AsmCore.leBytes64 oldSa.mask)) ∗ _))
            (X86.sepConj_elim_left _ _))) hMc)
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (((CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rbCall ∗
          X86.retSlot rspCall (base + 0x155#64) ∗ X86.stackBytes rspCall (cap - 0x60) ∗
          X86.ptsToUninit (oldPtr + 8#64) 8 ∗ X86.ptsTo (rsp1 + 0x38#64) .full (AsmCore.leBytes64 oldSa.mask)) ∗
          (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
           X86.retSlot rsp retAddr ∗ X86.ptsToUninit rsp1 0x20 ∗
           X86.ptsToU64 (rsp1 + 0x20#64) .full oldSa.handler ∗
           X86.ptsToU64 (rsp1 + 0x28#64) .full oldSa.flags ∗
           X86.ptsToU64 (rsp1 + 0x30#64) .full oldSa.restorer ∗
           X86.ptsToU64 oldPtr .full oldSa.handler ∗
           X86.ptsToU32 (oldPtr + 0x88#64) .full (oldSa.flags.truncate 32) ∗
           X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
           X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
           X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q)) ∗ _))
        (X86.sepConj_elim_left _ _)) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame
      (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
        X86.retSlot rsp retAddr ∗ X86.ptsToUninit rsp1 0x20 ∗
        X86.ptsToU64 (rsp1 + 0x20#64) .full oldSa.handler ∗
        X86.ptsToU64 (rsp1 + 0x28#64) .full oldSa.flags ∗
        X86.ptsToU64 (rsp1 + 0x30#64) .full oldSa.restorer ∗
        X86.ptsToU64 oldPtr .full oldSa.handler ∗
        X86.ptsToU32 (oldPtr + 0x88#64) .full (oldSa.flags.truncate 32) ∗
        X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗ Q) hMc')) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb9 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall rb9⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres9 => ?_
  have hsp9 : rb9.readReg64 .rsp = rsp1 := by
    have h := hpres9.1; rw [hspCall] at h; rw [h]; exact bv64_sub60_add8 rsp
  have hdf9 : rb9.rflags.df = false := hpres9.2.1.trans hdf3
  have hcal9 : ∀ r ∈ ([.rbx, .r13, .r14, .r15] : List Reg64), rb9.readReg64 r = rbCall.readReg64 r := by
    intro r hr
    have hmem : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
    have h := hpres9.2.2 (X86Loc.gpr r) hmem
    change Val.int .w64 (rb9.readReg64 r) = Val.int .w64 (rbCall.readReg64 r) at h
    exact eq_of_heq (Val.int.inj h).2
  -- Reclaim `rspCall` (8B) and `rsp1 + 0x20..0x40` (32B) back to `ptsToUninit`
  refine X86.Reaches.mono_pre (by dsimp only [X86.retSlot]; sep_perm :
      _ ⊢ (X86.ptsTo rspCall .full (AsmCore.leBytes64 (base + 0x155#64)) ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [AtomSep.Pure.leBytes64_length (base + 0x155#64)]
  refine X86.Reaches.mono_pre (by
      rw [hspOldSa]; sep_perm :
      _ ⊢ (X86.ptsTo (rsp1 + 0x20#64) .full (AsmCore.SigAction.toBytes oldSa) ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [AtomSep.length_sigAction_toBytes oldSa]
  -- Join `oldPtr` (+0..8 and +8..16) into `leBytes64 handler ++ leBytes64 mask`
  have hjoinOld :
      (X86.ptsToU64 oldPtr .full oldSa.handler ∗
        X86.ptsTo (oldPtr + 8#64) .full (AsmCore.leBytes64 oldSa.mask)) =
      X86.ptsTo oldPtr .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) := by
    symm; dsimp only [X86.ptsToU64]
    have h := X86.ptsTo_append (addr := oldPtr) (q := .full)
      (bs1 := AsmCore.leBytes64 oldSa.handler) (bs2 := AsmCore.leBytes64 oldSa.mask)
      (by simp only [AtomSep.Pure.leBytes64_length]; omega)
    rw [AtomSep.Pure.leBytes64_length] at h; exact h
  -- 155: jmp 117
  refine step_bind hc155 (by
      have h := step_jmp_rel (cfg := cfg) (pc := base + 0x155#64) (disp := 0xffffffffffffffc0#64)
        (bs := [0xeb#8, 0xc0#8]) (rb := rb9) (hext _) (by decide) (by decide) rfl
      have ha : base + 0x155#64 + BitVec.ofNat 64 2 + 0xffffffffffffffc0#64 = base + 0x117#64 := bv64_add3_sa _ _ _ _ _ rfl
      dsimp only [List.length_cons, List.length_nil] at h; rw [ha] at h; exact h) (by sep_perm) ?_
  exact X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by dsimp only [X86.ptsToU32, X86.retSlot]; rw [← hjoinOld]; sep_perm : _ ⊢
        ((X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb9 ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes rspCall (cap - 0x60) ∗
          X86.ptsToUninit rspCall 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.ptsToU64 (rsp - 0x18#64) .full (rb.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp - 0x10#64) .full (rb.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r12) ∗
          (X86.ptsTo oldPtr .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
           X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32)) ∗ Q)) ∗ _))
        (X86.sepConj_elim_left _ _))
    (libc_sigaction_ret_from_117 (Q := X86.ptsTo oldPtr .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
        X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32)) ∗ Q)
      hreal hpl halign hdfRb hcap hcapRsp
      ((hcal9 .rbx (by simp)).trans ((hreg3 .rbx).trans (hreg2 .rbx)))
      hsp9 hdf9
      ((hcal9 .r13 (by simp)).trans ((hreg3 .r13).trans ((hreg2 .r13).trans hr13)))
      ((hcal9 .r14 (by simp)).trans ((hreg3 .r14).trans ((hreg2 .r14).trans hr14)))
      ((hcal9 .r15 (by simp)).trans ((hreg3 .r15).trans ((hreg2 .r15).trans hr15))))

private theorem or_mask32_truncate (saFlags : BitVec 32) :
    (((saFlags.zeroExtend 64 ||| (0x04000000#64 &&& opSizeMask .D32)) &&&
      opSizeMask .D32)).truncate 32 = saFlags ||| 0x04000000#32 := by
  have h1 : (0x04000000#64 &&& opSizeMask .D32) = (0x04000000#32).zeroExtend 64 := by decide
  have h2 : opSizeMask .D32 = (0xffffffff#32).zeroExtend 64 := by decide
  rw [h1, h2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h3 : (0xffffffff#32 : BitVec 32).getLsbD i = true := by
    have hall : ∀ j : Fin 32, (0xffffffff#32 : BitVec 32).getLsbD j.val = true := by decide
    exact hall ⟨i, hi⟩
  simp [BitVec.truncate, BitVec.zeroExtend, hi, h3]

private theorem computeLogicFlags_zf_q64 (v : BitVec 64) (df : Bool) :
    (computeLogicFlags .Q64 v df).1.zf = decide (v = 0#64) := by
  dsimp only [computeLogicFlags, opSizeMask]
  rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  by_cases h : v = 0#64 <;> simp [h]

private theorem computeLogicFlags_sf_d32_zero :
    (computeLogicFlags .D32 (((0#64 : BitVec 64).truncate 32).zeroExtend 64) false).1.sf = false := by
  decide

private theorem evalCond_be_sub_one_le1 {v : BitVec 64} (h : v.toNat ≤ 1) :
    evalCond .be (computeSub .Q64 v 1#64 false false).2 = true := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · have hv : v = 0#64 := BitVec.eq_of_toNat_eq h0; rw [hv]; decide
  · have hv : v = 1#64 := BitVec.eq_of_toNat_eq h1; rw [hv]; decide

private theorem evalCond_be_sub_one_gt1 {v : BitVec 64} (h : ¬ v.toNat ≤ 1) :
    evalCond .be (computeSub .Q64 v 1#64 false false).2 = false := by
  dsimp only [evalCond, computeSub, opSizeMask, OpSize.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero,
    show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  have hzf : (v - 1#64 == 0#64) = false := by
    refine beq_false_of_ne fun h0 => ?_
    have hv1 : v = 1#64 := by rw [← BitVec.sub_add_cancel v 1#64, h0, BitVec.zero_add]
    have hvn : v.toNat = 1 := by rw [hv1]; rfl
    omega
  simp [hzf]; omega

private theorem bv64_add_zero_shl3 (a : BitVec 64) : a + (0#64 <<< 3) + 0#64 = a := by
  rw [show (0#64 <<< 3 : BitVec 64) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]

private theorem trunc32_add_neg1 (x : BitVec 64) :
    (x + 0xffffffffffffffff#64).truncate 32 = x.truncate 32 - 1#32 := by
  change (x + 0xffffffffffffffff#64).setWidth 32 = x.setWidth 32 - 1#32
  rw [BitVec.setWidth_add x 0xffffffffffffffff#64 (by decide),
    show (0xffffffffffffffff#64).setWidth 32 = -1#32 from rfl, ← BitVec.sub_eq_add_neg]

private theorem shr6_signExtend_sub1_eq_zero {sig32 : BitVec 32} (hlo : 1 ≤ sig32.toNat) (hhi : sig32.toNat ≤ 64) :
    ((sig32 - 1#32).signExtend 64) >>> 6 = 0#64 := by
  have hdec : ∀ n : Fin 65, 1 ≤ n.val → (((BitVec.ofNat 32 n.val) - 1#32).signExtend 64) >>> 6 = 0#64 := by
    decide +kernel
  have hsig : BitVec.ofNat 32 sig32.toNat = sig32 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sig32.isLt])
  rw [← hsig]
  exact hdec ⟨sig32.toNat, by omega⟩ hlo

private theorem and_restart_mask32 (saFlags : BitVec 32) :
    (saFlags.zeroExtend 64 &&& (0x10000000#64 &&& opSizeMask .D32)) &&& opSizeMask .D32 =
      (saFlags &&& 0x10000000#32).zeroExtend 64 := by
  have h1 : (0x10000000#64 &&& opSizeMask .D32) = (0x10000000#32).zeroExtend 64 := by decide
  have h2 : opSizeMask .D32 = (0xffffffff#32).zeroExtend 64 := by decide
  rw [h1, h2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · have h3 : (0xffffffff#32 : BitVec 32).getLsbD i = true := by
      have hall : ∀ j : Fin 32, (0xffffffff#32 : BitVec 32).getLsbD j.val = true := by decide
      exact hall ⟨i, h32⟩
    simp [h3]
  · rw [BitVec.getLsbD_of_ge saFlags i (by omega)]
    simp

private theorem computeLogicFlags_zf_d32_zero :
    (computeLogicFlags .D32 0#64 false).1.zf = true := by decide

private theorem computeLogicFlags_zf_d32_masked_of_ne {x : BitVec 64}
    (h : x &&& opSizeMask .D32 ≠ 0#64) (df : Bool) :
    (computeLogicFlags .D32 (x &&& opSizeMask .D32) df).1.zf = false := by
  dsimp only [computeLogicFlags]
  rw [BitVec.and_assoc, BitVec.and_self]
  exact beq_false_of_ne h

private theorem computeLogicFlags_zf_d32_zero_of_df (df : Bool) :
    (computeLogicFlags .D32 (((0#64 : BitVec 64).truncate 32).zeroExtend 64) df).1.zf = true := by
  cases df <;> decide

private theorem computeLogicFlags_zf_d32_one_of_df (df : Bool) :
    (computeLogicFlags .D32 (((1#64 : BitVec 64).truncate 32).zeroExtend 64) df).1.zf = false := by
  cases df <;> decide

private theorem evalCond_ne_sub8_zero_eq0 {b : BitVec 8} (h : b = 0#8) :
    evalCond .ne (computeSub .B8 (b.zeroExtend 64) (0#64 &&& opSizeMask .B8) false false).2 = false := by
  rw [h]; decide

private theorem evalCond_ne_sub8_zero_ne0 {b : BitVec 8} (h : b ≠ 0#8) :
    evalCond .ne (computeSub .B8 (b.zeroExtend 64) (0#64 &&& opSizeMask .B8) false false).2 = true := by
  dsimp only [evalCond, computeSub, opSizeMask, OpSize.bits]
  have h1 : (b.zeroExtend 64 &&& 0xff#64) = b.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have h3 : (0xff#64 : BitVec 64).getLsbD i = true := by
        have hall : ∀ j : Fin 8, (0xff#64 : BitVec 64).getLsbD j.val = true := by decide
        exact hall ⟨i, h8⟩
      simp [h3]
    · rw [BitVec.getLsbD_of_ge b i (by omega)]; simp
  have h2 : (0#64 &&& 0xff#64 &&& 0xff#64) = 0#64 := rfl
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  have hne : b.zeroExtend 64 ≠ 0#64 := fun h0 => by
    have htr : (b.zeroExtend 64).truncate 8 = b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, BitVec.zeroExtend, hi]
    have := congrArg (BitVec.truncate 8) h0
    rw [htr] at this; exact h this
  simp [beq_false_of_ne hne]

private theorem bv64_add3_eq (a b c d e : BitVec 64) (h : b + c + d = e) :
    a + b + c + d = a + e := by
  rw [BitVec.add_assoc a b c, BitVec.add_assoc a (b + c) d, h]

private theorem bv64_add2_eq (a b c d : BitVec 64) (h : b + c = d) :
    a + b + c = a + d := by
  rw [BitVec.add_assoc a b c, h]

private theorem pack_muslSigactionGlobals (pl : LinkPlacement)
    (hs : BitVec 64) (unmask eintr : BitVec 32)
    (hinv : MuslSigactionGlobalsInv hs unmask eintr) :
    (X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs ∗
      X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask ∗
      X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full eintr) ⊢
      MuslSigactionGlobals pl := by
  dsimp only [MuslSigactionGlobals]
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun h => ∃ₛ u : BitVec 32, ∃ₛ e : BitVec 32,
      ⌜MuslSigactionGlobalsInv h u e⌝ ∗
      X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full h ∗
      X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full u ∗
      X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full e) hs)
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun u => ∃ₛ e : BitVec 32,
      ⌜MuslSigactionGlobalsInv hs u e⌝ ∗
      X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs ∗
      X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full u ∗
      X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full e) unmask)
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun e =>
      ⌜MuslSigactionGlobalsInv hs unmask e⌝ ∗
      X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs ∗
      X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask ∗
      X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full e) eintr)
  exact X86.pure_sepConj_intro_left hinv (by sep_perm)

/-- Pure-register tail `0xec..0x109` of `__libc_sigaction` set path over opaque frame `F`. -/
private theorem libc_sigaction_set_fromEC_core {cfg : RunCfg} {base rsp1 oldPtr : BitVec 64}
    {slice : List (BitVec 8)} {rb rb8 : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcec : X86.codeAt base slice ⊢ X86.codeAt (base + 0xec#64) [0x48#8, 0x8d#8, 0x54#8, 0x24#8, 0x20#8])
    (hcf1 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf1#64) [0x48#8, 0x85#8, 0xed#8])
    (hcf4 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf4#64) [0x48#8, 0x89#8, 0xe6#8])
    (hcf7 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf7#64) [0x48#8, 0x0f#8, 0x44#8, 0xd3#8])
    (hcfb : X86.codeAt base slice ⊢ X86.codeAt (base + 0xfb#64) [0x49#8, 0x63#8, 0xfc#8])
    (hcfe : X86.codeAt base slice ⊢ X86.codeAt (base + 0xfe#64) [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hc104 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x104#64) [0xb8#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8])
    (hbx8 : rb8.readReg64 .rbx = 0#64)
    (hbp8 : rb8.readReg64 .rbp = oldPtr)
    (hr128 : rb8.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64)
    (hsp8 : rb8.readReg64 .rsp = rsp1)
    (hdf8 : rb8.rflags.df = false)
    (hr138 : rb8.readReg64 .r13 = rb.readReg64 .r13)
    (hr148 : rb8.readReg64 .r14 = rb.readReg64 .r14)
    (hr158 : rb8.readReg64 .r15 = rb.readReg64 .r15)
    (hcont : ∀ (rbSys : X86Regs),
      rbSys.readReg64 .rax = X86.__NR_rt_sigaction →
      (rbSys.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.readReg64 .rsi = rsp1 →
      rbSys.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) →
      rbSys.readReg64 .r10 = 8#64 →
      rbSys.readReg64 .rbp = oldPtr →
      rbSys.readReg64 .rsp = rsp1 →
      rbSys.rflags.df = false →
      rbSys.readReg64 .r13 = rb.readReg64 .r13 →
      rbSys.readReg64 .r14 = rb.readReg64 .r14 →
      rbSys.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 0x109#64) (X86.codeAt base slice ∗ X86.regsOwn rbSys ∗ F) post) :
    X86.Reaches cfg (base + 0xec#64) (X86.codeAt base slice ∗ X86.regsOwn rb8 ∗ F) post := by
  let rb9 := rb8.writeReg64 .rdx (rsp1 + 0x20#64)
  refine step_bind hcec (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0xec#64) (disp := 0x20#64)
        (bs := [0x48#8, 0x8d#8, 0x54#8, 0x24#8, 0x20#8]) (dst := .rdx) (base := .rsp) (rb := rb8)
        (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hsp8, bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  have hsf1 := step_test_reg64_self (cfg := cfg) (pc := base + 0xf1#64)
    (bs := [0x48#8, 0x85#8, 0xed#8]) (r := .rbp) (rb := rb9) (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hcf1 (by
      dsimp only [List.length_cons, List.length_nil] at hsf1
      rw [bv64_add2_sa _ _ _ _ rfl] at hsf1; exact hsf1) (by sep_perm)
    fun rb10 hag10 => ?_
  have hreg10 : ∀ r, rb10.readReg64 r = rb9.readReg64 r := fun r => agreeExcept_af_regs hag10 r
  have hdf10 : rb10.rflags.df = false := hag10.2.2.1.2.2.2.2.2.2.symm.trans hdf8
  have hzf10 : rb10.rflags.zf = decide (oldPtr = 0#64) := by
    rw [← hag10.2.2.1.2.2.2.1 (by decide)]
    have hbp9 : rb9.readReg64 .rbp = oldPtr := (readReg64_writeReg64_ne_sa _ (by decide) _).trans hbp8
    rw [hbp9]
    exact computeLogicFlags_zf_q64 oldPtr _
  let rb11 := rb10.writeReg64 .rsi rsp1
  refine step_bind hcf4 (step_mov64_eq (rb := rb10) (rb' := rb11) (dst := .rsi) (src := .rsp)
    (hext _) (by decide) (by decide) rfl (bv64_add2_sa _ _ _ _ rfl)
    ((hreg10 .rsp).trans ((readReg64_writeReg64_ne_sa _ (by decide) _).trans hsp8)) rfl) (by sep_perm) ?_
  let rb12 := if evalCond .e rb11.rflags then rb11.writeReg64 .rdx (rb11.readReg64 .rbx) else rb11
  refine step_bind hcf7 (by
      have h := step_cmovcc_reg64_reg64 (cfg := cfg) (pc := base + 0xf7#64)
        (bs := [0x48#8, 0x0f#8, 0x44#8, 0xd3#8]) (cc := .e) (dst := .rdx) (src := .rbx) (rb := rb11)
        (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  have hdx12 : rb12.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) := by
    have hev : evalCond .e rb11.rflags = decide (oldPtr = 0#64) := by
      change rb10.rflags.zf = decide (oldPtr = 0#64); exact hzf10
    dsimp only [rb12]; rw [hev]
    by_cases h0 : oldPtr = 0#64
    · simp only [h0, decide_true, ↓reduceIte]
      exact (readReg64_writeReg64_self_sa _ _ _).trans
        ((readReg64_writeReg64_ne_sa _ (by decide) _).trans
          ((hreg10 .rbx).trans ((readReg64_writeReg64_ne_sa _ (by decide) _).trans hbx8)))
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (readReg64_writeReg64_ne_sa _ (by decide) _).trans
        ((hreg10 .rdx).trans (readReg64_writeReg64_self_sa _ _ _))
  have hreg12_ne : ∀ r, r ≠ .rdx → rb12.readReg64 r = rb11.readReg64 r := by
    intro r hne; dsimp only [rb12]; split
    · exact readReg64_writeReg64_ne_sa _ hne _
    · rfl
  have hdf12 : rb12.rflags.df = false := by dsimp only [rb12]; split <;> exact hdf10
  refine reaches_abstract_regs_sa
    (PropRb := fun r =>
      r.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) ∧
      (∀ reg, reg ≠ .rdx → r.readReg64 reg = rb11.readReg64 reg) ∧
      r.rflags.df = false)
    rb12 ⟨hdx12, hreg12_ne, hdf12⟩ fun rb12 ⟨hdx12, hreg12_ne, hdf12⟩ => ?_
  let rb13 := rb12.writeReg64 .rdi (((rb12.readReg64 .r12).truncate 32).signExtend 64)
  refine step_bind hcfb (by
      have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0xfb#64)
        (bs := [0x49#8, 0x63#8, 0xfc#8]) (dst := .rdi) (src := .r12) (rb := rb12)
        (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  let rb14 := rb13.writeReg64 .r10 8#64
  refine step_bind hcfe (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0xfe#64) (imm := 8#64)
        (bs := [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r10) (rb := rb13)
        (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [show ((8#64 : BitVec 64).truncate 32).zeroExtend 64 = 8#64 from rfl,
          bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  let rb15 := rb14.writeReg64 .rax X86.__NR_rt_sigaction
  refine step_bind hc104 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x104#64) (imm := X86.__NR_rt_sigaction)
        (bs := [0xb8#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb14)
        (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [show (X86.__NR_rt_sigaction.truncate 32).zeroExtend 64 = X86.__NR_rt_sigaction from rfl,
          bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  have h15_12 : ∀ r : Reg64, r ≠ .rax → r ≠ .r10 → r ≠ .rdi → rb15.readReg64 r = rb12.readReg64 r := by
    intro r h1 h2 h3
    dsimp only [rb15, rb14, rb13]
    rw [readReg64_writeReg64_ne_sa _ h1, readReg64_writeReg64_ne_sa _ h2, readReg64_writeReg64_ne_sa _ h3]
  have h11_8 : ∀ r : Reg64, r ≠ .rsi → r ≠ .rdx → rb11.readReg64 r = rb8.readReg64 r := by
    intro r h1 h2
    dsimp only [rb11]
    rw [readReg64_writeReg64_ne_sa _ h1, hreg10 r, readReg64_writeReg64_ne_sa _ h2]
  have hdi15 : (rb15.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 := by
    rw [show rb15.readReg64 .rdi = (((rb12.readReg64 .r12).truncate 32).signExtend 64) by
      dsimp only [rb15, rb14, rb13]
      rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
        readReg64_writeReg64_self_sa]]
    rw [truncate32_signExtend64, hreg12_ne .r12 (by decide),
      h11_8 .r12 (by decide) (by decide), hr128, truncate32_zeroExtend64]
  refine X86.Reaches.mono_pre (by sep_perm)
    (hcont rb15
      (readReg64_writeReg64_self_sa _ _ _) hdi15
      ((h15_12 .rsi (by decide) (by decide) (by decide)).trans ((hreg12_ne .rsi (by decide)).trans (readReg64_writeReg64_self_sa _ _ _)))
      ((h15_12 .rdx (by decide) (by decide) (by decide)).trans hdx12)
      (by dsimp only [rb15, rb14]; rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa])
      ((h15_12 .rbp (by decide) (by decide) (by decide)).trans ((hreg12_ne .rbp (by decide)).trans ((h11_8 .rbp (by decide) (by decide)).trans hbp8)))
      ((h15_12 .rsp (by decide) (by decide) (by decide)).trans ((hreg12_ne .rsp (by decide)).trans ((h11_8 .rsp (by decide) (by decide)).trans hsp8)))
      hdf12
      ((h15_12 .r13 (by decide) (by decide) (by decide)).trans ((hreg12_ne .r13 (by decide)).trans ((h11_8 .r13 (by decide) (by decide)).trans hr138)))
      ((h15_12 .r14 (by decide) (by decide) (by decide)).trans ((hreg12_ne .r14 (by decide)).trans ((h11_8 .r14 (by decide) (by decide)).trans hr148)))
      ((h15_12 .r15 (by decide) (by decide) (by decide)).trans ((hreg12_ne .r15 (by decide)).trans ((h11_8 .r15 (by decide) (by decide)).trans hr158))))

/-- `__libc_sigaction` shared join point `0xb8..0x109`: packs 32-byte `k_sigaction` at `0(%rsp)`
    via `memcpy` and sets up `rt_sigaction` syscall arguments at `0x109`. -/
private theorem libc_sigaction_set_fromB8 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rbb8 : X86Regs} {retAddr actPtr oldPtr : BitVec 64} {cap : Nat}
    {dqThr dqAct : Dfrac} {thrByte : BitVec 8} {actBs : List (BitVec 8)}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hactLim : actPtr.toNat + 152 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs)
    (haxB8 : rbb8.readReg64 .rax = (AsmCore.word32OfBytesLE actBs 0x88).zeroExtend 64)
    (hdxB8 : rbb8.readReg64 .rdx = AsmCore.word64OfBytesLE actBs 0)
    (hr8B8 : rbb8.readReg64 .r8 = actPtr)
    (hbpB8 : rbb8.readReg64 .rbp = oldPtr)
    (hr12B8 : rbb8.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64)
    (hspB8 : rbb8.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdfB8 : rbb8.rflags.df = false)
    (hr13B8 : rbb8.readReg64 .r13 = rb.readReg64 .r13)
    (hr14B8 : rbb8.readReg64 .r14 = rb.readReg64 .r14)
    (hr15B8 : rbb8.readReg64 .r15 = rb.readReg64 .r15)
    (hcont : ∀ (rbSys : X86Regs) (kActBs : List (BitVec 8)),
      let rsp := rb.readReg64 .rsp
      let rsp1 := rsp - 0x58#64
      rbSys.readReg64 .rax = X86.__NR_rt_sigaction →
      (rbSys.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.readReg64 .rsi = rsp1 →
      rbSys.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) →
      rbSys.readReg64 .r10 = 8#64 →
      rbSys.readReg64 .rbp = oldPtr →
      rbSys.readReg64 .rsp = rsp1 →
      rbSys.rflags.df = false →
      rbSys.readReg64 .r13 = rb.readReg64 .r13 →
      rbSys.readReg64 .r14 = rb.readReg64 .r14 →
      rbSys.readReg64 .r15 = rb.readReg64 .r15 →
      kActBs.length = 32 →
      AtomSep.ValidRtSigactionSet ((rb.readReg64 .rdi).truncate 32) kActBs →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x109#64)
        (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
          CodeAtomLoaded memcpyAtom pl ∗
          X86.regsOwn rbSys ∗
          X86.retSlot rsp retAddr ∗
          X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗
          X86.ptsTo rsp1 .full kActBs ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          X86.ptsTo actPtr dqAct actBs ∗ P)
        post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0xb8#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗ CodeAtomLoaded memcpyAtom pl ∗
        X86.regsOwn rbb8 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 0x60#64) (cap - 0x60) ∗ X86.ptsToUninit (rb.readReg64 .rsp - 0x60#64) 8 ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 0x58#64) 0x20 ∗ X86.ptsToUninit ((rb.readReg64 .rsp - 0x58#64) + 0x20#64) 0x20 ∗
        X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        X86.ptsTo actPtr dqAct actBs ∗ P) post := by
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  let saHandler := AsmCore.word64OfBytesLE actBs 0
  let saFlags := AsmCore.word32OfBytesLE actBs 0x88
  let saMaskBs := (actBs.drop 8).take 8
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hlen : slice.length = 357 := by
    rw [(codeAtomRealizesSlice_bounds hreal).1, libc_sigaction_len]
  have hactLen : actBs.length = 152 := hvalid.1
  have hMaskLen : saMaskBs.length = 8 := by dsimp only [saMaskBs]; rw [List.length_take, List.length_drop]; omega
  have hcha9 := codeAt_libc_chunk hreal libc_sigaction_chunk_a9 (by decide)
  have hchec := codeAt_libc_chunk hreal libc_sigaction_chunk_ec (by decide)
  have hcb8 := codeAt_from_chunk hcha9 (relOff := 15) (len := 5) (sub := [0x0d#8, 0x00#8, 0x00#8, 0x00#8, 0x04#8]) (off64 := 0xb8#64) (by decide) (by decide) rfl rfl
  have hcbd := codeAt_from_chunk hcha9 (relOff := 20) (len := 4) (sub := [0x48#8, 0x89#8, 0x14#8, 0x24#8]) (off64 := 0xbd#64) (by decide) (by decide) rfl rfl
  have hcc1 := codeAt_from_chunk hcha9 (relOff := 24) (len := 4) (sub := [0x49#8, 0x8d#8, 0x70#8, 0x08#8]) (off64 := 0xc1#64) (by decide) (by decide) rfl rfl
  have hcc5 := codeAt_from_chunk hcha9 (relOff := 28) (len := 5) (sub := [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0xc5#64) (by decide) (by decide) rfl rfl
  have hcca := codeAt_from_chunk hcha9 (relOff := 33) (len := 2) (sub := [0x48#8, 0x98#8]) (off64 := 0xca#64) (by decide) (by decide) rfl rfl
  have hccc := codeAt_from_chunk hcha9 (relOff := 35) (len := 5) (sub := [0x48#8, 0x8d#8, 0x7c#8, 0x24#8, 0x18#8]) (off64 := 0xcc#64) (by decide) (by decide) rfl rfl
  have hcd1 := codeAt_from_chunk hcha9 (relOff := 40) (len := 5) (sub := [0xbb#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0xd1#64) (by decide) (by decide) rfl rfl
  have hcd6 := codeAt_from_chunk hcha9 (relOff := 45) (len := 5) (sub := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8]) (off64 := 0xd6#64) (by decide) (by decide) rfl rfl
  have hce2 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe2#64) [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x10#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0xe2) (len := 5) (by decide +kernel) (by rw [libc_sigaction_len]; decide) (by decide +kernel)
  have hcec := codeAt_from_chunk hchec (relOff := 0) (len := 5) (sub := [0x48#8, 0x8d#8, 0x54#8, 0x24#8, 0x20#8]) (off64 := 0xec#64) (by decide) (by decide) rfl rfl
  have hcf1 := codeAt_from_chunk hchec (relOff := 5) (len := 3) (sub := [0x48#8, 0x85#8, 0xed#8]) (off64 := 0xf1#64) (by decide) (by decide) rfl rfl
  have hcf4 := codeAt_from_chunk hchec (relOff := 8) (len := 3) (sub := [0x48#8, 0x89#8, 0xe6#8]) (off64 := 0xf4#64) (by decide) (by decide) rfl rfl
  have hcf7 := codeAt_from_chunk hchec (relOff := 11) (len := 4) (sub := [0x48#8, 0x0f#8, 0x44#8, 0xd3#8]) (off64 := 0xf7#64) (by decide) (by decide) rfl rfl
  have hcfb := codeAt_from_chunk hchec (relOff := 15) (len := 3) (sub := [0x49#8, 0x63#8, 0xfc#8]) (off64 := 0xfb#64) (by decide) (by decide) rfl rfl
  have hcfe := codeAt_from_chunk hchec (relOff := 18) (len := 6) (sub := [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0xfe#64) (by decide) (by decide) rfl rfl
  have hc104 := codeAt_from_chunk hchec (relOff := 24) (len := 5) (sub := [0xb8#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x104#64) (by decide) (by decide) rfl rfl
  have hTgtRrt : (base + 0xe2#64) + (X86.Obj.word32OfBytesLE slice 0xde).signExtend 64 =
      pl.symAddr "__restore_rt" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xde, kind := .pc32, target := .sym "__restore_rt" false, addend := (-4) })
      (by rw [libc_sigaction_relocs_eq]; decide) (Or.inl rfl) (libc_sigaction_notTls _) hpl.hRestoreRtDef 0xe2
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__restore_rt" + 0#64 = _; rw [BitVec.add_zero]
  have hTgtMc : (base + 0xec#64) + (X86.Obj.word32OfBytesLE slice 0xe8).signExtend 64 =
      pl.atomAddr memcpyAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xe8, kind := .plt32, target := .sym "memcpy" false, addend := (-4) })
      (by rw [libc_sigaction_relocs_eq]; decide) (Or.inr rfl) (libc_sigaction_notTls _) hpl.hMemcpyDef 0xec
    dsimp only at h; refine h.trans ?_; change pl.symAddr "memcpy" + 0#64 = _
    rw [BitVec.add_zero, hpl.hMemcpyAddr]
  obtain ⟨rr0, rr1, rr2, rr3, hRrBs, hRrW⟩ := slice_word32_take4 (slice := slice) (off := 0xde) (by omega)
  obtain ⟨m0, m1, m2, m3, hMBs, hMW⟩ := slice_word32_take4 (slice := slice) (off := 0xe8) (by omega)
  have hcdb : X86.codeAt base slice ⊢ X86.codeAt (base + 0xdb#64) [0x48#8, 0x8d#8, 0x05#8, rr0, rr1, rr2, rr3] := by
    have h := codeAt_atom_subslice hreal (off := 0xdb) (len := 7) (by rw [libc_sigaction_len]; decide)
    have hop : (slice.drop 0xdb).take 3 = [0x48#8, 0x8d#8, 0x05#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xdb) (len := 3) (by decide +kernel)]; decide +kernel
    rw [list_take_split slice 0xdb 3 4, hop, hRrBs] at h; exact h
  have hce7 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe7#64) [0xe8#8, m0, m1, m2, m3] := by
    have h := codeAt_atom_subslice hreal (off := 0xe7) (len := 5) (by rw [libc_sigaction_len]; decide)
    have hop : (slice.drop 0xe7).take 1 = [0xe8#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xe7) (len := 1) (by decide +kernel)]; decide +kernel
    rw [list_take_split slice 0xe7 1 4, hop, hMBs] at h; exact h
  -- Split `ptsToUninit rsp1 0x20` into four 8-byte slots and `actBs` for `memcpy`
  have hspU32 : X86.ptsToUninit rsp1 0x20 =
      X86.ptsToUninit rsp1 8 ∗ X86.ptsToUninit (rsp1 + 8#64) 8 ∗
      X86.ptsToUninit (rsp1 + 0x10#64) 8 ∗ X86.ptsToUninit (rsp1 + 0x18#64) 8 := by
    have ha1 := X86.ptsToUninit_add (addr := rsp1) (n := 8) (m := 0x18) (by decide)
    have ha2 := X86.ptsToUninit_add (addr := rsp1 + 8#64) (n := 8) (m := 0x10) (by decide)
    have ha3 := X86.ptsToUninit_add (addr := rsp1 + 0x10#64) (n := 8) (m := 8) (by decide)
    rw [show rsp1 + 8#64 + 8#64 = rsp1 + 0x10#64 from bv64_add2_sa _ _ _ _ rfl] at ha2
    rw [show rsp1 + 0x10#64 + 8#64 = rsp1 + 0x18#64 from bv64_add2_sa _ _ _ _ rfl] at ha3
    rw [show (0x20 : Nat) = 8 + 0x18 from rfl, ha1, show (0x18 : Nat) = 8 + 0x10 from rfl, ha2,
        show (0x10 : Nat) = 8 + 8 from rfl, ha3]
  have hspAct := split_musl_act_ptsTo actPtr dqAct actBs hactLen hactLim
  rw [hspU32, hspAct]
  -- b8: or $0x4000000, %eax
  have hsb8 := step_or_reg32_imm (cfg := cfg) (pc := base + 0xb8#64) (imm := 0x04000000#64)
    (bs := [0x0d#8, 0x00#8, 0x00#8, 0x00#8, 0x04#8]) (r := .rax) (rb := rbb8)
    (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hcb8 (by simpa [bv64_add_ofNat_sa] using hsb8) (by sep_perm)
    fun rb1 hag1 => ?_
  have hreg1 : ∀ r, rb1.readReg64 r = (rbb8.writeReg64 .rax
      ((((rbb8.readReg64 .rax).truncate 32).zeroExtend 64 ||| (0x04000000#64 &&& opSizeMask .D32)) &&&
        opSizeMask .D32)).readReg64 r := fun r => agreeExcept_af_regs hag1 r
  have hdf1 : rb1.rflags.df = false := hag1.2.2.1.2.2.2.2.2.2.symm.trans hdfB8
  let flags32 := saFlags ||| 0x04000000#32
  let flags64 := flags32.signExtend 64
  have hax1 : (rb1.readReg64 .rax).truncate 32 = flags32 := by
    rw [hreg1 .rax]; change (((((rbb8.readReg64 .rax).truncate 32).zeroExtend 64 |||
      (0x04000000#64 &&& opSizeMask .D32)) &&& opSizeMask .D32)).truncate 32 = _
    rw [haxB8, truncate32_zeroExtend64]; exact or_mask32_truncate saFlags
  -- bd: mov %rdx, (%rsp)
  refine step_bind hcbd (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0xbd#64) (disp := 0#64)
        (bs := [0x48#8, 0x89#8, 0x14#8, 0x24#8]) (base := .rsp) (src := .rdx) (rb := rb1)
        (hext _) (by decide) (by decide) rfl
      have hsp' : rb1.readReg64 .rsp + 0#64 = rsp1 := by rw [hreg1 .rsp]; change rbb8.readReg64 .rsp + 0#64 = _; rw [hspB8, BitVec.add_zero]
      have hdx' : rb1.readReg64 .rdx = saHandler := (hreg1 .rdx).trans hdxB8
      simpa [hsp', hdx', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  -- c1: lea 8(%r8), %rsi; c5: mov $8, %edx; ca: cltq; cc: lea 0x18(%rsp), %rdi; d1: mov $0, %ebx
  let rb2 := rb1.writeReg64 .rsi (actPtr + 8#64)
  refine step_bind hcc1 (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0xc1#64) (disp := 8#64)
        (bs := [0x49#8, 0x8d#8, 0x70#8, 0x08#8]) (dst := .rsi) (base := .r8) (rb := rb1)
        (hext _) (by decide) (by decide) rfl
      have hr8' : rb1.readReg64 .r8 = actPtr := (hreg1 .r8).trans hr8B8
      simpa [rb2, hr8', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rdx 8#64
  refine step_bind hcc5 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0xc5#64) (imm := 8#64)
        (bs := [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdx) (rb := rb2)
        (hext _) (by decide) (by decide) rfl
      simpa [rb3, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rax flags64
  refine step_bind hcca (by
      have h := step_cdqe (cfg := cfg) (pc := base + 0xca#64) (rb := rb3) (hext _)
      have htr : ((rb3.readReg64 .rax).truncate 32).signExtend 64 = flags64 := by
        change ((rb1.readReg64 .rax).truncate 32).signExtend 64 = _; rw [hax1]
      simpa [rb4, htr, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rdi (rsp1 + 0x18#64)
  refine step_bind hccc (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0xcc#64) (disp := 0x18#64)
        (bs := [0x48#8, 0x8d#8, 0x7c#8, 0x24#8, 0x18#8]) (dst := .rdi) (base := .rsp) (rb := rb4)
        (hext _) (by decide) (by decide) rfl
      have hsp' : rb4.readReg64 .rsp = rsp1 := (hreg1 .rsp).trans hspB8
      simpa [rb5, hsp', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rbx 0#64
  refine step_bind hcd1 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0xd1#64) (imm := 0#64)
        (bs := [0xbb#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rbx) (rb := rb5)
        (hext _) (by decide) (by decide) rfl
      simpa [rb6, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  -- d6: mov %rax, 8(%rsp); db: lea __restore_rt(%rip), %rax; e2: mov %rax, 0x10(%rsp)
  refine step_bind hcd6 (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0xd6#64) (disp := 8#64)
        (bs := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8]) (base := .rsp) (src := .rax) (rb := rb6)
        (hext _) (by decide) (by decide) rfl
      have hsp' : rb6.readReg64 .rsp = rsp1 := (hreg1 .rsp).trans hspB8
      have hax' : rb6.readReg64 .rax = flags64 := rfl
      simpa [hsp', hax', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rax (pl.symAddr "__restore_rt")
  refine step_bind hcdb (by
      have h := step_lea_rip (cfg := cfg) (pc := base + 0xdb#64)
        (disp := (X86.Obj.word32OfBytesLE [rr0, rr1, rr2, rr3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x05#8, rr0, rr1, rr2, rr3]) (dst := .rax) (rb := rb6)
        (hext _) (by simp) (by simp) (decode_lea_rax_rip rr0 rr1 rr2 rr3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hRrW, show base + 0xdb#64 + BitVec.ofNat 64 7 = base + 0xe2#64 from bv64_add2_sa _ _ _ _ rfl, hTgtRrt] at h; exact h) (by sep_perm) ?_
  refine step_bind hce2 (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0xe2#64) (disp := 0x10#64)
        (bs := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x10#8]) (base := .rsp) (src := .rax) (rb := rb7)
        (hext _) (by decide) (by decide) rfl
      have hsp' : rb7.readReg64 .rsp = rsp1 := (hreg1 .rsp).trans hspB8
      have hax' : rb7.readReg64 .rax = pl.symAddr "__restore_rt" := rfl
      simpa [hsp', hax', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  -- e7: call memcpy(rsp1 + 0x18, actPtr + 8, 8)
  let rspCall := rsp - 0x60#64
  let rbCall := rb7.writeReg64 .rsp rspCall
  have hse7 : X86.Reaches cfg (base + 0xe7#64)
      (X86.codeAt (base + 0xe7#64) [0xe8#8, m0, m1, m2, m3] ∗ X86.regsOwn rb7 ∗ X86.ptsToUninit rspCall 8)
      (fun pc' => ⌜pc' = pl.atomAddr memcpyAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0xec#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0xe7#64)
      (disp := (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64)
      (bs := [0xe8#8, m0, m1, m2, m3]) (rb := rb7) (hext _) (by simp) (by simp) (decode_callRel_5 m0 m1 m2 m3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp' : rb7.readReg64 .rsp - 8#64 = rspCall := by
      change rb1.readReg64 .rsp - 8#64 = _; rw [(hreg1 .rsp).trans hspB8]; exact bv64_sub58_sub8 rsp
    have hpc_e7 : base + 0xe7#64 + BitVec.ofNat 64 5 = base + 0xec#64 := bv64_add_ofNat_sa base 0xe7#64 5
    rw [hsp', hMW, hpc_e7, hTgtMc] at h
    exact (show X86.Reaches cfg (base + 0xe7#64) _
      (fun pc' => ⌜pc' = pl.atomAddr memcpyAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0xec#64)) from h)
  refine step_bind hce7 hse7 (by sep_perm) ?_
  have hAlignCall : X86.rspAlignedEntry rspCall := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have hsub : rspCall.toNat = rsp.toNat - 0x60 :=
      bv64_toNat_sub_of_le (by dsimp only [rsp]; omega)
    rw [hsub]; dsimp only [rsp] at halign ⊢; omega
  have hMc := memcpy_uninit_fnSpecAt (cfg := cfg) (pl := pl)
    (rsp1 + 0x18#64) (actPtr + 8#64) dqAct saMaskBs rfl
    rbCall (base + 0xec#64) (cap - 0x60) hAlignCall hdf1 (Nat.zero_le _)
  dsimp only [memcpyUninitFnSpec] at hMc
  rw [readCallConvArgs_sysv6] at hMc; dsimp only [] at hMc
  have hspCall : rbCall.readReg64 .rsp = rspCall := rfl
  rw [hspCall, hMaskLen] at hMc
  have hMc' : X86.Reaches cfg (pl.atomAddr memcpyAtomId)
      (CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0xec#64) ∗ X86.stackBytes rspCall (cap - 0x60) ∗
        X86.ptsToUninit (rsp1 + 0x18#64) 8 ∗ X86.ptsTo (actPtr + 8#64) dqAct saMaskBs)
      (fun pc' => ⌜pc' = base + 0xec#64⌝ ∗
        ∃ₛ rb8 : X86Regs, ⌜SysvPreserved sysv6Cc rbCall rb8⌝ ∗
          X86.regsOwn rb8 ∗ X86.retSlot rspCall (base + 0xec#64) ∗ X86.stackBytes rspCall (cap - 0x60) ∗
          X86.ptsTo (rsp1 + 0x18#64) .full saMaskBs ∗ X86.ptsTo (actPtr + 8#64) dqAct saMaskBs) := by
    have hpure : rbCall.readReg64 .rdi = rsp1 + 0x18#64 ∧
        rbCall.readReg64 .rsi = actPtr + 8#64 ∧
        (rbCall.readReg64 .rdx).toNat = 8 ∧
        (rsp1 + 0x18#64).toNat + 8 ≤ 2 ^ 64 ∧
        (actPtr + 8#64).toNat + 8 ≤ 2 ^ 64 := by
      refine ⟨rfl, rfl, rfl,
        rsp_sub_add_bound (d := 0x58) (a := 0x18) (m := 8) (by dsimp only [rsp]; omega) (by decide) (by decide), ?_⟩
      rw [BitVec.toNat_add]; change (actPtr.toNat + 8) % 2 ^ 64 + 8 ≤ 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine X86.Reaches.mono_pre (by
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hpure X86.Entails.rfl) ?_
        dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm)
      (X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _
        (X86.sepExists_mono fun rb8 => by
          refine X86.Entails.trans (by sep_perm : _ ⊢
            ((⌜SysvPreserved sysv6Cc rbCall rb8⌝ ∗ X86.regsOwn rb8 ∗
              X86.retSlot rspCall (base + 0xec#64) ∗ X86.stackBytes rspCall (cap - 0x60) ∗
              X86.ptsTo (rsp1 + 0x18#64) .full saMaskBs ∗
              X86.ptsTo (actPtr + 8#64) dqAct saMaskBs) ∗ _))
            (X86.sepConj_elim_left _ _))) hMc)
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (((CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rbCall ∗
          X86.retSlot rspCall (base + 0xec#64) ∗ X86.stackBytes rspCall (cap - 0x60) ∗
          X86.ptsToUninit (rsp1 + 0x18#64) 8 ∗ X86.ptsTo (actPtr + 8#64) dqAct saMaskBs) ∗
          (X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.retSlot rsp retAddr ∗
           X86.ptsToU64 rsp1 .full saHandler ∗ X86.ptsToU64 (rsp1 + 8#64) .full flags64 ∗
           X86.ptsToU64 (rsp1 + 0x10#64) .full (pl.symAddr "__restore_rt") ∗
           X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
           X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
           X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
           X86.ptsToU64 actPtr dqAct saHandler ∗
           X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
           X86.ptsToU32 (actPtr + 0x88#64) dqAct saFlags ∗
           X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P)) ∗ _))
        (X86.sepConj_elim_left _ _)) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame
      (X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.retSlot rsp retAddr ∗
        X86.ptsToU64 rsp1 .full saHandler ∗ X86.ptsToU64 (rsp1 + 8#64) .full flags64 ∗
        X86.ptsToU64 (rsp1 + 0x10#64) .full (pl.symAddr "__restore_rt") ∗
        X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
        X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        X86.ptsToU64 actPtr dqAct saHandler ∗
        X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
        X86.ptsToU32 (actPtr + 0x88#64) dqAct saFlags ∗
        X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P) hMc')) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb8 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall rb8⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres8 => ?_
  have hsp8 : rb8.readReg64 .rsp = rsp1 := by
    have h := hpres8.1; rw [hspCall] at h; rw [h]; exact bv64_sub60_add8 rsp
  have hdf8 : rb8.rflags.df = false := hpres8.2.1.trans hdf1
  have hcal8 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb8.readReg64 r = rbCall.readReg64 r := by
    intro r hr
    have hmem : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
    have h := hpres8.2.2 (X86Loc.gpr r) hmem
    change Val.int .w64 (rb8.readReg64 r) = Val.int .w64 (rbCall.readReg64 r) at h
    exact eq_of_heq (Val.int.inj h).2
  have hbx8 : rb8.readReg64 .rbx = 0#64 := hcal8 .rbx (by simp)
  have hbp8 : rb8.readReg64 .rbp = oldPtr := (hcal8 .rbp (by simp)).trans ((hreg1 .rbp).trans hbpB8)
  have hr128 : rb8.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64 :=
    (hcal8 .r12 (by simp)).trans ((hreg1 .r12).trans hr12B8)
  -- Reclaim call slot `rspCall` back to `ptsToUninit`
  refine X86.Reaches.mono_pre (by dsimp only [X86.retSlot]; sep_perm :
      _ ⊢ (X86.ptsTo rspCall .full (AsmCore.leBytes64 (base + 0xec#64)) ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [AtomSep.Pure.leBytes64_length (base + 0xec#64)]
  -- Join packed 32-byte `kActBs` at `rsp1`
  let mask64 := AsmCore.word64OfBytesLE saMaskBs 0
  let kActBs := AsmCore.leBytes64 saHandler ++ AsmCore.leBytes64 flags64 ++
    AsmCore.leBytes64 (pl.symAddr "__restore_rt") ++ AsmCore.leBytes64 mask64
  have hmaskEq : saMaskBs = AsmCore.leBytes64 mask64 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := saMaskBs) (off := 0) (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega)] at h
    exact h.symm
  have hjoinKAct :
      (X86.ptsToU64 rsp1 .full saHandler ∗ X86.ptsToU64 (rsp1 + 8#64) .full flags64 ∗
        X86.ptsToU64 (rsp1 + 0x10#64) .full (pl.symAddr "__restore_rt") ∗
        X86.ptsTo (rsp1 + 0x18#64) .full saMaskBs) =
      X86.ptsTo rsp1 .full kActBs := by
    have hlim0 : rsp1.toNat + 32 ≤ 2 ^ 64 := by
      simpa [rsp1, BitVec.add_zero] using
        rsp_sub_add_bound (rsp := rsp) (d := 0x58) (a := 0) (m := 32)
          (by change 0x58 ≤ (rb.readReg64 .rsp).toNat; omega) (by decide) (by decide)
    have hsa : X86.ptsTo rsp1 .full (AsmCore.SigAction.toBytes ⟨saHandler, flags64, pl.symAddr "__restore_rt", mask64⟩) = _ :=
      sigAction_toBytes_split rsp1 ⟨saHandler, flags64, pl.symAddr "__restore_rt", mask64⟩ hlim0
    rw [hmaskEq]
    have hkb : kActBs = AsmCore.SigAction.toBytes ⟨saHandler, flags64, pl.symAddr "__restore_rt", mask64⟩ := by
      unfold AsmCore.SigAction.toBytes; simp only [kActBs, List.append_assoc]
    rw [hkb, hsa]
  -- ec: lea 0x20(%rsp), %rdx; f1: test %rbp, %rbp; f4: mov %rsp, %rsi; f7: cmove %rbx, %rdx; fb..109
  let Fec : X86.SepProp :=
    CodeAtomLoaded memcpyAtom pl ∗
    X86.retSlot rsp retAddr ∗ X86.stackBytes rspCall (cap - 0x60) ∗
    X86.ptsToUninit rspCall 8 ∗ X86.ptsTo rsp1 .full kActBs ∗
    X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗ X86.sigMaskOwn 0#64 ∗
    MuslSigactionGlobals pl ∗ X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    X86.ptsTo actPtr dqAct actBs ∗ P
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by
          dsimp only [Fec, X86.retSlot]; rw [← hjoinKAct, hspAct]; sep_perm : _ ⊢
          ((X86.codeAt base slice ∗ X86.regsOwn rb8 ∗ Fec) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine libc_sigaction_set_fromEC_core (F := Fec) hext hcec hcf1 hcf4 hcf7 hcfb hcfe hc104
    hbx8 hbp8 hr128 hsp8 hdf8
    ((hcal8 .r13 (by simp)).trans ((hreg1 .r13).trans hr13B8))
    ((hcal8 .r14 (by simp)).trans ((hreg1 .r14).trans hr14B8))
    ((hcal8 .r15 (by simp)).trans ((hreg1 .r15).trans hr15B8))
    fun rbSys haxS hdiS hsiS hdxS hr10S hbpS hspS hdfS hr13S hr14S hr15S => ?_
  refine X86.Reaches.mono_pre ?_
    (hcont rbSys kActBs haxS hdiS hsiS hdxS hr10S hbpS hspS hdfS hr13S hr14S hr15S
      rfl (hvalid.toKernel flags64 (pl.symAddr "__restore_rt") mask64))
  dsimp only [Fec, rspCall, rsp, rsp1, base]; sep_perm

/-- `__libc_sigaction` shared join point `0x8b..0xb8`: checks `SA_RESTART`, optionally sets
    `__eintr_valid_flag := 1` + `a_barrier()`, repacks `MuslSigactionGlobals`, and continues via
    `libc_sigaction_set_fromB8`. -/
private theorem libc_sigaction_set_from8B {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb8b : X86Regs} {retAddr actPtr oldPtr : BitVec 64} {cap : Nat}
    {dqThr dqAct : Dfrac} {thrByte : BitVec 8} {actBs : List (BitVec 8)}
    {hs' : BitVec 64} {unmask' eintr : BitVec 32}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hactLim : actPtr.toNat + 152 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs)
    (hun' : unmask' = 0#32 ∨ unmask' = 1#32)
    (heintr : eintr = 0#32 ∨ eintr = 1#32)
    (hr8_8b : rb8b.readReg64 .r8 = actPtr)
    (hbp_8b : rb8b.readReg64 .rbp = oldPtr)
    (hr12_8b : rb8b.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64)
    (hsp_8b : rb8b.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf_8b : rb8b.rflags.df = false)
    (hr13_8b : rb8b.readReg64 .r13 = rb.readReg64 .r13)
    (hr14_8b : rb8b.readReg64 .r14 = rb.readReg64 .r14)
    (hr15_8b : rb8b.readReg64 .r15 = rb.readReg64 .r15)
    (hcont : ∀ (rbSys : X86Regs) (kActBs : List (BitVec 8)),
      let rsp := rb.readReg64 .rsp
      let rsp1 := rsp - 0x58#64
      rbSys.readReg64 .rax = X86.__NR_rt_sigaction →
      (rbSys.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.readReg64 .rsi = rsp1 →
      rbSys.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) →
      rbSys.readReg64 .r10 = 8#64 →
      rbSys.readReg64 .rbp = oldPtr →
      rbSys.readReg64 .rsp = rsp1 →
      rbSys.rflags.df = false →
      rbSys.readReg64 .r13 = rb.readReg64 .r13 →
      rbSys.readReg64 .r14 = rb.readReg64 .r14 →
      rbSys.readReg64 .r15 = rb.readReg64 .r15 →
      kActBs.length = 32 →
      AtomSep.ValidRtSigactionSet ((rb.readReg64 .rdi).truncate 32) kActBs →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x109#64)
        (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
          CodeAtomLoaded memcpyAtom pl ∗
          X86.regsOwn rbSys ∗
          X86.retSlot rsp retAddr ∗
          X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗
          X86.ptsTo rsp1 .full kActBs ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          X86.ptsTo actPtr dqAct actBs ∗ P)
        post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x8b#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗ CodeAtomLoaded memcpyAtom pl ∗
        X86.regsOwn rb8b ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 0x60#64) (cap - 0x60) ∗ X86.ptsToUninit (rb.readReg64 .rsp - 0x60#64) 8 ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 0x58#64) 0x20 ∗ X86.ptsToUninit ((rb.readReg64 .rsp - 0x58#64) + 0x20#64) 0x20 ∗
        X86.sigMaskOwn 0#64 ∗
        X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs' ∗
        X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask' ∗
        X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full eintr ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        X86.ptsToU64 actPtr dqAct (AsmCore.word64OfBytesLE actBs 0) ∗
        X86.ptsTo (actPtr + 8#64) dqAct ((actBs.drop 8).take 8) ∗
        X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
        X86.ptsToU32 (actPtr + 0x88#64) dqAct (AsmCore.word32OfBytesLE actBs 0x88) ∗
        X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P) post := by
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  let saHandler := AsmCore.word64OfBytesLE actBs 0
  let saFlags := AsmCore.word32OfBytesLE actBs 0x88
  let saMaskBs := (actBs.drop 8).take 8
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hlen : slice.length = 357 := by
    rw [(codeAtomRealizesSlice_bounds hreal).1, libc_sigaction_len]
  have hactLen : actBs.length = 152 := hvalid.1
  have hspAct := split_musl_act_ptsTo actPtr dqAct actBs hactLen hactLim
  have hch8b := codeAt_libc_chunk hreal libc_sigaction_chunk_8b (by decide)
  have hcha9 := codeAt_libc_chunk hreal libc_sigaction_chunk_a9 (by decide)
  have hc8b := codeAt_from_chunk hch8b (relOff := 0) (len := 7) (sub := [0x41#8, 0x8b#8, 0x80#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x8b#64) (by decide) (by decide) rfl rfl
  have hc92 := codeAt_from_chunk hch8b (relOff := 7) (len := 5) (sub := [0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x10#8]) (off64 := 0x92#64) (by decide) (by decide) rfl rfl
  have hc97 := codeAt_from_chunk hch8b (relOff := 12) (len := 2) (sub := [0x74#8, 0x05#8]) (off64 := 0x97#64) (by decide) (by decide) rfl rfl
  have hc99 := codeAt_from_chunk hch8b (relOff := 14) (len := 3) (sub := [0x49#8, 0x8b#8, 0x10#8]) (off64 := 0x99#64) (by decide) (by decide) rfl rfl
  have hc9c := codeAt_from_chunk hch8b (relOff := 17) (len := 2) (sub := [0xeb#8, 0x1a#8]) (off64 := 0x9c#64) (by decide) (by decide) rfl rfl
  have hc9e := codeAt_from_chunk hch8b (relOff := 19) (len := 5) (sub := [0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x9e#64) (by decide) (by decide) rfl rfl
  have hca9 := codeAt_from_chunk hcha9 (relOff := 0) (len := 5) (sub := [0xf0#8, 0x83#8, 0x0c#8, 0x24#8, 0x00#8]) (off64 := 0xa9#64) (by decide) (by decide) rfl rfl
  have hcae := codeAt_from_chunk hcha9 (relOff := 5) (len := 3) (sub := [0x49#8, 0x8b#8, 0x10#8]) (off64 := 0xae#64) (by decide) (by decide) rfl rfl
  have hcb1 := codeAt_from_chunk hcha9 (relOff := 8) (len := 7) (sub := [0x41#8, 0x8b#8, 0x80#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0xb1#64) (by decide) (by decide) rfl rfl
  have hTgtEi : (base + 0xa9#64) + (X86.Obj.word32OfBytesLE slice 0xa5).signExtend 64 =
      pl.atomAddr eintr_valid_flagAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xa5, kind := .pc32, target := .sym "__eintr_valid_flag" false, addend := (-4) })
      (by rw [libc_sigaction_relocs_eq]; decide) (Or.inl rfl) (libc_sigaction_notTls _) hpl.hEintrDef 0xa9
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__eintr_valid_flag" + 0#64 = _
    rw [BitVec.add_zero, hpl.hEintrAddr]
  obtain ⟨e0, e1, e2, e3, hEBs, hEW⟩ := slice_word32_take4 (slice := slice) (off := 0xa5) (by omega)
  have hca3 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa3#64) [0x89#8, 0x05#8, e0, e1, e2, e3] := by
    have h := codeAt_atom_subslice hreal (off := 0xa3) (len := 6) (by rw [libc_sigaction_len]; decide)
    have hop : (slice.drop 0xa3).take 2 = [0x89#8, 0x05#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xa3) (len := 2) (by decide +kernel)]; decide +kernel
    rw [list_take_split slice 0xa3 2 4, hop, hEBs] at h; exact h
  -- 8b: mov 0x88(%r8), %eax; 92: test $0x10000000, %eax; 97: je 9e
  let rbA := rb8b.writeReg64 .rax (saFlags.zeroExtend 64)
  refine step_bind hc8b (by
      have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 0x8b#64) (disp := 0x88#64)
        (bs := [0x41#8, 0x8b#8, 0x80#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (base := .r8)
        (rb := rb8b) (q := dqAct) (v := saFlags) (hext _) (by decide) (by decide) rfl
      simpa [rbA, hr8_8b, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  have hs92 := step_test_reg32_imm (cfg := cfg) (pc := base + 0x92#64) (imm := 0x10000000#64)
    (bs := [0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x10#8]) (r := .rax) (rb := rbA)
    (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hc92 (by simpa [bv64_add_ofNat_sa] using hs92) (by sep_perm)
    fun rbB hagB => ?_
  have hregB : ∀ r, rbB.readReg64 r = rbA.readReg64 r := fun r => agreeExcept_af_regs hagB r
  have hdfB : rbB.rflags.df = false := hagB.2.2.1.2.2.2.2.2.2.symm.trans hdf_8b
  by_cases hres : (saFlags &&& 0x10000000#32) = 0#32
  · -- SA_RESTART clear: je 9e (taken), set `__eintr_valid_flag := 1`, `a_barrier()`, reload handler & flags
    have hje97 : evalCond .e rbB.rflags = true := by
      have hzf : rbB.rflags.zf = true := by
        rw [← hagB.2.2.1.2.2.2.1 (by decide)]
        have h0 : ((((rbA.readReg64 .rax).truncate 32).zeroExtend 64 &&& (0x10000000#64 &&& opSizeMask .D32)) &&&
            opSizeMask .D32) = 0#64 := by
          change (((saFlags.zeroExtend 64).truncate 32).zeroExtend 64 &&& (0x10000000#64 &&& opSizeMask .D32)) &&&
            opSizeMask .D32 = 0#64
          rw [truncate32_zeroExtend64, and_restart_mask32, hres]; rfl
        rw [h0]
        change (computeLogicFlags .D32 0#64 rb8b.rflags.df).1.zf = true
        rw [hdf_8b]; exact computeLogicFlags_zf_d32_zero
      simp [evalCond, hzf]
    refine step_bind hc97 (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x97#64) (disp := 5#64)
          (bs := [0x74#8, 0x05#8]) (cc := .e) (rb := rbB) (hext _) (by decide) (by decide) rfl
        have ha : base + 0x97#64 + BitVec.ofNat 64 2 + 5#64 = base + 0x9e#64 := bv64_add3_eq _ _ _ _ _ (by decide)
        dsimp only [List.length_cons, List.length_nil] at h; simp only [hje97, ↓reduceIte, ha] at h; exact h)
      (by sep_perm) ?_
    -- 9e: mov $1, %eax; a3: mov %eax, __eintr_valid_flag(%rip)
    let rbC := rbB.writeReg64 .rax 1#64
    refine step_bind hc9e (by
        have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x9e#64) (imm := 1#64)
          (bs := [0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rbB)
          (hext _) (by decide) (by decide) rfl
        simpa [rbC, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
    refine step_bind hca3 (by
        have h := step_mov_rip_mem32_reg32_ptsTo (cfg := cfg) (pc := base + 0xa3#64)
          (disp := (X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0).signExtend 64)
          (bs := [0x89#8, 0x05#8, e0, e1, e2, e3]) (src := .rax) (rb := rbC) (vOld := eintr)
          (hext _) (by simp) (by simp) (decode_mov_rip_mem32_eax e0 e1 e2 e3)
        dsimp only [List.length_cons, List.length_nil] at h
        have hpc : base + 0xa3#64 + BitVec.ofNat 64 6 = base + 0xa9#64 := bv64_add2_eq _ _ _ _ (by decide)
        rw [hEW, hpc, hTgtEi] at h; exact h) (by sep_perm) ?_
    -- a9: lock orl $0, (%rsp) — materialize first 4 bytes of `ptsToUninit rsp1 0x20`, execute, reclaim!
    have hsp4 : X86.ptsToUninit rsp1 0x20 = X86.ptsToUninit rsp1 4 ∗ X86.ptsToUninit (rsp1 + 4#64) 0x1c :=
      X86.ptsToUninit_add (addr := rsp1) (n := 4) (m := 0x1c) (by decide)
    rw [hsp4]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToUninit rsp1 4 ∗ _)) ?_
    refine X86.Reaches.materialize_uninit rsp1 4 fun barBs hbarLen => ?_
    let barV := AsmCore.word32OfBytesLE barBs 0
    have hbarEq : barBs = AsmCore.leBytes32 barV := by
      have h := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := barBs) (off := 0) (by omega)
      rw [List.drop_zero, List.take_of_length_le (by omega)] at h
      exact h.symm
    rw [hbarEq]
    have hsa9 := step_lock_or_mem32_imm0 (cfg := cfg) (pc := base + 0xa9#64) (vOld := barV)
      (bs := [0xf0#8, 0x83#8, 0x0c#8, 0x24#8, 0x00#8]) (base := .rsp) (rb := rbC)
      (hext _) (by decide) (by decide) rfl
    have hspC : rbC.readReg64 .rsp = rsp1 := (hregB .rsp).trans hsp_8b
    dsimp only at hsa9; rw [hspC] at hsa9
    refine step_bind hca9 (by simpa [X86.ptsToU32, bv64_add_ofNat_sa] using hsa9) (by sep_perm) ?_
    rw [X86.sepConj_comm (X86.codeAt base slice), X86.sepConj_assoc, X86.sepConj_assoc, X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun rbD => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
        (⌜X86Regs.agreeExcept 0#16 { af := true }
            (rbC.setRFlags (computeLogicFlags .D32 (barV.zeroExtend 64) rbC.rflags.df).1) rbD⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hagD => ?_
    have hregD : ∀ r, rbD.readReg64 r = rbC.readReg64 r := fun r => agreeExcept_af_regs hagD r
    have hdfD : rbD.rflags.df = false := hagD.2.2.1.2.2.2.2.2.2.symm.trans hdfB
    -- Reclaim the 4 barrier bytes back to `ptsToUninit rsp1 4` and rejoin `ptsToUninit rsp1 0x20`
    refine X86.Reaches.mono_pre (by dsimp only [X86.ptsToU32]; sep_perm :
        _ ⊢ (X86.ptsTo rsp1 .full (AsmCore.leBytes32 barV) ∗ _)) ?_
    refine reclaim_ptsTo_sa ?_
    have hlen32 : (AsmCore.leBytes32 barV).length = 4 := rfl
    rw [hlen32]
    -- ae: mov (%r8), %rdx; b1: mov 0x88(%r8), %eax -> fromB8
    let rbE := rbD.writeReg64 .rdx saHandler
    refine step_bind hcae (by
        have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0xae#64) (disp := 0#64)
          (bs := [0x49#8, 0x8b#8, 0x10#8]) (dst := .rdx) (base := .r8) (rb := rbD)
          (q := dqAct) (v := saHandler) (hext _) (by decide) (by decide) rfl
        have hr8' : rbD.readReg64 .r8 + 0#64 = actPtr := by rw [(hregD .r8).trans ((hregB .r8).trans hr8_8b), BitVec.add_zero]
        simpa [rbE, hr8', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
    let rbF := rbE.writeReg64 .rax (saFlags.zeroExtend 64)
    refine step_bind hcb1 (by
        have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 0xb1#64) (disp := 0x88#64)
          (bs := [0x41#8, 0x8b#8, 0x80#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (base := .r8)
          (rb := rbE) (q := dqAct) (v := saFlags) (hext _) (by decide) (by decide) rfl
        have hr8' : rbE.readReg64 .r8 = actPtr := (hregD .r8).trans ((hregB .r8).trans hr8_8b)
        simpa [rbF, hr8', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
    -- Repack `MuslSigactionGlobals pl` with `hs'`, `unmask'`, `eintr := 1#32`
    have hPackGlob := pack_muslSigactionGlobals pl hs' unmask' 1#32 ⟨hun', Or.inr rfl⟩
    refine X86.Reaches.mono_pre (by
        refine X86.Entails.trans (by
            rw [hspAct, hsp4]; sep_perm : _ ⊢
            (((X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs' ∗
              X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask' ∗
              X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full 1#32) ∗
              (X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rbF ∗
               X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
               X86.ptsToUninit (rsp - 0x60#64) 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
               X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗ X86.sigMaskOwn 0#64 ∗
               X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
               X86.ptsTo actPtr dqAct actBs ∗ P)) ∗ _))
          (X86.Entails.trans (X86.sepConj_elim_left _ _)
            (X86.Entails.trans (X86.sepConj_mono_left _ hPackGlob) (by sep_perm))))
      (libc_sigaction_set_fromB8 (rbb8 := rbF) hreal hpl halign hcap hcapRsp hactLim hvalid rfl rfl
        ((hregD .r8).trans ((hregB .r8).trans hr8_8b))
        ((hregD .rbp).trans ((hregB .rbp).trans hbp_8b))
        ((hregD .r12).trans ((hregB .r12).trans hr12_8b))
        ((hregD .rsp).trans hspC) hdfD
        ((hregD .r13).trans ((hregB .r13).trans hr13_8b))
        ((hregD .r14).trans ((hregB .r14).trans hr14_8b))
        ((hregD .r15).trans ((hregB .r15).trans hr15_8b)) hcont)
  · -- SA_RESTART set: je 9e not taken; 99: mov (%r8), %rdx; 9c: jmp b8
    have hje97 : evalCond .e rbB.rflags = false := by
      have hzf : rbB.rflags.zf = false := by
        rw [← hagB.2.2.1.2.2.2.1 (by decide)]
        have hne : ((((rbA.readReg64 .rax).truncate 32).zeroExtend 64 &&& (0x10000000#64 &&& opSizeMask .D32)) &&&
            opSizeMask .D32) ≠ 0#64 := by
          change (((saFlags.zeroExtend 64).truncate 32).zeroExtend 64 &&& (0x10000000#64 &&& opSizeMask .D32)) &&&
            opSizeMask .D32 ≠ 0#64
          rw [truncate32_zeroExtend64, and_restart_mask32]; intro h0; apply hres
          have := congrArg (BitVec.truncate 32) h0
          simpa [truncate32_zeroExtend64] using this
        change (computeLogicFlags .D32 _ _).1.zf = false
        exact computeLogicFlags_zf_d32_masked_of_ne hne _
      simp [evalCond, hzf]
    refine step_bind hc97 (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x97#64) (disp := 5#64)
          (bs := [0x74#8, 0x05#8]) (cc := .e) (rb := rbB) (hext _) (by decide) (by decide) rfl
        dsimp only [List.length_cons, List.length_nil] at h
        simp only [hje97, Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat_sa] at h; exact h)
      (by sep_perm) ?_
    let rbC := rbB.writeReg64 .rdx saHandler
    refine step_bind hc99 (by
        have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x99#64) (disp := 0#64)
          (bs := [0x49#8, 0x8b#8, 0x10#8]) (dst := .rdx) (base := .r8) (rb := rbB)
          (q := dqAct) (v := saHandler) (hext _) (by decide) (by decide) rfl
        have hr8' : rbB.readReg64 .r8 + 0#64 = actPtr := by rw [(hregB .r8).trans hr8_8b, BitVec.add_zero]
        simpa [rbC, hr8', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
    refine step_bind hc9c (by
        have h := step_jmp_rel (cfg := cfg) (pc := base + 0x9c#64) (disp := 0x1a#64)
          (bs := [0xeb#8, 0x1a#8]) (rb := rbC) (hext _) (by decide) (by decide) rfl
        have ha : base + 0x9c#64 + BitVec.ofNat 64 2 + 0x1a#64 = base + 0xb8#64 := bv64_add3_eq _ _ _ _ _ (by decide)
        dsimp only [List.length_cons, List.length_nil] at h; rw [ha] at h; exact h) (by sep_perm) ?_
    have hPackGlob := pack_muslSigactionGlobals pl hs' unmask' eintr ⟨hun', heintr⟩
    refine X86.Reaches.mono_pre (by
        refine X86.Entails.trans (by
            rw [hspAct]; sep_perm : _ ⊢
            (((X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs' ∗
              X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask' ∗
              X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full eintr) ∗
              (X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rbC ∗
               X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
               X86.ptsToUninit (rsp - 0x60#64) 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
               X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗ X86.sigMaskOwn 0#64 ∗
               X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
               X86.ptsTo actPtr dqAct actBs ∗ P)) ∗ _))
          (X86.Entails.trans (X86.sepConj_elim_left _ _)
            (X86.Entails.trans (X86.sepConj_mono_left _ hPackGlob) (by sep_perm))))
      (libc_sigaction_set_fromB8 (rbb8 := rbC) hreal hpl halign hcap hcapRsp hactLim hvalid (hregB .rax) rfl
        ((hregB .r8).trans hr8_8b) ((hregB .rbp).trans hbp_8b)
        ((hregB .r12).trans hr12_8b) ((hregB .rsp).trans hsp_8b) hdfB
        ((hregB .r13).trans hr13_8b) ((hregB .r14).trans hr14_8b) ((hregB .r15).trans hr15_8b) hcont)

/-- Opaque-frame core for custom-handler unmask check (`0x4b..0x8b`): only 6 spatial atoms + `F`. -/
private theorem libc_sigaction_set_from4B_core {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb4b : X86Regs} {cap : Nat}
    {dqThr : Dfrac} {thrByte : BitVec 8} {unmask : BitVec 32}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hun : unmask = 0#32 ∨ unmask = 1#32)
    (hdi_4b : rb4b.readReg64 .rdi = 1#64)
    (hsp_4b : rb4b.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf_4b : rb4b.rflags.df = false)
    (hcont : ∀ (rb8b : X86Regs) (unmask' : BitVec 32),
      let rsp1 := rb.readReg64 .rsp - 0x58#64
      (unmask' = 0#32 ∨ unmask' = 1#32) →
      rb8b.readReg64 .r8 = rb4b.readReg64 .r8 →
      rb8b.readReg64 .rbp = rb4b.readReg64 .rbp →
      rb8b.readReg64 .r12 = rb4b.readReg64 .r12 →
      rb8b.readReg64 .rsp = rsp1 →
      rb8b.rflags.df = false →
      rb8b.readReg64 .r13 = rb4b.readReg64 .r13 →
      rb8b.readReg64 .r14 = rb4b.readReg64 .r14 →
      rb8b.readReg64 .r15 = rb4b.readReg64 .r15 →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x8b#64)
        (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
          X86.regsOwn rb8b ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.sigMaskOwn 0#64 ∗
          X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask' ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ F) post) :
    let rsp1 := rb.readReg64 .rsp - 0x58#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x4b#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
        X86.regsOwn rb4b ∗
        X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
        X86.sigMaskOwn 0#64 ∗
        X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ F) post := by
  intro rsp1
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hlen : slice.length = 357 := by
    rw [(codeAtomRealizesSlice_bounds hreal).1, libc_sigaction_len]
  have hch5a := codeAt_libc_chunk hreal libc_sigaction_chunk_5a (by decide)
  have hc52 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x52#64) [0x75#8, 0x37#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x52) (len := 2) (by decide +kernel) (by rw [libc_sigaction_len]; decide) (by decide +kernel)
  have hc5a := codeAt_from_chunk hch5a (relOff := 0) (len := 2) (sub := [0x85#8, 0xc0#8]) (off64 := 0x5a#64) (by decide) (by decide) rfl rfl
  have hc5c := codeAt_from_chunk hch5a (relOff := 2) (len := 2) (sub := [0x75#8, 0x2d#8]) (off64 := 0x5c#64) (by decide) (by decide) rfl rfl
  have hc5e := codeAt_from_chunk hch5a (relOff := 4) (len := 5) (sub := [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x20#8]) (off64 := 0x5e#64) (by decide) (by decide) rfl rfl
  have hc63 := codeAt_from_chunk hch5a (relOff := 9) (len := 6) (sub := [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x63#64) (by decide) (by decide) rfl rfl
  have hc69 := codeAt_from_chunk hch5a (relOff := 15) (len := 2) (sub := [0x31#8, 0xd2#8]) (off64 := 0x69#64) (by decide) (by decide) rfl rfl
  have hc6b := codeAt_from_chunk hch5a (relOff := 17) (len := 10) (sub := [0x48#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x6b#64) (by decide) (by decide) rfl rfl
  have hc75 := codeAt_from_chunk hch5a (relOff := 27) (len := 5) (sub := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x20#8]) (off64 := 0x75#64) (by decide) (by decide) rfl rfl
  have hc7a := codeAt_from_chunk hch5a (relOff := 32) (len := 5) (sub := [0xb8#8, 0x0e#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x7a#64) (by decide) (by decide) rfl rfl
  have hc7f := codeAt_from_chunk hch5a (relOff := 37) (len := 2) (sub := X86.Reaches.syscallBytes) (off64 := 0x7f#64) (by decide) (by decide) rfl rfl
  have hTgtThr : (base + 0x52#64) + (X86.Obj.word32OfBytesLE slice 0x4d).signExtend 64 =
      pl.symAddr "__libc" + 1#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x4d, kind := .pc32, target := .sym "__libc" false, addend := (-4) })
      (by rw [libc_sigaction_relocs_eq]; decide) (Or.inl rfl) (libc_sigaction_notTls _) hpl.hLibcDef 0x52
    dsimp only at h; exact h
  have hTgtUn1 : (base + 0x5a#64) + (X86.Obj.word32OfBytesLE slice 0x56).signExtend 64 =
      pl.atomAddr unmask_doneAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x56, kind := .pc32, target := .atom unmask_doneAtomId 0, addend := (-4) })
      (by rw [libc_sigaction_relocs_eq]; decide) (Or.inl rfl) (libc_sigaction_notTls _) rfl 0x5a
    dsimp only at h; refine h.trans ?_; change (pl.atomAddr unmask_doneAtomId + 0#64) + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  have hTgtUn2 : (base + 0x8b#64) + (X86.Obj.word32OfBytesLE slice 0x83).signExtend 64 =
      pl.atomAddr unmask_doneAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x83, kind := .pc32, target := .atom unmask_doneAtomId 0, addend := (-8) })
      (by rw [libc_sigaction_relocs_eq]; decide) (Or.inl rfl) (libc_sigaction_notTls _) rfl 0x8b
    dsimp only at h; refine h.trans ?_; change (pl.atomAddr unmask_doneAtomId + 0#64) + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  obtain ⟨th0, th1, th2, th3, hThBs, hThW⟩ := slice_word32_take4 (slice := slice) (off := 0x4d) (by omega)
  obtain ⟨u0, u1, u2, u3, hUBs, hUW⟩ := slice_word32_take4 (slice := slice) (off := 0x56) (by omega)
  obtain ⟨v0, v1, v2, v3, hVBs, hVW⟩ := slice_word32_take4 (slice := slice) (off := 0x83) (by omega)
  have hc4b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x4b#64) [0x80#8, 0x3d#8, th0, th1, th2, th3, 0x00#8] := by
    have h := codeAt_atom_subslice hreal (off := 0x4b) (len := 7) (by rw [libc_sigaction_len]; decide)
    have hop : (slice.drop 0x4b).take 2 = [0x80#8, 0x3d#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x4b) (len := 2) (by decide +kernel)]; decide +kernel
    have htl : (slice.drop 0x51).take 1 = [0x00#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x51) (len := 1) (by decide +kernel)]; decide +kernel
    rw [list_take_split slice 0x4b 6 1, show 0x4b + 6 = 0x51 from rfl, list_take_split slice 0x4b 2 4, show 0x4b + 2 = 0x4d from rfl, hop, hThBs, htl] at h
    change X86.codeAt base slice ⊢ X86.codeAt (base + 0x4b#64) _ at h; simpa [List.append_assoc] using h
  have hc54 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x54#64) [0x8b#8, 0x05#8, u0, u1, u2, u3] := by
    have h := codeAt_atom_subslice hreal (off := 0x54) (len := 6) (by rw [libc_sigaction_len]; decide)
    have hop : (slice.drop 0x54).take 2 = [0x8b#8, 0x05#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x54) (len := 2) (by decide +kernel)]; decide +kernel
    rw [list_take_split slice 0x54 2 4, hop, hUBs] at h; exact h
  have hc81 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x81#64) [0xc7#8, 0x05#8, v0, v1, v2, v3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] := by
    have h := codeAt_atom_subslice hreal (off := 0x81) (len := 10) (by rw [libc_sigaction_len]; decide)
    have hop : (slice.drop 0x81).take 2 = [0xc7#8, 0x05#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x81) (len := 2) (by decide +kernel)]; decide +kernel
    have htl : (slice.drop 0x87).take 4 = [0x01#8, 0x00#8, 0x00#8, 0x00#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x87) (len := 4) (by decide +kernel)]; decide +kernel
    rw [list_take_split slice 0x81 6 4, show 0x81 + 6 = 0x87 from rfl, list_take_split slice 0x81 2 4, show 0x81 + 2 = 0x83 from rfl, hop, hVBs, htl] at h
    change X86.codeAt base slice ⊢ X86.codeAt (base + 0x81#64) _ at h; simpa [List.append_assoc] using h
  let rf4b := (computeSub .B8 (thrByte.zeroExtend 64) (0#64 &&& opSizeMask .B8) false false).2
  let rb14 := rb4b.setRFlags rf4b
  refine step_bind hc4b (by
      have h := step_cmp_rip_mem8_imm (cfg := cfg) (pc := base + 0x4b#64)
        (disp := (X86.Obj.word32OfBytesLE [th0, th1, th2, th3] 0).signExtend 64) (imm := 0#64)
        (bs := [0x80#8, 0x3d#8, th0, th1, th2, th3, 0x00#8]) (rb := rb4b) (q := dqThr) (b := thrByte)
        (hext _) (by simp) (by simp) (decode_cmp_rip_mem8_imm0 th0 th1 th2 th3)
      dsimp only [List.length_cons, List.length_nil] at h
      have hpc : base + 0x4b#64 + BitVec.ofNat 64 7 = base + 0x52#64 := bv64_add2_sa _ _ _ _ rfl
      rw [hThW, hpc, hTgtThr, hdf_4b] at h; exact h) (by sep_perm) ?_
  by_cases hthr0 : thrByte = 0#8
  · have hjne52 : evalCond .ne rb14.rflags = false := evalCond_ne_sub8_zero_eq0 hthr0
    refine step_bind hc52 (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x52#64) (disp := 0x37#64)
          (bs := [0x75#8, 0x37#8]) (cc := .ne) (rb := rb14) (hext _) (by decide) (by decide) rfl
        dsimp only [List.length_cons, List.length_nil] at h
        simp only [hjne52, Bool.false_eq_true, ↓reduceIte] at h
        have hpc : base + 0x52#64 + BitVec.ofNat 64 2 = base + 0x54#64 := bv64_add2_sa _ _ _ _ rfl
        rw [hpc] at h; exact h)
      (by sep_perm) ?_
    let rb15 := rb14.writeReg64 .rax (unmask.zeroExtend 64)
    refine step_bind hc54 (by
        have h := step_mov_reg32_rip_mem32 (cfg := cfg) (pc := base + 0x54#64)
          (disp := (X86.Obj.word32OfBytesLE [u0, u1, u2, u3] 0).signExtend 64)
          (bs := [0x8b#8, 0x05#8, u0, u1, u2, u3]) (dst := .rax) (rb := rb14) (q := .full) (v := unmask)
          (hext _) (by simp) (by simp) (decode_mov_eax_rip u0 u1 u2 u3)
        dsimp only [List.length_cons, List.length_nil] at h
        have hpc : base + 0x54#64 + BitVec.ofNat 64 6 = base + 0x5a#64 := bv64_add2_sa _ _ _ _ rfl
        rw [hUW, hpc, hTgtUn1] at h; exact h) (by sep_perm) ?_
    have hs5a := step_test_reg32_self (cfg := cfg) (pc := base + 0x5a#64)
      (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rb15) (hext _) (by decide) (by decide) rfl
    refine step_bind_exists_pure hc5a (by
        dsimp only [List.length_cons, List.length_nil] at hs5a
        rw [bv64_add2_sa _ _ _ _ rfl] at hs5a; exact hs5a) (by sep_perm)
      fun rb16 hag16 => ?_
    have hreg16 : ∀ r, rb16.readReg64 r = rb15.readReg64 r := fun r => agreeExcept_af_regs hag16 r
    have hdf16 : rb16.rflags.df = false := hag16.2.2.1.2.2.2.2.2.2.symm
    rcases hun with hun0 | hun1
    · have hjne5c : evalCond .ne rb16.rflags = false := by
        have hzf : rb16.rflags.zf = true := by
          rw [← hag16.2.2.1.2.2.2.1 (by decide)]
          have hax15 : rb15.readReg64 .rax = 0#64 := by change unmask.zeroExtend 64 = 0#64; rw [hun0]; rfl
          rw [hax15]; exact computeLogicFlags_zf_d32_zero_of_df _
        simp [evalCond, hzf]
      refine step_bind hc5c (by
          have h := step_jcc_rel (cfg := cfg) (pc := base + 0x5c#64) (disp := 0x2d#64)
            (bs := [0x75#8, 0x2d#8]) (cc := .ne) (rb := rb16) (hext _) (by decide) (by decide) rfl
          dsimp only [List.length_cons, List.length_nil] at h
          simp only [hjne5c, Bool.false_eq_true, ↓reduceIte] at h
          rw [bv64_add2_sa _ _ _ _ rfl] at h; exact h)
        (by sep_perm) ?_
      have hsp20_8 : X86.ptsToUninit (rsp1 + 0x20#64) 0x20 =
          X86.ptsToUninit (rsp1 + 0x20#64) 8 ∗ X86.ptsToUninit (rsp1 + 0x28#64) 24 := by
        have h := X86.ptsToUninit_add (addr := rsp1 + 0x20#64) (n := 8) (m := 24) (by decide)
        rw [bv64_add2_sa rsp1 0x20#64 8#64 0x28#64 rfl] at h; exact h
      rw [hsp20_8]
      let rb17 := rb16.writeReg64 .rsi (rsp1 + 0x20#64)
      refine step_bind hc5e (by
          have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x5e#64) (disp := 0x20#64)
            (bs := [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x20#8]) (dst := .rsi) (base := .rsp) (rb := rb16)
            (hext _) (by decide) (by decide) rfl
          have hsp' : rb16.readReg64 .rsp = rsp1 := (hreg16 .rsp).trans ((readReg64_writeReg64_ne_sa _ (by decide) _).trans hsp_4b)
          dsimp only [List.length_cons, List.length_nil] at h
          rw [hsp', bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
      let rb18 := rb17.writeReg64 .r10 8#64
      refine step_bind hc63 (by
          have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x63#64) (imm := 8#64)
            (bs := [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r10) (rb := rb17)
            (hext _) (by decide) (by decide) rfl
          dsimp only [List.length_cons, List.length_nil] at h
          rw [show ((8#64 : BitVec 64).truncate 32).zeroExtend 64 = 8#64 from rfl,
              bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
      have hs69 := step_xor_reg32_self (cfg := cfg) (pc := base + 0x69#64)
        (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rb18) (hext _) (by decide) (by decide) rfl
      refine step_bind_exists_pure hc69 (by
          dsimp only [List.length_cons, List.length_nil] at hs69
          rw [bv64_add2_sa _ _ _ _ rfl] at hs69; exact hs69) (by sep_perm)
        fun rb19 hag19 => ?_
      have hreg19 : ∀ r, rb19.readReg64 r = (rb18.writeReg64 .rdx 0#64).readReg64 r := fun r => agreeExcept_af_regs hag19 r
      have hdf19 : rb19.rflags.df = false := hag19.2.2.1.2.2.2.2.2.2.symm.trans hdf16
      let rb20 := rb19.writeReg64 .rax 0x300000000#64
      refine step_bind hc6b (by
          have h := step_movabs_reg64_imm_sa (cfg := cfg) (pc := base + 0x6b#64) (imm := 0x300000000#64)
            (bs := [0x48#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8])
            (dst := .rax) (rb := rb19) (hext _) (by decide) (by decide) rfl
          dsimp only [List.length_cons, List.length_nil] at h
          rw [bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
      have h19_4b : ∀ r : Reg64, r ≠ .rax → r ≠ .rsi → r ≠ .r10 → r ≠ .rdx → rb19.readReg64 r = rb4b.readReg64 r := by
        intro r h1 h2 h3 h4
        rw [hreg19 r, readReg64_writeReg64_ne_sa _ h4,
          show rb18.readReg64 r = rb17.readReg64 r from readReg64_writeReg64_ne_sa _ h3 _,
          show rb17.readReg64 r = rb16.readReg64 r from readReg64_writeReg64_ne_sa _ h2 _,
          hreg16 r, show rb15.readReg64 r = rb14.readReg64 r from readReg64_writeReg64_ne_sa _ h1 _]
        rfl
      refine step_bind hc75 (by
          have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x75#64) (disp := 0x20#64)
            (bs := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x20#8]) (base := .rsp) (src := .rax) (rb := rb20)
            (hext _) (by decide) (by decide) rfl
          have hsp' : rb20.readReg64 .rsp = rsp1 :=
            (readReg64_writeReg64_ne_sa _ (by decide) _).trans ((h19_4b .rsp (by decide) (by decide) (by decide) (by decide)).trans hsp_4b)
          have hax' : rb20.readReg64 .rax = 0x300000000#64 := readReg64_writeReg64_self_sa _ _ _
          dsimp only [List.length_cons, List.length_nil] at h
          rw [hsp', hax', bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
      let rb21 := rb20.writeReg64 .rax X86.__NR_rt_sigprocmask
      refine step_bind hc7a (by
          have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x7a#64) (imm := X86.__NR_rt_sigprocmask)
            (bs := [0xb8#8, 0x0e#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb20)
            (hext _) (by decide) (by decide) rfl
          dsimp only [List.length_cons, List.length_nil] at h
          rw [show (X86.__NR_rt_sigprocmask.truncate 32).zeroExtend 64 = X86.__NR_rt_sigprocmask from rfl,
              bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
      have hdi21 : (rb21.regs.get .rdi).truncate 32 = 1#32 := by
        change (rb21.readReg64 .rdi).truncate 32 = 1#32
        have h : rb21.readReg64 .rdi = 1#64 :=
          (readReg64_writeReg64_ne_sa _ (by decide) _).trans
            ((readReg64_writeReg64_ne_sa _ (by decide) _).trans
              ((h19_4b .rdi (by decide) (by decide) (by decide) (by decide)).trans hdi_4b))
        rw [h]; rfl
      have hsi21 : rb21.regs.get .rsi = rsp1 + 0x20#64 :=
        (readReg64_writeReg64_ne_sa _ (by decide) _).trans
          ((readReg64_writeReg64_ne_sa _ (by decide) _).trans
            ((hreg19 .rsi).trans ((readReg64_writeReg64_ne_sa _ (by decide) _).trans
              ((readReg64_writeReg64_ne_sa _ (by decide) _).trans (readReg64_writeReg64_self_sa _ _ _)))))
      have hdx21 : rb21.regs.get .rdx = 0#64 :=
        (readReg64_writeReg64_ne_sa _ (by decide) _).trans
          ((readReg64_writeReg64_ne_sa _ (by decide) _).trans
            ((hreg19 .rdx).trans (readReg64_writeReg64_self_sa _ _ _)))
      have hr10_21 : rb21.regs.get .r10 = 8#64 :=
        (readReg64_writeReg64_ne_sa _ (by decide) _).trans
          ((readReg64_writeReg64_ne_sa _ (by decide) _).trans
            ((hreg19 .r10).trans ((readReg64_writeReg64_ne_sa _ (by decide) _).trans (readReg64_writeReg64_self_sa _ _ _))))
      have hrsp20Ne : rsp1 + 0x20#64 ≠ 0#64 :=
        rsp_sub_add_ne_zero (rsp := rsp) (d := 0x58) (a := 0x20)
          (by change 0x58 ≤ (rb.readReg64 .rsp).toNat; omega) (by decide) (by decide) (by decide)
      have hs7f := X86.Reaches.step_syscall_rt_sigprocmask_unblock_nonabrt
        (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := base + 0x7f#64) (rb := rb21) (mask := 0#64) (qSet := .full)
        (setBs := AsmCore.leBytes64 0x300000000#64)
        (readReg64_writeReg64_self_sa _ _ _) hdi21 (by rw [hsi21]; exact hrsp20Ne) rfl hdx21 hr10_21 (by decide)
      rw [hsi21] at hs7f
      have hmaskZero : ((0#64 &&& ~~~AsmCore.word64OfBytesLE (AsmCore.leBytes64 0x300000000#64) 0) &&&
          ~~~AsmCore.SIG_UNBLOCKABLE_MASK) = 0#64 := by decide
      rw [hmaskZero, bv64_add2_sa _ _ _ _ rfl] at hs7f
      refine step_bind hc7f (by exact hs7f) (by dsimp only [X86.ptsToU64]; sep_perm) ?_
      rw [X86.sepConj_assoc]
      refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
      let rb22 := X86.Reaches.afterSyscallRegs rb21 rcx' r11' 0#64
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ (X86.ptsTo (rsp1 + 0x20#64) .full (AsmCore.leBytes64 0x300000000#64) ∗ _)) ?_
      refine reclaim_ptsTo_sa ?_
      rw [AtomSep.Pure.leBytes64_length 0x300000000#64]
      refine step_bind hc81 (by
          have h := step_mov_rip_mem32_imm_ptsTo (cfg := cfg) (pc := base + 0x81#64)
            (disp := (X86.Obj.word32OfBytesLE [v0, v1, v2, v3] 0).signExtend 64) (imm := 1#64)
            (bs := [0xc7#8, 0x05#8, v0, v1, v2, v3, 0x01#8, 0x00#8, 0x00#8, 0x00#8])
            (rb := rb22) (vOld := unmask) (hext _) (by simp) (by simp)
            (decode_mov_rip_mem32_imm1 v0 v1 v2 v3)
          dsimp only [List.length_cons, List.length_nil] at h
          have hpc : base + 0x81#64 + BitVec.ofNat 64 10 = base + 0x8b#64 := bv64_add2_sa _ _ _ _ rfl
          rw [hVW, hpc, hTgtUn2] at h; exact h) (by sep_perm) ?_
      have h22_4b : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → r ≠ .rsi → r ≠ .r10 → r ≠ .rdx →
          rb22.readReg64 r = rb4b.readReg64 r := by
        intro r h1 h2 h3 h4 h5 h6
        rw [readReg64_afterSyscallRegs_ne_sa _ _ _ _ r h1 h2 h3,
          show rb21.readReg64 r = rb20.readReg64 r from readReg64_writeReg64_ne_sa _ h1 _,
          show rb20.readReg64 r = rb19.readReg64 r from readReg64_writeReg64_ne_sa _ h1 _,
          h19_4b r h1 h4 h5 h6]
      refine X86.Reaches.mono_pre ?_
        (hcont rb22 1#32 (Or.inr rfl)
          (h22_4b .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (h22_4b .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (h22_4b .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          ((h22_4b .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp_4b)
          hdf19
          (h22_4b .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (h22_4b .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (h22_4b .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      rw [hsp20_8]; sep_perm
    · have hjne5c : evalCond .ne rb16.rflags = true := by
        have hzf : rb16.rflags.zf = false := by
          rw [← hag16.2.2.1.2.2.2.1 (by decide)]
          have hax15 : rb15.readReg64 .rax = 1#64 := by change unmask.zeroExtend 64 = 1#64; rw [hun1]; rfl
          rw [hax15]; exact computeLogicFlags_zf_d32_one_of_df _
        simp [evalCond, hzf]
      refine step_bind hc5c (by
          have h := step_jcc_rel (cfg := cfg) (pc := base + 0x5c#64) (disp := 0x2d#64)
            (bs := [0x75#8, 0x2d#8]) (cc := .ne) (rb := rb16) (hext _) (by decide) (by decide) rfl
          dsimp only [List.length_cons, List.length_nil] at h
          simp only [hjne5c, ↓reduceIte] at h
          have hpc : base + 0x5c#64 + BitVec.ofNat 64 2 + 0x2d#64 = base + 0x8b#64 := bv64_add3_sa _ _ _ _ _ rfl
          rw [hpc] at h; exact h)
        (by sep_perm) ?_
      have h16_4b : ∀ r : Reg64, r ≠ .rax → rb16.readReg64 r = rb4b.readReg64 r := fun r hne =>
        (hreg16 r).trans (readReg64_writeReg64_ne_sa _ hne _)
      refine X86.Reaches.mono_pre ?_
        (hcont rb16 unmask (Or.inr hun1)
          (h16_4b .r8 (by decide)) (h16_4b .rbp (by decide)) (h16_4b .r12 (by decide))
          ((h16_4b .rsp (by decide)).trans hsp_4b) hdf16
          (h16_4b .r13 (by decide)) (h16_4b .r14 (by decide)) (h16_4b .r15 (by decide)))
      sep_perm
  · have hjne52 : evalCond .ne rb14.rflags = true := evalCond_ne_sub8_zero_ne0 hthr0
    refine step_bind hc52 (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x52#64) (disp := 0x37#64)
          (bs := [0x75#8, 0x37#8]) (cc := .ne) (rb := rb14) (hext _) (by decide) (by decide) rfl
        dsimp only [List.length_cons, List.length_nil] at h
        simp only [hjne52, ↓reduceIte] at h
        have hpc : base + 0x52#64 + BitVec.ofNat 64 2 + 0x37#64 = base + 0x8b#64 := bv64_add3_sa _ _ _ _ _ rfl
        rw [hpc] at h; exact h)
      (by sep_perm) ?_
    refine X86.Reaches.mono_pre ?_ (hcont rb14 unmask hun rfl rfl rfl hsp_4b rfl rfl rfl rfl)
    sep_perm

/-- Custom-handler unmask check (`0x4b..0x8b`): checks `__libc.threaded` and `unmask_done`,
    executes one-time `rt_sigprocmask(SIG_UNBLOCK, 0x300000000, NULL, 8)` + `unmask_done := 1`
    when single-threaded and not yet unmasked, then enters `libc_sigaction_set_from8B`. -/
private theorem libc_sigaction_set_from4B {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb4b : X86Regs} {retAddr actPtr oldPtr : BitVec 64} {cap : Nat}
    {dqThr dqAct : Dfrac} {thrByte : BitVec 8} {actBs : List (BitVec 8)}
    {hs' : BitVec 64} {unmask eintr : BitVec 32}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hactLim : actPtr.toNat + 152 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs)
    (hun : unmask = 0#32 ∨ unmask = 1#32)
    (heintr : eintr = 0#32 ∨ eintr = 1#32)
    (hdi_4b : rb4b.readReg64 .rdi = 1#64)
    (hr8_4b : rb4b.readReg64 .r8 = actPtr)
    (hbp_4b : rb4b.readReg64 .rbp = oldPtr)
    (hr12_4b : rb4b.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64)
    (hsp_4b : rb4b.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf_4b : rb4b.rflags.df = false)
    (hr13_4b : rb4b.readReg64 .r13 = rb.readReg64 .r13)
    (hr14_4b : rb4b.readReg64 .r14 = rb.readReg64 .r14)
    (hr15_4b : rb4b.readReg64 .r15 = rb.readReg64 .r15)
    (hcont : ∀ (rbSys : X86Regs) (kActBs : List (BitVec 8)),
      let rsp := rb.readReg64 .rsp
      let rsp1 := rsp - 0x58#64
      rbSys.readReg64 .rax = X86.__NR_rt_sigaction →
      (rbSys.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.readReg64 .rsi = rsp1 →
      rbSys.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) →
      rbSys.readReg64 .r10 = 8#64 →
      rbSys.readReg64 .rbp = oldPtr →
      rbSys.readReg64 .rsp = rsp1 →
      rbSys.rflags.df = false →
      rbSys.readReg64 .r13 = rb.readReg64 .r13 →
      rbSys.readReg64 .r14 = rb.readReg64 .r14 →
      rbSys.readReg64 .r15 = rb.readReg64 .r15 →
      kActBs.length = 32 →
      AtomSep.ValidRtSigactionSet ((rb.readReg64 .rdi).truncate 32) kActBs →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x109#64)
        (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
          CodeAtomLoaded memcpyAtom pl ∗
          X86.regsOwn rbSys ∗
          X86.retSlot rsp retAddr ∗
          X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗
          X86.ptsTo rsp1 .full kActBs ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          X86.ptsTo actPtr dqAct actBs ∗ P)
        post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x4b#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗ CodeAtomLoaded memcpyAtom pl ∗
        X86.regsOwn rb4b ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 0x60#64) (cap - 0x60) ∗ X86.ptsToUninit (rb.readReg64 .rsp - 0x60#64) 8 ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 0x58#64) 0x20 ∗ X86.ptsToUninit ((rb.readReg64 .rsp - 0x58#64) + 0x20#64) 0x20 ∗
        X86.sigMaskOwn 0#64 ∗
        X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs' ∗
        X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask ∗
        X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full eintr ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        X86.ptsToU64 actPtr dqAct (AsmCore.word64OfBytesLE actBs 0) ∗
        X86.ptsTo (actPtr + 8#64) dqAct ((actBs.drop 8).take 8) ∗
        X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
        X86.ptsToU32 (actPtr + 0x88#64) dqAct (AsmCore.word32OfBytesLE actBs 0x88) ∗
        X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P) post := by
  let F : X86.SepProp :=
    CodeAtomLoaded memcpyAtom pl ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
    X86.stackBytes (rb.readReg64 .rsp - 0x60#64) (cap - 0x60) ∗ X86.ptsToUninit (rb.readReg64 .rsp - 0x60#64) 8 ∗
    X86.ptsToUninit (rb.readReg64 .rsp - 0x58#64) 0x20 ∗
    X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs' ∗
    X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full eintr ∗
    X86.ptsToU64 actPtr dqAct (AsmCore.word64OfBytesLE actBs 0) ∗
    X86.ptsTo (actPtr + 8#64) dqAct ((actBs.drop 8).take 8) ∗
    X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
    X86.ptsToU32 (actPtr + 0x88#64) dqAct (AsmCore.word32OfBytesLE actBs 0x88) ∗
    X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P
  refine X86.Reaches.mono_pre ?_
    (libc_sigaction_set_from4B_core (rb := rb) (rb4b := rb4b) (dqThr := dqThr) (thrByte := thrByte)
      (F := F) hreal hpl hcap hcapRsp hun hdi_4b hsp_4b hdf_4b
      fun rb8b unmask' hun' hr8 hbp hr12 hsp hdf hr13 hr14 hr15 => ?_)
  · dsimp only [F]; sep_perm
  · refine X86.Reaches.mono_pre ?_
      (libc_sigaction_set_from8B (rb8b := rb8b) (hs' := hs') hreal hpl halign hcap hcapRsp hactLim hvalid
        hun' heintr (hr8.trans hr8_4b) (hbp.trans hbp_4b) (hr12.trans hr12_4b) hsp hdf
        (hr13.trans hr13_4b) (hr14.trans hr14_4b) (hr15.trans hr15_4b) hcont)
    dsimp only [F]; sep_perm

private theorem libc_sigaction_slice_27 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x27 3 = true ∧
    (libc_sigactionAtom.bytes.drop 0x27).take 3 = [0x8d#8, 0x4f#8, 0xff#8] := by decide +kernel
private theorem libc_sigaction_slice_2a :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x2a 5 = true ∧
    (libc_sigactionAtom.bytes.drop 0x2a).take 5 = [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] := by decide +kernel
private theorem libc_sigaction_slice_2f_op :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x2f 3 = true ∧
    (libc_sigactionAtom.bytes.drop 0x2f).take 3 = [0x48#8, 0x8d#8, 0x05#8] := by decide +kernel
private theorem libc_sigaction_slice_36 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x36 3 = true ∧
    (libc_sigactionAtom.bytes.drop 0x36).take 3 = [0x48#8, 0x89#8, 0xfa#8] := by decide +kernel
private theorem libc_sigaction_slice_39 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x39 3 = true ∧
    (libc_sigactionAtom.bytes.drop 0x39).take 3 = [0x48#8, 0xd3#8, 0xe2#8] := by decide +kernel
private theorem libc_sigaction_slice_3c :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x3c 3 = true ∧
    (libc_sigactionAtom.bytes.drop 0x3c).take 3 = [0x48#8, 0x63#8, 0xc9#8] := by decide +kernel
private theorem libc_sigaction_slice_3f :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x3f 4 = true ∧
    (libc_sigactionAtom.bytes.drop 0x3f).take 4 = [0x48#8, 0xc1#8, 0xe9#8, 0x06#8] := by decide +kernel
private theorem libc_sigaction_slice_43 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x43 4 = true ∧
    (libc_sigactionAtom.bytes.drop 0x43).take 4 = [0x48#8, 0x8d#8, 0x04#8, 0xc8#8] := by decide +kernel
private theorem libc_sigaction_slice_47 :
    sliceHasNoReloc libc_sigactionAtom.relocs 0x47 4 = true ∧
    (libc_sigactionAtom.bytes.drop 0x47).take 4 = [0xf0#8, 0x48#8, 0x09#8, 0x10#8] := by decide +kernel

private theorem decode_lea32_rcx_rdi_m1 :
    X86.decode [0x8d#8, 0x4f#8, 0xff#8] = some (.lea .D32 .rcx (baseDispAddr .rdi 0xffffffffffffffff#64), 3) := rfl
private theorem decode_mov_edi_1 :
    X86.decode [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] = some (.mov .D32 (.reg .rdi) (.imm 1#64), 5) := rfl
private theorem decode_mov_rdx_rdi :
    X86.decode [0x48#8, 0x89#8, 0xfa#8] = some (.mov .Q64 (.reg .rdx) (.reg .rdi), 3) := rfl
private theorem decode_shl_rdx_cl :
    X86.decode [0x48#8, 0xd3#8, 0xe2#8] = some (.shift .shl .Q64 (.reg .rdx) .cl, 3) := rfl
private theorem decode_movsxd_rcx_ecx :
    X86.decode [0x48#8, 0x63#8, 0xc9#8] = some (.movsxd .Q64 .rcx (.reg .rcx), 3) := rfl
private theorem decode_shr_rcx_6 :
    X86.decode [0x48#8, 0xc1#8, 0xe9#8, 0x06#8] = some (.shift .shr .Q64 (.reg .rcx) (.imm 6#8), 4) := rfl
private theorem decode_lea_sib8_rax_rcx :
    X86.decode [0x48#8, 0x8d#8, 0x04#8, 0xc8#8] =
      some (.lea .Q64 .rax { base := some .rax, index := some (.rcx, .s8), disp := 0#64 }, 4) := rfl
private theorem decode_lock_or_q64_rax_rdx :
    X86.decode [0xf0#8, 0x48#8, 0x09#8, 0x10#8] =
      some (.lockAlu .or .Q64 (baseDispAddr .rax 0#64) (.reg .rdx), 4) := rfl

/-- Second half of custom-handler `handler_set` update (`0x3c..0x4b`): sign-extends `ecx`,
    shifts right by 6 (`0`), computes `handler_set` address, executes `lock or %rdx, (%rax)`,
    and enters `libc_sigaction_set_from4B`. -/
private theorem libc_sigaction_set_from3C {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb3c : X86Regs} {retAddr actPtr oldPtr : BitVec 64} {cap : Nat}
    {dqThr dqAct : Dfrac} {thrByte : BitVec 8} {actBs : List (BitVec 8)}
    {hs shVal : BitVec 64} {unmask eintr : BitVec 32}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hactLim : actPtr.toNat + 152 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs)
    (hun : unmask = 0#32 ∨ unmask = 1#32)
    (heintr : eintr = 0#32 ∨ eintr = 1#32)
    (hax_3c : rb3c.readReg64 .rax = pl.atomAddr handler_setAtomId)
    (hcx_3c : rb3c.readReg64 .rcx = (((rb.readReg64 .rdi).truncate 32 - 1#32).zeroExtend 64))
    (hdx_3c : rb3c.readReg64 .rdx = shVal)
    (hdi_3c : rb3c.readReg64 .rdi = 1#64)
    (hr8_3c : rb3c.readReg64 .r8 = actPtr)
    (hbp_3c : rb3c.readReg64 .rbp = oldPtr)
    (hr12_3c : rb3c.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64)
    (hsp_3c : rb3c.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf_3c : rb3c.rflags.df = false)
    (hr13_3c : rb3c.readReg64 .r13 = rb.readReg64 .r13)
    (hr14_3c : rb3c.readReg64 .r14 = rb.readReg64 .r14)
    (hr15_3c : rb3c.readReg64 .r15 = rb.readReg64 .r15)
    (hcont : ∀ (rbSys : X86Regs) (kActBs : List (BitVec 8)),
      let rsp := rb.readReg64 .rsp
      let rsp1 := rsp - 0x58#64
      rbSys.readReg64 .rax = X86.__NR_rt_sigaction →
      (rbSys.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.readReg64 .rsi = rsp1 →
      rbSys.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) →
      rbSys.readReg64 .r10 = 8#64 →
      rbSys.readReg64 .rbp = oldPtr →
      rbSys.readReg64 .rsp = rsp1 →
      rbSys.rflags.df = false →
      rbSys.readReg64 .r13 = rb.readReg64 .r13 →
      rbSys.readReg64 .r14 = rb.readReg64 .r14 →
      rbSys.readReg64 .r15 = rb.readReg64 .r15 →
      kActBs.length = 32 →
      AtomSep.ValidRtSigactionSet ((rb.readReg64 .rdi).truncate 32) kActBs →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x109#64)
        (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
          CodeAtomLoaded memcpyAtom pl ∗
          X86.regsOwn rbSys ∗
          X86.retSlot rsp retAddr ∗
          X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗
          X86.ptsTo rsp1 .full kActBs ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          X86.ptsTo actPtr dqAct actBs ∗ P)
        post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x3c#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗ CodeAtomLoaded memcpyAtom pl ∗
        X86.regsOwn rb3c ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 0x60#64) (cap - 0x60) ∗ X86.ptsToUninit (rb.readReg64 .rsp - 0x60#64) 8 ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 0x58#64) 0x20 ∗ X86.ptsToUninit ((rb.readReg64 .rsp - 0x58#64) + 0x20#64) 0x20 ∗
        X86.sigMaskOwn 0#64 ∗
        X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs ∗
        X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask ∗
        X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full eintr ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        X86.ptsToU64 actPtr dqAct (AsmCore.word64OfBytesLE actBs 0) ∗
        X86.ptsTo (actPtr + 8#64) dqAct ((actBs.drop 8).take 8) ∗
        X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
        X86.ptsToU32 (actPtr + 0x88#64) dqAct (AsmCore.word32OfBytesLE actBs 0x88) ∗
        X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P) post := by
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  let saHandler := AsmCore.word64OfBytesLE actBs 0
  let saFlags := AsmCore.word32OfBytesLE actBs 0x88
  let saMaskBs := (actBs.drop 8).take 8
  let sig32 := (rb.readReg64 .rdi).truncate 32
  let rcxVal := (sig32 - 1#32).zeroExtend 64
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hno : ∀ off len sub, off + len ≤ 357 → sliceHasNoReloc libc_sigactionAtom.relocs off len = true →
      (libc_sigactionAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub =>
      codeAt_atom_noReloc_eq hreal hdisj (by rw [libc_sigaction_len]; exact hle) hsub
  have hc3c := hno 0x3c 3 _ (by decide) libc_sigaction_slice_3c.1 libc_sigaction_slice_3c.2
  have hc3f := hno 0x3f 4 _ (by decide) libc_sigaction_slice_3f.1 libc_sigaction_slice_3f.2
  have hc43 := hno 0x43 4 _ (by decide) libc_sigaction_slice_43.1 libc_sigaction_slice_43.2
  have hc47 := hno 0x47 4 _ (by decide) libc_sigaction_slice_47.1 libc_sigaction_slice_47.2
  -- 3c: movslq %ecx, %rcx; 3f: shr $6, %rcx -> 0 because `0 ≤ sig - 1 ≤ 63`!
  let rb10 := rb3c.writeReg64 .rcx ((sig32 - 1#32).signExtend 64)
  refine step_bind hc3c (by
      have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0x3c#64)
        (bs := [0x48#8, 0x63#8, 0xc9#8]) (dst := .rcx) (src := .rcx) (rb := rb3c)
        (hext _) (by decide) (by decide) decode_movsxd_rcx_ecx
      have hcx_tr : (rb3c.readReg64 .rcx).truncate 32 = sig32 - 1#32 := by
        rw [hcx_3c]; exact truncate32_zeroExtend64 _
      dsimp only [List.length_cons, List.length_nil] at h
      have hpc : base + 0x3c#64 + BitVec.ofNat 64 3 = base + 0x3f#64 := bv64_add2_eq _ _ _ _ (by decide)
      rw [hcx_tr, hpc] at h; exact h) (by sep_perm) ?_
  have hshrZero : ((sig32 - 1#32).signExtend 64) >>> 6 = 0#64 :=
    shr6_signExtend_sub1_eq_zero hvalid.2.1.1 hvalid.2.1.2.1
  have hs3f := step_shr_reg64_imm (cfg := cfg) (pc := base + 0x3f#64) (cnt := 6#8)
    (bs := [0x48#8, 0xc1#8, 0xe9#8, 0x06#8]) (r := .rcx) (rb := rb10)
    (hext _) (by decide) (by decide) (by decide) (by decide) decode_shr_rcx_6
  have hcx10 : rb10.readReg64 .rcx >>> 6 = 0#64 := hshrZero
  refine step_bind_exists_pure hc3f (by
      dsimp only [List.length_cons, List.length_nil] at hs3f
      have hpc : base + 0x3f#64 + BitVec.ofNat 64 4 = base + 0x43#64 := bv64_add2_eq _ _ _ _ (by decide)
      have hcnt : (6#8 : BitVec 8).toNat = 6 := rfl
      rw [hcnt, hcx10, hpc] at hs3f; exact hs3f) (by sep_perm)
    fun rb11 hag11 => ?_
  have hreg11 : ∀ r, rb11.readReg64 r = (rb10.writeReg64 .rcx 0#64).readReg64 r :=
    fun r => hag11.1 r
  have hdf11 : rb11.rflags.df = false := hag11.2.trans hdf_3c
  -- 43: lea (%rax, %rcx, 8), %rax -> pl.atomAddr handler_setAtomId
  let rb12 := rb11.writeReg64 .rax (pl.atomAddr handler_setAtomId)
  refine step_bind hc43 (by
      have h := step_lea_sib8 (cfg := cfg) (pc := base + 0x43#64) (disp := 0#64)
        (bs := [0x48#8, 0x8d#8, 0x04#8, 0xc8#8]) (dst := .rax) (base := .rax) (idx := .rcx) (rb := rb11)
        (hext _) (by decide) (by decide) decode_lea_sib8_rax_rcx
      have hax' : rb11.readReg64 .rax = pl.atomAddr handler_setAtomId := by
        rw [hreg11 .rax, readReg64_writeReg64_ne_sa _ (by decide) _]
        rw [show rb10.readReg64 .rax = rb3c.readReg64 .rax from readReg64_writeReg64_ne_sa _ (by decide) _]
        exact hax_3c
      have hcx' : rb11.readReg64 .rcx = 0#64 := hreg11 .rcx
      have haddr : pl.atomAddr handler_setAtomId + (0#64 <<< 3) + 0#64 = pl.atomAddr handler_setAtomId :=
        bv64_add_zero_shl3 _
      rw [hax', hcx', haddr] at h; simpa [rb12, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  -- 47: lock or %rdx, (%rax)
  let hs' := hs ||| shVal
  have hs47 := step_lock_or_mem64_reg64 (cfg := cfg) (pc := base + 0x47#64) (vOld := hs)
    (bs := [0xf0#8, 0x48#8, 0x09#8, 0x10#8]) (base := .rax) (src := .rdx) (rb := rb12)
    (hext _) (by decide) (by decide) decode_lock_or_q64_rax_rdx
  have hax12 : rb12.readReg64 .rax = pl.atomAddr handler_setAtomId := rfl
  have hdx12 : rb12.readReg64 .rdx = shVal := by
    rw [show rb12.readReg64 .rdx = rb11.readReg64 .rdx from readReg64_writeReg64_ne_sa _ (by decide) _]
    rw [hreg11 .rdx, readReg64_writeReg64_ne_sa _ (by decide) _]
    rw [show rb10.readReg64 .rdx = rb3c.readReg64 .rdx from readReg64_writeReg64_ne_sa _ (by decide) _]
    exact hdx_3c
  dsimp only at hs47; rw [hax12, hdx12] at hs47
  refine step_bind hc47 (by simpa [hs', bv64_add_ofNat_sa] using hs47) (by sep_perm) ?_
  rw [X86.sepConj_comm (X86.codeAt base slice), X86.sepConj_assoc, X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb13 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
      (⌜X86Regs.agreeExcept 0#16 { af := true }
          (rb12.setRFlags (computeLogicFlags .Q64 hs' rb12.rflags.df).1) rb13⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hag13 => ?_
  have hreg13 : ∀ r, rb13.readReg64 r = rb12.readReg64 r := fun r => agreeExcept_af_regs hag13 r
  have hdf13 : rb13.rflags.df = false := hag13.2.2.1.2.2.2.2.2.2.symm.trans hdf11
  have hreg13_3c : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → rb13.readReg64 r = rb3c.readReg64 r := by
    intro r hax hcx
    rw [hreg13 r, show rb12.readReg64 r = rb11.readReg64 r from readReg64_writeReg64_ne_sa _ hax _,
      hreg11 r, readReg64_writeReg64_ne_sa _ hcx _,
      show rb10.readReg64 r = rb3c.readReg64 r from readReg64_writeReg64_ne_sa _ hcx _]
  exact X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rb13 ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗ X86.sigMaskOwn 0#64 ∗
          X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs' ∗
          X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask ∗
          X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full eintr ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          X86.ptsToU64 actPtr dqAct saHandler ∗
          X86.ptsTo (actPtr + 8#64) dqAct saMaskBs ∗
          X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
          X86.ptsToU32 (actPtr + 0x88#64) dqAct saFlags ∗
          X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P) ∗ _))
        (X86.sepConj_elim_left _ _))
    (libc_sigaction_set_from4B (rb4b := rb13) hreal hpl halign hcap hcapRsp hactLim hvalid
      hun heintr
      ((hreg13_3c .rdi (by decide) (by decide)).trans hdi_3c)
      ((hreg13_3c .r8 (by decide) (by decide)).trans hr8_3c)
      ((hreg13_3c .rbp (by decide) (by decide)).trans hbp_3c)
      ((hreg13_3c .r12 (by decide) (by decide)).trans hr12_3c)
      ((hreg13_3c .rsp (by decide) (by decide)).trans hsp_3c)
      hdf13
      ((hreg13_3c .r13 (by decide) (by decide)).trans hr13_3c)
      ((hreg13_3c .r14 (by decide) (by decide)).trans hr14_3c)
      ((hreg13_3c .r15 (by decide) (by decide)).trans hr15_3c) hcont)

/-- Custom-handler `handler_set` update (`0x27..0x4b`): sets bit `sig - 1` in `handler_set` via
    `lock or %rdx, (%rax)`, then enters `libc_sigaction_set_from4B`. -/
private theorem libc_sigaction_set_from27 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb27 : X86Regs} {retAddr actPtr oldPtr : BitVec 64} {cap : Nat}
    {dqThr dqAct : Dfrac} {thrByte : BitVec 8} {actBs : List (BitVec 8)}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hactLim : actPtr.toNat + 152 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs)
    (hdi_27 : rb27.readReg64 .rdi = rb.readReg64 .rdi)
    (hr8_27 : rb27.readReg64 .r8 = actPtr)
    (hbp_27 : rb27.readReg64 .rbp = oldPtr)
    (hr12_27 : rb27.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64)
    (hsp_27 : rb27.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf_27 : rb27.rflags.df = false)
    (hr13_27 : rb27.readReg64 .r13 = rb.readReg64 .r13)
    (hr14_27 : rb27.readReg64 .r14 = rb.readReg64 .r14)
    (hr15_27 : rb27.readReg64 .r15 = rb.readReg64 .r15)
    (hcont : ∀ (rbSys : X86Regs) (kActBs : List (BitVec 8)),
      let rsp := rb.readReg64 .rsp
      let rsp1 := rsp - 0x58#64
      rbSys.readReg64 .rax = X86.__NR_rt_sigaction →
      (rbSys.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.readReg64 .rsi = rsp1 →
      rbSys.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) →
      rbSys.readReg64 .r10 = 8#64 →
      rbSys.readReg64 .rbp = oldPtr →
      rbSys.readReg64 .rsp = rsp1 →
      rbSys.rflags.df = false →
      rbSys.readReg64 .r13 = rb.readReg64 .r13 →
      rbSys.readReg64 .r14 = rb.readReg64 .r14 →
      rbSys.readReg64 .r15 = rb.readReg64 .r15 →
      kActBs.length = 32 →
      AtomSep.ValidRtSigactionSet ((rb.readReg64 .rdi).truncate 32) kActBs →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x109#64)
        (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
          CodeAtomLoaded memcpyAtom pl ∗
          X86.regsOwn rbSys ∗
          X86.retSlot rsp retAddr ∗
          X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗
          X86.ptsTo rsp1 .full kActBs ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          X86.ptsTo actPtr dqAct actBs ∗ P)
        post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x27#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗ CodeAtomLoaded memcpyAtom pl ∗
        X86.regsOwn rb27 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 0x60#64) (cap - 0x60) ∗ X86.ptsToUninit (rb.readReg64 .rsp - 0x60#64) 8 ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 0x58#64) 0x20 ∗ X86.ptsToUninit ((rb.readReg64 .rsp - 0x58#64) + 0x20#64) 0x20 ∗
        X86.sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        X86.ptsToU64 actPtr dqAct (AsmCore.word64OfBytesLE actBs 0) ∗
        X86.ptsTo (actPtr + 8#64) dqAct ((actBs.drop 8).take 8) ∗
        X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
        X86.ptsToU32 (actPtr + 0x88#64) dqAct (AsmCore.word32OfBytesLE actBs 0x88) ∗
        X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P) post := by
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  let saHandler := AsmCore.word64OfBytesLE actBs 0
  let saFlags := AsmCore.word32OfBytesLE actBs 0x88
  let saMaskBs := (actBs.drop 8).take 8
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hlen : slice.length = 357 := by
    rw [(codeAtomRealizesSlice_bounds hreal).1, libc_sigaction_len]
  have hno : ∀ off len sub, off + len ≤ 357 → sliceHasNoReloc libc_sigactionAtom.relocs off len = true →
      (libc_sigactionAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub =>
      codeAt_atom_noReloc_eq hreal hdisj (by rw [libc_sigaction_len]; exact hle) hsub
  have hc27 := hno 0x27 3 _ (by decide) libc_sigaction_slice_27.1 libc_sigaction_slice_27.2
  have hc2a := hno 0x2a 5 _ (by decide) libc_sigaction_slice_2a.1 libc_sigaction_slice_2a.2
  have hc36 := hno 0x36 3 _ (by decide) libc_sigaction_slice_36.1 libc_sigaction_slice_36.2
  have hc39 := hno 0x39 3 _ (by decide) libc_sigaction_slice_39.1 libc_sigaction_slice_39.2
  have hTgtHs : (base + 0x36#64) + (X86.Obj.word32OfBytesLE slice 0x32).signExtend 64 =
      pl.atomAddr handler_setAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x32, kind := .pc32, target := .atom handler_setAtomId 0, addend := (-4) })
      (by rw [libc_sigaction_relocs_eq]; decide) (Or.inl rfl) (libc_sigaction_notTls _) rfl 0x36
    dsimp only at h; refine h.trans ?_; change (pl.atomAddr handler_setAtomId + 0#64) + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  obtain ⟨hs0, hs1, hs2, hs3, hHsBs, hHsW⟩ := slice_word32_take4 (slice := slice) (off := 0x32) (by omega)
  have hc2f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2f#64) [0x48#8, 0x8d#8, 0x05#8, hs0, hs1, hs2, hs3] := by
    have h := codeAt_atom_subslice hreal (off := 0x2f) (len := 7) (by rw [libc_sigaction_len]; decide)
    have hop : (slice.drop 0x2f).take 3 = [0x48#8, 0x8d#8, 0x05#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x2f) (len := 3) libc_sigaction_slice_2f_op.1]
      exact libc_sigaction_slice_2f_op.2
    rw [list_take_split slice 0x2f 3 4, hop, hHsBs] at h; exact h
  -- Unpack `MuslSigactionGlobals pl`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (MuslSigactionGlobals pl ∗ _)) ?_
  dsimp only [MuslSigactionGlobals]
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun hs => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun unmask => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun eintr => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hGlobInv => ?_
  -- 27..39: compute `rcx = sig - 1`, `rdi = 1`, `rax = handler_set`, `rdx = 1 << cl`
  let rcxVal := (((rb.readReg64 .rdi).truncate 32 - 1#32).zeroExtend 64)
  let rb5 := rb27.writeReg64 .rcx rcxVal
  refine step_bind hc27 (by
      have h := step_lea32_baseDisp (cfg := cfg) (pc := base + 0x27#64) (disp := 0xffffffffffffffff#64)
        (bs := [0x8d#8, 0x4f#8, 0xff#8]) (dst := .rcx) (base := .rdi) (rb := rb27)
        (hext _) (by decide) (by decide) decode_lea32_rcx_rdi_m1
      have heq : ((rb27.readReg64 .rdi + 0xffffffffffffffff#64).truncate 32).zeroExtend 64 = rcxVal := by
        rw [hdi_27]; exact congrArg (BitVec.zeroExtend 64) (trunc32_add_neg1 _)
      dsimp only [List.length_cons, List.length_nil] at h
      have hpc : base + 0x27#64 + BitVec.ofNat 64 3 = base + 0x2a#64 := bv64_add2_eq _ _ _ _ (by decide)
      rw [heq, hpc] at h; exact h) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rdi 1#64
  refine step_bind hc2a (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x2a#64) (imm := 1#64)
        (bs := [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb5)
        (hext _) (by decide) (by decide) decode_mov_edi_1
      dsimp only [List.length_cons, List.length_nil] at h
      have hpc : base + 0x2a#64 + BitVec.ofNat 64 5 = base + 0x2f#64 := bv64_add2_eq _ _ _ _ (by decide)
      rw [hpc] at h; exact h) (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rax (pl.atomAddr handler_setAtomId)
  refine step_bind hc2f (by
      have h := step_lea_rip (cfg := cfg) (pc := base + 0x2f#64)
        (disp := (X86.Obj.word32OfBytesLE [hs0, hs1, hs2, hs3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x05#8, hs0, hs1, hs2, hs3]) (dst := .rax) (rb := rb6)
        (hext _) (by simp) (by simp) (decode_lea_rax_rip hs0 hs1 hs2 hs3)
      dsimp only [List.length_cons, List.length_nil] at h
      have hpc : base + 0x2f#64 + BitVec.ofNat 64 7 = base + 0x36#64 := bv64_add2_eq _ _ _ _ (by decide)
      rw [hHsW, hpc, hTgtHs] at h; exact h) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rdx 1#64
  refine step_bind hc36 (step_mov64_eq (rb := rb7) (rb' := rb8) (dst := .rdx) (src := .rdi)
    (hext _) (by decide) (by decide) decode_mov_rdx_rdi (bv64_add_ofNat_sa _ _ _) rfl rfl) (by sep_perm) ?_
  -- 39: shl %cl, %rdx
  have hs39 := step_shl_reg64_cl_any (cfg := cfg) (pc := base + 0x39#64)
    (bs := [0x48#8, 0xd3#8, 0xe2#8]) (dst := .rdx) (rb := rb8)
    (hext _) (by decide) (by decide) decode_shl_rdx_cl
  refine step_bind hc39 (by
      dsimp only [List.length_cons, List.length_nil] at hs39
      have hpc : base + 0x39#64 + BitVec.ofNat 64 3 = base + 0x3c#64 := bv64_add2_eq _ _ _ _ (by decide)
      rw [hpc] at hs39; exact hs39) (by sep_perm) ?_
  rw [X86.sepConj_comm (X86.codeAt base slice), X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun shVal => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun rb9 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜(∀ r, rb9.readReg64 r = (rb8.writeReg64 .rdx shVal).readReg64 r) ∧ rb9.rflags.df = rb8.rflags.df⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hreg9, hdf9'⟩ => ?_
  have hdf9 : rb9.rflags.df = false := hdf9'.trans hdf_27
  have hax9 : rb9.readReg64 .rax = pl.atomAddr handler_setAtomId := by
    rw [hreg9 .rax, readReg64_writeReg64_ne_sa _ (by decide) _,
      show rb8.readReg64 .rax = rb7.readReg64 .rax from readReg64_writeReg64_ne_sa _ (by decide) _]; rfl
  have hcx9 : rb9.readReg64 .rcx = rcxVal := by
    rw [hreg9 .rcx, readReg64_writeReg64_ne_sa _ (by decide) _,
      show rb8.readReg64 .rcx = rb7.readReg64 .rcx from readReg64_writeReg64_ne_sa _ (by decide) _,
      show rb7.readReg64 .rcx = rb6.readReg64 .rcx from readReg64_writeReg64_ne_sa _ (by decide) _,
      show rb6.readReg64 .rcx = rb5.readReg64 .rcx from readReg64_writeReg64_ne_sa _ (by decide) _]; rfl
  have hdi9 : rb9.readReg64 .rdi = 1#64 := by
    rw [hreg9 .rdi, readReg64_writeReg64_ne_sa _ (by decide) _,
      show rb8.readReg64 .rdi = rb7.readReg64 .rdi from readReg64_writeReg64_ne_sa _ (by decide) _,
      show rb7.readReg64 .rdi = rb6.readReg64 .rdi from readReg64_writeReg64_ne_sa _ (by decide) _]; rfl
  have hreg9_27 : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → rb9.readReg64 r = rb27.readReg64 r := by
    intro r hax hcx hdx hdi
    rw [hreg9 r, readReg64_writeReg64_ne_sa _ hdx _,
      show rb8.readReg64 r = rb7.readReg64 r from readReg64_writeReg64_ne_sa _ hdx _,
      show rb7.readReg64 r = rb6.readReg64 r from readReg64_writeReg64_ne_sa _ hax _,
      show rb6.readReg64 r = rb5.readReg64 r from readReg64_writeReg64_ne_sa _ hdi _,
      show rb5.readReg64 r = rb27.readReg64 r from readReg64_writeReg64_ne_sa _ hcx _]
  exact X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rb9 ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗ X86.sigMaskOwn 0#64 ∗
          X86.ptsToU64 (pl.atomAddr handler_setAtomId) .full hs ∗
          X86.ptsToU32 (pl.atomAddr unmask_doneAtomId) .full unmask ∗
          X86.ptsToU32 (pl.atomAddr eintr_valid_flagAtomId) .full eintr ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          X86.ptsToU64 actPtr dqAct saHandler ∗
          X86.ptsTo (actPtr + 8#64) dqAct saMaskBs ∗
          X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
          X86.ptsToU32 (actPtr + 0x88#64) dqAct saFlags ∗
          X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P) ∗ _))
        (X86.sepConj_elim_left _ _))
    (libc_sigaction_set_from3C (rb3c := rb9) hreal hpl halign hcap hcapRsp hactLim hvalid
      hGlobInv.1 hGlobInv.2 hax9 hcx9 (hreg9 .rdx) hdi9
      ((hreg9_27 .r8 (by decide) (by decide) (by decide) (by decide)).trans hr8_27)
      ((hreg9_27 .rbp (by decide) (by decide) (by decide) (by decide)).trans hbp_27)
      ((hreg9_27 .r12 (by decide) (by decide) (by decide) (by decide)).trans hr12_27)
      ((hreg9_27 .rsp (by decide) (by decide) (by decide) (by decide)).trans hsp_27)
      hdf9
      ((hreg9_27 .r13 (by decide) (by decide) (by decide) (by decide)).trans hr13_27)
      ((hreg9_27 .r14 (by decide) (by decide) (by decide) (by decide)).trans hr14_27)
      ((hreg9_27 .r15 (by decide) (by decide) (by decide) (by decide)).trans hr15_27) hcont)

/-- Shared `__libc_sigaction` non-null `act` path (`0x0e..0x109`): handles `sa_handler ≤ 1` and
    custom `sa_handler > 1` (updating `handler_set`, one-time `rt_sigprocmask` unblock,
    `__eintr_valid_flag` + `a_barrier()`), packs 32-byte `k_sigaction` at `0(%rsp)` via `memcpy`,
    and sets up `rt_sigaction` syscall arguments at `0x109`. -/
private theorem libc_sigaction_set_to_109 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb0e : X86Regs} {retAddr actPtr oldPtr : BitVec 64} {cap : Nat}
    {dqThr dqAct : Dfrac} {thrByte : BitVec 8} {actBs : List (BitVec 8)}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hcap : 144 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat)
    (hactNe : actPtr ≠ 0#64) (hactLim : actPtr.toNat + 152 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs)
    (hdi0e : rb0e.readReg64 .rdi = rb.readReg64 .rdi)
    (hsi0e : rb0e.readReg64 .rsi = actPtr)
    (hbp0e : rb0e.readReg64 .rbp = oldPtr)
    (hr120e : rb0e.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64)
    (hsp0e : rb0e.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf0e : rb0e.rflags.df = false)
    (hr130e : rb0e.readReg64 .r13 = rb.readReg64 .r13)
    (hr140e : rb0e.readReg64 .r14 = rb.readReg64 .r14)
    (hr150e : rb0e.readReg64 .r15 = rb.readReg64 .r15)
    (hcont : ∀ (rbSys : X86Regs) (kActBs : List (BitVec 8)),
      let rsp := rb.readReg64 .rsp
      let rsp1 := rsp - 0x58#64
      rbSys.readReg64 .rax = X86.__NR_rt_sigaction →
      (rbSys.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.readReg64 .rsi = rsp1 →
      rbSys.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) →
      rbSys.readReg64 .r10 = 8#64 →
      rbSys.readReg64 .rbp = oldPtr →
      rbSys.readReg64 .rsp = rsp1 →
      rbSys.rflags.df = false →
      rbSys.readReg64 .r13 = rb.readReg64 .r13 →
      rbSys.readReg64 .r14 = rb.readReg64 .r14 →
      rbSys.readReg64 .r15 = rb.readReg64 .r15 →
      kActBs.length = 32 →
      AtomSep.ValidRtSigactionSet ((rb.readReg64 .rdi).truncate 32) kActBs →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x109#64)
        (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
          CodeAtomLoaded memcpyAtom pl ∗
          X86.regsOwn rbSys ∗
          X86.retSlot rsp retAddr ∗
          X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
          X86.ptsToUninit (rsp - 0x60#64) 8 ∗
          X86.ptsTo rsp1 .full kActBs ∗
          X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗
          X86.sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          X86.ptsTo actPtr dqAct actBs ∗ P)
        post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x0e#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗
        CodeAtomLoaded memcpyAtom pl ∗
        X86.regsOwn rb0e ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 0x60#64) (cap - 0x60) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 0x60#64) 8 ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 0x58#64) 0x20 ∗
        X86.ptsToUninit ((rb.readReg64 .rsp - 0x58#64) + 0x20#64) 0x20 ∗
        X86.sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        X86.ptsTo actPtr dqAct actBs ∗ P)
      post := by
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  let saHandler := AsmCore.word64OfBytesLE actBs 0
  let saFlags := AsmCore.word32OfBytesLE actBs 0x88
  let saMaskBs := (actBs.drop 8).take 8
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hlen : slice.length = 357 := by
    rw [(codeAtomRealizesSlice_bounds hreal).1, libc_sigaction_len]
  have hactLen : actBs.length = 152 := hvalid.1
  have hch0e := codeAt_libc_chunk hreal libc_sigaction_chunk_0e (by decide)
  have hcha9 := codeAt_libc_chunk hreal libc_sigaction_chunk_a9 (by decide)
  have hc0e := codeAt_from_chunk hch0e (relOff := 0) (len := 3) (sub := [0x48#8, 0x85#8, 0xf6#8]) (off64 := 0x0e#64) (by decide) (by decide) rfl rfl
  have hc11 := codeAt_from_chunk hch0e (relOff := 3) (len := 6) (sub := [0x0f#8, 0x84#8, 0x40#8, 0x01#8, 0x00#8, 0x00#8]) (off64 := 0x11#64) (by decide) (by decide) rfl rfl
  have hc17 := codeAt_from_chunk hch0e (relOff := 9) (len := 3) (sub := [0x48#8, 0x8b#8, 0x16#8]) (off64 := 0x17#64) (by decide) (by decide) rfl rfl
  have hc1a := codeAt_from_chunk hch0e (relOff := 12) (len := 3) (sub := [0x49#8, 0x89#8, 0xf0#8]) (off64 := 0x1a#64) (by decide) (by decide) rfl rfl
  have hc1d := codeAt_from_chunk hch0e (relOff := 15) (len := 4) (sub := [0x48#8, 0x83#8, 0xfa#8, 0x01#8]) (off64 := 0x1d#64) (by decide) (by decide) rfl rfl
  have hc21 := codeAt_from_chunk hch0e (relOff := 19) (len := 6) (sub := [0x0f#8, 0x86#8, 0x8a#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x21#64) (by decide) (by decide) rfl rfl
  have hcb1 := codeAt_from_chunk hcha9 (relOff := 8) (len := 7) (sub := [0x41#8, 0x8b#8, 0x80#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0xb1#64) (by decide) (by decide) rfl rfl
  -- Start at 0x0e: test %rsi, %rsi; 11: je 157 (not taken); 17: mov (%rsi), %rdx; 1a: mov %rsi, %r8; 1d: cmp $1, %rdx; 21: jbe b1
  have hs0e := step_test_reg64_self (cfg := cfg) (pc := base + 0x0e#64)
    (bs := [0x48#8, 0x85#8, 0xf6#8]) (r := .rsi) (rb := rb0e) (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hc0e (by simpa [bv64_add_ofNat_sa] using hs0e) (by sep_perm)
    fun rb1 hag1 => ?_
  have hreg1 : ∀ r, rb1.readReg64 r = rb0e.readReg64 r := fun r => agreeExcept_af_regs hag1 r
  have hdf1 : rb1.rflags.df = false := hag1.2.2.1.2.2.2.2.2.2.symm.trans hdf0e
  have hje11 : evalCond .e rb1.rflags = false := by
    have hzf : rb1.rflags.zf = false := by
      rw [← hag1.2.2.1.2.2.2.1 (by decide), hsi0e]; dsimp only [X86Regs.setRFlags, computeLogicFlags, opSizeMask]
      rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
      exact beq_false_of_ne hactNe
    simp [evalCond, hzf]
  refine step_bind hc11 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x11#64) (disp := 0x140#64)
        (bs := [0x0f#8, 0x84#8, 0x40#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb1)
        (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      simp only [hje11, Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat_sa] at h; exact h)
    (by sep_perm) ?_
  have hspAct := split_musl_act_ptsTo actPtr dqAct actBs hactLen hactLim
  rw [hspAct]
  let rb2 := rb1.writeReg64 .rdx saHandler
  refine step_bind hc17 (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x17#64) (disp := 0#64)
        (bs := [0x48#8, 0x8b#8, 0x16#8]) (dst := .rdx) (base := .rsi)
        (rb := rb1) (q := dqAct) (v := saHandler) (hext _) (by decide) (by decide) rfl
      have hsi' : rb1.readReg64 .rsi + 0#64 = actPtr := by rw [(hreg1 .rsi).trans hsi0e, BitVec.add_zero]
      simpa [rb2, hsi', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .r8 actPtr
  refine step_bind hc1a (step_mov64_eq (rb := rb2) (rb' := rb3) (dst := .r8) (src := .rsi)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat_sa _ _ _)
    ((hreg1 .rsi).trans hsi0e) rfl) (by sep_perm) ?_
  let rf1d := (computeSub .Q64 saHandler 1#64 false false).2
  let rb4 := rb3.setRFlags rf1d
  refine step_bind hc1d (by
      have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x1d#64) (imm := 1#64)
        (bs := [0x48#8, 0x83#8, 0xfa#8, 0x01#8]) (r := .rdx) (rb := rb3)
        (hext _) (by decide) (by decide) rfl
      have hdx' : rb3.readReg64 .rdx = saHandler := rfl
      have hdf' : rb3.rflags.df = false := hdf1
      simpa [rb4, rf1d, hdx', hdf', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
  -- Branch on `saHandler ≤ 1` vs `saHandler > 1`
  by_cases hle1 : saHandler.toNat ≤ 1
  · -- Fast path: jbe 0xb1 (taken)
    have hjbe : evalCond .be rb4.rflags = true := evalCond_be_sub_one_le1 hle1
    refine step_bind hc21 (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x21#64) (disp := 0x8a#64)
          (bs := [0x0f#8, 0x86#8, 0x8a#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .be) (rb := rb4)
          (hext _) (by decide) (by decide) rfl
        have ha : base + 0x21#64 + BitVec.ofNat 64 6 + 0x8a#64 = base + 0xb1#64 := bv64_add3_eq _ _ _ _ _ (by decide)
        dsimp only [List.length_cons, List.length_nil] at h; simp only [hjbe, ↓reduceIte, ha] at h; exact h)
      (by sep_perm) ?_
    let rb5 := rb4.writeReg64 .rax (saFlags.zeroExtend 64)
    refine step_bind hcb1 (by
        have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 0xb1#64) (disp := 0x88#64)
          (bs := [0x41#8, 0x8b#8, 0x80#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (base := .r8)
          (rb := rb4) (q := dqAct) (v := saFlags) (hext _) (by decide) (by decide) rfl
        have hr8' : rb4.readReg64 .r8 = actPtr := rfl
        simpa [rb5, hr8', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by
        refine X86.Entails.trans (by
            rw [hspAct]; sep_perm : _ ⊢
            ((X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rb5 ∗
              X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
              X86.ptsToUninit (rsp - 0x60#64) 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
              X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗ X86.sigMaskOwn 0#64 ∗
              MuslSigactionGlobals pl ∗ X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              X86.ptsTo actPtr dqAct actBs ∗ P) ∗ _))
          (X86.sepConj_elim_left _ _))
      (libc_sigaction_set_fromB8 (rbb8 := rb5) hreal hpl halign hcap hcapRsp hactLim hvalid
        rfl rfl rfl ((hreg1 .rbp).trans hbp0e) ((hreg1 .r12).trans hr120e)
        ((hreg1 .rsp).trans hsp0e) rfl ((hreg1 .r13).trans hr130e)
        ((hreg1 .r14).trans hr140e) ((hreg1 .r15).trans hr150e) hcont)
  · -- Custom handler path (`saHandler > 1`): jbe 0xb1 not taken, runs `0x27..0xb8`
    have hjbe : evalCond .be rb4.rflags = false := evalCond_be_sub_one_gt1 hle1
    refine step_bind hc21 (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x21#64) (disp := 0x8a#64)
          (bs := [0x0f#8, 0x86#8, 0x8a#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .be) (rb := rb4)
          (hext _) (by decide) (by decide) rfl
        dsimp only [List.length_cons, List.length_nil] at h
        simp only [hjbe, Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat_sa] at h; exact h)
      (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rb4 ∗
            X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 0x60#64) (cap - 0x60) ∗
            X86.ptsToUninit (rsp - 0x60#64) 8 ∗ X86.ptsToUninit rsp1 0x20 ∗
            X86.ptsToUninit (rsp1 + 0x20#64) 0x20 ∗ X86.sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            X86.ptsToU64 actPtr dqAct saHandler ∗
            X86.ptsTo (actPtr + 8#64) dqAct saMaskBs ∗
            X86.ptsTo (actPtr + 16#64) dqAct ((actBs.drop 16).take 120) ∗
            X86.ptsToU32 (actPtr + 0x88#64) dqAct saFlags ∗
            X86.ptsTo (actPtr + 0x8c#64) dqAct (actBs.drop 140) ∗ P) ∗ _))
          (X86.sepConj_elim_left _ _))
      (libc_sigaction_set_from27 (rb27 := rb4) hreal hpl halign hcap hcapRsp hactLim hvalid
        ((hreg1 .rdi).trans hdi0e) rfl ((hreg1 .rbp).trans hbp0e) ((hreg1 .r12).trans hr120e)
        ((hreg1 .rsp).trans hsp0e) rfl ((hreg1 .r13).trans hr130e)
        ((hreg1 .r14).trans hr140e) ((hreg1 .r15).trans hr150e) hcont)


/-- Shared `__libc_sigaction` query (`act = 0`) path (`0x0e..0x109`). -/
private theorem libc_sigaction_query_to_109 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb0e : X86Regs} {oldPtr : BitVec 64}
    {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice libc_sigactionAtom pl slice = true)
    (hsi0e : rb0e.readReg64 .rsi = 0#64)
    (hdx0e : rb0e.readReg64 .rdx = oldPtr)
    (hbp0e : rb0e.readReg64 .rbp = oldPtr)
    (hr120e : rb0e.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64)
    (hsp0e : rb0e.readReg64 .rsp = rb.readReg64 .rsp - 0x58#64)
    (hdf0e : rb0e.rflags.df = false)
    (hr130e : rb0e.readReg64 .r13 = rb.readReg64 .r13)
    (hr140e : rb0e.readReg64 .r14 = rb.readReg64 .r14)
    (hr150e : rb0e.readReg64 .r15 = rb.readReg64 .r15)
    (hcont : ∀ (rbSys : X86Regs),
      let rsp1 := rb.readReg64 .rsp - 0x58#64
      rbSys.readReg64 .rax = X86.__NR_rt_sigaction →
      (rbSys.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.readReg64 .rsi = 0#64 →
      rbSys.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) →
      rbSys.readReg64 .r10 = 8#64 →
      rbSys.readReg64 .rbp = oldPtr →
      rbSys.readReg64 .rsp = rsp1 →
      rbSys.rflags.df = false →
      rbSys.readReg64 .r13 = rb.readReg64 .r13 →
      rbSys.readReg64 .r14 = rb.readReg64 .r14 →
      rbSys.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x109#64)
        (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗ X86.regsOwn rbSys ∗ P) post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId + 0x0e#64)
      (X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice ∗ X86.regsOwn rb0e ∗ P) post := by
  let cfg := pureMemCfg onExit oom onFault
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp1 := rb.readReg64 .rsp - 0x58#64
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hch0e := codeAt_libc_chunk hreal libc_sigaction_chunk_0e (by decide)
  have hch155 := codeAt_libc_chunk hreal libc_sigaction_chunk_155 (by decide)
  have hch128 := codeAt_libc_chunk hreal libc_sigaction_chunk_128 (by decide)
  have hchec := codeAt_libc_chunk hreal libc_sigaction_chunk_ec (by decide)
  have hc0e := codeAt_from_chunk hch0e (relOff := 0) (len := 3) (sub := [0x48#8, 0x85#8, 0xf6#8]) (off64 := 0x0e#64) (by decide) (by decide) rfl rfl
  have hc11 := codeAt_from_chunk hch0e (relOff := 3) (len := 6) (sub := [0x0f#8, 0x84#8, 0x40#8, 0x01#8, 0x00#8, 0x00#8]) (off64 := 0x11#64) (by decide) (by decide) rfl rfl
  have hc157 := codeAt_from_chunk hch155 (relOff := 2) (len := 3) (sub := [0x48#8, 0x85#8, 0xd2#8]) (off64 := 0x157#64) (by decide) (by decide) rfl rfl
  have hc15a := codeAt_from_chunk hch155 (relOff := 5) (len := 2) (sub := [0x74#8, 0xcc#8]) (off64 := 0x15a#64) (by decide) (by decide) rfl rfl
  have hc15c := codeAt_from_chunk hch155 (relOff := 7) (len := 5) (sub := [0x48#8, 0x8d#8, 0x54#8, 0x24#8, 0x20#8]) (off64 := 0x15c#64) (by decide) (by decide) rfl rfl
  have hc161 := codeAt_from_chunk hch155 (relOff := 12) (len := 2) (sub := [0x31#8, 0xf6#8]) (off64 := 0x161#64) (by decide) (by decide) rfl rfl
  have hc163 := codeAt_from_chunk hch155 (relOff := 14) (len := 2) (sub := [0xeb#8, 0x96#8]) (off64 := 0x163#64) (by decide) (by decide) rfl rfl
  have hc128 := codeAt_from_chunk hch128 (relOff := 0) (len := 2) (sub := [0x31#8, 0xd2#8]) (off64 := 0x128#64) (by decide) (by decide) rfl rfl
  have hc12a := codeAt_from_chunk hch128 (relOff := 2) (len := 2) (sub := [0x31#8, 0xf6#8]) (off64 := 0x12a#64) (by decide) (by decide) rfl rfl
  have hc12c := codeAt_from_chunk hch128 (relOff := 4) (len := 2) (sub := [0xeb#8, 0xcd#8]) (off64 := 0x12c#64) (by decide) (by decide) rfl rfl
  have hcfb := codeAt_from_chunk hchec (relOff := 15) (len := 3) (sub := [0x49#8, 0x63#8, 0xfc#8]) (off64 := 0xfb#64) (by decide) (by decide) rfl rfl
  have hcfe := codeAt_from_chunk hchec (relOff := 18) (len := 6) (sub := [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0xfe#64) (by decide) (by decide) rfl rfl
  have hc104 := codeAt_from_chunk hchec (relOff := 24) (len := 5) (sub := [0xb8#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x104#64) (by decide) (by decide) rfl rfl
  -- Shared suffix from `0xfb` to `0x109`
  have fromFB : ∀ (rbfb : X86Regs),
      rbfb.readReg64 .rsi = 0#64 →
      rbfb.readReg64 .rdx = (if oldPtr = 0#64 then 0#64 else rsp1 + 0x20#64) →
      rbfb.readReg64 .rbp = oldPtr →
      rbfb.readReg64 .r12 = ((rb.readReg64 .rdi).truncate 32).zeroExtend 64 →
      rbfb.readReg64 .rsp = rsp1 →
      rbfb.rflags.df = false →
      rbfb.readReg64 .r13 = rb.readReg64 .r13 →
      rbfb.readReg64 .r14 = rb.readReg64 .r14 →
      rbfb.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 0xfb#64) (X86.codeAt base slice ∗ X86.regsOwn rbfb ∗ P) post := by
    intro rbfb hsiF hdxF hbpF hr12F hspF hdfF hr13F hr14F hr15F
    let rbA := rbfb.writeReg64 .rdi (((rbfb.readReg64 .r12).truncate 32).signExtend 64)
    refine step_bind hcfb (by
        have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0xfb#64)
          (bs := [0x49#8, 0x63#8, 0xfc#8]) (dst := .rdi) (src := .r12) (rb := rbfb)
          (hext _) (by decide) (by decide) rfl
        simpa [rbA, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
    let rbB := rbA.writeReg64 .r10 8#64
    refine step_bind hcfe (by
        have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0xfe#64) (imm := 8#64)
          (bs := [0x41#8, 0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r10) (rb := rbA)
          (hext _) (by decide) (by decide) rfl
        simpa [rbB, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
    let rbC := rbB.writeReg64 .rax X86.__NR_rt_sigaction
    refine step_bind hc104 (by
        have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x104#64) (imm := X86.__NR_rt_sigaction)
          (bs := [0xb8#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rbB)
          (hext _) (by decide) (by decide) rfl
        simpa [rbC, bv64_add_ofNat_sa] using h) (by sep_perm) ?_
    have hdiC : (rbC.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 := by
      change (((rbfb.readReg64 .r12).truncate 32).signExtend 64).truncate 32 = _
      rw [truncate32_signExtend64, hr12F, truncate32_zeroExtend64]
    exact X86.Reaches.mono_pre (by
        refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rbC ∗ P) ∗ _))
          (X86.sepConj_elim_left _ _))
      (hcont rbC rfl hdiC hsiF hdxF rfl hbpF hspF hdfF hr13F hr14F hr15F)
  -- 0e: test %rsi, %rsi; 11: je 157 (taken)
  have hs0e := step_test_reg64_self (cfg := cfg) (pc := base + 0x0e#64)
    (bs := [0x48#8, 0x85#8, 0xf6#8]) (r := .rsi) (rb := rb0e) (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hc0e (by simpa [bv64_add_ofNat_sa] using hs0e) (by sep_perm)
    fun rb1 hag1 => ?_
  have hreg1 : ∀ r, rb1.readReg64 r = rb0e.readReg64 r := fun r => agreeExcept_af_regs hag1 r
  have hdf1 : rb1.rflags.df = false := hag1.2.2.1.2.2.2.2.2.2.symm.trans hdf0e
  have hje11 : evalCond .e rb1.rflags = true := by
    have hzf : rb1.rflags.zf = true := by
      rw [← hag1.2.2.1.2.2.2.1 (by decide), hsi0e]; rfl
    simp [evalCond, hzf]
  refine step_bind hc11 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x11#64) (disp := 0x140#64)
        (bs := [0x0f#8, 0x84#8, 0x40#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb1)
        (hext _) (by decide) (by decide) rfl
      have ha : base + 0x11#64 + BitVec.ofNat 64 6 + 0x140#64 = base + 0x157#64 := bv64_add3_sa _ _ _ _ _ rfl
      dsimp only [List.length_cons, List.length_nil] at h; simp only [hje11, ↓reduceIte, ha] at h; exact h)
    (by sep_perm) ?_
  -- 157: test %rdx, %rdx; 15a: je 128
  have hs157 := step_test_reg64_self (cfg := cfg) (pc := base + 0x157#64)
    (bs := [0x48#8, 0x85#8, 0xd2#8]) (r := .rdx) (rb := rb1) (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hc157 (by simpa [bv64_add_ofNat_sa] using hs157) (by sep_perm)
    fun rb2 hag2 => ?_
  have hreg2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => agreeExcept_af_regs hag2 r
  have hdf2 : rb2.rflags.df = false := hag2.2.2.1.2.2.2.2.2.2.symm.trans hdf1
  by_cases hold0 : oldPtr = 0#64
  · -- oldPtr = 0: je 128 (taken); 128: xor %edx, %edx; 12a: xor %esi, %esi; 12c: jmp fb
    have hje15a : evalCond .e rb2.rflags = true := by
      have hzf : rb2.rflags.zf = true := by
        rw [← hag2.2.2.1.2.2.2.1 (by decide), (hreg1 .rdx).trans hdx0e, hold0]; rfl
      simp [evalCond, hzf]
    refine step_bind hc15a (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x15a#64) (disp := 0xffffffffffffffcc#64)
          (bs := [0x74#8, 0xcc#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) rfl
        have ha : base + 0x15a#64 + BitVec.ofNat 64 2 + 0xffffffffffffffcc#64 = base + 0x128#64 := bv64_add3_sa _ _ _ _ _ rfl
        dsimp only [List.length_cons, List.length_nil] at h; simp only [hje15a, ↓reduceIte, ha] at h; exact h)
      (by sep_perm) ?_
    have hs128 := step_xor_reg32_self (cfg := cfg) (pc := base + 0x128#64)
      (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rb2) (hext _) (by decide) (by decide) rfl
    refine step_bind_exists_pure hc128 (by simpa [bv64_add_ofNat_sa] using hs128) (by sep_perm)
      fun rb3 hag3 => ?_
    have hreg3 : ∀ r, rb3.readReg64 r = (rb2.writeReg64 .rdx 0#64).readReg64 r := fun r => agreeExcept_af_regs hag3 r
    have hdf3 : rb3.rflags.df = false := hag3.2.2.1.2.2.2.2.2.2.symm.trans hdf2
    have hs12a := step_xor_reg32_self (cfg := cfg) (pc := base + 0x12a#64)
      (bs := [0x31#8, 0xf6#8]) (r := .rsi) (rb := rb3) (hext _) (by decide) (by decide) rfl
    refine step_bind_exists_pure hc12a (by simpa [bv64_add_ofNat_sa] using hs12a) (by sep_perm)
      fun rb4 hag4 => ?_
    have hreg4 : ∀ r, rb4.readReg64 r = (rb3.writeReg64 .rsi 0#64).readReg64 r := fun r => agreeExcept_af_regs hag4 r
    have hdf4 : rb4.rflags.df = false := hag4.2.2.1.2.2.2.2.2.2.symm.trans hdf3
    refine step_bind hc12c (by
        have h := step_jmp_rel (cfg := cfg) (pc := base + 0x12c#64) (disp := 0xffffffffffffffcd#64)
          (bs := [0xeb#8, 0xcd#8]) (rb := rb4) (hext _) (by decide) (by decide) rfl
        have ha : base + 0x12c#64 + BitVec.ofNat 64 2 + 0xffffffffffffffcd#64 = base + 0xfb#64 := bv64_add3_sa _ _ _ _ _ rfl
        dsimp only [List.length_cons, List.length_nil] at h; rw [ha] at h; exact h) (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by
        refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb4 ∗ P) ∗ _))
          (X86.sepConj_elim_left _ _))
      (fromFB rb4 (hreg4 .rsi) (by simp only [hold0, ↓reduceIte]; exact (hreg4 .rdx).trans (hreg3 .rdx))
        ((hreg4 .rbp).trans ((hreg3 .rbp).trans ((hreg2 .rbp).trans ((hreg1 .rbp).trans hbp0e))))
        ((hreg4 .r12).trans ((hreg3 .r12).trans ((hreg2 .r12).trans ((hreg1 .r12).trans hr120e))))
        ((hreg4 .rsp).trans ((hreg3 .rsp).trans ((hreg2 .rsp).trans ((hreg1 .rsp).trans hsp0e))))
        hdf4
        ((hreg4 .r13).trans ((hreg3 .r13).trans ((hreg2 .r13).trans ((hreg1 .r13).trans hr130e))))
        ((hreg4 .r14).trans ((hreg3 .r14).trans ((hreg2 .r14).trans ((hreg1 .r14).trans hr140e))))
        ((hreg4 .r15).trans ((hreg3 .r15).trans ((hreg2 .r15).trans ((hreg1 .r15).trans hr150e)))))
  · -- oldPtr ≠ 0: je 128 not taken; 15c: lea 0x20(%rsp), %rdx; 161: xor %esi, %esi; 163: jmp fb
    have hje15a : evalCond .e rb2.rflags = false := by
      have hzf : rb2.rflags.zf = false := by
        rw [← hag2.2.2.1.2.2.2.1 (by decide), (hreg1 .rdx).trans hdx0e]
        dsimp only [X86Regs.setRFlags, computeLogicFlags, opSizeMask]
        rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
        exact beq_false_of_ne hold0
      simp [evalCond, hzf]
    refine step_bind hc15a (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x15a#64) (disp := 0xffffffffffffffcc#64)
          (bs := [0x74#8, 0xcc#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) rfl
        dsimp only [List.length_cons, List.length_nil] at h
        simp only [hje15a, Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat_sa] at h; exact h)
      (by sep_perm) ?_
    let rb3 := rb2.writeReg64 .rdx (rsp1 + 0x20#64)
    refine step_bind hc15c (by
        have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x15c#64) (disp := 0x20#64)
          (bs := [0x48#8, 0x8d#8, 0x54#8, 0x24#8, 0x20#8]) (dst := .rdx) (base := .rsp) (rb := rb2)
          (hext _) (by decide) (by decide) rfl
        have hsp' : rb2.readReg64 .rsp = rsp1 := (hreg2 .rsp).trans ((hreg1 .rsp).trans hsp0e)
        simpa [rb3, hsp', bv64_add_ofNat_sa] using h) (by sep_perm) ?_
    have hs161 := step_xor_reg32_self (cfg := cfg) (pc := base + 0x161#64)
      (bs := [0x31#8, 0xf6#8]) (r := .rsi) (rb := rb3) (hext _) (by decide) (by decide) rfl
    refine step_bind_exists_pure hc161 (by simpa [bv64_add_ofNat_sa] using hs161) (by sep_perm)
      fun rb4 hag4 => ?_
    have hreg4 : ∀ r, rb4.readReg64 r = (rb3.writeReg64 .rsi 0#64).readReg64 r := fun r => agreeExcept_af_regs hag4 r
    have hdf4 : rb4.rflags.df = false := hag4.2.2.1.2.2.2.2.2.2.symm.trans hdf2
    refine step_bind hc163 (by
        have h := step_jmp_rel (cfg := cfg) (pc := base + 0x163#64) (disp := 0xffffffffffffff96#64)
          (bs := [0xeb#8, 0x96#8]) (rb := rb4) (hext _) (by decide) (by decide) rfl
        have ha : base + 0x163#64 + BitVec.ofNat 64 2 + 0xffffffffffffff96#64 = base + 0xfb#64 := bv64_add3_sa _ _ _ _ _ rfl
        dsimp only [List.length_cons, List.length_nil] at h; rw [ha] at h; exact h) (by sep_perm) ?_
    exact X86.Reaches.mono_pre (by
        refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb4 ∗ P) ∗ _))
          (X86.sepConj_elim_left _ _))
      (fromFB rb4 (hreg4 .rsi) (by simp only [hold0, ↓reduceIte]; exact hreg4 .rdx)
        ((hreg4 .rbp).trans ((hreg2 .rbp).trans ((hreg1 .rbp).trans hbp0e)))
        ((hreg4 .r12).trans ((hreg2 .r12).trans ((hreg1 .r12).trans hr120e)))
        ((hreg4 .rsp).trans ((hreg2 .rsp).trans ((hreg1 .rsp).trans hsp0e)))
        hdf4
        ((hreg4 .r13).trans ((hreg2 .r13).trans ((hreg1 .r13).trans hr130e)))
        ((hreg4 .r14).trans ((hreg2 .r14).trans ((hreg1 .r14).trans hr140e)))
        ((hreg4 .r15).trans ((hreg2 .r15).trans ((hreg1 .r15).trans hr150e))))

/-! ## 5. Exported `__libc_sigaction` Theorems -/

public section

/-- Verified `__libc_sigaction(sig, NULL, NULL)`. -/
theorem libc_sigaction_query_null_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId)
      (libcSigactionCodeBundle pl) libcSigactionQueryNullFnSpec := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [libcSigactionQueryNullFnSpec, libcSigactionCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜ValidMuslSignum ((rb.readReg64 .rdi).truncate 32) ∧
      rb.readReg64 .rsi = 0#64 ∧ rb.readReg64 .rdx = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hsig, hact0, hold0⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_sigactionAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr libc_sigactionAtom.id) slice =
      X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice := rfl
  rw [hidEq]
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  have hc109 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x109#64) X86.Reaches.syscallBytes :=
    codeAt_atom_noReloc_eq hreal (off := 0x109) (len := 2) (by decide) (by rw [libc_sigaction_len]; decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_prologue (retAddr := retAddr) hreal hcap hcapRsp
    fun rb0e _ hsi0e hdx0e hbp0e hr120e hsp0e hdf0e hr130e hr140e hr150e => ?_)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_query_to_109 hreal
    (hsi0e.trans hact0) (hdx0e.trans hold0) (hbp0e.trans hold0) hr120e hsp0e (hdf0e.trans hdf)
    hr130e hr140e hr150e fun rbSys haxS hdiS hsiS hdxS hr10S hbpS hspS hdfS hr13S hr14S hr15S => ?_)
  dsimp only [X86Regs.readReg64] at hdiS hdxS
  have hdx0 : rbSys.regs.get .rdx = 0#64 := by simpa using hdxS
  have hs109 := X86.Reaches.step_syscall_rt_sigaction_query_null
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x109#64) (rb := rbSys)
    haxS (by rw [hdiS]; exact hsig.sle_zero_false) (by rw [hdiS]; exact hsig.2.1) hsiS hdx0 hr10S
  have hpc10b : base + 0x109#64 + 2#64 = base + 0x10b#64 := bv64_add2_sa _ _ _ _ rfl
  rw [hpc10b] at hs109
  refine step_bind hc109 hs109 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rb10b := X86.Reaches.afterSyscallRegs rbSys rcx' r11' 0#64
  refine X86.Reaches.conseq (by dsimp only [base]; sep_perm) (fun pc' => ?_)
    (libc_sigaction_post_null (retAddr := retAddr) (rb10b := rb10b) hreal hpl halign hdf hcap hcapRsp rfl
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rbp (by decide) (by decide) (by decide)).trans hbpS)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rsp (by decide) (by decide) (by decide)).trans hspS)
      hdfS
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r13 (by decide) (by decide) (by decide)).trans hr13S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r14 (by decide) (by decide) (by decide)).trans hr14S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r15 (by decide) (by decide) (by decide)).trans hr15S))
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
      X86.stackBytes rsp cap ∗
      ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝) ∗ _)) (X86.sepConj_elim_left _ _)

/-- Verified `__libc_sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices. -/
theorem libc_sigaction_query_old_uninit_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl) (oldPtr : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId)
      (libcSigactionCodeBundle pl) (libcSigactionQueryOldUninitFnSpec oldPtr) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [libcSigactionQueryOldUninitFnSpec, libcSigactionCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜ValidMuslSignum ((rb.readReg64 .rdi).truncate 32) ∧
      rb.readReg64 .rsi = 0#64 ∧ rb.readReg64 .rdx = oldPtr ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hsig, hact0, holdEq, holdNe, holdLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_sigactionAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr libc_sigactionAtom.id) slice =
      X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice := rfl
  rw [hidEq]
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  have hc109 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x109#64) X86.Reaches.syscallBytes :=
    codeAt_atom_noReloc_eq hreal (off := 0x109) (len := 2) (by decide) (by rw [libc_sigaction_len]; decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_prologue (retAddr := retAddr) hreal hcap hcapRsp
    fun rb0e _ hsi0e hdx0e hbp0e hr120e hsp0e hdf0e hr130e hr140e hr150e => ?_)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_query_to_109 hreal
    (hsi0e.trans hact0) (hdx0e.trans holdEq) (hbp0e.trans holdEq) hr120e hsp0e (hdf0e.trans hdf)
    hr130e hr140e hr150e fun rbSys haxS hdiS hsiS hdxS hr10S hbpS hspS hdfS hr13S hr14S hr15S => ?_)
  dsimp only [libcSigactionQueryOldUninitFnSpec] at hcap
  dsimp only [X86Regs.readReg64] at hdiS
  have hdx20 : rbSys.regs.get .rdx = rsp1 + 0x20#64 := by
    change rbSys.readReg64 .rdx = _; simpa [holdNe] using hdxS
  have hrsp20Ne : rsp1 + 0x20#64 ≠ 0#64 :=
    rsp_sub_add_ne_zero (d := 0x58) (a := 0x20) (by dsimp only [rsp]; omega) (by decide) (by decide) (by decide)
  have hs109 := X86.Reaches.step_syscall_rt_sigaction_query_old
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x109#64) (rb := rbSys)
    haxS (by rw [hdiS]; exact hsig.sle_zero_false) (by rw [hdiS]; exact hsig.2.1) hsiS
    (by rw [hdx20]; exact hrsp20Ne) hr10S
  rw [hdx20] at hs109
  have hpc10b : base + 0x109#64 + 2#64 = base + 0x10b#64 := bv64_add2_sa _ _ _ _ rfl
  rw [hpc10b] at hs109
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame _ (step_with_code hc109 hs109))) ?_
  rw [X86.sepConj_assoc, X86.sepConj_comm (X86.codeAt base slice), X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun oldSa => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rb10b := X86.Reaches.afterSyscallRegs rbSys rcx' r11' 0#64
  refine X86.Reaches.conseq (by dsimp only [base, rsp1, rsp]; sep_perm) (fun pc' => ?_)
    (libc_sigaction_post_old_uninit (retAddr := retAddr) (rb10b := rb10b) (oldSa := oldSa) hreal hpl halign hdf hcap hcapRsp holdNe holdLim rfl
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rbp (by decide) (by decide) (by decide)).trans hbpS)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rsp (by decide) (by decide) (by decide)).trans hspS)
      hdfS
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r13 (by decide) (by decide) (by decide)).trans hr13S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r14 (by decide) (by decide) (by decide)).trans hr14S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r15 (by decide) (by decide) (by decide)).trans hr15S))
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
      X86.stackBytes rsp cap ∗
      (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
       X86.ptsTo oldPtr .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
       X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32)))) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepExists_intro
      (fun oldSa : AsmCore.SigAction =>
        ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
        X86.ptsTo oldPtr .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
        X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32))) oldSa))))

/-- Verified `__libc_sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices under `sigActionsOwn`. -/
theorem libc_sigaction_query_old_own_uninit_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl) (oldPtr : BitVec 64)
    (acts : BitVec 32 → AsmCore.SigAction) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId)
      (libcSigactionCodeBundle pl) (libcSigactionQueryOldOwnUninitFnSpec oldPtr acts) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [libcSigactionQueryOldOwnUninitFnSpec, libcSigactionCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜ValidMuslSignum ((rb.readReg64 .rdi).truncate 32) ∧
      rb.readReg64 .rsi = 0#64 ∧ rb.readReg64 .rdx = oldPtr ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hsig, hact0, holdEq, holdNe, holdLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_sigactionAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr libc_sigactionAtom.id) slice =
      X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice := rfl
  rw [hidEq]
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  have hc109 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x109#64) X86.Reaches.syscallBytes :=
    codeAt_atom_noReloc_eq hreal (off := 0x109) (len := 2) (by decide) (by rw [libc_sigaction_len]; decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_prologue (retAddr := retAddr) hreal hcap hcapRsp
    fun rb0e _ hsi0e hdx0e hbp0e hr120e hsp0e hdf0e hr130e hr140e hr150e => ?_)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_query_to_109 hreal
    (hsi0e.trans hact0) (hdx0e.trans holdEq) (hbp0e.trans holdEq) hr120e hsp0e (hdf0e.trans hdf)
    hr130e hr140e hr150e fun rbSys haxS hdiS hsiS hdxS hr10S hbpS hspS hdfS hr13S hr14S hr15S => ?_)
  dsimp only [libcSigactionQueryOldOwnUninitFnSpec] at hcap
  dsimp only [X86Regs.readReg64] at hdiS
  have hdx20 : rbSys.regs.get .rdx = rsp1 + 0x20#64 := by
    change rbSys.readReg64 .rdx = _; simpa [holdNe] using hdxS
  have hrsp20Ne : rsp1 + 0x20#64 ≠ 0#64 :=
    rsp_sub_add_ne_zero (d := 0x58) (a := 0x20) (by dsimp only [rsp]; omega) (by decide) (by decide) (by decide)
  have hs109 := X86.Reaches.step_syscall_rt_sigaction_query_old_own
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x109#64) (rb := rbSys) (acts := acts)
    haxS (by rw [hdiS]; exact hsig.sle_zero_false) (by rw [hdiS]; exact hsig.2.1) hsiS
    (by rw [hdx20]; exact hrsp20Ne) hr10S
  rw [hdx20, hdiS] at hs109
  have hpc10b : base + 0x109#64 + 2#64 = base + 0x10b#64 := bv64_add2_sa _ _ _ _ rfl
  rw [hpc10b] at hs109
  refine step_bind hc109 hs109 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rb10b := X86.Reaches.afterSyscallRegs rbSys rcx' r11' 0#64
  refine X86.Reaches.conseq (by dsimp only [base, rsp1, rsp]; sep_perm) (fun pc' => ?_)
    (libc_sigaction_post_old_uninit (retAddr := retAddr) (rb10b := rb10b) (oldSa := acts ((rb.readReg64 .rdi).truncate 32)) hreal hpl halign hdf hcap hcapRsp holdNe holdLim rfl
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rbp (by decide) (by decide) (by decide)).trans hbpS)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rsp (by decide) (by decide) (by decide)).trans hspS)
      hdfS
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r13 (by decide) (by decide) (by decide)).trans hr13S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r14 (by decide) (by decide) (by decide)).trans hr14S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r15 (by decide) (by decide) (by decide)).trans hr15S))
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
      X86.stackBytes rsp cap ∗
      ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
      X86.sigActionsOwn acts ∗
      X86.ptsTo oldPtr .full (AsmCore.leBytes64 (acts ((rb.readReg64 .rdi).truncate 32)).handler ++
        AsmCore.leBytes64 (acts ((rb.readReg64 .rdi).truncate 32)).mask) ∗
      X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 ((acts ((rb.readReg64 .rdi).truncate 32)).flags.truncate 32))) ∗ _))
    (X86.sepConj_elim_left _ _)

/-- Verified `__libc_sigaction(sig, NULL, oldact)` overwriting an initialized 152-byte `oldBs`. -/
theorem libc_sigaction_query_old_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl) (oldPtr : BitVec 64) (oldBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId)
      (libcSigactionCodeBundle pl) (libcSigactionQueryOldFnSpec oldPtr oldBs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [libcSigactionQueryOldFnSpec]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜ValidMuslSignum ((rb.readReg64 .rdi).truncate 32) ∧
      rb.readReg64 .rsi = 0#64 ∧ rb.readReg64 .rdx = oldPtr ∧ oldPtr ≠ 0#64 ∧
      oldPtr.toNat + 152 ≤ 2 ^ 64 ∧ oldBs.length = 152⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hsig, hact0, holdEq, holdNe, holdLim, holdLen⟩ => ?_
  rw [split_musl_old_ptsTo oldPtr oldBs holdLen holdLim]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsTo oldPtr .full (oldBs.take 16) ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [show (oldBs.take 16).length = 16 by rw [List.length_take]; omega]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsTo (oldPtr + 0x88#64) .full ((oldBs.drop 136).take 4) ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [show ((oldBs.drop 136).take 4).length = 4 by rw [List.length_take, List.length_drop]; omega]
  have h := libc_sigaction_query_old_uninit_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    hpl oldPtr rb retAddr cap halign hdf hcap
  dsimp only [libcSigactionQueryOldUninitFnSpec] at h
  rw [readCallConvArgs_sysv6] at h; dsimp only [] at h
  refine X86.Reaches.conseq (by
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (⟨hsig, hact0, holdEq, holdNe, holdLim⟩ :
        ValidMuslSignum ((rb.readReg64 .rdi).truncate 32) ∧ rb.readReg64 .rsi = 0#64 ∧
        rb.readReg64 .rdx = oldPtr ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64) X86.Entails.rfl) ?_
      sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.ptsTo (oldPtr + 16#64) .full ((oldBs.drop 16).take 120) ∗
        X86.ptsTo (oldPtr + 0x8c#64) .full (oldBs.drop 140)) h)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.sepConj_mono_right _ ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_mono fun rbOut => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      ((∃ₛ oldSa : AsmCore.SigAction,
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
          X86.ptsTo oldPtr .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
          X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32))) ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ ?_)))
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_mono fun oldSa => ?_
  rw [← join_musl_old_ptsTo oldPtr oldBs oldSa holdLen holdLim]; sep_perm

/-- Verified `__libc_sigaction(sig, act, NULL)`. -/
theorem libc_sigaction_set_null_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction)
    (actPtr : BitVec 64) (actBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId)
      (libcSigactionCodeBundle pl)
      (libcSigactionSetNullFnSpec pl dqThr dqAct thrByte acts actPtr actBs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [libcSigactionSetNullFnSpec, libcSigactionCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rsi = actPtr ∧ actPtr ≠ 0#64 ∧
      actPtr.toNat + 152 ≤ 2 ^ 64 ∧ rb.readReg64 .rdx = 0#64 ∧
      ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hactEq, hactNe, hactLim, hold0, hvalid⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_sigactionAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr libc_sigactionAtom.id) slice =
      X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice := rfl
  rw [hidEq]
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  have hc109 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x109#64) X86.Reaches.syscallBytes :=
    codeAt_atom_noReloc_eq hreal (off := 0x109) (len := 2) (by decide) (by rw [libc_sigaction_len]; decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_prologue (retAddr := retAddr) hreal hcap hcapRsp
    fun rb0e hdi0e hsi0e _ hbp0e hr120e hsp0e hdf0e hr130e hr140e hr150e => ?_)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_set_to_109 (retAddr := retAddr) (dqThr := dqThr) (dqAct := dqAct) (thrByte := thrByte) hreal hpl halign hcap hcapRsp
    hactNe hactLim hvalid hdi0e (hsi0e.trans hactEq) (hbp0e.trans hold0) hr120e hsp0e (hdf0e.trans hdf)
    hr130e hr140e hr150e
    fun rbSys kActBs haxS hdiS hsiS hdxS hr10S hbpS hspS hdfS hr13S hr14S hr15S hkLen hkValid => ?_)
  dsimp only [libcSigactionSetNullFnSpec] at hcap
  dsimp only [X86Regs.readReg64] at hdiS
  have hsiS' : rbSys.regs.get .rsi = rsp1 := hsiS
  have hdx0 : rbSys.regs.get .rdx = 0#64 := by change rbSys.readReg64 .rdx = _; simpa using hdxS
  have hrsp1Ne : rsp1 ≠ 0#64 := by
    rcases bv64_sub_ne_zero (rsp := rsp) (k := 0x58) (by decide) (by dsimp only [rsp]; omega) (by decide) with hne | heq
    · exact hne
    · dsimp only [rsp] at heq; omega
  have hnoflush : (rbSys.regs.get .rdi).truncate 32 ≠ AsmCore.LINUX_SIGABRT ∨
      AsmCore.word64OfBytesLE kActBs 0 ≠ AsmCore.SIG_IGN := Or.inl (by rw [hdiS]; exact hvalid.2.1.2.2.1)
  have hs109 := X86.Reaches.step_syscall_rt_sigaction_set_null
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x109#64) (rb := rbSys) (acts := acts) (qAct := .full) (actBs := kActBs)
    haxS (by rw [hsiS']; exact hrsp1Ne) (by rw [hdiS]; exact hkValid) hdx0 hr10S hnoflush
  rw [hsiS', hdiS] at hs109
  have hpc10b : base + 0x109#64 + 2#64 = base + 0x10b#64 := bv64_add2_sa _ _ _ _ rfl
  rw [hpc10b] at hs109
  let newSa := AtomSep.evalRtSigactionUpdateAbi X86.X86_UAPI_SA_FLAGS kActBs
  refine step_bind hc109 hs109 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rb10b := X86.Reaches.afterSyscallRegs rbSys rcx' r11' 0#64
  -- Reclaim `kActBs` (32 bytes at `rsp1`) back to `ptsToUninit rsp1 0x20`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsTo rsp1 .full kActBs ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [hkLen]
  refine X86.Reaches.conseq (by dsimp only [base]; sep_perm) (fun pc' => ?_)
    (libc_sigaction_post_null (retAddr := retAddr) (rb10b := rb10b) hreal hpl halign hdf hcap hcapRsp rfl
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rbp (by decide) (by decide) (by decide)).trans hbpS)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rsp (by decide) (by decide) (by decide)).trans hspS)
      hdfS
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r13 (by decide) (by decide) (by decide)).trans hr13S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r14 (by decide) (by decide) (by decide)).trans hr14S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r15 (by decide) (by decide) (by decide)).trans hr15S))
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
      X86.stackBytes rsp cap ∗
      ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
      X86.sigActionsOwn (AtomSep.updateSigActions acts ((rb.readReg64 .rdi).truncate 32) newSa) ∗
      X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
      X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ X86.ptsTo actPtr dqAct actBs) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
      (X86.sepExists_intro
        (fun newSa : AsmCore.SigAction =>
          X86.sigActionsOwn (AtomSep.updateSigActions acts ((rb.readReg64 .rdi).truncate 32) newSa)) newSa))))))

/-- Verified `__libc_sigaction(sig, act, oldact)` into uninitialized `oldact` slices. -/
theorem libc_sigaction_set_old_uninit_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction)
    (actPtr oldPtr : BitVec 64) (actBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId)
      (libcSigactionCodeBundle pl)
      (libcSigactionSetOldUninitFnSpec pl dqThr dqAct thrByte acts actPtr oldPtr actBs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [libcSigactionSetOldUninitFnSpec, libcSigactionCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rsi = actPtr ∧ actPtr ≠ 0#64 ∧
      actPtr.toNat + 152 ≤ 2 ^ 64 ∧ rb.readReg64 .rdx = oldPtr ∧ oldPtr ≠ 0#64 ∧
      oldPtr.toNat + 152 ≤ 2 ^ 64 ∧ ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hactEq, hactNe, hactLim, holdEq, holdNe, holdLim, hvalid⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_sigactionAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr libc_sigactionAtom.id) slice =
      X86.codeAt (pl.atomAddr libc_sigactionAtomId) slice := rfl
  rw [hidEq]
  let base := pl.atomAddr libc_sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x58#64
  have hc109 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x109#64) X86.Reaches.syscallBytes :=
    codeAt_atom_noReloc_eq hreal (off := 0x109) (len := 2) (by decide) (by rw [libc_sigaction_len]; decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_prologue (retAddr := retAddr) hreal hcap hcapRsp
    fun rb0e hdi0e hsi0e _ hbp0e hr120e hsp0e hdf0e hr130e hr140e hr150e => ?_)
  refine X86.Reaches.mono_pre (by sep_perm) (libc_sigaction_set_to_109 (retAddr := retAddr) (dqThr := dqThr) (dqAct := dqAct) (thrByte := thrByte) hreal hpl halign hcap hcapRsp
    hactNe hactLim hvalid hdi0e (hsi0e.trans hactEq) (hbp0e.trans holdEq) hr120e hsp0e (hdf0e.trans hdf)
    hr130e hr140e hr150e
    fun rbSys kActBs haxS hdiS hsiS hdxS hr10S hbpS hspS hdfS hr13S hr14S hr15S hkLen hkValid => ?_)
  dsimp only [libcSigactionSetOldUninitFnSpec] at hcap
  dsimp only [X86Regs.readReg64] at hdiS
  have hsiS' : rbSys.regs.get .rsi = rsp1 := hsiS
  have hdx20 : rbSys.regs.get .rdx = rsp1 + 0x20#64 := by
    change rbSys.readReg64 .rdx = _; simpa [holdNe] using hdxS
  have hrsp1Ne : rsp1 ≠ 0#64 := by
    rcases bv64_sub_ne_zero (rsp := rsp) (k := 0x58) (by decide) (by dsimp only [rsp]; omega) (by decide) with hne | heq
    · exact hne
    · dsimp only [rsp] at heq; omega
  have hrsp20Ne : rsp1 + 0x20#64 ≠ 0#64 :=
    rsp_sub_add_ne_zero (d := 0x58) (a := 0x20) (by dsimp only [rsp]; omega) (by decide) (by decide) (by decide)
  have hnoflush : (rbSys.regs.get .rdi).truncate 32 ≠ AsmCore.LINUX_SIGABRT ∨
      AsmCore.word64OfBytesLE kActBs 0 ≠ AsmCore.SIG_IGN := Or.inl (by rw [hdiS]; exact hvalid.2.1.2.2.1)
  have hs109 := X86.Reaches.step_syscall_rt_sigaction_set_old
    (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x109#64) (rb := rbSys) (acts := acts) (qAct := .full) (actBs := kActBs)
    haxS (by rw [hsiS']; exact hrsp1Ne) (by rw [hdiS]; exact hkValid)
    (by rw [hdx20]; exact hrsp20Ne) hr10S hnoflush
  rw [hsiS', hdx20, hdiS] at hs109
  have hpc10b : base + 0x109#64 + 2#64 = base + 0x10b#64 := bv64_add2_sa _ _ _ _ rfl
  rw [hpc10b] at hs109
  let newSa := AtomSep.evalRtSigactionUpdateAbi X86.X86_UAPI_SA_FLAGS kActBs
  refine step_bind hc109 hs109 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rb10b := X86.Reaches.afterSyscallRegs rbSys rcx' r11' 0#64
  -- Reclaim `kActBs` (32 bytes at `rsp1`) back to `ptsToUninit rsp1 0x20`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsTo rsp1 .full kActBs ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [hkLen]
  refine X86.Reaches.conseq (by dsimp only [base, rsp1, rsp]; sep_perm) (fun pc' => ?_)
    (libc_sigaction_post_old_uninit (retAddr := retAddr) (rb10b := rb10b) (oldSa := acts ((rb.readReg64 .rdi).truncate 32)) hreal hpl halign hdf hcap hcapRsp holdNe holdLim rfl
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rbp (by decide) (by decide) (by decide)).trans hbpS)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .rsp (by decide) (by decide) (by decide)).trans hspS)
      hdfS
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r13 (by decide) (by decide) (by decide)).trans hr13S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r14 (by decide) (by decide) (by decide)).trans hr14S)
      ((readReg64_afterSyscallRegs_ne_sa _ _ _ _ .r15 (by decide) (by decide) (by decide)).trans hr15S))
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
      X86.stackBytes rsp cap ∗
      (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
       X86.sigActionsOwn (AtomSep.updateSigActions acts ((rb.readReg64 .rdi).truncate 32) newSa) ∗
       X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
       X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ X86.ptsTo actPtr dqAct actBs ∗
       X86.ptsTo oldPtr .full (AsmCore.leBytes64 (acts ((rb.readReg64 .rdi).truncate 32)).handler ++
         AsmCore.leBytes64 (acts ((rb.readReg64 .rdi).truncate 32)).mask) ∗
       X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 ((acts ((rb.readReg64 .rdi).truncate 32)).flags.truncate 32)))) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepExists_intro
      (fun newSa : AsmCore.SigAction =>
        ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
        X86.sigActionsOwn (AtomSep.updateSigActions acts ((rb.readReg64 .rdi).truncate 32) newSa) ∗
        X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ X86.ptsTo actPtr dqAct actBs ∗
        X86.ptsTo oldPtr .full (AsmCore.leBytes64 (acts ((rb.readReg64 .rdi).truncate 32)).handler ++
          AsmCore.leBytes64 (acts ((rb.readReg64 .rdi).truncate 32)).mask) ∗
        X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 ((acts ((rb.readReg64 .rdi).truncate 32)).flags.truncate 32))) newSa))))

/-- Verified `__libc_sigaction(sig, act, oldact)` overwriting an initialized 152-byte `oldBs`. -/
theorem libc_sigaction_set_old_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction)
    (actPtr oldPtr : BitVec 64) (actBs oldBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_sigactionAtomId)
      (libcSigactionCodeBundle pl)
      (libcSigactionSetOldFnSpec pl dqThr dqAct thrByte acts actPtr oldPtr actBs oldBs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [libcSigactionSetOldFnSpec]
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rsi = actPtr ∧ actPtr ≠ 0#64 ∧
      actPtr.toNat + 152 ≤ 2 ^ 64 ∧ rb.readReg64 .rdx = oldPtr ∧ oldPtr ≠ 0#64 ∧
      oldPtr.toNat + 152 ≤ 2 ^ 64 ∧ oldBs.length = 152 ∧
      ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hactEq, hactNe, hactLim, holdEq, holdNe, holdLim, holdLen, hvalid⟩ => ?_
  rw [split_musl_old_ptsTo oldPtr oldBs holdLen holdLim]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsTo oldPtr .full (oldBs.take 16) ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [show (oldBs.take 16).length = 16 by rw [List.length_take]; omega]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsTo (oldPtr + 0x88#64) .full ((oldBs.drop 136).take 4) ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [show ((oldBs.drop 136).take 4).length = 4 by rw [List.length_take, List.length_drop]; omega]
  have h := libc_sigaction_set_old_uninit_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    hpl dqThr dqAct thrByte acts actPtr oldPtr actBs rb retAddr cap halign hdf hcap
  dsimp only [libcSigactionSetOldUninitFnSpec] at h
  rw [readCallConvArgs_sysv6] at h; dsimp only [] at h
  refine X86.Reaches.conseq (by
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (⟨hactEq, hactNe, hactLim, holdEq, holdNe, holdLim, hvalid⟩ :
        rb.readReg64 .rsi = actPtr ∧ actPtr ≠ 0#64 ∧ actPtr.toNat + 152 ≤ 2 ^ 64 ∧
        rb.readReg64 .rdx = oldPtr ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64 ∧
        ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs) X86.Entails.rfl) ?_
      sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.ptsTo (oldPtr + 16#64) .full ((oldBs.drop 16).take 120) ∗
        X86.ptsTo (oldPtr + 0x8c#64) .full (oldBs.drop 140)) h)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.sepConj_mono_right _ ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_mono fun rbOut => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      ((∃ₛ newSa : AsmCore.SigAction,
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
          X86.sigActionsOwn (AtomSep.updateSigActions acts ((rb.readReg64 .rdi).truncate 32) newSa) ∗
          X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ X86.ptsTo actPtr dqAct actBs ∗
          X86.ptsTo oldPtr .full (AsmCore.leBytes64 (acts ((rb.readReg64 .rdi).truncate 32)).handler ++
            AsmCore.leBytes64 (acts ((rb.readReg64 .rdi).truncate 32)).mask) ∗
          X86.ptsTo (oldPtr + 0x88#64) .full (AsmCore.leBytes32 ((acts ((rb.readReg64 .rdi).truncate 32)).flags.truncate 32))) ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ ?_)))
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_mono fun newSa => ?_
  rw [← join_musl_old_ptsTo oldPtr oldBs (acts ((rb.readReg64 .rdi).truncate 32)) holdLen holdLim]; sep_perm

end -- public section

/-! ## 6. `__sigaction` / `sigaction` Wrapper (`sigactionAtom`, `stackNeed := 192`) -/

private theorem sigaction_relocs_eq :
    sigactionAtom.relocs = [
      { offset := 0x1b, kind := .plt32, target := .sym "__libc_sigaction" false, addend := (-4) },
      { offset := 0x26, kind := .plt32, target := .sym "___errno_location" false, addend := (-4) },
      { offset := 0x49, kind := .plt32, target := .sym "__block_all_sigs" false, addend := (-4) },
      { offset := 0x50, kind := .pc32, target := .sym "__abort_lock" false, addend := (-4) },
      { offset := 0x55, kind := .plt32, target := .sym "__lock" false, addend := (-4) },
      { offset := 0x68, kind := .plt32, target := .sym "__libc_sigaction" false, addend := (-4) },
      { offset := 0x6f, kind := .pc32, target := .sym "__abort_lock" false, addend := (-4) },
      { offset := 0x77, kind := .plt32, target := .sym "__unlock" false, addend := (-4) },
      { offset := 0x7f, kind := .plt32, target := .sym "__restore_sigs" false, addend := (-4) }] := by
  decide +kernel

private theorem sigaction_notTls (r : RelocSite) : notTlsPaired sigactionAtom.relocs r := by
  intro r1 hr1; rw [sigaction_relocs_eq] at hr1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
  rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

private theorem sigaction_len : sigactionAtom.bytes.length = 136 := by decide +kernel

private theorem sigaction_chunk_00 :
    sliceHasNoReloc sigactionAtom.relocs 0 0x1a = true ∧
    (sigactionAtom.bytes.drop 0).take 0x1a =
      [0x55#8,
       0x8d#8, 0x47#8, 0xe0#8,
       0x48#8, 0x83#8, 0xec#8, 0x20#8,
       0x83#8, 0xf8#8, 0x02#8,
       0x76#8, 0x18#8,
       0x8d#8, 0x47#8, 0xff#8,
       0x83#8, 0xf8#8, 0x3f#8,
       0x77#8, 0x10#8,
       0x83#8, 0xff#8, 0x06#8,
       0x74#8, 0x1d#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem sigaction_chunk_1f :
    sliceHasNoReloc sigactionAtom.relocs 0x1f 6 = true ∧
    (sigactionAtom.bytes.drop 0x1f).take 6 =
      [0x48#8, 0x83#8, 0xc4#8, 0x20#8, 0x5d#8, 0xc3#8] := ⟨by decide +kernel, by decide +kernel⟩

private theorem bv32_ofNat_toNat_eq (sig : BitVec 32) : BitVec.ofNat 32 sig.toNat = sig :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sig.isLt])

private theorem trunc32_add_neg20 (x : BitVec 64) :
    (x + 0xffffffffffffffe0#64).truncate 32 = x.truncate 32 - 0x20#32 := by
  change (x + 0xffffffffffffffe0#64).setWidth 32 = x.setWidth 32 - 0x20#32
  rw [BitVec.setWidth_add x 0xffffffffffffffe0#64 (by decide),
    show (0xffffffffffffffe0#64).setWidth 32 = -0x20#32 from rfl, ← BitVec.sub_eq_add_neg]

private theorem pure_false_entails (P : X86.SepProp) : (⌜False⌝ : X86.SepProp) ⊢ P :=
  X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp ⌜False⌝).symm)
    (X86.pure_sepConj_elim_left fun h => False.elim h)

private theorem evalCond_be_sub32_gt2 {sig : BitVec 32} (h : ValidMuslSignum sig) :
    evalCond .be (computeSub .D32 ((sig - 0x20#32).zeroExtend 64) (2#64 &&& opSizeMask .D32) false false).2 = false := by
  have hdec : ∀ n : Fin 65, 1 ≤ n.val → (n.val < 32 ∨ 35 ≤ n.val) →
      evalCond .be (computeSub .D32 (((BitVec.ofNat 32 n.val) - 0x20#32).zeroExtend 64) (2#64 &&& opSizeMask .D32) false false).2 = false := by
    decide +kernel
  rw [← bv32_ofNat_toNat_eq sig]
  exact hdec ⟨sig.toNat, by have := h.2.1; omega⟩ h.1 h.2.2.2.2.2

private theorem evalCond_a_sub32_le63 {sig : BitVec 32} (h : ValidMuslSignum sig) :
    evalCond .a (computeSub .D32 ((sig - 1#32).zeroExtend 64) (0x3f#64 &&& opSizeMask .D32) false false).2 = false := by
  have hdec : ∀ n : Fin 65, 1 ≤ n.val →
      evalCond .a (computeSub .D32 (((BitVec.ofNat 32 n.val) - 1#32).zeroExtend 64) (0x3f#64 &&& opSizeMask .D32) false false).2 = false := by
    decide +kernel
  rw [← bv32_ofNat_toNat_eq sig]
  exact hdec ⟨sig.toNat, by have := h.2.1; omega⟩ h.1

private theorem evalCond_e_sub32_ne6 {sig : BitVec 32} (h : ValidMuslSignum sig) :
    evalCond .e (computeSub .D32 (sig.zeroExtend 64) (6#64 &&& opSizeMask .D32) false false).2 = false := by
  have hdec : ∀ n : Fin 65, n.val ≠ 6 →
      evalCond .e (computeSub .D32 ((BitVec.ofNat 32 n.val).zeroExtend 64) (6#64 &&& opSizeMask .D32) false false).2 = false := by
    decide +kernel
  have hne : sig.toNat ≠ 6 := fun heq => h.2.2.1 (BitVec.eq_of_toNat_eq heq)
  rw [← bv32_ofNat_toNat_eq sig]
  exact hdec ⟨sig.toNat, by have := h.2.1; omega⟩ hne

public section

/-- Generic lifting theorem: any valid non-`SIGABRT` `__libc_sigaction` contract lifts directly to
    `__sigaction` / `sigaction` (`sigactionAtom`, `stackNeed := 192`). -/
theorem sigaction_valid_of_libc
    {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {spec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86SigactionPlacement pl)
    (hcc : spec.cc = sysv6Cc)
    (hstk : spec.stackNeed ≤ 144)
    (hvalidPre : ∀ args, spec.spec.pre args ⊢
      match args with
      | .int .w64 sig :: _ => ⌜ValidMuslSignum (sig.truncate 32)⌝ ∗ spec.spec.pre args
      | _ => ⌜False⌝)
    (hlibc : FnSpecAt cfg (pl.atomAddr libc_sigactionAtomId) ctx spec) :
    FnSpecAt cfg (pl.atomAddr sigactionAtomId) (CodeAtomLoaded sigactionAtom pl ∗ ctx)
      { spec with stackNeed := 192 } := by
  intro rb retAddr cap halign hdf hcap
  dsimp only at hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr sigactionAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x28#64
  let rspCall := rsp - 0x30#64
  have hpreValid := hvalidPre (readCallConvArgs spec.cc rb)
  rw [hcc, readCallConvArgs_sysv6] at hpreValid
  dsimp only [] at hpreValid
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (spec.spec.pre (readCallConvArgs spec.cc rb) ∗ _)) ?_
  rw [hcc, readCallConvArgs_sysv6]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hpreValid) ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hsig => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded sigactionAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr sigactionAtom.id) slice = X86.codeAt base slice := rfl
  rw [hidEq]
  have hlen : slice.length = 136 := by rw [(codeAtomRealizesSlice_bounds hreal).1, sigaction_len]
  have hch00 : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0) _ :=
    codeAt_atom_noReloc_eq hreal sigaction_chunk_00.1 (by rw [sigaction_len]; decide) sigaction_chunk_00.2
  have hch1f : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0x1f) _ :=
    codeAt_atom_noReloc_eq hreal sigaction_chunk_1f.1 (by rw [sigaction_len]; decide) sigaction_chunk_1f.2
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := codeAt_from_chunk hch00 (relOff := 0) (len := 1) (sub := [0x55#8]) (off64 := 0#64) (by decide) (by decide) rfl rfl
    rw [BitVec.add_zero] at h; exact h
  have hc01 := codeAt_from_chunk hch00 (relOff := 1) (len := 3) (sub := [0x8d#8, 0x47#8, 0xe0#8]) (off64 := 1#64) (by decide) (by decide) rfl rfl
  have hc04 := codeAt_from_chunk hch00 (relOff := 4) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x20#8]) (off64 := 4#64) (by decide) (by decide) rfl rfl
  have hc08 := codeAt_from_chunk hch00 (relOff := 8) (len := 3) (sub := [0x83#8, 0xf8#8, 0x02#8]) (off64 := 8#64) (by decide) (by decide) rfl rfl
  have hc0b := codeAt_from_chunk hch00 (relOff := 11) (len := 2) (sub := [0x76#8, 0x18#8]) (off64 := 0x0b#64) (by decide) (by decide) rfl rfl
  have hc0d := codeAt_from_chunk hch00 (relOff := 13) (len := 3) (sub := [0x8d#8, 0x47#8, 0xff#8]) (off64 := 0x0d#64) (by decide) (by decide) rfl rfl
  have hc10 := codeAt_from_chunk hch00 (relOff := 16) (len := 3) (sub := [0x83#8, 0xf8#8, 0x3f#8]) (off64 := 0x10#64) (by decide) (by decide) rfl rfl
  have hc13 := codeAt_from_chunk hch00 (relOff := 19) (len := 2) (sub := [0x77#8, 0x10#8]) (off64 := 0x13#64) (by decide) (by decide) rfl rfl
  have hc15 := codeAt_from_chunk hch00 (relOff := 21) (len := 3) (sub := [0x83#8, 0xff#8, 0x06#8]) (off64 := 0x15#64) (by decide) (by decide) rfl rfl
  have hc18 := codeAt_from_chunk hch00 (relOff := 24) (len := 2) (sub := [0x74#8, 0x1d#8]) (off64 := 0x18#64) (by decide) (by decide) rfl rfl
  have hc1f := codeAt_from_chunk hch1f (relOff := 0) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x20#8]) (off64 := 0x1f#64) (by decide) (by decide) rfl rfl
  have hc23 := codeAt_from_chunk hch1f (relOff := 4) (len := 1) (sub := [0x5d#8]) (off64 := 0x23#64) (by decide) (by decide) rfl rfl
  have hc24 := codeAt_from_chunk hch1f (relOff := 5) (len := 1) (sub := [0xc3#8]) (off64 := 0x24#64) (by decide) (by decide) rfl rfl
  have hTgtLibc : (base + 0x1f#64) + (X86.Obj.word32OfBytesLE slice 0x1b).signExtend 64 =
      pl.atomAddr libc_sigactionAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1b, kind := .plt32, target := .sym "__libc_sigaction" false, addend := (-4) })
      (by rw [sigaction_relocs_eq]; decide) (Or.inr rfl) (sigaction_notTls _) hpl.hLibcSigactionDef 0x1f
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__libc_sigaction" + 0#64 = _
    rw [BitVec.add_zero, hpl.hLibcSigactionAddr]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 0x1b) (by omega)
  have hc1a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1a#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 0x1a) (len := 5) (by rw [sigaction_len]; decide)
    have hop : (slice.drop 0x1a).take 1 = [0xe8#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x1a) (len := 1) (by decide)]; decide
    rw [list_take_split slice 0x1a 1 4, hop, hCBs] at h; exact h
  -- Split `stackBytes rsp cap` into `0x30` (`8 + 0x20 + 8`) + `stackBytes rspCall (cap - 0x30)`
  have hstkSp : X86.stackBytes rsp cap ⊢
      (X86.stackBytes rspCall (cap - 0x30) ∗ X86.ptsToUninit rspCall 8 ∗
        X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToUninit (rsp - 8#64) 8) := by
    have h1 := X86.stackBytes_split (rsp := rsp) (frame := 0x30) (cap := cap) (by omega)
    refine X86.Entails.trans h1 (X86.sepConj_mono_right _ ?_)
    have ha1 := X86.ptsToUninit_add (addr := rspCall) (n := 8) (m := 0x28) (by decide)
    have ha2 := X86.ptsToUninit_add (addr := rsp1) (n := 0x20) (m := 8) (by decide)
    rw [show rspCall + 8#64 = rsp1 from bv64_sub30_add8 rsp] at ha1
    rw [show rsp1 + 0x20#64 = rsp - 8#64 from bv64_sub28_add20 rsp] at ha2
    rw [show (0x30 : Nat) = 8 + 0x28 from rfl, ha1, show (0x28 : Nat) = 0x20 + 8 from rfl, ha2]
    sep_perm
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ hstkSp) (by sep_perm))) ?_
  -- 00: push %rbp; 01: lea -0x20(%rdi), %eax; 04: sub $0x20, %rsp
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  refine step_bind hc00 (step_push_reg64_eq (rb := rb) (rb' := rb1) (src := .rbp)
    (newRsp := rsp - 8#64) (v := rb.readReg64 .rbp)
    (hext _) (by decide) (by decide) decode_push_rbp rfl rfl rfl rfl) (by sep_perm) ?_
  let sig32 := (rb.readReg64 .rdi).truncate 32
  let rb2 := rb1.writeReg64 .rax ((sig32 - 0x20#32).zeroExtend 64)
  refine step_bind hc01 (by
      have h := step_lea32_baseDisp (cfg := cfg) (pc := base + 1#64) (disp := 0xffffffffffffffe0#64)
        (bs := [0x8d#8, 0x47#8, 0xe0#8]) (dst := .rax) (base := .rdi) (rb := rb1)
        (hext _) (by decide) (by decide) rfl
      have hdi1 : rb1.readReg64 .rdi = rb.readReg64 .rdi :=
        readReg64_writeReg64_ne_sa _ (by decide) _
      have heq : ((rb1.readReg64 .rdi + 0xffffffffffffffe0#64).truncate 32).zeroExtend 64 =
          (sig32 - 0x20#32).zeroExtend 64 := by
        rw [hdi1]; exact congrArg (BitVec.zeroExtend 64) (trunc32_add_neg20 _)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [heq, show base + 1#64 + BitVec.ofNat 64 3 = base + 4#64 from bv64_add2_sa _ _ _ _ rfl] at h
      exact h) (by sep_perm) ?_
  have hsp2 : rb2.readReg64 .rsp - 0x20#64 = rsp1 := by
    dsimp only [rb2, rb1, rsp1]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
    exact bv64_sub_sub_sa rsp 8#64 0x20#64 0x28#64 rfl
  refine step_bind hc04 (step_sub_reg64_imm_eq (rb := rb2) (r := .rsp) (imm := 0x20#64) (res := rsp1)
    (hext _) (by decide) (by decide) rfl (bv64_add2_sa _ _ _ _ rfl) hsp2) (by sep_perm) ?_
  let rb3 := (rb2.writeReg64 .rsp rsp1).setRFlags (computeSub .Q64 (rb2.readReg64 .rsp) 0x20#64 false rb2.rflags.df).2
  -- 08: cmp $2, %eax; 0b: jbe 25 (not taken)
  let rb4 := rb3.setRFlags (computeSub .D32 ((sig32 - 0x20#32).zeroExtend 64) (2#64 &&& opSizeMask .D32) false false).2
  refine step_bind hc08 (by
      have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 8#64) (imm := 2#64)
        (bs := [0x83#8, 0xf8#8, 0x02#8]) (r := .rax) (rb := rb3) (hext _) (by decide) (by decide) rfl
      have hax3 : rb3.readReg64 .rax = (sig32 - 0x20#32).zeroExtend 64 := by
        dsimp only [rb3, rb2]
        rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
      have hax : ((rb3.readReg64 .rax).truncate 32).zeroExtend 64 = (sig32 - 0x20#32).zeroExtend 64 := by
        rw [hax3, truncate32_zeroExtend64]
      have hdf3 : rb3.rflags.df = false := by
        dsimp only [rb3, rb2, rb1]
        rw [rflags_setRFlags_sa, df_computeSub_Q64_sa, rflags_writeReg64_sa, rflags_writeReg64_sa]; exact hdf
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hax, hdf3, show base + 8#64 + BitVec.ofNat 64 3 = base + 0x0b#64 from bv64_add2_sa _ _ _ _ rfl] at h
      exact h) (by sep_perm) ?_
  refine step_bind hc0b (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x0b#64) (disp := 0x18#64)
        (bs := [0x76#8, 0x18#8]) (cc := .be) (rb := rb4) (hext _) (by decide) (by decide) rfl
      have hev : evalCond .be rb4.rflags = false := evalCond_be_sub32_gt2 hsig
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hev, show base + 0x0b#64 + BitVec.ofNat 64 2 = base + 0x0d#64 from bv64_add2_sa _ _ _ _ rfl] at h
      exact h)
    (by sep_perm) ?_
  -- 0d: lea -1(%rdi), %eax; 10: cmp $0x3f, %eax; 13: ja 25 (not taken)
  let rb5 := rb4.writeReg64 .rax ((sig32 - 1#32).zeroExtend 64)
  have hreg4 : ∀ r : Reg64, r ≠ .rsp → r ≠ .rax → rb4.readReg64 r = rb.readReg64 r := by
    intro r h1 h2
    dsimp only [rb4, rb3, rb2, rb1]
    rw [readReg64_setRFlags_sa, readReg64_setRFlags_sa,
      readReg64_writeReg64_ne_sa _ h1, readReg64_writeReg64_ne_sa _ h2,
      readReg64_writeReg64_ne_sa _ h1]
  refine step_bind hc0d (by
      have h := step_lea32_baseDisp (cfg := cfg) (pc := base + 0x0d#64) (disp := 0xffffffffffffffff#64)
        (bs := [0x8d#8, 0x47#8, 0xff#8]) (dst := .rax) (base := .rdi) (rb := rb4)
        (hext _) (by decide) (by decide) rfl
      have heq : ((rb4.readReg64 .rdi + 0xffffffffffffffff#64).truncate 32).zeroExtend 64 =
          (sig32 - 1#32).zeroExtend 64 := by
        rw [hreg4 .rdi (by decide) (by decide)]
        exact congrArg (BitVec.zeroExtend 64) (trunc32_add_neg1 _)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [heq, show base + 0x0d#64 + BitVec.ofNat 64 3 = base + 0x10#64 from bv64_add2_sa _ _ _ _ rfl] at h
      exact h) (by sep_perm) ?_
  let rb6 := rb5.setRFlags (computeSub .D32 ((sig32 - 1#32).zeroExtend 64) (0x3f#64 &&& opSizeMask .D32) false false).2
  refine step_bind hc10 (by
      have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x10#64) (imm := 0x3f#64)
        (bs := [0x83#8, 0xf8#8, 0x3f#8]) (r := .rax) (rb := rb5) (hext _) (by decide) (by decide) rfl
      have hax : ((rb5.readReg64 .rax).truncate 32).zeroExtend 64 = (sig32 - 1#32).zeroExtend 64 := by
        dsimp only [rb5]; rw [readReg64_writeReg64_self_sa, truncate32_zeroExtend64]
      have hdf5 : rb5.rflags.df = false := rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hax, hdf5, show base + 0x10#64 + BitVec.ofNat 64 3 = base + 0x13#64 from bv64_add2_sa _ _ _ _ rfl] at h
      exact h) (by sep_perm) ?_
  refine step_bind hc13 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x13#64) (disp := 0x10#64)
        (bs := [0x77#8, 0x10#8]) (cc := .a) (rb := rb6) (hext _) (by decide) (by decide) rfl
      have hev : evalCond .a rb6.rflags = false := evalCond_a_sub32_le63 hsig
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hev, show base + 0x13#64 + BitVec.ofNat 64 2 = base + 0x15#64 from bv64_add2_sa _ _ _ _ rfl] at h
      exact h)
    (by sep_perm) ?_
  -- 15: cmp $6, %edi; 18: je 37 (not taken)
  let rb7 := rb6.setRFlags (computeSub .D32 (sig32.zeroExtend 64) (6#64 &&& opSizeMask .D32) false false).2
  refine step_bind hc15 (by
      have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x15#64) (imm := 6#64)
        (bs := [0x83#8, 0xff#8, 0x06#8]) (r := .rdi) (rb := rb6) (hext _) (by decide) (by decide) rfl
      have hdi6 : rb6.readReg64 .rdi = rb.readReg64 .rdi := by
        dsimp only [rb6, rb5]
        rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide)]
        exact hreg4 .rdi (by decide) (by decide)
      have hdi : ((rb6.readReg64 .rdi).truncate 32).zeroExtend 64 = sig32.zeroExtend 64 := by
        rw [hdi6]
      have hdf6 : rb6.rflags.df = false := rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hdi, hdf6, show base + 0x15#64 + BitVec.ofNat 64 3 = base + 0x18#64 from bv64_add2_sa _ _ _ _ rfl] at h
      exact h) (by sep_perm) ?_
  refine step_bind hc18 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x18#64) (disp := 0x1d#64)
        (bs := [0x74#8, 0x1d#8]) (cc := .e) (rb := rb7) (hext _) (by decide) (by decide) rfl
      have hev : evalCond .e rb7.rflags = false := evalCond_e_sub32_ne6 hsig
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hev, show base + 0x18#64 + BitVec.ofNat 64 2 = base + 0x1a#64 from bv64_add2_sa _ _ _ _ rfl] at h
      exact h)
    (by sep_perm) ?_
  -- 1a: call __libc_sigaction
  let rbCall := rb7.writeReg64 .rsp rspCall
  have hs1a : X86.Reaches cfg (base + 0x1a#64)
      (X86.codeAt (base + 0x1a#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb7 ∗ X86.ptsToUninit rspCall 8)
      (fun pc' => ⌜pc' = pl.atomAddr libc_sigactionAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (base + 0x1f#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x1a#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb7) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp7 : rb7.readReg64 .rsp = rsp1 := by
      dsimp only [rb7, rb6, rb5, rb4, rb3]
      rw [readReg64_setRFlags_sa, readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide),
        readReg64_setRFlags_sa, readReg64_setRFlags_sa, readReg64_writeReg64_self_sa]
    have hsp' : rb7.readReg64 .rsp - 8#64 = rspCall := by rw [hsp7]; exact bv64_sub28_sub8 rsp
    rw [hsp', hCW, show base + 0x1a#64 + BitVec.ofNat 64 5 = base + 0x1f#64 from bv64_add2_sa _ _ _ _ rfl, hTgtLibc] at h
    exact h
  refine step_bind hc1a hs1a (by sep_perm) ?_
  have hAlignCall : X86.rspAlignedEntry rspCall := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have h48 : 0x30 ≤ rsp.toNat := by omega
    have hsub : rspCall.toNat = rsp.toNat - 0x30 := bv64_toNat_sub_of_le h48
    rw [hsub]; omega
  have hregCall : ∀ r : Reg64, r ≠ .rsp → r ≠ .rax → rbCall.readReg64 r = rb.readReg64 r := by
    intro r h1 h2
    dsimp only [rbCall, rb7, rb6, rb5]
    rw [readReg64_writeReg64_ne_sa _ h1, readReg64_setRFlags_sa, readReg64_setRFlags_sa,
      readReg64_writeReg64_ne_sa _ h2]
    exact hreg4 r h1 h2
  have hArgsEq : readCallConvArgs spec.cc rbCall = readCallConvArgs spec.cc rb := by
    rw [hcc, readCallConvArgs_sysv6, readCallConvArgs_sysv6,
      hregCall .rdi (by decide) (by decide), hregCall .rsi (by decide) (by decide),
      hregCall .rdx (by decide) (by decide), hregCall .rcx (by decide) (by decide),
      hregCall .r8 (by decide) (by decide), hregCall .r9 (by decide) (by decide)]
  have hCallee := hlibc rbCall (base + 0x1f#64) (cap - 0x30) hAlignCall rfl (by omega)
  have hspCall : rbCall.readReg64 .rsp = rspCall := readReg64_writeReg64_self_sa _ _ _
  rw [hspCall, hArgsEq, hcc, readCallConvArgs_sysv6] at hCallee
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (((ctx ∗ tlsRes spec.tls ∗ x86V4Arch.ditInv spec.lm ∗ X86.regsOwn rbCall ∗
          X86.retSlot rspCall (base + 0x1f#64) ∗ X86.stackBytes rspCall (cap - 0x30) ∗
          spec.spec.pre [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
            .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
            .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)]) ∗
          (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗
           X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp))) ∗ _))
        (X86.sepConj_elim_left _ _)) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame
      (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗
        X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp)) hCallee)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun rb8 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rbCall rb8⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres8 => ?_
  have hsp8 : rb8.readReg64 .rsp = rsp1 := by
    have h := hpres8.1; rw [hspCall] at h; rw [h]; exact bv64_sub30_add8 rsp
  have hdf8 : rb8.rflags.df = false := hpres8.2.1
  -- Reclaim call slot `rspCall` back to `ptsToUninit`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rspCall (base + 0x1f#64) ∗ _)) ?_
  refine reclaim_retSlot_sa ?_
  -- 1f: add $0x20, %rsp; 23: pop %rbp; 24: ret
  have hadd : rb8.readReg64 .rsp + 0x20#64 = rsp - 8#64 := by
    rw [hsp8]; exact bv64_sub28_add20 rsp
  refine step_bind hc1f (step_add_reg64_imm_eq (rb := rb8) (r := .rsp) (imm := 0x20#64) (res := rsp - 8#64)
    (hext _) (by decide) (by decide) rfl (bv64_add2_sa _ _ _ _ rfl) hadd) (by sep_perm) ?_
  let rb9 := (rb8.writeReg64 .rsp (rsp - 8#64)).setRFlags
    (computeAdd .Q64 (rb8.readReg64 .rsp) 0x20#64 false rb8.rflags.df).2
  let rb10 := (rb9.writeReg64 .rsp rsp).writeReg64 .rbp (rb.readReg64 .rbp)
  have hsp9 : rb9.readReg64 .rsp = rsp - 8#64 := by
    dsimp only [rb9]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_self_sa]
  refine step_bind hc23 (step_pop_reg64_eq (rb := rb9) (rb' := rb10) (dst := .rbp) (q := .full)
    (v := rb.readReg64 .rbp) (curRsp := rsp - 8#64) (newRsp := rsp)
    (hext _) (by decide) (by decide) decode_pop_rbp (bv64_add2_sa _ _ _ _ rfl)
    hsp9 (bv64_sub8_add8_sa rsp) rfl) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗ _)) ?_
  refine reclaim_ptsToU64_sa ?_
  -- Join stack before `ret`
  have hstkJoin :
      (X86.stackBytes rspCall (cap - 0x30) ∗ X86.ptsToUninit rspCall 8 ∗
        X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToUninit (rsp - 8#64) 8) ⊢ X86.stackBytes rsp cap := by
    have ha1 := X86.ptsToUninit_add (addr := rspCall) (n := 8) (m := 0x28) (by decide)
    have ha2 := X86.ptsToUninit_add (addr := rsp1) (n := 0x20) (m := 8) (by decide)
    rw [show rspCall + 8#64 = rsp1 from bv64_sub30_add8 rsp] at ha1
    rw [show rsp1 + 0x20#64 = rsp - 8#64 from bv64_sub28_add20 rsp] at ha2
    have hjoin := X86.stackBytes_join_entails (rsp := rsp) (frame := 0x30) (cap := cap) (by omega)
      (Nat.le_trans hcapRsp (Nat.le_of_lt rsp.isLt))
    refine X86.Entails.trans ?_ hjoin
    rw [show (0x30 : Nat) = 8 + 0x28 from rfl, ha1, show (0x28 : Nat) = 0x20 + 8 from rfl, ha2]
    sep_perm
  let rbOut := rb10.writeReg64 .rsp (rsp + 8#64)
  have hregOut : ∀ r : Reg64, r ≠ .rsp → r ≠ .rbp → rbOut.readReg64 r = rb8.readReg64 r := by
    intro r h1 h2
    dsimp only [rbOut, rb10, rb9]
    rw [readReg64_writeReg64_ne_sa _ h1, readReg64_writeReg64_ne_sa _ h2,
      readReg64_writeReg64_ne_sa _ h1, readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ h1]
  have hcal8 : ∀ r : Reg64, r ≠ .rsp → r ≠ .rax → r ≠ .rbp → X86Loc.gpr r ∈ sysv6Cc.preservedLocs →
      rbOut.readReg64 r = rb.readReg64 r := by
    intro r h1 h2 h3 hmem
    rw [hregOut r h1 h3]
    have h := hpres8.2.2 (X86Loc.gpr r) hmem
    change Val.int .w64 (rb8.readReg64 r) = Val.int .w64 (rbCall.readReg64 r) at h
    exact (eq_of_heq (Val.int.inj h).2).trans (hregCall r h1 h2)
  have hspOut : rbOut.readReg64 .rsp = rsp + 8#64 := readReg64_writeReg64_self_sa _ _ _
  have hbpOut : rbOut.readReg64 .rbp = rb.readReg64 .rbp := by
    dsimp only [rbOut, rb10]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
  have hdfOut : rbOut.rflags.df = rb.rflags.df := by
    dsimp only [rbOut, rb10, rb9]
    rw [rflags_writeReg64_sa, rflags_writeReg64_sa, rflags_writeReg64_sa,
      rflags_setRFlags_sa, df_computeAdd_Q64_sa]
    exact hdf8.trans hdf.symm
  have hpresOut : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved hspOut hdfOut
      (hcal8 .rbx (by decide) (by decide) (by decide) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]))
      hbpOut
      (hcal8 .r12 (by decide) (by decide) (by decide) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]))
      (hcal8 .r13 (by decide) (by decide) (by decide) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]))
      (hcal8 .r14 (by decide) (by decide) (by decide) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]))
      (hcal8 .r15 (by decide) (by decide) (by decide) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]))
  have hretsEq : readCallConvRets sysv6Cc rbOut = readCallConvRets sysv6Cc rb8 := by
    rw [readCallConvRets_sysv6, readCallConvRets_sysv6, hregOut .rax (by decide) (by decide)]
  rw [← hretsEq]
  have hs24 : X86.Reaches cfg (base + 0x24#64)
      (X86.codeAt (base + 0x24#64) [0xc3#8] ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x24#64) (retAddr := retAddr) (rb := rb10)
      (q := .full) (hext _)
    dsimp only [X86.retSlot]
    have hsp10 : rb10.readReg64 .rsp = rsp := by
      dsimp only [rb10]; rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
    rw [hsp10] at h; exact h
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.stackBytes rspCall (cap - 0x30) ∗ X86.ptsToUninit rspCall 8 ∗
          X86.ptsToUninit rsp1 0x20 ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗
         (X86.codeAt base slice ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr ∗
          spec.spec.post [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
            .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
            .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)]
            (readCallConvRets sysv6Cc rbOut)) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ hstkJoin)
          (X86.Entails.trans (by sep_perm : _ ⊢
            (((X86.codeAt base slice ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr) ∗
              (X86.stackBytes rsp cap ∗
               spec.spec.post [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
                 .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
                 .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)]
                 (readCallConvRets sysv6Cc rbOut))) ∗ _))
            (X86.sepConj_elim_left _ _)))) ?_
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.stackBytes rsp cap ∗
        spec.spec.post [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
          .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
          .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)]
          (readCallConvRets sysv6Cc rbOut))
      (step_with_code hc24 hs24))
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hpresOut X86.Entails.rfl) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
      ((⌜pc' = retAddr⌝ ∗
        (⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes rsp cap ∗
          spec.spec.post [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
            .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
            .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)]
            (readCallConvRets sysv6Cc rbOut))) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut))
  exact X86.Entails.rfl

/-- Verified `__sigaction`/`sigaction(sig, NULL, NULL)`. -/
theorem sigaction_query_null_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigactionAtomId)
      (sigactionCodeBundle pl) { libcSigactionQueryNullFnSpec with stackNeed := 192 } :=
  sigaction_valid_of_libc rfl hpl rfl (Nat.le_refl _)
    (fun args => by
      dsimp only [libcSigactionQueryNullFnSpec]
      split
      · exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm)
          (X86.pure_sepConj_elim_left fun h =>
            X86.pure_sepConj_intro_left h.1
              (X86.Entails.trans (X86.pure_sepConj_intro_left h X86.Entails.rfl)
                (X86.Entails.of_eq (X86.sepConj_emp _))))
      · exact pure_false_entails _)
    (libc_sigaction_query_null_fnSpecAt hpl)

/-- Verified `__sigaction`/`sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices. -/
theorem sigaction_query_old_uninit_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl) (oldPtr : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigactionAtomId)
      (sigactionCodeBundle pl) { libcSigactionQueryOldUninitFnSpec oldPtr with stackNeed := 192 } :=
  sigaction_valid_of_libc rfl hpl rfl (Nat.le_refl _)
    (fun args => by
      dsimp only [libcSigactionQueryOldUninitFnSpec]
      split
      · exact X86.pure_sepConj_elim_left fun h =>
          X86.pure_sepConj_intro_left h.1 (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      · exact pure_false_entails _)
    (libc_sigaction_query_old_uninit_fnSpecAt hpl oldPtr)

/-- Verified `__sigaction`/`sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices under `sigActionsOwn`. -/
theorem sigaction_query_old_own_uninit_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl) (oldPtr : BitVec 64)
    (acts : BitVec 32 → AsmCore.SigAction) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigactionAtomId)
      (sigactionCodeBundle pl) { libcSigactionQueryOldOwnUninitFnSpec oldPtr acts with stackNeed := 192 } :=
  sigaction_valid_of_libc rfl hpl rfl (Nat.le_refl _)
    (fun args => by
      dsimp only [libcSigactionQueryOldOwnUninitFnSpec]
      split
      · exact X86.pure_sepConj_elim_left fun h =>
          X86.pure_sepConj_intro_left h.1 (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      · exact pure_false_entails _)
    (libc_sigaction_query_old_own_uninit_fnSpecAt hpl oldPtr acts)

/-- Verified `__sigaction`/`sigaction(sig, NULL, oldact)` overwriting a 152-byte `oldBs`. -/
theorem sigaction_query_old_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl) (oldPtr : BitVec 64) (oldBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigactionAtomId)
      (sigactionCodeBundle pl) { libcSigactionQueryOldFnSpec oldPtr oldBs with stackNeed := 192 } :=
  sigaction_valid_of_libc rfl hpl rfl (Nat.le_refl _)
    (fun args => by
      dsimp only [libcSigactionQueryOldFnSpec]
      split
      · exact X86.pure_sepConj_elim_left fun h =>
          X86.pure_sepConj_intro_left h.1 (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      · exact pure_false_entails _)
    (libc_sigaction_query_old_fnSpecAt hpl oldPtr oldBs)

/-- Verified `__sigaction`/`sigaction(sig, act, NULL)`. -/
theorem sigaction_set_null_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction)
    (actPtr : BitVec 64) (actBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigactionAtomId)
      (sigactionCodeBundle pl)
      { libcSigactionSetNullFnSpec pl dqThr dqAct thrByte acts actPtr actBs with stackNeed := 192 } :=
  sigaction_valid_of_libc rfl hpl rfl (Nat.le_refl _)
    (fun args => by
      dsimp only [libcSigactionSetNullFnSpec]
      split
      · exact X86.pure_sepConj_elim_left fun h =>
          X86.pure_sepConj_intro_left h.2.2.2.2.2.1 (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      · exact pure_false_entails _)
    (libc_sigaction_set_null_fnSpecAt hpl dqThr dqAct thrByte acts actPtr actBs)

/-- Verified `__sigaction`/`sigaction(sig, act, oldact)` into uninitialized `oldact` slices. -/
theorem sigaction_set_old_uninit_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction)
    (actPtr oldPtr : BitVec 64) (actBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigactionAtomId)
      (sigactionCodeBundle pl)
      { libcSigactionSetOldUninitFnSpec pl dqThr dqAct thrByte acts actPtr oldPtr actBs with stackNeed := 192 } :=
  sigaction_valid_of_libc rfl hpl rfl (Nat.le_refl _)
    (fun args => by
      dsimp only [libcSigactionSetOldUninitFnSpec]
      split
      · exact X86.pure_sepConj_elim_left fun h =>
          X86.pure_sepConj_intro_left h.2.2.2.2.2.2.2.1 (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      · exact pure_false_entails _)
    (libc_sigaction_set_old_uninit_fnSpecAt hpl dqThr dqAct thrByte acts actPtr oldPtr actBs)

/-- Verified `__sigaction`/`sigaction(sig, act, oldact)` overwriting a 152-byte `oldBs`. -/
theorem sigaction_set_old_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction)
    (actPtr oldPtr : BitVec 64) (actBs oldBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sigactionAtomId)
      (sigactionCodeBundle pl)
      { libcSigactionSetOldFnSpec pl dqThr dqAct thrByte acts actPtr oldPtr actBs oldBs with stackNeed := 192 } :=
  sigaction_valid_of_libc rfl hpl rfl (Nat.le_refl _)
    (fun args => by
      dsimp only [libcSigactionSetOldFnSpec]
      split
      · exact X86.pure_sepConj_elim_left fun h =>
          X86.pure_sepConj_intro_left h.2.2.2.2.2.2.2.2.1 (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      · exact pure_false_entails _)
    (libc_sigaction_set_old_fnSpecAt hpl dqThr dqAct thrByte acts actPtr oldPtr actBs oldBs)

/-! ## 7. `signal` / `__sysv_signal` / `bsd_signal` (`sysv_signalAtom`, `stackNeed := 544`) -/

/-- Contract for `signal(signum, handler)` (`stackNeed := 544`), returning the previous
    disposition `(acts (sig.truncate 32)).handler` in `rax` and updating `sigActionsOwn`. -/
@[expose] def signalFnSpec (pl : LinkPlacement) (dqThr : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → AsmCore.SigAction) : FnSpec where
  cc := sysv6Cc
  stackNeed := 544
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sig :: .int .w64 handler :: _ =>
            ⌜ValidMuslSignum (sig.truncate 32) ∧
              (handler = AsmCore.SIG_DFL ∨
               handler = AsmCore.SIG_IGN ∨
               sig.truncate 32 = AsmCore.LINUX_SIGSEGV ∨
               sig.truncate 32 = AsmCore.LINUX_SIGBUS)⌝ ∗
            X86.sigActionsOwn acts ∗
            X86.sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | .int .w64 sig :: _ =>
            ⌜rets = [.int .w64 (acts (sig.truncate 32)).handler]⌝ ∗
            (∃ₛ newSa : AsmCore.SigAction,
              X86.sigActionsOwn (AtomSep.updateSigActions acts (sig.truncate 32) newSa)) ∗
            X86.sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
        | _ => ⌜False⌝ }

end -- public section

private theorem sysv_signal_relocs_eq :
    sysv_signalAtom.relocs = [
      { offset := 0x3e, kind := .plt32, target := .sym "__sigaction" false, addend := (-4) }] := by
  decide +kernel

private theorem sysv_signal_notTls (r : RelocSite) : notTlsPaired sysv_signalAtom.relocs r := by
  intro r1 hr1; rw [sysv_signal_relocs_eq] at hr1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; subst hr1
  exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

private theorem sysv_signal_len : sysv_signalAtom.bytes.length = 88 := by decide +kernel

private theorem sysv_signal_chunk_00 :
    sliceHasNoReloc sysv_signalAtom.relocs 0 0x3d = true ∧
    (sysv_signalAtom.bytes.drop 0).take 0x3d =
      [0x48#8, 0x81#8, 0xec#8, 0x48#8, 0x01#8, 0x00#8, 0x00#8,
       0x41#8, 0x89#8, 0xf8#8,
       0x31#8, 0xc0#8,
       0xb9#8, 0x12#8, 0x00#8, 0x00#8, 0x00#8,
       0x48#8, 0x8d#8, 0xbc#8, 0x24#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8,
       0x48#8, 0x89#8, 0xb4#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8,
       0x48#8, 0x89#8, 0xe2#8,
       0x48#8, 0x8d#8, 0xb4#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8,
       0xf3#8, 0x48#8, 0xab#8,
       0x44#8, 0x89#8, 0xc7#8,
       0xc7#8, 0x84#8, 0x24#8, 0x28#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x10#8] :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem sysv_signal_chunk_42 :
    sliceHasNoReloc sysv_signalAtom.relocs 0x42 0x15 = true ∧
    (sysv_signalAtom.bytes.drop 0x42).take 0x15 =
      [0x85#8, 0xc0#8,
       0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
       0x48#8, 0x0f#8, 0x49#8, 0x04#8, 0x24#8,
       0x48#8, 0x81#8, 0xc4#8, 0x48#8, 0x01#8, 0x00#8, 0x00#8] :=
  ⟨by decide +kernel, by decide +kernel⟩

private def signalActBytesX86 (handler : BitVec 64) : List (BitVec 8) :=
  AsmCore.leBytes64 handler ++ List.replicate 128 0#8 ++
    AsmCore.leBytes32 0x10000000#32 ++ List.replicate 12 0#8

private theorem length_signalActBytesX86 (handler : BitVec 64) :
    (signalActBytesX86 handler).length = 152 := by
  unfold signalActBytesX86
  have h8 : (AsmCore.leBytes64 handler).length = 8 := rfl
  have h4 : (AsmCore.leBytes32 0x10000000#32).length = 4 := rfl
  simp only [List.length_append, List.length_replicate, h8, h4]

private theorem ValidMuslSigactionSet.of_signalX86 {signum : BitVec 32} {handler : BitVec 64}
    (hsig : ValidMuslSignum signum)
    (hdisp : handler = AsmCore.SIG_DFL ∨ handler = AsmCore.SIG_IGN ∨
      signum = AsmCore.LINUX_SIGSEGV ∨ signum = AsmCore.LINUX_SIGBUS) :
    ValidMuslSigactionSet signum (signalActBytesX86 handler) := by
  refine ⟨length_signalActBytesX86 handler, hsig, ?_⟩
  have hw0 : AsmCore.word64OfBytesLE (signalActBytesX86 handler) 0 = handler := by
    unfold signalActBytesX86
    simp only [List.append_assoc, word64OfBytesLE_append_leBytes64_zero_sa]
  rw [hw0]; exact hdisp

/-- Opaque-frame setup core for `signal` (`0x00..0x3d` call to `__sigaction`): only 6 atoms in goal. -/
private theorem signal_setup_core {cfg : RunCfg} {base : BitVec 64} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice sysv_signalAtom pl slice = true)
    (hpl : MuslRustX86SigactionPlacement pl)
    (hdf : rb.rflags.df = false)
    (h148 : 0x148 ≤ (rb.readReg64 .rsp).toNat)
    (hcont : ∀ (rbCall : X86Regs),
      let sig := rb.readReg64 .rdi
      let handler := rb.readReg64 .rsi
      let rsp := rb.readReg64 .rsp
      let rsp1 := rsp - 0x148#64
      let rspCall := rsp - 0x150#64
      rbCall.readReg64 .rdi = (sig.truncate 32).zeroExtend 64 →
      rbCall.readReg64 .rsi = rsp1 + 0xa0#64 →
      rbCall.readReg64 .rdx = rsp1 →
      rbCall.readReg64 .rsp = rspCall →
      rbCall.rflags.df = false →
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rbCall.readReg64 r = rb.readReg64 r) →
      X86.Reaches cfg (pl.atomAddr sigactionAtomId)
        (X86.codeAt base slice ∗ X86.regsOwn rbCall ∗
          X86.retSlot rspCall (base + 0x42#64) ∗
          X86.ptsTo (rsp1 + 0xa0#64) .full (signalActBytesX86 handler) ∗ F) post) :
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 0x148#64
    let rspCall := rsp - 0x150#64
    base = pl.atomAddr sysv_signalAtomId →
    X86.Reaches cfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToUninit (rsp1 + 0xa0#64) 8 ∗
        X86.ptsToUninit (rsp1 + 0xa8#64) 144 ∗
        X86.ptsToUninit rspCall 8 ∗ F) post := by
  intro rsp rsp1 rspCall hbase
  subst hbase
  let sig := rb.readReg64 .rdi
  let handler := rb.readReg64 .rsi
  have hlen : slice.length = 88 := by rw [(codeAtomRealizesSlice_bounds hreal).1, sysv_signal_len]
  have hch00 : X86.codeAt (pl.atomAddr sysv_signalAtomId) slice ⊢
      X86.codeAt (pl.atomAddr sysv_signalAtomId + BitVec.ofNat 64 0) _ :=
    codeAt_atom_noReloc_eq hreal sysv_signal_chunk_00.1 (by rw [sysv_signal_len]; decide) sysv_signal_chunk_00.2
  have hc00 : X86.codeAt (pl.atomAddr sysv_signalAtomId) slice ⊢
      X86.codeAt (pl.atomAddr sysv_signalAtomId) [0x48#8, 0x81#8, 0xec#8, 0x48#8, 0x01#8, 0x00#8, 0x00#8] := by
    have h := codeAt_from_chunk hch00 (relOff := 0) (len := 7) (sub := [0x48#8, 0x81#8, 0xec#8, 0x48#8, 0x01#8, 0x00#8, 0x00#8]) (off64 := 0#64) (by decide) (by decide) rfl rfl
    rw [BitVec.add_zero] at h; exact h
  have hc07 := codeAt_from_chunk hch00 (relOff := 7) (len := 3) (sub := [0x41#8, 0x89#8, 0xf8#8]) (off64 := 7#64) (by decide) (by decide) rfl rfl
  have hc0a := codeAt_from_chunk hch00 (relOff := 10) (len := 2) (sub := [0x31#8, 0xc0#8]) (off64 := 0x0a#64) (by decide) (by decide) rfl rfl
  have hc0c := codeAt_from_chunk hch00 (relOff := 12) (len := 5) (sub := [0xb9#8, 0x12#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x0c#64) (by decide) (by decide) rfl rfl
  have hc11 := codeAt_from_chunk hch00 (relOff := 17) (len := 8) (sub := [0x48#8, 0x8d#8, 0xbc#8, 0x24#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x11#64) (by decide) (by decide) rfl rfl
  have hc19 := codeAt_from_chunk hch00 (relOff := 25) (len := 8) (sub := [0x48#8, 0x89#8, 0xb4#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x19#64) (by decide) (by decide) rfl rfl
  have hc21 := codeAt_from_chunk hch00 (relOff := 33) (len := 3) (sub := [0x48#8, 0x89#8, 0xe2#8]) (off64 := 0x21#64) (by decide) (by decide) rfl rfl
  have hc24 := codeAt_from_chunk hch00 (relOff := 36) (len := 8) (sub := [0x48#8, 0x8d#8, 0xb4#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8]) (off64 := 0x24#64) (by decide) (by decide) rfl rfl
  have hc2c := codeAt_from_chunk hch00 (relOff := 44) (len := 3) (sub := [0xf3#8, 0x48#8, 0xab#8]) (off64 := 0x2c#64) (by decide) (by decide) rfl rfl
  have hc2f := codeAt_from_chunk hch00 (relOff := 47) (len := 3) (sub := [0x44#8, 0x89#8, 0xc7#8]) (off64 := 0x2f#64) (by decide) (by decide) rfl rfl
  have hc32 := codeAt_from_chunk hch00 (relOff := 50) (len := 11) (sub := [0xc7#8, 0x84#8, 0x24#8, 0x28#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x10#8]) (off64 := 0x32#64) (by decide) (by decide) rfl rfl
  have hTgtSig : (pl.atomAddr sysv_signalAtomId + 0x42#64) + (X86.Obj.word32OfBytesLE slice 0x3e).signExtend 64 =
      pl.atomAddr sigactionAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x3e, kind := .plt32, target := .sym "__sigaction" false, addend := (-4) })
      (by rw [sysv_signal_relocs_eq]; decide) (Or.inr rfl) (sysv_signal_notTls _) hpl.hSigactionDef 0x42
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__sigaction" + 0#64 = _
    rw [BitVec.add_zero, hpl.hSigactionAddr]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 0x3e) (by omega)
  have hc3d : X86.codeAt (pl.atomAddr sysv_signalAtomId) slice ⊢
      X86.codeAt (pl.atomAddr sysv_signalAtomId + 0x3d#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 0x3d) (len := 5) (by rw [sysv_signal_len]; decide)
    have hop : (slice.drop 0x3d).take 1 = [0xe8#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x3d) (len := 1) (by decide)]; decide
    rw [list_take_split slice 0x3d 1 4, hop, hCBs] at h; exact h
  -- Materialize the 144-byte `rep stosq` target at `rsp1 + 0xa8`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToUninit (rsp1 + 0xa8#64) 144 ∗ _)) ?_
  refine X86.Reaches.materialize_uninit (rsp1 + 0xa8#64) 144 fun stosOld hstosLen => ?_
  -- 00: sub $0x148, %rsp; 07: mov %edi, %r8d; 0a: xor %eax, %eax; 0c: mov $0x12, %ecx
  let rb1 := (rb.writeReg64 .rsp rsp1).setRFlags (computeSub .Q64 (rb.readReg64 .rsp) 0x148#64 false rb.rflags.df).2
  refine step_bind hc00 (step_sub_reg64_imm_eq (rb := rb) (r := .rsp) (imm := 0x148#64) (res := rsp1)
    (hext _) (by decide) (by decide) rfl rfl rfl) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .r8 ((sig.truncate 32).zeroExtend 64)
  have hrb2_eq : rb1.writeReg64 .r8 (((rb1.readReg64 .rdi).truncate 32).zeroExtend 64) = rb2 := by
    dsimp only [rb2, rb1, sig]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide)]
  refine step_bind hc07 (step_mov_reg32_reg32_eq (rb := rb1) (rb' := rb2) (dst := .r8) (src := .rdi)
    (hext _) (by decide) (by decide) rfl (bv64_add2_sa _ _ _ _ rfl) hrb2_eq) (by sep_perm) ?_
  have hs0a := step_xor_reg32_self (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x0a#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb2) (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hc0a (by
      dsimp only [List.length_cons, List.length_nil] at hs0a
      rw [bv64_add2_sa _ _ _ _ rfl] at hs0a; exact hs0a) (by sep_perm)
    fun rb3 hag3 => ?_
  have hreg3 : ∀ r, rb3.readReg64 r = (rb2.writeReg64 .rax 0#64).readReg64 r := fun r => agreeExcept_af_regs hag3 r
  have hdf3 : rb3.rflags.df = false := hag3.2.2.1.2.2.2.2.2.2.symm.trans hdf
  have hsp3 : rb3.readReg64 .rsp = rsp1 := by
    rw [hreg3 .rsp, readReg64_writeReg64_ne_sa _ (by decide)]
    dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_setRFlags_sa, readReg64_writeReg64_self_sa]
  have hsi3 : rb3.readReg64 .rsi = handler := by
    rw [hreg3 .rsi, readReg64_writeReg64_ne_sa _ (by decide)]
    dsimp only [rb2, rb1, handler]; rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide)]
  have hr8_3 : rb3.readReg64 .r8 = (sig.truncate 32).zeroExtend 64 := by
    rw [hreg3 .r8, readReg64_writeReg64_ne_sa _ (by decide)]
    dsimp only [rb2]; rw [readReg64_writeReg64_self_sa]
  have hax3 : rb3.readReg64 .rax = 0#64 := (hreg3 .rax).trans (readReg64_writeReg64_self_sa _ _ _)
  let rb4 := rb3.writeReg64 .rcx 18#64
  refine step_bind hc0c (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x0c#64) (imm := 0x12#64)
        (bs := [0xb9#8, 0x12#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rb3)
        (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  -- 11: lea 0xa8(%rsp), %rdi; 19: mov %rsi, 0xa0(%rsp); 21: mov %rsp, %rdx; 24: lea 0xa0(%rsp), %rsi
  let rb5 := rb4.writeReg64 .rdi (rsp1 + 0xa8#64)
  refine step_bind hc11 (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x11#64) (disp := 0xa8#64)
        (bs := [0x48#8, 0x8d#8, 0xbc#8, 0x24#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8])
        (dst := .rdi) (base := .rsp) (rb := rb4) (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      have hsp' : rb4.readReg64 .rsp = rsp1 := (readReg64_writeReg64_ne_sa _ (by decide) _).trans hsp3
      rw [hsp', bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  have hsp5 : rb5.readReg64 .rsp = rsp1 :=
    (readReg64_writeReg64_ne_sa _ (by decide) _).trans ((readReg64_writeReg64_ne_sa _ (by decide) _).trans hsp3)
  refine step_bind hc19 (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x19#64) (disp := 0xa0#64)
        (bs := [0x48#8, 0x89#8, 0xb4#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8])
        (base := .rsp) (src := .rsi) (rb := rb5) (hext _) (by decide) (by decide) rfl
      have hsi' : rb5.readReg64 .rsi = handler :=
        (readReg64_writeReg64_ne_sa _ (by decide) _).trans ((readReg64_writeReg64_ne_sa _ (by decide) _).trans hsi3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hsp5, hsi', bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rdx rsp1
  refine step_bind hc21 (step_mov64_eq (rb := rb5) (rb' := rb6) (dst := .rdx) (src := .rsp)
    (hext _) (by decide) (by decide) rfl (bv64_add2_sa _ _ _ _ rfl) hsp5 rfl) (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rsi (rsp1 + 0xa0#64)
  refine step_bind hc24 (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x24#64) (disp := 0xa0#64)
        (bs := [0x48#8, 0x8d#8, 0xb4#8, 0x24#8, 0xa0#8, 0x00#8, 0x00#8, 0x00#8])
        (dst := .rsi) (base := .rsp) (rb := rb6) (hext _) (by decide) (by decide) rfl
      have hsp' : rb6.readReg64 .rsp = rsp1 := (readReg64_writeReg64_ne_sa _ (by decide) _).trans hsp5
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hsp', bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  -- 2c: rep stosq (18 qwords = 144 bytes zeroed at `rsp1 + 0xa8`)
  have hlimA8 : (rsp1 + 0xa8#64).toNat + 18 * 8 ≤ 2 ^ 64 :=
    rsp_sub_add_bound (d := 0x148) (a := 0xa8) (m := 144) h148 (by decide) (by decide)
  have h7_3 : ∀ r : Reg64, r ≠ .rsi → r ≠ .rdx → r ≠ .rdi → r ≠ .rcx → rb7.readReg64 r = rb3.readReg64 r := by
    intro r h1 h2 h3 h4
    dsimp only [rb7, rb6, rb5, rb4]
    rw [readReg64_writeReg64_ne_sa _ h1, readReg64_writeReg64_ne_sa _ h2,
      readReg64_writeReg64_ne_sa _ h3, readReg64_writeReg64_ne_sa _ h4]
  have hrcx7 : rb7.readReg64 .rcx = BitVec.ofNat 64 18 := by
    dsimp only [rb7, rb6, rb5, rb4]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa]
  have hrdi7 : rb7.readReg64 .rdi = rsp1 + 0xa8#64 := by
    dsimp only [rb7, rb6, rb5]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_self_sa]
  have hs2c := rep_stosq_zero_loop (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x2c#64) (hext _) 18 rb7 stosOld
    (by decide) (by decide) hstosLen
    ((h7_3 .rax (by decide) (by decide) (by decide) (by decide)).trans hax3) hrcx7 hdf3 (by rw [hrdi7]; exact hlimA8)
  rw [hrdi7, bv64_add2_sa _ _ _ _ rfl] at hs2c
  let rb8 := (rb7.writeReg64 .rdi (rsp1 + 0xa8#64 + BitVec.ofNat 64 144)).writeReg64 .rcx 0#64
  refine step_bind hc2c hs2c (by sep_perm) ?_
  -- 2f: mov %r8d, %edi
  let rb9 := rb8.writeReg64 .rdi ((sig.truncate 32).zeroExtend 64)
  have hrb9_eq : rb8.writeReg64 .rdi (((rb8.readReg64 .r8).truncate 32).zeroExtend 64) = rb9 := by
    have hr8_8 : rb8.readReg64 .r8 = (sig.truncate 32).zeroExtend 64 := by
      dsimp only [rb8]
      rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
        h7_3 .r8 (by decide) (by decide) (by decide) (by decide), hr8_3]
    dsimp only [rb9]; rw [hr8_8, truncate32_zeroExtend64]
  refine step_bind hc2f (step_mov_reg32_reg32_eq (rb := rb8) (rb' := rb9) (dst := .rdi) (src := .r8)
    (hext _) (by decide) (by decide) rfl (bv64_add2_sa _ _ _ _ rfl) hrb9_eq) (by sep_perm) ?_
  -- Split `List.replicate 144 0#8` at `rsp1 + 0xa8` into `128 + 4 + 12` to store `0x10000000` at `rsp1 + 0x128`
  have hspRep : X86.ptsTo (rsp1 + 0xa8#64) .full (List.replicate 144 0#8) =
      X86.ptsTo (rsp1 + 0xa8#64) .full (List.replicate 128 0#8) ∗
      X86.ptsToU32 (rsp1 + 0x128#64) .full 0#32 ∗
      X86.ptsTo (rsp1 + 0x12c#64) .full (List.replicate 12 0#8) := by
    have h1 := X86.ptsTo_append (addr := rsp1 + 0xa8#64) (q := .full)
      (bs1 := List.replicate 128 (0#8 : BitVec 8)) (bs2 := List.replicate 16 (0#8 : BitVec 8))
      (by simp only [List.length_replicate]; omega)
    have h2 := X86.ptsTo_append (addr := rsp1 + 0x128#64) (q := .full)
      (bs1 := List.replicate 4 (0#8 : BitVec 8)) (bs2 := List.replicate 12 (0#8 : BitVec 8))
      (by simp only [List.length_replicate]; decide)
    have hrep144 : List.replicate 128 (0#8 : BitVec 8) ++ List.replicate 16 0#8 = List.replicate 144 0#8 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with h | h <;> exact List.eq_of_mem_replicate h
    have hrep16 : List.replicate 4 (0#8 : BitVec 8) ++ List.replicate 12 0#8 = List.replicate 16 0#8 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with h | h <;> exact List.eq_of_mem_replicate h
    rw [hrep144, List.length_replicate, bv64_add2_sa rsp1 0xa8#64 (BitVec.ofNat 64 128) 0x128#64 rfl] at h1
    rw [hrep16, List.length_replicate, bv64_add2_sa rsp1 0x128#64 4#64 0x12c#64 rfl] at h2
    dsimp only [X86.ptsToU32]; rw [show AsmCore.leBytes32 0#32 = List.replicate 4 0#8 from rfl, h1, h2]
  rw [hspRep]
  -- 32: movl $0x10000000, 0x128(%rsp)
  have hsp9 : rb9.readReg64 .rsp = rsp1 := by
    dsimp only [rb9, rb8]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
      readReg64_writeReg64_ne_sa _ (by decide), h7_3 .rsp (by decide) (by decide) (by decide) (by decide), hsp3]
  refine step_bind hc32 (by
      have h := step_mov_mem32_imm_ptsTo (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x32#64) (disp := 0x128#64)
        (imm := 0x10000000#64)
        (bs := [0xc7#8, 0x84#8, 0x24#8, 0x28#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x10#8])
        (base := .rsp) (rb := rb9) (vOld := 0#32) (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hsp9, bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  -- Join `signalActBytesX86 handler` at `rsp1 + 0xa0`
  have hjoinAct :
      (X86.ptsToU64 (rsp1 + 0xa0#64) .full handler ∗
        X86.ptsTo (rsp1 + 0xa8#64) .full (List.replicate 128 0#8) ∗
        X86.ptsToU32 (rsp1 + 0x128#64) .full 0x10000000#32 ∗
        X86.ptsTo (rsp1 + 0x12c#64) .full (List.replicate 12 0#8)) =
      X86.ptsTo (rsp1 + 0xa0#64) .full (signalActBytesX86 handler) := by
    symm; unfold signalActBytesX86; dsimp only [X86.ptsToU64, X86.ptsToU32]
    simp only [List.append_assoc]
    have h8 : (AsmCore.leBytes64 handler).length = 8 := rfl
    have h4 : (AsmCore.leBytes32 0x10000000#32).length = 4 := rfl
    have h1 := X86.ptsTo_append (addr := rsp1 + 0xa0#64) (q := .full)
      (bs1 := AsmCore.leBytes64 handler)
      (bs2 := List.replicate 128 0#8 ++ (AsmCore.leBytes32 0x10000000#32 ++ List.replicate 12 0#8))
      (by simp only [List.length_append, List.length_replicate, h8, h4]; decide)
    have h2 := X86.ptsTo_append (addr := rsp1 + 0xa8#64) (q := .full)
      (bs1 := List.replicate 128 0#8)
      (bs2 := AsmCore.leBytes32 0x10000000#32 ++ List.replicate 12 0#8)
      (by simp only [List.length_append, List.length_replicate, h4]; decide)
    have h3 := X86.ptsTo_append (addr := rsp1 + 0x128#64) (q := .full)
      (bs1 := AsmCore.leBytes32 0x10000000#32) (bs2 := List.replicate 12 0#8)
      (by simp only [List.length_replicate, h4]; decide)
    rw [h8, bv64_add2_sa rsp1 0xa0#64 8#64 0xa8#64 rfl] at h1
    rw [List.length_replicate, bv64_add2_sa rsp1 0xa8#64 (BitVec.ofNat 64 128) 0x128#64 rfl] at h2
    rw [h4, bv64_add2_sa rsp1 0x128#64 4#64 0x12c#64 rfl] at h3
    rw [h1, h2, h3]
  -- 3d: call __sigaction(sig, rsp1+0xa0, rsp1)
  let rbCall := rb9.writeReg64 .rsp rspCall
  have hs3d : X86.Reaches cfg (pl.atomAddr sysv_signalAtomId + 0x3d#64)
      (X86.codeAt (pl.atomAddr sysv_signalAtomId + 0x3d#64) [0xe8#8, c0, c1, c2, c3] ∗
        X86.regsOwn rb9 ∗ X86.ptsToUninit rspCall 8)
      (fun pc' => ⌜pc' = pl.atomAddr sigactionAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (pl.atomAddr sysv_signalAtomId + 0x42#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x3d#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb9) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp' : rb9.readReg64 .rsp - 8#64 = rspCall := by
      rw [hsp9]; exact bv64_sub_sub_sa rsp 0x148#64 8#64 0x150#64 rfl
    have hpc42 : pl.atomAddr sysv_signalAtomId + 0x3d#64 + BitVec.ofNat 64 5 =
        pl.atomAddr sysv_signalAtomId + 0x42#64 := bv64_add2_sa _ _ _ _ rfl
    rw [hsp', hCW, hpc42, hTgtSig] at h
    exact (show X86.Reaches cfg (pl.atomAddr sysv_signalAtomId + 0x3d#64) _
      (fun pc' => ⌜pc' = pl.atomAddr sigactionAtomId⌝ ∗ X86.regsOwn rbCall ∗
        X86.retSlot rspCall (pl.atomAddr sysv_signalAtomId + 0x42#64)) from h)
  refine step_bind hc3d hs3d (by sep_perm) ?_
  have hcalCall : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rbCall.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hne : r ≠ .rsp ∧ r ≠ .rdi ∧ r ≠ .rcx ∧ r ≠ .rsi ∧ r ≠ .rdx ∧ r ≠ .rax ∧ r ≠ .r8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    dsimp only [rbCall, rb9, rb8]
    rw [readReg64_writeReg64_ne_sa _ hne.1, readReg64_writeReg64_ne_sa _ hne.2.1,
      readReg64_writeReg64_ne_sa _ hne.2.2.1, readReg64_writeReg64_ne_sa _ hne.2.1,
      h7_3 r hne.2.2.2.1 hne.2.2.2.2.1 hne.2.1 hne.2.2.1, hreg3 r,
      readReg64_writeReg64_ne_sa _ hne.2.2.2.2.2.1]
    dsimp only [rb2, rb1]
    rw [readReg64_writeReg64_ne_sa _ hne.2.2.2.2.2.2, readReg64_setRFlags_sa,
      readReg64_writeReg64_ne_sa _ hne.1]
  refine X86.Reaches.mono_pre ?_
    (hcont rbCall
      (by dsimp only [rbCall, rb9]; rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa])
      (by dsimp only [rbCall, rb9, rb8, rb7]; rw [readReg64_writeReg64_ne_sa _ (by decide),
        readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
        readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa])
      (by dsimp only [rbCall, rb9, rb8, rb7, rb6]; rw [readReg64_writeReg64_ne_sa _ (by decide),
        readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
        readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide),
        readReg64_writeReg64_self_sa])
      (readReg64_writeReg64_self_sa _ _ _) hdf3 hcalCall)
  rw [← hjoinAct]; sep_perm

/-- Opaque-frame epilogue core for `signal` (`0x42..0x57`): only 7 spatial atoms + `F`. -/
private theorem signal_epilogue_core {cfg : RunCfg} {base rsp handler : BitVec 64} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb10 : X86Regs} {oldSa : AsmCore.SigAction}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice sysv_signalAtom pl slice = true)
    (hbase : base = pl.atomAddr sysv_signalAtomId)
    (hax10 : rb10.readReg64 .rax = 0#64)
    (hsp10 : rb10.readReg64 .rsp = rsp - 0x148#64)
    (hdf10 : rb10.rflags.df = false)
    (hcont : ∀ (rb14 : X86Regs),
      let rsp1 := rsp - 0x148#64
      let rspCall := rsp - 0x150#64
      rb14.readReg64 .rax = oldSa.handler →
      rb14.readReg64 .rsp = rsp →
      rb14.rflags.df = false →
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb14.readReg64 r = rb10.readReg64 r) →
      X86.Reaches cfg (base + 0x57#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb14 ∗
          X86.ptsToUninit rspCall 8 ∗
          X86.ptsToUninit rsp1 16 ∗
          X86.ptsToUninit (rsp1 + 0x88#64) 4 ∗
          X86.ptsToUninit (rsp1 + 0xa0#64) 152 ∗ F) post) :
    let rsp1 := rsp - 0x148#64
    let rspCall := rsp - 0x150#64
    X86.Reaches cfg (base + 0x42#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb10 ∗
        X86.retSlot rspCall (base + 0x42#64) ∗
        X86.ptsTo rsp1 .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
        X86.ptsTo (rsp1 + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32)) ∗
        X86.ptsTo (rsp1 + 0xa0#64) .full (signalActBytesX86 handler) ∗ F) post := by
  intro rsp1 rspCall
  subst hbase
  have hch42 : X86.codeAt (pl.atomAddr sysv_signalAtomId) slice ⊢
      X86.codeAt (pl.atomAddr sysv_signalAtomId + BitVec.ofNat 64 0x42) _ :=
    codeAt_atom_noReloc_eq hreal sysv_signal_chunk_42.1 (by rw [sysv_signal_len]; decide) sysv_signal_chunk_42.2
  have hc42 := codeAt_from_chunk hch42 (relOff := 0) (len := 2) (sub := [0x85#8, 0xc0#8]) (off64 := 0x42#64) (by decide) (by decide) rfl rfl
  have hc44 := codeAt_from_chunk hch42 (relOff := 2) (len := 7) (sub := [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8]) (off64 := 0x44#64) (by decide) (by decide) rfl rfl
  have hc4b := codeAt_from_chunk hch42 (relOff := 9) (len := 5) (sub := [0x48#8, 0x0f#8, 0x49#8, 0x04#8, 0x24#8]) (off64 := 0x4b#64) (by decide) (by decide) rfl rfl
  have hc50 := codeAt_from_chunk hch42 (relOff := 14) (len := 7) (sub := [0x48#8, 0x81#8, 0xc4#8, 0x48#8, 0x01#8, 0x00#8, 0x00#8]) (off64 := 0x50#64) (by decide) (by decide) rfl rfl
  have hspOld16 : X86.ptsTo rsp1 .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) =
      X86.ptsToU64 rsp1 .full oldSa.handler ∗ X86.ptsTo (rsp1 + 8#64) .full (AsmCore.leBytes64 oldSa.mask) := by
    dsimp only [X86.ptsToU64]
    have h := X86.ptsTo_append (addr := rsp1) (q := .full)
      (bs1 := AsmCore.leBytes64 oldSa.handler) (bs2 := AsmCore.leBytes64 oldSa.mask)
      (by simp only [AtomSep.Pure.leBytes64_length]; decide)
    rw [AtomSep.Pure.leBytes64_length] at h; exact h
  rw [hspOld16]
  have hs42 := step_test_reg32_self (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x42#64)
    (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rb10) (hext _) (by decide) (by decide) rfl
  refine step_bind_exists_pure hc42 (by
      dsimp only [List.length_cons, List.length_nil] at hs42
      rw [bv64_add2_sa _ _ _ _ rfl] at hs42; exact hs42) (by sep_perm)
    fun rb11 hag11 => ?_
  have hreg11 : ∀ r, rb11.readReg64 r = rb10.readReg64 r := fun r => agreeExcept_af_regs hag11 r
  have hdf11 : rb11.rflags.df = false := hag11.2.2.1.2.2.2.2.2.2.symm.trans hdf10
  have hns11 : evalCond .ns rb11.rflags = true := by
    have hsf : rb11.rflags.sf = false := by
      rw [← hag11.2.2.1.2.2.2.2.1 (by decide), hax10, hdf10]
      exact computeLogicFlags_sf_d32_zero
    simp [evalCond, hsf]
  let rb12 := rb11.writeReg64 .rax 0xffffffffffffffff#64
  refine step_bind hc44 (by
      have h := step_mov_reg64_imm (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x44#64)
        (imm := 0xffffffffffffffff#64)
        (bs := [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8]) (dst := .rax) (rb := rb11)
        (hext _) (by decide) (by decide) rfl
      dsimp only [List.length_cons, List.length_nil] at h
      rw [bv64_add2_sa _ _ _ _ rfl] at h; exact h) (by sep_perm) ?_
  let rb13 := rb12.writeReg64 .rax oldSa.handler
  refine step_bind hc4b (by
      have h := step_cmovcc_reg64_mem64 (cfg := cfg) (pc := pl.atomAddr sysv_signalAtomId + 0x4b#64) (disp := 0#64)
        (v := oldSa.handler) (bs := [0x48#8, 0x0f#8, 0x49#8, 0x04#8, 0x24#8]) (cc := .ns)
        (dst := .rax) (base := .rsp) (rb := rb12) (q := .full)
        (hext _) (by decide) (by decide) rfl
      have hsp' : rb12.readReg64 .rsp + 0#64 = rsp1 := by
        rw [readReg64_writeReg64_ne_sa _ (by decide), hreg11 .rsp, hsp10, BitVec.add_zero]
      have hns' : evalCond .ns rb12.rflags = true := hns11
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hsp', hns', bv64_add2_sa _ _ _ _ rfl] at h
      simpa [rb13] using h) (by sep_perm) ?_
  -- Reclaim all 4 local stack slots (only 7 atoms in goal!)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.retSlot rspCall (pl.atomAddr sysv_signalAtomId + 0x42#64) ∗ _)) ?_
  refine reclaim_retSlot_sa ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 rsp1 .full oldSa.handler ∗ X86.ptsTo (rsp1 + 8#64) .full (AsmCore.leBytes64 oldSa.mask)) ∗ _)) ?_
  rw [← hspOld16]
  refine reclaim_ptsTo_sa ?_
  rw [show (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask).length = 16 from rfl]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.ptsTo (rsp1 + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32)) ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [show (AsmCore.leBytes32 (oldSa.flags.truncate 32)).length = 4 from rfl]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.ptsTo (rsp1 + 0xa0#64) .full (signalActBytesX86 handler) ∗ _)) ?_
  refine reclaim_ptsTo_sa ?_
  rw [length_signalActBytesX86 handler]
  -- 50: add $0x148, %rsp
  have hsp13 : rb13.readReg64 .rsp = rsp1 := by
    dsimp only [rb13, rb12]
    rw [readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_ne_sa _ (by decide), hreg11 .rsp, hsp10]
  have hadd : rb13.readReg64 .rsp + 0x148#64 = rsp := by
    rw [hsp13]; exact BitVec.sub_add_cancel rsp 0x148#64
  let rb14 := (rb13.writeReg64 .rsp rsp).setRFlags
    (computeAdd .Q64 (rb13.readReg64 .rsp) 0x148#64 false rb13.rflags.df).2
  refine step_bind hc50 (step_add_reg64_imm_eq (rb := rb13) (r := .rsp) (imm := 0x148#64) (res := rsp)
    (hext _) (by decide) (by decide) rfl (bv64_add2_sa _ _ _ _ rfl) hadd) (by sep_perm) ?_
  have hcal14 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb14.readReg64 r = rb10.readReg64 r := by
    intro r hr
    have hne : r ≠ .rsp ∧ r ≠ .rax := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    dsimp only [rb14, rb13, rb12]
    rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ hne.1,
      readReg64_writeReg64_ne_sa _ hne.2, readReg64_writeReg64_ne_sa _ hne.2, hreg11 r]
  refine X86.Reaches.mono_pre ?_
    (hcont rb14
      (by dsimp only [rb14, rb13]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_ne_sa _ (by decide), readReg64_writeReg64_self_sa])
      (by dsimp only [rb14]; rw [readReg64_setRFlags_sa, readReg64_writeReg64_self_sa])
      (by dsimp only [rb14, rb13, rb12]; rw [rflags_setRFlags_sa, df_computeAdd_Q64_sa,
        rflags_writeReg64_sa, rflags_writeReg64_sa]; exact hdf11)
      hcal14)
  sep_perm

public section

/-- Verified `signal` / `__sysv_signal` / `bsd_signal` (`sysv_signalAtom`, `stackNeed := 544`). -/
theorem signal_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86SigactionPlacement pl)
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr sysv_signalAtomId)
      (sysvSignalCodeBundle pl) (signalFnSpec pl dqThr thrByte acts) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [signalFnSpec] at hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  dsimp only [signalFnSpec, sysvSignalCodeBundle]
  rw [readCallConvArgs_sysv6]; dsimp only []
  let sig := rb.readReg64 .rdi
  let handler := rb.readReg64 .rsi
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 0x148#64
  let rspCall := rsp - 0x150#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜ValidMuslSignum (sig.truncate 32) ∧
      (handler = AsmCore.SIG_DFL ∨ handler = AsmCore.SIG_IGN ∨
       sig.truncate 32 = AsmCore.LINUX_SIGSEGV ∨ sig.truncate 32 = AsmCore.LINUX_SIGBUS)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hsig, hdisp⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp _ => ?_
  have h148 : 0x148 ≤ rsp.toNat := by omega
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded sysv_signalAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  let base := pl.atomAddr sysv_signalAtomId
  have hidEq : X86.codeAt (pl.atomAddr sysv_signalAtom.id) slice = X86.codeAt base slice := rfl
  rw [hidEq]
  have hc57 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x57#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x57) (len := 1) (by decide +kernel) (by rw [sysv_signal_len]; decide) (by decide +kernel)
  -- Split `stackBytes rsp cap` (`0x150 = 8 + 16 + 120 + 4 + 20 + 8 + 144 + 16`)
  have hstkSp : X86.stackBytes rsp cap ⊢
      (X86.stackBytes rspCall (cap - 0x150) ∗ X86.ptsToUninit rspCall 8 ∗
        X86.ptsToUninit rsp1 16 ∗ X86.ptsToUninit (rsp1 + 16#64) 120 ∗
        X86.ptsToUninit (rsp1 + 0x88#64) 4 ∗ X86.ptsToUninit (rsp1 + 0x8c#64) 20 ∗
        X86.ptsToUninit (rsp1 + 0xa0#64) 8 ∗ X86.ptsToUninit (rsp1 + 0xa8#64) 144 ∗
        X86.ptsToUninit (rsp1 + 0x138#64) 16) := by
    have h1 := X86.stackBytes_split (rsp := rsp) (frame := 0x150) (cap := cap) (by omega)
    refine X86.Entails.trans h1 (X86.sepConj_mono_right _ ?_)
    have ha1 := X86.ptsToUninit_add (addr := rspCall) (n := 8) (m := 0x148) (by decide)
    have ha2 := X86.ptsToUninit_add (addr := rsp1) (n := 16) (m := 0x138) (by decide)
    have ha3 := X86.ptsToUninit_add (addr := rsp1 + 16#64) (n := 120) (m := 0xc0) (by decide)
    have ha4 := X86.ptsToUninit_add (addr := rsp1 + 0x88#64) (n := 4) (m := 0xbc) (by decide)
    have ha5 := X86.ptsToUninit_add (addr := rsp1 + 0x8c#64) (n := 20) (m := 0xa8) (by decide)
    have ha6 := X86.ptsToUninit_add (addr := rsp1 + 0xa0#64) (n := 8) (m := 0xa0) (by decide)
    have ha7 := X86.ptsToUninit_add (addr := rsp1 + 0xa8#64) (n := 144) (m := 16) (by decide)
    rw [bv64_sub_add_sub_sa rsp 0x150#64 8#64 0x148#64 rfl] at ha1
    rw [bv64_add2_sa rsp1 16#64 (BitVec.ofNat 64 120) 0x88#64 rfl] at ha3
    rw [bv64_add2_sa rsp1 0x88#64 4#64 0x8c#64 rfl] at ha4
    rw [bv64_add2_sa rsp1 0x8c#64 (BitVec.ofNat 64 20) 0xa0#64 rfl] at ha5
    rw [bv64_add2_sa rsp1 0xa0#64 8#64 0xa8#64 rfl] at ha6
    rw [bv64_add2_sa rsp1 0xa8#64 (BitVec.ofNat 64 144) 0x138#64 rfl] at ha7
    rw [show (0x150 : Nat) = 8 + 0x148 from rfl, ha1, show (0x148 : Nat) = 16 + 0x138 from rfl, ha2,
        show (0x138 : Nat) = 120 + 0xc0 from rfl, ha3, show (0xc0 : Nat) = 4 + 0xbc from rfl, ha4,
        show (0xbc : Nat) = 20 + 0xa8 from rfl, ha5, show (0xa8 : Nat) = 8 + 0xa0 from rfl, ha6,
        show (0xa0 : Nat) = 144 + 16 from rfl, ha7]
    sep_perm
  -- Package untouched resources into two bundles (`Fcall` passed to `__sigaction`, `Fkeep` framed across call)
  let Fcall : X86.SepProp :=
    sigactionCodeBundle pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
    X86.stackBytes rspCall (cap - 0x150) ∗
    X86.sigActionsOwn acts ∗ X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
    X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    X86.ptsToUninit rsp1 16 ∗ X86.ptsToUninit (rsp1 + 0x88#64) 4
  let Fkeep : X86.SepProp :=
    X86.retSlot rsp retAddr ∗
    X86.ptsToUninit (rsp1 + 16#64) 120 ∗ X86.ptsToUninit (rsp1 + 0x8c#64) 20 ∗
    X86.ptsToUninit (rsp1 + 0x138#64) 16
  refine X86.Reaches.mono_pre ?_
    (signal_setup_core (rb := rb) (F := Fcall ∗ Fkeep) hext hreal hpl hdf h148
      (fun rbCall hdiC hsiC hdxC hspC hdfC hcalC => ?_) rfl)
  · exact X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _))
      (X86.Entails.trans (X86.sepConj_mono_left _ hstkSp) (by dsimp only [Fcall, Fkeep]; sep_perm))
  -- Call `__sigaction(sig, rsp1+0xa0, rsp1)` with small 4-atom `sep_perm`!
  have hAlignCall : X86.rspAlignedEntry rspCall := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have hsub : rspCall.toNat = rsp.toNat - 0x150 := bv64_toNat_sub_of_le (by omega)
    rw [hsub]; omega
  have hSigCall := sigaction_set_old_uninit_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    hpl dqThr .full thrByte acts (rsp1 + 0xa0#64) rsp1 (signalActBytesX86 handler)
    rbCall (base + 0x42#64) (cap - 0x150) (by rw [hspC]; exact hAlignCall) hdfC (show 192 ≤ cap - 0x150 by omega)
  dsimp only [libcSigactionSetOldUninitFnSpec] at hSigCall
  rw [readCallConvArgs_sysv6] at hSigCall; dsimp only [] at hSigCall
  have hdiCall : (rbCall.readReg64 .rdi).truncate 32 = sig.truncate 32 := by
    rw [hdiC]; exact truncate32_zeroExtend64 _
  rw [hspC, hdiCall] at hSigCall
  have hActPtrNe : rsp1 + 0xa0#64 ≠ 0#64 :=
    rsp_sub_add_ne_zero (rsp := rsp) (d := 0x148) (a := 0xa0) h148 (by decide) (by decide) (by decide)
  have hRsp1Ne : rsp1 ≠ 0#64 := by
    rcases bv64_sub_ne_zero (rsp := rsp) (k := 0x148) (by decide) h148 (by decide) with hne | heq
    · exact hne
    · omega
  have hpureCall : rbCall.readReg64 .rsi = rsp1 + 0xa0#64 ∧ rsp1 + 0xa0#64 ≠ 0#64 ∧
      (rsp1 + 0xa0#64).toNat + 152 ≤ 2 ^ 64 ∧ rbCall.readReg64 .rdx = rsp1 ∧
      rsp1 ≠ 0#64 ∧ rsp1.toNat + 152 ≤ 2 ^ 64 ∧
      ValidMuslSigactionSet (sig.truncate 32) (signalActBytesX86 handler) :=
    ⟨hsiC, hActPtrNe,
      rsp_sub_add_bound (rsp := rsp) (d := 0x148) (a := 0xa0) (m := 152) h148 (by decide) (by decide),
      hdxC, hRsp1Ne,
      by simpa [rsp1, BitVec.add_zero] using
        rsp_sub_add_bound (rsp := rsp) (d := 0x148) (a := 0) (m := 152) h148 (by decide) (by decide),
      ValidMuslSigactionSet.of_signalX86 hsig hdisp⟩
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by
      refine X86.Entails.trans (X86.pure_sepConj_intro_left hpureCall X86.Entails.rfl) ?_
      dsimp only [Fcall]; sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ Fkeep) hSigCall)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun rb10 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
      ((∃ₛ newSa : AsmCore.SigAction,
          ⌜readCallConvRets sysv6Cc rb10 = [.int .w64 0#64]⌝ ∗
          X86.sigActionsOwn (AtomSep.updateSigActions acts (sig.truncate 32) newSa) ∗
          X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          X86.ptsTo (rsp1 + 0xa0#64) .full (signalActBytesX86 handler) ∗
          X86.ptsTo rsp1 .full (AsmCore.leBytes64 (acts (sig.truncate 32)).handler ++
            AsmCore.leBytes64 (acts (sig.truncate 32)).mask) ∗
          X86.ptsTo (rsp1 + 0x88#64) .full (AsmCore.leBytes32 ((acts (sig.truncate 32)).flags.truncate 32))) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun newSa => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
      (⌜SysvPreserved sysv6Cc rbCall rb10⌝ ∗ ⌜readCallConvRets sysv6Cc rb10 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres10 => X86.reaches_pure_elim fun hrets10 => ?_
  have hsp10 : rb10.readReg64 .rsp = rsp1 := by
    have h := hpres10.1; rw [hspC] at h; rw [h]; exact bv64_sub_add_sub_sa rsp 0x150#64 8#64 0x148#64 rfl
  have hdf10 : rb10.rflags.df = false := hpres10.2.1.trans hdfC
  have hax10 : rb10.readReg64 .rax = 0#64 := by
    rw [readCallConvRets_sysv6] at hrets10
    exact eq_of_heq (Val.int.inj (List.cons.inj hrets10).1).2
  have hcal10 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb10.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hmem : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
    have h := hpres10.2.2 (X86Loc.gpr r) hmem
    change Val.int .w64 (rb10.readReg64 r) = Val.int .w64 (rbCall.readReg64 r) at h
    exact (eq_of_heq (Val.int.inj h).2).trans (hcalC r hr)
  let oldSa := acts (sig.truncate 32)
  let Fout : X86.SepProp :=
    X86.sigActionsOwn (AtomSep.updateSigActions acts (sig.truncate 32) newSa) ∗
    X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
    X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by
          dsimp only [Fout]; sep_perm : _ ⊢
          ((X86.codeAt base slice ∗ X86.regsOwn rb10 ∗
            X86.retSlot rspCall (base + 0x42#64) ∗
            X86.ptsTo rsp1 .full (AsmCore.leBytes64 oldSa.handler ++ AsmCore.leBytes64 oldSa.mask) ∗
            X86.ptsTo (rsp1 + 0x88#64) .full (AsmCore.leBytes32 (oldSa.flags.truncate 32)) ∗
            X86.ptsTo (rsp1 + 0xa0#64) .full (signalActBytesX86 handler) ∗
            (X86.stackBytes rspCall (cap - 0x150) ∗ Fkeep ∗ Fout)) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine signal_epilogue_core (F := X86.stackBytes rspCall (cap - 0x150) ∗ Fkeep ∗ Fout)
    hext hreal rfl hax10 hsp10 hdf10 fun rb14 hax14 hsp14 hdf14 hcal14 => ?_
  have hstkJoin :
      (X86.stackBytes rspCall (cap - 0x150) ∗ X86.ptsToUninit rspCall 8 ∗
        X86.ptsToUninit rsp1 16 ∗ X86.ptsToUninit (rsp1 + 16#64) 120 ∗
        X86.ptsToUninit (rsp1 + 0x88#64) 4 ∗ X86.ptsToUninit (rsp1 + 0x8c#64) 20 ∗
        X86.ptsToUninit (rsp1 + 0xa0#64) 152 ∗ X86.ptsToUninit (rsp1 + 0x138#64) 16) ⊢
      X86.stackBytes rsp cap := by
    have ha1 := X86.ptsToUninit_add (addr := rspCall) (n := 8) (m := 0x148) (by decide)
    have ha2 := X86.ptsToUninit_add (addr := rsp1) (n := 16) (m := 0x138) (by decide)
    have ha3 := X86.ptsToUninit_add (addr := rsp1 + 16#64) (n := 120) (m := 0xc0) (by decide)
    have ha4 := X86.ptsToUninit_add (addr := rsp1 + 0x88#64) (n := 4) (m := 0xbc) (by decide)
    have ha5 := X86.ptsToUninit_add (addr := rsp1 + 0x8c#64) (n := 20) (m := 0xa8) (by decide)
    have ha6 := X86.ptsToUninit_add (addr := rsp1 + 0xa0#64) (n := 152) (m := 16) (by decide)
    rw [bv64_sub_add_sub_sa rsp 0x150#64 8#64 0x148#64 rfl] at ha1
    rw [bv64_add2_sa rsp1 16#64 (BitVec.ofNat 64 120) 0x88#64 rfl] at ha3
    rw [bv64_add2_sa rsp1 0x88#64 4#64 0x8c#64 rfl] at ha4
    rw [bv64_add2_sa rsp1 0x8c#64 (BitVec.ofNat 64 20) 0xa0#64 rfl] at ha5
    rw [bv64_add2_sa rsp1 0xa0#64 (BitVec.ofNat 64 152) 0x138#64 rfl] at ha6
    have hjoin := X86.stackBytes_join_entails (rsp := rsp) (frame := 0x150) (cap := cap) (by omega)
      (Nat.le_trans hcapRsp (Nat.le_of_lt rsp.isLt))
    refine X86.Entails.trans ?_ hjoin
    rw [show (0x150 : Nat) = 8 + 0x148 from rfl, ha1, show (0x148 : Nat) = 16 + 0x138 from rfl, ha2,
        show (0x138 : Nat) = 120 + 0xc0 from rfl, ha3, show (0xc0 : Nat) = 4 + 0xbc from rfl, ha4,
        show (0xbc : Nat) = 20 + 0xa8 from rfl, ha5, show (0xa8 : Nat) = 152 + 16 from rfl, ha6]
    sep_perm
  -- Join stack BEFORE `step_ret`, leaving only 5 atoms for `ret` + postcondition!
  refine X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [Fkeep]; sep_perm : _ ⊢
      ((X86.stackBytes rspCall (cap - 0x150) ∗ X86.ptsToUninit rspCall 8 ∗
        X86.ptsToUninit rsp1 16 ∗ X86.ptsToUninit (rsp1 + 16#64) 120 ∗
        X86.ptsToUninit (rsp1 + 0x88#64) 4 ∗ X86.ptsToUninit (rsp1 + 0x8c#64) 20 ∗
        X86.ptsToUninit (rsp1 + 0xa0#64) 152 ∗ X86.ptsToUninit (rsp1 + 0x138#64) 16) ∗
       (X86.codeAt base slice ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp retAddr ∗ Fout)))
      (X86.sepConj_mono_left _ hstkJoin)) ?_
  let rbOut := rb14.writeReg64 .rsp (rsp + 8#64)
  have hs57 : X86.Reaches cfg (base + 0x57#64)
      (X86.codeAt (base + 0x57#64) [0xc3#8] ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x57#64) (retAddr := retAddr) (rb := rb14)
      (q := .full) (hext _)
    dsimp only [X86.retSlot]; rw [hsp14] at h; exact h
  refine X86.Reaches.conseq (by sep_perm : _ ⊢
      ((X86.codeAt base slice ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp retAddr) ∗
        (X86.stackBytes rsp cap ∗ Fout))) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ Fout) (step_with_code hc57 hs57))
  have hpresOut : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved (readReg64_writeReg64_self_sa _ _ _) (hdf14.trans hdf.symm)
      ((readReg64_writeReg64_ne_sa _ (by decide) _).trans ((hcal14 .rbx (by simp)).trans (hcal10 .rbx (by simp))))
      ((readReg64_writeReg64_ne_sa _ (by decide) _).trans ((hcal14 .rbp (by simp)).trans (hcal10 .rbp (by simp))))
      ((readReg64_writeReg64_ne_sa _ (by decide) _).trans ((hcal14 .r12 (by simp)).trans (hcal10 .r12 (by simp))))
      ((readReg64_writeReg64_ne_sa _ (by decide) _).trans ((hcal14 .r13 (by simp)).trans (hcal10 .r13 (by simp))))
      ((readReg64_writeReg64_ne_sa _ (by decide) _).trans ((hcal14 .r14 (by simp)).trans (hcal10 .r14 (by simp))))
      ((readReg64_writeReg64_ne_sa _ (by decide) _).trans ((hcal14 .r15 (by simp)).trans (hcal10 .r15 (by simp))))
  have hretsOut : readCallConvRets sysv6Cc rbOut = [.int .w64 oldSa.handler] := by
    rw [readCallConvRets_sysv6]
    change [Val.int .w64 (rbOut.readReg64 .rax)] = [Val.int .w64 oldSa.handler]
    rw [readReg64_writeReg64_ne_sa _ (by decide), hax14]
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hretsOut X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hpresOut X86.Entails.rfl) ?_
  refine X86.Entails.trans (by dsimp only [Fout]; sep_perm : _ ⊢
      ((⌜pc' = retAddr⌝ ∗
        (⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes rsp cap ∗ ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 oldSa.handler]⌝ ∗
          X86.sigActionsOwn (AtomSep.updateSigActions acts (sig.truncate 32) newSa) ∗
          X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte])) ∗ X86.codeAt base slice)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut))
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_left _ (X86.sepExists_intro
        (fun s => X86.sigActionsOwn (AtomSep.updateSigActions acts (sig.truncate 32) s)) newSa))))))

end -- public section

end VerifiedLibraries.MuslRustX86
