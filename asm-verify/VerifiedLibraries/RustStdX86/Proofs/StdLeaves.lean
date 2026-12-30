/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Proofs.Spec
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.AllocLeaves
import VerifiedLibraries.RustStdX86.Proofs.RawVecLeaves

/-!
# Verified `std` / `core` / `panic_abort` Leaf Proofs (`VerifiedLibraries.RustStdX86.Proofs.StdLeaves`)

Placement-generic `ProofLib.X86.ABI.FnSpecAt` proofs for the Rust `1.98.1`
`x86_64-unknown-linux-musl` `std`, `core`, and `panic_abort` leaf routines, plus the
turnkey `mkRustStdX86Iface` constructor:
- Error helpers: `is_interrupted`, 3 `OsFunctions::DEFAULT` closures
- Stdio fast paths & wrappers: `stdio::stdin`, `stdio::stdout`, `StdinLock::consume`,
  `Stdout::flush`, `Stdout::write_all`
- Formatting & sort math: `core::fmt::Formatter::write_str`, `core::slice::sort::stable::drift::sqrt_approx`
- Non-returning abort/panic chain: `abort_internal`, `std::process::abort`, `__rust_abort`,
  `__rust_start_panic`, `rust_panic`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-! ## Shared Helpers -/

private theorem open_atom_ctx {cfg : RunCfg} {pc : BitVec 64} {atom : CodeAtom}
    {pl : LinkPlacement} {ctx R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent ctx]
    (hAtom : ctx ⊢ CodeAtomLoaded atom pl)
    (h : ∀ slice : List (BitVec 8), codeAtomRealizesSlice atom pl slice = true →
      X86.Reaches cfg pc (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ R) post) :
    X86.Reaches cfg pc (ctx ∗ R) post := by
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hAtom)
  exact X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (reaches_of_codeAtomLoaded h)

private theorem atom_got6_slice {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {r : RelocSite} {a2 : BitVec 8}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hsorted : (sortRelocsByOffset atom.relocs).Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap2 : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset)
    (hclear : ∀ r1 ∈ sortRelocsByOffset atom.relocs, ∀ r2 ∈ sortRelocsByOffset atom.relocs,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 2)
    (hr : r ∈ sortRelocsByOffset atom.relocs)
    (hgot : r.kind.isGotPcRel = true)
    (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOrig : (atom.bytes.drop (r.offset - 2)).take 2 = [0xff#8, a2]) :
    ∃ s1 s2 s3 s4 s5 s6 : BitVec 8,
      (slice.drop (r.offset - 2)).take 6 = [s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow6 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        0xff#8 a2 s1 s2 s3 s4 s5 s6 = true := by
  have hb : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes slice
      (sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  simpa only [Nat.sub_zero] using codeAtomRealizesBytes_got6 hb hsorted hnoTls hgap2 hclear
    (fun _ _ _ => Nat.zero_le _) hr hgot ha2 (by simpa only [Nat.sub_zero] using hOrig)

private theorem agreeExcept_readReg64 {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (h : X86Regs.agreeExcept ug uf rb rb') (r : Reg64) (hclr : ug.getLsbD r.toNat = false) :
    rb'.readReg64 r = rb.readReg64 r :=
  (h.1 r hclr).symm

private theorem agreeExcept_df {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (h : X86Regs.agreeExcept ug uf rb rb') : rb'.rflags.df = rb.rflags.df :=
  h.2.2.1.2.2.2.2.2.2.symm

private theorem agreeExcept_evalCond_af {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') (cc : CondCode) :
    X86.evalCond cc rb'.rflags = X86.evalCond cc rb.rflags := by
  rcases h with ⟨_, _, ⟨hcf, hpf, _, hzf, hsf, hof, _⟩, _⟩
  cases cc <;> simp [X86.evalCond, (hcf rfl).symm, (hzf rfl).symm, (hsf rfl).symm,
    (hof rfl).symm, (hpf rfl).symm]

private theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem rflags_writeReg8 (rb : X86Regs) (r : Reg8) (v : BitVec 8) :
    (rb.writeReg8 r v).rflags = rb.rflags := rfl

private theorem sysvPreserved_gpr {rb1 rb2 : X86Regs} (h : SysvPreserved sysv6Cc rb1 rb2)
    (r : Reg64) (hm : X86Loc.gpr r ∈ sysv6Cc.preservedLocs) :
    rb2.readReg64 r = rb1.readReg64 r := by
  simpa [x86LocEnv] using h.2.2 (X86Loc.gpr r) hm

private theorem rsp_not_in_sysv6Cc_argLocs' : X86Loc.gpr .rsp ∉ sysv6Cc.argLocs :=
  rsp_not_in_sysv6Cc_argLocs

private theorem readReg64_writeReg8_al_ne (rb : X86Regs) {r : Reg64} (hne : r ≠ .rax) (v : BitVec 8) :
    (rb.writeReg8 .al v).readReg64 r = rb.readReg64 r := by
  dsimp only [X86Regs.writeReg8, X86Regs.readReg64, Reg8.toReg64, Reg8.isHigh]
  cases r <;> first | exact absurd rfl hne | rfl

private theorem truncate8_readReg64_writeReg8_al (rb : X86Regs) (v : BitVec 8) :
    ((rb.writeReg8 .al v).readReg64 .rax).truncate 8 = v := by
  have hraw : (rb.writeReg8 .al v).readReg64 .rax =
      (rb.regs.get .rax &&& 0xffffffffffffff00#64) ||| v.zeroExtend 64 := rfl
  rw [hraw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and]
  have hm : (0xffffffffffffff00#64 : BitVec 64).getLsbD i = false := by
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [hm]; simp [show i < 64 by omega]

private theorem bv_getLsbD_ge' {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD, Nat.testBit]
  have hdiv : x.toNat >>> i = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))
  rw [hdiv]; rfl

private theorem step_shr_reg32_one {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .D32 (.reg dst) .one, bs.length)) :
    let a := ((rb.readReg64 dst).truncate 32).zeroExtend 64
    let r := a >>> 1
    let rf : RFlags := {
      cf := a.getLsbD 0, pf := X86.parity8 (r.truncate 8), af := false,
      zf := r == 0#64, sf := r.getLsbD 31, of := a.getLsbD 31, df := rb.rflags.df }
    let rb' := (rb.writeReg64 dst r).setRFlags rf
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbOut⌝ ∗
          X86.regsOwn rbOut) := by
  intro a r rf rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hmask : (((s.readReg32 dst).zeroExtend 64) >>> 1) &&& 0xffffffff#64 =
      ((s.readReg32 dst).zeroExtend 64) >>> 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
    rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_ushiftRight]
    have hhi : i < 64 := hi
    by_cases h32 : i < 32
    · simp [h32, hhi]
    · have h0 : (s.readReg32 dst).getLsbD (1 + i) = false := bv_getLsbD_ge' (s.readReg32 dst) (by omega)
      simp [h32, h0]
  have htrunc : ((((s.readReg32 dst).zeroExtend 64) >>> 1).truncate 32).zeroExtend 64 =
      ((s.readReg32 dst).zeroExtend 64) >>> 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight]
    by_cases h32 : i < 32
    · simp [h32]
    · have h0 : (s.readReg32 dst).getLsbD (1 + i) = false := bv_getLsbD_ge' (s.readReg32 dst) (by omega)
      simp [h32, h0]
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  have hc1 : (1 &&& if (OpSize.D32 == OpSize.Q64) = true then 63 else 31) = 1 := rfl
  simp only [hc1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ¬(1 ≥ 32) by decide, show (1 == 1) = true from rfl, show (1 != 1) = false from rfl,
    show (1 ≤ 32) by decide, ↓reduceIte, show (1 - 1 : Nat) = 0 from rfl, show (32 - 1 : Nat) = 31 from rfl]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, trivial, rfl⟩
  change (((X86Regs.ofState s).writeReg64 dst
      ((((s.readReg32 dst).zeroExtend 64) >>> 1).truncate 32 |>.zeroExtend 64)).setRFlags rf) = rb'
  rw [htrunc]; rfl

private theorem step_shr_reg64_one {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .Q64 (.reg dst) .one, bs.length)) :
    let a := rb.readReg64 dst
    let r := a >>> 1
    let rf : RFlags := {
      cf := a.getLsbD 0, pf := X86.parity8 (r.truncate 8), af := false,
      zf := r == 0#64, sf := r.getLsbD 63, of := a.getLsbD 63, df := rb.rflags.df }
    let rb' := (rb.writeReg64 dst r).setRFlags rf
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbOut⌝ ∗
          X86.regsOwn rbOut) := by
  intro a r rf rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hmask : ∀ x : BitVec 64, (x &&& 0xffffffffffffffff#64) = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
    rw [h1, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]; simp [hi]
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  have hc1 : (1 &&& if (OpSize.Q64 == OpSize.Q64) = true then 63 else 31) = 1 := rfl
  simp only [hc1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ¬(1 ≥ 64) by decide, show (1 == 1) = true from rfl, show (1 != 1) = false from rfl,
    show (1 ≤ 64) by decide, ↓reduceIte, show (1 - 1 : Nat) = 0 from rfl, show (64 - 1 : Nat) = 63 from rfl]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl⟩

private theorem step_shl_reg64_cl_zero {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg dst) .cl, bs.length))
    (hc : ((rb.readReg8 .cl).toNat &&& 63) = 0) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize]
  have hcl : (s.readReg8 .cl).toNat &&& 63 = 0 := hc
  simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte, hcl, beq_self_eq_true]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases dst <;> rfl

private theorem uninit_split_eq (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    X86.ptsToUninit a (n + m) ⊢ (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add (addr := a) (n := n) (m := m) h)

private theorem uninit_join_eq (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) ⊢ X86.ptsToUninit a (n + m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add (addr := a) (n := n) (m := m) h).symm

private theorem split_stack_24 (rsp0 : BitVec 64) {cap : Nat} (h : 24 ≤ cap) :
    X86.stackBytes rsp0 cap ⊢
      (X86.ptsToUninit (rsp0 - 8#64) 8 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.stackBytes (rsp0 - 24#64) (cap - 24)) := by
  have hs := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 24) h
  have h24 : X86.ptsToUninit (rsp0 - 24#64) 24 ⊢
      (X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 16) := by
    have ha : rsp0 - 24#64 + 8#64 = rsp0 - 16#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp0 - 24#64) 8 16 (by decide)
  have h16 : X86.ptsToUninit (rsp0 - 16#64) 16 ⊢
      (X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) := by
    have ha : rsp0 - 16#64 + 8#64 = rsp0 - 8#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp0 - 16#64) 8 8 (by decide)
  refine X86.Entails.trans hs ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ h24) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ h16)) ?_
  sep_perm

private theorem join_stack_24 (rsp0 : BitVec 64) {cap : Nat} (h : 24 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (v1 v2 : BitVec 64) :
    (X86.ptsToU64 (rsp0 - 8#64) .full v1 ∗
     X86.ptsToU64 (rsp0 - 16#64) .full v2 ∗
     X86.ptsToUninit (rsp0 - 24#64) 8 ∗
     X86.stackBytes (rsp0 - 24#64) (cap - 24)) ⊢
      |==> X86.stackBytes rsp0 cap := by
  have hu1 := ptsToU64_to_uninit (rsp0 - 8#64) v1
  have hu2 := ptsToU64_to_uninit (rsp0 - 16#64) v2
  have h16 : (X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) ⊢
      X86.ptsToUninit (rsp0 - 16#64) 16 := by
    have ha : rsp0 - 16#64 + 8#64 = rsp0 - 8#64 := by bv_omega
    simpa [ha] using uninit_join_eq (rsp0 - 16#64) 8 8 (by decide)
  have h24 : (X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 16) ⊢
      X86.ptsToUninit (rsp0 - 24#64) 24 := by
    have ha : rsp0 - 24#64 + 8#64 = rsp0 - 16#64 := by bv_omega
    simpa [ha] using uninit_join_eq (rsp0 - 24#64) 8 16 (by decide)
  have hj := X86.stackBytes_join (rsp := rsp0) (cap := cap) (frame := 24) h h264
  refine X86.Entails.trans (X86.sepConj_mono hu1 (X86.sepConj_mono_left _ hu2)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _)
    (X86.Entails.trans (X86.bupd_mono ?_) (X86.Entails.of_eq (X86.bupd_trans _)))
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((|==> X86.ptsToUninit (rsp0 - 16#64) 8) ∗
      (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
        X86.stackBytes (rsp0 - 24#64) (cap - 24)))) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.stackBytes (rsp0 - 24#64) (cap - 24) ∗
      (X86.ptsToUninit (rsp0 - 24#64) 8 ∗ (X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ h16)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ h24) (X86.Entails.of_eq hj)

private theorem split_stack_40 (rsp0 : BitVec 64) {cap : Nat} (h : 40 ≤ cap) :
    X86.stackBytes rsp0 cap ⊢
      (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
       X86.ptsToUninit (rsp0 - 40#64) 32) := by
  have hs := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 40) h
  have h40 : X86.ptsToUninit (rsp0 - 40#64) 40 ⊢
      (X86.ptsToUninit (rsp0 - 40#64) 32 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) := by
    have ha : rsp0 - 40#64 + 32#64 = rsp0 - 8#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp0 - 40#64) 32 8 (by decide)
  exact X86.Entails.trans hs (X86.Entails.trans (X86.sepConj_mono_right _ h40) (by sep_perm))

private theorem matchVerbatimGap_drop' {n : Nat} {a s a' s' : List (BitVec 8)}
    (h : matchVerbatimGap n a s = some (a', s')) :
    a' = a.drop n ∧ s' = s.drop n := by
  induction n generalizing a s with
  | zero => simp [matchVerbatimGap] at h; exact ⟨h.1.symm, h.2.symm⟩
  | succ k ih =>
    cases a with
    | nil => simp [matchVerbatimGap] at h
    | cons ah at_ =>
      cases s with
      | nil => simp [matchVerbatimGap] at h
      | cons sh st =>
        simp only [matchVerbatimGap] at h
        split at h
        · simpa [List.drop_succ_cons] using ih h
        · cases h

private theorem codeAt_atom_pre_first_got_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice sub : List (BitVec 8)} {off len : Nat} {r0 : RelocSite} {rs : List RelocSite}
    {a2 : BitVec 8}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hlenPos : 1 ≤ len) (hoffEnd : off + len = r0.offset - 2) (hr3 : 3 ≤ r0.offset)
    (hsort : sortRelocsByOffset atom.relocs = r0 :: rs)
    (hgot : r0.kind.isGotPcRel = true)
    (hnoPrefix : sliceHasNoReloc atom.relocs off (len - 1) = true)
    (hbound : off + len ≤ atom.bytes.length)
    (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOrig : (atom.bytes.drop (r0.offset - 2)).take 2 = [0xff#8, a2])
    (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  have hb : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes slice (r0 :: rs) = true := by
    unfold codeAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true, hsort] at hreal
    exact hreal.2
  have hs0 : (slice.drop (r0.offset - 3)).take 1 = (atom.bytes.drop (r0.offset - 3)).take 1 := by
    unfold codeAtomRealizesBytes at hb
    simp only [hgot, ↓reduceIte] at hb
    have h7 : decide (r0.offset ≥ 3 ∧ 0 ≤ r0.offset - 3) = true := decide_eq_true ⟨hr3, Nat.zero_le _⟩
    rw [h7] at hb; simp only [↓reduceIte, Nat.sub_zero] at hb
    split at hb
    · rename_i a0 a1 a2' _ _ _ _ aNext s0 s1 s2 s3 s4 s5 s6 sNext hgap
      obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop' hgap
      simp only [Bool.and_eq_true] at hb
      have hdrop1 : (atom.bytes.drop (r0.offset - 2)).take 2 = [a1, a2'] := by
        have := congrArg (fun l => (l.drop 1).take 2) haDrop
        rw [List.drop_drop, show r0.offset - 3 + 1 = r0.offset - 2 by omega] at this
        simpa using this.symm
      rw [hOrig] at hdrop1
      have ha1Eq : a1 = 0xff#8 := by
        have := congrArg (fun l => l.getD 0 0#8) hdrop1; simpa using this.symm
      have ha2Eq : a2' = a2 := by
        have := congrArg (fun l => l.getD 1 0#8) hdrop1; simpa using this.symm
      have hchk := hb.1
      rw [ha1Eq, ha2Eq] at hchk
      unfold checkGotWindow7 at hchk
      have hne : detectGotRelaxBytes 0xff#8 a2 s1 s2 s6 (some a0) (some s0) ≠ some (.movToImm32 true) := by
        unfold detectGotRelaxBytes
        rcases ha2 with rfl | rfl <;>
          simp only [show (0xff#8 == 0x8b#8) = false from rfl, show (0xff#8 == 0xff#8) = true from rfl,
            show (0x25#8 == 0x15#8) = false from rfl, show (0x15#8 == 0x15#8) = true from rfl,
            show (0x25#8 == 0x25#8) = true from rfl, Bool.false_and,
            Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
          (repeat split) <;> simp
      have hs0a0 : s0 = a0 := by
        cases hdet : detectGotRelaxBytes 0xff#8 a2 s1 s2 s6 (some a0) (some s0) with
        | none =>
          rw [hdet] at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1.1.1.1
        | some rk =>
          cases rk with
          | movToImm32 b =>
            cases b with
            | true => exact False.elim (hne hdet)
            | false => rw [hdet] at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
          | _ => rw [hdet] at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
      have hst : (slice.drop (r0.offset - 3)).take 1 = [s0] := by
        simpa using (congrArg (List.take 1) hsDrop).symm
      have hat : (atom.bytes.drop (r0.offset - 3)).take 1 = [a0] := by
        simpa using (congrArg (List.take 1) haDrop).symm
      rw [hst, hat, hs0a0]
    · cases hb
  have hpre : (slice.drop off).take (len - 1) = (atom.bytes.drop off).take (len - 1) :=
    codeAtomRealizesSlice_slice_eq_of_bool hreal hnoPrefix
  have hsliceEq : (slice.drop off).take len = (atom.bytes.drop off).take len := by
    have hlenSplit : len = (len - 1) + 1 := by omega
    have hidx : off + (len - 1) = r0.offset - 3 := by omega
    rw [hlenSplit, List.take_add, List.take_add, List.drop_drop, List.drop_drop, hidx, hpre, hs0]
  have hsub := codeAt_atom_subslice hreal (off := off) (len := len) hbound
  rw [hsliceEq, heq] at hsub
  exact hsub

/-! ## 1. Error Helpers (`is_interrupted`, `OsFunctions::DEFAULT`) -/

/-- Verified `std::sys::io::error::unix::is_interrupted(code)` (`cmp edi, 4; sete al; ret`). -/
public theorem is_interrupted_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {code : BitVec 32}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr isInterruptedSym =
      pl.atomAddr rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys2io5error4unix14is_interruptedAtomId)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys2io5error4unix14is_interruptedAtom pl) :
    FnSpecAt cfg (pl.symAddr isInterruptedSym) ctx (isInterruptedFnSpec code) := by
  intro rb retAddr stkCap _hAlign hDf _hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys2io5error4unix14is_interruptedAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [isInterruptedFnSpec]
  simp only [Helpers.readCallConvArgs_sysv6, Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (P' :=
    ⌜(rb.readReg64 .rdi).truncate 32 = code⌝ ∗
    (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hcode => ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys2io5error4unix14is_interruptedAtom.id
  -- 0x00: cmp edi, 4 (83 ff 04)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0) (len := 3)
      (sub := [0x83#8, 0xff#8, 0x04#8]) (by decide) (by decide) (by decide))
    (by simpa [BitVec.add_zero] using (step_cmp_reg32_imm (cfg := cfg) (pc := base + 0#64)
      (bs := [0x83#8, 0xff#8, 0x04#8]) (r := .rdi) (imm := 4#64) (rb := rb)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rf1 := (X86.computeSub .D32 (((rb.readReg64 .rdi).truncate 32).zeroExtend 64) 4#64 false rb.rflags.df).2
  let rb1 := rb.setRFlags rf1
  -- 0x03: sete al (0f 94 c0)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 3) (len := 3)
      (sub := [0x0f#8, 0x94#8, 0xc0#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 3 3] using (step_setcc_reg8 (cfg := cfg) (pc := base + 3#64)
      (bs := [0x0f#8, 0x94#8, 0xc0#8]) (cc := .e) (dst := .al) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let b : BitVec 8 := if X86.evalCond .e rf1 then 1#8 else 0#8
  let rb2 := rb1.writeReg8 .al b
  -- 0x06: ret (c3)
  have hrsp2 : rb2.readReg64 .rsp = rb.readReg64 .rsp := by
    simp [rb2, rb1, readReg64_writeReg8_al_ne, readReg64_setRFlags]
  have hret := step_ret (cfg := cfg) (pc := base + 6#64) (retAddr := retAddr) (rb := rb2) (q := .full) (hext _)
  rw [hrsp2] at hret
  have hbEq : b = if code = 4#32 then 1#8 else 0#8 := by
    have hzf : X86.evalCond .e rf1 = decide (code = 4#32) := by
      dsimp only [rf1, X86.evalCond, X86.computeSub, X86.opSizeMask]
      rw [hcode]
      have hmask : (code.zeroExtend 64 - 4#64 &&& 0xffffffff#64) = (code - 4#32).zeroExtend 64 := by
        apply BitVec.eq_of_toNat_eq
        have hm : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = x.toNat % 2 ^ 32 := fun x => by
          have : (0xffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
          rw [this, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
            Nat.and_two_pow_sub_one_eq_mod]
        rw [hm]
        simp only [BitVec.zeroExtend, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hlt := code.isLt
        rw [Nat.mod_eq_of_lt (by omega : code.toNat < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (2 ^ 32 - 4 % 2 ^ 32 + code.toNat) % 2 ^ 32 < 2 ^ 64)]
        omega
      have hzc : (code.zeroExtend 64 &&& 0xffffffff#64) = code.zeroExtend 64 := by
        apply BitVec.eq_of_toNat_eq
        have hm : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = x.toNat % 2 ^ 32 := fun x => by
          have : (0xffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
          rw [this, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
            Nat.and_two_pow_sub_one_eq_mod]
        rw [hm]; simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt code.isLt,
          Nat.mod_eq_of_lt (by have := code.isLt; omega : code.toNat < 2 ^ 64)]
      have h4m : (4#64 &&& 0xffffffff#64) = 4#64 := rfl
      simp only [hzc, h4m, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
      rw [hmask]
      by_cases he : code = 4#32
      · subst he; simp
      · have hne : (code - 4#32).zeroExtend 64 ≠ 0#64 := by
          intro h0
          have htr := congrArg (BitVec.truncate 32) h0
          have h1 : ((code - 4#32).zeroExtend 64).truncate 32 = code - 4#32 := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.truncate, BitVec.zeroExtend]
          rw [h1] at htr
          exact he (by bv_omega)
        simp [he, hne]
    simp [b, hzf]
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ (codeAt_atom_noReloc_eq hreal (off := 6) (len := 1)
      (sub := [0xc3#8]) (by decide) (by decide) (by decide)))
      (by unfold X86.retSlot; sep_perm))
    (fun pc' => by
      refine finish_fnSpec_post
        (rb := rb) (rb' := rb2.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))
        (Drop := ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 6#64) [0xc3#8])
        (PostFn := fun rbOut => ⌜(rbOut.readReg64 .rax).truncate 8 = if code = 4#32 then 1#8 else 0#8⌝)
        (sysvPreserved_of_same_calleeSaved
          (by simp [readReg64_writeReg64_self])
          (by simp [rb2, rb1, rf1, X86.computeSub, rflags_writeReg64, rflags_writeReg8, rflags_setRFlags])
          (by simp [rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne, readReg64_setRFlags])
          (by simp [rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne, readReg64_setRFlags])
          (by simp [rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne, readReg64_setRFlags])
          (by simp [rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne, readReg64_setRFlags])
          (by simp [rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne, readReg64_setRFlags])
          (by simp [rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne, readReg64_setRFlags])) ?_
      have htr : ((rb2.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax).truncate 8 =
          if code = 4#32 then 1#8 else 0#8 := by
        rw [readReg64_writeReg64_of_ne _ (by decide), truncate8_readReg64_writeReg8_al, hbEq]
      refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
        _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb2.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap) ∗
          (ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 6#64) [0xc3#8]))) ?_
      exact X86.sepConj_mono_left _ (X86.Entails.trans (X86.pure_sepConj_intro_left htr (X86.Entails.refl _)) (by sep_perm)))
    (X86.Reaches.frame _ hret)

/-- Generic proof for 3-byte `xor eax, eax; ret` (`31 c0 c3`) leaves. -/
private theorem xor_eax_ret_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hBytes : atom.bytes = [0x31#8, 0xc0#8, 0xc3#8])
    (hRelocs : atom.relocs = [])
    (hAtom : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx osFunctionsZeroFnSpec := by
  intro rb retAddr stkCap _hAlign _hDf _hCap
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [osFunctionsZeroFnSpec]
  simp only [Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap)) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr atom.id
  have hno0 : sliceHasNoReloc atom.relocs 0 2 = true := by simp [hRelocs, sliceHasNoReloc]
  have hno2 : sliceHasNoReloc atom.relocs 2 1 = true := by simp [hRelocs, sliceHasNoReloc]
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0) (len := 2)
      (sub := [0x31#8, 0xc0#8]) hno0 (by simp [hBytes]) (by simp [hBytes]))
    (by simpa [BitVec.add_zero] using (step_xor_reg32_self (cfg := cfg) (pc := base + 0#64)
      (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb) (hext _) (by decide) (by decide) (by decide)))
    (by sep_perm) fun rb1 h1 => ?_
  have h1g : ∀ r : Reg64, rb1.readReg64 r = (rb.writeReg64 .rax 0#64).readReg64 r :=
    fun r => agreeExcept_readReg64 h1 r (by simp)
  have hrsp1 : rb1.readReg64 .rsp = rb.readReg64 .rsp := by
    rw [h1g .rsp, readReg64_writeReg64_of_ne _ (by decide)]
  have hret := step_ret (cfg := cfg) (pc := base + 2#64) (retAddr := retAddr) (rb := rb1) (q := .full) (hext _)
  rw [hrsp1] at hret
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ (codeAt_atom_noReloc_eq hreal (off := 2) (len := 1)
      (sub := [0xc3#8]) hno2 (by simp [hBytes]) (by simp [hBytes])))
      (by unfold X86.retSlot; sep_perm))
    (fun pc' => by
      refine finish_fnSpec_post
        (rb := rb) (rb' := rb1.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))
        (Drop := ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 2#64) [0xc3#8])
        (PostFn := fun rbOut => ⌜([Val.int .w64 (rbOut.readReg64 .rax)] : List Val) = [Val.int .w64 0#64]⌝)
        (sysvPreserved_of_same_calleeSaved
          (by simp [readReg64_writeReg64_self])
          (by rw [rflags_writeReg64, agreeExcept_df h1]; rfl)
          (by simp [h1g .rbx, readReg64_writeReg64_of_ne])
          (by simp [h1g .rbp, readReg64_writeReg64_of_ne])
          (by simp [h1g .r12, readReg64_writeReg64_of_ne])
          (by simp [h1g .r13, readReg64_writeReg64_of_ne])
          (by simp [h1g .r14, readReg64_writeReg64_of_ne])
          (by simp [h1g .r15, readReg64_writeReg64_of_ne])) ?_
      have hrax : (rb1.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax = 0#64 := by
        simp [h1g .rax, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
      refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
        _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb1.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap) ∗
          (ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 2#64) [0xc3#8]))) ?_
      exact X86.sepConj_mono_left _ (X86.Entails.trans
        (X86.pure_sepConj_intro_left
          (by simp [hrax] : ([Val.int .w64 ((rb1.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax)] : List Val) = [Val.int .w64 0#64])
          (X86.Entails.refl _)) (by sep_perm)))
    (X86.Reaches.frame _ hret)

/-- Verified `OsFunctions::DEFAULT` formatting closure (`xor eax, eax; ret`). -/
public theorem osFunctions_default_fmt_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvYNCNvMs5_NtNtCs9L9tuJX2du2_4core2io5errorNtBa_11OsFunctions7DEFAULT0INtNtNtBe_3ops8function6FnOnceTlQNtNtBe_3fmt9FormatterEE9call_onceBeAtom pl) :
    FnSpecAt cfg
      (pl.atomAddr rNvYNCNvMs5_NtNtCs9L9tuJX2du2_4core2io5errorNtBa_11OsFunctions7DEFAULT0INtNtNtBe_3ops8function6FnOnceTlQNtNtBe_3fmt9FormatterEE9call_onceBeAtomId)
      ctx osFunctionsZeroFnSpec :=
  xor_eax_ret_fnSpecAt hPure rfl rfl hAtom

/-- Verified `OsFunctions::DEFAULT` drop closure (`xor eax, eax; ret`). -/
public theorem osFunctions_default_drop_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvYNCNvMs5_NtNtCs9L9tuJX2du2_4core2io5errorNtBa_11OsFunctions7DEFAULTs0_0INtNtNtBe_3ops8function6FnOnceTlEE9call_onceBeAtom pl) :
    FnSpecAt cfg
      (pl.atomAddr rNvYNCNvMs5_NtNtCs9L9tuJX2du2_4core2io5errorNtBa_11OsFunctions7DEFAULTs0_0INtNtNtBe_3ops8function6FnOnceTlEE9call_onceBeAtomId)
      ctx osFunctionsZeroFnSpec :=
  xor_eax_ret_fnSpecAt hPure rfl rfl hAtom

/-- Verified `OsFunctions::DEFAULT` `ErrorKind::Uncategorized` closure (`mov al, 0x2a; ret`). -/
public theorem osFunctions_default_kind_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvYNCNvMs5_NtNtCs9L9tuJX2du2_4core2io5errorNtBa_11OsFunctions7DEFAULTs_0INtNtNtBe_3ops8function6FnOnceTlEE9call_onceBeAtom pl) :
    FnSpecAt cfg
      (pl.atomAddr rNvYNCNvMs5_NtNtCs9L9tuJX2du2_4core2io5errorNtBa_11OsFunctions7DEFAULTs_0INtNtNtBe_3ops8function6FnOnceTlEE9call_onceBeAtomId)
      ctx osFunctionsUncategorizedFnSpec := by
  intro rb retAddr stkCap _hAlign _hDf _hCap
  change X86.Reaches cfg (pl.atomAddr rNvYNCNvMs5_NtNtCs9L9tuJX2du2_4core2io5errorNtBa_11OsFunctions7DEFAULTs_0INtNtNtBe_3ops8function6FnOnceTlEE9call_onceBeAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [osFunctionsUncategorizedFnSpec]
  simp only [Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap)) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvYNCNvMs5_NtNtCs9L9tuJX2du2_4core2io5errorNtBa_11OsFunctions7DEFAULTs_0INtNtNtBe_3ops8function6FnOnceTlEE9call_onceBeAtom.id
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0) (len := 2)
      (sub := [0xb0#8, 0x2a#8]) (by decide) (by decide) (by decide))
    (by simpa [BitVec.add_zero] using (step_mov_reg8_imm (cfg := cfg) (pc := base + 0#64)
      (bs := [0xb0#8, 0x2a#8]) (dst := .al) (imm := 0x2a#64) (rb := rb)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg8 .al 0x2a#8
  have hrsp1 : rb1.readReg64 .rsp = rb.readReg64 .rsp := readReg64_writeReg8_al_ne rb (by decide) 0x2a#8
  have hret := step_ret (cfg := cfg) (pc := base + 2#64) (retAddr := retAddr) (rb := rb1) (q := .full) (hext _)
  rw [hrsp1] at hret
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ (codeAt_atom_noReloc_eq hreal (off := 2) (len := 1)
      (sub := [0xc3#8]) (by decide) (by decide) (by decide)))
      (by unfold X86.retSlot; sep_perm))
    (fun pc' => by
      refine finish_fnSpec_post
        (rb := rb) (rb' := rb1.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))
        (Drop := ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 2#64) [0xc3#8])
        (PostFn := fun rbOut => ⌜(rbOut.readReg64 .rax).truncate 8 = 0x2a#8⌝)
        (sysvPreserved_of_same_calleeSaved
          (by simp [readReg64_writeReg64_self]) rfl
          (by simp [rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne])
          (by simp [rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne])
          (by simp [rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne])
          (by simp [rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne])
          (by simp [rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne])
          (by simp [rb1, readReg64_writeReg64_of_ne, readReg64_writeReg8_al_ne])) ?_
      have htr : ((rb1.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax).truncate 8 = 0x2a#8 := by
        rw [readReg64_writeReg64_of_ne _ (by decide), truncate8_readReg64_writeReg8_al]
      refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
        _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb1.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap) ∗
          (ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 2#64) [0xc3#8]))) ?_
      exact X86.sepConj_mono_left _ (X86.Entails.trans (X86.pure_sepConj_intro_left htr (X86.Entails.refl _)) (by sep_perm)))
    (X86.Reaches.frame _ hret)

/-! ## 2. Stdio Fast Paths (`stdin`, `stdout`) & Wrappers (`StdinLock::consume`, `Stdout::{flush,write_all}`) -/

private theorem cond_ne_test32_zero_false (df : Bool) :
    X86.evalCond .ne (X86.computeLogicFlags .D32 0#64 df).1 = false := by
  cases df <;> decide

/-- Generic proof for the already-initialized fast path (`Once = 0`) of `stdio::stdin` and
    `stdio::stdout` (`mov eax, [rip+off]; test eax, eax; jne slow; lea rax, [rip+base]; ret`). -/
private theorem stdio_once_fast_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} {globalId : AtomId} {flagOff : Nat} {q : Dfrac}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAtom : ctx ⊢ CodeAtomLoaded atom pl)
    (hLen : 18 ≤ atom.bytes.length)
    (hPre0 : sliceHasNoReloc atom.relocs 0 2 = true)
    (hBytes0 : (atom.bytes.drop 0).take 2 = [0x8b#8, 0x05#8])
    (hPre6 : sliceHasNoReloc atom.relocs 6 2 = true)
    (hBytes6 : (atom.bytes.drop 6).take 2 = [0x85#8, 0xc0#8])
    (hPre8 : sliceHasNoReloc atom.relocs 8 2 = true)
    (hBytes8 : (atom.bytes.drop 8).take 2 = [0x75#8, 0x08#8])
    (hPre10 : sliceHasNoReloc atom.relocs 10 3 = true)
    (hBytes10 : (atom.bytes.drop 10).take 3 = [0x48#8, 0x8d#8, 0x05#8])
    (hPre17 : sliceHasNoReloc atom.relocs 17 1 = true)
    (hBytes17 : (atom.bytes.drop 17).take 1 = [0xc3#8])
    (hRel0 : { offset := 2, kind := .pc32, target := .atom globalId 0,
               addend := (flagOff : Int) - 4 } ∈ atom.relocs)
    (hRel1 : { offset := 13, kind := .pc32, target := .atom globalId 0,
               addend := (-4) } ∈ atom.relocs)
    (hNotTls0 : notTlsPaired atom.relocs
      { offset := 2, kind := .pc32, target := .atom globalId 0, addend := (flagOff : Int) - 4 })
    (hNotTls1 : notTlsPaired atom.relocs
      { offset := 13, kind := .pc32, target := .atom globalId 0, addend := (-4) }) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx
      { cc := sysv6Cc
        stackNeed := 0
        spec :=
          { cc := ccSysv6
            pre := fun _ => X86.ptsToU32 (pl.atomAddr globalId + BitVec.ofNat 64 flagOff) q 0#32
            post := fun _ rets =>
              ⌜rets = [.int .w64 (pl.atomAddr globalId)]⌝ ∗
              X86.ptsToU32 (pl.atomAddr globalId + BitVec.ofNat 64 flagOff) q 0#32 } } := by
  intro rb retAddr stkCap _hAlign _hDf _hCap
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  simp only [Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
      X86.ptsToU32 (pl.atomAddr globalId + BitVec.ofNat 64 flagOff) q 0#32)) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr atom.id
  -- Extract 6-byte `mov eax, [rip + disp0]` at offset 0
  have hpc0 := codeAtomRealizesSlice_pc32_plt32 hreal hRel0 (Or.inl rfl) hNotTls0
  rcases slice_word32_take4 hpc0.1 with ⟨b0, b1, b2, b3, htk0, hw0⟩
  have hpre0 := codeAtomRealizesSlice_slice_eq_of_bool hreal hPre0
  rw [hBytes0] at hpre0
  have hlenS := (codeAtomRealizesSlice_bounds hreal).1
  have hslice0 : (slice.drop 0).take 6 = [0x8b#8, 0x05#8, b0, b1, b2, b3] := by
    have hsplit : (slice.drop 0).take 6 = (slice.drop 0).take 2 ++ (slice.drop 2).take 4 := by
      have := List.take_add (l := slice) (i := 2) (j := 4)
      simpa using this
    rw [hsplit, hpre0, htk0]; rfl
  have hcode0 : X86.codeAt (pl.atomAddr atom.id) slice ⊢ X86.codeAt (base + 0#64) [0x8b#8, 0x05#8, b0, b1, b2, b3] := by
    have hs := codeAt_atom_subslice hreal (off := 0) (len := 6) (by omega)
    rw [hslice0] at hs; exact hs
  have haddr0 : base + 6#64 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.atomAddr globalId + BitVec.ofNat 64 flagOff := by
    rw [hw0]
    have ht := hpc0.2.2.2 6
    simpa [base, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget,
      BitVec.ofInt_natCast] using ht
  -- 0x00: mov eax, [rip + disp0]
  refine step_bind hcode0
    (by
      have h := step_mov_reg32_rip_mem32 (cfg := cfg) (pc := base + 0#64)
        (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
        (bs := [0x8b#8, 0x05#8, b0, b1, b2, b3]) (dst := .rax) (rb := rb) (q := q) (v := 0#32)
        (hext _) (by simp) (by simp) (decode_mov_eax_rip32 b0 b1 b2 b3)
      simpa only [show ([0x8b#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length = 6 from rfl,
        BitVec.add_zero, haddr0] using h) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax 0#64
  -- 0x06: test eax, eax (85 c0)
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 6) (len := 2)
      (sub := [0x85#8, 0xc0#8]) hPre6 (by omega) hBytes6)
    (by simpa [bv64_add_ofNat base 6 2] using (step_test_reg32_reg32 (cfg := cfg) (pc := base + 6#64)
      (bs := [0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) fun rb2 h2 => ?_
  have h2g : ∀ r : Reg64, rb2.readReg64 r = rb1.readReg64 r := fun r => agreeExcept_readReg64 h2 r (by simp)
  have hjne : X86.evalCond .ne rb2.rflags = false := by
    rw [agreeExcept_evalCond_af h2 .ne]
    simp only [rflags_setRFlags, rb1, readReg64_writeReg64_self]
    exact cond_ne_test32_zero_false _
  -- 0x08: jne 0x12 (75 08) — not taken
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 8) (len := 2)
      (sub := [0x75#8, 0x08#8]) hPre8 (by omega) hBytes8)
    (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 8#64) (cc := .ne) (disp := 8#64)
        (bs := [0x75#8, 0x08#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      simp only [hjne, Bool.false_eq_true, ↓reduceIte,
        show ([0x75#8, 0x08#8] : List (BitVec 8)).length = 2 from rfl, bv64_add_ofNat base 8 2] at h
      exact h) (by sep_perm) ?_
  -- Extract 7-byte `lea rax, [rip + disp1]` at offset 10
  have hpc1 := codeAtomRealizesSlice_pc32_plt32 hreal hRel1 (Or.inl rfl) hNotTls1
  rcases slice_word32_take4 hpc1.1 with ⟨c0, c1, c2, c3, htk1, hw1⟩
  have hpre10 := codeAtomRealizesSlice_slice_eq_of_bool hreal hPre10
  rw [hBytes10] at hpre10
  have hslice10 : (slice.drop 10).take 7 = [0x48#8, 0x8d#8, 0x05#8, c0, c1, c2, c3] := by
    have hsplit : (slice.drop 10).take 7 = (slice.drop 10).take 3 ++ (slice.drop 13).take 4 := by
      have := List.take_add (l := slice.drop 10) (i := 3) (j := 4)
      simpa [List.drop_drop] using this
    rw [hsplit, hpre10, htk1]; rfl
  have hcode10 : X86.codeAt (pl.atomAddr atom.id) slice ⊢ X86.codeAt (base + 10#64) [0x48#8, 0x8d#8, 0x05#8, c0, c1, c2, c3] := by
    have hs := codeAt_atom_subslice hreal (off := 10) (len := 7) (by omega)
    rw [hslice10] at hs; exact hs
  have haddr1 : base + BitVec.ofNat 64 (10 + 7) + (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64 =
      pl.atomAddr globalId := by
    rw [hw1]
    have ht := hpc1.2.2.2 17
    simpa [base, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget] using ht
  -- 0x0a: lea rax, [rip + disp1]
  refine step_bind hcode10
    (by
      have h := step_lea_rip (cfg := cfg) (pc := base + 10#64)
        (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x05#8, c0, c1, c2, c3]) (dst := .rax) (rb := rb2)
        (hext _) (by simp) (by simp) (decode_lea_rax_rip32 c0 c1 c2 c3)
      rw [show ([0x48#8, 0x8d#8, 0x05#8, c0, c1, c2, c3] : List (BitVec 8)).length = 7 from rfl,
          bv64_add_ofNat base 10 7, haddr1] at h
      exact h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rax (pl.atomAddr globalId)
  -- 0x11: ret (c3)
  have hrsp3 : rb3.readReg64 .rsp = rb.readReg64 .rsp := by
    simp [rb3, h2g .rsp, rb1, readReg64_writeReg64_of_ne]
  have hret := step_ret (cfg := cfg) (pc := base + 17#64) (retAddr := retAddr) (rb := rb3) (q := .full) (hext _)
  rw [hrsp3] at hret
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ (codeAt_atom_noReloc_eq hreal (off := 17) (len := 1)
      (sub := [0xc3#8]) hPre17 (by omega) hBytes17))
      (by unfold X86.retSlot; sep_perm))
    (fun pc' => by
      refine finish_fnSpec_post
        (rb := rb) (rb' := rb3.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))
        (Drop := ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 17#64) [0xc3#8])
        (PostFn := fun rbOut =>
          ⌜([Val.int .w64 (rbOut.readReg64 .rax)] : List Val) = [Val.int .w64 (pl.atomAddr globalId)]⌝ ∗
          X86.ptsToU32 (pl.atomAddr globalId + BitVec.ofNat 64 flagOff) q 0#32)
        (sysvPreserved_of_same_calleeSaved
          (by simp [readReg64_writeReg64_self])
          (by rw [rflags_writeReg64, rflags_writeReg64, agreeExcept_df h2]; rfl)
          (by simp [rb3, h2g .rbx, rb1, readReg64_writeReg64_of_ne])
          (by simp [rb3, h2g .rbp, rb1, readReg64_writeReg64_of_ne])
          (by simp [rb3, h2g .r12, rb1, readReg64_writeReg64_of_ne])
          (by simp [rb3, h2g .r13, rb1, readReg64_writeReg64_of_ne])
          (by simp [rb3, h2g .r14, rb1, readReg64_writeReg64_of_ne])
          (by simp [rb3, h2g .r15, rb1, readReg64_writeReg64_of_ne])) ?_
      have hrax : (rb3.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax = pl.atomAddr globalId := by
        simp [rb3, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
      refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
        _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb3.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
          X86.ptsToU32 (pl.atomAddr globalId + BitVec.ofNat 64 flagOff) q 0#32) ∗
          (ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 17#64) [0xc3#8]))) ?_
      exact X86.sepConj_mono_left _ (X86.Entails.trans
        (X86.pure_sepConj_intro_left
          (by simp [hrax] : ([Val.int .w64 ((rb3.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax)] : List Val) = [Val.int .w64 (pl.atomAddr globalId)])
          (X86.Entails.refl _)) (by sep_perm)))
    (X86.Reaches.frame _ hret)

/-- Verified `std::io::stdio::stdin()` on the already-initialized fast path (`Once = 0`). -/
public theorem stdin_fast_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {q : Dfrac}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr stdinSym = pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtomId)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtom pl) :
    FnSpecAt cfg (pl.symAddr stdinSym) ctx (stdinFastFnSpec pl q) := by
  rw [hAddr]
  exact stdio_once_fast_fnSpecAt (atom := rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtom)
    (globalId := rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId) (flagOff := 0x30) (q := q)
    hPure hAtom (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun r hr => by simp [rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtom] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)
    (fun r hr => by simp [rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtom] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)

/-- Verified `std::io::stdio::stdout()` on the already-initialized fast path (`Once = 0`). -/
public theorem stdout_fast_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {q : Dfrac}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr stdoutSym = pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtomId)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtom pl) :
    FnSpecAt cfg (pl.symAddr stdoutSym) ctx (stdoutFastFnSpec pl q) := by
  rw [hAddr]
  exact stdio_once_fast_fnSpecAt (atom := rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtom)
    (globalId := rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId) (flagOff := 0x38) (q := q)
    hPure hAtom (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun r hr => by simp [rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtom] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)
    (fun r hr => by simp [rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtom] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)

/-- Verified `<std::io::stdio::StdinLock as std::io::BufRead>::consume(&mut self, amt)`. -/
public theorem stdin_lock_consume_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {lockPtr brPtr pos filled amt : BitVec 64} {q : Dfrac}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr stdinLockConsumeSym =
      pl.atomAddr rNvXs8_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consumeAtomId)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvXs8_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consumeAtom pl) :
    FnSpecAt cfg (pl.symAddr stdinLockConsumeSym) ctx
      (stdinLockConsumeFnSpec lockPtr brPtr pos filled amt q) := by
  intro rb retAddr stkCap _hAlign _hDf _hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvXs8_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consumeAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [stdinLockConsumeFnSpec, bufReaderCursorFields]
  simp only [Helpers.readCallConvArgs_sysv6]
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb.readReg64 .rdi = lockPtr ∧ rb.readReg64 .rsi = amt⌝ ∗
    (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
      X86.ptsToU64 lockPtr q brPtr ∗
      X86.ptsToU64 (brPtr + 0x18#64) .full pos ∗
      X86.ptsToU64 (brPtr + 0x20#64) .full filled)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrdi, hrsi⟩ => ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvXs8_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consumeAtom.id
  -- 0x00: mov rax, [rdi] (48 8b 07)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x00) (len := 3)
      (sub := [0x48#8, 0x8b#8, 0x07#8]) (by decide) (by decide) (by decide))
    (by simpa [BitVec.add_zero, hrdi] using (step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0#64)
      (disp := 0#64) (bs := [0x48#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .rdi)
      (rb := rb) (q := q) (v := brPtr) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax brPtr
  -- 0x03: add rsi, [rax + 0x18] (48 03 70 18)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x03) (len := 4)
      (sub := [0x48#8, 0x03#8, 0x70#8, 0x18#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_add_reg64_mem64 (cfg := cfg) (pc := base + 3#64) (disp := 0x18#64)
        (bs := [0x48#8, 0x03#8, 0x70#8, 0x18#8]) (dst := .rsi) (base := .rax)
        (rb := rb1) (q := .full) (v := pos) (hext _) (by decide) (by decide) (by decide)
      have hax : rb1.readReg64 .rax = brPtr := readReg64_writeReg64_self rb .rax brPtr
      have hsi : rb1.readReg64 .rsi = amt := by rw [readReg64_writeReg64_of_ne _ (by decide), hrsi]
      simpa [bv64_add_ofNat base 3 4, hax, hsi] using h) (by sep_perm) ?_
  let rb2 := (rb1.writeReg64 .rsi (amt + pos)).setRFlags
    (X86.computeAdd .Q64 amt pos false rb1.rflags.df).2
  -- 0x07: mov rcx, [rax + 0x20] (48 8b 48 20)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x07) (len := 4)
      (sub := [0x48#8, 0x8b#8, 0x48#8, 0x20#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 7#64) (disp := 0x20#64)
        (bs := [0x48#8, 0x8b#8, 0x48#8, 0x20#8]) (dst := .rcx) (base := .rax)
        (rb := rb2) (q := .full) (v := filled) (hext _) (by decide) (by decide) (by decide)
      have hax : rb2.readReg64 .rax = brPtr := by
        simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
      simpa [bv64_add_ofNat base 7 4, hax] using h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rcx filled
  -- 0x0b: cmp rcx, rsi (48 39 f1)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0b) (len := 3)
      (sub := [0x48#8, 0x39#8, 0xf1#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 0x0b 3] using (step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x0b#64)
      (bs := [0x48#8, 0x39#8, 0xf1#8]) (r1 := .rcx) (r2 := .rsi) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rf3 := (X86.computeSub .Q64 (rb3.readReg64 .rcx) (rb3.readReg64 .rsi) false rb3.rflags.df).2
  let rb4 := rb3.setRFlags rf3
  -- 0x0e: cmovb rsi, rcx (48 0f 42 f1)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0e) (len := 4)
      (sub := [0x48#8, 0x0f#8, 0x42#8, 0xf1#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 0x0e 4] using (step_cmovcc_reg64_reg64 (cfg := cfg) (pc := base + 0x0e#64)
      (bs := [0x48#8, 0x0f#8, 0x42#8, 0xf1#8]) (cc := .b) (dst := .rsi) (src := .rcx)
      (rb := rb4) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb5 := if X86.evalCond .b rb4.rflags then rb4.writeReg64 .rsi (rb4.readReg64 .rcx) else rb4
  have hsi5 : rb5.readReg64 .rsi = if filled < amt + pos then filled else amt + pos := by
    have hcx3 : rb3.readReg64 .rcx = filled := readReg64_writeReg64_self _ _ _
    have hsi3 : rb3.readReg64 .rsi = amt + pos := by
      simp [rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
    have hcond : X86.evalCond .b rb4.rflags = decide (filled < amt + pos) := by
      dsimp only [rb4, rf3, rflags_setRFlags, X86.evalCond, X86.computeSub]
      rw [hcx3, hsi3]
      have hm : ∀ x : BitVec 64, (x &&& X86.opSizeMask .Q64) = x := fun x => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : X86.opSizeMask .Q64 = BitVec.allOnes 64 := rfl
        rw [h1, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]; simp [hi]
      simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hlt : filled < amt + pos
      · have hnat : filled.toNat < (amt + pos).toNat := BitVec.lt_def.mp hlt
        simp only [hlt, decide_eq_true hnat, decide_true]
      · have hnat : ¬ (filled.toNat < (amt + pos).toNat) := fun h => hlt (BitVec.lt_def.mpr h)
        simp only [hlt, decide_eq_false hnat, decide_false]
    dsimp only [rb5]
    rw [hcond]
    by_cases hlt : filled < amt + pos
    · simp [hlt, rb4, hcx3, readReg64_setRFlags, readReg64_writeReg64_self]
    · simp [hlt, rb4, hsi3, readReg64_setRFlags]
  have hax5 : rb5.readReg64 .rax = brPtr := by
    dsimp only [rb5]
    split <;> simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  -- 0x12: mov [rax + 0x18], rsi (48 89 70 18)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x12) (len := 4)
      (sub := [0x48#8, 0x89#8, 0x70#8, 0x18#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x12#64) (disp := 0x18#64)
        (bs := [0x48#8, 0x89#8, 0x70#8, 0x18#8]) (base := .rax) (src := .rsi)
        (rb := rb5) (vOld := pos) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat base 0x12 4, hax5, hsi5] using h) (by sep_perm) ?_
  -- 0x16: ret (c3)
  have hrsp5 : rb5.readReg64 .rsp = rb.readReg64 .rsp := by
    dsimp only [rb5]
    split <;> simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  have hret := step_ret (cfg := cfg) (pc := base + 0x16#64) (retAddr := retAddr) (rb := rb5) (q := .full) (hext _)
  rw [hrsp5] at hret
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ (codeAt_atom_noReloc_eq hreal (off := 0x16) (len := 1)
      (sub := [0xc3#8]) (by decide) (by decide) (by decide)))
      (by unfold X86.retSlot; sep_perm))
    (fun pc' => by
      refine finish_fnSpec_post
        (rb := rb) (rb' := rb5.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))
        (Drop := ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 0x16#64) [0xc3#8])
        (PostFn := fun _ =>
          X86.ptsToU64 lockPtr q brPtr ∗
          X86.ptsToU64 (brPtr + 0x18#64) .full (if filled < amt + pos then filled else amt + pos) ∗
          X86.ptsToU64 (brPtr + 0x20#64) .full filled)
        (sysvPreserved_of_same_calleeSaved
          (by simp [readReg64_writeReg64_self])
          (by dsimp only [rb5]; split <;> simp [rb4, rf3, rb3, rb2, rb1, X86.computeSub, X86.computeAdd, rflags_writeReg64, rflags_setRFlags])
          (by dsimp only [rb5]; split <;> simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by dsimp only [rb5]; split <;> simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by dsimp only [rb5]; split <;> simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by dsimp only [rb5]; split <;> simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by dsimp only [rb5]; split <;> simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by dsimp only [rb5]; split <;> simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])) ?_
      refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
        _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb5.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
          X86.ptsToU64 lockPtr q brPtr ∗
          X86.ptsToU64 (brPtr + 0x18#64) .full (if filled < amt + pos then filled else amt + pos) ∗
          X86.ptsToU64 (brPtr + 0x20#64) .full filled) ∗
          (ctx ∗ X86.codeAt base slice ∗ X86.codeAt (base + 0x16#64) [0xc3#8]))) (X86.Entails.refl _))
    (X86.Reaches.frame _ hret)

/-- Verified `<std::io::stdio::Stdout as std::io::Write>::flush(&mut Stdout)` forwarding to
    `<&std::io::stdio::Stdout as std::io::Write>::flush`. -/
public theorem stdout_flush_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {stdoutPtr : BitVec 64} {P Q : X86.SepProp} {refStackNeed : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr stdoutFlushSym =
      pl.atomAddr rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtomId)
    (hRefDef : pl.isUndefWeakTarget (.sym stdoutRefFlushSym false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom pl)
    (hGotRef : ctx ⊢ GotSlotFrozen pl (.sym stdoutRefFlushSym false))
    (hRef : FnSpecAt cfg (pl.symAddr stdoutRefFlushSym) ctx
      (stdoutRefFlushFnSpec stdoutPtr P Q refStackNeed)) :
    FnSpecAt cfg (pl.symAddr stdoutFlushSym) ctx (stdoutFlushFnSpec stdoutPtr P Q refStackNeed) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [stdoutFlushFnSpec] at hCap ⊢
  simp only [Helpers.readCallConvArgs_sysv6, Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb.readReg64 .rdi = stdoutPtr⌝ ∗
    (X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ ctx ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hrdi => ?_
  refine reaches_stackBytes_bounds fun hrspGe h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom.id
  let rsp0 := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
      (split_stack_24 rsp0 (by omega))))) ?_
  -- 0x00: push rbp (55)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8]) (by decide) (by decide) (by decide))
    (by simpa [BitVec.add_zero] using (step_push_reg64 (cfg := cfg) (pc := base + 0#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp0 - 8#64)
  -- 0x01: mov rbp, rsp (48 89 e5)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (sub := [0x48#8, 0x89#8, 0xe5#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 1 3, rb1, readReg64_writeReg64_self] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp (rsp0 - 8#64)
  -- 0x04: sub rsp, 0x10 (48 83 ec 10)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 4) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 4#64) (imm := 0x10#64)
        (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (r := .rsp) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      have hr : rb2.readReg64 .rsp = rsp0 - 8#64 := by simp [rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
      have hs : rsp0 - 8#64 - 0x10#64 = rsp0 - 24#64 := by bv_omega
      simpa [bv64_add_ofNat base 4 4, hr, hs] using h) (by sep_perm) ?_
  let rb3 := (rb2.writeReg64 .rsp (rsp0 - 24#64)).setRFlags
    (X86.computeSub .Q64 (rsp0 - 8#64) 0x10#64 false rb2.rflags.df).2
  -- 0x08: mov [rbp - 8], rdi (48 89 7d f8)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 8) (len := 4) (sub := [0x48#8, 0x89#8, 0x7d#8, 0xf8#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 8#64) (disp := (-8 : BitVec 64))
        (bs := [0x48#8, 0x89#8, 0x7d#8, 0xf8#8]) (base := .rbp) (src := .rdi) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      have ha : rb3.readReg64 .rbp + (-8 : BitVec 64) = rsp0 - 16#64 := by
        simp [rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      have hdi : rb3.readReg64 .rdi = stdoutPtr := by
        simp [rb3, rb2, rb1, hrdi, readReg64_setRFlags, readReg64_writeReg64_of_ne]
      dsimp only at h
      rw [show ([0x48#8, 0x89#8, 0x7d#8, 0xf8#8] : List (BitVec 8)).length = 4 from rfl,
          bv64_add_ofNat base 8 4, ha, hdi] at h
      exact h) (by sep_perm) ?_
  -- 0x0c: lea rdi, [rbp - 8] (48 8d 7d f8) — immediately precedes GOT call at 0x10 (reloc 0x12)
  refine step_bind (codeAt_atom_pre_got_eq hreal (off := 0x0c) (len := 4) (sub := [0x48#8, 0x8d#8, 0x7d#8, 0xf8#8])
      (r := { offset := 0x12, kind := .gotpcrel, target := .sym stdoutRefFlushSym false, addend := (-4) })
      (a2 := 0x15#8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      (by decide) (by decide))
    (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x0c#64) (disp := (-8 : BitVec 64))
        (bs := [0x48#8, 0x8d#8, 0x7d#8, 0xf8#8]) (dst := .rdi) (base := .rbp) (rb := rb3)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb3.readReg64 .rbp + (-8 : BitVec 64) = rsp0 - 16#64 := by
        simp [rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      rw [show ([0x48#8, 0x8d#8, 0x7d#8, 0xf8#8] : List (BitVec 8)).length = 4 from rfl,
          bv64_add_ofNat base 0x0c 4, ha] at h
      exact h) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rdi (rsp0 - 16#64)
  -- 0x10: call *<&Stdout as Write>::flush@GOTPCREL(%rip)
  have hrsp4 : rb4.readReg64 .rsp = rsp0 - 24#64 := by
    simp [rb4, rb3, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hdf4 : rb4.rflags.df = false := by
    simp [rb4, rb3, rb2, rb1, hDf, X86.computeSub, rflags_writeReg64, rflags_setRFlags]
  have hAlign24 : X86.rspAligned16 (rsp0 - 24#64) := by
    have h1 := rspAlignedEntry_sub8_aligned16 hAlign (by omega)
    have h2 := rspAligned16_sub_aligned16 h1 (k := 16) (by decide)
      (by rw [bv64_toNat_sub_of_le (by omega)]; omega)
    have heq : rsp0 - 8#64 - 16#64 = rsp0 - 24#64 := by bv_omega
    rw [← heq]; exact h2
  have hrsp24Ge : 8 ≤ (rsp0 - 24#64).toNat := by
    rw [bv64_toNat_sub_of_le (by dsimp only [rsp0]; omega)]; dsimp only [rsp0]; omega
  rcases atom_got6_slice hreal (r := { offset := 0x12, kind := .gotpcrel, target := .sym stdoutRefFlushSym false, addend := (-4) })
    (a2 := 0x15#8) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (Or.inl rfl)
    (by decide) with ⟨s1, s2, s3, s4, s5, s6, hsub, hchk⟩
  have hcodeCall : X86.codeAt base slice ⊢ X86.codeAt (base + 0x10#64) [s1, s2, s3, s4, s5, s6] := by
    have hs := codeAt_atom_subslice hreal (off := 0x10) (len := 6) (by decide)
    rw [show (slice.drop 0x10).take 6 = [s1, s2, s3, s4, s5, s6] from by simpa using hsub] at hs; exact hs
  have hRefAt : FnSpecAt cfg (pl.codeTargetBase (.sym stdoutRefFlushSym false)) ctx
      (stdoutRefFlushFnSpec stdoutPtr P Q refStackNeed) := by
    simpa [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hRefDef] using hRef
  have hCall := step_got_call (runCfg := cfg) (pl := pl) (base := base) (off := 0x10)
    (r := { offset := 0x12, kind := .gotpcrel, target := .sym stdoutRefFlushSym false, addend := (-4) })
    (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (ctx := ctx)
    (fnSpec := stdoutRefFlushFnSpec stdoutPtr P Q refStackNeed) (rb := rb4) (cap := stkCap - 24)
    (hext _) (hext _) rfl rfl rfl hRefDef hGotRef rsp_not_in_sysv6Cc_argLocs'
    (by rw [hrsp4]; exact hAlign24) (by rw [hrsp4]; exact hrsp24Ge) hdf4
    (by dsimp only [stdoutRefFlushFnSpec]; omega) hRefAt hchk
  have hdi4 : rb4.readReg64 .rdi = rsp0 - 16#64 := readReg64_writeReg64_self _ _ _
  dsimp only [stdoutRefFlushFnSpec] at hCall
  simp only [Helpers.readCallConvArgs_sysv6, Helpers.readCallConvRets_sysv6, hrsp4, hdi4] at hCall
  refine step_bind_exists_pure hcodeCall hCall (by sep_perm) fun rb5 h5 => ?_
  -- 0x16: add rsp, 0x10 (48 83 c4 10)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x16) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x16#64) (imm := 0x10#64)
        (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (r := .rsp) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      have hs : rsp0 - 24#64 + 0x10#64 = rsp0 - 8#64 := by bv_omega
      simpa [bv64_add_ofNat base 0x16 4, h5.1, hs] using h) (by sep_perm) ?_
  let rb6 := (rb5.writeReg64 .rsp (rsp0 - 8#64)).setRFlags
    (X86.computeAdd .Q64 (rsp0 - 24#64) 0x10#64 false rb5.rflags.df).2
  -- 0x1a: pop rbp (5d)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x1a) (len := 1) (sub := [0x5d#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x1a#64) (bs := [0x5d#8]) (dst := .rbp)
        (rb := rb6) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
      have hr : rb6.readReg64 .rsp = rsp0 - 8#64 := by simp [rb6, readReg64_setRFlags, readReg64_writeReg64_self]
      simpa [bv64_add_ofNat base 0x1a 1, hr] using h) (by sep_perm) ?_
  let rb7 := (rb6.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  -- Rejoin 24B stack frame
  refine X86.Reaches.bupd_left
    (Q := X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
      ⌜([Val.int .w64 (rb5.readReg64 .rax)] : List Val) = [Val.int .w64 0#64]⌝ ∗ Q)
    (by
      have hj := join_stack_24 rsp0 (cap := stkCap) (by omega) h264 (rb.readReg64 .rbp) stdoutPtr
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
              X86.ptsToU64 (rsp0 - 16#64) .full stdoutPtr ∗
              X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.stackBytes (rsp0 - 24#64) (stkCap - 24)) ∗
            (X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp0 retAddr ∗
              ⌜([Val.int .w64 (rb5.readReg64 .rax)] : List Val) = [Val.int .w64 0#64]⌝ ∗ Q))) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ hj)
        (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm)))) ?_
  -- 0x1b: ret (c3)
  have hrsp7 : rb7.readReg64 .rsp = rsp0 := by
    simp [rb7, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
  have hret := step_ret (cfg := cfg) (pc := base + 0x1b#64) (retAddr := retAddr) (rb := rb7) (q := .full) (hext _)
  rw [hrsp7] at hret
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ (codeAt_atom_noReloc_eq hreal (off := 0x1b) (len := 1)
      (sub := [0xc3#8]) (by decide) (by decide) (by decide)))
      (by unfold X86.retSlot; sep_perm))
    (fun pc' => by
      have hdf5 : rb5.rflags.df = false := by
        have := h5.2.2.1
        rw [show (rb4.writeReg64 .rsp (rsp0 - 24#64 - 8#64)).rflags.df = false from hdf4] at this
        exact this
      refine finish_fnSpec_post
        (rb := rb) (rb' := rb7.writeReg64 .rsp (rsp0 + 8#64))
        (Drop := X86.codeAt (base + 0x1b#64) [0xc3#8])
        (PostFn := fun rbOut => ⌜([Val.int .w64 (rbOut.readReg64 .rax)] : List Val) = [Val.int .w64 0#64]⌝ ∗ Q)
        (sysvPreserved_of_same_calleeSaved
          (by simp [rsp0, readReg64_writeReg64_self])
          (by simp [rb7, rb6, hdf5, hDf, X86.computeAdd, rflags_writeReg64, rflags_setRFlags])
          (by have := sysvPreserved_gpr h5.2 .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .rbx = rb5.readReg64 .rbx by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by simp [rb7, readReg64_writeReg64_self, readReg64_writeReg64_of_ne])
          (by have := sysvPreserved_gpr h5.2 .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .r12 = rb5.readReg64 .r12 by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by have := sysvPreserved_gpr h5.2 .r13 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .r13 = rb5.readReg64 .r13 by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by have := sysvPreserved_gpr h5.2 .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .r14 = rb5.readReg64 .r14 by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by have := sysvPreserved_gpr h5.2 .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .r15 = rb5.readReg64 .r15 by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])) ?_
      have haxEq : (rb7.writeReg64 .rsp (rsp0 + 8#64)).readReg64 .rax = rb5.readReg64 .rax := by
        simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne]
      rw [haxEq]
      unfold X86.retSlot; sep_perm)
    (X86.Reaches.frame _ hret)

/-- Verified `<std::io::stdio::Stdout as std::io::Write>::write_all(&mut Stdout, buf)` forwarding to
    `<&std::io::stdio::Stdout as std::io::Write>::write_all`. -/
public theorem stdout_write_all_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {stdoutPtr bufPtr bufLen : BitVec 64} {P Q : X86.SepProp}
    {refStackNeed : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr stdoutWriteAllSym =
      pl.atomAddr rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtomId)
    (hRefDef : pl.isUndefWeakTarget (.sym stdoutRefWriteAllSym false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom pl)
    (hGotRef : ctx ⊢ GotSlotFrozen pl (.sym stdoutRefWriteAllSym false))
    (hRef : FnSpecAt cfg (pl.symAddr stdoutRefWriteAllSym) ctx
      (stdoutRefWriteAllFnSpec stdoutPtr bufPtr bufLen P Q refStackNeed)) :
    FnSpecAt cfg (pl.symAddr stdoutWriteAllSym) ctx
      (stdoutWriteAllFnSpec stdoutPtr bufPtr bufLen P Q refStackNeed) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [stdoutWriteAllFnSpec] at hCap ⊢
  simp only [Helpers.readCallConvArgs_sysv6, Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb.readReg64 .rdi = stdoutPtr ∧ rb.readReg64 .rsi = bufPtr ∧ rb.readReg64 .rdx = bufLen⌝ ∗
    (X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ ctx ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrdi, hrsi, hrdx⟩ => ?_
  refine reaches_stackBytes_bounds fun hrspGe h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom.id
  let rsp0 := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
      (split_stack_24 rsp0 (by omega))))) ?_
  -- 0x00: push rbp; 0x01: mov rbp, rsp; 0x04: sub rsp, 0x10; 0x08: mov [rbp-8], rdi; 0x0c: lea rdi, [rbp-8]
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8]) (by decide) (by decide) (by decide))
    (by simpa [BitVec.add_zero] using (step_push_reg64 (cfg := cfg) (pc := base + 0#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp0 - 8#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (sub := [0x48#8, 0x89#8, 0xe5#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 1 3, rb1, readReg64_writeReg64_self] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp (rsp0 - 8#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 4) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 4#64) (imm := 0x10#64)
        (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (r := .rsp) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      have hr : rb2.readReg64 .rsp = rsp0 - 8#64 := by simp [rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
      have hs : rsp0 - 8#64 - 0x10#64 = rsp0 - 24#64 := by bv_omega
      simpa [bv64_add_ofNat base 4 4, hr, hs] using h) (by sep_perm) ?_
  let rb3 := (rb2.writeReg64 .rsp (rsp0 - 24#64)).setRFlags
    (X86.computeSub .Q64 (rsp0 - 8#64) 0x10#64 false rb2.rflags.df).2
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 8) (len := 4) (sub := [0x48#8, 0x89#8, 0x7d#8, 0xf8#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 8#64) (disp := (-8 : BitVec 64))
        (bs := [0x48#8, 0x89#8, 0x7d#8, 0xf8#8]) (base := .rbp) (src := .rdi) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      have ha : rb3.readReg64 .rbp + (-8 : BitVec 64) = rsp0 - 16#64 := by
        simp [rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      have hdi : rb3.readReg64 .rdi = stdoutPtr := by
        simp [rb3, rb2, rb1, hrdi, readReg64_setRFlags, readReg64_writeReg64_of_ne]
      dsimp only at h
      rw [show ([0x48#8, 0x89#8, 0x7d#8, 0xf8#8] : List (BitVec 8)).length = 4 from rfl,
          bv64_add_ofNat base 8 4, ha, hdi] at h
      exact h) (by sep_perm) ?_
  refine step_bind (codeAt_atom_pre_got_eq hreal (off := 0x0c) (len := 4) (sub := [0x48#8, 0x8d#8, 0x7d#8, 0xf8#8])
      (r := { offset := 0x12, kind := .gotpcrel, target := .sym stdoutRefWriteAllSym false, addend := (-4) })
      (a2 := 0x15#8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      (by decide) (by decide))
    (by
      have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x0c#64) (disp := (-8 : BitVec 64))
        (bs := [0x48#8, 0x8d#8, 0x7d#8, 0xf8#8]) (dst := .rdi) (base := .rbp) (rb := rb3)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb3.readReg64 .rbp + (-8 : BitVec 64) = rsp0 - 16#64 := by
        simp [rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      rw [show ([0x48#8, 0x8d#8, 0x7d#8, 0xf8#8] : List (BitVec 8)).length = 4 from rfl,
          bv64_add_ofNat base 0x0c 4, ha] at h
      exact h) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rdi (rsp0 - 16#64)
  -- 0x10: call *<&Stdout as Write>::write_all@GOTPCREL(%rip)
  have hrsp4 : rb4.readReg64 .rsp = rsp0 - 24#64 := by
    simp [rb4, rb3, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hdf4 : rb4.rflags.df = false := by
    simp [rb4, rb3, rb2, rb1, hDf, X86.computeSub, rflags_writeReg64, rflags_setRFlags]
  have hAlign24 : X86.rspAligned16 (rsp0 - 24#64) := by
    have h1 := rspAlignedEntry_sub8_aligned16 hAlign (by omega)
    have h2 := rspAligned16_sub_aligned16 h1 (k := 16) (by decide)
      (by rw [bv64_toNat_sub_of_le (by omega)]; omega)
    have heq : rsp0 - 8#64 - 16#64 = rsp0 - 24#64 := by bv_omega
    rw [← heq]; exact h2
  have hrsp24Ge : 8 ≤ (rsp0 - 24#64).toNat := by
    rw [bv64_toNat_sub_of_le (by dsimp only [rsp0]; omega)]; dsimp only [rsp0]; omega
  rcases atom_got6_slice hreal (r := { offset := 0x12, kind := .gotpcrel, target := .sym stdoutRefWriteAllSym false, addend := (-4) })
    (a2 := 0x15#8) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (Or.inl rfl)
    (by decide) with ⟨s1, s2, s3, s4, s5, s6, hsub, hchk⟩
  have hcodeCall : X86.codeAt base slice ⊢ X86.codeAt (base + 0x10#64) [s1, s2, s3, s4, s5, s6] := by
    have hs := codeAt_atom_subslice hreal (off := 0x10) (len := 6) (by decide)
    rw [show (slice.drop 0x10).take 6 = [s1, s2, s3, s4, s5, s6] from by simpa using hsub] at hs; exact hs
  have hRefAt : FnSpecAt cfg (pl.codeTargetBase (.sym stdoutRefWriteAllSym false)) ctx
      (stdoutRefWriteAllFnSpec stdoutPtr bufPtr bufLen P Q refStackNeed) := by
    simpa [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hRefDef] using hRef
  have hCall := step_got_call (runCfg := cfg) (pl := pl) (base := base) (off := 0x10)
    (r := { offset := 0x12, kind := .gotpcrel, target := .sym stdoutRefWriteAllSym false, addend := (-4) })
    (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (ctx := ctx)
    (fnSpec := stdoutRefWriteAllFnSpec stdoutPtr bufPtr bufLen P Q refStackNeed) (rb := rb4) (cap := stkCap - 24)
    (hext _) (hext _) rfl rfl rfl hRefDef hGotRef rsp_not_in_sysv6Cc_argLocs'
    (by rw [hrsp4]; exact hAlign24) (by rw [hrsp4]; exact hrsp24Ge) hdf4
    (by dsimp only [stdoutRefWriteAllFnSpec]; omega) hRefAt hchk
  have hdi4 : rb4.readReg64 .rdi = rsp0 - 16#64 := readReg64_writeReg64_self _ _ _
  have hsi4 : rb4.readReg64 .rsi = bufPtr := by
    simp [rb4, rb3, rb2, rb1, hrsi, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  have hdx4 : rb4.readReg64 .rdx = bufLen := by
    simp [rb4, rb3, rb2, rb1, hrdx, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  dsimp only [stdoutRefWriteAllFnSpec] at hCall
  simp only [Helpers.readCallConvArgs_sysv6, Helpers.readCallConvRets_sysv6, hrsp4, hdi4, hsi4, hdx4] at hCall
  have hprePair : P ⊢ (⌜True ∧ True⌝ ∗ P) :=
    X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ (X86.Entails.refl _)
  refine step_bind_exists_pure hcodeCall hCall
    (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hprePair) ?_
      sep_perm)
    fun rb5 h5 => ?_
  -- 0x16: add rsp, 0x10; 0x1a: pop rbp; 0x1b: ret
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x16) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x16#64) (imm := 0x10#64)
        (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (r := .rsp) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      have hs : rsp0 - 24#64 + 0x10#64 = rsp0 - 8#64 := by bv_omega
      simpa [bv64_add_ofNat base 0x16 4, h5.1, hs] using h) (by sep_perm) ?_
  let rb6 := (rb5.writeReg64 .rsp (rsp0 - 8#64)).setRFlags
    (X86.computeAdd .Q64 (rsp0 - 24#64) 0x10#64 false rb5.rflags.df).2
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x1a) (len := 1) (sub := [0x5d#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x1a#64) (bs := [0x5d#8]) (dst := .rbp)
        (rb := rb6) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
      have hr : rb6.readReg64 .rsp = rsp0 - 8#64 := by simp [rb6, readReg64_setRFlags, readReg64_writeReg64_self]
      simpa [bv64_add_ofNat base 0x1a 1, hr] using h) (by sep_perm) ?_
  let rb7 := (rb6.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  refine X86.Reaches.bupd_left
    (Q := X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
      ⌜([Val.int .w64 (rb5.readReg64 .rax)] : List Val) = [Val.int .w64 0#64]⌝ ∗ Q)
    (by
      have hj := join_stack_24 rsp0 (cap := stkCap) (by omega) h264 (rb.readReg64 .rbp) stdoutPtr
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
              X86.ptsToU64 (rsp0 - 16#64) .full stdoutPtr ∗
              X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.stackBytes (rsp0 - 24#64) (stkCap - 24)) ∗
            (X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp0 retAddr ∗
              ⌜([Val.int .w64 (rb5.readReg64 .rax)] : List Val) = [Val.int .w64 0#64]⌝ ∗ Q))) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ hj)
        (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm)))) ?_
  have hrsp7 : rb7.readReg64 .rsp = rsp0 := by
    simp [rb7, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
  have hret := step_ret (cfg := cfg) (pc := base + 0x1b#64) (retAddr := retAddr) (rb := rb7) (q := .full) (hext _)
  rw [hrsp7] at hret
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ (codeAt_atom_noReloc_eq hreal (off := 0x1b) (len := 1)
      (sub := [0xc3#8]) (by decide) (by decide) (by decide)))
      (by unfold X86.retSlot; sep_perm))
    (fun pc' => by
      have hdf5 : rb5.rflags.df = false := by
        have := h5.2.2.1
        rw [show (rb4.writeReg64 .rsp (rsp0 - 24#64 - 8#64)).rflags.df = false from hdf4] at this
        exact this
      refine finish_fnSpec_post
        (rb := rb) (rb' := rb7.writeReg64 .rsp (rsp0 + 8#64))
        (Drop := X86.codeAt (base + 0x1b#64) [0xc3#8])
        (PostFn := fun rbOut => ⌜([Val.int .w64 (rbOut.readReg64 .rax)] : List Val) = [Val.int .w64 0#64]⌝ ∗ Q)
        (sysvPreserved_of_same_calleeSaved
          (by simp [rsp0, readReg64_writeReg64_self])
          (by simp [rb7, rb6, hdf5, hDf, X86.computeAdd, rflags_writeReg64, rflags_setRFlags])
          (by have := sysvPreserved_gpr h5.2 .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .rbx = rb5.readReg64 .rbx by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by simp [rb7, readReg64_writeReg64_self, readReg64_writeReg64_of_ne])
          (by have := sysvPreserved_gpr h5.2 .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .r12 = rb5.readReg64 .r12 by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by have := sysvPreserved_gpr h5.2 .r13 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .r13 = rb5.readReg64 .r13 by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by have := sysvPreserved_gpr h5.2 .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .r14 = rb5.readReg64 .r14 by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
          (by have := sysvPreserved_gpr h5.2 .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
              rw [readReg64_writeReg64_of_ne _ (by decide), show rb7.readReg64 .r15 = rb5.readReg64 .r15 by
                simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne], this]
              simp [rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])) ?_
      have haxEq : (rb7.writeReg64 .rsp (rsp0 + 8#64)).readReg64 .rax = rb5.readReg64 .rax := by
        simp [rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne]
      rw [haxEq]
      unfold X86.retSlot; sep_perm)
    (X86.Reaches.frame _ hret)

/-! ## 3. `core::fmt::Formatter::write_str` & `core::slice::sort::stable::drift::sqrt_approx` -/

/-- Verified `core::fmt::Formatter::write_str(&mut Formatter, s: &str)`:
    indirect tail-call dispatch through `Formatter`'s `(bufData, bufVtable)` to
    `vtable[+0x18](bufData, sPtr, sLen)`. -/
public theorem formatter_write_str_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {fmtPtr bufData bufVtable writeStrFn sPtr sLen : BitVec 64}
    {qFmt qVt : Dfrac} {P Q : List Val → X86.SepProp} {calleeStackNeed : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr formatterWriteStrSym =
      pl.atomAddr rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter9write_strAtomId)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter9write_strAtom pl)
    (hCallee : FnSpecAt cfg writeStrFn ctx
      { cc := sysv6Cc
        stackNeed := calleeStackNeed
        spec :=
          { cc := ccSysv6
            pre := fun args => match args with
              | a0 :: a1 :: a2 :: _ => P [a0, a1, a2]
              | _ => ⌜False⌝
            post := fun _ rets => Q rets } }) :
    FnSpecAt cfg (pl.symAddr formatterWriteStrSym) ctx
      (formatterWriteStrFnSpec fmtPtr bufData bufVtable writeStrFn sPtr sLen qFmt qVt P Q calleeStackNeed) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter9write_strAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [formatterWriteStrFnSpec] at hCap ⊢
  simp only [Helpers.readCallConvArgs_sysv6, Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb.readReg64 .rdi = fmtPtr ∧ rb.readReg64 .rsi = sPtr ∧ rb.readReg64 .rdx = sLen⌝ ∗
    (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
      X86.ptsToU64 fmtPtr qFmt bufData ∗
      X86.ptsToU64 (fmtPtr + 0x08#64) qFmt bufVtable ∗
      X86.ptsToU64 (bufVtable + 0x18#64) qVt writeStrFn ∗
      P [.int .w64 bufData, .int .w64 sPtr, .int .w64 sLen] ∗
      tlsRes .none ∗ x86V4Arch.ditInv .erased)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrdi, hrsi, hrdx⟩ => ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter9write_strAtom.id
  -- 0x00: mov rax, [rdi] (48 8b 07)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x00) (len := 3) (sub := [0x48#8, 0x8b#8, 0x07#8]) (by decide) (by decide) (by decide))
    (by simpa [BitVec.add_zero, hrdi] using (step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0#64)
      (disp := 0#64) (bs := [0x48#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .rdi)
      (rb := rb) (q := qFmt) (v := bufData) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax bufData
  -- 0x03: mov rcx, [rdi + 8] (48 8b 4f 08)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x03) (len := 4) (sub := [0x48#8, 0x8b#8, 0x4f#8, 0x08#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 3#64) (disp := 8#64)
        (bs := [0x48#8, 0x8b#8, 0x4f#8, 0x08#8]) (dst := .rcx) (base := .rdi)
        (rb := rb1) (q := qFmt) (v := bufVtable) (hext _) (by decide) (by decide) (by decide)
      have hdi : rb1.readReg64 .rdi = fmtPtr := by rw [readReg64_writeReg64_of_ne _ (by decide), hrdi]
      simpa [bv64_add_ofNat base 3 4, hdi] using h) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rcx bufVtable
  -- 0x07: mov rcx, [rcx + 0x18] (48 8b 49 18)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x07) (len := 4) (sub := [0x48#8, 0x8b#8, 0x49#8, 0x18#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 7#64) (disp := 0x18#64)
        (bs := [0x48#8, 0x8b#8, 0x49#8, 0x18#8]) (dst := .rcx) (base := .rcx)
        (rb := rb2) (q := qVt) (v := writeStrFn) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat base 7 4, rb2, readReg64_writeReg64_self] using h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rcx writeStrFn
  -- 0x0b: mov rdi, rax (48 89 c7)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0b) (len := 3) (sub := [0x48#8, 0x89#8, 0xc7#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 0x0b 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x0b#64)
      (bs := [0x48#8, 0x89#8, 0xc7#8]) (dst := .rdi) (src := .rax) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rdi (rb3.readReg64 .rax)
  -- 0x0e: jmp rcx (ff e1)
  have hcx4 : rb4.readReg64 .rcx = writeStrFn := by
    simp [rb4, rb3, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0e) (len := 2) (sub := [0xff#8, 0xe1#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_jmp_reg64 (cfg := cfg) (pc := base + 0x0e#64) (bs := [0xff#8, 0xe1#8])
        (r := .rcx) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      simpa [hcx4] using h) (by sep_perm) ?_
  -- Invoke `hCallee` directly as tail-call
  have hrsp4 : rb4.readReg64 .rsp = rb.readReg64 .rsp := by
    simp [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne]
  have hdi4 : rb4.readReg64 .rdi = bufData := by
    simp [rb4, rb3, rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hsi4 : rb4.readReg64 .rsi = sPtr := by
    simp [rb4, rb3, rb2, rb1, hrsi, readReg64_writeReg64_of_ne]
  have hdx4 : rb4.readReg64 .rdx = sLen := by
    simp [rb4, rb3, rb2, rb1, hrdx, readReg64_writeReg64_of_ne]
  have hc := hCallee rb4 retAddr stkCap (by rw [hrsp4]; exact hAlign) hDf hCap
  simp only [Helpers.readCallConvArgs_sysv6, Helpers.readCallConvRets_sysv6, hrsp4, hdi4, hsi4, hdx4] at hc
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.codeAt base slice ∗ X86.ptsToU64 fmtPtr qFmt bufData ∗
        X86.ptsToU64 (fmtPtr + 0x08#64) qFmt bufVtable ∗
        X86.ptsToU64 (bufVtable + 0x18#64) qVt writeStrFn) hc)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((⌜pc' = retAddr⌝ ∗ ∃ₛ rbOut : X86Regs,
      ⌜SysvPreserved sysv6Cc rb4 rbOut⌝ ∗ X86.regsOwn rbOut ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
      Q [.int .w64 (rbOut.readReg64 .rax)]) ∗
      (X86.ptsToU64 fmtPtr qFmt bufData ∗
        X86.ptsToU64 (fmtPtr + 0x08#64) qFmt bufVtable ∗
        X86.ptsToU64 (bufVtable + 0x18#64) qVt writeStrFn ∗ X86.codeAt base slice))) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜pc' = retAddr⌝ ∗
      ((∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb4 rbOut⌝ ∗ X86.regsOwn rbOut ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
        Q [.int .w64 (rbOut.readReg64 .rax)]) ∗
      (X86.ptsToU64 fmtPtr qFmt bufData ∗
        X86.ptsToU64 (fmtPtr + 0x08#64) qFmt bufVtable ∗
        X86.ptsToU64 (bufVtable + 0x18#64) qVt writeStrFn ∗ X86.codeAt base slice)))) ?_
  refine X86.sepConj_mono_right _ ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun rbOut => ?_
  refine X86.Entails.trans (by sep_perm) ?_
  refine X86.pure_sepConj_elim_left fun hpres => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  have hpres' : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved
      (by rw [hpres.1, hrsp4])
      (by exact hpres.2.1)
      (by have := sysvPreserved_gpr hpres .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); simpa [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne] using this)
      (by have := sysvPreserved_gpr hpres .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); simpa [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne] using this)
      (by have := sysvPreserved_gpr hpres .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); simpa [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne] using this)
      (by have := sysvPreserved_gpr hpres .r13 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); simpa [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne] using this)
      (by have := sysvPreserved_gpr hpres .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); simpa [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne] using this)
      (by have := sysvPreserved_gpr hpres .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); simpa [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne] using this)
  refine X86.pure_sepConj_intro_left hpres' ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
      X86.ptsToU64 fmtPtr qFmt bufData ∗
      X86.ptsToU64 (fmtPtr + 0x08#64) qFmt bufVtable ∗
      X86.ptsToU64 (bufVtable + 0x18#64) qVt writeStrFn ∗
      Q [.int .w64 (rbOut.readReg64 .rax)]) ∗ X86.codeAt base slice)) ?_
  exact X86.sepConj_elim_left _ _

/-- Verified `core::slice::sort::stable::drift::sqrt_approx(n)` matching `sqrtApprox n`. -/
public theorem sqrt_approx_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {n : BitVec 64}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr sqrtApproxSym =
      pl.atomAddr rNvNtNtNtNtCs9L9tuJX2du2_4core5slice4sort6stable5drift11sqrt_approxAtomId)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtNtCs9L9tuJX2du2_4core5slice4sort6stable5drift11sqrt_approxAtom pl) :
    FnSpecAt cfg (pl.symAddr sqrtApproxSym) ctx (sqrtApproxFnSpec n) := by
  intro rb retAddr stkCap _hAlign _hDf _hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvNtNtNtNtCs9L9tuJX2du2_4core5slice4sort6stable5drift11sqrt_approxAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [sqrtApproxFnSpec]
  simp only [Helpers.readCallConvArgs_sysv6, Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb.readReg64 .rdi = n⌝ ∗
    (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hrdi => ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvNtNtNtNtCs9L9tuJX2du2_4core5slice4sort6stable5drift11sqrt_approxAtom.id
  -- 0x00: mov rax, rdi (48 89 f8)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x00) (len := 3) (sub := [0x48#8, 0x89#8, 0xf8#8]) (by decide) (by decide) (by decide))
    (by simpa [BitVec.add_zero] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0#64)
      (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax n
  rw [hrdi]
  -- 0x03: or rax, 1 (48 83 c8 01)
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x03) (len := 4) (sub := [0x48#8, 0x83#8, 0xc8#8, 0x01#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 3 4] using (step_or_reg64_imm (cfg := cfg) (pc := base + 3#64)
      (imm := 1#64) (bs := [0x48#8, 0x83#8, 0xc8#8, 0x01#8]) (r := .rax) (rb := rb1) (hext _) (by decide) (by decide) (by decide)))
    (by sep_perm) fun rb2 h2 => ?_
  have h2g : ∀ r : Reg64, rb2.readReg64 r = (rb1.writeReg64 .rax (n ||| 1#64)).readReg64 r := by
    intro r
    have h := agreeExcept_readReg64 h2 r (by simp)
    simpa only [readReg64_setRFlags, rb1, readReg64_writeReg64_self] using h
  have hax2 : rb2.readReg64 .rax = n ||| 1#64 := by rw [h2g .rax, readReg64_writeReg64_self]
  let b := bsr64 (n ||| 1#64)
  have hbFound : X86.highestSetBitAux (rb2.readReg64 .rax) 64 = some b := by
    rw [hax2]; exact highestSetBitAux_or_one_eq_some n
  have hbLt : b < 64 := highestSetBitAux_lt (highestSetBitAux_or_one_eq_some n)
  -- 0x07: bsr rcx, rax (48 0f bd c8)
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x07) (len := 4) (sub := [0x48#8, 0x0f#8, 0xbd#8, 0xc8#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 7 4] using (step_bsr_reg64_some (cfg := cfg) (pc := base + 7#64)
      (bs := [0x48#8, 0x0f#8, 0xbd#8, 0xc8#8]) (dst := .rcx) (src := .rax) (rb := rb2) (idx := b)
      (hext _) (by decide) (by decide) (by decide) hbFound))
    (by sep_perm) fun rb3 h3 => ?_
  have h3g : ∀ r : Reg64, rb3.readReg64 r = (rb2.writeReg64 .rcx (BitVec.ofNat 64 b)).readReg64 r := by
    intro r
    have h := agreeExcept_readReg64 h3 r (by simp)
    simpa only [readReg64_setRFlags] using h
  have hcx3 : rb3.readReg64 .rcx = BitVec.ofNat 64 b := by rw [h3g .rcx, readReg64_writeReg64_self]
  -- 0x0b: mov eax, ecx (89 c8)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0b) (len := 2) (sub := [0x89#8, 0xc8#8]) (by decide) (by decide) (by decide))
    (by
      have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 0x0b#64) (bs := [0x89#8, 0xc8#8])
        (dst := .rax) (src := .rcx) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      have heq : ((BitVec.ofNat 64 b).truncate 32).zeroExtend 64 = BitVec.ofNat 64 b := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [show ([0x89#8, 0xc8#8] : List (BitVec 8)).length = 2 from rfl,
          bv64_add_ofNat base 0x0b 2, hcx3, heq] at h
      exact h) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rax (BitVec.ofNat 64 b)
  -- 0x0d: shr eax, 1 (d1 e8)
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x0d) (len := 2) (sub := [0xd1#8, 0xe8#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 0x0d 2] using (step_shr_reg32_one (cfg := cfg) (pc := base + 0x0d#64)
      (bs := [0xd1#8, 0xe8#8]) (dst := .rax) (rb := rb4) (hext _) (by decide) (by decide) (by decide)))
    (by sep_perm) fun rb5 h5 => ?_
  have hax5 : rb5.readReg64 .rax = BitVec.ofNat 64 (b >>> 1) := by
    have h := agreeExcept_readReg64 h5 .rax (by simp)
    simp only [readReg64_setRFlags, readReg64_writeReg64_self, rb4] at h
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h1 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
    have h2 : b % 2 ^ 32 = b := Nat.mod_eq_of_lt (by omega)
    have h3 : (b >>> 1) % 2 ^ 64 = b >>> 1 := Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega)
    rw [h1, h2, h1, h3]
  have h5g : ∀ r : Reg64, r ≠ .rax → rb5.readReg64 r = rb4.readReg64 r := by
    intro r hne
    have h := agreeExcept_readReg64 h5 r (by simp)
    simpa only [readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne.symm] using h
  -- 0x0f: and ecx, 1 (83 e1 01)
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x0f) (len := 3) (sub := [0x83#8, 0xe1#8, 0x01#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 0x0f 3] using (step_and_reg32_imm (cfg := cfg) (pc := base + 0x0f#64)
      (imm := 1#64) (bs := [0x83#8, 0xe1#8, 0x01#8]) (r := .rcx) (rb := rb5) (hext _) (by decide) (by decide) (by decide)))
    (by sep_perm) fun rb6 h6 => ?_
  have hcx6 : rb6.readReg64 .rcx = BitVec.ofNat 64 (b &&& 1) := by
    have h := agreeExcept_readReg64 h6 .rcx (by simp)
    have hcx5 : rb5.readReg64 .rcx = BitVec.ofNat 64 b := by
      rw [h5g .rcx (by decide), readReg64_writeReg64_of_ne _ (by decide), hcx3]
    simp only [readReg64_setRFlags, readReg64_writeReg64_self, hcx5] at h
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h1 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
    have h2 : b % 2 ^ 32 = b := Nat.mod_eq_of_lt (by omega)
    have h3 : (b &&& 1) % 2 ^ 64 = b &&& 1 := Nat.mod_eq_of_lt (by rw [Nat.and_one_is_mod]; omega)
    have h4 : (1 : Nat) % 2 ^ 64 = 1 := by decide
    rw [h1, h2, h3, h4, h1]
  have h6g : ∀ r : Reg64, r ≠ .rcx → rb6.readReg64 r = rb5.readReg64 r := by
    intro r hne
    have h := agreeExcept_readReg64 h6 r (by simp)
    simpa only [readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne.symm] using h
  -- 0x12: add ecx, eax (01 c1)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x12) (len := 2) (sub := [0x01#8, 0xc1#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 0x12 2] using (step_add_reg32_reg32 (cfg := cfg) (pc := base + 0x12#64)
      (bs := [0x01#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rb6) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let shift := (b >>> 1) + (b &&& 1)
  have hshLe : shift ≤ 32 := by
    have h1 : b >>> 1 = b / 2 := Nat.shiftRight_eq_div_pow b 1
    have h2 : b &&& 1 = b % 2 := Nat.and_one_is_mod b
    omega
  let a12 := (rb6.readReg64 .rcx).truncate 32
  let b12 := (rb6.readReg64 .rax).truncate 32
  let rb7 := (rb6.writeReg64 .rcx ((a12 + b12).zeroExtend 64)).setRFlags
    (X86.computeAdd .D32 (a12.zeroExtend 64) (b12.zeroExtend 64) false rb6.rflags.df).2
  have hcx7 : rb7.readReg64 .rcx = BitVec.ofNat 64 shift := by
    have hax6 : rb6.readReg64 .rax = BitVec.ofNat 64 (b >>> 1) := by rw [h6g .rax (by decide), hax5]
    simp only [rb7, a12, b12, readReg64_setRFlags, readReg64_writeReg64_self, hcx6, hax6]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (b &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
    have h2 : (b >>> 1) < 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have h3 : shift < 64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : (b &&& 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (b &&& 1) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (b >>> 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (b >>> 1) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (b &&& 1) + (b >>> 1) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (b &&& 1) + (b >>> 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : shift < 2 ^ 64)]
    omega
  -- 0x14: mov eax, 1 (b8 01 00 00 00)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x14) (len := 5) (sub := [0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 0x14 5] using (step_mov_reg32_imm (cfg := cfg) (pc := base + 0x14#64)
      (imm := 1#64) (bs := [0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb7)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rax 1#64
  have hcl8 : ((rb8.readReg8 .cl).toNat &&& 63) = shift := by
    have hcx8 : rb8.readReg64 .rcx = BitVec.ofNat 64 shift := by
      rw [readReg64_writeReg64_of_ne _ (by decide), hcx7]
    have hclEq : rb8.readReg8 .cl = (rb8.readReg64 .rcx).truncate 8 := rfl
    rw [hclEq, hcx8]
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : shift < 2 ^ 64), Nat.mod_eq_of_lt (by omega : shift < 2 ^ 8)]
    change shift &&& (2 ^ 6 - 1) = shift
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hdi8 : rb8.readReg64 .rdi = n := by
    simp [rb8, rb7, h6g .rdi (by decide), h5g .rdi (by decide), rb4, h3g .rdi, h2g .rdi, rb1, hrdi,
      readReg64_setRFlags, readReg64_writeReg64_of_ne]
  have hrsp8 : rb8.readReg64 .rsp = rb.readReg64 .rsp := by
    simp [rb8, rb7, h6g .rsp (by decide), h5g .rsp (by decide), rb4, h3g .rsp, h2g .rsp, rb1,
      readReg64_setRFlags, readReg64_writeReg64_of_ne]
  have hdf8 : rb8.rflags.df = rb.rflags.df := by
    rw [rflags_writeReg64]
    dsimp only [rb7]; rw [rflags_setRFlags]; dsimp only [X86.computeAdd]
    rw [agreeExcept_df h6]; dsimp only [rflags_setRFlags, X86.computeLogicFlags]
    rw [agreeExcept_df h5]; dsimp only [rflags_setRFlags, rb4, rflags_writeReg64]
    rw [agreeExcept_df h3]; dsimp only [rflags_setRFlags]
    rw [agreeExcept_df h2]; rfl
  -- Shared epilogue from `0x1f` (`add rax, rdi; shr rax, 1; ret`) once `rax = 1 <<< shift`, `rdi = n >>> shift`
  have finish_from_1f : ∀ (rb10 : X86Regs),
      rb10.readReg64 .rax = 1#64 <<< shift →
      rb10.readReg64 .rdi = n >>> shift →
      rb10.readReg64 .rsp = rb.readReg64 .rsp →
      rb10.rflags.df = rb.rflags.df →
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb10.readReg64 r = rb.readReg64 r) →
      X86.Reaches cfg (base + 0x1f#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb10 ∗ ctx ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
          ⌜([Val.int .w64 (rbOut.readReg64 .rax)] : List Val) = [Val.int .w64 (sqrtApprox n)]⌝) := by
    intro rb10 hax10 hdi10 hrsp10 hdf10 hcs10
    -- 0x1f: add rax, rdi (48 01 f8)
    refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x1f) (len := 3) (sub := [0x48#8, 0x01#8, 0xf8#8]) (by decide) (by decide) (by decide))
      (by simpa [bv64_add_ofNat base 0x1f 3, hax10, hdi10] using (step_add_reg64_reg64 (cfg := cfg) (pc := base + 0x1f#64)
        (bs := [0x48#8, 0x01#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb10) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
    let rb11 := (rb10.writeReg64 .rax ((1#64 <<< shift) + (n >>> shift))).setRFlags
      (X86.computeAdd .Q64 (1#64 <<< shift) (n >>> shift) false rb10.rflags.df).2
    -- 0x22: shr rax, 1 (48 d1 e8)
    refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x22) (len := 3) (sub := [0x48#8, 0xd1#8, 0xe8#8]) (by decide) (by decide) (by decide))
      (by simpa [bv64_add_ofNat base 0x22 3] using (step_shr_reg64_one (cfg := cfg) (pc := base + 0x22#64)
        (bs := [0x48#8, 0xd1#8, 0xe8#8]) (dst := .rax) (rb := rb11) (hext _) (by decide) (by decide) (by decide)))
      (by sep_perm) fun rb12 h12 => ?_
    have h12g : ∀ r : Reg64, rb12.readReg64 r = (rb11.writeReg64 .rax (sqrtApprox n)).readReg64 r := by
      intro r
      have h := agreeExcept_readReg64 h12 r (by simp)
      simpa only [readReg64_setRFlags, rb11, readReg64_writeReg64_self, sqrtApprox, b, shift] using h
    have hrsp12 : rb12.readReg64 .rsp = rb.readReg64 .rsp := by
      rw [h12g .rsp, readReg64_writeReg64_of_ne _ (by decide)]
      simp [rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrsp10]
    have hret := step_ret (cfg := cfg) (pc := base + 0x25#64) (retAddr := retAddr) (rb := rb12) (q := .full) (hext _)
    rw [hrsp12] at hret
    refine X86.Reaches.conseq
      (X86.Entails.trans (X86.sepConj_mono_left _ (codeAt_atom_noReloc_eq hreal (off := 0x25) (len := 1)
        (sub := [0xc3#8]) (by decide) (by decide) (by decide)))
        (by unfold X86.retSlot; sep_perm))
      (fun pc' => by
        refine finish_fnSpec_post
          (rb := rb) (rb' := rb12.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))
          (Drop := ctx ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt (base + 0x25#64) [0xc3#8])
          (PostFn := fun rbOut => ⌜([Val.int .w64 (rbOut.readReg64 .rax)] : List Val) = [Val.int .w64 (sqrtApprox n)]⌝)
          (sysvPreserved_of_same_calleeSaved
            (by simp [readReg64_writeReg64_self])
            (by rw [rflags_writeReg64, agreeExcept_df h12]; simpa [rb11, X86.computeAdd, rflags_setRFlags] using hdf10)
            (by rw [readReg64_writeReg64_of_ne _ (by decide), h12g .rbx, readReg64_writeReg64_of_ne _ (by decide)]
                simpa [rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcs10 .rbx (by simp))
            (by rw [readReg64_writeReg64_of_ne _ (by decide), h12g .rbp, readReg64_writeReg64_of_ne _ (by decide)]
                simpa [rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcs10 .rbp (by simp))
            (by rw [readReg64_writeReg64_of_ne _ (by decide), h12g .r12, readReg64_writeReg64_of_ne _ (by decide)]
                simpa [rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcs10 .r12 (by simp))
            (by rw [readReg64_writeReg64_of_ne _ (by decide), h12g .r13, readReg64_writeReg64_of_ne _ (by decide)]
                simpa [rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcs10 .r13 (by simp))
            (by rw [readReg64_writeReg64_of_ne _ (by decide), h12g .r14, readReg64_writeReg64_of_ne _ (by decide)]
                simpa [rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcs10 .r14 (by simp))
            (by rw [readReg64_writeReg64_of_ne _ (by decide), h12g .r15, readReg64_writeReg64_of_ne _ (by decide)]
                simpa [rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcs10 .r15 (by simp))) ?_
        have hrax : (rb12.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax = sqrtApprox n := by
          rw [readReg64_writeReg64_of_ne _ (by decide), h12g .rax, readReg64_writeReg64_self]
        refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
          _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb12.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap) ∗
            (ctx ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt (base + 0x25#64) [0xc3#8]))) ?_
        exact X86.sepConj_mono_left _ (X86.Entails.trans
          (X86.pure_sepConj_intro_left
            (by simp [hrax] : ([Val.int .w64 ((rb12.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax)] : List Val) = [Val.int .w64 (sqrtApprox n)])
            (X86.Entails.refl _)) (by sep_perm)))
      (X86.Reaches.frame _ hret)
  have hcs8 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb8.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hne : r ≠ .rax ∧ r ≠ .rcx := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    dsimp only [rb8, rb7]
    rw [readReg64_writeReg64_of_ne _ hne.1.symm, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne.2.symm,
      h6g r hne.2, h5g r hne.1]
    dsimp only [rb4]
    rw [readReg64_writeReg64_of_ne _ hne.1.symm, h3g r, readReg64_writeReg64_of_ne _ hne.2.symm,
      h2g r, readReg64_writeReg64_of_ne _ hne.1.symm]
    dsimp only [rb1]
    rw [readReg64_writeReg64_of_ne _ hne.1.symm]
  -- Split on `shift = 0` vs `0 < shift` for `0x19: shl rax, cl; 0x1c: shr rdi, cl`
  by_cases hsh0 : shift = 0
  · refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x19) (len := 3) (sub := [0x48#8, 0xd3#8, 0xe0#8]) (by decide) (by decide) (by decide))
      (by simpa [bv64_add_ofNat base 0x19 3] using (step_shl_reg64_cl_zero (cfg := cfg) (pc := base + 0x19#64)
        (bs := [0x48#8, 0xd3#8, 0xe0#8]) (dst := .rax) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
        (by rw [hcl8, hsh0]))) (by sep_perm) ?_
    refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x1c) (len := 3) (sub := [0x48#8, 0xd3#8, 0xef#8]) (by decide) (by decide) (by decide))
      (by simpa [bv64_add_ofNat base 0x1c 3] using (step_shr_reg64_cl_zero (cfg := cfg) (pc := base + 0x1c#64)
        (bs := [0x48#8, 0xd3#8, 0xef#8]) (dst := .rdi) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
        (by rw [hcl8, hsh0]))) (by sep_perm) ?_
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb8 ∗ ctx ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap) ∗
             (X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
              X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
              X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
              X86.codeAt base slice)))
        (X86.sepConj_elim_left _ _))
      (finish_from_1f rb8 (by simp [rb8, hsh0, readReg64_writeReg64_self])
        (by simp [hdi8, hsh0]) hrsp8 hdf8 hcs8)
  · have hshPos : 0 < shift := Nat.pos_of_ne_zero hsh0
    refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x19) (len := 3) (sub := [0x48#8, 0xd3#8, 0xe0#8]) (by decide) (by decide) (by decide))
      (by simpa [bv64_add_ofNat base 0x19 3] using (step_shl_reg64_cl_nonzero (cfg := cfg) (pc := base + 0x19#64)
        (bs := [0x48#8, 0xd3#8, 0xe0#8]) (dst := .rax) (rb := rb8) (c := shift)
        (hext _) (by decide) (by decide) (by decide) hcl8 hshPos (by omega)))
      (by sep_perm) fun rb9 h9 => ?_
    have h9g : ∀ r : Reg64, rb9.readReg64 r = (rb8.writeReg64 .rax (1#64 <<< shift)).readReg64 r := by
      intro r
      have h := agreeExcept_readReg64 h9 r (by simp)
      simpa only [readReg64_setRFlags, rb8, readReg64_writeReg64_self] using h
    have hcl9 : ((rb9.readReg8 .cl).toNat &&& 63) = shift := by
      have hcx9 : rb9.readReg64 .rcx = rb8.readReg64 .rcx := by
        rw [h9g .rcx, readReg64_writeReg64_of_ne _ (by decide)]
      have hclEq : rb9.readReg8 .cl = rb8.readReg8 .cl := by
        change (rb9.readReg64 .rcx).truncate 8 = (rb8.readReg64 .rcx).truncate 8
        rw [hcx9]
      rw [hclEq, hcl8]
    refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x1c) (len := 3) (sub := [0x48#8, 0xd3#8, 0xef#8]) (by decide) (by decide) (by decide))
      (by simpa [bv64_add_ofNat base 0x1c 3] using (step_shr_reg64_cl_nonzero (cfg := cfg) (pc := base + 0x1c#64)
        (bs := [0x48#8, 0xd3#8, 0xef#8]) (dst := .rdi) (rb := rb9) (c := shift)
        (hext _) (by decide) (by decide) (by decide) hcl9 hshPos (by omega)))
      (by sep_perm) fun rb10 h10 => ?_
    have h10g : ∀ r : Reg64, rb10.readReg64 r = (rb9.writeReg64 .rdi (n >>> shift)).readReg64 r := by
      intro r
      have h := agreeExcept_readReg64 h10 r (by simp)
      have hdi9 : rb9.readReg64 .rdi = n := by rw [h9g .rdi, readReg64_writeReg64_of_ne _ (by decide), hdi8]
      simpa only [readReg64_setRFlags, hdi9] using h
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb10 ∗ ctx ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap) ∗
             (X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
              X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
              X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice ∗
              X86.codeAt base slice)))
        (X86.sepConj_elim_left _ _))
      (finish_from_1f rb10
        (by rw [h10g .rax, readReg64_writeReg64_of_ne _ (by decide), h9g .rax, readReg64_writeReg64_self])
        (by rw [h10g .rdi, readReg64_writeReg64_self])
        (by rw [h10g .rsp, readReg64_writeReg64_of_ne _ (by decide), h9g .rsp, readReg64_writeReg64_of_ne _ (by decide), hrsp8])
        (by rw [agreeExcept_df h10]; dsimp only [rflags_setRFlags]; rw [agreeExcept_df h9]; exact hdf8)
        (fun r hr => by
          have hne : r ≠ .rax ∧ r ≠ .rdi := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [h10g r, readReg64_writeReg64_of_ne _ hne.2.symm, h9g r, readReg64_writeReg64_of_ne _ hne.1.symm, hcs8 r hr]))

/-! ## 4. Non-Returning Abort & Panic Chain -/

/-- Generic proof for 10-byte `push rbp; mov rbp, rsp; call *sym@GOTPCREL(%rip)` abort wrappers. -/
private theorem got_abort_wrapper_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} {calleeSym : String} {P : X86.SepProp} {sn : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hBytes : atom.bytes = [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0xff#8, 0x15#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hRelocs : atom.relocs = [{ offset := 6, kind := .gotpcrel, target := .sym calleeSym false, addend := (-4) }])
    (hCalleeDef : pl.isUndefWeakTarget (.sym calleeSym false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded atom pl)
    (hGotCallee : ctx ⊢ GotSlotFrozen pl (.sym calleeSym false))
    (hCallee : FnSpecAt cfg (pl.symAddr calleeSym) ctx (abortFnSpec P sn)) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (abortFnSpec P (16 + sn)) := by
  intro rb retAddr stkCap hAlign hDf hCap
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [abortFnSpec] at hCap ⊢
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ ctx ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) ?_
  refine reaches_stackBytes_bounds fun hrspGe _h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr atom.id
  let rsp0 := rb.readReg64 .rsp
  have hSplit := X86.stackBytes_split (rsp := rsp0) (cap := stkCap) (frame := 8) (by omega)
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSplit))) ?_
  -- 0x00: push rbp (55)
  have hno0 : sliceHasNoReloc atom.relocs 0 1 = true := by
    simp [hRelocs, sliceHasNoReloc, relocSpanStart, relocSpanEnd, relocWidth, Obj.RelocKind.isGotPcRel]
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8])
      hno0 (by simp [hBytes]) (by simp [hBytes]))
    (by simpa [BitVec.add_zero] using (step_push_reg64 (cfg := cfg) (pc := base + 0#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp0 - 8#64)
  -- 0x01: mov rbp, rsp (48 89 e5) — ends at 4 = 6 - 2, immediately before GOT call
  have hsort : sortRelocsByOffset atom.relocs =
      [{ offset := 6, kind := .gotpcrel, target := .sym calleeSym false, addend := (-4) }] := by
    rw [hRelocs]; rfl
  refine step_bind (codeAt_atom_pre_first_got_eq hreal (off := 1) (len := 3) (sub := [0x48#8, 0x89#8, 0xe5#8])
      (r0 := { offset := 6, kind := .gotpcrel, target := .sym calleeSym false, addend := (-4) })
      (rs := []) (a2 := 0x15#8) (by decide) (by simp) (by simp) hsort rfl
      (by simp [hRelocs, sliceHasNoReloc, relocSpanStart, relocSpanEnd, relocWidth, Obj.RelocKind.isGotPcRel]) (by simp [hBytes])
      (Or.inl rfl) (by simp [hBytes]) (by simp [hBytes]))
    (by simpa [bv64_add_ofNat base 1 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  -- 0x04: call *calleeSym@GOTPCREL(%rip)
  have hrsp2 : rb2.readReg64 .rsp = rsp0 - 8#64 := by
    simp [rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hAlign8 : X86.rspAligned16 (rsp0 - 8#64) := rspAlignedEntry_sub8_aligned16 hAlign (by dsimp only [rsp0]; omega)
  have hrsp8Ge : 8 ≤ (rsp0 - 8#64).toNat := by
    rw [bv64_toNat_sub_of_le (by dsimp only [rsp0]; omega)]; dsimp only [rsp0]; omega
  rcases atom_got6_slice hreal (r := { offset := 6, kind := .gotpcrel, target := .sym calleeSym false, addend := (-4) })
    (a2 := 0x15#8) (by simp [hsort]) (by simp [hsort]) (by simp [hsort]) (by simp [hsort])
    (by simp [hsort]) rfl (Or.inl rfl) (by simp [hBytes]) with ⟨s1, s2, s3, s4, s5, s6, hsub, hchk⟩
  have hcodeCall : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [s1, s2, s3, s4, s5, s6] := by
    have hs := codeAt_atom_subslice hreal (off := 4) (len := 6) (by simp [hBytes])
    rw [show (slice.drop 4).take 6 = [s1, s2, s3, s4, s5, s6] from by simpa using hsub] at hs; exact hs
  have hCalleeAt : FnSpecAt cfg (pl.codeTargetBase (.sym calleeSym false)) ctx (abortFnSpec P sn) := by
    simpa [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hCalleeDef] using hCallee
  have hCall := step_got_call (runCfg := cfg) (pl := pl) (base := base) (off := 4)
    (r := { offset := 6, kind := .gotpcrel, target := .sym calleeSym false, addend := (-4) })
    (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (ctx := ctx)
    (fnSpec := abortFnSpec P sn) (rb := rb2) (cap := stkCap - 8)
    (hext _) (hext _) rfl rfl rfl hCalleeDef hGotCallee rsp_not_in_sysv6Cc_argLocs'
    (by rw [hrsp2]; exact hAlign8) (by rw [hrsp2]; exact hrsp8Ge) hDf
    (by dsimp only [abortFnSpec]; omega) hCalleeAt hchk
  dsimp only [abortFnSpec] at hCall
  rw [hrsp2] at hCall
  refine step_bind_exists_pure hcodeCall hCall (by sep_perm) fun _ _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) ?_
  exact X86.Reaches.pure_left False.elim

/-- Verified `std::sys::pal::unix::abort_internal`: calls `abort()` and never returns. -/
public theorem abort_internal_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {P : X86.SepProp} {sn : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr abortInternalSym =
      pl.atomAddr rNvNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14abort_internalAtomId)
    (hAbortDef : pl.isUndefWeakTarget (.sym "abort" false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14abort_internalAtom pl)
    (hGotAbort : ctx ⊢ GotSlotFrozen pl (.sym "abort" false))
    (hAbort : FnSpecAt cfg (pl.symAddr "abort") ctx (abortFnSpec P sn)) :
    FnSpecAt cfg (pl.symAddr abortInternalSym) ctx (abortFnSpec P (16 + sn)) := by
  rw [hAddr]
  exact got_abort_wrapper_fnSpecAt hPure rfl rfl hAbortDef hAtom hGotAbort hAbort

/-- Verified `std::process::abort`: calls `abort_internal` (`plt32`) and never returns. -/
public theorem process_abort_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {P : X86.SepProp} {sn : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr processAbortSym = pl.atomAddr rNvNtCsiaXzZB6mOEP_3std7process5abortAtomId)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvNtCsiaXzZB6mOEP_3std7process5abortAtom pl)
    (hAbortInt : FnSpecAt cfg
      (pl.atomAddr rNvNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14abort_internalAtomId) ctx
      (abortFnSpec P sn)) :
    FnSpecAt cfg (pl.symAddr processAbortSym) ctx (abortFnSpec P (16 + sn)) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvNtCsiaXzZB6mOEP_3std7process5abortAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [abortFnSpec] at hCap ⊢
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ ctx ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) ?_
  refine reaches_stackBytes_bounds fun hrspGe _h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvNtCsiaXzZB6mOEP_3std7process5abortAtom.id
  let rsp0 := rb.readReg64 .rsp
  have hSplit := X86.stackBytes_split (rsp := rsp0) (cap := stkCap) (frame := 8) (by omega)
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSplit))) ?_
  -- 0x00: push rbp; 0x01: mov rbp, rsp
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8]) (by decide) (by decide) (by decide))
    (by simpa [BitVec.add_zero] using (step_push_reg64 (cfg := cfg) (pc := base + 0#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp0 - 8#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (sub := [0x48#8, 0x89#8, 0xe5#8]) (by decide) (by decide) (by decide))
    (by simpa [bv64_add_ofNat base 1 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  -- 0x04: call abort_internal (e8 <plt32>)
  have hrel := codeAtomRealizesSlice_pc32_plt32 hreal
    (r := { offset := 5, kind := .plt32,
            target := .atom rNvNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14abort_internalAtomId 0,
            addend := (-4) })
    (by decide) (Or.inr rfl)
    (fun r hr => by simp [rNvNtCsiaXzZB6mOEP_3std7process5abortAtom] at hr; subst hr; decide)
  rcases slice_word32_take4 hrel.1 with ⟨b0, b1, b2, b3, htk, hw⟩
  have hpre4 := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 4) (len := 1) (by decide)
  have hslice4 : (slice.drop 4).take 5 = [0xe8#8, b0, b1, b2, b3] := by
    have hsplit : (slice.drop 4).take 5 = (slice.drop 4).take 1 ++ (slice.drop 5).take 4 := by
      have := List.take_add (l := slice.drop 4) (i := 1) (j := 4)
      simpa [List.drop_drop] using this
    rw [hsplit, hpre4, htk]; rfl
  have hcode4 : X86.codeAt (pl.atomAddr rNvNtCsiaXzZB6mOEP_3std7process5abortAtom.id) slice ⊢ X86.codeAt (base + 4#64) [0xe8#8, b0, b1, b2, b3] := by
    have hs := codeAt_atom_subslice hreal (off := 4) (len := 5) (by decide)
    rw [hslice4] at hs; exact hs
  have htgt : (base + 4#64) + 5#64 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.atomAddr rNvNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14abort_internalAtomId := by
    rw [bv64_add_ofNat base 4 5, hw]
    simpa [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget] using hrel.2.2.2 9
  have hrsp2 : rb2.readReg64 .rsp = rsp0 - 8#64 := by
    simp [rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hAlign8 : X86.rspAligned16 (rsp0 - 8#64) := rspAlignedEntry_sub8_aligned16 hAlign (by dsimp only [rsp0]; omega)
  have hrsp8Ge : 8 ≤ (rsp0 - 8#64).toNat := by
    rw [bv64_toNat_sub_of_le (by dsimp only [rsp0]; omega)]; dsimp only [rsp0]; omega
  have hCall := FnSpecAt.call_rel (runCfg := cfg) (pc := base + 4#64)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3]) (ctx := ctx) (fnSpec := abortFnSpec P sn) (rb := rb2) (cap := stkCap - 8)
    (hext _) (by simp) (by simp) (decode_call_rel32 b0 b1 b2 b3)
    rsp_not_in_sysv6Cc_argLocs' (by rw [hrsp2]; exact hAlign8) (by rw [hrsp2]; exact hrsp8Ge) hDf
    (by dsimp only [abortFnSpec]; omega)
    (by rw [show ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5 from rfl, htgt]; exact hAbortInt)
  dsimp only [abortFnSpec] at hCall
  rw [hrsp2] at hCall
  refine step_bind_exists_pure hcode4 hCall (by sep_perm) fun _ _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) ?_
  exact X86.Reaches.pure_left False.elim

/-- Verified `__rustc::__rust_abort`: calls `std::process::abort` and never returns. -/
public theorem rust_abort_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {P : X86.SepProp} {sn : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr rustAbortSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc12_rust_abortAtomId)
    (hProcDef : pl.isUndefWeakTarget (.sym processAbortSym false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_abortAtom pl)
    (hGotProc : ctx ⊢ GotSlotFrozen pl (.sym processAbortSym false))
    (hProc : FnSpecAt cfg (pl.symAddr processAbortSym) ctx (abortFnSpec P sn)) :
    FnSpecAt cfg (pl.symAddr rustAbortSym) ctx (abortFnSpec P (16 + sn)) := by
  rw [hAddr]
  exact got_abort_wrapper_fnSpecAt hPure rfl rfl hProcDef hAtom hGotProc hProc

/-- Verified `__rustc::__rust_start_panic`: calls `__rust_abort` and never returns. -/
public theorem rust_start_panic_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {P : X86.SepProp} {sn : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr rustStartPanicSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rust_start_panicAtomId)
    (hAbortDef : pl.isUndefWeakTarget (.sym rustAbortSym false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rust_start_panicAtom pl)
    (hGotAbort : ctx ⊢ GotSlotFrozen pl (.sym rustAbortSym false))
    (hAbort : FnSpecAt cfg (pl.symAddr rustAbortSym) ctx (abortFnSpec P sn)) :
    FnSpecAt cfg (pl.symAddr rustStartPanicSym) ctx (abortFnSpec P (16 + sn)) := by
  rw [hAddr]
  exact got_abort_wrapper_fnSpecAt hPure rfl rfl hAbortDef hAtom hGotAbort hAbort

/-- Verified `__rustc::rust_panic`: allocates 32B frame, calls `__rust_start_panic`, and never returns. -/
public theorem rust_panic_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {P : X86.SepProp} {sn : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr rustPanicSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc10rust_panicAtomId)
    (hStartDef : pl.isUndefWeakTarget (.sym rustStartPanicSym false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom pl)
    (hGotStart : ctx ⊢ GotSlotFrozen pl (.sym rustStartPanicSym false))
    (hStart : FnSpecAt cfg (pl.symAddr rustStartPanicSym) ctx (abortFnSpec P sn)) :
    FnSpecAt cfg (pl.symAddr rustPanicSym) ctx (abortFnSpec P (48 + sn)) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  dsimp only [abortFnSpec] at hCap ⊢
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ ctx ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) ?_
  refine reaches_stackBytes_bounds fun hrspGe _h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ P ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom.id
  let rsp0 := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
      (split_stack_40 rsp0 (by omega))))) ?_
  -- 0x00: push rbp (55); 0x01: mov rbp, rsp (48 89 e5); 0x04: sub rsp, 0x20 (48 83 ec 20)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [BitVec.add_zero] using (step_push_reg64 (cfg := cfg) (pc := base + 0#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp0 - 8#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (sub := [0x48#8, 0x89#8, 0xe5#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 1 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp (rsp0 - 8#64)
  refine step_bind (codeAt_atom_pre_first_got_eq hreal (off := 4) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x20#8])
      (r0 := { offset := 0xa, kind := .gotpcrel, target := .sym rustStartPanicSym false, addend := (-4) })
      (rs := (sortRelocsByOffset rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom.relocs).tail)
      (a2 := 0x15#8) (by decide) (by decide) (by decide) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (Or.inl rfl)
      (by decide +kernel) (by decide +kernel))
    (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 4#64) (imm := 0x20#64)
        (bs := [0x48#8, 0x83#8, 0xec#8, 0x20#8]) (r := .rsp) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      have hr : rb2.readReg64 .rsp = rsp0 - 8#64 := by simp [rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
      have hs : rsp0 - 8#64 - 0x20#64 = rsp0 - 40#64 := by bv_omega
      simpa [bv64_add_ofNat base 4 4, hr, hs] using h) (by sep_perm) ?_
  let rb3 := (rb2.writeReg64 .rsp (rsp0 - 40#64)).setRFlags
    (X86.computeSub .Q64 (rsp0 - 8#64) 0x20#64 false rb2.rflags.df).2
  -- 0x08: call *__rust_start_panic@GOTPCREL(%rip)
  have hrsp3 : rb3.readReg64 .rsp = rsp0 - 40#64 := by
    simp [rb3, readReg64_setRFlags, readReg64_writeReg64_self]
  have hdf3 : rb3.rflags.df = false := by
    simp [rb3, rb2, rb1, hDf, X86.computeSub, rflags_writeReg64, rflags_setRFlags]
  have hAlign40 : X86.rspAligned16 (rsp0 - 40#64) := by
    have h1 := rspAlignedEntry_sub8_aligned16 hAlign (by omega)
    have h2 := rspAligned16_sub_aligned16 h1 (k := 32) (by decide)
      (by rw [bv64_toNat_sub_of_le (by omega)]; omega)
    have heq : rsp0 - 8#64 - 32#64 = rsp0 - 40#64 := by bv_omega
    rw [← heq]; exact h2
  have hrsp40Ge : 8 ≤ (rsp0 - 40#64).toNat := by
    rw [bv64_toNat_sub_of_le (by dsimp only [rsp0]; omega)]; dsimp only [rsp0]; omega
  rcases atom_got6_slice hreal (r := { offset := 0xa, kind := .gotpcrel, target := .sym rustStartPanicSym false, addend := (-4) })
    (a2 := 0x15#8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (Or.inl rfl)
    (by decide +kernel) with ⟨s1, s2, s3, s4, s5, s6, hsub, hchk⟩
  have hcodeCall : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [s1, s2, s3, s4, s5, s6] := by
    have hs := codeAt_atom_subslice hreal (off := 8) (len := 6) (by decide +kernel)
    rw [show (slice.drop 8).take 6 = [s1, s2, s3, s4, s5, s6] from by simpa using hsub] at hs; exact hs
  have hStartAt : FnSpecAt cfg (pl.codeTargetBase (.sym rustStartPanicSym false)) ctx (abortFnSpec P sn) := by
    simpa [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hStartDef] using hStart
  have hCall := step_got_call (runCfg := cfg) (pl := pl) (base := base) (off := 8)
    (r := { offset := 0xa, kind := .gotpcrel, target := .sym rustStartPanicSym false, addend := (-4) })
    (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (ctx := ctx)
    (fnSpec := abortFnSpec P sn) (rb := rb3) (cap := stkCap - 40)
    (hext _) (hext _) rfl rfl rfl hStartDef hGotStart rsp_not_in_sysv6Cc_argLocs'
    (by rw [hrsp3]; exact hAlign40) (by rw [hrsp3]; exact hrsp40Ge) hdf3
    (by dsimp only [abortFnSpec]; omega) hStartAt hchk
  dsimp only [abortFnSpec] at hCall
  rw [hrsp3] at hCall
  refine step_bind_exists_pure hcodeCall hCall (by sep_perm) fun _ _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) ?_
  exact X86.Reaches.pure_left False.elim

/-! ## 5. Turnkey `RustStdX86Iface` Bundle Constructor -/

/-- Construct the full `RustStdX86Iface` bundle from placement obligations, loaded code atoms,
    frozen GOT slots, C allocator `FnSpecAt` contracts, and `__rust_no_alloc_shim_is_unstable_v2`. -/
public theorem mkRustStdX86Iface {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {alloc : RustAllocModel} {allocStackNeed : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hPl : RustStdX86LeafPlacement pl)
    (hRdlAllocAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hRdlDeallocAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hRdlReallocAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hRdlAllocZeroedAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hFinishGrowAtom : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom pl)
    (hStdinAtom : ctx ⊢ CodeAtomLoaded rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtom pl)
    (hStdoutAtom : ctx ⊢ CodeAtomLoaded rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtom pl)
    (hConsumeAtom : ctx ⊢ CodeAtomLoaded
      rNvXs8_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consumeAtom pl)
    (hIsIntAtom : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys2io5error4unix14is_interruptedAtom pl)
    (hSqrtAtom : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtNtCs9L9tuJX2du2_4core5slice4sort6stable5drift11sqrt_approxAtom pl)
    (hAbortIntAtom : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14abort_internalAtom pl)
    (hProcAbortAtom : ctx ⊢ CodeAtomLoaded rNvNtCsiaXzZB6mOEP_3std7process5abortAtom pl)
    (hRustAbortAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_abortAtom pl)
    (hRustStartPanicAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rust_start_panicAtom pl)
    (hRustPanicAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom pl)
    (hGotMalloc : ctx ⊢ GotSlotFrozen pl (.sym "malloc" false))
    (hGotFree : ctx ⊢ GotSlotFrozen pl (.sym "free" false))
    (hGotRealloc : ctx ⊢ GotSlotFrozen pl (.sym "realloc" false))
    (hGotCalloc : ctx ⊢ GotSlotFrozen pl (.sym "calloc" false))
    (hGotShim : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hGotRustAlloc : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hGotAbort : ctx ⊢ GotSlotFrozen pl (.sym "abort" false))
    (hGotProcAbort : ctx ⊢ GotSlotFrozen pl (.sym processAbortSym false))
    (hGotRustAbort : ctx ⊢ GotSlotFrozen pl (.sym rustAbortSym false))
    (hGotRustStartPanic : ctx ⊢ GotSlotFrozen pl (.sym rustStartPanicSym false))
    (hMalloc : ∀ k size, FnSpecAt cfg (pl.symAddr "malloc") ctx (cMallocFnSpec alloc k size allocStackNeed))
    (hFree : ∀ k ptr cap, FnSpecAt cfg (pl.symAddr "free") ctx (cFreeFnSpec alloc k ptr cap allocStackNeed))
    (hRealloc : ∀ k ptr bs oldCap newSize,
      FnSpecAt cfg (pl.symAddr "realloc") ctx (cReallocFnSpec alloc k ptr bs oldCap newSize allocStackNeed))
    (hCalloc : ∀ k size, FnSpecAt cfg (pl.symAddr "calloc") ctx (cCallocFnSpec alloc k size allocStackNeed))
    (hShim : FnSpecAt cfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimFnSpec allocStackNeed))
    (hRustAllocAlias : pl.symAddr rustAllocSym = pl.symAddr rdlAllocSym) :
    RustStdX86Iface pl ctx alloc cfg allocStackNeed where
  rdl_alloc := fun k size align =>
    rdl_alloc_fnSpecAt hPure hPl.rdl_alloc_addr hPl.malloc_def hRdlAllocAtom hGotMalloc (hMalloc k size)
  rdl_dealloc := fun k ptr cap =>
    rdl_dealloc_fnSpecAt hPure hPl.rdl_dealloc_addr hPl.free_def hRdlDeallocAtom hGotFree (hFree k ptr cap)
  rdl_realloc := fun k ptr bs oldCap newSize align =>
    rdl_realloc_fnSpecAt hPure hPl.rdl_realloc_addr hPl.realloc_def hRdlReallocAtom hGotRealloc
      (hRealloc k ptr bs oldCap newSize)
  rdl_alloc_zeroed := fun k size align =>
    rdl_alloc_zeroed_fnSpecAt hPure hPl.rdl_alloc_zeroed_addr hPl.calloc_def hRdlAllocZeroedAtom hGotCalloc
      (hCalloc k size)
  finish_grow_fresh := fun k sretPtr newCap elemAlign elemSize =>
    rawVec_finish_grow_fresh_fnSpecAt hPure hPl.finish_grow_addr hPl.rust_no_alloc_shim_def
      hPl.rust_alloc_def hFinishGrowAtom hGotShim hGotRustAlloc hShim
      (by rw [hRustAllocAlias]
          exact rdl_alloc_fnSpecAt hPure hPl.rdl_alloc_addr hPl.malloc_def hRdlAllocAtom hGotMalloc
            (hMalloc k (newCap * elemSize)))
  stdin_fast := fun _ => stdin_fast_fnSpecAt hPure hPl.stdin_addr hStdinAtom
  stdout_fast := fun _ => stdout_fast_fnSpecAt hPure hPl.stdout_addr hStdoutAtom
  stdin_lock_consume := fun _ _ _ _ _ _ => stdin_lock_consume_fnSpecAt hPure hPl.stdin_lock_consume_addr hConsumeAtom
  is_interrupted := fun _ => is_interrupted_fnSpecAt hPure hPl.is_interrupted_addr hIsIntAtom
  sqrt_approx := fun _ => sqrt_approx_fnSpecAt hPure hPl.sqrt_approx_addr hSqrtAtom
  abort_internal := fun _ _ hAb =>
    abort_internal_fnSpecAt hPure hPl.abort_internal_addr hPl.abort_def hAbortIntAtom hGotAbort hAb
  process_abort := fun _ sn hAb =>
    have h1 := abort_internal_fnSpecAt hPure hPl.abort_internal_addr hPl.abort_def hAbortIntAtom hGotAbort hAb
    have h2 := process_abort_fnSpecAt hPure hPl.process_abort_addr hProcAbortAtom
      (by rw [← hPl.abort_internal_addr]; exact h1)
    by rw [show 32 + sn = 16 + (16 + sn) by omega]; exact h2
  rust_abort := fun _ sn hAb =>
    have h1 := abort_internal_fnSpecAt hPure hPl.abort_internal_addr hPl.abort_def hAbortIntAtom hGotAbort hAb
    have h2 := process_abort_fnSpecAt hPure hPl.process_abort_addr hProcAbortAtom
      (by rw [← hPl.abort_internal_addr]; exact h1)
    have h3 := rust_abort_fnSpecAt hPure hPl.rust_abort_addr hPl.process_abort_def hRustAbortAtom hGotProcAbort h2
    by rw [show 48 + sn = 16 + (16 + (16 + sn)) by omega]; exact h3
  rust_start_panic := fun _ sn hAb =>
    have h1 := abort_internal_fnSpecAt hPure hPl.abort_internal_addr hPl.abort_def hAbortIntAtom hGotAbort hAb
    have h2 := process_abort_fnSpecAt hPure hPl.process_abort_addr hProcAbortAtom
      (by rw [← hPl.abort_internal_addr]; exact h1)
    have h3 := rust_abort_fnSpecAt hPure hPl.rust_abort_addr hPl.process_abort_def hRustAbortAtom hGotProcAbort h2
    have h4 := rust_start_panic_fnSpecAt hPure hPl.rust_start_panic_addr hPl.rust_abort_def hRustStartPanicAtom
      hGotRustAbort h3
    by rw [show 64 + sn = 16 + (16 + (16 + (16 + sn))) by omega]; exact h4
  rust_panic := fun _ sn hAb =>
    have h1 := abort_internal_fnSpecAt hPure hPl.abort_internal_addr hPl.abort_def hAbortIntAtom hGotAbort hAb
    have h2 := process_abort_fnSpecAt hPure hPl.process_abort_addr hProcAbortAtom
      (by rw [← hPl.abort_internal_addr]; exact h1)
    have h3 := rust_abort_fnSpecAt hPure hPl.rust_abort_addr hPl.process_abort_def hRustAbortAtom hGotProcAbort h2
    have h4 := rust_start_panic_fnSpecAt hPure hPl.rust_start_panic_addr hPl.rust_abort_def hRustStartPanicAtom
      hGotRustAbort h3
    have h5 := rust_panic_fnSpecAt hPure hPl.rust_panic_addr hPl.rust_start_panic_def hRustPanicAtom
      hGotRustStartPanic h4
    by rw [show 112 + sn = 48 + (16 + (16 + (16 + (16 + sn)))) by omega]; exact h5

end VerifiedLibraries.RustStdX86
