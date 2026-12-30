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
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

/-!
# Verified `RawVec` Leaf Proof (`VerifiedLibraries.RustStdX86.Proofs.RawVecLeaves`)

Placement-generic `ProofLib.X86.ABI.FnSpecAt` proof for
`alloc::raw_vec::RawVecInner::finish_grow` on the fresh-allocation path (`oldCap = 0`), covering
overflow checking, `__rust_no_alloc_shim_is_unstable_v2` + `__rust_alloc` GOT calls, and both
allocation-success and OOM `sret` return paths.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-! ## Private Helpers -/

private theorem bv64_and_allOnes (x : BitVec 64) : (x &&& 0xffffffffffffffff#64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]; simp [hi]

private theorem mask_low8_bit {i : Nat} (hi : i < 8) :
    (0xffffffffffffff00#64 : BitVec 64).getLsbD i = false := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem regFile_get_set_self (rf : X86.RegFile) (r : Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by cases r <;> rfl

private theorem regFile_get_set_ne (rf : X86.RegFile) (r1 r2 : Reg64) (v : BitVec 64)
    (hne : r2 ≠ r1) : (rf.set r1 v).get r2 = rf.get r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem readReg8_writeReg8_low (rb : X86Regs) {r : Reg8} (hlo : r.isHigh = false) (v : BitVec 8) :
    (rb.writeReg8 r v).readReg8 r = v := by
  simp only [X86Regs.readReg8, X86Regs.writeReg8, hlo, Bool.false_eq_true, ↓reduceIte,
    regFile_get_set_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    Nat.zero_add, hi, decide_true, Bool.true_and, mask_low8_bit hi, Bool.and_false, Bool.false_or]
  change (BitVec.setWidth 64 v).getLsbD i = v.getLsbD i
  simp [show i < 64 by omega]

private theorem readReg8_writeReg8_al (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .al v).readReg8 .al = v := readReg8_writeReg8_low rb rfl v

private theorem readReg8_writeReg8_cl (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .cl v).readReg8 .cl = v := readReg8_writeReg8_low rb rfl v

private theorem readReg8_writeReg8_al_cl (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .cl v).readReg8 .al = rb.readReg8 .al := by
  simp only [X86Regs.readReg8, X86Regs.writeReg8, Reg8.toReg64, Reg8.isHigh,
    Bool.false_eq_true, ↓reduceIte, regFile_get_set_ne rb.regs .rcx .rax _ (by decide)]

private theorem readReg8_writeReg64_al (rb : X86Regs) {r : Reg64} (hne : r ≠ .rax) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg8 .al = rb.readReg8 .al := by
  simp only [X86Regs.readReg8, X86Regs.writeReg64, Reg8.toReg64, Reg8.isHigh,
    Bool.false_eq_true, ↓reduceIte, regFile_get_set_ne rb.regs r .rax _ (Ne.symm hne)]

private theorem readReg8_setRFlags (rb : X86Regs) (rf : RFlags) (r : Reg8) :
    (rb.setRFlags rf).readReg8 r = rb.readReg8 r := rfl

private theorem readReg64_writeReg8_al (rb : X86Regs) {r64 : Reg64} (hne : r64 ≠ .rax) (v : BitVec 8) :
    (rb.writeReg8 .al v).readReg64 r64 = rb.readReg64 r64 := by
  simp only [X86Regs.readReg64, X86Regs.writeReg8]
  exact regFile_get_set_ne rb.regs .rax r64 _ hne

private theorem readReg64_writeReg8_cl (rb : X86Regs) {r64 : Reg64} (hne : r64 ≠ .rcx) (v : BitVec 8) :
    (rb.writeReg8 .cl v).readReg64 r64 = rb.readReg64 r64 := by
  simp only [X86Regs.readReg64, X86Regs.writeReg8]
  exact regFile_get_set_ne rb.regs .rcx r64 _ hne

private theorem rflags_writeReg8 (rb : X86Regs) (r : Reg8) (v : BitVec 8) :
    (rb.writeReg8 r v).rflags = rb.rflags := rfl

private theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem bv64_le_of_nat_le {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb]
  exact hab

private theorem cond_a_of_cmp_le_false {a b : BitVec 64} {df : Bool} (h : a.toNat ≤ b.toNat) :
    X86.evalCond .a (X86.computeSub .Q64 a b false df).2 = false := by
  simp only [X86.evalCond, X86.computeSub, X86.opSizeMask, X86.OpSize.bits, bv64_and_allOnes,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  by_cases hlt : a.toNat < b.toNat
  · simp [hlt]
  · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
    subst heq; simp

private theorem cond_e_or_zero_zero_true {df : Bool} :
    X86.evalCond .e (X86.computeLogicFlags .B8 ((0#8 ||| 0#8).zeroExtend 64) df).1 = true := by
  cases df <;> decide

private theorem cond_e_test64_zero_true {df : Bool} :
    X86.evalCond .e (X86.computeLogicFlags .Q64 0#64 df).1 = true := by
  cases df <;> decide

private theorem cond_e_test64_nonzero_false {v : BitVec 64} {df : Bool} (hne : v ≠ 0#64) :
    X86.evalCond .e (X86.computeLogicFlags .Q64 v df).1 = false := by
  simp only [X86.evalCond, X86.computeLogicFlags, X86.opSizeMask, bv64_and_allOnes]
  exact beq_false_of_ne hne

private theorem cond_ne_test64_zero_false {df : Bool} :
    X86.evalCond .ne (X86.computeLogicFlags .Q64 0#64 df).1 = false := by
  cases df <;> decide

private theorem cond_ne_test64_nonzero_true {v : BitVec 64} {df : Bool} (hne : v ≠ 0#64) :
    X86.evalCond .ne (X86.computeLogicFlags .Q64 v df).1 = true := by
  simp only [X86.evalCond, X86.computeLogicFlags, X86.opSizeMask, bv64_and_allOnes]
  simp [beq_false_of_ne hne]

private theorem agreeExcept_readReg64 {ug : BitVec 16} {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (r : Reg64) (hbit : ug.getLsbD r.toNat = false) :
    rb2.readReg64 r = rb1.readReg64 r :=
  (h.1 r hbit).symm

private theorem agreeExcept_df {ug : BitVec 16} {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) : rb2.rflags.df = rb1.rflags.df :=
  h.2.2.1.2.2.2.2.2.2.symm

private theorem agreeExcept_evalCond_af {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2)
    (cc : CondCode) : X86.evalCond cc rb2.rflags = X86.evalCond cc rb1.rflags := by
  rcases h with ⟨_, _, ⟨hcf, hpf, _, hzf, hsf, hof, _⟩, _⟩
  cases cc <;> simp [X86.evalCond, (hcf rfl).symm, (hzf rfl).symm, (hsf rfl).symm,
    (hof rfl).symm, (hpf rfl).symm]

private theorem agreeExcept_evalCond_mul {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { pf := true, af := true, zf := true, sf := true } rb1 rb2) :
    X86.evalCond .o rb2.rflags = X86.evalCond .o rb1.rflags := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, hof, _⟩, _⟩
  simp [X86.evalCond, (hof rfl).symm]

private theorem sysvPreserved_gpr {rb1 rb2 : X86Regs}
    (h : SysvPreserved sysv6Cc rb1 rb2) (r : Reg64)
    (hr : r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15) :
    rb2.readReg64 r = rb1.readReg64 r := by
  have hmem : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
  simpa [x86LocEnv] using h.2.2 (.gpr r) hmem

private theorem open_atom_ctx {cfg : RunCfg} {pc : BitVec 64} {atom : CodeAtom}
    {pl : LinkPlacement} {ctx R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent ctx] (hAtom : ctx ⊢ CodeAtomLoaded atom pl)
    (h : ∀ slice : List (BitVec 8), codeAtomRealizesSlice atom pl slice = true →
      X86.Reaches cfg pc (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ R) post) :
    X86.Reaches cfg pc (ctx ∗ R) post := by
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hAtom)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  exact reaches_of_codeAtomLoaded fun slice hreal =>
    X86.Reaches.mono_pre (by sep_perm) (h slice hreal)

private theorem atom_got6_slice {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {r : RelocSite} {a2 : BitVec 8}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hsorted : (sortRelocsByOffset atom.relocs).Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap2 : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset)
    (hclear : ∀ r1 ∈ sortRelocsByOffset atom.relocs, ∀ r2 ∈ sortRelocsByOffset atom.relocs,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 2)
    (hr : r ∈ sortRelocsByOffset atom.relocs) (hgot : r.kind.isGotPcRel = true)
    (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOrig : (atom.bytes.drop (r.offset - 2)).take 2 = [0xff#8, a2]) :
    ∃ s1 s2 s3 s4 s5 s6,
      (slice.drop (r.offset - 2)).take 6 = [s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow6 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        0xff#8 a2 s1 s2 s3 s4 s5 s6 = true := by
  have hb : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes slice
      (sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  simpa using codeAtomRealizesBytes_got6 hb hsorted hnoTls hgap2 hclear
    (fun _ _ _ => Nat.zero_le _) hr hgot ha2 (by simpa using hOrig)

private theorem uninit_split_eq (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    X86.ptsToUninit a (n + m) ⊢ (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add (addr := a) (n := n) (m := m) h)

private theorem uninit_join_eq (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) ⊢ X86.ptsToUninit a (n + m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add (addr := a) (n := n) (m := m) h).symm

private theorem split_uninit_24 (p : BitVec 64) :
    X86.ptsToUninit p 24 ⊢
      (X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗ X86.ptsToUninit (p + 16#64) 8) := by
  have h1 : X86.ptsToUninit p 24 ⊢ (X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 16) :=
    uninit_split_eq p 8 16 (by decide)
  have h2 : X86.ptsToUninit (p + 8#64) 16 ⊢
      (X86.ptsToUninit (p + 8#64) 8 ∗ X86.ptsToUninit (p + 16#64) 8) := by
    have ha : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
    simpa [ha] using uninit_split_eq (p + 8#64) 8 8 (by decide)
  exact X86.Entails.trans h1 (X86.sepConj_mono_right _ h2)

private theorem join_ptsTo_24 (p w0 w1 w2 : BitVec 64) :
    (X86.ptsToU64 p .full w0 ∗ X86.ptsToU64 (p + 8#64) .full w1 ∗
      X86.ptsToU64 (p + 16#64) .full w2) ⊢
      X86.ptsTo p .full (X86.Obj.leBytes64 w0 ++ X86.Obj.leBytes64 w1 ++ X86.Obj.leBytes64 w2) := by
  have hlen0 : (AsmCore.leBytes64 w0).length = 8 := rfl
  have hlen1 : (AsmCore.leBytes64 w1).length = 8 := rfl
  have hlen2 : (AsmCore.leBytes64 w2).length = 8 := rfl
  have h12 : (X86.ptsTo p .full (AsmCore.leBytes64 w0) ∗
      X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 w1)) ⊢
      X86.ptsTo p .full (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) := by
    have h := X86.Entails.of_eq (X86.ptsTo_append (addr := p) (q := .full)
      (bs1 := AsmCore.leBytes64 w0) (bs2 := AsmCore.leBytes64 w1) (by rw [hlen0, hlen1]; decide)).symm
    simpa [hlen0] using h
  have h123 : (X86.ptsTo p .full (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) ∗
      X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 w2)) ⊢
      X86.ptsTo p .full ((AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) ++ AsmCore.leBytes64 w2) := by
    have h := X86.Entails.of_eq (X86.ptsTo_append (addr := p) (q := .full)
      (bs1 := AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) (bs2 := AsmCore.leBytes64 w2)
      (by rw [List.length_append, hlen0, hlen1, hlen2]; decide)).symm
    simpa [List.length_append, hlen0, hlen1] using h
  unfold X86.ptsToU64
  refine X86.Entails.trans (by sep_perm :
    (X86.ptsTo p .full (AsmCore.leBytes64 w0) ∗ X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 w1) ∗
      X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 w2)) ⊢
    ((X86.ptsTo p .full (AsmCore.leBytes64 w0) ∗ X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 w1)) ∗
      X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 w2))) ?_
  exact X86.Entails.trans (X86.sepConj_mono_left _ h12) h123

private theorem split_stack_5x8 (rsp : BitVec 64) {cap : Nat} (hcap : 40 ≤ cap) :
    X86.stackBytes rsp cap ⊢
      (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8 ∗
        X86.ptsToUninit (rsp - 40#64) 8 ∗ X86.stackBytes (rsp - 40#64) (cap - 40)) := by
  have hs := X86.stackBytes_split (rsp := rsp) (cap := cap) (frame := 40) hcap
  have h40 : X86.ptsToUninit (rsp - 40#64) 40 ⊢
      (X86.ptsToUninit (rsp - 40#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 32) := by
    have ha : rsp - 40#64 + 8#64 = rsp - 32#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp - 40#64) 8 32 (by decide)
  have h32 : X86.ptsToUninit (rsp - 32#64) 32 ⊢
      (X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 24) := by
    have ha : rsp - 32#64 + 8#64 = rsp - 24#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp - 32#64) 8 24 (by decide)
  have h24 : X86.ptsToUninit (rsp - 24#64) 24 ⊢
      (X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 16) := by
    have ha : rsp - 24#64 + 8#64 = rsp - 16#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp - 24#64) 8 16 (by decide)
  have h16 : X86.ptsToUninit (rsp - 16#64) 16 ⊢
      (X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) := by
    have ha : rsp - 16#64 + 8#64 = rsp - 8#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp - 16#64) 8 8 (by decide)
  refine X86.Entails.trans hs ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.Entails.trans h40
    (X86.sepConj_mono_right _ (X86.Entails.trans h32
      (X86.sepConj_mono_right _ (X86.Entails.trans h24 (X86.sepConj_mono_right _ h16))))))) ?_
  sep_perm

private theorem join_stack_5x8 (rsp : BitVec 64) {cap : Nat} (hcap : 40 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (v1 v2 v3 v4 v5 : BitVec 64) :
    (X86.ptsToU64 (rsp - 8#64) .full v1 ∗ X86.ptsToU64 (rsp - 16#64) .full v2 ∗
      X86.ptsToU64 (rsp - 24#64) .full v3 ∗ X86.ptsToU64 (rsp - 32#64) .full v4 ∗
      X86.ptsToU64 (rsp - 40#64) .full v5 ∗ X86.stackBytes (rsp - 40#64) (cap - 40)) ⊢
      |==> X86.stackBytes rsp cap := by
  have hb5 : (X86.ptsToU64 (rsp - 8#64) .full v1 ∗ X86.ptsToU64 (rsp - 16#64) .full v2 ∗
      X86.ptsToU64 (rsp - 24#64) .full v3 ∗ X86.ptsToU64 (rsp - 32#64) .full v4 ∗
      X86.ptsToU64 (rsp - 40#64) .full v5) ⊢
      |==> (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8 ∗
        X86.ptsToUninit (rsp - 40#64) 8) := by
    have h45 := X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit (rsp - 32#64) v4)
      (ptsToU64_to_uninit (rsp - 40#64) v5)) (X86.bupd_sepConj _ _)
    have h345 := X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit (rsp - 24#64) v3) h45) (X86.bupd_sepConj _ _)
    have h2345 := X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit (rsp - 16#64) v2) h345) (X86.bupd_sepConj _ _)
    exact X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit (rsp - 8#64) v1) h2345) (X86.bupd_sepConj _ _)
  have hu : (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
      X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8 ∗
      X86.ptsToUninit (rsp - 40#64) 8) ⊢ X86.ptsToUninit (rsp - 40#64) 40 := by
    have h16 : (X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) ⊢
        X86.ptsToUninit (rsp - 16#64) 16 := by
      have ha : rsp - 16#64 + 8#64 = rsp - 8#64 := by bv_omega
      simpa [ha] using uninit_join_eq (rsp - 16#64) 8 8 (by decide)
    have h24 : (X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 16) ⊢
        X86.ptsToUninit (rsp - 24#64) 24 := by
      have ha : rsp - 24#64 + 8#64 = rsp - 16#64 := by bv_omega
      simpa [ha] using uninit_join_eq (rsp - 24#64) 8 16 (by decide)
    have h32 : (X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 24) ⊢
        X86.ptsToUninit (rsp - 32#64) 32 := by
      have ha : rsp - 32#64 + 8#64 = rsp - 24#64 := by bv_omega
      simpa [ha] using uninit_join_eq (rsp - 32#64) 8 24 (by decide)
    have h40 : (X86.ptsToUninit (rsp - 40#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 32) ⊢
        X86.ptsToUninit (rsp - 40#64) 40 := by
      have ha : rsp - 40#64 + 8#64 = rsp - 32#64 := by bv_omega
      simpa [ha] using uninit_join_eq (rsp - 40#64) 8 32 (by decide)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit (rsp - 40#64) 8 ∗ (X86.ptsToUninit (rsp - 32#64) 8 ∗
        (X86.ptsToUninit (rsp - 24#64) 8 ∗ (X86.ptsToUninit (rsp - 16#64) 8 ∗
          X86.ptsToUninit (rsp - 8#64) 8))))) ?_
    exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ h16)))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ h24))
        (X86.Entails.trans (X86.sepConj_mono_right _ h32) h40))
  have hj := X86.stackBytes_join_entails (rsp := rsp) (cap := cap) (frame := 40) hcap h264
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (rsp - 8#64) .full v1 ∗ X86.ptsToU64 (rsp - 16#64) .full v2 ∗
          X86.ptsToU64 (rsp - 24#64) .full v3 ∗ X86.ptsToU64 (rsp - 32#64) .full v4 ∗
          X86.ptsToU64 (rsp - 40#64) .full v5) ∗
        X86.stackBytes (rsp - 40#64) (cap - 40))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hb5) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.stackBytes (rsp - 40#64) (cap - 40) ∗
      (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8 ∗
        X86.ptsToUninit (rsp - 40#64) 8))) ?_
  exact X86.Entails.trans (X86.sepConj_mono_right _ hu) hj

/-! ## Shared Epilogue (`0x9f..0xaf`) & Fresh-Alloc Theorem -/

private theorem finish_grow_epilogue {cfg : RunCfg} {pl : LinkPlacement}
    {rsp0 retAddr sretPtr w0 w1 w2 vRbp vR15 vR14 vR13 vR12 vRbx : BitVec 64}
    {slice : List (BitVec 8)} {stkCap : Nat} {rbCur : X86Regs} {frameRest : X86.SepProp}
    (hext : ∀ a, cfg.prog.externAt? a = none)
    (hreal : codeAtomRealizesSlice
      rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom pl slice = true)
    (hCap : 40 ≤ stkCap) (h264 : stkCap ≤ 2 ^ 64)
    (hrsp : rbCur.readReg64 .rsp = rsp0 - 40#64)
    (hrbx : rbCur.readReg64 .rbx = sretPtr)
    (hrax : rbCur.readReg64 .rax = 0x10#64)
    (hr14 : rbCur.readReg64 .r14 = w2)
    (hr12 : rbCur.readReg64 .r12 = w0)
    (hr13 : rbCur.readReg64 .r13 = vR13)
    (hdf : rbCur.rflags.df = false) :
    let base := pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id
    X86.Reaches cfg (base + 0x9f#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbCur ∗
        X86.ptsToUninit sretPtr 8 ∗ X86.ptsToU64 (sretPtr + 8#64) .full w1 ∗
        X86.ptsToUninit (sretPtr + 16#64) 8 ∗
        X86.ptsToU64 (rsp0 - 8#64) .full vRbp ∗ X86.ptsToU64 (rsp0 - 16#64) .full vR15 ∗
        X86.ptsToU64 (rsp0 - 24#64) .full vR14 ∗ X86.ptsToU64 (rsp0 - 32#64) .full vR12 ∗
        X86.ptsToU64 (rsp0 - 40#64) .full vRbx ∗ X86.stackBytes (rsp0 - 40#64) (stkCap - 40) ∗
        X86.retSlot rsp0 retAddr ∗ frameRest)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜rbOut.readReg64 .rsp = rsp0 + 8#64 ∧
           rbOut.readReg64 .rbx = vRbx ∧ rbOut.readReg64 .rbp = vRbp ∧
           rbOut.readReg64 .r12 = vR12 ∧ rbOut.readReg64 .r13 = vR13 ∧
           rbOut.readReg64 .r14 = vR14 ∧ rbOut.readReg64 .r15 = vR15 ∧
           rbOut.rflags.df = false⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
          X86.ptsTo sretPtr .full
            (X86.Obj.leBytes64 w0 ++ X86.Obj.leBytes64 w1 ++ X86.Obj.leBytes64 w2) ∗
          frameRest) := by
  intro base
  -- 0x9f: mov [rbx + rax*1], r14 (4c 89 34 03)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x9f) (len := 4)
      (sub := [0x4c#8, 0x89#8, 0x34#8, 0x03#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_mov_mem64_sib1_reg64_uninit (cfg := cfg) (pc := base + 0x9f#64)
        (bs := [0x4c#8, 0x89#8, 0x34#8, 0x03#8]) (base := .rbx) (idx := .rax)
        (src := .r14) (rb := rbCur) (hext _) (by decide) (by decide) (by decide)
      have ha : rbCur.readReg64 .rbx + rbCur.readReg64 .rax = sretPtr + 16#64 := by
        rw [hrbx, hrax]
      simpa [bv64_add_ofNat base 0x9f 4, ha, hr14] using h) (by sep_perm) ?_
  -- 0xa3: mov [rbx], r12 (4c 89 23)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0xa3) (len := 3)
      (sub := [0x4c#8, 0x89#8, 0x23#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0xa3#64)
        (bs := [0x4c#8, 0x89#8, 0x23#8]) (base := .rbx) (disp := 0#64) (src := .r12)
        (rb := rbCur) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat base 0xa3 3, hrbx, hr12, BitVec.add_zero] using h) (by sep_perm) ?_
  -- 0xa6..0xae: pop rbx, r12, r14, r15, rbp
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0xa6) (len := 1)
      (sub := [0x5b#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0xa6#64) (bs := [0x5b#8]) (dst := .rbx)
        (rb := rbCur) (q := .full) (v := vRbx) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat base 0xa6 1, hrsp] using h) (by sep_perm) ?_
  let r1 := (rbCur.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .rbx vRbx
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0xa7) (len := 2)
      (sub := [0x41#8, 0x5c#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0xa7#64) (bs := [0x41#8, 0x5c#8]) (dst := .r12)
        (rb := r1) (q := .full) (v := vR12) (hext _) (by decide) (by decide) (by decide)
      have ha : r1.readReg64 .rsp = rsp0 - 32#64 := by simp [r1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0xa7 2, ha] using h) (by sep_perm) ?_
  let r2 := (r1.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r12 vR12
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0xa9) (len := 2)
      (sub := [0x41#8, 0x5e#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0xa9#64) (bs := [0x41#8, 0x5e#8]) (dst := .r14)
        (rb := r2) (q := .full) (v := vR14) (hext _) (by decide) (by decide) (by decide)
      have ha : r2.readReg64 .rsp = rsp0 - 24#64 := by simp [r2, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0xa9 2, ha] using h) (by sep_perm) ?_
  let r3 := (r2.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 vR14
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0xab) (len := 2)
      (sub := [0x41#8, 0x5f#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0xab#64) (bs := [0x41#8, 0x5f#8]) (dst := .r15)
        (rb := r3) (q := .full) (v := vR15) (hext _) (by decide) (by decide) (by decide)
      have ha : r3.readReg64 .rsp = rsp0 - 16#64 := by simp [r3, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0xab 2, ha] using h) (by sep_perm) ?_
  let r4 := (r3.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 vR15
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0xad) (len := 1)
      (sub := [0x5d#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0xad#64) (bs := [0x5d#8]) (dst := .rbp)
        (rb := r4) (q := .full) (v := vRbp) (hext _) (by decide) (by decide) (by decide)
      have ha : r4.readReg64 .rsp = rsp0 - 8#64 := by simp [r4, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0xad 1, ha] using h) (by sep_perm) ?_
  let r5 := (r4.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp vRbp
  -- Rejoin 40-byte stack frame + 24-byte sret result
  refine X86.Reaches.bupd_left
    (Q := X86.codeAt base slice ∗ X86.regsOwn r5 ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
      X86.ptsTo sretPtr .full (X86.Obj.leBytes64 w0 ++ X86.Obj.leBytes64 w1 ++ X86.Obj.leBytes64 w2) ∗
      frameRest)
    (by
      have hj := join_stack_5x8 rsp0 (cap := stkCap) hCap h264 vRbp vR15 vR14 vR12 vRbx
      have h24 := join_ptsTo_24 sretPtr w0 w1 w2
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (rsp0 - 8#64) .full vRbp ∗ X86.ptsToU64 (rsp0 - 16#64) .full vR15 ∗
              X86.ptsToU64 (rsp0 - 24#64) .full vR14 ∗ X86.ptsToU64 (rsp0 - 32#64) .full vR12 ∗
              X86.ptsToU64 (rsp0 - 40#64) .full vRbx ∗ X86.stackBytes (rsp0 - 40#64) (stkCap - 40)) ∗
            (X86.ptsToU64 sretPtr .full w0 ∗ X86.ptsToU64 (sretPtr + 8#64) .full w1 ∗
              X86.ptsToU64 (sretPtr + 16#64) .full w2) ∗
            (X86.codeAt base slice ∗ X86.regsOwn r5 ∗ X86.retSlot rsp0 retAddr ∗ frameRest))) ?_
      refine X86.Entails.trans (X86.sepConj_mono hj (X86.sepConj_mono_left _ h24)) ?_
      exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))) ?_
  -- 0xae: ret (c3)
  have hrsp5 : r5.readReg64 .rsp = rsp0 := by
    simp [r5, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
  have hret := step_ret (cfg := cfg) (pc := base + 0xae#64) (retAddr := retAddr) (rb := r5) (q := .full) (hext _)
  rw [hrsp5] at hret
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ (codeAt_atom_noReloc_eq hreal (off := 0xae) (len := 1)
      (sub := [0xc3#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by unfold X86.retSlot; sep_perm))
    (fun pc' => by
      refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
        ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (r5.writeReg64 .rsp (rsp0 + 8#64)) ∗ X86.ptsToU64 rsp0 .full retAddr) ∗
          (X86.codeAt (base + 0xae#64) [0xc3#8] ∗ X86.stackBytes rsp0 stkCap ∗
            X86.ptsTo sretPtr .full (X86.Obj.leBytes64 w0 ++ X86.Obj.leBytes64 w1 ++ X86.Obj.leBytes64 w2) ∗
            frameRest)) ⊢
        ((⌜pc' = retAddr⌝ ∗ (X86.regsOwn (r5.writeReg64 .rsp (rsp0 + 8#64)) ∗ X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 stkCap ∗
          X86.ptsTo sretPtr .full (X86.Obj.leBytes64 w0 ++ X86.Obj.leBytes64 w1 ++ X86.Obj.leBytes64 w2) ∗
          frameRest)) ∗ X86.codeAt (base + 0xae#64) [0xc3#8])) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (r5.writeReg64 .rsp (rsp0 + 8#64)))
      exact X86.pure_sepConj_intro_left
        ⟨by simp [readReg64_writeReg64_self],
         by simp [r5, r4, r3, r2, r1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
         by simp [r5, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
         by simp [r5, r4, r3, r2, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
         by simp [r5, r4, r3, r2, r1, hr13, readReg64_writeReg64_of_ne],
         by simp [r5, r4, r3, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
         by simp [r5, r4, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
         by simp [r5, r4, r3, r2, r1, hdf, rflags_writeReg64]⟩
        (X86.Entails.refl _))
    (X86.Reaches.frame _ hret)

private theorem step_movabs {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movabs dst imm, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.writeReg64 dst imm)) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Second half of `finish_grow` fresh-alloc path: from `0x6e` (`call __rust_no_alloc_shim_is_unstable_v2`,
    `call __rust_alloc`, OOM/OK branch, `sret` write, epilogue, `ret`). -/
private theorem finish_grow_call_and_ret {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {alloc : RustAllocModel} {k : Nat}
    {rsp0 retAddr sretPtr vRbp vR15 vR14 vR13 vR12 vRbx : BitVec 64}
    {newBytes elemAlign allocStackNeed stkCap : Nat}
    {slice : List (BitVec 8)} {rbCur : X86Regs}
    (hext : ∀ a, cfg.prog.externAt? a = none)
    (hreal : codeAtomRealizesSlice
      rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom pl slice = true)
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hGotShim : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hGotAlloc : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hShim : FnSpecAt cfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimFnSpec allocStackNeed))
    (hAlloc : FnSpecAt cfg (pl.symAddr rustAllocSym) ctx
      (rdlAllocFnSpec alloc k newBytes elemAlign allocStackNeed))
    (hCap : 48 + allocStackNeed ≤ stkCap) (h264 : stkCap ≤ 2 ^ 64)
    (hAlign40 : X86.rspAligned16 (rsp0 - 40#64)) (hrsp40Ge : 8 ≤ (rsp0 - 40#64).toNat)
    (hnb1 : 1 ≤ newBytes) (hal16 : elemAlign ≤ 16) (halNb : elemAlign ≤ newBytes)
    (hnbLim : newBytes + elemAlign ≤ 0x8000000000000000)
    (hrspCur : rbCur.readReg64 .rsp = rsp0 - 40#64)
    (hrbxCur : rbCur.readReg64 .rbx = sretPtr)
    (hr12Cur : rbCur.readReg64 .r12 = 1#64)
    (hr13Cur : rbCur.readReg64 .r13 = vR13)
    (hr14Cur : rbCur.readReg64 .r14 = BitVec.ofNat 64 newBytes)
    (hr15Cur : rbCur.readReg64 .r15 = BitVec.ofNat 64 elemAlign)
    (hdfCur : rbCur.rflags.df = false) :
    let base := pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id
    X86.Reaches cfg (base + 0x6e#64)
      (ctx ∗ X86.codeAt (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id) slice ∗ X86.regsOwn rbCur ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 40#64) (stkCap - 40) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full vRbp ∗
        X86.ptsToU64 (rsp0 - 16#64) .full vR15 ∗
        X86.ptsToU64 (rsp0 - 24#64) .full vR14 ∗
        X86.ptsToU64 (rsp0 - 32#64) .full vR12 ∗
        X86.ptsToU64 (rsp0 - 40#64) .full vRbx ∗
        X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
        X86.ptsToUninit (sretPtr + 16#64) 8 ∗
        alloc.Heap k ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rbOut : X86Regs,
        ⌜rbOut.readReg64 .rsp = rsp0 + 8#64 ∧
         rbOut.readReg64 .rbx = vRbx ∧ rbOut.readReg64 .rbp = vRbp ∧
         rbOut.readReg64 .r12 = vR12 ∧ rbOut.readReg64 .r13 = vR13 ∧
         rbOut.readReg64 .r14 = vR14 ∧ rbOut.readReg64 .r15 = vR15 ∧
         rbOut.rflags.df = false⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
        ((⌜alloc.mayOom⌝ ∗
          X86.ptsTo sretPtr .full
            (X86.Obj.leBytes64 1#64 ++ X86.Obj.leBytes64 (BitVec.ofNat 64 elemAlign) ++
              X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗
          alloc.Heap (k + 1)) ∨ₛ
        (∃ₛ newPtr : BitVec 64, ∃ₛ cap : Nat,
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newBytes ≤ cap ∧
           newPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsTo sretPtr .full
            (X86.Obj.leBytes64 0#64 ++ X86.Obj.leBytes64 newPtr ++
              X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗
          alloc.Heap (k + 1) ∗ alloc.Block newPtr cap ∗ X86.ptsToUninit newPtr cap))) := by
  intro base
  -- 0x6e: call *__rust_no_alloc_shim_is_unstable_v2@GOTPCREL(%rip)
  rcases atom_got6_slice hreal (r := { offset := 0x70, kind := .gotpcrel, target := .sym rustNoAllocShimSym false, addend := (-4) })
    (a2 := 0x15#8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (Or.inl rfl)
    (by decide +kernel) with ⟨s1, s2, s3, s4, s5, s6, hsub1, hchk1⟩
  have hcodeShim : X86.codeAt (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id) slice ⊢ X86.codeAt (base + 0x6e#64) [s1, s2, s3, s4, s5, s6] := by
    have hs := codeAt_atom_subslice hreal (off := 0x6e) (len := 6) (by decide +kernel)
    rw [show (slice.drop 0x6e).take 6 = [s1, s2, s3, s4, s5, s6] from by simpa using hsub1] at hs; exact hs
  have hShimAt : FnSpecAt cfg (pl.codeTargetBase (.sym rustNoAllocShimSym false)) ctx (rustNoAllocShimFnSpec allocStackNeed) := by
    simpa [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hShimDef] using hShim
  have hCallShim := step_got_call (runCfg := cfg) (pl := pl) (base := base) (off := 0x6e)
    (r := { offset := 0x70, kind := .gotpcrel, target := .sym rustNoAllocShimSym false, addend := (-4) })
    (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (ctx := ctx)
    (fnSpec := rustNoAllocShimFnSpec allocStackNeed) (rb := rbCur) (cap := stkCap - 40)
    (hext _) (hext _) rfl rfl rfl hShimDef hGotShim rsp_not_in_sysv6Cc_argLocs
    (by rw [hrspCur]; exact hAlign40) (by rw [hrspCur]; exact hrsp40Ge) hdfCur
    (by dsimp only [rustNoAllocShimFnSpec]; omega) hShimAt hchk1
  dsimp only [rustNoAllocShimFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hCallShim
  rw [hrspCur] at hCallShim
  have hdupCtx : ctx ⊢ (ctx ∗ ctx) := X86.Entails.of_eq (X86.pers_dup ctx)
  refine step_bind_exists_pure hcodeShim hCallShim
    (by
      dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (ctx ∗ (X86.codeAt (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id) slice ∗ X86.regsOwn rbCur ∗ X86.stackBytes (rsp0 - 40#64) (stkCap - 40) ∗ _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCtx) ?_
      sep_perm)
    fun rb21 h21 => ?_
  -- 0x74: mov rdi, r14; 0x77: mov rsi, r15
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x74) (len := 3) (sub := [0x4c#8, 0x89#8, 0xf7#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x74 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x74#64)
      (bs := [0x4c#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .r14) (rb := rb21) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb22 := rb21.writeReg64 .rdi (rb21.readReg64 .r14)
  refine step_bind (codeAt_atom_pre_got_eq hreal (off := 0x77) (len := 3) (sub := [0x4c#8, 0x89#8, 0xfe#8])
      (r := { offset := 0x7c, kind := .gotpcrel, target := .sym rustAllocSym false, addend := (-4) })
      (a2 := 0x15#8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (Or.inl rfl)
      (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x77 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x77#64)
      (bs := [0x4c#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .r15) (rb := rb22) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb23 := rb22.writeReg64 .rsi (rb22.readReg64 .r15)
  have hrsp23 : rb23.readReg64 .rsp = rsp0 - 40#64 := by
    simp [rb23, rb22, h21.1, readReg64_writeReg64_of_ne]
  have hdf23 : rb23.rflags.df = false := by
    have := h21.2.2.1; rw [show (rbCur.writeReg64 .rsp (rsp0 - 40#64 - 8#64)).rflags.df = false from hdfCur] at this
    simpa [rb23, rb22, rflags_writeReg64] using this
  have hr14_21 : rb21.readReg64 .r14 = BitVec.ofNat 64 newBytes := by
    rw [sysvPreserved_gpr h21.2 .r14 (by simp)]; simp [hr14Cur, readReg64_writeReg64_of_ne]
  have hr15_21 : rb21.readReg64 .r15 = BitVec.ofNat 64 elemAlign := by
    rw [sysvPreserved_gpr h21.2 .r15 (by simp)]; simp [hr15Cur, readReg64_writeReg64_of_ne]
  have hrbx_21 : rb21.readReg64 .rbx = sretPtr := by
    rw [sysvPreserved_gpr h21.2 .rbx (by simp)]; simp [hrbxCur, readReg64_writeReg64_of_ne]
  have hr12_21 : rb21.readReg64 .r12 = 1#64 := by
    rw [sysvPreserved_gpr h21.2 .r12 (by simp)]; simp [hr12Cur, readReg64_writeReg64_of_ne]
  have hr13_21 : rb21.readReg64 .r13 = vR13 := by
    rw [sysvPreserved_gpr h21.2 .r13 (by simp)]; simp [hr13Cur, readReg64_writeReg64_of_ne]
  -- 0x7a: call *__rust_alloc@GOTPCREL(%rip)
  rcases atom_got6_slice hreal (r := { offset := 0x7c, kind := .gotpcrel, target := .sym rustAllocSym false, addend := (-4) })
    (a2 := 0x15#8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (Or.inl rfl)
    (by decide +kernel) with ⟨t1, t2, t3, t4, t5, t6, hsub2, hchk2⟩
  have hcodeAlloc : X86.codeAt (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id) slice ⊢ X86.codeAt (base + 0x7a#64) [t1, t2, t3, t4, t5, t6] := by
    have hs := codeAt_atom_subslice hreal (off := 0x7a) (len := 6) (by decide +kernel)
    rw [show (slice.drop 0x7a).take 6 = [t1, t2, t3, t4, t5, t6] from by simpa using hsub2] at hs; exact hs
  have hAllocAt : FnSpecAt cfg (pl.codeTargetBase (.sym rustAllocSym false)) ctx
      (rdlAllocFnSpec alloc k newBytes elemAlign allocStackNeed) := by
    simpa [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hAllocDef] using hAlloc
  have hCallAlloc := step_got_call (runCfg := cfg) (pl := pl) (base := base) (off := 0x7a)
    (r := { offset := 0x7c, kind := .gotpcrel, target := .sym rustAllocSym false, addend := (-4) })
    (s1 := t1) (s2 := t2) (s3 := t3) (s4 := t4) (s5 := t5) (s6 := t6) (ctx := ctx)
    (fnSpec := rdlAllocFnSpec alloc k newBytes elemAlign allocStackNeed) (rb := rb23) (cap := stkCap - 40)
    (hext _) (hext _) rfl rfl rfl hAllocDef hGotAlloc rsp_not_in_sysv6Cc_argLocs
    (by rw [hrsp23]; exact hAlign40) (by rw [hrsp23]; exact hrsp40Ge) hdf23
    (by dsimp only [rdlAllocFnSpec]; omega) hAllocAt hchk2
  have hdi23 : rb23.readReg64 .rdi = BitVec.ofNat 64 newBytes := by
    simp [rb23, rb22, hr14_21, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hsi23 : rb23.readReg64 .rsi = BitVec.ofNat 64 elemAlign := by
    simp [rb23, rb22, hr15_21, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  dsimp only [rdlAllocFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hCallAlloc
  simp only [Helpers.readCallConvArgs_sysv6, Helpers.readCallConvRets_sysv6, hrsp23, hdi23, hsi23] at hCallAlloc
  have hhp : alloc.Heap k ⊢
      (⌜True ∧ True ∧ 1 ≤ newBytes ∧ elemAlign ≤ 16 ∧ elemAlign ≤ newBytes ∧ newBytes < 2 ^ 64⌝ ∗
        alloc.Heap k) :=
    X86.pure_sepConj_intro_left ⟨trivial, trivial, hnb1, hal16, halNb, by omega⟩ (X86.Entails.refl _)
  refine step_bind_exists_pure hcodeAlloc hCallAlloc
    (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (alloc.Heap k ∗ (X86.codeAt (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id) slice ∗ ctx ∗ X86.regsOwn rb23 ∗
          X86.stackBytes (rsp0 - 40#64) (stkCap - 40) ∗ _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hhp) ?_
      sep_perm)
    fun rb24 h24 => ?_
  have hrsp24 : rb24.readReg64 .rsp = rsp0 - 40#64 := h24.1
  have hrbx24 : rb24.readReg64 .rbx = sretPtr := by
    rw [sysvPreserved_gpr h24.2 .rbx (by simp)]; simp [rb23, rb22, hrbx_21, readReg64_writeReg64_of_ne]
  have hr12_24 : rb24.readReg64 .r12 = 1#64 := by
    rw [sysvPreserved_gpr h24.2 .r12 (by simp)]; simp [rb23, rb22, hr12_21, readReg64_writeReg64_of_ne]
  have hr13_24 : rb24.readReg64 .r13 = vR13 := by
    rw [sysvPreserved_gpr h24.2 .r13 (by simp)]; simp [rb23, rb22, hr13_21, readReg64_writeReg64_of_ne]
  have hr14_24 : rb24.readReg64 .r14 = BitVec.ofNat 64 newBytes := by
    rw [sysvPreserved_gpr h24.2 .r14 (by simp)]; simp [rb23, rb22, hr14_21, readReg64_writeReg64_of_ne]
  have hr15_24 : rb24.readReg64 .r15 = BitVec.ofNat 64 elemAlign := by
    rw [sysvPreserved_gpr h24.2 .r15 (by simp)]; simp [rb23, rb22, hr15_21, readReg64_writeReg64_of_ne]
  have hdf24 : rb24.rflags.df = false := by
    have := h24.2.2.1; rw [show (rb23.writeReg64 .rsp (rsp0 - 40#64 - 8#64)).rflags.df = false from hdf23] at this; exact this
  -- 0x80: test rax, rax (48 85 c0)
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x80) (len := 3) (sub := [0x48#8, 0x85#8, 0xc0#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x80 3] using (step_test_reg64_reg64 (cfg := cfg) (pc := base + 0x80#64)
      (bs := [0x48#8, 0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb24) (hext _) (by decide) (by decide) (by decide)))
    (by sep_perm) fun rb25 h25 => ?_
  have h25g : ∀ r : Reg64, rb25.readReg64 r = rb24.readReg64 r := fun r => agreeExcept_readReg64 h25 r (by simp)
  have hdf25 : rb25.rflags.df = false := by
    rw [agreeExcept_df h25]; simp [rflags_setRFlags, X86.computeLogicFlags, hdf24]
  -- Case split on OOM vs OK disjunction
  refine X86.Reaches.mono_pre (P' :=
    ((⌜rb24.readReg64 .rax = 0#64 ∧ alloc.mayOom⌝ ∗ alloc.Heap (k + 1)) ∨ₛ
      (∃ₛ cap : Nat,
        ⌜rb24.readReg64 .rax ≠ 0#64 ∧ (rb24.readReg64 .rax).toNat % 16 = 0 ∧ newBytes ≤ cap ∧
         (rb24.readReg64 .rax).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        alloc.Heap (k + 1) ∗ alloc.Block (rb24.readReg64 .rax) cap ∗
        X86.ptsToUninit (rb24.readReg64 .rax) cap)) ∗
    (X86.codeAt (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id) slice ∗ X86.regsOwn rb25 ∗
      X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗ X86.ptsToUninit (sretPtr + 16#64) 8 ∗
      X86.ptsToU64 (rsp0 - 8#64) .full vRbp ∗
      X86.ptsToU64 (rsp0 - 16#64) .full vR15 ∗
      X86.ptsToU64 (rsp0 - 24#64) .full vR14 ∗
      X86.ptsToU64 (rsp0 - 32#64) .full vR12 ∗
      X86.ptsToU64 (rsp0 - 40#64) .full vRbx ∗
      X86.stackBytes (rsp0 - 40#64) (stkCap - 40) ∗ X86.retSlot rsp0 retAddr))
    (by sep_perm) ?_
  rw [X86.sepOr_sepConj_left]
  refine X86.Reaches.or_left ?_ ?_
  · -- OOM branch: rax = 0
    refine X86.Reaches.mono_pre (by sep_perm) ?_
    refine X86.Reaches.pure_left fun ⟨hax0, hoom⟩ => ?_
    have hjne : X86.evalCond .ne rb25.rflags = false := by
      rw [agreeExcept_evalCond_af h25 .ne]; simp only [rflags_setRFlags, hax0]; exact cond_ne_test64_zero_false
    refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x83) (len := 2) (sub := [0x75#8, 0x0e#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x83#64) (cc := .ne) (disp := 0x0e#64)
          (bs := [0x75#8, 0x0e#8]) (rb := rb25) (hext _) (by decide) (by decide) (by decide)
        simp only [hjne, Bool.false_eq_true, ↓reduceIte,
          show ([0x75#8, 0x0e#8] : List (BitVec 8)).length = 2 from rfl, bv64_add_ofNat base 0x83 2] at h
        exact h) (by sep_perm) ?_
    refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x85) (len := 4) (sub := [0x4c#8, 0x89#8, 0x7b#8, 0x08#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by
        have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x85#64)
          (bs := [0x4c#8, 0x89#8, 0x7b#8, 0x08#8]) (base := .rbx) (disp := 8#64) (src := .r15)
          (rb := rb25) (hext _) (by decide) (by decide) (by decide)
        simpa [bv64_add_ofNat base 0x85 4, h25g .rbx, hrbx24, h25g .r15, hr15_24] using h) (by sep_perm) ?_
    refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x89) (len := 5) (sub := [0xb8#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat base 0x89 5] using (step_mov_reg32_imm (cfg := cfg) (pc := base + 0x89#64)
        (bs := [0xb8#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (imm := 0x10#64) (rb := rb25)
        (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
    let rb26 := rb25.writeReg64 .rax 0x10#64
    refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x8e) (len := 2) (sub := [0xeb#8, 0x0f#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by
        have h := step_jmp_rel (cfg := cfg) (pc := base + 0x8e#64) (disp := 0x0f#64)
          (bs := [0xeb#8, 0x0f#8]) (rb := rb26) (hext _) (by decide) (by decide) (by decide)
        have ha : base + 0x8e#64 + 2#64 + 0x0f#64 = base + 0x9f#64 := by bv_omega
        simpa [show ([0xeb#8, 0x0f#8] : List (BitVec 8)).length = 2 from rfl, ha] using h) (by sep_perm) ?_
    have hepi := finish_grow_epilogue (cfg := cfg) (pl := pl) (rsp0 := rsp0) (retAddr := retAddr)
      (sretPtr := sretPtr) (w0 := 1#64) (w1 := BitVec.ofNat 64 elemAlign) (w2 := BitVec.ofNat 64 newBytes)
      (vRbp := vRbp) (vR15 := vR15) (vR14 := vR14) (vR13 := vR13) (vR12 := vR12) (vRbx := vRbx)
      (slice := slice) (stkCap := stkCap) (rbCur := rb26) (frameRest := alloc.Heap (k + 1)) hext hreal
      (by omega) h264
      (by simp [rb26, h25g .rsp, hrsp24, readReg64_writeReg64_of_ne])
      (by simp [rb26, h25g .rbx, hrbx24, readReg64_writeReg64_of_ne])
      (by simp [rb26, readReg64_writeReg64_self])
      (by simp [rb26, h25g .r14, hr14_24, readReg64_writeReg64_of_ne])
      (by simp [rb26, h25g .r12, hr12_24, readReg64_writeReg64_of_ne])
      (by simp [rb26, h25g .r13, hr13_24, readReg64_writeReg64_of_ne])
      hdf25
    refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_) hepi
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
    refine X86.pure_sepConj_elim_left fun hpres => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.pure_sepConj_intro_left hpres ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
        (X86.ptsTo sretPtr .full (X86.Obj.leBytes64 1#64 ++ X86.Obj.leBytes64 (BitVec.ofNat 64 elemAlign) ++
          X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗ alloc.Heap (k + 1)))) ?_
    exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.pure_sepConj_intro_left hoom (X86.Entails.refl _)) (X86.sepOr_intro_left _ _))))
  · -- OK branch: rax = newPtr ≠ 0
    rw [X86.sepExists_sepConj_left]
    refine X86.Reaches.exists_left fun cap => ?_
    refine X86.Reaches.mono_pre (by sep_perm) ?_
    refine X86.Reaches.pure_left fun ⟨haxNe, hax16, hnbCap, hvaCap⟩ => ?_
    have hjne : X86.evalCond .ne rb25.rflags = true := by
      rw [agreeExcept_evalCond_af h25 .ne]; simp only [rflags_setRFlags]; exact cond_ne_test64_nonzero_true haxNe
    refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x83) (len := 2) (sub := [0x75#8, 0x0e#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x83#64) (cc := .ne) (disp := 0x0e#64)
          (bs := [0x75#8, 0x0e#8]) (rb := rb25) (hext _) (by decide) (by decide) (by decide)
        have ha : base + 0x83#64 + 2#64 + 0x0e#64 = base + 0x93#64 := by bv_omega
        simp only [hjne, ↓reduceIte, show ([0x75#8, 0x0e#8] : List (BitVec 8)).length = 2 from rfl, ha] at h
        exact h) (by sep_perm) ?_
    refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x93) (len := 4) (sub := [0x48#8, 0x89#8, 0x43#8, 0x08#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by
        have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 0x93#64)
          (bs := [0x48#8, 0x89#8, 0x43#8, 0x08#8]) (base := .rbx) (disp := 8#64) (src := .rax)
          (rb := rb25) (hext _) (by decide) (by decide) (by decide)
        simpa [bv64_add_ofNat base 0x93 4, h25g .rbx, hrbx24, h25g .rax] using h) (by sep_perm) ?_
    refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x97) (len := 5) (sub := [0xb8#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat base 0x97 5] using (step_mov_reg32_imm (cfg := cfg) (pc := base + 0x97#64)
        (bs := [0xb8#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (imm := 0x10#64) (rb := rb25)
        (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
    let rb26 := rb25.writeReg64 .rax 0x10#64
    refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x9c) (len := 3) (sub := [0x45#8, 0x31#8, 0xe4#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat base 0x9c 3] using (step_xor_reg32_self (cfg := cfg) (pc := base + 0x9c#64)
        (bs := [0x45#8, 0x31#8, 0xe4#8]) (r := .r12) (rb := rb26) (hext _) (by decide) (by decide) (by decide)))
      (by sep_perm) fun rb27 h27 => ?_
    have h27g : ∀ r : Reg64, rb27.readReg64 r = (rb26.writeReg64 .r12 0#64).readReg64 r :=
      fun r => agreeExcept_readReg64 h27 r (by simp)
    have hdf27 : rb27.rflags.df = false := by
      rw [agreeExcept_df h27]; simp [rflags_setRFlags, X86.computeLogicFlags, rb26, hdf25, rflags_writeReg64]
    have hepi := finish_grow_epilogue (cfg := cfg) (pl := pl) (rsp0 := rsp0) (retAddr := retAddr)
      (sretPtr := sretPtr) (w0 := 0#64) (w1 := rb24.readReg64 .rax) (w2 := BitVec.ofNat 64 newBytes)
      (vRbp := vRbp) (vR15 := vR15) (vR14 := vR14) (vR13 := vR13) (vR12 := vR12) (vRbx := vRbx)
      (slice := slice) (stkCap := stkCap) (rbCur := rb27)
      (frameRest := alloc.Heap (k + 1) ∗ alloc.Block (rb24.readReg64 .rax) cap ∗
        X86.ptsToUninit (rb24.readReg64 .rax) cap) hext hreal
      (by omega) h264
      (by simp [h27g .rsp, rb26, h25g .rsp, hrsp24, readReg64_writeReg64_of_ne])
      (by simp [h27g .rbx, rb26, h25g .rbx, hrbx24, readReg64_writeReg64_of_ne])
      (by simp [h27g .rax, rb26, readReg64_writeReg64_self, readReg64_writeReg64_of_ne])
      (by simp [h27g .r14, rb26, h25g .r14, hr14_24, readReg64_writeReg64_of_ne])
      (by simp [h27g .r12, readReg64_writeReg64_self])
      (by simp [h27g .r13, rb26, h25g .r13, hr13_24, readReg64_writeReg64_of_ne])
      hdf27
    refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_) hepi
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
    refine X86.pure_sepConj_elim_left fun hpres => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.pure_sepConj_intro_left hpres ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
        (X86.ptsTo sretPtr .full (X86.Obj.leBytes64 0#64 ++ X86.Obj.leBytes64 (rb24.readReg64 .rax) ++
          X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗ alloc.Heap (k + 1) ∗
          alloc.Block (rb24.readReg64 .rax) cap ∗ X86.ptsToUninit (rb24.readReg64 .rax) cap))) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.Entails.trans ?_ (X86.sepOr_intro_right _ _)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb24.readReg64 .rax))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ cap)
    exact X86.pure_sepConj_intro_left ⟨haxNe, hax16, hnbCap, hvaCap⟩ (X86.Entails.refl _)

/-- Check `oldCap = 0` (`0x47..0x4a`) and `newBytes ≠ 0` (`0x69..0x6c`), then hand off to
    `finish_grow_call_and_ret` at `0x6e`. -/
private theorem finish_grow_zero_check {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {alloc : RustAllocModel} {k : Nat}
    {rsp0 retAddr sretPtr vRbp vR15 vR14 vR13 vR12 vRbx : BitVec 64}
    {newBytes elemAlign allocStackNeed stkCap : Nat}
    {slice : List (BitVec 8)} {rb18 : X86Regs}
    (hext : ∀ a, cfg.prog.externAt? a = none)
    (hreal : codeAtomRealizesSlice
      rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom pl slice = true)
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hGotShim : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hGotAlloc : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hShim : FnSpecAt cfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimFnSpec allocStackNeed))
    (hAlloc : FnSpecAt cfg (pl.symAddr rustAllocSym) ctx
      (rdlAllocFnSpec alloc k newBytes elemAlign allocStackNeed))
    (hCap : 48 + allocStackNeed ≤ stkCap) (h264 : stkCap ≤ 2 ^ 64)
    (hAlign40 : X86.rspAligned16 (rsp0 - 40#64)) (hrsp40Ge : 8 ≤ (rsp0 - 40#64).toNat)
    (hnb1 : 1 ≤ newBytes) (hnbMax : newBytes + elemAlign ≤ 0x8000000000000000)
    (hal16 : elemAlign ≤ 16) (halNb : elemAlign ≤ newBytes)
    (hrsp18 : rb18.readReg64 .rsp = rsp0 - 40#64)
    (hsi18 : rb18.readReg64 .rsi = 0#64)
    (hrbx18 : rb18.readReg64 .rbx = sretPtr)
    (hr12_18 : rb18.readReg64 .r12 = 1#64)
    (hr13_18 : rb18.readReg64 .r13 = vR13)
    (hr14_18 : rb18.readReg64 .r14 = BitVec.ofNat 64 newBytes)
    (hr15_18 : rb18.readReg64 .r15 = BitVec.ofNat 64 elemAlign)
    (hdf18 : rb18.rflags.df = false) :
    let base := pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id
    X86.Reaches cfg (base + 0x47#64)
      (ctx ∗ X86.codeAt (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id) slice ∗ X86.regsOwn rb18 ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 40#64) (stkCap - 40) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full vRbp ∗
        X86.ptsToU64 (rsp0 - 16#64) .full vR15 ∗
        X86.ptsToU64 (rsp0 - 24#64) .full vR14 ∗
        X86.ptsToU64 (rsp0 - 32#64) .full vR12 ∗
        X86.ptsToU64 (rsp0 - 40#64) .full vRbx ∗
        X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
        X86.ptsToUninit (sretPtr + 16#64) 8 ∗
        alloc.Heap k ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rbOut : X86Regs,
        ⌜rbOut.readReg64 .rsp = rsp0 + 8#64 ∧
         rbOut.readReg64 .rbx = vRbx ∧ rbOut.readReg64 .rbp = vRbp ∧
         rbOut.readReg64 .r12 = vR12 ∧ rbOut.readReg64 .r13 = vR13 ∧
         rbOut.readReg64 .r14 = vR14 ∧ rbOut.readReg64 .r15 = vR15 ∧
         rbOut.rflags.df = false⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
        ((⌜alloc.mayOom⌝ ∗
          X86.ptsTo sretPtr .full
            (X86.Obj.leBytes64 1#64 ++ X86.Obj.leBytes64 (BitVec.ofNat 64 elemAlign) ++
              X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗
          alloc.Heap (k + 1)) ∨ₛ
        (∃ₛ newPtr : BitVec 64, ∃ₛ cap : Nat,
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newBytes ≤ cap ∧
           newPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsTo sretPtr .full
            (X86.Obj.leBytes64 0#64 ++ X86.Obj.leBytes64 newPtr ++
              X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗
          alloc.Heap (k + 1) ∗ alloc.Block newPtr cap ∗ X86.ptsToUninit newPtr cap))) := by
  intro base
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x47) (len := 3) (sub := [0x48#8, 0x85#8, 0xf6#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x47 3] using (step_test_reg64_reg64 (cfg := cfg) (pc := base + 0x47#64)
      (bs := [0x48#8, 0x85#8, 0xf6#8]) (r1 := .rsi) (r2 := .rsi) (rb := rb18) (hext _) (by decide) (by decide) (by decide)))
    (by sep_perm) fun rb19 h19 => ?_
  have hje2 : X86.evalCond .e rb19.rflags = true := by
    rw [agreeExcept_evalCond_af h19 .e]; simp only [rflags_setRFlags, hsi18]; exact cond_e_test64_zero_true
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x4a) (len := 2) (sub := [0x74#8, 0x1d#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x4a#64) (cc := .e) (disp := 0x1d#64)
        (bs := [0x74#8, 0x1d#8]) (rb := rb19) (hext _) (by decide) (by decide) (by decide)
      have ha : base + 0x4a#64 + 2#64 + 0x1d#64 = base + 0x69#64 := by bv_omega
      simp only [hje2, ↓reduceIte, show ([0x74#8, 0x1d#8] : List (BitVec 8)).length = 2 from rfl, ha] at h
      exact h) (by sep_perm) ?_
  have h19g : ∀ r : Reg64, rb19.readReg64 r = rb18.readReg64 r := fun r => agreeExcept_readReg64 h19 r (by simp)
  have hr14_19 : rb19.readReg64 .r14 = BitVec.ofNat 64 newBytes := by rw [h19g .r14, hr14_18]
  have hnbNe0 : (BitVec.ofNat 64 newBytes : BitVec 64) ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newBytes < 2 ^ 64)] at this
    omega
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x69) (len := 3) (sub := [0x4d#8, 0x85#8, 0xf6#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x69 3] using (step_test_reg64_reg64 (cfg := cfg) (pc := base + 0x69#64)
      (bs := [0x4d#8, 0x85#8, 0xf6#8]) (r1 := .r14) (r2 := .r14) (rb := rb19) (hext _) (by decide) (by decide) (by decide)))
    (by sep_perm) fun rb20 h20 => ?_
  have hje3 : X86.evalCond .e rb20.rflags = false := by
    rw [agreeExcept_evalCond_af h20 .e]; simp only [rflags_setRFlags, hr14_19]
    exact cond_e_test64_nonzero_false hnbNe0
  refine step_bind (codeAt_atom_pre_got_eq hreal (off := 0x6c) (len := 2) (sub := [0x74#8, 0x22#8])
      (r := { offset := 0x70, kind := .gotpcrel, target := .sym rustNoAllocShimSym false, addend := (-4) })
      (a2 := 0x15#8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (Or.inl rfl)
      (by decide +kernel) (by decide +kernel))
    (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x6c#64) (cc := .e) (disp := 0x22#64)
        (bs := [0x74#8, 0x22#8]) (rb := rb20) (hext _) (by decide) (by decide) (by decide)
      simp only [hje3, Bool.false_eq_true, ↓reduceIte,
        show ([0x74#8, 0x22#8] : List (BitVec 8)).length = 2 from rfl, bv64_add_ofNat base 0x6c 2] at h
      exact h) (by sep_perm) ?_
  have h20g : ∀ r : Reg64, rb20.readReg64 r = rb19.readReg64 r := fun r => agreeExcept_readReg64 h20 r (by simp)
  have htail := finish_grow_call_and_ret (cfg := cfg) (pl := pl) (ctx := ctx) (alloc := alloc) (k := k)
    (rsp0 := rsp0) (retAddr := retAddr) (sretPtr := sretPtr)
    (vRbp := vRbp) (vR15 := vR15) (vR14 := vR14) (vR13 := vR13) (vR12 := vR12) (vRbx := vRbx)
    (newBytes := newBytes) (elemAlign := elemAlign) (allocStackNeed := allocStackNeed) (stkCap := stkCap)
    (slice := slice) (rbCur := rb20) hext hreal hShimDef hAllocDef hGotShim hGotAlloc hShim hAlloc
    hCap h264 hAlign40 hrsp40Ge hnb1 hal16 halNb hnbMax
    (by rw [h20g .rsp, h19g .rsp, hrsp18])
    (by rw [h20g .rbx, h19g .rbx, hrbx18])
    (by rw [h20g .r12, h19g .r12, hr12_18])
    (by rw [h20g .r13, h19g .r13, hr13_18])
    (by rw [h20g .r14, hr14_19])
    (by rw [h20g .r15, h19g .r15, hr15_18])
    (by rw [agreeExcept_df h20]; simp only [rflags_setRFlags, X86.computeLogicFlags]
        rw [agreeExcept_df h19]; simp only [rflags_setRFlags, X86.computeLogicFlags, hdf18])
  exact X86.Reaches.mono_pre (by sep_perm) htail

private theorem decode_movabs_rcx_isize_min :
    X86.decode [0x48#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x80#8] =
      some (.movabs .rcx 0x8000000000000000#64, 10) := by decide

private theorem sub_isize_min {elemAlign : Nat} (hal : elemAlign ≤ 16) :
    (0x8000000000000000#64 : BitVec 64) - BitVec.ofNat 64 elemAlign =
      BitVec.ofNat 64 (0x8000000000000000 - elemAlign) := by
  have h1 : (0x8000000000000000#64 : BitVec 64).toNat = 0x8000000000000000 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [bv64_toNat_sub_of_le (by rw [h1]; omega), h1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

/-- Middle section of `finish_grow` fresh-alloc path: from `0x17` (`mul rcx`, overflow + `isize::MAX`
    checks) through `0x47`, handing off to `finish_grow_zero_check`. -/
private theorem finish_grow_overflow_check {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {alloc : RustAllocModel} {k : Nat}
    {rsp0 retAddr sretPtr vRbp vR15 vR14 vR13 vR12 vRbx : BitVec 64}
    {newCap elemAlign elemSize allocStackNeed stkCap : Nat}
    {slice : List (BitVec 8)} {rb10 : X86Regs}
    (hext : ∀ a, cfg.prog.externAt? a = none)
    (hreal : codeAtomRealizesSlice
      rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom pl slice = true)
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hGotShim : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hGotAlloc : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hShim : FnSpecAt cfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimFnSpec allocStackNeed))
    (hAlloc : FnSpecAt cfg (pl.symAddr rustAllocSym) ctx
      (rdlAllocFnSpec alloc k (newCap * elemSize) elemAlign allocStackNeed))
    (hCap : 48 + allocStackNeed ≤ stkCap) (h264 : stkCap ≤ 2 ^ 64)
    (hAlign40 : X86.rspAligned16 (rsp0 - 40#64)) (hrsp40Ge : 8 ≤ (rsp0 - 40#64).toNat)
    (hnc64 : newCap < 2 ^ 64) (hes64 : elemSize < 2 ^ 64)
    (hnb1 : 1 ≤ newCap * elemSize) (hnbMax : newCap * elemSize + elemAlign ≤ 0x8000000000000000)
    (hal16 : elemAlign ≤ 16) (halNb : elemAlign ≤ newCap * elemSize)
    (hrsp10 : rb10.readReg64 .rsp = rsp0 - 40#64)
    (hax10 : rb10.readReg64 .rax = BitVec.ofNat 64 elemSize)
    (hcx10 : rb10.readReg64 .rcx = BitVec.ofNat 64 newCap)
    (hsi10 : rb10.readReg64 .rsi = 0#64)
    (hrbx10 : rb10.readReg64 .rbx = sretPtr)
    (hr13_10 : rb10.readReg64 .r13 = vR13)
    (hr15_10 : rb10.readReg64 .r15 = BitVec.ofNat 64 elemAlign)
    (hdf10 : rb10.rflags.df = false) :
    let base := pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id
    let newBytes := newCap * elemSize
    X86.Reaches cfg (base + 0x17#64)
      (ctx ∗ X86.codeAt (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id) slice ∗ X86.regsOwn rb10 ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 40#64) (stkCap - 40) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full vRbp ∗
        X86.ptsToU64 (rsp0 - 16#64) .full vR15 ∗
        X86.ptsToU64 (rsp0 - 24#64) .full vR14 ∗
        X86.ptsToU64 (rsp0 - 32#64) .full vR12 ∗
        X86.ptsToU64 (rsp0 - 40#64) .full vRbx ∗
        X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
        X86.ptsToUninit (sretPtr + 16#64) 8 ∗
        alloc.Heap k ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rbOut : X86Regs,
        ⌜rbOut.readReg64 .rsp = rsp0 + 8#64 ∧
         rbOut.readReg64 .rbx = vRbx ∧ rbOut.readReg64 .rbp = vRbp ∧
         rbOut.readReg64 .r12 = vR12 ∧ rbOut.readReg64 .r13 = vR13 ∧
         rbOut.readReg64 .r14 = vR14 ∧ rbOut.readReg64 .r15 = vR15 ∧
         rbOut.rflags.df = false⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
        ((⌜alloc.mayOom⌝ ∗
          X86.ptsTo sretPtr .full
            (X86.Obj.leBytes64 1#64 ++ X86.Obj.leBytes64 (BitVec.ofNat 64 elemAlign) ++
              X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗
          alloc.Heap (k + 1)) ∨ₛ
        (∃ₛ newPtr : BitVec 64, ∃ₛ cap : Nat,
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newBytes ≤ cap ∧
           newPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsTo sretPtr .full
            (X86.Obj.leBytes64 0#64 ++ X86.Obj.leBytes64 newPtr ++
              X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗
          alloc.Heap (k + 1) ∗ alloc.Block newPtr cap ∗ X86.ptsToUninit newPtr cap))) := by
  intro base newBytes
  -- 0x17: mul rcx (48 f7 e1)
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x17) (len := 3) (sub := [0x48#8, 0xf7#8, 0xe1#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x17 3] using (step_mul_reg64 (cfg := cfg) (pc := base + 0x17#64)
      (bs := [0x48#8, 0xf7#8, 0xe1#8]) (src := .rcx) (rb := rb10) (hext _) (by decide) (by decide) (by decide)))
    (by sep_perm) fun rb11 h11 => ?_
  have h11g : ∀ r : Reg64, rb11.readReg64 r =
      ((rb10.writeReg64 .rax (BitVec.ofNat 64 ((rb10.readReg64 .rax).toNat * (rb10.readReg64 .rcx).toNat))).writeReg64
        .rdx (BitVec.ofNat 64 (((rb10.readReg64 .rax).toNat * (rb10.readReg64 .rcx).toNat) >>> 64))).readReg64 r :=
    fun r => agreeExcept_readReg64 h11 r (by simp)
  have hprod : (rb10.readReg64 .rax).toNat * (rb10.readReg64 .rcx).toNat = newBytes := by
    rw [hax10, hcx10, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hes64, Nat.mod_eq_of_lt hnc64, Nat.mul_comm]
  have hofFalse : X86.evalCond .o rb11.rflags = false := by
    rw [agreeExcept_evalCond_mul h11]
    simp only [X86.evalCond, rflags_setRFlags, hprod]
    have hhi0 : newBytes >>> 64 = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
    simp [hhi0]
  have hax11 : rb11.readReg64 .rax = BitVec.ofNat 64 newBytes := by
    rw [h11g .rax, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, hprod]
  -- 0x1a: mov r14, rax (49 89 c6)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x1a) (len := 3) (sub := [0x49#8, 0x89#8, 0xc6#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x1a 3, hax11] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x1a#64)
      (bs := [0x49#8, 0x89#8, 0xc6#8]) (dst := .r14) (src := .rax) (rb := rb11) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb12 := rb11.writeReg64 .r14 (BitVec.ofNat 64 newBytes)
  -- 0x1d: seto al (0f 90 c0)
  have hof12 : X86.evalCond .o rb12.rflags = false := hofFalse
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x1d) (len := 3) (sub := [0x0f#8, 0x90#8, 0xc0#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x1d 3, hof12] using (step_setcc_reg8 (cfg := cfg) (pc := base + 0x1d#64)
      (bs := [0x0f#8, 0x90#8, 0xc0#8]) (cc := .o) (dst := .al) (rb := rb12) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb13 := rb12.writeReg8 .al 0#8
  have hal0 : rb13.readReg8 .al = 0#8 := readReg8_writeReg8_al _ _
  -- 0x20: movabs rcx, 0x8000000000000000
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x20) (len := 10)
      (sub := [0x48#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x80#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x20 10] using (step_movabs (cfg := cfg) (pc := base + 0x20#64)
      (bs := [0x48#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x80#8])
      (dst := .rcx) (imm := 0x8000000000000000#64) (rb := rb13) (hext _) (by decide) (by decide) decode_movabs_rcx_isize_min)) (by sep_perm) ?_
  let rb14 := rb13.writeReg64 .rcx 0x8000000000000000#64
  have h11ne : ∀ r : Reg64, r ≠ .rax → r ≠ .rdx → rb11.readReg64 r = rb10.readReg64 r := by
    intro r h1 h2
    rw [h11g r, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm]
  have hr15_14 : rb14.readReg64 .r15 = BitVec.ofNat 64 elemAlign := by
    simp [rb14, rb13, rb12, h11ne .r15 (by decide) (by decide), hr15_10, readReg64_writeReg8_al, readReg64_writeReg64_of_ne]
  have hsub := sub_isize_min hal16
  have hdf14 : rb14.rflags.df = false := by
    simp only [rb14, rb13, rb12, rflags_writeReg64, rflags_writeReg8]
    rw [agreeExcept_df h11]; simp [rflags_setRFlags, hdf10]
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x2a) (len := 3) (sub := [0x4c#8, 0x29#8, 0xf9#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_sub_reg64_reg64 (cfg := cfg) (pc := base + 0x2a#64)
        (bs := [0x4c#8, 0x29#8, 0xf9#8]) (dst := .rcx) (src := .r15) (rb := rb14) (hext _) (by decide) (by decide) (by decide)
      have hcx14 : rb14.readReg64 .rcx = 0x8000000000000000#64 := readReg64_writeReg64_self _ _ _
      simpa [bv64_add_ofNat base 0x2a 3, hcx14, hr15_14, hsub, hdf14] using h) (by sep_perm) ?_
  let rb15 := (rb14.writeReg64 .rcx (BitVec.ofNat 64 (0x8000000000000000 - elemAlign))).setRFlags
    (X86.computeSub .Q64 0x8000000000000000#64 (BitVec.ofNat 64 elemAlign) false false).2
  have hr14_15 : rb15.readReg64 .r14 = BitVec.ofNat 64 newBytes := by
    simp [rb15, rb14, rb13, rb12, readReg64_writeReg8_al, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hcx_15 : rb15.readReg64 .rcx = BitVec.ofNat 64 (0x8000000000000000 - elemAlign) := by
    simp [rb15, readReg64_setRFlags, readReg64_writeReg64_self]
  have hdf15 : rb15.rflags.df = false := by simp [rb15, X86.computeSub, rflags_setRFlags]
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x2d) (len := 3) (sub := [0x49#8, 0x39#8, 0xce#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x2d#64)
        (bs := [0x49#8, 0x39#8, 0xce#8]) (r1 := .r14) (r2 := .rcx) (rb := rb15) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat base 0x2d 3, hr14_15, hcx_15, hdf15] using h) (by sep_perm) ?_
  let rf15 := (X86.computeSub .Q64 (BitVec.ofNat 64 newBytes) (BitVec.ofNat 64 (0x8000000000000000 - elemAlign)) false false).2
  have hca : X86.evalCond .a rf15 = false :=
    cond_a_of_cmp_le_false (bv64_le_of_nat_le (by omega) (by omega))
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x30) (len := 3) (sub := [0x0f#8, 0x97#8, 0xc1#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_setcc_reg8 (cfg := cfg) (pc := base + 0x30#64)
        (bs := [0x0f#8, 0x97#8, 0xc1#8]) (cc := .a) (dst := .cl) (rb := rb15.setRFlags rf15) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat base 0x30 3, rflags_setRFlags, hca] using h) (by sep_perm) ?_
  let rb16 := (rb15.setRFlags rf15).writeReg8 .cl 0#8
  have hcl0 : rb16.readReg8 .cl = 0#8 := readReg8_writeReg8_cl _ _
  have hal0' : rb16.readReg8 .al = 0#8 := by
    simp [rb16, rb15, rb14, readReg8_writeReg8_al_cl, readReg8_setRFlags, readReg8_writeReg64_al, hal0]
  -- 0x33: or cl, al; 0x35: mov r12d, 1; 0x3b: je 0x47
  refine step_bind_exists_pure (codeAt_atom_noReloc_eq hreal (off := 0x33) (len := 2) (sub := [0x08#8, 0xc1#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_or_reg8_reg8 (cfg := cfg) (pc := base + 0x33#64)
        (bs := [0x08#8, 0xc1#8]) (dst := .cl) (src := .al) (rb := rb16) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat base 0x33 2, hcl0, hal0'] using h)
    (by sep_perm) fun rb17 h17 => ?_
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x35) (len := 6) (sub := [0x41#8, 0xbc#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x35 6] using (step_mov_reg32_imm (cfg := cfg) (pc := base + 0x35#64)
      (bs := [0x41#8, 0xbc#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r12) (imm := 1#64) (rb := rb17) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb18 := rb17.writeReg64 .r12 1#64
  have hje1 : X86.evalCond .e rb18.rflags = true := by
    rw [show rb18.rflags = rb17.rflags from rfl, agreeExcept_evalCond_af h17 .e]
    simp only [rflags_setRFlags]; exact cond_e_or_zero_zero_true
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x3b) (len := 2) (sub := [0x74#8, 0x0a#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x3b#64) (cc := .e) (disp := 0x0a#64)
        (bs := [0x74#8, 0x0a#8]) (rb := rb18) (hext _) (by decide) (by decide) (by decide)
      have ha : base + 0x3b#64 + 2#64 + 0x0a#64 = base + 0x47#64 := by bv_omega
      simp only [hje1, ↓reduceIte, show ([0x74#8, 0x0a#8] : List (BitVec 8)).length = 2 from rfl, ha] at h
      exact h) (by sep_perm) ?_
  -- Hand off to `finish_grow_zero_check` at `base + 0x47`
  have h17g : ∀ r : Reg64, rb17.readReg64 r = (rb16.writeReg8 .cl 0#8).readReg64 r := by
    intro r
    have h := agreeExcept_readReg64 h17 r (by simp)
    simpa only [readReg64_setRFlags] using h
  have h18ne : ∀ r : Reg64, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .r12 → r ≠ .r14 →
      rb18.readReg64 r = rb10.readReg64 r := by
    intro r hax hdx hcx hr12 hr14
    rw [readReg64_writeReg64_of_ne _ hr12.symm, h17g r, readReg64_writeReg8_cl _ hcx,
        readReg64_writeReg8_cl _ hcx, readReg64_setRFlags, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ hcx.symm, readReg64_writeReg64_of_ne _ hcx.symm,
        readReg64_writeReg8_al _ hax, readReg64_writeReg64_of_ne _ hr14.symm, h11ne r hax hdx]
  have htail := finish_grow_zero_check (cfg := cfg) (pl := pl) (ctx := ctx) (alloc := alloc) (k := k)
    (rsp0 := rsp0) (retAddr := retAddr) (sretPtr := sretPtr)
    (vRbp := vRbp) (vR15 := vR15) (vR14 := vR14) (vR13 := vR13) (vR12 := vR12) (vRbx := vRbx)
    (newBytes := newBytes) (elemAlign := elemAlign) (allocStackNeed := allocStackNeed) (stkCap := stkCap)
    (slice := slice) (rb18 := rb18) hext hreal hShimDef hAllocDef hGotShim hGotAlloc hShim hAlloc
    hCap h264 hAlign40 hrsp40Ge hnb1 hnbMax hal16 halNb
    (by rw [h18ne .rsp (by decide) (by decide) (by decide) (by decide) (by decide), hrsp10])
    (by rw [h18ne .rsi (by decide) (by decide) (by decide) (by decide) (by decide), hsi10])
    (by rw [h18ne .rbx (by decide) (by decide) (by decide) (by decide) (by decide), hrbx10])
    (by simp [rb18, readReg64_writeReg64_self])
    (by rw [h18ne .r13 (by decide) (by decide) (by decide) (by decide) (by decide), hr13_10])
    (by simp [rb18, h17g .r14, rb16, rb15, rb14, rb13, rb12,
          readReg64_writeReg8_al, readReg64_writeReg8_cl, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne])
    (by rw [h18ne .r15 (by decide) (by decide) (by decide) (by decide) (by decide), hr15_10])
    (by rw [show rb18.rflags.df = rb17.rflags.df from rfl, agreeExcept_df h17]
        simp [rflags_setRFlags, X86.computeLogicFlags, rb16, rf15, X86.computeSub, rflags_writeReg8])
  exact X86.Reaches.mono_pre (by sep_perm) htail

/-- Verified fresh-allocation contract for `alloc::raw_vec::RawVecInner::finish_grow`:
    handles `oldCap = 0`, `1 ≤ newCap * elemSize`, `newBytes + elemAlign ≤ 2^63`, invokes
    `__rust_no_alloc_shim_is_unstable_v2` and `__rust_alloc(newBytes, elemAlign)`, and populates
    the 24-byte `sret` `Result<(*mut u8, usize), TryReserveError>` on both success and OOM. -/
public theorem rawVec_finish_grow_fresh_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {alloc : RustAllocModel} {k : Nat} {sretPtr : BitVec 64}
    {newCap elemAlign elemSize allocStackNeed : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr finishGrowSym =
      pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtomId)
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom pl)
    (hGotShim : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hGotAlloc : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hShim : FnSpecAt cfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimFnSpec allocStackNeed))
    (hAlloc : FnSpecAt cfg (pl.symAddr rustAllocSym) ctx
      (rdlAllocFnSpec alloc k (newCap * elemSize) elemAlign allocStackNeed)) :
    FnSpecAt cfg (pl.symAddr finishGrowSym) ctx
      (rawVecFinishGrowFreshFnSpec alloc k sretPtr newCap elemAlign elemSize allocStackNeed) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  simp only [rawVecFinishGrowFreshFnSpec, Helpers.readCallConvArgs_sysv6] at hCap ⊢
  let newBytes := newCap * elemSize
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb.readReg64 .rdi = sretPtr ∧ rb.readReg64 .rsi = 0#64 ∧
          rb.readReg64 .rcx = BitVec.ofNat 64 newCap ∧
          rb.readReg64 .r8 = BitVec.ofNat 64 elemAlign ∧
          rb.readReg64 .r9 = BitVec.ofNat 64 elemSize ∧
          newCap < 2 ^ 64 ∧ elemSize < 2 ^ 64 ∧
          1 ≤ newBytes ∧ newBytes + elemAlign ≤ 0x8000000000000000 ∧
          elemAlign ≤ 16 ∧ elemAlign ≤ newBytes⌝ ∗
        (X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
          ctx ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.ptsToUninit sretPtr 24 ∗ alloc.Heap k))) ?_
  refine X86.Reaches.pure_left fun ⟨hrdi, hrsi, hrcx, hr8, hr9, hnc64, hes64, hnb1, hnbMax, hal16, halNb⟩ => ?_
  refine reaches_stackBytes_bounds fun hrspGe h264 => ?_
  refine X86.Reaches.mono_pre (P' := ctx ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
    tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
    X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.ptsToUninit sretPtr 24 ∗ alloc.Heap k) (by sep_perm) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id
  let rsp0 := rb.readReg64 .rsp
  -- Split 40B stack frame + 24B sret buffer
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono
      (split_stack_5x8 rsp0 (by omega))
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (split_uninit_24 sretPtr))))))))) ?_
  -- Prologue 0x00..0x0b: 5 pushes
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x00) (len := 1) (sub := [0x55#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [BitVec.add_zero] using (step_push_reg64 (cfg := cfg) (pc := base + 0#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp0 - 8#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x01) (len := 3) (sub := [0x48#8, 0x89#8, 0xe5#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x01 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x01#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x04) (len := 2) (sub := [0x41#8, 0x57#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x04#64) (bs := [0x41#8, 0x57#8])
        (src := .r15) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      have ha : rb2.readReg64 .rsp - 8#64 = rsp0 - 16#64 := by simp [rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0x04 2, ha] using h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp (rsp0 - 16#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x06) (len := 2) (sub := [0x41#8, 0x56#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x06#64) (bs := [0x41#8, 0x56#8])
        (src := .r14) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      have ha : rb3.readReg64 .rsp - 8#64 = rsp0 - 24#64 := by simp [rb3, readReg64_writeReg64_self]; bv_omega
      simpa [bv64_add_ofNat base 0x06 2, ha] using h) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp (rsp0 - 24#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x08) (len := 2) (sub := [0x41#8, 0x54#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x08#64) (bs := [0x41#8, 0x54#8])
        (src := .r12) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      have ha : rb4.readReg64 .rsp - 8#64 = rsp0 - 32#64 := by simp [rb4, readReg64_writeReg64_self]; bv_omega
      simpa [bv64_add_ofNat base 0x08 2, ha] using h) (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rsp (rsp0 - 32#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0a) (len := 1) (sub := [0x53#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x0a#64) (bs := [0x53#8])
        (src := .rbx) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      have ha : rb5.readReg64 .rsp - 8#64 = rsp0 - 40#64 := by simp [rb5, readReg64_writeReg64_self]; bv_omega
      simpa [bv64_add_ofNat base 0x0a 1, ha] using h) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rsp (rsp0 - 40#64)
  -- 0x0b..0x17: mov r15, r8; mov r8, rdx; mov rbx, rdi; mov rax, r9
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0b) (len := 3) (sub := [0x4d#8, 0x89#8, 0xc7#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x0b 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x0b#64)
      (bs := [0x4d#8, 0x89#8, 0xc7#8]) (dst := .r15) (src := .r8) (rb := rb6) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .r15 (rb6.readReg64 .r8)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0e) (len := 3) (sub := [0x49#8, 0x89#8, 0xd0#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x0e 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x0e#64)
      (bs := [0x49#8, 0x89#8, 0xd0#8]) (dst := .r8) (src := .rdx) (rb := rb7) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .r8 (rb7.readReg64 .rdx)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x11) (len := 3) (sub := [0x48#8, 0x89#8, 0xfb#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x11 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x11#64)
      (bs := [0x48#8, 0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi) (rb := rb8) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .rbx (rb8.readReg64 .rdi)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x14) (len := 3) (sub := [0x4c#8, 0x89#8, 0xc8#8]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x14 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x14#64)
      (bs := [0x4c#8, 0x89#8, 0xc8#8]) (dst := .rax) (src := .r9) (rb := rb9) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb10 := rb9.writeReg64 .rax (rb9.readReg64 .r9)
  have hAlign40 : X86.rspAligned16 (rsp0 - 40#64) := by
    have h1 := rspAlignedEntry_sub8_aligned16 hAlign (by omega)
    have h2 := rspAligned16_sub_aligned16 h1 (k := 32) (by decide) (by rw [bv64_toNat_sub_of_le (by omega)]; omega)
    have heq : rsp0 - 8#64 - 32#64 = rsp0 - 40#64 := by bv_omega
    rw [← heq]; exact h2
  have hrsp40Ge : 8 ≤ (rsp0 - 40#64).toNat := by
    rw [bv64_toNat_sub_of_le (by dsimp only [rsp0]; omega)]; dsimp only [rsp0]; omega
  have hmid := finish_grow_overflow_check (cfg := cfg) (pl := pl) (ctx := ctx) (alloc := alloc) (k := k)
    (rsp0 := rsp0) (retAddr := retAddr) (sretPtr := sretPtr)
    (vRbp := rb.readReg64 .rbp) (vR15 := rb2.readReg64 .r15) (vR14 := rb3.readReg64 .r14)
    (vR13 := rb.readReg64 .r13) (vR12 := rb4.readReg64 .r12) (vRbx := rb5.readReg64 .rbx)
    (newCap := newCap) (elemAlign := elemAlign) (elemSize := elemSize)
    (allocStackNeed := allocStackNeed) (stkCap := stkCap) (slice := slice) (rb10 := rb10)
    hext hreal hShimDef hAllocDef hGotShim hGotAlloc hShim hAlloc
    hCap h264 hAlign40 hrsp40Ge hnc64 hes64 hnb1 hnbMax hal16 halNb
    (by simp [rb10, rb9, rb8, rb7, rb6, readReg64_writeReg64_self, readReg64_writeReg64_of_ne])
    (by simp [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hr9, readReg64_writeReg64_self, readReg64_writeReg64_of_ne])
    (by simp [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrcx, readReg64_writeReg64_of_ne])
    (by simp [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrsi, readReg64_writeReg64_of_ne])
    (by simp [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrdi, readReg64_writeReg64_self, readReg64_writeReg64_of_ne])
    (by simp [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne])
    (by simp [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hr8, readReg64_writeReg64_self, readReg64_writeReg64_of_ne])
    (by simp [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hDf, rflags_writeReg64])
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_) hmid
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
  refine X86.pure_sepConj_elim_left fun ⟨hrspO, hrbxO, hrbpO, hr12O, hr13O, hr14O, hr15O, hdfO⟩ => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  exact X86.pure_sepConj_intro_left (sysvPreserved_of_same_calleeSaved hrspO (by rw [hdfO, hDf])
    (by simpa [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne] using hrbxO) hrbpO
    (by simpa [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne] using hr12O) hr13O
    (by simpa [rb3, rb2, rb1, readReg64_writeReg64_of_ne] using hr14O)
    (by simpa [rb2, rb1, readReg64_writeReg64_of_ne] using hr15O)) (X86.Entails.refl _)

end VerifiedLibraries.RustStdX86
