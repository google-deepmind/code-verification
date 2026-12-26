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
# Verified Global Allocator Leaf Proofs (`VerifiedLibraries.RustStdX86.Proofs.AllocLeaves`)

Placement-generic `ProofLib.X86.ABI.FnSpecAt` proofs for the four Rust `1.98.1`
`x86_64-unknown-linux-musl` global allocator dispatchers:
- `__rustc::__rdl_dealloc` -> `free`
- `__rustc::__rdl_alloc` (`align ≤ 16 ∧ align ≤ size`) -> `malloc`
- `__rustc::__rdl_realloc` (`align ≤ 16 ∧ align ≤ new_size`) -> `realloc`
- `__rustc::__rdl_alloc_zeroed` (`align ≤ 16 ∧ align ≤ size`) -> `calloc`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-! ## Shared BitVec, Stack-Frame, and GOT Tail-Jump Helpers -/

private theorem bv64_and_allOnes (x : BitVec 64) : (x &&& 0xffffffffffffffff#64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]; simp [hi]

private theorem mask_low8_bit {i : Nat} (hi : i < 8) :
    (0xffffffffffffff00#64 : BitVec 64).getLsbD i = false := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem regFile_get_set_self (rf : X86.RegFile) (r : Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by
  cases r <;> rfl

private theorem regFile_get_set_ne (rf : X86.RegFile) (r1 r2 : Reg64) (v : BitVec 64)
    (hne : r2 ≠ r1) : (rf.set r1 v).get r2 = rf.get r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem readReg8_writeReg8_low (rb : X86Regs) {r : Reg8} (hlo : r.isHigh = false) (v : BitVec 8) :
    (rb.writeReg8 r v).readReg8 r = v := by
  simp only [X86Regs.readReg8, X86Regs.writeReg8, hlo, Bool.false_eq_true, ↓reduceIte,
    regFile_get_set_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    Nat.zero_add, hi, decide_true, Bool.true_and, mask_low8_bit hi, Bool.and_false,
    Bool.false_or]
  change (BitVec.setWidth 64 v).getLsbD i = v.getLsbD i
  simp [show i < 64 by omega]

private theorem readReg8_writeReg8_al (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .al v).readReg8 .al = v := readReg8_writeReg8_low rb rfl v

private theorem readReg8_writeReg8_cl (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .cl v).readReg8 .cl = v := readReg8_writeReg8_low rb rfl v

private theorem readReg64_writeReg8_of_ne (rb : X86Regs) {r8 : Reg8} {r64 : Reg64}
    (hne : r64 ≠ r8.toReg64) (v : BitVec 8) :
    (rb.writeReg8 r8 v).readReg64 r64 = rb.readReg64 r64 := by
  simp only [X86Regs.readReg64, X86Regs.writeReg8]
  exact regFile_get_set_ne rb.regs r8.toReg64 r64 _ hne

private theorem readReg64_writeReg8_al (rb : X86Regs) {r64 : Reg64} (hne : r64 ≠ .rax) (v : BitVec 8) :
    (rb.writeReg8 .al v).readReg64 r64 = rb.readReg64 r64 := readReg64_writeReg8_of_ne rb hne v

private theorem readReg64_writeReg8_cl (rb : X86Regs) {r64 : Reg64} (hne : r64 ≠ .rcx) (v : BitVec 8) :
    (rb.writeReg8 .cl v).readReg64 r64 = rb.readReg64 r64 := readReg64_writeReg8_of_ne rb hne v

private theorem readReg8_writeReg8_al_cl (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .cl v).readReg8 .al = rb.readReg8 .al := by
  simp only [X86Regs.readReg8, X86Regs.writeReg8, Reg8.toReg64, Reg8.isHigh,
    Bool.false_eq_true, ↓reduceIte, regFile_get_set_ne rb.regs .rcx .rax _ (by decide)]

private theorem readReg8_setRFlags (rb : X86Regs) (rf : RFlags) (r : Reg8) :
    (rb.setRFlags rf).readReg8 r = rb.readReg8 r := rfl

private theorem rflags_writeReg8 (rb : X86Regs) (r : Reg8) (v : BitVec 8) :
    (rb.writeReg8 r v).rflags = rb.rflags := rfl

private theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem bv64_ult_17_of_le16 {align : Nat} (h : align ≤ 16) :
    ((BitVec.ofNat 64 align).toNat < (17#64 : BitVec 64).toNat) := by
  have h1 : (BitVec.ofNat 64 align).toNat = align := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]; change align < 17; omega

private theorem bv64_le_of_nat_le {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb]
  exact hab

private theorem cond_b_of_cmp_lt {a b : BitVec 64} {df : Bool} (h : a.toNat < b.toNat) :
    X86.evalCond .b (X86.computeSub .Q64 a b false df).2 = true := by
  simp only [X86.evalCond, X86.computeSub, X86.opSizeMask, X86.OpSize.bits, bv64_and_allOnes,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  simpa using h

private theorem cond_be_of_cmp_le {a b : BitVec 64} {df : Bool} (h : a.toNat ≤ b.toNat) :
    X86.evalCond .be (X86.computeSub .Q64 a b false df).2 = true := by
  simp only [X86.evalCond, X86.computeSub, X86.opSizeMask, X86.OpSize.bits, bv64_and_allOnes,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  by_cases hlt : a.toNat < b.toNat
  · simp [hlt]
  · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
    subst heq; simp

private theorem cond_e_test_one_one_false {df : Bool} :
    X86.evalCond .e (X86.computeLogicFlags .B8 ((1#8 &&& 1#8).zeroExtend 64) df).1 = false := by
  cases df <;> decide

private theorem agreeExcept_readReg64 {ug : BitVec 16} {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (r : Reg64) (hbit : ug.getLsbD r.toNat = false) :
    rb2.readReg64 r = rb1.readReg64 r :=
  (h.1 r hbit).symm

private theorem agreeExcept_df {ug : BitVec 16} {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) :
    rb2.rflags.df = rb1.rflags.df :=
  h.2.2.1.2.2.2.2.2.2.symm

private theorem agreeExcept_evalCond_af {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2)
    (cc : CondCode) : X86.evalCond cc rb2.rflags = X86.evalCond cc rb1.rflags := by
  rcases h with ⟨_, _, ⟨hcf, hpf, _, hzf, hsf, hof, _⟩, _⟩
  cases cc <;> simp [X86.evalCond, (hcf rfl).symm, (hzf rfl).symm, (hsf rfl).symm,
    (hof rfl).symm, (hpf rfl).symm]

private theorem sysvPreserved_gpr {rb1 rb2 : X86Regs}
    (h : SysvPreserved sysv6Cc rb1 rb2) (r : Reg64)
    (hr : X86Loc.gpr r ∈ sysv6Cc.preservedLocs) :
    rb2.readReg64 r = rb1.readReg64 r := by
  simpa [x86LocEnv] using h.2.2 (.gpr r) hr

private theorem mem_sysv6_preserved (r : Reg64)
    (hr : r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15) :
    X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sysv6Cc, mkX86Cc, x86PreservedLocs]

private theorem sysvPreserved_trans_regs {rb0 rb1 rb2 : X86Regs}
    (h01 : rb1.readReg64 .rsp = rb0.readReg64 .rsp ∧
      rb1.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb1.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb1.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb1.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb1.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb1.readReg64 .r15 = rb0.readReg64 .r15 ∧
      rb1.rflags.df = rb0.rflags.df)
    (h12 : SysvPreserved sysv6Cc rb1 rb2) :
    SysvPreserved sysv6Cc rb0 rb2 := by
  rcases h01 with ⟨hrsp, hrbx, hrbp, hr12, hr13, hr14, hr15, hdf⟩
  exact sysvPreserved_of_same_calleeSaved
    (by rw [h12.1, hrsp]) (by rw [h12.2.1, hdf])
    (by rw [sysvPreserved_gpr h12 .rbx (mem_sysv6_preserved .rbx (by simp)), hrbx])
    (by rw [sysvPreserved_gpr h12 .rbp (mem_sysv6_preserved .rbp (by simp)), hrbp])
    (by rw [sysvPreserved_gpr h12 .r12 (mem_sysv6_preserved .r12 (by simp)), hr12])
    (by rw [sysvPreserved_gpr h12 .r13 (mem_sysv6_preserved .r13 (by simp)), hr13])
    (by rw [sysvPreserved_gpr h12 .r14 (mem_sysv6_preserved .r14 (by simp)), hr14])
    (by rw [sysvPreserved_gpr h12 .r15 (mem_sysv6_preserved .r15 (by simp)), hr15])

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
    unfold codeAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true] at hreal
    exact hreal.2
  simpa using codeAtomRealizesBytes_got6 hb
    hsorted hnoTls hgap2 hclear (fun _ _ _ => Nat.zero_le _) hr hgot ha2 (by simpa using hOrig)

private theorem got_tail_jmp {cfg : RunCfg} {pl : LinkPlacement} {atom : CodeAtom}
    {slice : List (BitVec 8)} {ctx F : X86.SepProp} [X86.SepPersistent ctx]
    {off : Nat} {sym : String} {rb : X86Regs} {post : BitVec 64 → X86.SepProp}
    (hext : cfg.prog.externAt? (pl.atomAddr atom.id + BitVec.ofNat 64 off) = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hlen : off + 6 ≤ atom.bytes.length)
    (hsorted : (sortRelocsByOffset atom.relocs).Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap2 : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset)
    (hclear : ∀ r1 ∈ sortRelocsByOffset atom.relocs, ∀ r2 ∈ sortRelocsByOffset atom.relocs,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 2)
    (hr : ({ offset := off + 2, kind := .gotpcrel, target := .sym sym false, addend := (-4) } : RelocSite) ∈
      sortRelocsByOffset atom.relocs)
    (hOrig : (atom.bytes.drop off).take 2 = [0xff#8, 0x25#8])
    (hdef : pl.isUndefWeakTarget (.sym sym false) = false)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym sym false))
    (hcont : X86.Reaches cfg (pl.symAddr sym) (ctx ∗ X86.regsOwn rb ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗ F) post := by
  let r : RelocSite := { offset := off + 2, kind := .gotpcrel, target := .sym sym false, addend := (-4) }
  rcases atom_got6_slice hreal hsorted hnoTls hgap2 hclear hr rfl (Or.inr rfl)
    (by simpa [r] using hOrig) with ⟨s1, s2, s3, s4, s5, s6, hsub, hchk⟩
  have hcode : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [s1, s2, s3, s4, s5, s6] := by
    have hs := codeAt_atom_subslice hreal (off := off) (len := 6) hlen
    have hsub' : (slice.drop off).take 6 = [s1, s2, s3, s4, s5, s6] := by simpa [r] using hsub
    rw [hsub'] at hs; exact hs
  have hstep := step_got_jmp (cfg := cfg) (pl := pl) (base := pl.atomAddr atom.id) (off := off)
    (r := r) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (rb := rb)
    hext rfl hdef rfl rfl hchk
  have htgt : pl.codeTargetBase r.target = pl.symAddr sym := by
    simp [r, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hdef]
  rw [htgt] at hstep
  have hdupGot : ctx ⊢ (ctx ∗ GotSlotFrozen pl (.sym sym false)) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ hGot)
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [s1, s2, s3, s4, s5, s6] ∗
        GotSlotFrozen pl (.sym sym false) ∗ X86.regsOwn rb) ∗ (ctx ∗ F))
    (by
      refine X86.Entails.trans (X86.sepConj_mono hcode (X86.sepConj_mono_left _ hdupGot)) ?_
      sep_perm) ?_
  refine X86.Reaches.bind_at (nextPc := pl.symAddr sym)
    (Q := (GotSlotFrozen pl (.sym sym false) ∗ X86.regsOwn rb) ∗ (ctx ∗ F))
    (X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) (X86.Reaches.frame (ctx ∗ F) hstep)) ?_
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm :
      ((GotSlotFrozen pl (.sym sym false) ∗ X86.regsOwn rb) ∗ (ctx ∗ F)) ⊢
      ((ctx ∗ X86.regsOwn rb ∗ F) ∗ GotSlotFrozen pl (.sym sym false))) ?_
    exact X86.sepConj_elim_left _ _) hcont

private theorem uninit_split_eq (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    X86.ptsToUninit a (n + m) ⊢ (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add (addr := a) (n := n) (m := m) h)

private theorem uninit_join_eq (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) ⊢ X86.ptsToUninit a (n + m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add (addr := a) (n := n) (m := m) h).symm

private theorem bupd_ptsToU64_5 (a1 a2 a3 a4 a5 v1 v2 v3 v4 v5 : BitVec 64) :
    (X86.ptsToU64 a1 .full v1 ∗ X86.ptsToU64 a2 .full v2 ∗ X86.ptsToU64 a3 .full v3 ∗
      X86.ptsToU64 a4 .full v4 ∗ X86.ptsToU64 a5 .full v5) ⊢
      |==> (X86.ptsToUninit a1 8 ∗ X86.ptsToUninit a2 8 ∗ X86.ptsToUninit a3 8 ∗
        X86.ptsToUninit a4 8 ∗ X86.ptsToUninit a5 8) := by
  have h45 := X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit a4 v4) (ptsToU64_to_uninit a5 v5))
    (X86.bupd_sepConj _ _)
  have h345 := X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit a3 v3) h45) (X86.bupd_sepConj _ _)
  have h2345 := X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit a2 v2) h345) (X86.bupd_sepConj _ _)
  exact X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit a1 v1) h2345) (X86.bupd_sepConj _ _)

private theorem bupd_ptsToU64_3 (a1 a2 a3 v1 v2 v3 : BitVec 64) :
    (X86.ptsToU64 a1 .full v1 ∗ X86.ptsToU64 a2 .full v2 ∗ X86.ptsToU64 a3 .full v3) ⊢
      |==> (X86.ptsToUninit a1 8 ∗ X86.ptsToUninit a2 8 ∗ X86.ptsToUninit a3 8) := by
  have h23 := X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit a2 v2) (ptsToU64_to_uninit a3 v3))
    (X86.bupd_sepConj _ _)
  exact X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit a1 v1) h23) (X86.bupd_sepConj _ _)

private theorem split_stack_56 (rsp : BitVec 64) {cap : Nat} (hcap : 56 ≤ cap) :
    X86.stackBytes rsp cap ⊢
      (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8 ∗
        X86.ptsToUninit (rsp - 40#64) 8 ∗ X86.ptsToUninit (rsp - 56#64) 16 ∗
        X86.stackBytes (rsp - 56#64) (cap - 56)) := by
  have hs := X86.stackBytes_split (rsp := rsp) (cap := cap) (frame := 56) hcap
  have h16 : X86.ptsToUninit (rsp - 56#64) 56 ⊢
      (X86.ptsToUninit (rsp - 56#64) 16 ∗ X86.ptsToUninit (rsp - 40#64) 40) := by
    have ha : rsp - 56#64 + 16#64 = rsp - 40#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp - 56#64) 16 40 (by decide)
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
  have h16b : X86.ptsToUninit (rsp - 16#64) 16 ⊢
      (X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) := by
    have ha : rsp - 16#64 + 8#64 = rsp - 8#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp - 16#64) 8 8 (by decide)
  refine X86.Entails.trans hs ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.Entails.trans h16
    (X86.sepConj_mono_right _ (X86.Entails.trans h40
      (X86.sepConj_mono_right _ (X86.Entails.trans h32
        (X86.sepConj_mono_right _ (X86.Entails.trans h24
          (X86.sepConj_mono_right _ h16b))))))))) ?_
  sep_perm

private theorem join_stack_56 (rsp : BitVec 64) {cap : Nat} (hcap : 56 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (v1 v2 v3 v4 v5 : BitVec 64) :
    (X86.ptsToU64 (rsp - 8#64) .full v1 ∗ X86.ptsToU64 (rsp - 16#64) .full v2 ∗
      X86.ptsToU64 (rsp - 24#64) .full v3 ∗ X86.ptsToU64 (rsp - 32#64) .full v4 ∗
      X86.ptsToU64 (rsp - 40#64) .full v5 ∗ X86.ptsToUninit (rsp - 56#64) 16 ∗
      X86.stackBytes (rsp - 56#64) (cap - 56)) ⊢
      |==> X86.stackBytes rsp cap := by
  have hu : (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
      X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8 ∗
      X86.ptsToUninit (rsp - 40#64) 8 ∗ X86.ptsToUninit (rsp - 56#64) 16) ⊢
      X86.ptsToUninit (rsp - 56#64) 56 := by
    have h16b : (X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) ⊢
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
    have h56 : (X86.ptsToUninit (rsp - 56#64) 16 ∗ X86.ptsToUninit (rsp - 40#64) 40) ⊢
        X86.ptsToUninit (rsp - 56#64) 56 := by
      have ha : rsp - 56#64 + 16#64 = rsp - 40#64 := by bv_omega
      simpa [ha] using uninit_join_eq (rsp - 56#64) 16 40 (by decide)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit (rsp - 56#64) 16 ∗ (X86.ptsToUninit (rsp - 40#64) 8 ∗
        (X86.ptsToUninit (rsp - 32#64) 8 ∗ (X86.ptsToUninit (rsp - 24#64) 8 ∗
          (X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8)))))) ?_
    exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ h16b))))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ h24)))
        (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ h32))
          (X86.Entails.trans (X86.sepConj_mono_right _ h40) h56)))
  have hj := X86.stackBytes_join_entails (rsp := rsp) (cap := cap) (frame := 56) hcap h264
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (rsp - 8#64) .full v1 ∗ X86.ptsToU64 (rsp - 16#64) .full v2 ∗
          X86.ptsToU64 (rsp - 24#64) .full v3 ∗ X86.ptsToU64 (rsp - 32#64) .full v4 ∗
          X86.ptsToU64 (rsp - 40#64) .full v5) ∗
        (X86.ptsToUninit (rsp - 56#64) 16 ∗ X86.stackBytes (rsp - 56#64) (cap - 56)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (bupd_ptsToU64_5 _ _ _ _ _ v1 v2 v3 v4 v5)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.stackBytes (rsp - 56#64) (cap - 56) ∗
      (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8 ∗
        X86.ptsToUninit (rsp - 40#64) 8 ∗ X86.ptsToUninit (rsp - 56#64) 16))) ?_
  exact X86.Entails.trans (X86.sepConj_mono_right _ hu) hj

private theorem split_stack_40 (rsp : BitVec 64) {cap : Nat} (hcap : 40 ≤ cap) :
    X86.stackBytes rsp cap ⊢
      (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 40#64) 16 ∗
        X86.stackBytes (rsp - 40#64) (cap - 40)) := by
  have hs := X86.stackBytes_split (rsp := rsp) (cap := cap) (frame := 40) hcap
  have h16 : X86.ptsToUninit (rsp - 40#64) 40 ⊢
      (X86.ptsToUninit (rsp - 40#64) 16 ∗ X86.ptsToUninit (rsp - 24#64) 24) := by
    have ha : rsp - 40#64 + 16#64 = rsp - 24#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp - 40#64) 16 24 (by decide)
  have h24 : X86.ptsToUninit (rsp - 24#64) 24 ⊢
      (X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 16) := by
    have ha : rsp - 24#64 + 8#64 = rsp - 16#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp - 24#64) 8 16 (by decide)
  have h16b : X86.ptsToUninit (rsp - 16#64) 16 ⊢
      (X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) := by
    have ha : rsp - 16#64 + 8#64 = rsp - 8#64 := by bv_omega
    simpa [ha] using uninit_split_eq (rsp - 16#64) 8 8 (by decide)
  refine X86.Entails.trans hs ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.Entails.trans h16
    (X86.sepConj_mono_right _ (X86.Entails.trans h24 (X86.sepConj_mono_right _ h16b))))) ?_
  sep_perm

private theorem join_stack_40 (rsp : BitVec 64) {cap : Nat} (hcap : 40 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (v1 v2 v3 : BitVec 64) :
    (X86.ptsToU64 (rsp - 8#64) .full v1 ∗ X86.ptsToU64 (rsp - 16#64) .full v2 ∗
      X86.ptsToU64 (rsp - 24#64) .full v3 ∗ X86.ptsToUninit (rsp - 40#64) 16 ∗
      X86.stackBytes (rsp - 40#64) (cap - 40)) ⊢
      |==> X86.stackBytes rsp cap := by
  have hu : (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
      X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 40#64) 16) ⊢
      X86.ptsToUninit (rsp - 40#64) 40 := by
    have h16b : (X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) ⊢
        X86.ptsToUninit (rsp - 16#64) 16 := by
      have ha : rsp - 16#64 + 8#64 = rsp - 8#64 := by bv_omega
      simpa [ha] using uninit_join_eq (rsp - 16#64) 8 8 (by decide)
    have h24 : (X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 16) ⊢
        X86.ptsToUninit (rsp - 24#64) 24 := by
      have ha : rsp - 24#64 + 8#64 = rsp - 16#64 := by bv_omega
      simpa [ha] using uninit_join_eq (rsp - 24#64) 8 16 (by decide)
    have h40 : (X86.ptsToUninit (rsp - 40#64) 16 ∗ X86.ptsToUninit (rsp - 24#64) 24) ⊢
        X86.ptsToUninit (rsp - 40#64) 40 := by
      have ha : rsp - 40#64 + 16#64 = rsp - 24#64 := by bv_omega
      simpa [ha] using uninit_join_eq (rsp - 40#64) 16 24 (by decide)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit (rsp - 40#64) 16 ∗ (X86.ptsToUninit (rsp - 24#64) 8 ∗
        (X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8)))) ?_
    exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ h16b))
      (X86.Entails.trans (X86.sepConj_mono_right _ h24) h40)
  have hj := X86.stackBytes_join_entails (rsp := rsp) (cap := cap) (frame := 40) hcap h264
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (rsp - 8#64) .full v1 ∗ X86.ptsToU64 (rsp - 16#64) .full v2 ∗
          X86.ptsToU64 (rsp - 24#64) .full v3) ∗
        (X86.ptsToUninit (rsp - 40#64) 16 ∗ X86.stackBytes (rsp - 40#64) (cap - 40)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (bupd_ptsToU64_3 _ _ _ v1 v2 v3)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.stackBytes (rsp - 40#64) (cap - 40) ∗
      (X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 40#64) 16))) ?_
  exact X86.Entails.trans (X86.sepConj_mono_right _ hu) hj

/-! ## 1. `__rustc::__rdl_dealloc` -> `free` -/

/-- Verified contract for `__rustc::__rdl_dealloc`: single-instruction GOT tail-jump to `free`. -/
public theorem rdl_dealloc_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {alloc : RustAllocModel} {k : Nat} {ptr : BitVec 64} {cap stackNeed : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr rdlDeallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtomId)
    (hFreeDef : pl.isUndefWeakTarget (.sym "free" false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "free" false))
    (hFree : FnSpecAt cfg (pl.symAddr "free") ctx (cFreeFnSpec alloc k ptr cap stackNeed)) :
    FnSpecAt cfg (pl.symAddr rdlDeallocSym) ctx (rdlDeallocFnSpec alloc k ptr cap stackNeed) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  refine open_atom_ctx hAtom fun slice hreal => ?_
  have hTail := got_tail_jmp (cfg := cfg) (pl := pl)
    (atom := rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom) (slice := slice) (ctx := ctx)
    (F := tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
      (rdlDeallocFnSpec alloc k ptr cap stackNeed).spec.pre (readCallConvArgs sysv6Cc rb))
    (off := 0) (sym := "free") (rb := rb)
    (hext _) hreal (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hFreeDef hGot
    (by
      have hcall := hFree rb retAddr stkCap hAlign hDf hCap
      exact X86.Reaches.conseq
        (by simp only [rdlDeallocFnSpec, cFreeFnSpec, Helpers.readCallConvArgs_sysv6]; sep_perm)
        (fun _ => by simp only [cFreeFnSpec]; exact X86.Entails.refl _)
        hcall)
  rw [BitVec.add_zero] at hTail
  refine X86.Reaches.conseq (by simp only [rdlDeallocFnSpec]; sep_perm)
    (fun _ => by simp only [rdlDeallocFnSpec]; exact X86.Entails.refl _)
    hTail

/-! ## 2. `__rustc::__rdl_alloc` (`align ≤ 16 ∧ align ≤ size`) -> `malloc` -/

/-- Verified fast-path contract for `__rustc::__rdl_alloc(size, align)` when
    `1 ≤ size`, `align ≤ 16`, `align ≤ size`: checks bounds and tail-jumps to `malloc(size)`. -/
public theorem rdl_alloc_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {alloc : RustAllocModel} {k size align stackNeed : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtomId)
    (hMallocDef : pl.isUndefWeakTarget (.sym "malloc" false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "malloc" false))
    (hMalloc : FnSpecAt cfg (pl.symAddr "malloc") ctx (cMallocFnSpec alloc k size stackNeed)) :
    FnSpecAt cfg (pl.symAddr rdlAllocSym) ctx (rdlAllocFnSpec alloc k size align stackNeed) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  simp only [rdlAllocFnSpec, Helpers.readCallConvArgs_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb.readReg64 .rdi = BitVec.ofNat 64 size ∧ rb.readReg64 .rsi = BitVec.ofNat 64 align ∧
          1 ≤ size ∧ align ≤ 16 ∧ align ≤ size ∧ size < 2 ^ 64⌝ ∗
        (ctx ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
          alloc.Heap k))) ?_
  refine X86.Reaches.pure_left fun ⟨hrdi, hrsi, hsz1, hal16, halsz, hsz64⟩ => ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id
  -- 0x00: mov rdx, rdi (48 89 fa)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x00) (len := 3) (sub := [0x48#8, 0x89#8, 0xfa#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [BitVec.add_zero] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0#64)
      (bs := [0x48#8, 0x89#8, 0xfa#8]) (dst := .rdx) (src := .rdi) (rb := rb)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rdx (rb.readReg64 .rdi)
  -- 0x03: cmp rsi, 0x11 (48 83 fe 11)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x03) (len := 4) (sub := [0x48#8, 0x83#8, 0xfe#8, 0x11#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x03 4] using (step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x03#64)
      (bs := [0x48#8, 0x83#8, 0xfe#8, 0x11#8]) (r := .rsi) (imm := 0x11#64) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  -- 0x07: setb al (0f 92 c0)
  let rf1 := (X86.computeSub .Q64 (rb1.readReg64 .rsi) 0x11#64 false rb1.rflags.df).2
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x07) (len := 3) (sub := [0x0f#8, 0x92#8, 0xc0#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x07 3] using (step_setcc_reg8 (cfg := cfg) (pc := base + 0x07#64)
      (bs := [0x0f#8, 0x92#8, 0xc0#8]) (cc := .b) (dst := .al) (rb := rb1.setRFlags rf1)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb2 := (rb1.setRFlags rf1).writeReg8 .al (if X86.evalCond .b rf1 then 1#8 else 0#8)
  have hal1 : rb2.readReg8 .al = 1#8 := by
    have hsi : rb1.readReg64 .rsi = BitVec.ofNat 64 align := by simp [rb1, readReg64_writeReg64_of_ne, hrsi]
    have hcb : X86.evalCond .b rf1 = true := by
      simp only [rf1, hsi]; exact cond_b_of_cmp_lt (bv64_ult_17_of_le16 hal16)
    simp [rb2, hcb, readReg8_writeReg8_al]
  -- 0x0a: cmp rsi, rdi (48 39 fe)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0a) (len := 3) (sub := [0x48#8, 0x39#8, 0xfe#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x0a 3] using (step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x0a#64)
      (bs := [0x48#8, 0x39#8, 0xfe#8]) (r1 := .rsi) (r2 := .rdi) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  -- 0x0d: setbe cl (0f 96 c1)
  let rf2 := (X86.computeSub .Q64 (rb2.readReg64 .rsi) (rb2.readReg64 .rdi) false rb2.rflags.df).2
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0d) (len := 3) (sub := [0x0f#8, 0x96#8, 0xc1#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x0d 3] using (step_setcc_reg8 (cfg := cfg) (pc := base + 0x0d#64)
      (bs := [0x0f#8, 0x96#8, 0xc1#8]) (cc := .be) (dst := .cl) (rb := rb2.setRFlags rf2)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb3 := (rb2.setRFlags rf2).writeReg8 .cl (if X86.evalCond .be rf2 then 1#8 else 0#8)
  have hcl1 : rb3.readReg8 .cl = 1#8 := by
    have hsi : rb2.readReg64 .rsi = BitVec.ofNat 64 align := by
      simp [rb2, rb1, hrsi, readReg64_writeReg8_al, readReg64_setRFlags, readReg64_writeReg64_of_ne]
    have hdi : rb2.readReg64 .rdi = BitVec.ofNat 64 size := by
      simp [rb2, rb1, hrdi, readReg64_writeReg8_al, readReg64_setRFlags, readReg64_writeReg64_of_ne]
    have hcbe : X86.evalCond .be rf2 = true := by
      simp only [rf2, hsi, hdi]; exact cond_be_of_cmp_le (bv64_le_of_nat_le halsz hsz64)
    simp [rb3, hcbe, readReg8_writeReg8_cl]
  have hal1' : rb3.readReg8 .al = 1#8 := by
    have : rb3.readReg8 .al = rb2.readReg8 .al := by
      simp [rb3, readReg8_writeReg8_al_cl, readReg8_setRFlags]
    rw [this, hal1]
  -- 0x10: test al, cl (84 c8)
  refine step_bind_exists_pure
    (codeAt_atom_noReloc_eq hreal (off := 0x10) (len := 2) (sub := [0x84#8, 0xc8#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x10 2] using (step_test_reg8_reg8 (cfg := cfg) (pc := base + 0x10#64)
      (bs := [0x84#8, 0xc8#8]) (r1 := .al) (r2 := .cl) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) fun rb4 h4 => ?_
  -- 0x12: je +9 (74 09) -> not taken -> 0x14
  have hneTaken : X86.evalCond .e rb4.rflags = false := by
    rw [agreeExcept_evalCond_af h4 .e]
    simp only [X86Regs.setRFlags, hal1', hcl1]
    exact cond_e_test_one_one_false
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x12) (len := 2) (sub := [0x74#8, 0x09#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x12#64) (cc := .e) (disp := 0x09#64)
        (bs := [0x74#8, 0x09#8]) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      simp only [hneTaken, Bool.false_eq_true, ↓reduceIte,
        show ([0x74#8, 0x09#8] : List (BitVec 8)).length = 2 from rfl, bv64_add_ofNat base 0x12 2] at h
      exact h) (by sep_perm) ?_
  -- 0x14: mov rdi, rdx (48 89 d7)
  refine step_bind (codeAt_atom_pre_got_eq hreal (off := 0x14) (len := 3) (sub := [0x48#8, 0x89#8, 0xd7#8])
      (r := { offset := 0x19, kind := .gotpcrel, target := .sym "malloc" false, addend := (-4) })
      (a2 := 0x25#8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr rfl)
      (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x14 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x14#64)
      (bs := [0x48#8, 0x89#8, 0xd7#8]) (dst := .rdi) (src := .rdx) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rdi (rb4.readReg64 .rdx)
  -- 0x17: jmp *malloc@GOTPCREL(%rip)
  refine X86.Reaches.mono_pre (P' := X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb5 ∗
    (tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) stkCap ∗ alloc.Heap k)) (by sep_perm) ?_
  refine got_tail_jmp (cfg := cfg) (pl := pl)
    (atom := rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom) (slice := slice) (ctx := ctx)
    (off := 0x17) (sym := "malloc") (rb := rb5)
    (hext _) hreal (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) hMallocDef hGot ?_
  have h4g : ∀ r : Reg64, rb4.readReg64 r = rb3.readReg64 r := fun r => agreeExcept_readReg64 h4 r (by simp)
  have h4df : rb4.rflags.df = rb.rflags.df := by
    rw [agreeExcept_df h4]; simp [rb3, rf2, rb2, rf1, rb1, X86.computeSub, X86.computeLogicFlags, rflags_writeReg8, rflags_writeReg64, rflags_setRFlags]
  have hPres05 : rb5.readReg64 .rsp = rb.readReg64 .rsp ∧
      rb5.readReg64 .rbx = rb.readReg64 .rbx ∧ rb5.readReg64 .rbp = rb.readReg64 .rbp ∧
      rb5.readReg64 .r12 = rb.readReg64 .r12 ∧ rb5.readReg64 .r13 = rb.readReg64 .r13 ∧
      rb5.readReg64 .r14 = rb.readReg64 .r14 ∧ rb5.readReg64 .r15 = rb.readReg64 .r15 ∧
      rb5.rflags.df = rb.rflags.df := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [rb5, h4g, rb3, rb2, rb1, h4df, readReg64_writeReg8_al, readReg64_writeReg8_cl, rflags_writeReg64, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hdi5 : rb5.readReg64 .rdi = BitVec.ofNat 64 size := by
    simp [rb5, h4g .rdx, rb3, rb2, rb1, hrdi, readReg64_writeReg8_al, readReg64_writeReg8_cl, readReg64_setRFlags, readReg64_writeReg64_self]
  have hcall := hMalloc rb5 retAddr stkCap (by rw [hPres05.1]; exact hAlign)
    (by rw [hPres05.2.2.2.2.2.2.2]; exact hDf) hCap
  dsimp only [cMallocFnSpec] at hcall
  simp only [Helpers.readCallConvArgs_sysv6, hPres05.1, hdi5] at hcall
  refine X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (ctx ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb5 ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
              alloc.Heap k)) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left ⟨trivial, hsz1⟩ (X86.Entails.refl _))))))))
    (fun _ => by
      refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
      refine X86.pure_sepConj_elim_left fun hPres5 => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      exact X86.pure_sepConj_intro_left (sysvPreserved_trans_regs hPres05 hPres5) (X86.Entails.refl _))
    hcall

/-! ## 3. `__rustc::__rdl_realloc` (`align ≤ 16 ∧ align ≤ new_size`) -> `realloc` -/

/-- Verified fast-path contract for `__rustc::__rdl_realloc(ptr, old_size, align, new_size)` when
    `1 ≤ new_size`, `align ≤ 16`, `align ≤ new_size`: restores frame and tail-jumps to `realloc`. -/
public theorem rdl_realloc_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {alloc : RustAllocModel} {k : Nat} {ptr : BitVec 64}
    {bs : List (BitVec 8)} {oldCap newSize align stackNeed : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtomId)
    (hReallocDef : pl.isUndefWeakTarget (.sym "realloc" false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "realloc" false))
    (hRealloc : FnSpecAt cfg (pl.symAddr "realloc") ctx
      (cReallocFnSpec alloc k ptr bs oldCap newSize stackNeed)) :
    FnSpecAt cfg (pl.symAddr rdlReallocSym) ctx
      (rdlReallocFnSpec alloc k ptr bs oldCap newSize align stackNeed) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  simp only [rdlReallocFnSpec, Helpers.readCallConvArgs_sysv6] at hCap ⊢
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb.readReg64 .rdi = ptr ∧ ptr ≠ 0#64 ∧
          rb.readReg64 .rdx = BitVec.ofNat 64 align ∧ rb.readReg64 .rcx = BitVec.ofNat 64 newSize ∧
          bs.length ≤ oldCap ∧ bs.length ≤ newSize ∧
          1 ≤ newSize ∧ align ≤ 16 ∧ align ≤ newSize ∧ newSize < 2 ^ 64⌝ ∗
        (X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
          ctx ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          alloc.Heap k ∗ alloc.Block ptr oldCap ∗ X86.ptsTo ptr .full bs ∗
          X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldCap - bs.length)))) ?_
  refine X86.Reaches.pure_left fun ⟨hrdi, hptrNe, hrdx, hrcx, hbsOld, hbsNew, hnsz1, hal16, halnsz, hnsz64⟩ => ?_
  refine reaches_stackBytes_bounds fun _ h264 => ?_
  refine X86.Reaches.mono_pre (P' := ctx ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
    tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
    X86.retSlot (rb.readReg64 .rsp) retAddr ∗
    alloc.Heap k ∗ alloc.Block ptr oldCap ∗ X86.ptsTo ptr .full bs ∗
    X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldCap - bs.length)) (by sep_perm) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id
  let rsp0 := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
      (split_stack_56 rsp0 (by omega))))) ?_
  -- Prologue: push rbp; mov rbp, rsp; push r15; push r14; push r12; push rbx; sub rsp, 0x10
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x00) (len := 1) (sub := [0x55#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [BitVec.add_zero] using (step_push_reg64 (cfg := cfg) (pc := base + 0#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp0 - 8#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x01) (len := 3) (sub := [0x48#8, 0x89#8, 0xe5#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x01 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x01#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x04) (len := 2) (sub := [0x41#8, 0x57#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x04#64) (bs := [0x41#8, 0x57#8])
        (src := .r15) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      have ha : rb2.readReg64 .rsp - 8#64 = rsp0 - 16#64 := by simp [rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0x04 2, ha] using h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp (rsp0 - 16#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x06) (len := 2) (sub := [0x41#8, 0x56#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x06#64) (bs := [0x41#8, 0x56#8])
        (src := .r14) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      have ha : rb3.readReg64 .rsp - 8#64 = rsp0 - 24#64 := by simp [rb3, readReg64_writeReg64_self]; bv_omega
      simpa [bv64_add_ofNat base 0x06 2, ha] using h) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp (rsp0 - 24#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x08) (len := 2) (sub := [0x41#8, 0x54#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x08#64) (bs := [0x41#8, 0x54#8])
        (src := .r12) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      have ha : rb4.readReg64 .rsp - 8#64 = rsp0 - 32#64 := by simp [rb4, readReg64_writeReg64_self]; bv_omega
      simpa [bv64_add_ofNat base 0x08 2, ha] using h) (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rsp (rsp0 - 32#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0a) (len := 1) (sub := [0x53#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x0a#64) (bs := [0x53#8])
        (src := .rbx) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      have ha : rb5.readReg64 .rsp - 8#64 = rsp0 - 40#64 := by simp [rb5, readReg64_writeReg64_self]; bv_omega
      simpa [bv64_add_ofNat base 0x0a 1, ha] using h) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rsp (rsp0 - 40#64)
  -- 0x0b: sub rsp, 0x10; 0x0f: mov rbx, rcx
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0b) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x0b 4] using (step_sub_reg64_imm (cfg := cfg) (pc := base + 0x0b#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (r := .rsp) (imm := 0x10#64) (rb := rb6)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb7 := (rb6.writeReg64 .rsp (rb6.readReg64 .rsp - 0x10#64)).setRFlags
    (X86.computeSub .Q64 (rb6.readReg64 .rsp) 0x10#64 false rb6.rflags.df).2
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0f) (len := 3) (sub := [0x48#8, 0x89#8, 0xcb#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x0f 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x0f#64)
      (bs := [0x48#8, 0x89#8, 0xcb#8]) (dst := .rbx) (src := .rcx) (rb := rb7)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rbx (rb7.readReg64 .rcx)
  -- 0x12..0x21: fast-path check (align ≤ 16 ∧ align ≤ newSize)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x12) (len := 4) (sub := [0x48#8, 0x83#8, 0xfa#8, 0x11#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x12 4] using (step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x12#64)
      (bs := [0x48#8, 0x83#8, 0xfa#8, 0x11#8]) (r := .rdx) (imm := 0x11#64) (rb := rb8)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rf8 := (X86.computeSub .Q64 (rb8.readReg64 .rdx) 0x11#64 false rb8.rflags.df).2
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x16) (len := 3) (sub := [0x0f#8, 0x92#8, 0xc0#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x16 3] using (step_setcc_reg8 (cfg := cfg) (pc := base + 0x16#64)
      (bs := [0x0f#8, 0x92#8, 0xc0#8]) (cc := .b) (dst := .al) (rb := rb8.setRFlags rf8)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb9 := (rb8.setRFlags rf8).writeReg8 .al (if X86.evalCond .b rf8 then 1#8 else 0#8)
  have hal1 : rb9.readReg8 .al = 1#8 := by
    have hdx : rb8.readReg64 .rdx = BitVec.ofNat 64 align := by
      simp [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrdx]
    have hcb : X86.evalCond .b rf8 = true := by
      simp only [rf8, hdx]; exact cond_b_of_cmp_lt (bv64_ult_17_of_le16 hal16)
    simp [rb9, hcb, readReg8_writeReg8_al]
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x19) (len := 3) (sub := [0x48#8, 0x39#8, 0xca#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x19 3] using (step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x19#64)
      (bs := [0x48#8, 0x39#8, 0xca#8]) (r1 := .rdx) (r2 := .rcx) (rb := rb9)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rf9 := (X86.computeSub .Q64 (rb9.readReg64 .rdx) (rb9.readReg64 .rcx) false rb9.rflags.df).2
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x1c) (len := 3) (sub := [0x0f#8, 0x96#8, 0xc1#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x1c 3] using (step_setcc_reg8 (cfg := cfg) (pc := base + 0x1c#64)
      (bs := [0x0f#8, 0x96#8, 0xc1#8]) (cc := .be) (dst := .cl) (rb := rb9.setRFlags rf9)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb10 := (rb9.setRFlags rf9).writeReg8 .cl (if X86.evalCond .be rf9 then 1#8 else 0#8)
  have hcl1 : rb10.readReg8 .cl = 1#8 := by
    have hdx : rb9.readReg64 .rdx = BitVec.ofNat 64 align := by
      simp [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrdx, readReg64_writeReg8_al, rflags_writeReg64, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
    have hcx : rb9.readReg64 .rcx = BitVec.ofNat 64 newSize := by
      simp [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrcx, readReg64_writeReg8_al, rflags_writeReg64, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
    have hcbe : X86.evalCond .be rf9 = true := by
      simp only [rf9, hdx, hcx]; exact cond_be_of_cmp_le (bv64_le_of_nat_le halnsz hnsz64)
    simp [rb10, hcbe, readReg8_writeReg8_cl]
  have hal1' : rb10.readReg8 .al = 1#8 := by
    have : rb10.readReg8 .al = rb9.readReg8 .al := by
      simp [rb10, readReg8_writeReg8_al_cl, readReg8_setRFlags]
    rw [this, hal1]
  refine step_bind_exists_pure
    (codeAt_atom_noReloc_eq hreal (off := 0x1f) (len := 2) (sub := [0x84#8, 0xc8#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x1f 2] using (step_test_reg8_reg8 (cfg := cfg) (pc := base + 0x1f#64)
      (bs := [0x84#8, 0xc8#8]) (r1 := .al) (r2 := .cl) (rb := rb10)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) fun rb11 h11 => ?_
  have hneTaken : X86.evalCond .e rb11.rflags = false := by
    rw [agreeExcept_evalCond_af h11 .e]; simp only [X86Regs.setRFlags, hal1', hcl1]
    exact cond_e_test_one_one_false
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x21) (len := 2) (sub := [0x74#8, 0x15#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x21#64) (cc := .e) (disp := 0x15#64)
        (bs := [0x74#8, 0x15#8]) (rb := rb11) (hext _) (by decide) (by decide) (by decide)
      simp only [hneTaken, Bool.false_eq_true, ↓reduceIte,
        show ([0x74#8, 0x15#8] : List (BitVec 8)).length = 2 from rfl, bv64_add_ofNat base 0x21 2] at h
      exact h) (by sep_perm) ?_
  -- 0x23..0x31: mov rsi, rbx; add rsp, 0x10; pop rbx, r12, r14, r15, rbp
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x23) (len := 3) (sub := [0x48#8, 0x89#8, 0xde#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x23 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x23#64)
      (bs := [0x48#8, 0x89#8, 0xde#8]) (dst := .rsi) (src := .rbx) (rb := rb11)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb12 := rb11.writeReg64 .rsi (rb11.readReg64 .rbx)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x26) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x26 4] using (step_add_reg64_imm (cfg := cfg) (pc := base + 0x26#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (r := .rsp) (imm := 0x10#64) (rb := rb12)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb13 := (rb12.writeReg64 .rsp (rb12.readReg64 .rsp + 0x10#64)).setRFlags
    (X86.computeAdd .Q64 (rb12.readReg64 .rsp) 0x10#64 false rb12.rflags.df).2
  have h11g : ∀ r : Reg64, rb11.readReg64 r = rb10.readReg64 r := fun r => agreeExcept_readReg64 h11 r (by simp)
  have hrsp13 : rb13.readReg64 .rsp = rsp0 - 40#64 := by
    simp [rb13, rb12, h11g .rsp, rb10, rb9, rb8, rb7, rb6, readReg64_writeReg8_al, readReg64_writeReg8_cl,
      readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
    bv_omega
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x2a) (len := 1) (sub := [0x5b#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x2a#64) (bs := [0x5b#8]) (dst := .rbx)
        (rb := rb13) (q := .full) (v := rb5.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat base 0x2a 1, hrsp13] using h) (by sep_perm) ?_
  let rb14 := (rb13.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .rbx (rb5.readReg64 .rbx)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x2b) (len := 2) (sub := [0x41#8, 0x5c#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x2b#64) (bs := [0x41#8, 0x5c#8]) (dst := .r12)
        (rb := rb14) (q := .full) (v := rb4.readReg64 .r12) (hext _) (by decide) (by decide) (by decide)
      have ha : rb14.readReg64 .rsp = rsp0 - 32#64 := by simp [rb14, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0x2b 2, ha] using h) (by sep_perm) ?_
  let rb15 := (rb14.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r12 (rb4.readReg64 .r12)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x2d) (len := 2) (sub := [0x41#8, 0x5e#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x2d#64) (bs := [0x41#8, 0x5e#8]) (dst := .r14)
        (rb := rb15) (q := .full) (v := rb3.readReg64 .r14) (hext _) (by decide) (by decide) (by decide)
      have ha : rb15.readReg64 .rsp = rsp0 - 24#64 := by simp [rb15, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0x2d 2, ha] using h) (by sep_perm) ?_
  let rb16 := (rb15.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb3.readReg64 .r14)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x2f) (len := 2) (sub := [0x41#8, 0x5f#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x2f#64) (bs := [0x41#8, 0x5f#8]) (dst := .r15)
        (rb := rb16) (q := .full) (v := rb2.readReg64 .r15) (hext _) (by decide) (by decide) (by decide)
      have ha : rb16.readReg64 .rsp = rsp0 - 16#64 := by simp [rb16, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0x2f 2, ha] using h) (by sep_perm) ?_
  let rb17 := (rb16.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb2.readReg64 .r15)
  refine step_bind (codeAt_atom_pre_got_eq hreal (off := 0x31) (len := 1) (sub := [0x5d#8])
      (r := { offset := 0x34, kind := .gotpcrel, target := .sym "realloc" false, addend := (-4) })
      (a2 := 0x25#8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr rfl)
      (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x31#64) (bs := [0x5d#8]) (dst := .rbp)
        (rb := rb17) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
      have ha : rb17.readReg64 .rsp = rsp0 - 8#64 := by simp [rb17, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0x31 1, ha] using h) (by sep_perm) ?_
  let rb18 := (rb17.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  -- Rejoin 56-byte stack frame and tail-jump to realloc
  refine X86.Reaches.bupd_left (Q := X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb18 ∗
      (X86.stackBytes rsp0 stkCap ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗
        X86.retSlot rsp0 retAddr ∗ alloc.Heap k ∗ alloc.Block ptr oldCap ∗
        X86.ptsTo ptr .full bs ∗ X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldCap - bs.length)))
    (by
      have hj := join_stack_56 rsp0 (cap := stkCap) (by omega) h264 (rb.readReg64 .rbp) (rb2.readReg64 .r15)
        (rb3.readReg64 .r14) (rb4.readReg64 .r12) (rb5.readReg64 .rbx)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
              X86.ptsToU64 (rsp0 - 16#64) .full (rb2.readReg64 .r15) ∗
              X86.ptsToU64 (rsp0 - 24#64) .full (rb3.readReg64 .r14) ∗
              X86.ptsToU64 (rsp0 - 32#64) .full (rb4.readReg64 .r12) ∗
              X86.ptsToU64 (rsp0 - 40#64) .full (rb5.readReg64 .rbx) ∗
              X86.ptsToUninit (rsp0 - 56#64) 16 ∗ X86.stackBytes (rsp0 - 56#64) (stkCap - 56)) ∗
            (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb18 ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗
              X86.retSlot rsp0 retAddr ∗ alloc.Heap k ∗ alloc.Block ptr oldCap ∗
              X86.ptsTo ptr .full bs ∗ X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldCap - bs.length)))) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ hj)
        (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm)))) ?_
  refine got_tail_jmp (cfg := cfg) (pl := pl)
    (atom := rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom) (slice := slice) (ctx := ctx)
    (off := 0x32) (sym := "realloc") (rb := rb18)
    (hext _) hreal (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) hReallocDef hGot ?_
  have h11df : rb11.rflags.df = rb.rflags.df := by
    rw [agreeExcept_df h11]
    simp [rb10, rf9, rb9, rf8, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, X86.computeSub, X86.computeLogicFlags, rflags_writeReg8, rflags_writeReg64, rflags_setRFlags]
  have hPres0 : rb18.readReg64 .rsp = rsp0 ∧
      rb18.readReg64 .rbx = rb.readReg64 .rbx ∧ rb18.readReg64 .rbp = rb.readReg64 .rbp ∧
      rb18.readReg64 .r12 = rb.readReg64 .r12 ∧ rb18.readReg64 .r13 = rb.readReg64 .r13 ∧
      rb18.readReg64 .r14 = rb.readReg64 .r14 ∧ rb18.readReg64 .r15 = rb.readReg64 .r15 ∧
      rb18.rflags.df = rb.rflags.df := by
    refine ⟨by simp [rb18, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega,
      by simp [rb18, rb17, rb16, rb15, rb14, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
      by simp [rb18, readReg64_writeReg64_self],
      by simp [rb18, rb17, rb16, rb15, rb4, rb3, rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
      by simp [rb18, rb17, rb16, rb15, rb14, rb13, rb12, h11g, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg8_al, readReg64_writeReg8_cl, readReg64_setRFlags, readReg64_writeReg64_of_ne],
      by simp [rb18, rb17, rb16, rb3, rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
      by simp [rb18, rb17, rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
      by simp [rb18, rb17, rb16, rb15, rb14, rb13, rb12, h11df, X86.computeAdd, rflags_writeReg64, rflags_setRFlags]⟩
  have hdi18 : rb18.readReg64 .rdi = ptr := by
    simp [rb18, rb17, rb16, rb15, rb14, rb13, rb12, h11g, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrdi, readReg64_writeReg8_al, readReg64_writeReg8_cl, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  have hsi18 : rb18.readReg64 .rsi = BitVec.ofNat 64 newSize := by
    simp [rb18, rb17, rb16, rb15, rb14, rb13, rb12, h11g, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrcx, readReg64_writeReg8_al, readReg64_writeReg8_cl, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hcall := hRealloc rb18 retAddr stkCap (by rw [hPres0.1]; exact hAlign)
    (by rw [hPres0.2.2.2.2.2.2.2]; exact hDf) (by dsimp only [cReallocFnSpec]; omega)
  dsimp only [cReallocFnSpec] at hcall
  simp only [Helpers.readCallConvArgs_sysv6, hPres0.1, hdi18, hsi18] at hcall
  refine X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (ctx ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb18 ∗
              X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗
              (alloc.Heap k ∗ alloc.Block ptr oldCap ∗ X86.ptsTo ptr .full bs ∗
                X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldCap - bs.length)))) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left ⟨trivial, hptrNe, trivial, hbsOld, hbsNew, hnsz1⟩ (X86.Entails.refl _))))))))
    (fun _ => by
      refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
      refine X86.pure_sepConj_elim_left fun hPres18 => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      exact X86.pure_sepConj_intro_left (sysvPreserved_trans_regs hPres0 hPres18) (X86.Entails.refl _))
    hcall

/-! ## 4. `__rustc::__rdl_alloc_zeroed` (`align ≤ 16 ∧ align ≤ size`) -> `calloc(size, 1)` -/

/-- Verified fast-path contract for `__rustc::__rdl_alloc_zeroed(size, align)` when
    `1 ≤ size`, `align ≤ 16`, `align ≤ size`: restores frame and tail-jumps to `calloc(size, 1)`. -/
public theorem rdl_alloc_zeroed_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {alloc : RustAllocModel} {k size align stackNeed : Nat}
    (hPure : cfg.prog = X86.Program.pureMem)
    (hAddr : pl.symAddr rdlAllocZeroedSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtomId)
    (hCallocDef : pl.isUndefWeakTarget (.sym "calloc" false) = false)
    (hAtom : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "calloc" false))
    (hCalloc : FnSpecAt cfg (pl.symAddr "calloc") ctx (cCallocFnSpec alloc k size stackNeed)) :
    FnSpecAt cfg (pl.symAddr rdlAllocZeroedSym) ctx
      (rdlAllocZeroedFnSpec alloc k size align stackNeed) := by
  intro rb retAddr stkCap hAlign hDf hCap
  rw [hAddr]
  change X86.Reaches cfg (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id) _ _
  have hext : ∀ a, cfg.prog.externAt? a = none := fun _ => by rw [hPure]; rfl
  simp only [rdlAllocZeroedFnSpec, Helpers.readCallConvArgs_sysv6] at hCap ⊢
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb.readReg64 .rdi = BitVec.ofNat 64 size ∧ rb.readReg64 .rsi = BitVec.ofNat 64 align ∧
          1 ≤ size ∧ align ≤ 16 ∧ align ≤ size ∧ size < 2 ^ 64⌝ ∗
        (X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
          ctx ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ alloc.Heap k))) ?_
  refine X86.Reaches.pure_left fun ⟨hrdi, hrsi, hsz1, hal16, halsz, hsz64⟩ => ?_
  refine reaches_stackBytes_bounds fun _ h264 => ?_
  refine X86.Reaches.mono_pre (P' := ctx ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
    tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
    X86.retSlot (rb.readReg64 .rsp) retAddr ∗ alloc.Heap k) (by sep_perm) ?_
  refine open_atom_ctx hAtom fun slice hreal => ?_
  let base := pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id
  let rsp0 := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
      (split_stack_40 rsp0 (by omega))))) ?_
  -- Prologue: push rbp; mov rbp, rsp; push r14; push rbx; sub rsp, 0x10
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x00) (len := 1) (sub := [0x55#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [BitVec.add_zero] using (step_push_reg64 (cfg := cfg) (pc := base + 0#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp0 - 8#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x01) (len := 3) (sub := [0x48#8, 0x89#8, 0xe5#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x01 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x01#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x04) (len := 2) (sub := [0x41#8, 0x56#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x04#64) (bs := [0x41#8, 0x56#8])
        (src := .r14) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      have ha : rb2.readReg64 .rsp - 8#64 = rsp0 - 16#64 := by simp [rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0x04 2, ha] using h) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp (rsp0 - 16#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x06) (len := 1) (sub := [0x53#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 0x06#64) (bs := [0x53#8])
        (src := .rbx) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      have ha : rb3.readReg64 .rsp - 8#64 = rsp0 - 24#64 := by simp [rb3, readReg64_writeReg64_self]; bv_omega
      simpa [bv64_add_ofNat base 0x06 1, ha] using h) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp (rsp0 - 24#64)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x07) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x07 4] using (step_sub_reg64_imm (cfg := cfg) (pc := base + 0x07#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (r := .rsp) (imm := 0x10#64) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb5 := (rb4.writeReg64 .rsp (rb4.readReg64 .rsp - 0x10#64)).setRFlags
    (X86.computeSub .Q64 (rb4.readReg64 .rsp) 0x10#64 false rb4.rflags.df).2
  -- 0x0b..0x1d: fast-path check (align ≤ 16 ∧ align ≤ size)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0b) (len := 3) (sub := [0x48#8, 0x89#8, 0xfb#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x0b 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x0b#64)
      (bs := [0x48#8, 0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi) (rb := rb5)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rbx (rb5.readReg64 .rdi)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x0e) (len := 4) (sub := [0x48#8, 0x83#8, 0xfe#8, 0x11#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x0e 4] using (step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x0e#64)
      (bs := [0x48#8, 0x83#8, 0xfe#8, 0x11#8]) (r := .rsi) (imm := 0x11#64) (rb := rb6)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rf6 := (X86.computeSub .Q64 (rb6.readReg64 .rsi) 0x11#64 false rb6.rflags.df).2
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x12) (len := 3) (sub := [0x0f#8, 0x92#8, 0xc0#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x12 3] using (step_setcc_reg8 (cfg := cfg) (pc := base + 0x12#64)
      (bs := [0x0f#8, 0x92#8, 0xc0#8]) (cc := .b) (dst := .al) (rb := rb6.setRFlags rf6)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb7 := (rb6.setRFlags rf6).writeReg8 .al (if X86.evalCond .b rf6 then 1#8 else 0#8)
  have hal1 : rb7.readReg8 .al = 1#8 := by
    have hsi : rb6.readReg64 .rsi = BitVec.ofNat 64 align := by simp [rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrsi]
    have hcb : X86.evalCond .b rf6 = true := by
      simp only [rf6, hsi]; exact cond_b_of_cmp_lt (bv64_ult_17_of_le16 hal16)
    simp [rb7, hcb, readReg8_writeReg8_al]
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x15) (len := 3) (sub := [0x48#8, 0x39#8, 0xfe#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x15 3] using (step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x15#64)
      (bs := [0x48#8, 0x39#8, 0xfe#8]) (r1 := .rsi) (r2 := .rdi) (rb := rb7)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rf7 := (X86.computeSub .Q64 (rb7.readReg64 .rsi) (rb7.readReg64 .rdi) false rb7.rflags.df).2
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x18) (len := 3) (sub := [0x0f#8, 0x96#8, 0xc1#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x18 3] using (step_setcc_reg8 (cfg := cfg) (pc := base + 0x18#64)
      (bs := [0x0f#8, 0x96#8, 0xc1#8]) (cc := .be) (dst := .cl) (rb := rb7.setRFlags rf7)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb8 := (rb7.setRFlags rf7).writeReg8 .cl (if X86.evalCond .be rf7 then 1#8 else 0#8)
  have hcl1 : rb8.readReg8 .cl = 1#8 := by
    have hsi : rb7.readReg64 .rsi = BitVec.ofNat 64 align := by
      simp [rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrsi, readReg64_writeReg8_al, rflags_writeReg64, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
    have hdi : rb7.readReg64 .rdi = BitVec.ofNat 64 size := by
      simp [rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrdi, readReg64_writeReg8_al, rflags_writeReg64, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
    have hcbe : X86.evalCond .be rf7 = true := by
      simp only [rf7, hsi, hdi]; exact cond_be_of_cmp_le (bv64_le_of_nat_le halsz hsz64)
    simp [rb8, hcbe, readReg8_writeReg8_cl]
  have hal1' : rb8.readReg8 .al = 1#8 := by
    have : rb8.readReg8 .al = rb7.readReg8 .al := by
      simp [rb8, readReg8_writeReg8_al_cl, readReg8_setRFlags]
    rw [this, hal1]
  refine step_bind_exists_pure
    (codeAt_atom_noReloc_eq hreal (off := 0x1b) (len := 2) (sub := [0x84#8, 0xc8#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x1b 2] using (step_test_reg8_reg8 (cfg := cfg) (pc := base + 0x1b#64)
      (bs := [0x84#8, 0xc8#8]) (r1 := .al) (r2 := .cl) (rb := rb8)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) fun rb9 h9 => ?_
  have hneTaken : X86.evalCond .e rb9.rflags = false := by
    rw [agreeExcept_evalCond_af h9 .e]; simp only [X86Regs.setRFlags, hal1', hcl1]
    exact cond_e_test_one_one_false
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x1d) (len := 2) (sub := [0x74#8, 0x16#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x1d#64) (cc := .e) (disp := 0x16#64)
        (bs := [0x74#8, 0x16#8]) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
      simp only [hneTaken, Bool.false_eq_true, ↓reduceIte,
        show ([0x74#8, 0x16#8] : List (BitVec 8)).length = 2 from rfl, bv64_add_ofNat base 0x1d 2] at h
      exact h) (by sep_perm) ?_
  -- 0x1f..0x2e: mov esi, 1; mov rdi, rbx; add rsp, 0x10; pop rbx, r14, rbp
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x1f) (len := 5) (sub := [0xbe#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x1f 5] using (step_mov_reg32_imm (cfg := cfg) (pc := base + 0x1f#64)
      (bs := [0xbe#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rsi) (imm := 1#64) (rb := rb9)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb10 := rb9.writeReg64 .rsi 1#64
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x24) (len := 3) (sub := [0x48#8, 0x89#8, 0xdf#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x24 3] using (step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x24#64)
      (bs := [0x48#8, 0x89#8, 0xdf#8]) (dst := .rdi) (src := .rbx) (rb := rb10)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb11 := rb10.writeReg64 .rdi (rb10.readReg64 .rbx)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x27) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat base 0x27 4] using (step_add_reg64_imm (cfg := cfg) (pc := base + 0x27#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8]) (r := .rsp) (imm := 0x10#64) (rb := rb11)
      (hext _) (by decide) (by decide) (by decide))) (by sep_perm) ?_
  let rb12 := (rb11.writeReg64 .rsp (rb11.readReg64 .rsp + 0x10#64)).setRFlags
    (X86.computeAdd .Q64 (rb11.readReg64 .rsp) 0x10#64 false rb11.rflags.df).2
  have h9g : ∀ r : Reg64, rb9.readReg64 r = rb8.readReg64 r := fun r => agreeExcept_readReg64 h9 r (by simp)
  have hrsp12 : rb12.readReg64 .rsp = rsp0 - 24#64 := by
    simp [rb12, rb11, rb10, h9g .rsp, rb8, rb7, rb6, rb5, rb4, readReg64_writeReg8_al, readReg64_writeReg8_cl,
      readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
    bv_omega
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x2b) (len := 1) (sub := [0x5b#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x2b#64) (bs := [0x5b#8]) (dst := .rbx)
        (rb := rb12) (q := .full) (v := rb3.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat base 0x2b 1, hrsp12] using h) (by sep_perm) ?_
  let rb13 := (rb12.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .rbx (rb3.readReg64 .rbx)
  refine step_bind (codeAt_atom_noReloc_eq hreal (off := 0x2c) (len := 2) (sub := [0x41#8, 0x5e#8]) (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x2c#64) (bs := [0x41#8, 0x5e#8]) (dst := .r14)
        (rb := rb13) (q := .full) (v := rb2.readReg64 .r14) (hext _) (by decide) (by decide) (by decide)
      have ha : rb13.readReg64 .rsp = rsp0 - 16#64 := by simp [rb13, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0x2c 2, ha] using h) (by sep_perm) ?_
  let rb14 := (rb13.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r14 (rb2.readReg64 .r14)
  refine step_bind (codeAt_atom_pre_got_eq hreal (off := 0x2e) (len := 1) (sub := [0x5d#8])
      (r := { offset := 0x31, kind := .gotpcrel, target := .sym "calloc" false, addend := (-4) })
      (a2 := 0x25#8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr rfl)
      (by decide +kernel) (by decide +kernel))
    (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x2e#64) (bs := [0x5d#8]) (dst := .rbp)
        (rb := rb14) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
      have ha : rb14.readReg64 .rsp = rsp0 - 8#64 := by simp [rb14, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega
      simpa [bv64_add_ofNat base 0x2e 1, ha] using h) (by sep_perm) ?_
  let rb15 := (rb14.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  -- Rejoin 40-byte stack frame and tail-jump to calloc(size, 1)
  refine X86.Reaches.bupd_left (Q := X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb15 ∗
      (X86.stackBytes rsp0 stkCap ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗
        X86.retSlot rsp0 retAddr ∗ alloc.Heap k))
    (by
      have hj := join_stack_40 rsp0 (cap := stkCap) (by omega) h264 (rb.readReg64 .rbp) (rb2.readReg64 .r14) (rb3.readReg64 .rbx)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
              X86.ptsToU64 (rsp0 - 16#64) .full (rb2.readReg64 .r14) ∗
              X86.ptsToU64 (rsp0 - 24#64) .full (rb3.readReg64 .rbx) ∗
              X86.ptsToUninit (rsp0 - 40#64) 16 ∗ X86.stackBytes (rsp0 - 40#64) (stkCap - 40)) ∗
            (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb15 ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗
              X86.retSlot rsp0 retAddr ∗ alloc.Heap k))) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ hj)
        (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm)))) ?_
  refine got_tail_jmp (cfg := cfg) (pl := pl)
    (atom := rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom) (slice := slice) (ctx := ctx)
    (off := 0x2f) (sym := "calloc") (rb := rb15)
    (hext _) hreal (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) hCallocDef hGot ?_
  have h9df : rb9.rflags.df = rb.rflags.df := by
    rw [agreeExcept_df h9]
    simp [rb8, rf7, rb7, rf6, rb6, rb5, rb4, rb3, rb2, rb1, X86.computeSub, X86.computeLogicFlags, rflags_writeReg8, rflags_writeReg64, rflags_setRFlags]
  have hPres0 : rb15.readReg64 .rsp = rsp0 ∧
      rb15.readReg64 .rbx = rb.readReg64 .rbx ∧ rb15.readReg64 .rbp = rb.readReg64 .rbp ∧
      rb15.readReg64 .r12 = rb.readReg64 .r12 ∧ rb15.readReg64 .r13 = rb.readReg64 .r13 ∧
      rb15.readReg64 .r14 = rb.readReg64 .r14 ∧ rb15.readReg64 .r15 = rb.readReg64 .r15 ∧
      rb15.rflags.df = rb.rflags.df := by
    refine ⟨by simp [rb15, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]; bv_omega,
      by simp [rb15, rb14, rb13, rb3, rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
      by simp [rb15, readReg64_writeReg64_self],
      by simp [rb15, rb14, rb13, rb12, rb11, rb10, h9g, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg8_al, readReg64_writeReg8_cl, readReg64_setRFlags, readReg64_writeReg64_of_ne],
      by simp [rb15, rb14, rb13, rb12, rb11, rb10, h9g, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg8_al, readReg64_writeReg8_cl, readReg64_setRFlags, readReg64_writeReg64_of_ne],
      by simp [rb15, rb14, rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne],
      by simp [rb15, rb14, rb13, rb12, rb11, rb10, h9g, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg8_al, readReg64_writeReg8_cl, readReg64_setRFlags, readReg64_writeReg64_of_ne],
      by simp [rb15, rb14, rb13, rb12, rb11, rb10, h9df, X86.computeAdd, rflags_writeReg64, rflags_setRFlags]⟩
  have hdi15 : rb15.readReg64 .rdi = BitVec.ofNat 64 size := by
    simp [rb15, rb14, rb13, rb12, rb11, rb10, h9g, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hrdi, readReg64_writeReg8_al, readReg64_writeReg8_cl, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hsi15 : rb15.readReg64 .rsi = 1#64 := by
    simp [rb15, rb14, rb13, rb12, rb11, rb10, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne]
  have hcall := hCalloc rb15 retAddr stkCap (by rw [hPres0.1]; exact hAlign)
    (by rw [hPres0.2.2.2.2.2.2.2]; exact hDf) (by dsimp only [cCallocFnSpec]; omega)
  dsimp only [cCallocFnSpec] at hcall
  simp only [Helpers.readCallConvArgs_sysv6, hPres0.1, hdi15, hsi15] at hcall
  refine X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (ctx ∗ tlsRes .none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb15 ∗
              X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 stkCap ∗ alloc.Heap k)) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left ⟨trivial, trivial, hsz1⟩ (X86.Entails.refl _))))))))
    (fun _ => by
      refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
      refine X86.pure_sepConj_elim_left fun hPres15 => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      exact X86.pure_sepConj_intro_left (sysvPreserved_trans_regs hPres0 hPres15) (X86.Entails.refl _))
    hcall

end VerifiedLibraries.RustStdX86
