/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.StderrWriteAll

import CaseStudies.Hashbrown.Proofs.X86.StepHelpers
import ProofLib.X86.Sep.Tactics

/-!
# x86-64 Direct-Stepping Proofs for `unix::Stderr::write_all` & `(&Stderr)::write_all`

Proves the two remaining non-SIMD stderr atoms for `CaseStudies/Hashbrown`:
1. `unixStderrWriteAllAtom` (`std::sys::stdio::unix::Stderr::write_all`), parameterized over
   an abstract single-call `write(2, bufPtr, bufLen)` contract (covering both empty and
   non-empty writes across all three static-linker GOT relaxations for `write@GOTPCREL`).
2. `stderrRefWriteAllAtom` (`<&Stderr as std::io::Write>::write_all`), proving both the
   lazy TLS `ThreadId` initialization (`tid = 0`, `COUNTER` atomic CAS) and initialized
   (`tid ≠ 0`) paths, acquiring/releasing the uncontended `ReentrantLock` + `RefCell`,
   calling `unixStderrWriteAllAtom`, and matching `StderrWriteAll.stderrRefWriteAllV4Spec`
   directly with zero adapters.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open _root_.X86
open _root_.X86.Reaches (step_code_in_ctx bind_at)
open _root_.X86.ObjLink (LinkPlacement CodeAtom RelocSite CodeAtomLoaded GotSlotFrozen
  codeAtomRealizesSlice sortRelocsByOffset isTlsGetAddrCallReloc)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

/-! ## 1. Private Flag, Byte, & Relocation Helpers -/

private theorem agreeExcept_af_gpr {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) (r : Reg64) :
    rb2.readReg64 r = rb1.readReg64 r :=
  (h.1 r (by simp)).symm

private theorem agreeExcept_af_zf {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) :
    rb2.rflags.zf = rb1.rflags.zf := by
  rcases h with ⟨_, _, hrf, _⟩
  exact (hrf.2.2.2.1 rfl).symm

private theorem agreeExcept_af_df {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) :
    rb2.rflags.df = rb1.rflags.df := by
  rcases h with ⟨_, _, hrf, _⟩
  exact hrf.2.2.2.2.2.2.symm

private theorem and_ff64 (v : BitVec 64) : v &&& 0xffffffffffffffff#64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  have h1 : (0xffffffffffffffff#64).getLsbD i = true :=
    (by decide : ∀ j : Fin 64, (0xffffffffffffffff#64).getLsbD j.val = true) ⟨i, hi⟩
  rw [h1, Bool.and_true]

private theorem computeLogicFlags_q64_zf (v : BitVec 64) (df : Bool) :
    (X86.computeLogicFlags .Q64 v df).1.zf = (v == 0#64) := by
  simp only [X86.computeLogicFlags, X86.opSizeMask, and_ff64]

private theorem computeLogicFlags_df (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (X86.computeLogicFlags sz v df).1.df = df := rfl

private theorem readReg64_writeReg64_ne (rb : X86Regs) {r1 r2 : Reg64} (hne : r1 ≠ r2) (v : BitVec 64) :
    (rb.writeReg64 r2 v).readReg64 r1 = rb.readReg64 r1 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem readReg64_writeReg64_eq (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by
  cases r <;> rfl

private theorem readReg64_setRFlags (rb : X86Regs) (fl : RFlags) (r : Reg64) :
    (rb.setRFlags fl).readReg64 r = rb.readReg64 r := rfl

private theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags (rb : X86Regs) (fl : RFlags) :
    (rb.setRFlags fl).rflags = fl := rfl

private theorem computeSub_q64_zf (a b : BitVec 64) (df : Bool) :
    (X86.computeSub .Q64 a b false df).2.zf = (a == b) := by
  simp only [X86.computeSub, X86.opSizeMask, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, and_ff64]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := fun heq => h (by bv_omega)
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem computeSub_q64_cf_self (a : BitVec 64) (df : Bool) :
    (X86.computeSub .Q64 a a false df).2.cf = false := by
  change decide ((a &&& X86.opSizeMask .Q64).toNat < (a &&& X86.opSizeMask .Q64).toNat + 0) = false
  exact decide_eq_false (by omega)

private theorem computeSub_q64_df (a b : BitVec 64) (df : Bool) :
    (X86.computeSub .Q64 a b false df).2.df = df := rfl

private theorem computeSub_d32_zf_1_1 (df : Bool) :
    (X86.computeSub .D32 ((1#32).zeroExtend 64) 1#64 false df).2.zf = true := by
  cases df <;> decide

private theorem computeSub_d32_zf_1_2 (df : Bool) :
    (X86.computeSub .D32 (((1#32).zeroExtend 64).truncate 32 |>.zeroExtend 64)
      (2#64 &&& X86.opSizeMask .D32) false df).2.zf = false := by
  cases df <;> decide

private theorem computeSub_d32_df (a b : BitVec 64) (df : Bool) :
    (X86.computeSub .D32 a b false df).2.df = df := rfl

private theorem computeAdd_q64_df (a b : BitVec 64) (df : Bool) :
    (X86.computeAdd .Q64 a b false df).2.df = df := rfl

private theorem leBytes32_of_append4_local (b0 b1 b2 b3 : BitVec 8) :
    X86.Obj.leBytes32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
  unfold X86.Obj.leBytes32
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    repeat (split <;> try (first | rfl | omega | (congr 1; omega))))

private theorem append4_leBytes32 (w : BitVec 32) :
    (w >>> 24).truncate 8 ++ (w >>> 16).truncate 8 ++
      (w >>> 8).truncate 8 ++ w.truncate 8 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i - 8 < 8
    · simp only [h1, h2, ↓reduceIte, decide_true, Bool.true_and]; congr 1; omega
    · by_cases h3 : i - 8 - 8 < 8
      · simp only [h1, h2, h3, ↓reduceIte, decide_true, Bool.true_and]; congr 1; omega
      · have h4 : i - 8 - 8 - 8 < 8 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, decide_true, Bool.true_and]; congr 1; omega

private theorem reaches_agree_elim {cfg : RunCfg} {pc : BitVec 64} {ctx : X86.SepProp}
    {Φ : X86Regs → Prop} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ rb', Φ rb' → X86.Reaches cfg pc (ctx ∗ X86.regsOwn rb' ∗ R) post) :
    X86.Reaches cfg pc (ctx ∗ (∃ₛ rb' : X86Regs, ⌜Φ rb'⌝ ∗ X86.regsOwn rb') ∗ R) post := by
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre (P' := ⌜Φ rb'⌝ ∗ (ctx ∗ X86.regsOwn rb' ∗ R)) (by sep_perm) ?_
  exact X86.Reaches.pure_left (h rb')

private theorem step_in_ctx {cfg : RunCfg} {pc nextPc : BitVec 64}
    {ctx P Q Rest R : X86.SepProp} [X86.SepPersistent ctx] {codeBs : List (BitVec 8)}
    {post : BitVec 64 → X86.SepProp}
    (hcode : ctx ⊢ X86.codeAt pc codeBs)
    (hstep : X86.Reaches cfg pc (X86.codeAt pc codeBs ∗ P) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hcont : X86.Reaches cfg nextPc (ctx ∗ Q ∗ R) post)
    (hperm : Rest ⊢ P ∗ R := by sep_perm) :
    X86.Reaches cfg pc (ctx ∗ Rest) post :=
  X86.Reaches.mono_pre (X86.sepConj_mono_right ctx hperm) (step_code_in_ctx hcode hstep hcont)

private theorem reaches_codeAtomLoaded_elim {cfg : RunCfg} {pc : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ linkedBytes, codeAtomRealizesSlice atom pl linkedBytes = true →
      X86.Reaches cfg pc (X86.codeAt (pl.atomAddr atom.id) linkedBytes ∗ R) post) :
    X86.Reaches cfg pc (CodeAtomLoaded atom pl ∗ R) post := by
  change X86.Reaches cfg pc ((∃ₛ slice, ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
    X86.codeAt (pl.atomAddr atom.id) slice) ∗ R) post
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun slice => ?_
  rw [X86.sepConj_assoc]
  exact X86.Reaches.pure_left (h slice)

/-- Extract a RIP-relative `.pc32` instruction `pfx ++ disp32` from `CodeAtomLoaded` even when
    later relocations in the same atom are GOT or TLSGD sites. -/
private theorem codeAtomLoaded_pc32_instr {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {pfx : List (BitVec 8)} {r : RelocSite}
    (hmem : r ∈ atom.relocs) (hoff : r.offset = off + pfx.length)
    (hkind : r.kind = .pc32) (hadd : r.addend = -4)
    (hnotTls : notTlsPaired atom.relocs r)
    (hno0 : sliceHasNoReloc atom.relocs off pfx.length = true)
    (hpfx : (atom.bytes.drop off).take pfx.length = pfx)
    (hlen : off + pfx.length + 4 ≤ atom.bytes.length) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
    let disp := X86.Obj.relocWord32 .pc32 (pc + BitVec.ofNat 64 pfx.length)
      (pl.codeTargetBase r.target) (-4)
    CodeAtomLoaded atom pl ⊢
      ⌜pc + BitVec.ofNat 64 (pfx.length + 4) + disp.signExtend 64 = pl.codeTargetBase r.target⌝ ∗
      X86.codeAt pc (pfx ++ X86.Obj.leBytes32 disp) := by
  intro pc disp
  dsimp only [CodeAtomLoaded, AtomSep.ObjLink.CodeAtomLoadedG, X86.ObjLink.instIpmLogicX86]
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hlenEq := codeAtomRealizesSlice_len hreal
  have hbytePfx : (slice.drop off).take pfx.length = pfx := by
    rw [codeAtomRealizesSlice_slice_eq_of_bool hreal hno0, hpfx]
  have hrel := codeAtomRealizesSlice_pc32_plt32 hreal hmem (Or.inl hkind) hnotTls
  rcases hrel with ⟨_, hrange, hwordEq, _⟩
  have hpcOff : pl.atomAddr atom.id + BitVec.ofNat 64 r.offset =
      pc + BitVec.ofNat 64 pfx.length := by
    rw [hoff]
    change pl.atomAddr atom.id + BitVec.ofNat 64 (off + pfx.length) =
      pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 pfx.length
    bv_omega
  have htarget : pc + BitVec.ofNat 64 (pfx.length + 4) + disp.signExtend 64 =
      pl.codeTargetBase r.target := by
    have hse := signExtend64_relocWord32_pcRel (k := .pc32) (Or.inl rfl)
      (pc := pc + BitVec.ofNat 64 pfx.length) (target := pl.codeTargetBase r.target) (addend := -4)
      (by simpa only [hkind, hadd, hpcOff] using hrange)
    change pc + BitVec.ofNat 64 (pfx.length + 4) +
      (X86.Obj.relocWord32 .pc32 (pc + BitVec.ofNat 64 pfx.length)
        (pl.codeTargetBase r.target) (-4)).signExtend 64 = _
    rw [hse]
    have h4 : BitVec.ofInt 64 (-4) = -4#64 := by decide
    rw [h4]
    have hadd4 : BitVec.ofNat 64 (pfx.length + 4) = BitVec.ofNat 64 pfx.length + 4#64 := by
      bv_omega
    rw [hadd4]; bv_omega
  have htake4 : (slice.drop (off + pfx.length)).take 4 = X86.Obj.leBytes32 disp := by
    have hlen4 : ((slice.drop (off + pfx.length)).take 4).length = 4 := by
      rw [List.length_take, List.length_drop, hlenEq]; omega
    match hxs : (slice.drop (off + pfx.length)).take 4 with
    | [b0, b1, b2, b3] =>
      have hw : X86.Obj.word32OfBytesLE slice r.offset = b3 ++ b2 ++ b1 ++ b0 := by
        rw [hoff]
        have hget : ∀ k, k < 4 →
            slice.getD (off + pfx.length + k) 0#8 = [b0, b1, b2, b3].getD k 0#8 := by
          intro k hk
          have := congrArg (fun l => l.getD k 0#8) hxs
          simpa [List.getD, List.getElem?_take, List.getElem?_drop, hk] using this
        unfold X86.Obj.word32OfBytesLE
        rw [show slice.getD (off + pfx.length) 0#8 = b0 by simpa using hget 0 (by decide),
            show slice.getD (off + pfx.length + 1) 0#8 = b1 by simpa using hget 1 (by decide),
            show slice.getD (off + pfx.length + 2) 0#8 = b2 by simpa using hget 2 (by decide),
            show slice.getD (off + pfx.length + 3) 0#8 = b3 by simpa using hget 3 (by decide)]
      have hdispEq : b3 ++ b2 ++ b1 ++ b0 = disp := by
        rw [← hw, hwordEq]; simp only [hkind, hadd, hpcOff, disp]
      rw [← hdispEq, leBytes32_of_append4_local]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      rw [hxs] at hlen4; simp at hlen4
  have htakeAll : (slice.drop off).take (pfx.length + 4) = pfx ++ X86.Obj.leBytes32 disp := by
    rw [List.take_add, List.drop_drop, hbytePfx, htake4]
  have hsub := codeAt_subslice (base := pl.atomAddr atom.id) (bs := slice) (off := off)
    (len := pfx.length + 4) (by omega) (codeAtomRealizesSlice_len_le264 hreal)
  rw [htakeAll] at hsub
  exact X86.pure_sepConj_intro_left htarget hsub

private theorem decode_mov_rax_rip32_leBytes32 (w : BitVec 32) :
    X86.decode ([0x48#8, 0x8b#8, 0x05#8] ++ X86.Obj.leBytes32 w) =
      some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr (w.signExtend 64))), 7) := by
  have h0 : [0x48#8, 0x8b#8, 0x05#8] ++ X86.Obj.leBytes32 w =
      [0x48#8, 0x8b#8, 0x05#8, w.truncate 8, (w >>> 8).truncate 8,
       (w >>> 16).truncate 8, (w >>> 24).truncate 8] := rfl
  rw [h0, decode_mov_rax_rip32, append4_leBytes32]

private theorem decode_lock_cmpxchg_r12_rip32_leBytes32 (w : BitVec 32) :
    X86.decode ([0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8] ++ X86.Obj.leBytes32 w) =
      some (.lockCmpxchg .Q64 (ripRelAddr (w.signExtend 64)) (.reg .r12), 9) := by
  have h0 : [0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8] ++ X86.Obj.leBytes32 w =
      [0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8, w.truncate 8, (w >>> 8).truncate 8,
       (w >>> 16).truncate 8, (w >>> 24).truncate 8] := rfl
  rw [h0, decode_lock_cmpxchg_r12_rip32, append4_leBytes32]

private theorem codeAtomLoaded_slice_bytes {atom : CodeAtom} {pl : LinkPlacement}
    (off : Nat) (bs : List (BitVec 8))
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hslice : (atom.bytes.drop off).take bs.length = bs)
    (hlen : off + bs.length ≤ atom.bytes.length) :
    CodeAtomLoaded atom pl ⊢ X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) bs := by
  rw [← hslice]
  exact codeAtomLoaded_slice_noReloc hno hlen

private theorem split_72_frame (rsp0 : BitVec 64) :
    let sp := rsp0 - 72#64
    X86.ptsToUninit sp 72 ⊢
      X86.ptsToUninit sp 24 ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8 := by
  intro sp
  have h1 := X86.stackFrame_split_step (base := sp) (nextAddr := rsp0 - 48#64)
    (sz := 24) (cap := 72) (rem := 48) (by omega) rfl (by dsimp only [sp]; bv_omega)
  have h2 := X86.stackFrame_split_step (base := rsp0 - 48#64) (nextAddr := rsp0 - 40#64)
    (sz := 8) (cap := 48) (rem := 40) (by omega) rfl (by bv_omega)
  have h3 := X86.stackFrame_split_step (base := rsp0 - 40#64) (nextAddr := rsp0 - 32#64)
    (sz := 8) (cap := 40) (rem := 32) (by omega) rfl (by bv_omega)
  have h4 := X86.stackFrame_split_step (base := rsp0 - 32#64) (nextAddr := rsp0 - 24#64)
    (sz := 8) (cap := 32) (rem := 24) (by omega) rfl (by bv_omega)
  have h5 := X86.stackFrame_split_step (base := rsp0 - 24#64) (nextAddr := rsp0 - 16#64)
    (sz := 8) (cap := 24) (rem := 16) (by omega) rfl (by bv_omega)
  have h6 := X86.stackFrame_split_step (base := rsp0 - 16#64) (nextAddr := rsp0 - 8#64)
    (sz := 8) (cap := 16) (rem := 8) (by omega) rfl (by bv_omega)
  exact X86.Entails.trans h1 (X86.sepConj_mono_right _
    (X86.Entails.trans h2 (X86.sepConj_mono_right _
      (X86.Entails.trans h3 (X86.sepConj_mono_right _
        (X86.Entails.trans h4 (X86.sepConj_mono_right _
          (X86.Entails.trans h5 (X86.sepConj_mono_right _ h6)))))))))

private theorem join_72_frame (rsp0 : BitVec 64) :
    let sp := rsp0 - 72#64
    (X86.ptsToUninit sp 24 ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) ⊢
    X86.ptsToUninit sp 72 := by
  intro sp
  have j6 := X86.stackFrame_join_uninit_pair (base := rsp0 - 16#64) (addr2 := rsp0 - 8#64)
    (m := 8) (n := 8) (outSz := 16) (by bv_omega) rfl (by decide)
  have j5 := X86.stackFrame_join_uninit_pair (base := rsp0 - 24#64) (addr2 := rsp0 - 16#64)
    (m := 8) (n := 16) (outSz := 24) (by bv_omega) rfl (by decide)
  have j4 := X86.stackFrame_join_uninit_pair (base := rsp0 - 32#64) (addr2 := rsp0 - 24#64)
    (m := 8) (n := 24) (outSz := 32) (by bv_omega) rfl (by decide)
  have j3 := X86.stackFrame_join_uninit_pair (base := rsp0 - 40#64) (addr2 := rsp0 - 32#64)
    (m := 8) (n := 32) (outSz := 40) (by bv_omega) rfl (by decide)
  have j2 := X86.stackFrame_join_uninit_pair (base := rsp0 - 48#64) (addr2 := rsp0 - 40#64)
    (m := 8) (n := 40) (outSz := 48) (by bv_omega) rfl (by decide)
  have j1 := X86.stackFrame_join_uninit_pair (base := sp) (addr2 := rsp0 - 48#64)
    (m := 24) (n := 48) (outSz := 72) (by dsimp only [sp]; bv_omega) rfl (by decide)
  rw [j6, j5, j4, j3, j2, j1]; exact X86.Entails.rfl

private theorem split_40_frame (rsp0 : BitVec 64) :
    let sp := rsp0 - 40#64
    X86.ptsToUninit sp 40 ⊢
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 := by
  intro sp
  have h1 := X86.stackFrame_split_step (base := rsp0 - 40#64) (nextAddr := rsp0 - 32#64)
    (sz := 8) (cap := 40) (rem := 32) (by omega) rfl (by bv_omega)
  have h2 := X86.stackFrame_split_step (base := rsp0 - 32#64) (nextAddr := rsp0 - 24#64)
    (sz := 8) (cap := 32) (rem := 24) (by omega) rfl (by bv_omega)
  have h3 := X86.stackFrame_split_step (base := rsp0 - 24#64) (nextAddr := rsp0 - 16#64)
    (sz := 8) (cap := 24) (rem := 16) (by omega) rfl (by bv_omega)
  have h4 := X86.stackFrame_split_step (base := rsp0 - 16#64) (nextAddr := rsp0 - 8#64)
    (sz := 8) (cap := 16) (rem := 8) (by omega) rfl (by bv_omega)
  exact X86.Entails.trans h1 (X86.sepConj_mono_right _
    (X86.Entails.trans h2 (X86.sepConj_mono_right _
      (X86.Entails.trans h3 (X86.sepConj_mono_right _ h4)))))

private theorem join_40_frame (rsp0 : BitVec 64) :
    let sp := rsp0 - 40#64
    (X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8) ⊢
    X86.ptsToUninit sp 40 := by
  intro sp
  have j4 := X86.stackFrame_join_uninit_pair (base := rsp0 - 16#64) (addr2 := rsp0 - 8#64)
    (m := 8) (n := 8) (outSz := 16) (by bv_omega) rfl (by decide)
  have j3 := X86.stackFrame_join_uninit_pair (base := rsp0 - 24#64) (addr2 := rsp0 - 16#64)
    (m := 8) (n := 16) (outSz := 24) (by bv_omega) rfl (by decide)
  have j2 := X86.stackFrame_join_uninit_pair (base := rsp0 - 32#64) (addr2 := rsp0 - 24#64)
    (m := 8) (n := 24) (outSz := 32) (by bv_omega) rfl (by decide)
  have j1 := X86.stackFrame_join_uninit_pair (base := rsp0 - 40#64) (addr2 := rsp0 - 32#64)
    (m := 8) (n := 32) (outSz := 40) (by bv_omega) rfl (by decide)
  rw [j4, j3, j2, j1]; exact X86.Entails.rfl

private theorem ptsToU64_to_uninit (p v : BitVec 64) :
    X86.ptsToU64 p .full v ⊢ |==> X86.ptsToUninit p 8 := by
  have h := X86.ptsTo_to_uninit (addr := p) (bs := AsmCore.leBytes64 v)
  simpa only [X86.ptsToU64, show (AsmCore.leBytes64 v).length = 8 from rfl] using h

/-! ## 2. Public Contracts & Predicates -/

public section

abbrev writeSym : String := "write"
abbrev threadIdSym : String := "_RNvNtNtNtCsiaXzZB6mOEP_3std6thread7current2id2ID"
abbrev threadIdCounterAtomId : X86.ObjLink.AtomId :=
  rNvNvMNtNtCsiaXzZB6mOEP_3std6thread2idNtB4_8ThreadId3new7COUNTERAtomId

/-- Generic SysV ABI contract for a single full `write(2, bufPtr, bufLen)` call that consumes `P`,
    produces `Q`, and returns `bufLen`. Instantiated directly from `MuslRustX86.writeStderrFnSpec`
    at link time. -/
@[expose] def writeStderrGenericFnSpec (bufPtr bufLen : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 fd, .int .w64 ptr, .int .w64 cnt, _, _, _] =>
          ⌜fd.truncate 32 = 2#32 ∧ ptr = bufPtr ∧ cnt = bufLen⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 bufLen]⌝ ∗ Q }

/-- SysV ABI contract for `std::sys::stdio::unix::Stderr::write_all` (`unixStderrWriteAllAtom`). -/
@[expose] def unixStderrWriteAllFnSpec (bufPtr bufLen : BitVec 64)
    (P Q : X86.SepProp) (writeStackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 80 + writeStackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 _, .int .w64 ptr, .int .w64 cnt, _, _, _] =>
          ⌜ptr = bufPtr ∧ cnt = bufLen⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

/-- Self-referential x86-64 ELF thread pointer slot `[%fs:0x0] = tp`. -/
@[expose] def TlsSelfPtr (tp : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 tp .discarded tp

/-- Ownership of an unlocked `std::sync::ReentrantLock<RefCell<StderrRaw>>` record at `lockPtr`:
    - `[+0x00]` (u64): owner thread id (`0`)
    - `[+0x08]` (u32): futex state (`0`)
    - `[+0x0c]` (u32): reentrant lock count (`0`)
    - `[+0x10]` (u64): `RefCell` borrow flag (`0`) -/
@[expose] def StderrLockUnlocked (lockPtr : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 lockPtr .full 0#64 ∗
  X86.ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
  X86.ptsToU32 (lockPtr + 12#64) .full 0#32 ∗
  X86.ptsToU64 (lockPtr + 16#64) .full 0#64

/-- Self-preserving ownership of the TLS `std::thread::current::id::ID` slot and the global
    monotonic `ThreadId::new::COUNTER` cell, guaranteeing that either `tid ≠ 0` (already
    initialized) or `counter ≠ u64::MAX` (lazy initialization succeeds without overflow). -/
@[expose] def ThreadIdOwn (pl : LinkPlacement) (tp : BitVec 64) : X86.SepProp :=
  ∃ₛ tid counter : BitVec 64,
    ⌜tid ≠ 0#64 ∨ counter ≠ 0xffffffffffffffff#64⌝ ∗
    X86.ptsToU64 (tp + pl.codeTargetBase (.sym threadIdSym false)) .full tid ∗
    X86.ptsToU64 (pl.atomAddr threadIdCounterAtomId) .full counter

end -- public section

/-! ## 3. Atom 7: `unixStderrWriteAll` (`std::sys::stdio::unix::Stderr::write_all`) -/

private theorem unixStderr_epilogue {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx Q : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 rbCur : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCap : 72 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hRsp : rbCur.readReg64 .rsp = rb0.readReg64 .rsp - 72#64)
    (hDf : rbCur.rflags.df = false) (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr unixStderrWriteAllAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let sp := rsp0 - 72#64
    X86.Reaches runCfg (base + 0xcb#64)
      (ctx ∗ X86.regsOwn rbCur ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit sp 24 ∗
        X86.stackBytes sp (cap - 72) ∗ Q)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗ Q) := by
  intro base rsp0 sp
  have hcode : ∀ (off : Nat) (bs : List (BitVec 8)),
      sliceHasNoReloc unixStderrWriteAllAtom.relocs off bs.length = true →
      (unixStderrWriteAllAtom.bytes.drop off).take bs.length = bs →
      off + bs.length ≤ unixStderrWriteAllAtom.bytes.length →
      ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs :=
    fun off bs hno hsl hlen => X86.Entails.trans hCode (codeAtomLoaded_slice_bytes off bs hno hsl hlen)
  -- +0xcb (2B): xor eax, eax
  have hs1 := step_xor32_self (cfg := runCfg) (pc := base + 0xcb#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rbCur)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xcb [0x31#8, 0xc0#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs1 ?_)
  refine reaches_agree_elim fun rb1 hAg1 => ?_
  have hrb1_rsp : rb1.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg1 .rsp]; exact hRsp
  have hrb1_rax : rb1.readReg64 .rax = 0#64 := by
    rw [agreeExcept_af_gpr hAg1 .rax]; rfl
  have hrb1_df : rb1.rflags.df = false := by
    rw [agreeExcept_af_df hAg1]; exact hDf
  -- +0xcd (4B): add rsp, 0x18
  dsimp only [List.length]; rw [show base + 0xcb#64 + BitVec.ofNat 64 2 = base + 0xcd#64 by bv_omega]
  have hs2 := step_add64_imm (cfg := runCfg) (pc := base + 0xcd#64) (imm := 0x18#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x18#8]) (dst := .rsp) (rb := rb1)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xcd [0x48#8, 0x83#8, 0xc4#8, 0x18#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs2 ?_)
  let rb2 := (rb1.writeReg64 .rsp (rb1.readReg64 .rsp + 0x18#64)).setRFlags
    (X86.computeAdd .Q64 (rb1.readReg64 .rsp) 0x18#64 false rb1.rflags.df).2
  have hrb2_rsp : rb2.readReg64 .rsp = rsp0 - 48#64 := by
    dsimp only [rb2]; rw [readReg64_setRFlags, readReg64_writeReg64_eq, hrb1_rsp]
    dsimp only [sp]; bv_omega
  -- +0xd1 (1B): pop rbx
  dsimp only [List.length]; rw [show base + 0xcd#64 + BitVec.ofNat 64 4 = base + 0xd1#64 by bv_omega]
  have hs3 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd1#64)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb2)
    (v := rb0.readReg64 .rbx) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs3; rw [hrb2_rsp] at hs3
  refine (step_in_ctx (hcode 0xd1 [0x5b#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs3 ?_)
  let rb3 := (rb2.writeReg64 .rsp (rsp0 - 48#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  have hrb3_rsp : rb3.readReg64 .rsp = rsp0 - 40#64 := by
    dsimp only [rb3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega
  -- +0xd2 (2B): pop r12
  dsimp only [List.length]; rw [show base + 0xd1#64 + BitVec.ofNat 64 1 = base + 0xd2#64 by bv_omega]
  have hs4 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd2#64)
    (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb3)
    (v := rb0.readReg64 .r12) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs4; rw [hrb3_rsp] at hs4
  refine (step_in_ctx (hcode 0xd2 [0x41#8, 0x5c#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs4 ?_)
  let rb4 := (rb3.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  have hrb4_rsp : rb4.readReg64 .rsp = rsp0 - 32#64 := by
    dsimp only [rb4]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega
  -- +0xd4 (2B): pop r13
  dsimp only [List.length]; rw [show base + 0xd2#64 + BitVec.ofNat 64 2 = base + 0xd4#64 by bv_omega]
  have hs5 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd4#64)
    (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb4)
    (v := rb0.readReg64 .r13) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs5; rw [hrb4_rsp] at hs5
  refine (step_in_ctx (hcode 0xd4 [0x41#8, 0x5d#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs5 ?_)
  let rb5 := (rb4.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r13 (rb0.readReg64 .r13)
  have hrb5_rsp : rb5.readReg64 .rsp = rsp0 - 24#64 := by
    dsimp only [rb5]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega
  -- +0xd6 (2B): pop r14
  dsimp only [List.length]; rw [show base + 0xd4#64 + BitVec.ofNat 64 2 = base + 0xd6#64 by bv_omega]
  have hs6 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd6#64)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb5)
    (v := rb0.readReg64 .r14) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs6; rw [hrb5_rsp] at hs6
  refine (step_in_ctx (hcode 0xd6 [0x41#8, 0x5e#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs6 ?_)
  let rb6 := (rb5.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb0.readReg64 .r14)
  have hrb6_rsp : rb6.readReg64 .rsp = rsp0 - 16#64 := by
    dsimp only [rb6]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega
  -- +0xd8 (2B): pop r15
  dsimp only [List.length]; rw [show base + 0xd6#64 + BitVec.ofNat 64 2 = base + 0xd8#64 by bv_omega]
  have hs7 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd8#64)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb6)
    (v := rb0.readReg64 .r15) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs7; rw [hrb6_rsp] at hs7
  refine (step_in_ctx (hcode 0xd8 [0x41#8, 0x5f#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs7 ?_)
  let rb7 := (rb6.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15)
  have hrb7_rsp : rb7.readReg64 .rsp = rsp0 - 8#64 := by
    dsimp only [rb7]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega
  -- +0xda (1B): pop rbp
  dsimp only [List.length]; rw [show base + 0xd8#64 + BitVec.ofNat 64 2 = base + 0xda#64 by bv_omega]
  have hs8 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xda#64)
    (bs := [0x5d#8]) (dst := .rbp) (rb := rb7)
    (v := rb0.readReg64 .rbp) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs8; rw [hrb7_rsp] at hs8
  refine (step_in_ctx (hcode 0xda [0x5d#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs8 ?_)
  let rb8 := (rb7.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp)
  have hrb8_rsp : rb8.readReg64 .rsp = rsp0 := by
    dsimp only [rb8]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega
  -- +0xdb (1B): ret
  dsimp only [List.length]; rw [show base + 0xda#64 + BitVec.ofNat 64 1 = base + 0xdb#64 by bv_omega]
  have hs9 := X86.step_ret (cfg := runCfg) (pc := base + 0xdb#64) (retAddr := retAddr)
    (rb := rb8) (q := .full) (hNoExt _)
  dsimp only at hs9; rw [hrb8_rsp] at hs9
  let rbF := rb8.writeReg64 .rsp (rsp0 + 8#64)
  have hPres : SysvPreserved sysv6Cc rb0 rbF :=
    sysvPreserved_of_regs
      (hrsp := by dsimp only [rbF]; rw [readReg64_writeReg64_eq])
      (hdf := by
        dsimp only [rbF, rb8, rb7, rb6, rb5, rb4, rb3, rb2]
        repeat rw [rflags_writeReg64]
        show (X86.computeAdd .Q64 (rb1.readReg64 .rsp) 0x18#64 false rb1.rflags.df).2.df = rb0.rflags.df
        rw [computeAdd_q64_df, hrb1_df, hDf0])
      (hrbx := by
        dsimp only [rbF, rb8, rb7, rb6, rb5, rb4, rb3]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
      (hrbp := by
        dsimp only [rbF, rb8]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
      (hr12 := by
        dsimp only [rbF, rb8, rb7, rb6, rb5, rb4]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
      (hr13 := by
        dsimp only [rbF, rb8, rb7, rb6, rb5]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
      (hr14 := by
        dsimp only [rbF, rb8, rb7, rb6]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
      (hr15 := by
        dsimp only [rbF, rb8, rb7]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
  have hRet : readCallConvRets sysv6Cc rbF = [.int .w64 0#64] := by
    simp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    have hrax : rbF.readReg64 .rax = 0#64 := by
      dsimp only [rbF, rb8, rb7, rb6, rb5, rb4, rb3, rb2]
      repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])
      exact hrb1_rax
    rw [hrax]
  -- Rejoin 72-byte frame into `stackBytes rsp0 cap`.
  have hJoin72 :
      (X86.ptsToUninit sp 24 ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes sp (cap - 72)) ⊢
      |==> X86.stackBytes rsp0 cap := by
    have h48 : X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ⊢ |==> X86.ptsToUninit (rsp0 - 48#64) 8 :=
      ptsToU64_to_uninit _ _
    have h40 : X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ⊢ |==> X86.ptsToUninit (rsp0 - 40#64) 8 :=
      ptsToU64_to_uninit _ _
    have h32 : X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ⊢ |==> X86.ptsToUninit (rsp0 - 32#64) 8 :=
      ptsToU64_to_uninit _ _
    have h24 : X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ⊢ |==> X86.ptsToUninit (rsp0 - 24#64) 8 :=
      ptsToU64_to_uninit _ _
    have h16 : X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ⊢ |==> X86.ptsToUninit (rsp0 - 16#64) 8 :=
      ptsToU64_to_uninit _ _
    have h8 : X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ⊢ |==> X86.ptsToUninit (rsp0 - 8#64) 8 :=
      ptsToU64_to_uninit _ _
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono h48
      (X86.sepConj_mono h40 (X86.sepConj_mono h32 (X86.sepConj_mono h24
        (X86.sepConj_mono h16 (X86.sepConj_mono_left _ h8))))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _))))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.bupd_sepConj _ _)))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.bupd_sepConj _ _))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
    refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
    have hJoin := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 72) hCap hCap264
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ X86.stackBytes sp (cap - 72) ∗
        (X86.ptsToUninit sp 24 ∗
          X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
          X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
          X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (join_72_frame rsp0)) ?_
    simpa only [sp, show BitVec.ofNat 64 72 = 72#64 from rfl] using hJoin
  refine (step_in_ctx (hcode 0xdb [0xc3#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs9 ?_ (by rw [X86.retSlot_eq_ptsTo]; sep_perm))
  refine reaches_bupd (Q :=
    ∃ₛ rb' : X86Regs,
      ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes rsp0 cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗ Q) ?_ (X86.Reaches.refl runCfg retAddr _)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (ctx ∗ X86.regsOwn rbF ∗ X86.ptsToU64 rsp0 .full retAddr ∗ Q) ∗
    (X86.ptsToUninit sp 24 ∗
      X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.stackBytes sp (cap - 72))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ hJoin72) ?_
  refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbF)
  refine X86.pure_sepConj_intro_left hPres ?_
  rw [show X86.ptsToU64 rsp0 .full retAddr = X86.retSlot rsp0 retAddr from
    (X86.retSlot_eq_ptsTo rsp0 retAddr).symm]
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_right ctx _)) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ X86.regsOwn rbF ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗ Q) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  exact X86.pure_sepConj_intro_left hRet X86.Entails.rfl

set_option maxHeartbeats 800000 in
public theorem unixStderrWriteAll_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (bufPtr bufLen : BitVec 64) (P Q : X86.SepProp) (writeStackNeed : Nat)
    (hLen : bufLen ≠ 0xffffffffffffffff#64)
    (hCode : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteDef : pl.isUndefWeakTarget (.sym writeSym false) = false)
    (hWriteGot : ctx ⊢ GotSlotFrozen pl (.sym writeSym false))
    (hEmpty : bufLen = 0#64 → (P ⊢ Q))
    (hWrite : bufLen ≠ 0#64 →
      FnSpecAt runCfg (pl.symAddr writeSym) ctx
        (writeStderrGenericFnSpec bufPtr bufLen P Q writeStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr unixStderrWriteAllAtom.id) ctx
      (unixStderrWriteAllFnSpec bufPtr bufLen P Q writeStackNeed tls) := by
  intro rb0 retAddr cap hAlign hDf0 hCap
  dsimp only [unixStderrWriteAllFnSpec] at hCap ⊢
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  let base := pl.atomAddr unixStderrWriteAllAtom.id
  let rsp0 := rb0.readReg64 .rsp
  -- Extract pure precondition, stack cap/VA bounds, & linkedBytes from `CodeAtomLoaded`.
  refine X86.Reaches.mono_pre
    (P' := ⌜rb0.readReg64 .rsi = bufPtr ∧ rb0.readReg64 .rdx = bufLen⌝ ∗
      ⌜cap ≤ 2 ^ 64⌝ ∗ ⌜(rsp0 - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      CodeAtomLoaded unixStderrWriteAllAtom pl ∗
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗ P))
    (by
      have hlen := X86.extract_pers (X86.stackBytes_length_le rsp0 cap)
      have hva := X86.extract_pers (X86.stackBytes_va_bound (rsp := rsp0) (cap := cap) (by omega))
      have hdup := X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCode)
      refine X86.Entails.trans (X86.sepConj_mono hdup (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ (X86.Entails.trans hlen (X86.sepConj_mono_right _ hva)))))))) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hRsi, hRdx⟩ =>
    X86.Reaches.pure_left fun hCap264 => X86.Reaches.pure_left fun hVa => ?_
  have hcapLe : cap ≤ rsp0.toNat := by
    have hlim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    by_cases hle : cap ≤ rsp0.toNat
    · exact hle
    · have hwrap : (rsp0 - BitVec.ofNat 64 cap).toNat = 2 ^ 64 + rsp0.toNat - cap := by
        rw [BitVec.toNat_sub]; simp [Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega)]
        omega
      omega
  refine reaches_codeAtomLoaded_elim fun linkedBytes hreal => ?_
  have hcode : ∀ (off : Nat) (bs : List (BitVec 8)),
      sliceHasNoReloc unixStderrWriteAllAtom.relocs off bs.length = true →
      (unixStderrWriteAllAtom.bytes.drop off).take bs.length = bs →
      off + bs.length ≤ unixStderrWriteAllAtom.bytes.length →
      ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs :=
    fun off bs hno hsl hlen => X86.Entails.trans hCode (codeAtomLoaded_slice_bytes off bs hno hsl hlen)
  -- Split 72-byte stack frame: 6×8B saved regs + 24B local space.
  let sp := rsp0 - 72#64
  have hSplit72 : X86.stackBytes rsp0 cap ⊢
      X86.stackBytes sp (cap - 72) ∗ X86.ptsToUninit sp 24 ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8 :=
    X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 72) (by omega))
      (X86.sepConj_mono_right _ (split_72_frame rsp0))
  refine X86.Reaches.mono_pre
    (P' := ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.regsOwn rb0 ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes sp (cap - 72) ∗ X86.ptsToUninit sp 24 ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8 ∗ P)
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSplit72))))))) (by sep_perm)) ?_
  -- +0x00 (1B): push rbp
  have hs0 := X86.step_push_reg64 (cfg := runCfg) (pc := base)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs0
  rw [show rb0.readReg64 .rsp = rsp0 from rfl] at hs0
  have hcode0 : ctx ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using hcode 0 [0x55#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine (step_in_ctx hcode0 hs0 ?_)
  let rb1 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  -- +0x01 (3B): mov rbp, rsp
  dsimp only [List.length]; rw [show base + BitVec.ofNat 64 1 = base + 1#64 by bv_omega]
  have hs1 := step_mov64_reg (cfg := runCfg) (pc := base + 1#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 1 [0x48#8, 0x89#8, 0xe5#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs1 ?_)
  let rb2 := rb1.writeReg64 .rbp (rsp0 - 8#64)
  -- +0x04 (2B): push r15
  dsimp only [List.length]; rw [show base + 1#64 + BitVec.ofNat 64 3 = base + 4#64 by bv_omega]
  have hs2 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 4#64)
    (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb2)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs2
  rw [show rb2.readReg64 .rsp - 8#64 = rsp0 - 16#64 by
        dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega,
      show rb2.readReg64 .r15 = rb0.readReg64 .r15 by
        dsimp only [rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs2
  refine (step_in_ctx (hcode 4 [0x41#8, 0x57#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs2 ?_)
  let rb3 := rb2.writeReg64 .rsp (rsp0 - 16#64)
  -- +0x06 (2B): push r14
  dsimp only [List.length]; rw [show base + 4#64 + BitVec.ofNat 64 2 = base + 6#64 by bv_omega]
  have hs3 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 6#64)
    (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb3)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs3
  rw [show rb3.readReg64 .rsp - 8#64 = rsp0 - 24#64 by
        dsimp only [rb3]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb3.readReg64 .r14 = rb0.readReg64 .r14 by
        dsimp only [rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs3
  refine (step_in_ctx (hcode 6 [0x41#8, 0x56#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs3 ?_)
  let rb4 := rb3.writeReg64 .rsp (rsp0 - 24#64)
  -- +0x08 (2B): push r13
  dsimp only [List.length]; rw [show base + 6#64 + BitVec.ofNat 64 2 = base + 8#64 by bv_omega]
  have hs4 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 8#64)
    (bs := [0x41#8, 0x55#8]) (src := .r13) (rb := rb4)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs4
  rw [show rb4.readReg64 .rsp - 8#64 = rsp0 - 32#64 by
        dsimp only [rb4]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb4.readReg64 .r13 = rb0.readReg64 .r13 by
        dsimp only [rb4, rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs4
  refine (step_in_ctx (hcode 8 [0x41#8, 0x55#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs4 ?_)
  let rb5 := rb4.writeReg64 .rsp (rsp0 - 32#64)
  -- +0x0a (2B): push r12
  dsimp only [List.length]; rw [show base + 8#64 + BitVec.ofNat 64 2 = base + 0xa#64 by bv_omega]
  have hs5 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64)
    (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb5)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs5
  rw [show rb5.readReg64 .rsp - 8#64 = rsp0 - 40#64 by
        dsimp only [rb5]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb5.readReg64 .r12 = rb0.readReg64 .r12 by
        dsimp only [rb5, rb4, rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs5
  refine (step_in_ctx (hcode 0xa [0x41#8, 0x54#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs5 ?_)
  let rb6 := rb5.writeReg64 .rsp (rsp0 - 40#64)
  -- +0x0c (1B): push rbx
  dsimp only [List.length]; rw [show base + 0xa#64 + BitVec.ofNat 64 2 = base + 0xc#64 by bv_omega]
  have hs6 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xc#64)
    (bs := [0x53#8]) (src := .rbx) (rb := rb6)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs6
  rw [show rb6.readReg64 .rsp - 8#64 = rsp0 - 48#64 by
        dsimp only [rb6]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb6.readReg64 .rbx = rb0.readReg64 .rbx by
        dsimp only [rb6, rb5, rb4, rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs6
  refine (step_in_ctx (hcode 0xc [0x53#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs6 ?_)
  let rb7 := rb6.writeReg64 .rsp (rsp0 - 48#64)
  -- +0x0d (4B): sub rsp, 0x18
  dsimp only [List.length]; rw [show base + 0xc#64 + BitVec.ofNat 64 1 = base + 0xd#64 by bv_omega]
  have hs7 := step_sub64_imm (cfg := runCfg) (pc := base + 0xd#64) (imm := 0x18#64)
    (bs := [0x48#8, 0x83#8, 0xec#8, 0x18#8]) (dst := .rsp) (rb := rb7)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xd [0x48#8, 0x83#8, 0xec#8, 0x18#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs7 ?_)
  let rb8 := (rb7.writeReg64 .rsp (rb7.readReg64 .rsp - 0x18#64)).setRFlags
    (X86.computeSub .Q64 (rb7.readReg64 .rsp) 0x18#64 false rb7.rflags.df).2
  have hrb8_rsp : rb8.readReg64 .rsp = sp := by
    dsimp only [rb8, rb7, sp]
    rw [readReg64_setRFlags, readReg64_writeReg64_eq, readReg64_writeReg64_eq]; bv_omega
  have hrb8_df : rb8.rflags.df = false := by
    show (X86.computeSub .Q64 (rb7.readReg64 .rsp) 0x18#64 false rb7.rflags.df).2.df = false
    rw [computeSub_q64_df]
    dsimp only [rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    repeat rw [rflags_writeReg64]
    exact hDf0
  have hrb8_rsi : rb8.readReg64 .rsi = bufPtr := by
    dsimp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    rw [readReg64_setRFlags]
    repeat rw [readReg64_writeReg64_ne _ (by decide)]
    exact hRsi
  have hrb8_rdx : rb8.readReg64 .rdx = bufLen := by
    dsimp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    rw [readReg64_setRFlags]
    repeat rw [readReg64_writeReg64_ne _ (by decide)]
    exact hRdx
  -- +0x11 (3B): test rdx, rdx
  dsimp only [List.length]; rw [show base + 0xd#64 + BitVec.ofNat 64 4 = base + 0x11#64 by bv_omega]
  have hs8 := step_test64_self (cfg := runCfg) (pc := base + 0x11#64)
    (bs := [0x48#8, 0x85#8, 0xd2#8]) (r := .rdx) (rb := rb8)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x11 [0x48#8, 0x85#8, 0xd2#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs8 ?_)
  refine reaches_agree_elim fun rb9 hAg9 => ?_
  have hrb9_rsp : rb9.readReg64 .rsp = sp := by rw [agreeExcept_af_gpr hAg9 .rsp]; exact hrb8_rsp
  have hrb9_rsi : rb9.readReg64 .rsi = bufPtr := by rw [agreeExcept_af_gpr hAg9 .rsi]; exact hrb8_rsi
  have hrb9_rdx : rb9.readReg64 .rdx = bufLen := by rw [agreeExcept_af_gpr hAg9 .rdx]; exact hrb8_rdx
  have hrb9_df : rb9.rflags.df = false := by
    rw [agreeExcept_af_df hAg9]; exact hrb8_df
  have hrb9_zf : rb9.rflags.zf = (bufLen == 0#64) := by
    rw [agreeExcept_af_zf hAg9]
    show (X86.computeLogicFlags .Q64 (rb8.readReg64 .rdx) rb8.rflags.df).1.zf = (bufLen == 0#64)
    rw [hrb8_rdx, computeLogicFlags_q64_zf]
  -- +0x14 (6B): je +0xcb
  dsimp only [List.length]; rw [show base + 0x11#64 + BitVec.ofNat 64 3 = base + 0x14#64 by bv_omega]
  have hs9 := step_jcc_rel (cfg := runCfg) (pc := base + 0x14#64) (disp := 0xb1#64)
    (bs := [0x0f#8, 0x84#8, 0xb1#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb9)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x14 [0x0f#8, 0x84#8, 0xb1#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs9 ?_)
  by_cases hZero : bufLen = 0#64
  · -- Empty write: je taken straight to +0xcb epilogue.
    dsimp only [List.length]; have hpcEpi : (if X86.evalCond .e rb9.rflags then
        base + 0x14#64 + BitVec.ofNat 64 6 + 0xb1#64
      else base + 0x14#64 + BitVec.ofNat 64 6) =
        base + 0xcb#64 := by
      simp only [X86.evalCond, hrb9_zf, hZero, beq_self_eq_true, ↓reduceIte]; bv_omega
    rw [hpcEpi]
    have hEpi := unixStderr_epilogue (runCfg := runCfg) (pl := pl) (ctx := ctx) (Q := Q)
      (rb0 := rb0) (rbCur := rb9) (retAddr := retAddr) (cap := cap)
      hCode hNoExt (by omega) hCap264 hrb9_rsp hrb9_df hDf0
    refine reaches_conseq ?_ (fun _ => X86.Entails.rfl) hEpi
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.codeAt base linkedBytes ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased) ∗ P ∗
      (ctx ∗ X86.regsOwn rb9 ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit sp 24 ∗ X86.stackBytes sp (cap - 72))) ?_
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (hEmpty hZero)) ?_
    sep_perm
  · -- Non-empty write: fall through to +0x1a.
    dsimp only [List.length]; have hpc10 : (if X86.evalCond .e rb9.rflags then
        base + 0x14#64 + BitVec.ofNat 64 6 + 0xb1#64
      else base + 0x14#64 + BitVec.ofNat 64 6) =
        base + 0x1a#64 := by
      simp only [X86.evalCond, hrb9_zf, beq_iff_eq, hZero, ↓reduceIte]; bv_omega
    rw [hpc10]
    -- +0x1a (3B): mov r14, rdx
    have hs10 := step_mov64_reg (cfg := runCfg) (pc := base + 0x1a#64)
      (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (rb := rb9)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x1a [0x49#8, 0x89#8, 0xd6#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs10 ?_)
    let rb10 := rb9.writeReg64 .r14 (rb9.readReg64 .rdx)
    -- +0x1d (3B): mov r12, rsi
    dsimp only [List.length]; rw [show base + 0x1a#64 + BitVec.ofNat 64 3 = base + 0x1d#64 by bv_omega]
    have hs11 := step_mov64_reg (cfg := runCfg) (pc := base + 0x1d#64)
      (bs := [0x49#8, 0x89#8, 0xf4#8]) (dst := .r12) (src := .rsi) (rb := rb10)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x1d [0x49#8, 0x89#8, 0xf4#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs11 ?_)
    let rb11 := rb10.writeReg64 .r12 (rb10.readReg64 .rsi)
    -- +0x20 (7B): mov write@GOTPCREL(%rip), %rbx (all 3 linker relaxations)
    dsimp only [List.length]; rw [show base + 0x1d#64 + BitVec.ofNat 64 3 = base + BitVec.ofNat 64 (35 - 3) by bv_omega]
    let rWrite : RelocSite := (sortRelocsByOffset unixStderrWriteAllAtom.relocs).head!
    have hsortHead : ∃ rest, sortRelocsByOffset unixStderrWriteAllAtom.relocs = rWrite :: rest := by
      refine ⟨(sortRelocsByOffset unixStderrWriteAllAtom.relocs).tail, ?_⟩
      decide +kernel
    rcases hsortHead with ⟨restRelocs, hsortEq⟩
    have hrOff : rWrite.offset = 35 := by decide +kernel
    have hrTgt : rWrite.target = .sym writeSym false := by decide +kernel
    rw [show base + BitVec.ofNat 64 (35 - 3) = pl.atomAddr unixStderrWriteAllAtom.id + BitVec.ofNat 64 (rWrite.offset - 3) by
      rw [hrOff]]
    refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl)
      (step_head_gotMov_rbx_in_ctx (cfg := runCfg)
        (atom := unixStderrWriteAllAtom) (pl := pl) (linkedBytes := linkedBytes)
        (r := rWrite) (rest := restRelocs)
        (ctx := ctx ∗ X86.codeAt base linkedBytes)
        (rb := rb11)
        (hreal := hreal) (hsort := hsortEq)
        (hgot := by decide +kernel) (hge3 := by decide +kernel) (hadd := by decide +kernel)
        (hOrig := by decide +kernel)
        (hdef := by rw [hrTgt]; exact hWriteDef)
        (hCode := X86.sepConj_elim_right _ _)
        (hGotSlot := X86.Entails.trans (X86.sepConj_elim_left _ _) (by rw [hrTgt]; exact hWriteGot))
        (hext := hNoExt _) ?_)
    -- After GOT load at +0x20: pc = base + 0x27, rbx = pl.symAddr writeSym!
    rw [hrOff, show pl.atomAddr unixStderrWriteAllAtom.id + BitVec.ofNat 64 (35 + 4) = base + 0x27#64 from rfl]
    let rb12 := rb11.writeReg64 .rbx (pl.targetBase rWrite.target)
    have hrb12_rbx : rb12.readReg64 .rbx = pl.symAddr writeSym := by
      rw [show rb12.readReg64 .rbx = pl.targetBase rWrite.target from readReg64_writeReg64_eq _ _ _, hrTgt]; rfl
    have hrb12_r12 : rb12.readReg64 .r12 = bufPtr := by
      dsimp only [rb12, rb11, rb10]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq,
          readReg64_writeReg64_ne _ (by decide)]
      exact hrb9_rsi
    have hrb12_r14 : rb12.readReg64 .r14 = bufLen := by
      dsimp only [rb12, rb11, rb10]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_eq]
      exact hrb9_rdx
    have hrb12_rsp : rb12.readReg64 .rsp = sp := by
      dsimp only [rb12, rb11, rb10]
      repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hrb9_rsp
    have hrb12_df : rb12.rflags.df = false := by
      dsimp only [rb12, rb11, rb10]; rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64]; exact hrb9_df
    -- +0x27 (2B): jmp +0x39
    have hs13 := step_jmp_rel (cfg := runCfg) (pc := base + 0x27#64) (disp := 0x10#64)
      (bs := [0xeb#8, 0x10#8]) (rb := rb12)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (X86.Entails.trans (X86.sepConj_elim_left _ _)
        (hcode 0x27 [0xeb#8, 0x10#8] (by decide +kernel) (by decide +kernel) (by decide +kernel))) hs13 ?_)
    -- +0x39 (5B): mov edi, 2
    dsimp only [List.length]; rw [show base + 0x27#64 + BitVec.ofNat 64 2 + 0x10#64 = base + 0x39#64 by bv_omega]
    have hs14 := step_mov32_imm (cfg := runCfg) (pc := base + 0x39#64) (v := 2#64)
      (bs := [0xbf#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb12)
      (hNoExt _) (by decide) (by decide) (by decide) (by decide)
    refine (step_in_ctx (X86.Entails.trans (X86.sepConj_elim_left _ _)
        (hcode 0x39 [0xbf#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel))) hs14 ?_)
    let rb13 := rb12.writeReg64 .rdi 2#64
    -- +0x3e (3B): mov rsi, r12
    dsimp only [List.length]; rw [show base + 0x39#64 + BitVec.ofNat 64 5 = base + 0x3e#64 by bv_omega]
    have hs15 := step_mov64_reg (cfg := runCfg) (pc := base + 0x3e#64)
      (bs := [0x4c#8, 0x89#8, 0xe6#8]) (dst := .rsi) (src := .r12) (rb := rb13)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (X86.Entails.trans (X86.sepConj_elim_left _ _)
        (hcode 0x3e [0x4c#8, 0x89#8, 0xe6#8] (by decide +kernel) (by decide +kernel) (by decide +kernel))) hs15 ?_)
    let rb14 := rb13.writeReg64 .rsi (rb13.readReg64 .r12)
    -- +0x41 (3B): mov rdx, r14
    dsimp only [List.length]; rw [show base + 0x3e#64 + BitVec.ofNat 64 3 = base + 0x41#64 by bv_omega]
    have hs16 := step_mov64_reg (cfg := runCfg) (pc := base + 0x41#64)
      (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14) (rb := rb14)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (X86.Entails.trans (X86.sepConj_elim_left _ _)
        (hcode 0x41 [0x4c#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel) (by decide +kernel))) hs16 ?_)
    let rb15 := rb14.writeReg64 .rdx (rb14.readReg64 .r14)
    -- +0x44 (2B): call *rbx (write(2, bufPtr, bufLen))
    dsimp only [List.length]; rw [show base + 0x41#64 + BitVec.ofNat 64 3 = base + 0x44#64 by bv_omega]
    have hSpAlign : X86.rspAligned16 (rb15.readReg64 .rsp) := by
      have h1 : rb15.readReg64 .rsp = rsp0 - 72#64 := by
        dsimp only [rb15, rb14, rb13]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
        exact hrb12_rsp
      rw [h1]
      exact X86.rspAlignedEntry_sub_frame hAlign (by decide) (by omega)
    have hSpGe8 : 8 ≤ (rb15.readReg64 .rsp).toNat := by
      have h1 : rb15.readReg64 .rsp = rsp0 - 72#64 := by
        dsimp only [rb15, rb14, rb13]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
        exact hrb12_rsp
      rw [h1]
      have hspToNat : (rsp0 - 72#64).toNat = rsp0.toNat - 72 := by
        rw [BitVec.toNat_sub]; simp; omega
      omega
    have hrb15_rsp : rb15.readReg64 .rsp = sp := by
      dsimp only [rb15, rb14, rb13]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hrb12_rsp
    have hrb15_rbx : rb15.readReg64 .rbx = pl.symAddr writeSym := by
      dsimp only [rb15, rb14, rb13]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hrb12_rbx
    have hrb15_rdi : rb15.readReg64 .rdi = 2#64 := by
      dsimp only [rb15, rb14, rb13]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have hrb15_rsi : rb15.readReg64 .rsi = bufPtr := by
      dsimp only [rb15, rb14, rb13]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide)]
      exact hrb12_r12
    have hrb15_rdx : rb15.readReg64 .rdx = bufLen := by
      dsimp only [rb15, rb14, rb13]
      rw [readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]
      exact hrb12_r14
    have hCall := call_ind_reg_fnSpecAt (runCfg := runCfg) (pc := base + 0x44#64)
      (bs := [0xff#8, 0xd3#8]) (tgt := .rbx) (ctx := ctx)
      (fnSpec := writeStderrGenericFnSpec bufPtr bufLen P Q writeStackNeed tls)
      (rb := rb15) (cap := cap - 72)
      (hNoExt _) (by decide) (by decide) (by decide)
      (hNoRsp := by simp [writeStderrGenericFnSpec, sysv6Cc, mkX86Cc]) (hAlign := hSpAlign) (hRspGe := hSpGe8)
      (hDf := by dsimp only [rb15, rb14, rb13]; rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64]; exact hrb12_df) (hCap := by dsimp only [writeStderrGenericFnSpec]; omega)
      (hCallee := by rw [hrb15_rbx]; exact hWrite hZero)
    dsimp only at hCall
    have hCallPre : P ⊢ (writeStderrGenericFnSpec bufPtr bufLen P Q writeStackNeed tls).spec.pre
        (readCallConvArgs sysv6Cc rb15) := by
      dsimp only [writeStderrGenericFnSpec]
      simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      rw [hrb15_rdi, hrb15_rsi, hrb15_rdx]
      exact X86.pure_sepConj_intro_left ⟨by decide, rfl, rfl⟩ X86.Entails.rfl
    have hCallFramed := X86.Reaches.frame
      (ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit sp 24)
      hCall
    refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hCallFramed) ?_
    · have hdupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
      have hdupTls := X86.Entails.of_eq (X86.pers_dup (tlsRes tls))
      have hdupDit : x86V4Arch.ditInv .erased ⊢ x86V4Arch.ditInv .erased ∗ x86V4Arch.ditInv .erased := by
        change X86.emp ⊢ X86.emp ∗ X86.emp; sep_perm
      have hcode44 := hcode 0x44 [0xff#8, 0xd3#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hctx3 : ctx ⊢ ctx ∗ ctx ∗ X86.codeAt (base + 0x44#64) [0xff#8, 0xd3#8] :=
        X86.Entails.trans hdupCtx (X86.sepConj_mono_right _ (X86.Entails.trans hdupCtx (X86.sepConj_mono_right _ hcode44)))
      rw [hrb15_rsp]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ P ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono hctx3 (X86.sepConj_mono hdupTls
        (X86.sepConj_mono hdupDit (X86.sepConj_mono_left _ hCallPre)))) ?_
      sep_perm
    rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rb16 => ?_
    rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun ⟨hRsp16, hPres16⟩ => ?_
    -- Extract `rb16.readReg64 .rax = bufLen` from call postcondition.
    have hPost16 : ∀ {R : X86.SepProp},
        ((writeStderrGenericFnSpec bufPtr bufLen P Q writeStackNeed tls).spec.post
          (readCallConvArgs sysv6Cc rb15) (readCallConvRets sysv6Cc rb16) ∗ R) ⊢
        (⌜rb16.readReg64 .rax = bufLen⌝ ∗ Q ∗ R) := by
      intro R
      dsimp only [writeStderrGenericFnSpec]
      simp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ⌜([Val.int .w64 (rb16.readReg64 .rax)] : List Val) = [.int .w64 bufLen]⌝ ∗ Q ∗ R) ?_
      refine X86.pure_sepConj_elim_left fun hEq => ?_
      have hRax : rb16.readReg64 .rax = bufLen := by simpa using hEq
      exact X86.pure_sepConj_intro_left hRax X86.Entails.rfl
    refine X86.Reaches.mono_pre
      (P' := ⌜rb16.readReg64 .rax = bufLen⌝ ∗ ctx ∗ Q ∗ X86.regsOwn rb16 ∗ X86.stackBytes sp (cap - 72) ∗
        X86.codeAt base linkedBytes ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit sp 24)
      (by
        rw [hrb15_rsp]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (writeStderrGenericFnSpec bufPtr bufLen P Q writeStackNeed tls).spec.post
            (readCallConvArgs sysv6Cc rb15) (readCallConvRets sysv6Cc rb16) ∗
          (X86.regsOwn rb16 ∗ X86.stackBytes sp (cap - 72) ∗
            ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
            X86.retSlot rsp0 retAddr ∗
            X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
            X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
            X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
            X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
            X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
            X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
            X86.ptsToUninit sp 24)) (X86.Entails.trans hPost16 (by sep_perm))) ?_
    refine X86.Reaches.pure_left fun hrb16_rax => ?_
    obtain ⟨_, _, _, _, hPres16_r14, _⟩ := hPres16.sysv_gprs lookup_sysv6Cc
    have hrb16_rsp : rb16.readReg64 .rsp = sp := by rw [hRsp16]; exact hrb15_rsp
    have hrb16_r14 : rb16.readReg64 .r14 = bufLen := by
      rw [hPres16_r14]
      dsimp only [rb15, rb14, rb13]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hrb12_r14
    have hrb16_df : rb16.rflags.df = false := by
      rw [hPres16.df_eq]
      dsimp only [rb15, rb14, rb13]; rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64]; exact hrb12_df
    -- +0x46 (4B): cmp rax, -1
    dsimp only [List.length]; rw [show base + 0x44#64 + BitVec.ofNat 64 2 = base + 0x46#64 by bv_omega]
    have hs18 := step_cmp64_imm (cfg := runCfg) (pc := base + 0x46#64)
      (imm := 0xffffffffffffffff#64)
      (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (lhs := .rax) (rb := rb16)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x46 [0x48#8, 0x83#8, 0xf8#8, 0xff#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs18 ?_)
    let rb17 := rb16.setRFlags
      (X86.computeSub .Q64 (rb16.readReg64 .rax) 0xffffffffffffffff#64 false rb16.rflags.df).2
    -- +0x4a (2B): je +0x70 (not taken: bufLen ≠ -1)
    dsimp only [List.length]; rw [show base + 0x46#64 + BitVec.ofNat 64 4 = base + 0x4a#64 by bv_omega]
    have hs19 := step_jcc_rel (cfg := runCfg) (pc := base + 0x4a#64) (disp := 0x24#64)
      (bs := [0x74#8, 0x24#8]) (cc := .e) (rb := rb17)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x4a [0x74#8, 0x24#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs19 ?_)
    dsimp only [List.length]; have hpc20 : (if X86.evalCond .e rb17.rflags then
        base + 0x4a#64 + BitVec.ofNat 64 2 + 0x24#64
      else base + 0x4a#64 + BitVec.ofNat 64 2) =
        base + 0x4c#64 := by
      have hzf : rb17.rflags.zf = false := by
        show (X86.computeSub .Q64 (rb16.readReg64 .rax) 0xffffffffffffffff#64 false rb16.rflags.df).2.zf = false
        rw [hrb16_rax, computeSub_q64_zf]; simp [hLen]
      simp only [X86.evalCond, hzf, Bool.false_eq_true, ↓reduceIte]; bv_omega
    rw [hpc20]
    -- +0x4c (3B): test rax, rax
    have hs20 := step_test64_self (cfg := runCfg) (pc := base + 0x4c#64)
      (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb17)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x4c [0x48#8, 0x85#8, 0xc0#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs20 ?_)
    refine reaches_agree_elim fun rb18 hAg18 => ?_
    have hrb18_rax : rb18.readReg64 .rax = bufLen := by
      rw [agreeExcept_af_gpr hAg18 .rax]; dsimp only [rb17]; rw [readReg64_setRFlags]; exact hrb16_rax
    have hrb18_r14 : rb18.readReg64 .r14 = bufLen := by
      rw [agreeExcept_af_gpr hAg18 .r14]; dsimp only [rb17]; rw [readReg64_setRFlags]; exact hrb16_r14
    have hrb18_rsp : rb18.readReg64 .rsp = sp := by
      rw [agreeExcept_af_gpr hAg18 .rsp]; dsimp only [rb17]; rw [readReg64_setRFlags]; exact hrb16_rsp
    have hrb18_df : rb18.rflags.df = false := by
      rw [agreeExcept_af_df hAg18]
      show (X86.computeLogicFlags .Q64 (rb17.readReg64 .rax) rb17.rflags.df).1.df = false
      rw [computeLogicFlags_df]
      show (X86.computeSub .Q64 (rb16.readReg64 .rax) 0xffffffffffffffff#64 false rb16.rflags.df).2.df = false
      rw [computeSub_q64_df, hrb16_df]
    have hrb18_zf : rb18.rflags.zf = false := by
      rw [agreeExcept_af_zf hAg18]
      show (X86.computeLogicFlags .Q64 (rb17.readReg64 .rax) rb17.rflags.df).1.zf = false
      rw [show rb17.readReg64 .rax = bufLen by dsimp only [rb17]; rw [readReg64_setRFlags]; exact hrb16_rax,
          computeLogicFlags_q64_zf]
      simp [hZero]
    -- +0x4f (6B): je +0xdc (not taken: bufLen ≠ 0)
    dsimp only [List.length]; rw [show base + 0x4c#64 + BitVec.ofNat 64 3 = base + 0x4f#64 by bv_omega]
    have hs21 := step_jcc_rel (cfg := runCfg) (pc := base + 0x4f#64) (disp := 0x87#64)
      (bs := [0x0f#8, 0x84#8, 0x87#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb18)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x4f [0x0f#8, 0x84#8, 0x87#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs21 ?_)
    dsimp only [List.length]; have hpc22 : (if X86.evalCond .e rb18.rflags then
        base + 0x4f#64 + BitVec.ofNat 64 6 + 0x87#64
      else base + 0x4f#64 + BitVec.ofNat 64 6) =
        base + 0x55#64 := by
      simp only [X86.evalCond, hrb18_zf, Bool.false_eq_true, ↓reduceIte]; bv_omega
    rw [hpc22]
    -- +0x55 (3B): mov rcx, r14
    have hs22 := step_mov64_reg (cfg := runCfg) (pc := base + 0x55#64)
      (bs := [0x4c#8, 0x89#8, 0xf1#8]) (dst := .rcx) (src := .r14) (rb := rb18)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x55 [0x4c#8, 0x89#8, 0xf1#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs22 ?_)
    let rb19 := rb18.writeReg64 .rcx (rb18.readReg64 .r14)
    -- +0x58 (3B): sub rcx, rax (rcx = bufLen - bufLen = 0, cf = false)
    dsimp only [List.length]; rw [show base + 0x55#64 + BitVec.ofNat 64 3 = base + 0x58#64 by bv_omega]
    have hs23 := step_sub64_reg (cfg := runCfg) (pc := base + 0x58#64)
      (bs := [0x48#8, 0x29#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rb19)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x58 [0x48#8, 0x29#8, 0xc1#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs23 ?_)
    let rb20 := (rb19.writeReg64 .rcx (rb19.readReg64 .rcx - rb19.readReg64 .rax)).setRFlags
      (X86.computeSub .Q64 (rb19.readReg64 .rcx) (rb19.readReg64 .rax) false rb19.rflags.df).2
    have hrb20_rcx : rb20.readReg64 .rcx = 0#64 := by
      dsimp only [rb20, rb19]
      rw [readReg64_setRFlags, readReg64_writeReg64_eq, readReg64_writeReg64_eq,
          readReg64_writeReg64_ne _ (by decide), hrb18_r14, hrb18_rax]; bv_omega
    have hrb20_cf : rb20.rflags.cf = false := by
      dsimp only [rb20, rb19]
      rw [readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide), hrb18_r14, hrb18_rax]
      exact computeSub_q64_cf_self bufLen _
    have hrb20_df : rb20.rflags.df = false := by
      dsimp only [rb20, rb19]
      rw [rflags_writeReg64]
      show (X86.computeSub .Q64 _ _ false rb18.rflags.df).2.df = false
      rw [computeSub_q64_df, hrb18_df]
    -- +0x5b (6B): jb +0xea (not taken: cf = false)
    dsimp only [List.length]; rw [show base + 0x58#64 + BitVec.ofNat 64 3 = base + 0x5b#64 by bv_omega]
    have hs24 := step_jcc_rel (cfg := runCfg) (pc := base + 0x5b#64) (disp := 0x89#64)
      (bs := [0x0f#8, 0x82#8, 0x89#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .b) (rb := rb20)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x5b [0x0f#8, 0x82#8, 0x89#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs24 ?_)
    dsimp only [List.length]; have hpc25 : (if X86.evalCond .b rb20.rflags then
        base + 0x5b#64 + BitVec.ofNat 64 6 + 0x89#64
      else base + 0x5b#64 + BitVec.ofNat 64 6) =
        base + 0x61#64 := by
      simp only [X86.evalCond, hrb20_cf, Bool.false_eq_true, ↓reduceIte]; bv_omega
    rw [hpc25]
    -- +0x61 (3B): add r12, rax
    have hs25 := step_add64_reg (cfg := runCfg) (pc := base + 0x61#64)
      (bs := [0x49#8, 0x01#8, 0xc4#8]) (dst := .r12) (src := .rax) (rb := rb20)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x61 [0x49#8, 0x01#8, 0xc4#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs25 ?_)
    let rb21 := (rb20.writeReg64 .r12 (rb20.readReg64 .r12 + rb20.readReg64 .rax)).setRFlags
      (X86.computeAdd .Q64 (rb20.readReg64 .r12) (rb20.readReg64 .rax) false rb20.rflags.df).2
    -- +0x64 (3B): mov r14, rcx
    dsimp only [List.length]; rw [show base + 0x61#64 + BitVec.ofNat 64 3 = base + 0x64#64 by bv_omega]
    have hs26 := step_mov64_reg (cfg := runCfg) (pc := base + 0x64#64)
      (bs := [0x49#8, 0x89#8, 0xce#8]) (dst := .r14) (src := .rcx) (rb := rb21)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x64 [0x49#8, 0x89#8, 0xce#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs26 ?_)
    let rb22 := rb21.writeReg64 .r14 (rb21.readReg64 .rcx)
    -- +0x67 (2B): jmp +0x30
    dsimp only [List.length]; rw [show base + 0x64#64 + BitVec.ofNat 64 3 = base + 0x67#64 by bv_omega]
    have hs27 := step_jmp_rel (cfg := runCfg) (pc := base + 0x67#64) (disp := -0x39#64)
      (bs := [0xeb#8, 0xc7#8]) (rb := rb22)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x67 [0xeb#8, 0xc7#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs27 ?_)
    -- +0x30 (3B): test r14, r14 (r14 = 0 -> zf = true)
    dsimp only [List.length]; rw [show base + 0x67#64 + BitVec.ofNat 64 2 + -0x39#64 = base + 0x30#64 by bv_omega]
    have hs28 := step_test64_self (cfg := runCfg) (pc := base + 0x30#64)
      (bs := [0x4d#8, 0x85#8, 0xf6#8]) (r := .r14) (rb := rb22)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x30 [0x4d#8, 0x85#8, 0xf6#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs28 ?_)
    refine reaches_agree_elim fun rb23 hAg23 => ?_
    have hrb23_rsp : rb23.readReg64 .rsp = sp := by
      rw [agreeExcept_af_gpr hAg23 .rsp]
      dsimp only [rb22, rb21, rb20, rb19]
      repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])
      exact hrb18_rsp
    have hrb23_df : rb23.rflags.df = false := by
      rw [agreeExcept_af_df hAg23]
      show (X86.computeLogicFlags .Q64 (rb22.readReg64 .r14) rb22.rflags.df).1.df = false
      rw [computeLogicFlags_df]
      dsimp only [rb22]; rw [rflags_writeReg64]
      show (X86.computeAdd .Q64 (rb20.readReg64 .r12) (rb20.readReg64 .rax) false rb20.rflags.df).2.df = false
      rw [computeAdd_q64_df, hrb20_df]
    have hrb23_zf : rb23.rflags.zf = true := by
      rw [agreeExcept_af_zf hAg23]
      show (X86.computeLogicFlags .Q64 (rb22.readReg64 .r14) rb22.rflags.df).1.zf = true
      have hr14 : rb22.readReg64 .r14 = 0#64 := by
        dsimp only [rb22, rb21]
        rw [readReg64_writeReg64_eq, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
        exact hrb20_rcx
      rw [hr14, computeLogicFlags_q64_zf]; rfl
    -- +0x33 (6B): je +0xcb (taken!)
    dsimp only [List.length]; rw [show base + 0x30#64 + BitVec.ofNat 64 3 = base + 0x33#64 by bv_omega]
    have hs29 := step_jcc_rel (cfg := runCfg) (pc := base + 0x33#64) (disp := 0x92#64)
      (bs := [0x0f#8, 0x84#8, 0x92#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb23)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x33 [0x0f#8, 0x84#8, 0x92#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs29 ?_)
    dsimp only [List.length]; have hpcEpi : (if X86.evalCond .e rb23.rflags then
        base + 0x33#64 + BitVec.ofNat 64 6 + 0x92#64
      else base + 0x33#64 + BitVec.ofNat 64 6) =
        base + 0xcb#64 := by
      simp only [X86.evalCond, hrb23_zf, ↓reduceIte]; bv_omega
    rw [hpcEpi]
    have hEpi := unixStderr_epilogue (runCfg := runCfg) (pl := pl) (ctx := ctx) (Q := Q)
      (rb0 := rb0) (rbCur := rb23) (retAddr := retAddr) (cap := cap)
      hCode hNoExt (by omega) hCap264 hrb23_rsp hrb23_df hDf0
    refine reaches_conseq ?_ (fun _ => X86.Entails.rfl) hEpi
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.codeAt base linkedBytes ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased) ∗
      (ctx ∗ X86.regsOwn rb23 ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit sp 24 ∗ X86.stackBytes sp (cap - 72) ∗ Q)) ?_
    exact X86.sepConj_elim_right _ _

/-! ## 4. Atom 8: `stderrRefWriteAll` (`<&Stderr as std::io::Write>::write_all`) -/

set_option maxHeartbeats 800000 in
/-- Shared lock-acquire, `unixStderrWriteAll` call, lock-release, and epilogue tail
    (`+0x84..+0x105`) of `stderrRefWriteAllAtom`. -/
private theorem stderrRef_lock_call_unlock {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx P Q : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 rbCur : X86Regs} {retAddr lockPtr bufPtr bufLen tid tp : BitVec 64}
    {cap writeStackNeed : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCap : 128 + writeStackNeed ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hRspGe40 : 40 ≤ (rb0.readReg64 .rsp).toNat)
    (hSpGe8 : 8 ≤ (rb0.readReg64 .rsp - 40#64).toNat)
    (hAlign0 : X86.rspAlignedEntry (rb0.readReg64 .rsp))
    (hRsp : rbCur.readReg64 .rsp = rb0.readReg64 .rsp - 40#64)
    (hRbx : rbCur.readReg64 .rbx = lockPtr)
    (hR12 : rbCur.readReg64 .r12 = tid)
    (hR13 : rbCur.readReg64 .r13 = rb0.readReg64 .r13)
    (hR14 : rbCur.readReg64 .r14 = bufLen)
    (hR15 : rbCur.readReg64 .r15 = bufPtr)
    (hDf : rbCur.rflags.df = false) (hDf0 : rb0.rflags.df = false)
    (hUnix : FnSpecAt runCfg (pl.atomAddr unixStderrWriteAllAtom.id) ctx
      (unixStderrWriteAllFnSpec bufPtr bufLen P Q writeStackNeed (some tp))) :
    let base := pl.atomAddr stderrRefWriteAllAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let sp := rsp0 - 40#64
    X86.Reaches runCfg (base + 0x84#64)
      (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rbCur ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
        X86.stackBytes sp (cap - 40) ∗
        StderrLockUnlocked lockPtr ∗ P)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
          StderrLockUnlocked lockPtr ∗ Q) := by
  intro base rsp0 sp
  have hcode : ∀ (off : Nat) (bs : List (BitVec 8)),
      sliceHasNoReloc stderrRefWriteAllAtom.relocs off bs.length = true →
      (stderrRefWriteAllAtom.bytes.drop off).take bs.length = bs →
      off + bs.length ≤ stderrRefWriteAllAtom.bytes.length →
      ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs :=
    fun off bs hno hsl hlen => X86.Entails.trans hCode (codeAtomLoaded_slice_bytes off bs hno hsl hlen)
  dsimp only [StderrLockUnlocked]
  -- +0x84 (5B): mov ecx, 1
  have hs1 := step_mov32_imm (cfg := runCfg) (pc := base + 0x84#64) (v := 1#64)
    (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rbCur)
    (hNoExt _) (by decide) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x84 [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs1 ?_)
  let rb1 := rbCur.writeReg64 .rcx 1#64
  -- +0x89 (2B): xor eax, eax
  dsimp only [List.length]; rw [show base + 0x84#64 + BitVec.ofNat 64 5 = base + 0x89#64 by bv_omega]
  have hs2 := step_xor32_self (cfg := runCfg) (pc := base + 0x89#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb1)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x89 [0x31#8, 0xc0#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs2 ?_)
  refine reaches_agree_elim fun rb2 hAg2 => ?_
  have hrb2_rax : rb2.readReg64 .rax = 0#64 := by
    rw [agreeExcept_af_gpr hAg2 .rax, readReg64_setRFlags, readReg64_writeReg64_eq]
  have hrb2_rcx : rb2.readReg64 .rcx = 1#64 := by
    rw [agreeExcept_af_gpr hAg2 .rcx, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb1]; rw [readReg64_writeReg64_eq]
  have hrb2_rbx : rb2.readReg64 .rbx = lockPtr := by
    rw [agreeExcept_af_gpr hAg2 .rbx, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide)]; exact hRbx
  have hrb2_r12 : rb2.readReg64 .r12 = tid := by
    rw [agreeExcept_af_gpr hAg2 .r12, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide)]; exact hR12
  have hrb2_r13 : rb2.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [agreeExcept_af_gpr hAg2 .r13, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide)]; exact hR13
  have hrb2_r14 : rb2.readReg64 .r14 = bufLen := by
    rw [agreeExcept_af_gpr hAg2 .r14, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide)]; exact hR14
  have hrb2_r15 : rb2.readReg64 .r15 = bufPtr := by
    rw [agreeExcept_af_gpr hAg2 .r15, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide)]; exact hR15
  have hrb2_rsp : rb2.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg2 .rsp, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide)]; exact hRsp
  have hrb2_df : rb2.rflags.df = false := by
    rw [agreeExcept_af_df hAg2]
    show (X86.computeLogicFlags .D32 0#64 rb1.rflags.df).1.df = false
    rw [computeLogicFlags_df]; dsimp only [rb1]; rw [rflags_writeReg64]; exact hDf
  -- +0x8b (5B): lock cmpxchg [rbx + 8], ecx (0 -> 1, zf = true)
  dsimp only [List.length]; rw [show base + 0x89#64 + BitVec.ofNat 64 2 = base + 0x8b#64 by bv_omega]
  have hs3 := step_lock_cmpxchg32_baseDisp_eq (cfg := runCfg) (pc := base + 0x8b#64)
    (disp := 8#64) (vOld := 0#32)
    (bs := [0xf0#8, 0x0f#8, 0xb1#8, 0x4b#8, 0x08#8]) (base := .rbx) (src := .rcx) (rb := rb2)
    (hNoExt _) (by decide) (by decide) (by decide) (by rw [hrb2_rax]; rfl)
  dsimp only at hs3
  rw [hrb2_rbx, show (rb2.readReg64 .rcx).truncate 32 = 1#32 by rw [hrb2_rcx]; rfl] at hs3
  refine (step_in_ctx (hcode 0x8b [0xf0#8, 0x0f#8, 0xb1#8, 0x4b#8, 0x08#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs3 ?_)
  let rb3 := rb2.setRFlags (X86.computeSub .D32 ((0#32).zeroExtend 64) ((0#32).zeroExtend 64) false rb2.rflags.df).2
  have hrb3_zf : rb3.rflags.zf = true := by
    show (X86.computeSub .D32 ((0#32).zeroExtend 64) ((0#32).zeroExtend 64) false rb2.rflags.df).2.zf = true
    cases rb2.rflags.df <;> decide
  -- +0x90 (6B): jne +0x133 (not taken: zf = true)
  dsimp only [List.length]; rw [show base + 0x8b#64 + BitVec.ofNat 64 5 = base + 0x90#64 by bv_omega]
  have hs4 := step_jcc_rel (cfg := runCfg) (pc := base + 0x90#64) (disp := 0x9d#64)
    (bs := [0x0f#8, 0x85#8, 0x9d#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .ne) (rb := rb3)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x90 [0x0f#8, 0x85#8, 0x9d#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs4 ?_)
  dsimp only [List.length]; have hpc5 : (if X86.evalCond .ne rb3.rflags then
      base + 0x90#64 + BitVec.ofNat 64 6 + 0x9d#64
    else base + 0x90#64 + BitVec.ofNat 64 6) =
      base + 0x96#64 := by
    simp only [X86.evalCond, hrb3_zf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
  rw [hpc5]
  -- +0x96 (3B): mov [rbx], r12
  have hs5 := step_store64_reg_ptsTo (cfg := runCfg) (pc := base + 0x96#64) (disp := 0#64)
    (bs := [0x4c#8, 0x89#8, 0x23#8]) (base := .rbx) (src := .r12) (rb := rb3)
    (vOld := 0#64) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs5
  rw [show rb3.readReg64 .rbx + 0#64 = lockPtr by dsimp only [rb3]; rw [readReg64_setRFlags, hrb2_rbx]; bv_omega,
      show rb3.readReg64 .r12 = tid by dsimp only [rb3]; rw [readReg64_setRFlags]; exact hrb2_r12] at hs5
  refine (step_in_ctx (hcode 0x96 [0x4c#8, 0x89#8, 0x23#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs5 ?_)
  -- +0x99 (7B): movl [rbx + 0xc], 1
  dsimp only [List.length]; rw [show base + 0x96#64 + BitVec.ofNat 64 3 = base + 0x99#64 by bv_omega]
  have hs6 := step_store32_imm_ptsTo (cfg := runCfg) (pc := base + 0x99#64) (disp := 12#64)
    (v := 1#64) (vOld := 0#32)
    (bs := [0xc7#8, 0x43#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rbx) (rb := rb3)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs6
  rw [show rb3.readReg64 .rbx + 12#64 = lockPtr + 12#64 by dsimp only [rb3]; rw [readReg64_setRFlags, hrb2_rbx]] at hs6
  refine (step_in_ctx (hcode 0x99 [0xc7#8, 0x43#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs6 ?_)
  -- +0xa0 (5B): cmpq [rbx + 0x10], 0
  dsimp only [List.length]; rw [show base + 0x99#64 + BitVec.ofNat 64 7 = base + 0xa0#64 by bv_omega]
  have hs7 := step_cmp64_mem_imm (cfg := runCfg) (pc := base + 0xa0#64) (disp := 16#64) (imm := 0#64)
    (bs := [0x48#8, 0x83#8, 0x7b#8, 0x10#8, 0x00#8]) (base := .rbx) (rb := rb3)
    (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs7
  rw [show rb3.readReg64 .rbx + 16#64 = lockPtr + 16#64 by dsimp only [rb3]; rw [readReg64_setRFlags, hrb2_rbx]] at hs7
  refine (step_in_ctx (hcode 0xa0 [0x48#8, 0x83#8, 0x7b#8, 0x10#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs7 ?_)
  let rb4 := rb3.setRFlags (X86.computeSub .Q64 0#64 0#64 false rb3.rflags.df).2
  have hrb4_zf : rb4.rflags.zf = true := by
    show (X86.computeSub .Q64 0#64 0#64 false rb3.rflags.df).2.zf = true
    rw [computeSub_q64_zf]; rfl
  -- +0xa5 (2B): jne +0x10b (not taken: zf = true)
  dsimp only [List.length]; rw [show base + 0xa0#64 + BitVec.ofNat 64 5 = base + 0xa5#64 by bv_omega]
  have hs8 := step_jcc_rel (cfg := runCfg) (pc := base + 0xa5#64) (disp := 0x64#64)
    (bs := [0x75#8, 0x64#8]) (cc := .ne) (rb := rb4)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xa5 [0x75#8, 0x64#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs8 ?_)
  dsimp only [List.length]; have hpc9 : (if X86.evalCond .ne rb4.rflags then
      base + 0xa5#64 + BitVec.ofNat 64 2 + 0x64#64
    else base + 0xa5#64 + BitVec.ofNat 64 2) =
      base + 0xa7#64 := by
    simp only [X86.evalCond, hrb4_zf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
  rw [hpc9]
  -- +0xa7 (8B): movq [rbx + 0x10], -1
  have hs9 := step_store64_imm_ptsTo (cfg := runCfg) (pc := base + 0xa7#64) (disp := 16#64)
    (vOld := 0#64) (v := 0xffffffffffffffff#64)
    (bs := [0x48#8, 0xc7#8, 0x43#8, 0x10#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8]) (base := .rbx) (rb := rb4)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs9
  rw [show rb4.readReg64 .rbx + 16#64 = lockPtr + 16#64 by
    dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_setRFlags, hrb2_rbx]] at hs9
  refine (step_in_ctx (hcode 0xa7 [0x48#8, 0xc7#8, 0x43#8, 0x10#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs9 ?_)
  -- +0xaf (3B): mov rsi, r15
  dsimp only [List.length]; rw [show base + 0xa7#64 + BitVec.ofNat 64 8 = base + 0xaf#64 by bv_omega]
  have hs10 := step_mov64_reg (cfg := runCfg) (pc := base + 0xaf#64)
    (bs := [0x4c#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .r15) (rb := rb4)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xaf [0x4c#8, 0x89#8, 0xfe#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs10 ?_)
  let rb5 := rb4.writeReg64 .rsi (rb4.readReg64 .r15)
  -- +0xb2 (3B): mov rdx, r14
  dsimp only [List.length]; rw [show base + 0xaf#64 + BitVec.ofNat 64 3 = base + 0xb2#64 by bv_omega]
  have hs11 := step_mov64_reg (cfg := runCfg) (pc := base + 0xb2#64)
    (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14) (rb := rb5)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xb2 [0x4c#8, 0x89#8, 0xf2#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs11 ?_)
  let rb6 := rb5.writeReg64 .rdx (rb5.readReg64 .r14)
  -- +0xb5 (5B): call unixStderrWriteAll (reloc at 0xb6 = 182)
  dsimp only [List.length]; rw [show base + 0xb2#64 + BitVec.ofNat 64 3 = base + 0xb5#64 by bv_omega]
  let rCall : RelocSite :=
    { offset := 182, kind := .plt32, target := .atom unixStderrWriteAllAtom.id 0, addend := -4 }
  have hCallRel : CodeAtomLoaded stderrRefWriteAllAtom pl ⊢
      ⌜base + 0xb5#64 + 5#64 +
        (X86.Obj.relocWord32 .plt32 (base + 0xb5#64 + 1#64)
          (pl.codeTargetBase rCall.target) (-4)).signExtend 64 =
        pl.codeTargetBase rCall.target⌝ ∗
      X86.codeAt (base + 0xb5#64)
        (0xe8#8 :: X86.Obj.leBytes32 (X86.Obj.relocWord32 .plt32 (base + 0xb5#64 + 1#64)
          (pl.codeTargetBase rCall.target) (-4))) :=
    codeAtomLoaded_call_plt32 (atom := stderrRefWriteAllAtom) (pl := pl) (off := 0xb5) (r := rCall)
      (hmem := by decide +kernel) (hoff := rfl) (hkind := rfl) (hadd := rfl)
      (hnotTls := by unfold notTlsPaired; decide +kernel)
      (hno0 := by decide +kernel) (hop := by decide +kernel) (hlen := by decide +kernel)
  let dispCall := X86.Obj.relocWord32 .plt32 (base + 0xb5#64 + 1#64)
    (pl.atomAddr unixStderrWriteAllAtom.id) (-4)
  refine X86.Reaches.mono_pre
    (P' := ⌜base + 0xb5#64 + 5#64 + dispCall.signExtend 64 = pl.atomAddr unixStderrWriteAllAtom.id⌝ ∗
      X86.codeAt (base + 0xb5#64) (0xe8#8 :: X86.Obj.leBytes32 dispCall) ∗
      ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
      X86.regsOwn rb6 ∗ X86.retSlot rsp0 retAddr ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
      X86.stackBytes sp (cap - 40) ∗
      X86.ptsToU64 lockPtr .full tid ∗ X86.ptsToU32 (lockPtr + 8#64) .full 1#32 ∗
      X86.ptsToU32 (lockPtr + 12#64) .full 1#32 ∗
      X86.ptsToU64 (lockPtr + 16#64) .full 0xffffffffffffffff#64 ∗ P)
    (by
      have hdup := X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
        (X86.sepConj_mono_left _ (X86.Entails.trans hCode hCallRel))
      have hTgtEq : pl.codeTargetBase rCall.target = pl.atomAddr unixStderrWriteAllAtom.id := by
        simp only [rCall, LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget,
          LinkPlacement.targetBase, Bool.false_eq_true, ↓reduceIte]; bv_omega
      rw [hTgtEq] at hdup
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun hCallTgt => ?_
  have hrb6_rsp : rb6.readReg64 .rsp = sp := by
    dsimp only [rb6, rb5, rb4, rb3]
    repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])
    exact hrb2_rsp
  have hrb6_df : rb6.rflags.df = false := by
    dsimp only [rb6, rb5]; repeat rw [rflags_writeReg64]
    show (X86.computeSub .Q64 0#64 0#64 false rb3.rflags.df).2.df = false
    rw [computeSub_q64_df]
    show (X86.computeSub .D32 ((0#32).zeroExtend 64) ((0#32).zeroExtend 64) false rb2.rflags.df).2.df = false
    rw [computeSub_d32_df, hrb2_df]
  have hSpAlign : X86.rspAligned16 (rb6.readReg64 .rsp) := by
    rw [hrb6_rsp]
    exact X86.rspAlignedEntry_sub_frame hAlign0 (by decide) hRspGe40
  have hCallStep := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + 0xb5#64)
    (bs := 0xe8#8 :: X86.Obj.leBytes32 dispCall) (disp := dispCall.signExtend 64)
    (ctx := ctx) (fnSpec := unixStderrWriteAllFnSpec bufPtr bufLen P Q writeStackNeed (some tp))
    (rb := rb6) (cap := cap - 40)
    (hext := hNoExt _) (hpos := by simp [X86.Obj.leBytes32]) (hle15 := by simp [X86.Obj.leBytes32])
    (hdec := by
      have hlen : (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 := by simp [X86.Obj.leBytes32]
      rw [hlen]; exact decode_call_rel_leBytes32 dispCall)
    (hNoRsp := by simp [unixStderrWriteAllFnSpec, sysv6Cc, mkX86Cc]) (hAlign := hSpAlign)
    (hRspGe := by rw [hrb6_rsp]; exact hSpGe8)
    (hDf := hrb6_df)
    (hCap := by dsimp only [unixStderrWriteAllFnSpec]; omega)
    (hCallee := by
      have hlen : (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 := by simp [X86.Obj.leBytes32]
      rw [hlen, show BitVec.ofNat 64 5 = 5#64 from rfl, hCallTgt]
      exact hUnix)
  dsimp only at hCallStep
  have hCallPre : P ⊢ (unixStderrWriteAllFnSpec bufPtr bufLen P Q writeStackNeed (some tp)).spec.pre
      (readCallConvArgs sysv6Cc rb6) := by
    dsimp only [unixStderrWriteAllFnSpec]
    simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    have hsi : rb6.readReg64 .rsi = bufPtr := by
      dsimp only [rb6, rb5, rb4, rb3]
      repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
      exact hrb2_r15
    have hdx : rb6.readReg64 .rdx = bufLen := by
      dsimp only [rb6, rb5, rb4, rb3]
      repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
      exact hrb2_r14
    exact X86.pure_sepConj_intro_left ⟨hsi, hdx⟩ X86.Entails.rfl
  have hCallFramed := X86.Reaches.frame
    (ctx ∗ X86.retSlot rsp0 retAddr ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 lockPtr .full tid ∗ X86.ptsToU32 (lockPtr + 8#64) .full 1#32 ∗
      X86.ptsToU32 (lockPtr + 12#64) .full 1#32 ∗
      X86.ptsToU64 (lockPtr + 16#64) .full 0xffffffffffffffff#64)
    hCallStep
  refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hCallFramed) ?_
  · rw [hrb6_rsp]
    have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ P ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono hdup (X86.sepConj_mono_left _ hCallPre)) ?_
    sep_perm
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rb7 => ?_
  rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun ⟨hRsp7, hPres7⟩ => ?_
  -- Extract `rb7.readReg64 .rax = 0#64` from call postcondition.
  have hPost7 : ∀ {R : X86.SepProp},
      ((unixStderrWriteAllFnSpec bufPtr bufLen P Q writeStackNeed (some tp)).spec.post
        (readCallConvArgs sysv6Cc rb6) (readCallConvRets sysv6Cc rb7) ∗ R) ⊢
      (⌜rb7.readReg64 .rax = 0#64⌝ ∗ Q ∗ R) := by
    intro R
    dsimp only [unixStderrWriteAllFnSpec]
    simp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜([Val.int .w64 (rb7.readReg64 .rax)] : List Val) = [.int .w64 0#64]⌝ ∗ Q ∗ R) ?_
    refine X86.pure_sepConj_elim_left fun hEq => ?_
    have hRax : rb7.readReg64 .rax = 0#64 := by simpa using hEq
    exact X86.pure_sepConj_intro_left hRax X86.Entails.rfl
  refine X86.Reaches.mono_pre
    (P' := ⌜rb7.readReg64 .rax = 0#64⌝ ∗ ctx ∗ Q ∗ X86.regsOwn rb7 ∗ X86.stackBytes sp (cap - 40) ∗
      X86.retSlot rsp0 retAddr ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 lockPtr .full tid ∗ X86.ptsToU32 (lockPtr + 8#64) .full 1#32 ∗
      X86.ptsToU32 (lockPtr + 12#64) .full 1#32 ∗
      X86.ptsToU64 (lockPtr + 16#64) .full 0xffffffffffffffff#64)
    (by
      rw [hrb6_rsp]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (unixStderrWriteAllFnSpec bufPtr bufLen P Q writeStackNeed (some tp)).spec.post
          (readCallConvArgs sysv6Cc rb6) (readCallConvRets sysv6Cc rb7) ∗ _)
        (X86.Entails.trans hPost7 (by sep_perm))) ?_
  refine X86.Reaches.pure_left fun hrb7_rax => ?_
  obtain ⟨hPres7_rbx, _, _, hPres7_r13, _, _⟩ := hPres7.sysv_gprs lookup_sysv6Cc
  have hrb7_rsp : rb7.readReg64 .rsp = sp := by rw [hRsp7]; exact hrb6_rsp
  have hrb7_rbx : rb7.readReg64 .rbx = lockPtr := by
    rw [hPres7_rbx]; dsimp only [rb6, rb5, rb4, rb3]
    repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])
    exact hrb2_rbx
  have hrb7_r13 : rb7.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hPres7_r13]; dsimp only [rb6, rb5, rb4, rb3]
    repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])
    exact hrb2_r13
  have hrb7_df : rb7.rflags.df = false := hPres7.df_eq.trans hrb6_df
  -- +0xba (3B): test rax, rax (rax = 0 -> zf = true)
  have hpc13 : base + 0xb5#64 + BitVec.ofNat 64 (0xe8#8 :: X86.Obj.leBytes32 dispCall).length =
      base + 0xba#64 := by
    have hlen : (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 := by simp [X86.Obj.leBytes32]
    rw [hlen]; bv_omega
  rw [hpc13]
  have hs13 := step_test64_self (cfg := runCfg) (pc := base + 0xba#64)
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb7)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xba [0x48#8, 0x85#8, 0xc0#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs13 ?_)
  refine reaches_agree_elim fun rb8 hAg8 => ?_
  have hrb8_rsp : rb8.readReg64 .rsp = sp := by rw [agreeExcept_af_gpr hAg8 .rsp]; exact hrb7_rsp
  have hrb8_rbx : rb8.readReg64 .rbx = lockPtr := by rw [agreeExcept_af_gpr hAg8 .rbx]; exact hrb7_rbx
  have hrb8_r13 : rb8.readReg64 .r13 = rb0.readReg64 .r13 := by rw [agreeExcept_af_gpr hAg8 .r13]; exact hrb7_r13
  have hrb8_df : rb8.rflags.df = false := by rw [agreeExcept_af_df hAg8]; exact hrb7_df
  have hrb8_zf : rb8.rflags.zf = true := by
    rw [agreeExcept_af_zf hAg8]
    show (X86.computeLogicFlags .Q64 (rb7.readReg64 .rax) rb7.rflags.df).1.zf = true
    rw [hrb7_rax, computeLogicFlags_q64_zf]; rfl
  -- +0xbd (2B): je +0xe1 (taken!)
  dsimp only [List.length]; rw [show base + 0xba#64 + BitVec.ofNat 64 3 = base + 0xbd#64 by bv_omega]
  have hs14 := step_jcc_rel (cfg := runCfg) (pc := base + 0xbd#64) (disp := 0x22#64)
    (bs := [0x74#8, 0x22#8]) (cc := .e) (rb := rb8)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xbd [0x74#8, 0x22#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs14 ?_)
  dsimp only [List.length]; have hpc15 : (if X86.evalCond .e rb8.rflags then
      base + 0xbd#64 + BitVec.ofNat 64 2 + 0x22#64
    else base + 0xbd#64 + BitVec.ofNat 64 2) =
      base + 0xe1#64 := by
    simp only [X86.evalCond, hrb8_zf, ↓reduceIte]; bv_omega
  rw [hpc15]
  -- +0xe1 (2B): xor eax, eax
  have hs15 := step_xor32_self (cfg := runCfg) (pc := base + 0xe1#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb8)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xe1 [0x31#8, 0xc0#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs15 ?_)
  refine reaches_agree_elim fun rb9 hAg9 => ?_
  have hrb9_rax : rb9.readReg64 .rax = 0#64 := by rw [agreeExcept_af_gpr hAg9 .rax]; rfl
  have hrb9_rbx : rb9.readReg64 .rbx = lockPtr := by rw [agreeExcept_af_gpr hAg9 .rbx]; exact hrb8_rbx
  have hrb9_r13 : rb9.readReg64 .r13 = rb0.readReg64 .r13 := by rw [agreeExcept_af_gpr hAg9 .r13]; exact hrb8_r13
  have hrb9_rsp : rb9.readReg64 .rsp = sp := by rw [agreeExcept_af_gpr hAg9 .rsp]; exact hrb8_rsp
  have hrb9_df : rb9.rflags.df = false := by rw [agreeExcept_af_df hAg9]; exact hrb8_df
  -- +0xe3 (4B): incq [rbx + 0x10] (-1 + 1 = 0)
  dsimp only [List.length]; rw [show base + 0xe1#64 + BitVec.ofNat 64 2 = base + 0xe3#64 by bv_omega]
  have hs16 := step_inc64_mem_baseDisp (cfg := runCfg) (pc := base + 0xe3#64) (disp := 16#64)
    (vOld := 0xffffffffffffffff#64)
    (bs := [0x48#8, 0xff#8, 0x43#8, 0x10#8]) (base := .rbx) (rb := rb9)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs16
  rw [hrb9_rbx, show (0xffffffffffffffff#64 + 1#64 : BitVec 64) = 0#64 from by decide] at hs16
  refine (step_in_ctx (hcode 0xe3 [0x48#8, 0xff#8, 0x43#8, 0x10#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs16 ?_)
  let rb10 := rb9.setRFlags
    { (X86.computeAdd .Q64 0xffffffffffffffff#64 1#64 false rb9.rflags.df).2 with cf := rb9.rflags.cf }
  -- +0xe7 (3B): decl [rbx + 0xc] (1 - 1 = 0, zf = true)
  dsimp only [List.length]; rw [show base + 0xe3#64 + BitVec.ofNat 64 4 = base + 0xe7#64 by bv_omega]
  have hs17 := step_dec32_mem_baseDisp (cfg := runCfg) (pc := base + 0xe7#64) (disp := 12#64)
    (vOld := 1#32)
    (bs := [0xff#8, 0x4b#8, 0x0c#8]) (base := .rbx) (rb := rb10)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs17
  rw [show rb10.readReg64 .rbx + 12#64 = lockPtr + 12#64 by dsimp only [rb10]; rw [readReg64_setRFlags, hrb9_rbx],
      show (1#32 - 1#32 : BitVec 32) = 0#32 from rfl] at hs17
  refine (step_in_ctx (hcode 0xe7 [0xff#8, 0x4b#8, 0x0c#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs17 ?_)
  let rb11 := rb10.setRFlags
    { (X86.computeSub .D32 ((1#32).zeroExtend 64) 1#64 false rb10.rflags.df).2 with cf := rb10.rflags.cf }
  have hrb11_zf : rb11.rflags.zf = true := computeSub_d32_zf_1_1 rb10.rflags.df
  -- +0xea (2B): jne +0xfd (not taken: zf = true)
  dsimp only [List.length]; rw [show base + 0xe7#64 + BitVec.ofNat 64 3 = base + 0xea#64 by bv_omega]
  have hs18 := step_jcc_rel (cfg := runCfg) (pc := base + 0xea#64) (disp := 0x11#64)
    (bs := [0x75#8, 0x11#8]) (cc := .ne) (rb := rb11)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xea [0x75#8, 0x11#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs18 ?_)
  dsimp only [List.length]; have hpc19 : (if X86.evalCond .ne rb11.rflags then
      base + 0xea#64 + BitVec.ofNat 64 2 + 0x11#64
    else base + 0xea#64 + BitVec.ofNat 64 2) =
      base + 0xec#64 := by
    simp only [X86.evalCond, hrb11_zf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
  rw [hpc19]
  -- +0xec (7B): movq [rbx], 0
  have hs19 := step_store64_imm_ptsTo (cfg := runCfg) (pc := base + 0xec#64) (disp := 0#64)
    (vOld := tid) (v := 0#64)
    (bs := [0x48#8, 0xc7#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rbx) (rb := rb11)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs19
  rw [show rb11.readReg64 .rbx + 0#64 = lockPtr by
    dsimp only [rb11, rb10]; rw [readReg64_setRFlags, readReg64_setRFlags, hrb9_rbx]; bv_omega] at hs19
  refine (step_in_ctx (hcode 0xec [0x48#8, 0xc7#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs19 ?_)
  -- +0xf3 (2B): xor ecx, ecx
  dsimp only [List.length]; rw [show base + 0xec#64 + BitVec.ofNat 64 7 = base + 0xf3#64 by bv_omega]
  have hs20 := step_xor32_self (cfg := runCfg) (pc := base + 0xf3#64)
    (bs := [0x31#8, 0xc9#8]) (r := .rcx) (rb := rb11)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xf3 [0x31#8, 0xc9#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs20 ?_)
  refine reaches_agree_elim fun rb12 hAg12 => ?_
  have hrb12_rax : rb12.readReg64 .rax = 0#64 := by
    rw [agreeExcept_af_gpr hAg12 .rax, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb11, rb10]; rw [readReg64_setRFlags, readReg64_setRFlags]; exact hrb9_rax
  have hrb12_rbx : rb12.readReg64 .rbx = lockPtr := by
    rw [agreeExcept_af_gpr hAg12 .rbx, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb11, rb10]; rw [readReg64_setRFlags, readReg64_setRFlags]; exact hrb9_rbx
  have hrb12_r13 : rb12.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [agreeExcept_af_gpr hAg12 .r13, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb11, rb10]; rw [readReg64_setRFlags, readReg64_setRFlags]; exact hrb9_r13
  have hrb12_rcx : rb12.readReg64 .rcx = 0#64 := by
    rw [agreeExcept_af_gpr hAg12 .rcx, readReg64_setRFlags, readReg64_writeReg64_eq]
  have hrb12_rsp : rb12.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg12 .rsp, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb11, rb10]; rw [readReg64_setRFlags, readReg64_setRFlags]; exact hrb9_rsp
  have hrb12_df : rb12.rflags.df = false := by
    rw [agreeExcept_af_df hAg12, rflags_setRFlags, computeLogicFlags_df]
    dsimp only [rb11]; rw [rflags_setRFlags]; dsimp only
    rw [computeSub_d32_df]
    dsimp only [rb10]; rw [rflags_setRFlags]; dsimp only
    rw [computeAdd_q64_df, hrb9_df]
  -- +0xf5 (3B): xchg [rbx + 8], ecx ([rbx+8]:=0, ecx:=1)
  dsimp only [List.length]; rw [show base + 0xf3#64 + BitVec.ofNat 64 2 = base + 0xf5#64 by bv_omega]
  have hs21 := step_xchgMem32_baseDisp (cfg := runCfg) (pc := base + 0xf5#64) (disp := 8#64)
    (vOld := 1#32)
    (bs := [0x87#8, 0x4b#8, 0x08#8]) (base := .rbx) (reg := .rcx) (rb := rb12)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs21
  rw [hrb12_rbx, show (rb12.readReg64 .rcx).truncate 32 = 0#32 by rw [hrb12_rcx]; rfl] at hs21
  refine (step_in_ctx (hcode 0xf5 [0x87#8, 0x4b#8, 0x08#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs21 ?_)
  let rb13 := rb12.writeReg64 .rcx ((1#32).zeroExtend 64)
  -- +0xf8 (3B): cmp ecx, 2 (1 ≠ 2 -> zf = false)
  dsimp only [List.length]; rw [show base + 0xf5#64 + BitVec.ofNat 64 3 = base + 0xf8#64 by bv_omega]
  have hs22 := step_cmp32_imm (cfg := runCfg) (pc := base + 0xf8#64) (imm := 2#64)
    (bs := [0x83#8, 0xf9#8, 0x02#8]) (lhs := .rcx) (rb := rb13)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xf8 [0x83#8, 0xf9#8, 0x02#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs22 ?_)
  let rb14 := rb13.setRFlags
    (X86.computeSub .D32 ((rb13.readReg64 .rcx).truncate 32 |>.zeroExtend 64)
      (2#64 &&& X86.opSizeMask .D32) false rb13.rflags.df).2
  have hrb14_zf : rb14.rflags.zf = false := by
    dsimp only [rb14, rb13]; rw [readReg64_writeReg64_eq]; exact computeSub_d32_zf_1_2 _
  -- +0xfb (2B): je +0x142 (not taken: zf = false)
  dsimp only [List.length]; rw [show base + 0xf8#64 + BitVec.ofNat 64 3 = base + 0xfb#64 by bv_omega]
  have hs23 := step_jcc_rel (cfg := runCfg) (pc := base + 0xfb#64) (disp := 0x45#64)
    (bs := [0x74#8, 0x45#8]) (cc := .e) (rb := rb14)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xfb [0x74#8, 0x45#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs23 ?_)
  dsimp only [List.length]; have hpc24 : (if X86.evalCond .e rb14.rflags then
      base + 0xfb#64 + BitVec.ofNat 64 2 + 0x45#64
    else base + 0xfb#64 + BitVec.ofNat 64 2) =
      base + 0xfd#64 := by
    simp only [X86.evalCond, hrb14_zf, Bool.false_eq_true, ↓reduceIte]; bv_omega
  rw [hpc24]
  -- Epilogue: pop rbx; pop r12; pop r14; pop r15; pop rbp; ret
  -- +0xfd (1B): pop rbx
  have hs24 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xfd#64)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb14)
    (v := rb0.readReg64 .rbx) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs24
  rw [show rb14.readReg64 .rsp = rsp0 - 40#64 by
    dsimp only [rb14, rb13]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb12_rsp] at hs24
  refine (step_in_ctx (hcode 0xfd [0x5b#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs24 ?_)
  let rb15 := (rb14.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  -- +0xfe (2B): pop r12
  dsimp only [List.length]; rw [show base + 0xfd#64 + BitVec.ofNat 64 1 = base + 0xfe#64 by bv_omega]
  have hs25 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xfe#64)
    (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb15)
    (v := rb0.readReg64 .r12) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs25
  rw [show rb15.readReg64 .rsp = rsp0 - 32#64 by
    dsimp only [rb15]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega] at hs25
  refine (step_in_ctx (hcode 0xfe [0x41#8, 0x5c#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs25 ?_)
  let rb16 := (rb15.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  -- +0x100 (2B): pop r14
  dsimp only [List.length]; rw [show base + 0xfe#64 + BitVec.ofNat 64 2 = base + 0x100#64 by bv_omega]
  have hs26 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x100#64)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb16)
    (v := rb0.readReg64 .r14) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs26
  rw [show rb16.readReg64 .rsp = rsp0 - 24#64 by
    dsimp only [rb16]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega] at hs26
  refine (step_in_ctx (hcode 0x100 [0x41#8, 0x5e#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs26 ?_)
  let rb17 := (rb16.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb0.readReg64 .r14)
  -- +0x102 (2B): pop r15
  dsimp only [List.length]; rw [show base + 0x100#64 + BitVec.ofNat 64 2 = base + 0x102#64 by bv_omega]
  have hs27 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x102#64)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb17)
    (v := rb0.readReg64 .r15) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs27
  rw [show rb17.readReg64 .rsp = rsp0 - 16#64 by
    dsimp only [rb17]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega] at hs27
  refine (step_in_ctx (hcode 0x102 [0x41#8, 0x5f#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs27 ?_)
  let rb18 := (rb17.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15)
  -- +0x104 (1B): pop rbp
  dsimp only [List.length]; rw [show base + 0x102#64 + BitVec.ofNat 64 2 = base + 0x104#64 by bv_omega]
  have hs28 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x104#64)
    (bs := [0x5d#8]) (dst := .rbp) (rb := rb18)
    (v := rb0.readReg64 .rbp) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs28
  rw [show rb18.readReg64 .rsp = rsp0 - 8#64 by
    dsimp only [rb18]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega] at hs28
  refine (step_in_ctx (hcode 0x104 [0x5d#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs28 ?_)
  let rb19 := (rb18.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp)
  -- +0x105 (1B): ret
  dsimp only [List.length]; rw [show base + 0x104#64 + BitVec.ofNat 64 1 = base + 0x105#64 by bv_omega]
  have hs29 := X86.step_ret (cfg := runCfg) (pc := base + 0x105#64) (retAddr := retAddr)
    (rb := rb19) (q := .full) (hNoExt _)
  dsimp only at hs29
  rw [show rb19.readReg64 .rsp = rsp0 by
    dsimp only [rb19]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega] at hs29
  let rbF := rb19.writeReg64 .rsp (rsp0 + 8#64)
  have hPres : SysvPreserved sysv6Cc rb0 rbF :=
    sysvPreserved_of_regs
      (hrsp := by dsimp only [rbF]; rw [readReg64_writeReg64_eq])
      (hdf := by
        dsimp only [rbF, rb19, rb18, rb17, rb16, rb15, rb14]
        repeat rw [rflags_writeReg64]
        show (X86.computeSub .D32 ((rb13.readReg64 .rcx).truncate 32 |>.zeroExtend 64)
          (2#64 &&& X86.opSizeMask .D32) false rb13.rflags.df).2.df = rb0.rflags.df
        rw [computeSub_d32_df]
        dsimp only [rb13]; rw [rflags_writeReg64, hrb12_df, hDf0])
      (hrbx := by
        dsimp only [rbF, rb19, rb18, rb17, rb16, rb15]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
      (hrbp := by
        dsimp only [rbF, rb19]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
      (hr12 := by
        dsimp only [rbF, rb19, rb18, rb17, rb16]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
      (hr13 := by
        dsimp only [rbF, rb19, rb18, rb17, rb16, rb15, rb14, rb13]
        repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])
        exact hrb12_r13)
      (hr14 := by
        dsimp only [rbF, rb19, rb18, rb17]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
      (hr15 := by
        dsimp only [rbF, rb19, rb18]
        repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)]))
  have hRet : readCallConvRets sysv6Cc rbF = [.int .w64 0#64] := by
    simp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    have hrax : rbF.readReg64 .rax = 0#64 := by
      dsimp only [rbF, rb19, rb18, rb17, rb16, rb15, rb14, rb13]
      repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])
      exact hrb12_rax
    rw [hrax]
  -- Rejoin 40-byte stack frame into `stackBytes rsp0 cap`.
  have hJoin40 :
      (X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes sp (cap - 40)) ⊢
      |==> X86.stackBytes rsp0 cap := by
    have h40 : X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ⊢ |==> X86.ptsToUninit (rsp0 - 40#64) 8 :=
      ptsToU64_to_uninit _ _
    have h32 : X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ⊢ |==> X86.ptsToUninit (rsp0 - 32#64) 8 :=
      ptsToU64_to_uninit _ _
    have h24 : X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ⊢ |==> X86.ptsToUninit (rsp0 - 24#64) 8 :=
      ptsToU64_to_uninit _ _
    have h16 : X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ⊢ |==> X86.ptsToUninit (rsp0 - 16#64) 8 :=
      ptsToU64_to_uninit _ _
    have h8 : X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ⊢ |==> X86.ptsToUninit (rsp0 - 8#64) 8 :=
      ptsToU64_to_uninit _ _
    refine X86.Entails.trans (X86.sepConj_mono h40 (X86.sepConj_mono h32
      (X86.sepConj_mono h24 (X86.sepConj_mono h16 (X86.sepConj_mono_left _ h8))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.bupd_sepConj _ _))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
    refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
    have hJoin := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 40) (by omega) hCap264
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ X86.stackBytes sp (cap - 40) ∗
        (X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
          X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
          X86.ptsToUninit (rsp0 - 8#64) 8)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (join_40_frame rsp0)) ?_
    simpa only [sp, show BitVec.ofNat 64 40 = 40#64 from rfl] using hJoin
  refine (step_in_ctx (hcode 0x105 [0xc3#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs29 ?_ (by rw [X86.retSlot_eq_ptsTo]; sep_perm))
  refine reaches_bupd (Q :=
    ∃ₛ rb' : X86Regs,
      ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes rsp0 cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
      (X86.ptsToU64 lockPtr .full 0#64 ∗ X86.ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
        X86.ptsToU32 (lockPtr + 12#64) .full 0#32 ∗ X86.ptsToU64 (lockPtr + 16#64) .full 0#64) ∗ Q)
    ?_ (X86.Reaches.refl runCfg retAddr _)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (ctx ∗ X86.regsOwn rbF ∗ X86.ptsToU64 rsp0 .full retAddr ∗
      X86.ptsToU64 lockPtr .full 0#64 ∗ X86.ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
      X86.ptsToU32 (lockPtr + 12#64) .full 0#32 ∗ X86.ptsToU64 (lockPtr + 16#64) .full 0#64 ∗ Q) ∗
    (X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.stackBytes sp (cap - 40))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ hJoin40) ?_
  refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbF)
  refine X86.pure_sepConj_intro_left hPres ?_
  rw [show X86.ptsToU64 rsp0 .full retAddr = X86.retSlot rsp0 retAddr from
    (X86.retSlot_eq_ptsTo rsp0 retAddr).symm]
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_right ctx _)) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ X86.regsOwn rbF ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
      ((X86.ptsToU64 lockPtr .full 0#64 ∗ X86.ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
        X86.ptsToU32 (lockPtr + 12#64) .full 0#32 ∗ X86.ptsToU64 (lockPtr + 16#64) .full 0#64) ∗ Q)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  exact X86.pure_sepConj_intro_left hRet X86.Entails.rfl

set_option maxHeartbeats 800000 in
/-- Whole-atom proof of `<&Stderr as std::io::Write>::write_all` (`stderrRefWriteAllAtom`),
    matching `StderrWriteAll.stderrRefWriteAllV4Spec` directly so it composes with
    `StderrWriteAll.stderrWriteAll_fnSpecAt` (`stackNeed := 128 + writeStackNeed`). -/
public theorem stderrRefWriteAll_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (selfRef selfPtr lockPtr bufPtr bufLen tp : BitVec 64)
    (qRef qSelf : Dfrac) (P Q : X86.SepProp) (writeStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hUnix : FnSpecAt runCfg (pl.atomAddr unixStderrWriteAllAtom.id) ctx
      (unixStderrWriteAllFnSpec bufPtr bufLen P Q writeStackNeed (some tp))) :
    let Pre :=
      X86.ptsToU64 selfRef qRef selfPtr ∗
      X86.ptsToU64 selfPtr qSelf lockPtr ∗
      TlsSelfPtr tp ∗
      StderrLockUnlocked lockPtr ∗
      ThreadIdOwn pl tp ∗
      P
    let Post := fun ret : BitVec 64 =>
      ⌜ret = 0#64⌝ ∗
      X86.ptsToU64 selfRef qRef selfPtr ∗
      X86.ptsToU64 selfPtr qSelf lockPtr ∗
      TlsSelfPtr tp ∗
      StderrLockUnlocked lockPtr ∗
      ThreadIdOwn pl tp ∗
      Q
    FnSpecAt runCfg (pl.atomAddr stderrRefWriteAllAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := 128 + writeStackNeed
        tls := some tp
        spec := stderrRefWriteAllV4Spec selfRef bufPtr bufLen Pre Post } := by
  intro Pre Post rb0 retAddr cap hAlign hDf0 hCap
  dsimp only [Pre, Post, stderrRefWriteAllV4Spec, TlsSelfPtr, ThreadIdOwn] at hCap ⊢
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  let base := pl.atomAddr stderrRefWriteAllAtom.id
  let rsp0 := rb0.readReg64 .rsp
  let sp := rsp0 - 40#64
  let tidAddr := tp + pl.codeTargetBase (.sym threadIdSym false)
  let counterAddr := pl.atomAddr threadIdCounterAtomId
  -- Extract pure args, stack bounds, `linkedBytes`, and `ThreadIdOwn` witnesses `(tid, counter)`.
  refine X86.Reaches.mono_pre
    (P' := ⌜rb0.readReg64 .rdi = selfRef ∧ rb0.readReg64 .rsi = bufPtr ∧ rb0.readReg64 .rdx = bufLen⌝ ∗
      ⌜cap ≤ 2 ^ 64⌝ ∗ ⌜(rsp0 - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      CodeAtomLoaded stderrRefWriteAllAtom pl ∗
      (∃ₛ tid counter : BitVec 64,
        ⌜tid ≠ 0#64 ∨ counter ≠ 0xffffffffffffffff#64⌝ ∗
        X86.ptsToU64 tidAddr .full tid ∗
        X86.ptsToU64 counterAddr .full counter) ∗
      (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
        X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
        X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗ P))
    (by
      have hlen := X86.extract_pers (X86.stackBytes_length_le rsp0 cap)
      have hva := X86.extract_pers (X86.stackBytes_va_bound (rsp := rsp0) (cap := cap) (by omega))
      have hdup := X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCode)
      refine X86.Entails.trans (X86.sepConj_mono hdup (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ (X86.Entails.trans hlen (X86.sepConj_mono_right _ hva)))))))) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hRdi, hRsi, hRdx⟩ =>
    X86.Reaches.pure_left fun hCap264 => X86.Reaches.pure_left fun hVa => ?_
  have hcapLe : cap ≤ rsp0.toNat := by
    have hlim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    by_cases hle : cap ≤ rsp0.toNat
    · exact hle
    · have hwrap : (rsp0 - BitVec.ofNat 64 cap).toNat = 2 ^ 64 + rsp0.toNat - cap := by
        rw [BitVec.toNat_sub]; simp [Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega)]
        omega
      omega
  have hSpGe8 : 8 ≤ (rsp0 - 40#64).toNat := by
    have hspToNat : (rsp0 - 40#64).toNat = rsp0.toNat - 40 := by
      rw [BitVec.toNat_sub]; simp; omega
    omega
  refine reaches_codeAtomLoaded_elim fun linkedBytes hreal => ?_
  refine X86.Reaches.mono_pre (P' :=
    (∃ₛ tid counter : BitVec 64,
      ⌜tid ≠ 0#64 ∨ counter ≠ 0xffffffffffffffff#64⌝ ∗
      X86.ptsToU64 tidAddr .full tid ∗
      X86.ptsToU64 counterAddr .full counter) ∗
    (X86.codeAt base linkedBytes ∗ ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
      X86.regsOwn rb0 ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
      X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
      X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗ P)) (by sep_perm) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun tid => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun counter => ?_
  rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun hTidOrCnt => ?_
  have hcode : ∀ (off : Nat) (bs : List (BitVec 8)),
      sliceHasNoReloc stderrRefWriteAllAtom.relocs off bs.length = true →
      (stderrRefWriteAllAtom.bytes.drop off).take bs.length = bs →
      off + bs.length ≤ stderrRefWriteAllAtom.bytes.length →
      ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs :=
    fun off bs hno hsl hlen => X86.Entails.trans hCode (codeAtomLoaded_slice_bytes off bs hno hsl hlen)
  -- Split 40-byte stack frame (5×8B callee-saved regs).
  have hSplit40 : X86.stackBytes rsp0 cap ⊢
      X86.stackBytes sp (cap - 40) ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 :=
    X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 40) (by omega))
      (X86.sepConj_mono_right _ (split_40_frame rsp0))
  refine X86.Reaches.mono_pre
    (P' := ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
      X86.regsOwn rb0 ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes sp (cap - 40) ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗
      X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
      X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗
      X86.ptsToU64 tidAddr .full tid ∗ X86.ptsToU64 counterAddr .full counter ∗ P)
    (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ X86.stackBytes rsp0 cap ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hSplit40) ?_
      sep_perm) ?_
  -- Prologue: +0x00..+0x0a (`push rbp; mov rbp, rsp; push r15; push r14; push r12; push rbx`)
  have hcode0 : ctx ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using hcode 0 [0x55#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs0 := X86.step_push_reg64 (cfg := runCfg) (pc := base)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs0
  rw [show rb0.readReg64 .rsp = rsp0 from rfl] at hs0
  refine (step_in_ctx hcode0 hs0 ?_)
  let rb1 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  dsimp only [List.length]; rw [show base + BitVec.ofNat 64 1 = base + 1#64 by bv_omega]
  have hs1 := step_mov64_reg (cfg := runCfg) (pc := base + 1#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 1 [0x48#8, 0x89#8, 0xe5#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs1 ?_)
  let rb2 := rb1.writeReg64 .rbp (rsp0 - 8#64)
  dsimp only [List.length]; rw [show base + 1#64 + BitVec.ofNat 64 3 = base + 4#64 by bv_omega]
  have hs2 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 4#64)
    (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb2)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs2
  rw [show rb2.readReg64 .rsp - 8#64 = rsp0 - 16#64 by
        dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega,
      show rb2.readReg64 .r15 = rb0.readReg64 .r15 by
        dsimp only [rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs2
  refine (step_in_ctx (hcode 4 [0x41#8, 0x57#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs2 ?_)
  let rb3 := rb2.writeReg64 .rsp (rsp0 - 16#64)
  dsimp only [List.length]; rw [show base + 4#64 + BitVec.ofNat 64 2 = base + 6#64 by bv_omega]
  have hs3 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 6#64)
    (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb3)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs3
  rw [show rb3.readReg64 .rsp - 8#64 = rsp0 - 24#64 by
        dsimp only [rb3]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb3.readReg64 .r14 = rb0.readReg64 .r14 by
        dsimp only [rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs3
  refine (step_in_ctx (hcode 6 [0x41#8, 0x56#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs3 ?_)
  let rb4 := rb3.writeReg64 .rsp (rsp0 - 24#64)
  dsimp only [List.length]; rw [show base + 6#64 + BitVec.ofNat 64 2 = base + 8#64 by bv_omega]
  have hs4 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 8#64)
    (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb4)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs4
  rw [show rb4.readReg64 .rsp - 8#64 = rsp0 - 32#64 by
        dsimp only [rb4]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb4.readReg64 .r12 = rb0.readReg64 .r12 by
        dsimp only [rb4, rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs4
  refine (step_in_ctx (hcode 8 [0x41#8, 0x54#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs4 ?_)
  let rb5 := rb4.writeReg64 .rsp (rsp0 - 32#64)
  dsimp only [List.length]; rw [show base + 8#64 + BitVec.ofNat 64 2 = base + 0xa#64 by bv_omega]
  have hs5 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64)
    (bs := [0x53#8]) (src := .rbx) (rb := rb5)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs5
  rw [show rb5.readReg64 .rsp - 8#64 = rsp0 - 40#64 by
        dsimp only [rb5]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb5.readReg64 .rbx = rb0.readReg64 .rbx by
        dsimp only [rb5, rb4, rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs5
  refine (step_in_ctx (hcode 0xa [0x53#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs5 ?_)
  let rb6 := rb5.writeReg64 .rsp (rsp0 - 40#64)
  -- +0x0b (3B): mov r14, rdx
  dsimp only [List.length]; rw [show base + 0xa#64 + BitVec.ofNat 64 1 = base + 0xb#64 by bv_omega]
  have hs6 := step_mov64_reg (cfg := runCfg) (pc := base + 0xb#64)
    (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (rb := rb6)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xb [0x49#8, 0x89#8, 0xd6#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs6 ?_)
  let rb7 := rb6.writeReg64 .r14 (rb6.readReg64 .rdx)
  -- +0x0e (3B): mov r15, rsi
  dsimp only [List.length]; rw [show base + 0xb#64 + BitVec.ofNat 64 3 = base + 0xe#64 by bv_omega]
  have hs7 := step_mov64_reg (cfg := runCfg) (pc := base + 0xe#64)
    (bs := [0x49#8, 0x89#8, 0xf7#8]) (dst := .r15) (src := .rsi) (rb := rb7)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xe [0x49#8, 0x89#8, 0xf7#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs7 ?_)
  let rb8 := rb7.writeReg64 .r15 (rb7.readReg64 .rsi)
  -- +0x11 (3B): mov rax, [rdi] (`selfRef ↦ selfPtr`)
  dsimp only [List.length]; rw [show base + 0xe#64 + BitVec.ofNat 64 3 = base + 0x11#64 by bv_omega]
  have hs8 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x11#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x07#8]) (base := .rdi) (dst := .rax)
    (rb := rb8) (q := qRef) (v := selfPtr) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs8
  rw [show rb8.readReg64 .rdi + 0#64 = selfRef by
    have h : rb8.readReg64 .rdi = rb0.readReg64 .rdi := by
      dsimp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
      repeat rw [readReg64_writeReg64_ne _ (by decide)]
    rw [h, hRdi]; bv_omega] at hs8
  refine (step_in_ctx (hcode 0x11 [0x48#8, 0x8b#8, 0x07#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs8 ?_)
  let rb9 := rb8.writeReg64 .rax selfPtr
  -- +0x14 (3B): mov rbx, [rax] (`selfPtr ↦ lockPtr`)
  dsimp only [List.length]; rw [show base + 0x11#64 + BitVec.ofNat 64 3 = base + 0x14#64 by bv_omega]
  have hs9 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x14#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x18#8]) (base := .rax) (dst := .rbx)
    (rb := rb9) (q := qSelf) (v := lockPtr) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs9
  rw [show rb9.readReg64 .rax + 0#64 = selfPtr by dsimp only [rb9]; rw [readReg64_writeReg64_eq]; bv_omega] at hs9
  refine (step_in_ctx (hcode 0x14 [0x48#8, 0x8b#8, 0x18#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs9 ?_)
  let rb10 := rb9.writeReg64 .rbx lockPtr
  -- +0x17..+0x26 (16B): Local-Exec TLSGD (`mov rax, %fs:0x0` + `lea rax, [rax + tpoff]`)
  dsimp only [List.length]; rw [show base + 0x14#64 + BitVec.ofNat 64 3 = base + 0x17#64 by bv_omega]
  let rTls1 : RelocSite :=
    { offset := 27, kind := .tlsgd, target := .sym threadIdSym false, addend := -4 }
  let rTls2 : RelocSite :=
    { offset := 35, kind := .plt32, target := .sym "__tls_get_addr" false, addend := -4 }
  have hsortTls : ∃ rest, sortRelocsByOffset stderrRefWriteAllAtom.relocs = rTls1 :: rTls2 :: rest := by
    refine ⟨(sortRelocsByOffset stderrRefWriteAllAtom.relocs).drop 2, ?_⟩
    decide +kernel
  rcases hsortTls with ⟨restTls, hsortTlsEq⟩
  obtain ⟨hTlsRange, hTlsTake16⟩ := codeAtomRealizesSlice_head_tlsgd hreal hsortTlsEq rfl
    (by decide) rfl (by decide)
  let tpoff := X86.Obj.relocWord32 .tlsgd 0#64 (pl.codeTargetBase rTls1.target) (-4)
  have hTpOffEq : tpoff.signExtend 64 = pl.codeTargetBase (.sym threadIdSym false) :=
    signExtend64_relocWord32_tlsgd rfl hTlsRange
  have hTlsCode16 : X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + 0x17#64) (X86.Obj.tlsGdLe16Bytes tpoff) := by
    have hsub := codeAt_subslice (base := base) (bs := linkedBytes) (off := 23) (len := 16)
      (by rw [codeAtomRealizesSlice_len hreal]; decide +kernel) (codeAtomRealizesSlice_len_le264 hreal)
    have htake : (linkedBytes.drop 23).take 16 = X86.Obj.tlsGdLe16Bytes tpoff := hTlsTake16
    rw [htake] at hsub
    exact hsub
  have hTlsSplit : X86.codeAt (base + 0x17#64) (X86.Obj.tlsGdLe16Bytes tpoff) ⊢
      X86.codeAt (base + 0x17#64) [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ∗
      X86.codeAt (base + 0x20#64) ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff) := by
    have heq : X86.Obj.tlsGdLe16Bytes tpoff =
        [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ++
        ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff) := by
      simp [X86.Obj.tlsGdLe16Bytes, X86.Obj.leBytes32]
    rw [heq, X86.codeAt_append (by simp [X86.Obj.leBytes32])]
    have h20 : base + 0x17#64 + BitVec.ofNat 64 9 = base + 0x20#64 := by bv_omega
    simpa [h20] using X86.Entails.rfl
  -- +0x17 (9B): mov rax, %fs:0x0
  have hs10 := step_mov_fs0_rax (cfg := runCfg) (pc := base + 0x17#64) (fsVal := tp) (tpVal := tp)
    (rb := rb10) (dqFs := .discarded) (q := .discarded) (hNoExt _)
  dsimp only at hs10
  have hcode17 : X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + 0x17#64) [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
    X86.Entails.trans hTlsCode16 (X86.Entails.trans hTlsSplit (X86.sepConj_elim_left _ _))
  have hcode20 : X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + 0x20#64) ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff) :=
    X86.Entails.trans hTlsCode16 (X86.Entails.trans hTlsSplit (X86.sepConj_elim_right _ _))
  refine X86.Reaches.mono_pre (P' := X86.codeAt base linkedBytes ∗ _) (by sep_perm) ?_
  refine step_in_ctx (ctx := X86.codeAt base linkedBytes) hcode17 hs10 ?_ (by simp only [tlsRes_some]; sep_perm)
  let rb11 := rb10.writeReg64 .rax tp
  -- +0x20 (7B): lea rax, [rax + tpoff]
  rw [show base + 0x17#64 + 9#64 = base + 0x20#64 by bv_omega]
  have hs11 := step_lea64_baseDisp (cfg := runCfg) (pc := base + 0x20#64)
    (disp := tpoff.signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff)
    (base := .rax) (dst := .rax) (rb := rb11)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by
      have hlen : ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff).length = 7 := by
        simp [X86.Obj.leBytes32]
      rw [hlen]; exact decode_lea_rax_disp32 tpoff)
  refine (step_in_ctx (ctx := X86.codeAt base linkedBytes) hcode20 hs11 ?_)
  refine X86.Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  let rb12 := rb11.writeReg64 .rax (rb11.readReg64 .rax + tpoff.signExtend 64)
  have hrb12_rax : rb12.readReg64 .rax = tidAddr := by
    dsimp only [rb12, rb11]; rw [readReg64_writeReg64_eq, readReg64_writeReg64_eq, hTpOffEq]
  -- +0x27 (3B): mov r12, [rax] (`tidAddr ↦ tid`)
  have hpc12 : base + 0x20#64 + BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff).length =
      base + 0x27#64 := by
    have hlen : ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff).length = 7 := by
      simp [X86.Obj.leBytes32]
    rw [hlen]; bv_omega
  rw [hpc12]
  have hs12 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x27#64) (disp := 0#64)
    (bs := [0x4c#8, 0x8b#8, 0x20#8]) (base := .rax) (dst := .r12)
    (rb := rb12) (q := .full) (v := tid) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs12
  rw [show rb12.readReg64 .rax + 0#64 = tidAddr by rw [hrb12_rax]; bv_omega] at hs12
  refine (step_in_ctx (hcode 0x27 [0x4c#8, 0x8b#8, 0x20#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs12 ?_)
  let rb13 := rb12.writeReg64 .r12 tid
  -- +0x2a (3B): test r12, r12
  dsimp only [List.length]; rw [show base + 0x27#64 + BitVec.ofNat 64 3 = base + 0x2a#64 by bv_omega]
  have hs13 := step_test64_self (cfg := runCfg) (pc := base + 0x2a#64)
    (bs := [0x4d#8, 0x85#8, 0xe4#8]) (r := .r12) (rb := rb13)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x2a [0x4d#8, 0x85#8, 0xe4#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs13 ?_)
  refine reaches_agree_elim fun rb14 hAg14 => ?_
  have hrb14_rax : rb14.readReg64 .rax = tidAddr := by
    rw [agreeExcept_af_gpr hAg14 .rax, readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]
    exact hrb12_rax
  have hrb14_rbx : rb14.readReg64 .rbx = lockPtr := by
    rw [agreeExcept_af_gpr hAg14 .rbx, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10]
    repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
  have hrb14_r12 : rb14.readReg64 .r12 = tid := by
    rw [agreeExcept_af_gpr hAg14 .r12, readReg64_setRFlags]
    dsimp only [rb13]; rw [readReg64_writeReg64_eq]
  have hrb14_r13 : rb14.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [agreeExcept_af_gpr hAg14 .r13, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    repeat rw [readReg64_writeReg64_ne _ (by decide)]
  have hrb14_r14 : rb14.readReg64 .r14 = bufLen := by
    rw [agreeExcept_af_gpr hAg14 .r14, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
    exact hRdx
  have hrb14_r15 : rb14.readReg64 .r15 = bufPtr := by
    rw [agreeExcept_af_gpr hAg14 .r15, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
    exact hRsi
  have hrb14_rsp : rb14.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg14 .rsp, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6]
    repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
  have hrb14_df : rb14.rflags.df = false := by
    rw [agreeExcept_af_df hAg14]
    show (X86.computeLogicFlags .Q64 (rb13.readReg64 .r12) rb13.rflags.df).1.df = false
    rw [computeLogicFlags_df]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    repeat rw [rflags_writeReg64]
    exact hDf0
  have hrb14_zf : rb14.rflags.zf = (tid == 0#64) := by
    rw [agreeExcept_af_zf hAg14]
    show (X86.computeLogicFlags .Q64 (rb13.readReg64 .r12) rb13.rflags.df).1.zf = (tid == 0#64)
    rw [show rb13.readReg64 .r12 = tid from readReg64_writeReg64_eq _ _ _, computeLogicFlags_q64_zf]
  -- +0x2d (2B): je +0x4a
  dsimp only [List.length]; rw [show base + 0x2a#64 + BitVec.ofNat 64 3 = base + 0x2d#64 by bv_omega]
  have hs14 := step_jcc_rel (cfg := runCfg) (pc := base + 0x2d#64) (disp := 0x1b#64)
    (bs := [0x74#8, 0x1b#8]) (cc := .e) (rb := rb14)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x2d [0x74#8, 0x1b#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs14 ?_)
  -- Helper to pack the postcondition of `stderrRef_lock_call_unlock` with framed caller resources.
  have hPackPost : ∀ (tid' counter' : BitVec 64),
      (tid' ≠ 0#64 ∨ counter' ≠ 0xffffffffffffffff#64) →
      ∀ pc' : BitVec 64,
        ((⌜pc' = retAddr⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
            X86.stackBytes rsp0 cap ∗
            ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
            StderrLockUnlocked lockPtr ∗ Q) ∗
          (X86.codeAt base linkedBytes ∗
            X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
            X86.ptsToU64 tp .discarded tp ∗
            X86.ptsToU64 tidAddr .full tid' ∗ X86.ptsToU64 counterAddr .full counter')) ⊢
        (⌜pc' = retAddr⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
            X86.stackBytes rsp0 cap ∗
            ∃ₛ ret : BitVec 64,
              ⌜readCallConvRets sysv6Cc rb' = [.int .w64 ret]⌝ ∗
              ⌜ret = 0#64⌝ ∗
              X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
              X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗
              (∃ₛ t c : BitVec 64,
                ⌜t ≠ 0#64 ∨ c ≠ 0xffffffffffffffff#64⌝ ∗
                X86.ptsToU64 tidAddr .full t ∗ X86.ptsToU64 counterAddr .full c) ∗ Q) := by
    intro tid' counter' hInv' pc'
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜pc' = retAddr⌝ ∗
        ((∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
          StderrLockUnlocked lockPtr ∗ Q) ∗
        (X86.codeAt base linkedBytes ∗
          X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
          X86.ptsToU64 tp .discarded tp ∗
          X86.ptsToU64 tidAddr .full tid' ∗ X86.ptsToU64 counterAddr .full counter')))
      (X86.sepConj_mono_right _ ?_)
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗ _)
      (X86.sepConj_mono_right _ ?_)
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.codeAt base linkedBytes ∗
      X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
      (⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
        X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗
        (X86.ptsToU64 tidAddr .full tid' ∗ X86.ptsToU64 counterAddr .full counter') ∗ Q)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0#64)
    refine X86.sepConj_mono_right _ ?_
    refine X86.pure_sepConj_intro_left rfl ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ tid')
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ counter')
    exact X86.pure_sepConj_intro_left hInv' X86.Entails.rfl
  by_cases hTid0 : tid = 0#64
  · -- Slow path (`tid = 0`, `counter ≠ u64::MAX`): je +0x4a taken!
    have hCntNe : counter ≠ 0xffffffffffffffff#64 := by
      rcases hTidOrCnt with h1 | h2
      · exact absurd hTid0 h1
      · exact h2
    dsimp only [List.length]; have hpcSlow : (if X86.evalCond .e rb14.rflags then
        base + 0x2d#64 + BitVec.ofNat 64 2 + 0x1b#64
      else base + 0x2d#64 + BitVec.ofNat 64 2) =
        base + 0x4a#64 := by
      simp only [X86.evalCond, hrb14_zf, hTid0, beq_self_eq_true, ↓reduceIte]; bv_omega
    rw [hpcSlow]
    -- +0x4a (3B): mov rcx, rax
    have hs15 := step_mov64_reg (cfg := runCfg) (pc := base + 0x4a#64)
      (bs := [0x48#8, 0x89#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rb14)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x4a [0x48#8, 0x89#8, 0xc1#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs15 ?_)
    let rb15 := rb14.writeReg64 .rcx (rb14.readReg64 .rax)
    -- +0x4d (7B): mov rax, COUNTER(%rip) (reloc at 0x50 = 80)
    dsimp only [List.length]; rw [show base + 0x4a#64 + BitVec.ofNat 64 3 = base + 0x4d#64 by bv_omega]
    let rCnt1 : RelocSite :=
      { offset := 80, kind := .pc32, target := .atom threadIdCounterAtomId 0, addend := -4 }
    have hCntRel1 := codeAtomLoaded_pc32_instr (atom := stderrRefWriteAllAtom) (pl := pl)
      (off := 0x4d) (pfx := [0x48#8, 0x8b#8, 0x05#8]) (r := rCnt1)
      (hmem := by decide +kernel) (hoff := rfl) (hkind := rfl) (hadd := rfl)
      (hnotTls := by unfold notTlsPaired; decide +kernel)
      (hno0 := by decide +kernel) (hpfx := by decide +kernel) (hlen := by decide +kernel)
    let dispCnt1 := X86.Obj.relocWord32 .pc32 (base + 0x4d#64 + 3#64) counterAddr (-4)
    refine X86.Reaches.mono_pre
      (P' := ⌜base + 0x4d#64 + 7#64 + dispCnt1.signExtend 64 = counterAddr⌝ ∗
        X86.codeAt (base + 0x4d#64) ([0x48#8, 0x8b#8, 0x05#8] ++ X86.Obj.leBytes32 dispCnt1) ∗ _)
      (by
        dsimp only [List.length] at hCntRel1
        have hTgtEq : pl.codeTargetBase rCnt1.target = counterAddr := by
          simp only [rCnt1, counterAddr, LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget,
            LinkPlacement.targetBase, Bool.false_eq_true, ↓reduceIte]; bv_omega
        rw [show pl.atomAddr stderrRefWriteAllAtom.id = base from rfl,
            show BitVec.ofNat 64 0x4d = 0x4d#64 from rfl,
            show BitVec.ofNat 64 3 = 3#64 from rfl,
            show BitVec.ofNat 64 (3 + 4) = 7#64 from rfl, hTgtEq] at hCntRel1
        have hdup := X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
          (X86.sepConj_mono_left _ (X86.Entails.trans hCode hCntRel1))
        refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
        sep_perm) ?_
    refine X86.Reaches.pure_left fun hCntEq1 => ?_
    have hs16 := step_load64_ripRel (cfg := runCfg) (pc := base + 0x4d#64)
      (disp := dispCnt1.signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x05#8] ++ X86.Obj.leBytes32 dispCnt1) (dst := .rax)
      (rb := rb15) (q := .full) (v := counter)
      (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
      (by
        have hlen : ([0x48#8, 0x8b#8, 0x05#8] ++ X86.Obj.leBytes32 dispCnt1).length = 7 := by
          simp [X86.Obj.leBytes32]
        rw [hlen]; exact decode_mov_rax_rip32_leBytes32 dispCnt1)
    dsimp only at hs16
    have hlen16 : ([0x48#8, 0x8b#8, 0x05#8] ++ X86.Obj.leBytes32 dispCnt1).length = 7 := by
      simp [X86.Obj.leBytes32]
    rw [hlen16, show BitVec.ofNat 64 7 = 7#64 from rfl, hCntEq1] at hs16
    refine bind_at (reaches_conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hs16)) ?_
    refine X86.Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
    let rb16 := rb15.writeReg64 .rax counter
    -- +0x54 (12B): nop
    rw [show base + 0x4d#64 + 7#64 = base + 0x54#64 by bv_omega]
    have hs17 := step_nop (cfg := runCfg) (pc := base + 0x54#64)
      (bs := [0x66#8, 0x66#8, 0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
      (rb := rb16) (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x54
        [0x66#8, 0x66#8, 0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs17 ?_)
    -- +0x60 (4B): cmp rax, -1 (counter ≠ -1 -> zf = false)
    dsimp only [List.length]; rw [show base + 0x54#64 + BitVec.ofNat 64 12 = base + 0x60#64 by bv_omega]
    have hs18 := step_cmp64_imm (cfg := runCfg) (pc := base + 0x60#64)
      (imm := 0xffffffffffffffff#64)
      (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (lhs := .rax) (rb := rb16)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x60 [0x48#8, 0x83#8, 0xf8#8, 0xff#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs18 ?_)
    let rb17 := rb16.setRFlags
      (X86.computeSub .Q64 (rb16.readReg64 .rax) 0xffffffffffffffff#64 false rb16.rflags.df).2
    -- +0x64 (6B): je +0x106 (not taken: counter ≠ -1)
    dsimp only [List.length]; rw [show base + 0x60#64 + BitVec.ofNat 64 4 = base + 0x64#64 by bv_omega]
    have hs19 := step_jcc_rel (cfg := runCfg) (pc := base + 0x64#64) (disp := 0x9c#64)
      (bs := [0x0f#8, 0x84#8, 0x9c#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb17)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x64 [0x0f#8, 0x84#8, 0x9c#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs19 ?_)
    dsimp only [List.length]; have hpc20 : (if X86.evalCond .e rb17.rflags then
        base + 0x64#64 + BitVec.ofNat 64 6 + 0x9c#64
      else base + 0x64#64 + BitVec.ofNat 64 6) =
        base + 0x6a#64 := by
      have hzf : rb17.rflags.zf = false := by
        dsimp only [rb17]
        rw [rflags_setRFlags, show rb16.readReg64 .rax = counter from readReg64_writeReg64_eq _ _ _, computeSub_q64_zf]
        simp [hCntNe]
      simp only [X86.evalCond, hzf, Bool.false_eq_true, ↓reduceIte]; bv_omega
    rw [hpc20]
    -- +0x6a (4B): lea r12, [rax + 1] (`r12 = counter + 1 ≠ 0`)
    have hs20 := step_lea64_baseDisp (cfg := runCfg) (pc := base + 0x6a#64) (disp := 1#64)
      (bs := [0x4c#8, 0x8d#8, 0x60#8, 0x01#8]) (base := .rax) (dst := .r12) (rb := rb17)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x6a [0x4c#8, 0x8d#8, 0x60#8, 0x01#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs20 ?_)
    let rb18 := rb17.writeReg64 .r12 (rb17.readReg64 .rax + 1#64)
    let newTid : BitVec 64 := counter + 1#64
    have hNewTidNe : newTid ≠ 0#64 := fun h => hCntNe (by dsimp only [newTid] at h; bv_omega)
    have hrb18_r12 : rb18.readReg64 .r12 = newTid := by
      dsimp only [rb18, rb17, rb16, newTid]
      rw [readReg64_writeReg64_eq, readReg64_setRFlags, readReg64_writeReg64_eq]
    have hrb18_rax : rb18.readReg64 .rax = counter := by
      dsimp only [rb18, rb17, rb16]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_setRFlags, readReg64_writeReg64_eq]
    -- +0x6e (9B): lock cmpxchg COUNTER(%rip), r12 (reloc at 0x73 = 115)
    dsimp only [List.length]; rw [show base + 0x6a#64 + BitVec.ofNat 64 4 = base + 0x6e#64 by bv_omega]
    let rCnt2 : RelocSite :=
      { offset := 115, kind := .pc32, target := .atom threadIdCounterAtomId 0, addend := -4 }
    have hCntRel2 := codeAtomLoaded_pc32_instr (atom := stderrRefWriteAllAtom) (pl := pl)
      (off := 0x6e) (pfx := [0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8]) (r := rCnt2)
      (hmem := by decide +kernel) (hoff := rfl) (hkind := rfl) (hadd := rfl)
      (hnotTls := by unfold notTlsPaired; decide +kernel)
      (hno0 := by decide +kernel) (hpfx := by decide +kernel) (hlen := by decide +kernel)
    let dispCnt2 := X86.Obj.relocWord32 .pc32 (base + 0x6e#64 + 5#64) counterAddr (-4)
    refine X86.Reaches.mono_pre
      (P' := ⌜base + 0x6e#64 + 9#64 + dispCnt2.signExtend 64 = counterAddr⌝ ∗
        X86.codeAt (base + 0x6e#64) ([0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8] ++ X86.Obj.leBytes32 dispCnt2) ∗ _)
      (by
        dsimp only [List.length] at hCntRel2
        have hTgtEq : pl.codeTargetBase rCnt2.target = counterAddr := by
          simp only [rCnt2, counterAddr, LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget,
            LinkPlacement.targetBase, Bool.false_eq_true, ↓reduceIte]; bv_omega
        rw [show pl.atomAddr stderrRefWriteAllAtom.id = base from rfl,
            show BitVec.ofNat 64 0x6e = 0x6e#64 from rfl,
            show BitVec.ofNat 64 5 = 5#64 from rfl,
            show BitVec.ofNat 64 (5 + 4) = 9#64 from rfl, hTgtEq] at hCntRel2
        have hdup := X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
          (X86.sepConj_mono_left _ (X86.Entails.trans hCode hCntRel2))
        refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
        sep_perm) ?_
    refine X86.Reaches.pure_left fun hCntEq2 => ?_
    have hs21 := step_lock_cmpxchg64_ripRel_eq (cfg := runCfg) (pc := base + 0x6e#64)
      (disp := dispCnt2.signExtend 64) (vOld := counter)
      (bs := [0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8] ++ X86.Obj.leBytes32 dispCnt2)
      (src := .r12) (rb := rb18)
      (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
      (by
        have hlen : ([0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8] ++ X86.Obj.leBytes32 dispCnt2).length = 9 := by
          simp [X86.Obj.leBytes32]
        rw [hlen]; exact decode_lock_cmpxchg_r12_rip32_leBytes32 dispCnt2)
      hrb18_rax
    dsimp only at hs21
    have hlen21 : ([0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8] ++ X86.Obj.leBytes32 dispCnt2).length = 9 := by
      simp [X86.Obj.leBytes32]
    rw [hlen21, show BitVec.ofNat 64 9 = 9#64 from rfl, hCntEq2, hrb18_r12] at hs21
    refine bind_at (reaches_conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hs21)) ?_
    refine X86.Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
    let rb19 := rb18.setRFlags (X86.computeSub .Q64 counter counter false rb18.rflags.df).2
    -- +0x77 (2B): jne +0x60 (not taken: zf = true)
    rw [show base + 0x6e#64 + 9#64 = base + 0x77#64 by bv_omega]
    have hs22 := step_jcc_rel (cfg := runCfg) (pc := base + 0x77#64) (disp := -0x19#64)
      (bs := [0x75#8, 0xe7#8]) (cc := .ne) (rb := rb19)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x77 [0x75#8, 0xe7#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs22 ?_)
    dsimp only [List.length]; have hpc23 : (if X86.evalCond .ne rb19.rflags then
        base + 0x77#64 + BitVec.ofNat 64 2 + -0x19#64
      else base + 0x77#64 + BitVec.ofNat 64 2) =
        base + 0x79#64 := by
      have hzf : rb19.rflags.zf = true := by
        show (X86.computeSub .Q64 counter counter false rb18.rflags.df).2.zf = true
        rw [computeSub_q64_zf]; simp
      simp only [X86.evalCond, hzf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
    rw [hpc23]
    -- +0x79 (3B): mov [rcx], r12 (`tidAddr := newTid`)
    have hs23 := step_store64_reg_ptsTo (cfg := runCfg) (pc := base + 0x79#64) (disp := 0#64)
      (bs := [0x4c#8, 0x89#8, 0x21#8]) (base := .rcx) (src := .r12)
      (rb := rb19) (vOld := tid) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hs23
    rw [show rb19.readReg64 .rcx + 0#64 = tidAddr by
          dsimp only [rb19, rb18, rb17, rb16, rb15]
          repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
          rw [hrb14_rax]; bv_omega,
        show rb19.readReg64 .r12 = newTid by
          dsimp only [rb19]; rw [readReg64_setRFlags]; exact hrb18_r12] at hs23
    refine (step_in_ctx (hcode 0x79 [0x4c#8, 0x89#8, 0x21#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs23 ?_)
    -- +0x7c (3B): mov rax, [rbx] (`rax := 0`, from `StderrLockUnlocked`)
    dsimp only [List.length]; rw [show base + 0x79#64 + BitVec.ofNat 64 3 = base + 0x7c#64 by bv_omega]
    have hs24 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x7c#64) (disp := 0#64)
      (bs := [0x48#8, 0x8b#8, 0x03#8]) (base := .rbx) (dst := .rax)
      (rb := rb19) (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hs24
    rw [show rb19.readReg64 .rbx + 0#64 = lockPtr by
          dsimp only [rb19, rb18, rb17, rb16, rb15]
          repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])
          rw [hrb14_rbx]; bv_omega] at hs24
    refine step_in_ctx (hcode 0x7c [0x48#8, 0x8b#8, 0x03#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs24 ?_ (by dsimp only [StderrLockUnlocked]; sep_perm)
    let rb20 := rb19.writeReg64 .rax 0#64
    -- +0x7f (3B): cmp r12, rax (`newTid ≠ 0 -> zf = false`)
    dsimp only [List.length]; rw [show base + 0x7c#64 + BitVec.ofNat 64 3 = base + 0x7f#64 by bv_omega]
    have hs25 := step_cmp64_reg (cfg := runCfg) (pc := base + 0x7f#64)
      (bs := [0x49#8, 0x39#8, 0xc4#8]) (lhs := .r12) (rhs := .rax) (rb := rb20)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x7f [0x49#8, 0x39#8, 0xc4#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs25 ?_)
    let rb21 := rb20.setRFlags
      (X86.computeSub .Q64 (rb20.readReg64 .r12) (rb20.readReg64 .rax) false rb20.rflags.df).2
    -- +0x82 (2B): je +0x37 (not taken -> falls through to +0x84!)
    dsimp only [List.length]; rw [show base + 0x7f#64 + BitVec.ofNat 64 3 = base + 0x82#64 by bv_omega]
    have hs26 := step_jcc_rel (cfg := runCfg) (pc := base + 0x82#64) (disp := -0x4d#64)
      (bs := [0x74#8, 0xb3#8]) (cc := .e) (rb := rb21)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x82 [0x74#8, 0xb3#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs26 ?_)
    dsimp only [List.length]; have hpcJoin : (if X86.evalCond .e rb21.rflags then
        base + 0x82#64 + BitVec.ofNat 64 2 + -0x4d#64
      else base + 0x82#64 + BitVec.ofNat 64 2) =
        base + 0x84#64 := by
      have hzf : rb21.rflags.zf = false := by
        dsimp only [rb21, rb20]
        rw [rflags_setRFlags,
            show (rb19.writeReg64 .rax 0#64).readReg64 .r12 = newTid by
              rw [readReg64_writeReg64_ne _ (by decide)]; dsimp only [rb19]; rw [readReg64_setRFlags]; exact hrb18_r12,
            readReg64_writeReg64_eq, computeSub_q64_zf]
        simp [hNewTidNe]
      simp only [X86.evalCond, hzf, Bool.false_eq_true, ↓reduceIte]; bv_omega
    rw [hpcJoin]
    have hrb21_df : rb21.rflags.df = false := by
      dsimp only [rb21]; rw [rflags_setRFlags, computeSub_q64_df]
      dsimp only [rb20]; rw [rflags_writeReg64]
      dsimp only [rb19]; rw [rflags_setRFlags, computeSub_q64_df]
      dsimp only [rb18]; rw [rflags_writeReg64]
      dsimp only [rb17]; rw [rflags_setRFlags, computeSub_q64_df]
      dsimp only [rb16, rb15]; rw [rflags_writeReg64, rflags_writeReg64]
      exact hrb14_df
    have hTail := stderrRef_lock_call_unlock (runCfg := runCfg) (pl := pl) (ctx := ctx)
      (P := P) (Q := Q) (rb0 := rb0) (rbCur := rb21) (retAddr := retAddr)
      (lockPtr := lockPtr) (bufPtr := bufPtr) (bufLen := bufLen) (tid := newTid) (tp := tp)
      (cap := cap) (writeStackNeed := writeStackNeed)
      hCode hNoExt hCap hCap264 (by dsimp only [rsp0] at hcapLe; omega) hSpGe8 hAlign
      (by dsimp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15]; (repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])); exact hrb14_rsp)
      (by dsimp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15]; (repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])); exact hrb14_rbx)
      (by dsimp only [rb21, rb20, rb19]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide), readReg64_setRFlags]; exact hrb18_r12)
      (by dsimp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15]; (repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])); exact hrb14_r13)
      (by dsimp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15]; (repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])); exact hrb14_r14)
      (by dsimp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15]; (repeat (first | rw [readReg64_setRFlags] | rw [readReg64_writeReg64_ne _ (by decide)])); exact hrb14_r15)
      hrb21_df hDf0 hUnix
    refine reaches_conseq (by dsimp only [StderrLockUnlocked, sp, rsp0]; simp only [tlsRes_some]; sep_perm)
      (hPackPost newTid newTid (Or.inl hNewTidNe))
      (X86.Reaches.frame
        (X86.codeAt base linkedBytes ∗
          X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
          X86.ptsToU64 tp .discarded tp ∗
          X86.ptsToU64 tidAddr .full newTid ∗ X86.ptsToU64 counterAddr .full newTid) hTail)
  · -- Fast path (`tid ≠ 0`): je +0x4a NOT taken -> falls through to +0x2f!
    dsimp only [List.length]; have hpcFast : (if X86.evalCond .e rb14.rflags then
        base + 0x2d#64 + BitVec.ofNat 64 2 + 0x1b#64
      else base + 0x2d#64 + BitVec.ofNat 64 2) =
        base + 0x2f#64 := by
      simp only [X86.evalCond, hrb14_zf, beq_iff_eq, hTid0, ↓reduceIte]; bv_omega
    rw [hpcFast]
    -- +0x2f (3B): mov rax, [rbx] (`rax := 0`)
    have hs15 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x2f#64) (disp := 0#64)
      (bs := [0x48#8, 0x8b#8, 0x03#8]) (base := .rbx) (dst := .rax)
      (rb := rb14) (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hs15
    rw [show rb14.readReg64 .rbx + 0#64 = lockPtr by rw [hrb14_rbx]; bv_omega] at hs15
    refine step_in_ctx (hcode 0x2f [0x48#8, 0x8b#8, 0x03#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs15 ?_ (by dsimp only [StderrLockUnlocked]; sep_perm)
    let rb15 := rb14.writeReg64 .rax 0#64
    -- +0x32 (3B): cmp r12, rax (`tid ≠ 0 -> zf = false`)
    dsimp only [List.length]; rw [show base + 0x2f#64 + BitVec.ofNat 64 3 = base + 0x32#64 by bv_omega]
    have hs16 := step_cmp64_reg (cfg := runCfg) (pc := base + 0x32#64)
      (bs := [0x49#8, 0x39#8, 0xc4#8]) (lhs := .r12) (rhs := .rax) (rb := rb15)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x32 [0x49#8, 0x39#8, 0xc4#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs16 ?_)
    let rb16 := rb15.setRFlags
      (X86.computeSub .Q64 (rb15.readReg64 .r12) (rb15.readReg64 .rax) false rb15.rflags.df).2
    -- +0x35 (2B): jne +0x84 (taken!)
    dsimp only [List.length]; rw [show base + 0x32#64 + BitVec.ofNat 64 3 = base + 0x35#64 by bv_omega]
    have hs17 := step_jcc_rel (cfg := runCfg) (pc := base + 0x35#64) (disp := 0x4d#64)
      (bs := [0x75#8, 0x4d#8]) (cc := .ne) (rb := rb16)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine (step_in_ctx (hcode 0x35 [0x75#8, 0x4d#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs17 ?_)
    dsimp only [List.length]; have hpcJoin : (if X86.evalCond .ne rb16.rflags then
        base + 0x35#64 + BitVec.ofNat 64 2 + 0x4d#64
      else base + 0x35#64 + BitVec.ofNat 64 2) =
        base + 0x84#64 := by
      have hzf : rb16.rflags.zf = false := by
        dsimp only [rb16, rb15]
        rw [rflags_setRFlags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, hrb14_r12, computeSub_q64_zf]
        simp [hTid0]
      simp only [X86.evalCond, hzf, Bool.not_false, ↓reduceIte]; bv_omega
    rw [hpcJoin]
    have hrb16_df : rb16.rflags.df = false := by
      dsimp only [rb16]; rw [rflags_setRFlags, computeSub_q64_df]; dsimp only [rb15]; rw [rflags_writeReg64]; exact hrb14_df
    have hTail := stderrRef_lock_call_unlock (runCfg := runCfg) (pl := pl) (ctx := ctx)
      (P := P) (Q := Q) (rb0 := rb0) (rbCur := rb16) (retAddr := retAddr)
      (lockPtr := lockPtr) (bufPtr := bufPtr) (bufLen := bufLen) (tid := tid) (tp := tp)
      (cap := cap) (writeStackNeed := writeStackNeed)
      hCode hNoExt hCap hCap264 (by dsimp only [rsp0] at hcapLe; omega) hSpGe8 hAlign
      (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_rsp)
      (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_rbx)
      (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_r12)
      (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_r13)
      (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_r14)
      (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_r15)
      hrb16_df hDf0 hUnix
    refine reaches_conseq (by dsimp only [StderrLockUnlocked, sp, rsp0]; simp only [tlsRes_some]; sep_perm)
      (hPackPost tid counter hTidOrCnt)
      (X86.Reaches.frame
        (X86.codeAt base linkedBytes ∗
          X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
          X86.ptsToU64 tp .discarded tp ∗
          X86.ptsToU64 tidAddr .full tid ∗ X86.ptsToU64 counterAddr .full counter) hTail)

set_option maxHeartbeats 600000 in
/-- Fast-path proof of `<&Stderr as std::io::Write>::write_all` (`stderrRefWriteAllAtom`) when the
    current thread's TLS id slot `tp + threadIdSym` is already initialized to a nonzero `tid ≠ 0#64`
    (e.g., after `std::rt::lang_start_internal` sets `tid = 1#64`). Takes fractional `qTid : Dfrac`
    on `tp + threadIdSym` and requires zero ownership of `ThreadId::new::COUNTER`, allowing
    read-only sharing with `std::io::stdio::_print` under `lsStage5Shared`. -/
public theorem stderrRefWriteAll_tidInit_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (selfRef selfPtr lockPtr bufPtr bufLen tp tid : BitVec 64)
    (qRef qSelf qTid : Dfrac) (P Q : X86.SepProp) (writeStackNeed : Nat)
    (hTidNe : tid ≠ 0#64)
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hUnix : FnSpecAt runCfg (pl.atomAddr unixStderrWriteAllAtom.id) ctx
      (unixStderrWriteAllFnSpec bufPtr bufLen P Q writeStackNeed (some tp))) :
    let tidAddr := tp + pl.codeTargetBase (.sym threadIdSym false)
    let Pre :=
      X86.ptsToU64 selfRef qRef selfPtr ∗
      X86.ptsToU64 selfPtr qSelf lockPtr ∗
      TlsSelfPtr tp ∗
      StderrLockUnlocked lockPtr ∗
      X86.ptsToU64 tidAddr qTid tid ∗
      P
    let Post := fun ret : BitVec 64 =>
      ⌜ret = 0#64⌝ ∗
      X86.ptsToU64 selfRef qRef selfPtr ∗
      X86.ptsToU64 selfPtr qSelf lockPtr ∗
      TlsSelfPtr tp ∗
      StderrLockUnlocked lockPtr ∗
      X86.ptsToU64 tidAddr qTid tid ∗
      Q
    FnSpecAt runCfg (pl.atomAddr stderrRefWriteAllAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := 128 + writeStackNeed
        tls := some tp
        spec := stderrRefWriteAllV4Spec selfRef bufPtr bufLen Pre Post } := by
  intro tidAddr Pre Post rb0 retAddr cap hAlign hDf0 hCap
  dsimp only [Pre, Post, stderrRefWriteAllV4Spec, TlsSelfPtr] at hCap ⊢
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  let base := pl.atomAddr stderrRefWriteAllAtom.id
  let rsp0 := rb0.readReg64 .rsp
  let sp := rsp0 - 40#64
  refine X86.Reaches.mono_pre
    (P' := ⌜rb0.readReg64 .rdi = selfRef ∧ rb0.readReg64 .rsi = bufPtr ∧ rb0.readReg64 .rdx = bufLen⌝ ∗
      ⌜cap ≤ 2 ^ 64⌝ ∗ ⌜(rsp0 - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      CodeAtomLoaded stderrRefWriteAllAtom pl ∗
      (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
        X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
        X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗
        X86.ptsToU64 tidAddr qTid tid ∗ P))
    (by
      have hlen := X86.extract_pers (X86.stackBytes_length_le rsp0 cap)
      have hva := X86.extract_pers (X86.stackBytes_va_bound (rsp := rsp0) (cap := cap) (by omega))
      have hdup := X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCode)
      refine X86.Entails.trans (X86.sepConj_mono hdup (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ (X86.Entails.trans hlen (X86.sepConj_mono_right _ hva)))))))) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hRdi, hRsi, hRdx⟩ =>
    X86.Reaches.pure_left fun hCap264 => X86.Reaches.pure_left fun hVa => ?_
  have hcapLe : cap ≤ rsp0.toNat := by
    have hlim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    by_cases hle : cap ≤ rsp0.toNat
    · exact hle
    · have hwrap : (rsp0 - BitVec.ofNat 64 cap).toNat = 2 ^ 64 + rsp0.toNat - cap := by
        rw [BitVec.toNat_sub]; simp [Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega)]
        omega
      omega
  have hSpGe8 : 8 ≤ (rsp0 - 40#64).toNat := by
    have hspToNat : (rsp0 - 40#64).toNat = rsp0.toNat - 40 := by
      rw [BitVec.toNat_sub]; simp; omega
    omega
  refine reaches_codeAtomLoaded_elim fun linkedBytes hreal => ?_
  have hcode : ∀ (off : Nat) (bs : List (BitVec 8)),
      sliceHasNoReloc stderrRefWriteAllAtom.relocs off bs.length = true →
      (stderrRefWriteAllAtom.bytes.drop off).take bs.length = bs →
      off + bs.length ≤ stderrRefWriteAllAtom.bytes.length →
      ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs :=
    fun off bs hno hsl hlen => X86.Entails.trans hCode (codeAtomLoaded_slice_bytes off bs hno hsl hlen)
  have hSplit40 : X86.stackBytes rsp0 cap ⊢
      X86.stackBytes sp (cap - 40) ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 :=
    X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 40) (by omega))
      (X86.sepConj_mono_right _ (split_40_frame rsp0))
  refine X86.Reaches.mono_pre
    (P' := ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
      X86.regsOwn rb0 ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes sp (cap - 40) ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗
      X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
      X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗
      X86.ptsToU64 tidAddr qTid tid ∗ P)
    (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ X86.stackBytes rsp0 cap ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hSplit40) ?_
      sep_perm) ?_
  -- Prologue: +0x00..+0x14
  have hcode0 : ctx ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using hcode 0 [0x55#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs0 := X86.step_push_reg64 (cfg := runCfg) (pc := base)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs0; rw [show rb0.readReg64 .rsp = rsp0 from rfl] at hs0
  refine (step_in_ctx hcode0 hs0 ?_)
  let rb1 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  dsimp only [List.length]; rw [show base + BitVec.ofNat 64 1 = base + 1#64 by bv_omega]
  have hs1 := step_mov64_reg (cfg := runCfg) (pc := base + 1#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 1 [0x48#8, 0x89#8, 0xe5#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs1 ?_)
  let rb2 := rb1.writeReg64 .rbp (rsp0 - 8#64)
  dsimp only [List.length]; rw [show base + 1#64 + BitVec.ofNat 64 3 = base + 4#64 by bv_omega]
  have hs2 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 4#64)
    (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb2) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs2
  rw [show rb2.readReg64 .rsp - 8#64 = rsp0 - 16#64 by
        dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; bv_omega,
      show rb2.readReg64 .r15 = rb0.readReg64 .r15 by
        dsimp only [rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs2
  refine (step_in_ctx (hcode 4 [0x41#8, 0x57#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs2 ?_)
  let rb3 := rb2.writeReg64 .rsp (rsp0 - 16#64)
  dsimp only [List.length]; rw [show base + 4#64 + BitVec.ofNat 64 2 = base + 6#64 by bv_omega]
  have hs3 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 6#64)
    (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb3) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs3
  rw [show rb3.readReg64 .rsp - 8#64 = rsp0 - 24#64 by
        dsimp only [rb3]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb3.readReg64 .r14 = rb0.readReg64 .r14 by
        dsimp only [rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs3
  refine (step_in_ctx (hcode 6 [0x41#8, 0x56#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs3 ?_)
  let rb4 := rb3.writeReg64 .rsp (rsp0 - 24#64)
  dsimp only [List.length]; rw [show base + 6#64 + BitVec.ofNat 64 2 = base + 8#64 by bv_omega]
  have hs4 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 8#64)
    (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb4) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs4
  rw [show rb4.readReg64 .rsp - 8#64 = rsp0 - 32#64 by
        dsimp only [rb4]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb4.readReg64 .r12 = rb0.readReg64 .r12 by
        dsimp only [rb4, rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs4
  refine (step_in_ctx (hcode 8 [0x41#8, 0x54#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs4 ?_)
  let rb5 := rb4.writeReg64 .rsp (rsp0 - 32#64)
  dsimp only [List.length]; rw [show base + 8#64 + BitVec.ofNat 64 2 = base + 0xa#64 by bv_omega]
  have hs5 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64)
    (bs := [0x53#8]) (src := .rbx) (rb := rb5) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs5
  rw [show rb5.readReg64 .rsp - 8#64 = rsp0 - 40#64 by
        dsimp only [rb5]; rw [readReg64_writeReg64_eq]; bv_omega,
      show rb5.readReg64 .rbx = rb0.readReg64 .rbx by
        dsimp only [rb5, rb4, rb3, rb2, rb1]; repeat rw [readReg64_writeReg64_ne _ (by decide)]] at hs5
  refine (step_in_ctx (hcode 0xa [0x53#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs5 ?_)
  let rb6 := rb5.writeReg64 .rsp (rsp0 - 40#64)
  dsimp only [List.length]; rw [show base + 0xa#64 + BitVec.ofNat 64 1 = base + 0xb#64 by bv_omega]
  have hs6 := step_mov64_reg (cfg := runCfg) (pc := base + 0xb#64)
    (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (rb := rb6)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xb [0x49#8, 0x89#8, 0xd6#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs6 ?_)
  let rb7 := rb6.writeReg64 .r14 (rb6.readReg64 .rdx)
  dsimp only [List.length]; rw [show base + 0xb#64 + BitVec.ofNat 64 3 = base + 0xe#64 by bv_omega]
  have hs7 := step_mov64_reg (cfg := runCfg) (pc := base + 0xe#64)
    (bs := [0x49#8, 0x89#8, 0xf7#8]) (dst := .r15) (src := .rsi) (rb := rb7)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0xe [0x49#8, 0x89#8, 0xf7#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs7 ?_)
  let rb8 := rb7.writeReg64 .r15 (rb7.readReg64 .rsi)
  dsimp only [List.length]; rw [show base + 0xe#64 + BitVec.ofNat 64 3 = base + 0x11#64 by bv_omega]
  have hs8 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x11#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x07#8]) (base := .rdi) (dst := .rax)
    (rb := rb8) (q := qRef) (v := selfPtr) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs8
  rw [show rb8.readReg64 .rdi + 0#64 = selfRef by
    have h : rb8.readReg64 .rdi = rb0.readReg64 .rdi := by
      dsimp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
      repeat rw [readReg64_writeReg64_ne _ (by decide)]
    rw [h, hRdi]; bv_omega] at hs8
  refine (step_in_ctx (hcode 0x11 [0x48#8, 0x8b#8, 0x07#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs8 ?_)
  let rb9 := rb8.writeReg64 .rax selfPtr
  dsimp only [List.length]; rw [show base + 0x11#64 + BitVec.ofNat 64 3 = base + 0x14#64 by bv_omega]
  have hs9 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x14#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x18#8]) (base := .rax) (dst := .rbx)
    (rb := rb9) (q := qSelf) (v := lockPtr) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs9
  rw [show rb9.readReg64 .rax + 0#64 = selfPtr by dsimp only [rb9]; rw [readReg64_writeReg64_eq]; bv_omega] at hs9
  refine (step_in_ctx (hcode 0x14 [0x48#8, 0x8b#8, 0x18#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs9 ?_)
  let rb10 := rb9.writeReg64 .rbx lockPtr
  -- +0x17..+0x26 (16B): Local-Exec TLSGD (`mov rax, %fs:0x0` + `lea rax, [rax + tpoff]`)
  dsimp only [List.length]; rw [show base + 0x14#64 + BitVec.ofNat 64 3 = base + 0x17#64 by bv_omega]
  let rTls1 : RelocSite :=
    { offset := 27, kind := .tlsgd, target := .sym threadIdSym false, addend := -4 }
  let rTls2 : RelocSite :=
    { offset := 35, kind := .plt32, target := .sym "__tls_get_addr" false, addend := -4 }
  have hsortTls : ∃ rest, sortRelocsByOffset stderrRefWriteAllAtom.relocs = rTls1 :: rTls2 :: rest :=
    ⟨(sortRelocsByOffset stderrRefWriteAllAtom.relocs).drop 2, by decide +kernel⟩
  rcases hsortTls with ⟨restTls, hsortTlsEq⟩
  obtain ⟨hTlsRange, hTlsTake16⟩ := codeAtomRealizesSlice_head_tlsgd hreal hsortTlsEq rfl
    (by decide) rfl (by decide)
  let tpoff := X86.Obj.relocWord32 .tlsgd 0#64 (pl.codeTargetBase rTls1.target) (-4)
  have hTpOffEq : tpoff.signExtend 64 = pl.codeTargetBase (.sym threadIdSym false) :=
    signExtend64_relocWord32_tlsgd rfl hTlsRange
  have hTlsCode16 : X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + 0x17#64) (X86.Obj.tlsGdLe16Bytes tpoff) := by
    have hsub := codeAt_subslice (base := base) (bs := linkedBytes) (off := 23) (len := 16)
      (by rw [codeAtomRealizesSlice_len hreal]; decide +kernel) (codeAtomRealizesSlice_len_le264 hreal)
    have htake : (linkedBytes.drop 23).take 16 = X86.Obj.tlsGdLe16Bytes tpoff := hTlsTake16
    rw [htake] at hsub; exact hsub
  have hTlsSplit : X86.codeAt (base + 0x17#64) (X86.Obj.tlsGdLe16Bytes tpoff) ⊢
      X86.codeAt (base + 0x17#64) [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ∗
      X86.codeAt (base + 0x20#64) ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff) := by
    have heq : X86.Obj.tlsGdLe16Bytes tpoff =
        [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ++
        ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff) := by
      simp [X86.Obj.tlsGdLe16Bytes, X86.Obj.leBytes32]
    rw [heq, X86.codeAt_append (by simp [X86.Obj.leBytes32])]
    have h20 : base + 0x17#64 + BitVec.ofNat 64 9 = base + 0x20#64 := by bv_omega
    simpa [h20] using X86.Entails.rfl
  have hs10 := step_mov_fs0_rax (cfg := runCfg) (pc := base + 0x17#64) (fsVal := tp) (tpVal := tp)
    (rb := rb10) (dqFs := .discarded) (q := .discarded) (hNoExt _)
  dsimp only at hs10
  have hcode17 : X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + 0x17#64) [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
    X86.Entails.trans hTlsCode16 (X86.Entails.trans hTlsSplit (X86.sepConj_elim_left _ _))
  have hcode20 : X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + 0x20#64) ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff) :=
    X86.Entails.trans hTlsCode16 (X86.Entails.trans hTlsSplit (X86.sepConj_elim_right _ _))
  refine X86.Reaches.mono_pre (P' := X86.codeAt base linkedBytes ∗ _) (by sep_perm) ?_
  refine step_in_ctx (ctx := X86.codeAt base linkedBytes) hcode17 hs10 ?_ (by simp only [tlsRes_some]; sep_perm)
  let rb11 := rb10.writeReg64 .rax tp
  rw [show base + 0x17#64 + 9#64 = base + 0x20#64 by bv_omega]
  have hs11 := step_lea64_baseDisp (cfg := runCfg) (pc := base + 0x20#64)
    (disp := tpoff.signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff)
    (base := .rax) (dst := .rax) (rb := rb11)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by
      have hlen : ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff).length = 7 := by
        simp [X86.Obj.leBytes32]
      rw [hlen]; exact decode_lea_rax_disp32 tpoff)
  refine (step_in_ctx (ctx := X86.codeAt base linkedBytes) hcode20 hs11 ?_)
  refine X86.Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  let rb12 := rb11.writeReg64 .rax (rb11.readReg64 .rax + tpoff.signExtend 64)
  have hrb12_rax : rb12.readReg64 .rax = tidAddr := by
    dsimp only [rb12, rb11]; rw [readReg64_writeReg64_eq, readReg64_writeReg64_eq, hTpOffEq]
  -- +0x27 (3B): mov r12, [rax] (`tidAddr ↦ tid` with fractional `qTid`)
  have hpc12 : base + 0x20#64 + BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff).length =
      base + 0x27#64 := by
    have hlen : ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff).length = 7 := by
      simp [X86.Obj.leBytes32]
    rw [hlen]; bv_omega
  rw [hpc12]
  have hs12 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x27#64) (disp := 0#64)
    (bs := [0x4c#8, 0x8b#8, 0x20#8]) (base := .rax) (dst := .r12)
    (rb := rb12) (q := qTid) (v := tid) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs12
  rw [show rb12.readReg64 .rax + 0#64 = tidAddr by rw [hrb12_rax]; bv_omega] at hs12
  refine (step_in_ctx (hcode 0x27 [0x4c#8, 0x8b#8, 0x20#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs12 ?_)
  let rb13 := rb12.writeReg64 .r12 tid
  -- +0x2a (3B): test r12, r12
  dsimp only [List.length]; rw [show base + 0x27#64 + BitVec.ofNat 64 3 = base + 0x2a#64 by bv_omega]
  have hs13 := step_test64_self (cfg := runCfg) (pc := base + 0x2a#64)
    (bs := [0x4d#8, 0x85#8, 0xe4#8]) (r := .r12) (rb := rb13)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x2a [0x4d#8, 0x85#8, 0xe4#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs13 ?_)
  refine reaches_agree_elim fun rb14 hAg14 => ?_
  have hrb14_rbx : rb14.readReg64 .rbx = lockPtr := by
    rw [agreeExcept_af_gpr hAg14 .rbx, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10]
    repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
  have hrb14_r12 : rb14.readReg64 .r12 = tid := by
    rw [agreeExcept_af_gpr hAg14 .r12, readReg64_setRFlags]
    dsimp only [rb13]; rw [readReg64_writeReg64_eq]
  have hrb14_r13 : rb14.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [agreeExcept_af_gpr hAg14 .r13, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    repeat rw [readReg64_writeReg64_ne _ (by decide)]
  have hrb14_r14 : rb14.readReg64 .r14 = bufLen := by
    rw [agreeExcept_af_gpr hAg14 .r14, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
    exact hRdx
  have hrb14_r15 : rb14.readReg64 .r15 = bufPtr := by
    rw [agreeExcept_af_gpr hAg14 .r15, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
    exact hRsi
  have hrb14_rsp : rb14.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg14 .rsp, readReg64_setRFlags]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6]
    repeat (first | rw [readReg64_writeReg64_eq] | rw [readReg64_writeReg64_ne _ (by decide)])
  have hrb14_df : rb14.rflags.df = false := by
    rw [agreeExcept_af_df hAg14]
    show (X86.computeLogicFlags .Q64 (rb13.readReg64 .r12) rb13.rflags.df).1.df = false
    rw [computeLogicFlags_df]
    dsimp only [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    repeat rw [rflags_writeReg64]; exact hDf0
  have hrb14_zf : rb14.rflags.zf = (tid == 0#64) := by
    rw [agreeExcept_af_zf hAg14]
    show (X86.computeLogicFlags .Q64 (rb13.readReg64 .r12) rb13.rflags.df).1.zf = (tid == 0#64)
    rw [show rb13.readReg64 .r12 = tid from readReg64_writeReg64_eq _ _ _, computeLogicFlags_q64_zf]
  -- +0x2d (2B): je +0x4a (not taken since `tid ≠ 0#64`)
  dsimp only [List.length]; rw [show base + 0x2a#64 + BitVec.ofNat 64 3 = base + 0x2d#64 by bv_omega]
  have hs14 := step_jcc_rel (cfg := runCfg) (pc := base + 0x2d#64) (disp := 0x1b#64)
    (bs := [0x74#8, 0x1b#8]) (cc := .e) (rb := rb14) (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x2d [0x74#8, 0x1b#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs14 ?_)
  dsimp only [List.length]
  have hpcFast : (if X86.evalCond .e rb14.rflags then
      base + 0x2d#64 + BitVec.ofNat 64 2 + 0x1b#64
    else base + 0x2d#64 + BitVec.ofNat 64 2) = base + 0x2f#64 := by
    simp only [X86.evalCond, hrb14_zf, beq_iff_eq, hTidNe, ↓reduceIte]; bv_omega
  rw [hpcFast]
  -- +0x2f (3B): mov rax, [rbx] (`rax := 0`)
  have hs15 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x2f#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x03#8]) (base := .rbx) (dst := .rax)
    (rb := rb14) (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs15
  rw [show rb14.readReg64 .rbx + 0#64 = lockPtr by rw [hrb14_rbx]; bv_omega] at hs15
  refine step_in_ctx (hcode 0x2f [0x48#8, 0x8b#8, 0x03#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs15 ?_
    (by dsimp only [StderrLockUnlocked]; sep_perm)
  let rb15 := rb14.writeReg64 .rax 0#64
  -- +0x32 (3B): cmp r12, rax (`tid ≠ 0 -> zf = false`)
  dsimp only [List.length]; rw [show base + 0x2f#64 + BitVec.ofNat 64 3 = base + 0x32#64 by bv_omega]
  have hs16 := step_cmp64_reg (cfg := runCfg) (pc := base + 0x32#64)
    (bs := [0x49#8, 0x39#8, 0xc4#8]) (lhs := .r12) (rhs := .rax) (rb := rb15)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x32 [0x49#8, 0x39#8, 0xc4#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs16 ?_)
  let rb16 := rb15.setRFlags
    (X86.computeSub .Q64 (rb15.readReg64 .r12) (rb15.readReg64 .rax) false rb15.rflags.df).2
  -- +0x35 (2B): jne +0x84 (taken!)
  dsimp only [List.length]; rw [show base + 0x32#64 + BitVec.ofNat 64 3 = base + 0x35#64 by bv_omega]
  have hs17 := step_jcc_rel (cfg := runCfg) (pc := base + 0x35#64) (disp := 0x4d#64)
    (bs := [0x75#8, 0x4d#8]) (cc := .ne) (rb := rb16) (hNoExt _) (by decide) (by decide) (by decide)
  refine (step_in_ctx (hcode 0x35 [0x75#8, 0x4d#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) hs17 ?_)
  dsimp only [List.length]
  have hpcJoin : (if X86.evalCond .ne rb16.rflags then
      base + 0x35#64 + BitVec.ofNat 64 2 + 0x4d#64
    else base + 0x35#64 + BitVec.ofNat 64 2) = base + 0x84#64 := by
    have hzf : rb16.rflags.zf = false := by
      dsimp only [rb16, rb15]
      rw [rflags_setRFlags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, hrb14_r12, computeSub_q64_zf]
      simp [hTidNe]
    simp only [X86.evalCond, hzf, Bool.not_false, ↓reduceIte]; bv_omega
  rw [hpcJoin]
  have hrb16_df : rb16.rflags.df = false := by
    dsimp only [rb16]; rw [rflags_setRFlags, computeSub_q64_df]; dsimp only [rb15]; rw [rflags_writeReg64]; exact hrb14_df
  have hTail := stderrRef_lock_call_unlock (runCfg := runCfg) (pl := pl) (ctx := ctx)
    (P := P) (Q := Q) (rb0 := rb0) (rbCur := rb16) (retAddr := retAddr)
    (lockPtr := lockPtr) (bufPtr := bufPtr) (bufLen := bufLen) (tid := tid) (tp := tp)
    (cap := cap) (writeStackNeed := writeStackNeed)
    hCode hNoExt hCap hCap264 (by dsimp only [rsp0] at hcapLe; omega) hSpGe8 hAlign
    (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_rsp)
    (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_rbx)
    (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_r12)
    (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_r13)
    (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_r14)
    (by dsimp only [rb16, rb15]; rw [readReg64_setRFlags, readReg64_writeReg64_ne _ (by decide)]; exact hrb14_r15)
    hrb16_df hDf0 hUnix
  refine reaches_conseq (by dsimp only [StderrLockUnlocked, sp, rsp0]; simp only [tlsRes_some]; sep_perm)
    (fun pc' => by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜pc' = retAddr⌝ ∗
          ((∃ₛ rb' : X86Regs,
            ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
            X86.stackBytes rsp0 cap ∗
            ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
            StderrLockUnlocked lockPtr ∗ Q) ∗
          (X86.codeAt base linkedBytes ∗
            X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
            X86.ptsToU64 tp .discarded tp ∗
            X86.ptsToU64 tidAddr qTid tid)))
        (X86.sepConj_mono_right _ ?_)
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
          (X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
            X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗
            X86.ptsToU64 tidAddr qTid tid ∗ Q)) ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (0#64 : BitVec 64))
      refine X86.pure_sepConj_elim_left fun hret => ?_
      exact X86.pure_sepConj_intro_left hret (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))
    (X86.Reaches.frame
      (X86.codeAt base linkedBytes ∗
        X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
        X86.ptsToU64 tp .discarded tp ∗
        X86.ptsToU64 tidAddr qTid tid) hTail)

end CaseStudies.Hashbrown.X86
