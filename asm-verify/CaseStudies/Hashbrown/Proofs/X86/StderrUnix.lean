/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.StderrWriteAll

import CaseStudies.Hashbrown.Proofs.X86.StepHelpers
import ProofLib.Core.BV.Addr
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

/-! ## 1. Private Flag, Register, Byte, & Relocation Helpers -/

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
    (X86.computeLogicFlags sz v df).1.df = df := by
  cases sz <;> cases df <;> rfl

private theorem readReg64_writeReg64_cond (rb : X86Regs) (r1 r2 : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r2 v).readReg64 r1 = match r1, r2 with
    | .rax, .rax | .rcx, .rcx | .rdx, .rdx | .rbx, .rbx
    | .rsp, .rsp | .rbp, .rbp | .rsi, .rsi | .rdi, .rdi
    | .r8, .r8 | .r9, .r9 | .r10, .r10 | .r11, .r11
    | .r12, .r12 | .r13, .r13 | .r14, .r14 | .r15, .r15 => v
    | _, _ => rb.readReg64 r1 := by
  cases r1 <;> cases r2 <;> rfl

private theorem readReg64_setRFlags (rb : X86Regs) (fl : RFlags) (r : Reg64) :
    (rb.setRFlags fl).readReg64 r = rb.readReg64 r := by
  cases rb; rfl

private theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := by
  cases rb; cases r <;> rfl

private theorem rflags_setRFlags (rb : X86Regs) (fl : RFlags) :
    (rb.setRFlags fl).rflags = fl := by
  cases rb; rfl

private theorem rflags_with_cf_df (fl : RFlags) (c : Bool) :
    ({ fl with cf := c } : RFlags).df = fl.df := by
  cases fl; rfl

private theorem rflags_with_cf_zf (fl : RFlags) (c : Bool) :
    ({ fl with cf := c } : RFlags).zf = fl.zf := by
  cases fl; rfl

private theorem computeSub_q64_zf (a b : BitVec 64) (df : Bool) :
    (X86.computeSub .Q64 a b false df).2.zf = (a == b) := by
  simp only [X86.computeSub, X86.opSizeMask, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, and_ff64]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := fun heq => h (by bv_addr [heq])
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem computeSub_q64_cf_self (a : BitVec 64) (df : Bool) :
    (X86.computeSub .Q64 a a false df).2.cf = false := by
  change decide ((a &&& X86.opSizeMask .Q64).toNat < (a &&& X86.opSizeMask .Q64).toNat + 0) = false
  exact decide_eq_false (by omega)

private theorem computeSub_q64_df (a b : BitVec 64) (df : Bool) :
    (X86.computeSub .Q64 a b false df).2.df = df := by
  cases df <;> rfl

private theorem computeSub_d32_zf_0_0 (df : Bool) :
    (X86.computeSub .D32 ((0#32).zeroExtend 64) ((0#32).zeroExtend 64) false df).2.zf = true := by
  cases df <;> decide

private theorem computeSub_d32_zf_1_1 (df : Bool) :
    (X86.computeSub .D32 ((1#32).zeroExtend 64) 1#64 false df).2.zf = true := by
  cases df <;> decide

private theorem computeSub_d32_zf_1_2 (df : Bool) :
    (X86.computeSub .D32 (((1#32).zeroExtend 64).truncate 32 |>.zeroExtend 64)
      (2#64 &&& X86.opSizeMask .D32) false df).2.zf = false := by
  cases df <;> decide

private theorem computeSub_d32_df (a b : BitVec 64) (df : Bool) :
    (X86.computeSub .D32 a b false df).2.df = df := by
  cases df <;> rfl

private theorem computeAdd_q64_df (a b : BitVec 64) (df : Bool) :
    (X86.computeAdd .Q64 a b false df).2.df = df := by
  cases df <;> rfl

private theorem bv64_add_ofNat (base a : BitVec 64) (n : Nat) (c : BitVec 64)
    (h : a + BitVec.ofNat 64 n = c := by rfl) :
    base + a + BitVec.ofNat 64 n = base + c := by
  rw [BitVec.add_assoc, h]

private theorem bv64_add_ofNat_disp (base a disp c : BitVec 64) (n : Nat)
    (h : a + BitVec.ofNat 64 n + disp = c := by rfl) :
    base + a + BitVec.ofNat 64 n + disp = base + c := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc a, h]

private theorem bv64_sub_add (base a b c : BitVec 64) (h : a - b = c := by rfl) :
    base - a + b = base - c := by
  subst h; bv_addr

private theorem bv64_sub_sub (base a b c : BitVec 64) (h : a + b = c := by rfl) :
    base - a - b = base - c := by
  subst h; bv_addr

private theorem bv64_sub_add_cancel (base a : BitVec 64) : base - a + a = base := by
  bv_addr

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

private theorem reaches_agree_elim_only {cfg : RunCfg} {pc : BitVec 64} {ctx : X86.SepProp}
    {Φ : X86Regs → Prop} {post : BitVec 64 → X86.SepProp}
    (h : ∀ rb', Φ rb' → X86.Reaches cfg pc (ctx ∗ X86.regsOwn rb') post) :
    X86.Reaches cfg pc (ctx ∗ (∃ₛ rb' : X86Regs, ⌜Φ rb'⌝ ∗ X86.regsOwn rb')) post := by
  rw [X86.sepExists_sepConj_right]
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre (P' := ⌜Φ rb'⌝ ∗ (ctx ∗ X86.regsOwn rb')) (by sep_perm) ?_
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

private theorem step_in_ctx_only {cfg : RunCfg} {pc nextPc : BitVec 64}
    {ctx P Q : X86.SepProp} [X86.SepPersistent ctx] {codeBs : List (BitVec 8)}
    {post : BitVec 64 → X86.SepProp}
    (hcode : ctx ⊢ X86.codeAt pc codeBs)
    (hstep : X86.Reaches cfg pc (X86.codeAt pc codeBs ∗ P) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hcont : X86.Reaches cfg nextPc (ctx ∗ Q) post) :
    X86.Reaches cfg pc (ctx ∗ P) post := by
  have h1 : X86.Reaches cfg pc (ctx ∗ P ∗ X86.emp) post :=
    step_code_in_ctx hcode hstep (X86.Reaches.mono_pre (by sep_perm) hcont)
  exact X86.Reaches.mono_pre (by sep_perm) h1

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
    bv_addr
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
      bv_addr
    rw [hadd4]; bv_addr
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

private theorem codeAt_chunk_sub {ctx : X86.SepProp} {base : BitVec 64}
    {chunkOff relOff : Nat} {chunk sub : List (BitVec 8)} {addr : BitVec 64}
    (hchunk : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 chunkOff) chunk)
    (haddr : base + BitVec.ofNat 64 chunkOff + BitVec.ofNat 64 relOff = addr)
    (hbound : relOff + sub.length ≤ chunk.length)
    (hchunk264 : chunk.length ≤ 2 ^ 64)
    (hsub : (chunk.drop relOff).take sub.length = sub) :
    ctx ⊢ X86.codeAt addr sub := by
  refine X86.Entails.trans hchunk ?_
  rw [← haddr, ← hsub]
  exact codeAt_subslice hbound hchunk264

private theorem stackCap_le_rsp {rsp0 : BitVec 64} {cap : Nat}
    (hCap264 : cap ≤ 2 ^ 64)
    (hVa : (rsp0 - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat) :
    cap ≤ rsp0.toNat := by
  have hlim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
  by_cases hle : cap ≤ rsp0.toNat
  · exact hle
  · have hwrap : (rsp0 - BitVec.ofNat 64 cap).toNat = 2 ^ 64 + rsp0.toNat - cap := by
      rw [BitVec.toNat_sub]; simp [Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega)]
      omega
    omega

private theorem split_72_frame (rsp0 : BitVec 64) :
    let sp := rsp0 - 72#64
    X86.ptsToUninit sp 72 ⊢
      X86.ptsToUninit sp 24 ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8 := by
  intro sp
  have h1 := X86.stackFrame_split_step (base := sp) (nextAddr := rsp0 - 48#64)
    (sz := 24) (cap := 72) (rem := 48) (by omega) rfl (by dsimp only [sp]; bv_addr)
  have h2 := X86.stackFrame_split_step (base := rsp0 - 48#64) (nextAddr := rsp0 - 40#64)
    (sz := 8) (cap := 48) (rem := 40) (by omega) rfl (by bv_addr)
  have h3 := X86.stackFrame_split_step (base := rsp0 - 40#64) (nextAddr := rsp0 - 32#64)
    (sz := 8) (cap := 40) (rem := 32) (by omega) rfl (by bv_addr)
  have h4 := X86.stackFrame_split_step (base := rsp0 - 32#64) (nextAddr := rsp0 - 24#64)
    (sz := 8) (cap := 32) (rem := 24) (by omega) rfl (by bv_addr)
  have h5 := X86.stackFrame_split_step (base := rsp0 - 24#64) (nextAddr := rsp0 - 16#64)
    (sz := 8) (cap := 24) (rem := 16) (by omega) rfl (by bv_addr)
  have h6 := X86.stackFrame_split_step (base := rsp0 - 16#64) (nextAddr := rsp0 - 8#64)
    (sz := 8) (cap := 16) (rem := 8) (by omega) rfl (by bv_addr)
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
    (m := 8) (n := 8) (outSz := 16) (by bv_addr) rfl (by decide)
  have j5 := X86.stackFrame_join_uninit_pair (base := rsp0 - 24#64) (addr2 := rsp0 - 16#64)
    (m := 8) (n := 16) (outSz := 24) (by bv_addr) rfl (by decide)
  have j4 := X86.stackFrame_join_uninit_pair (base := rsp0 - 32#64) (addr2 := rsp0 - 24#64)
    (m := 8) (n := 24) (outSz := 32) (by bv_addr) rfl (by decide)
  have j3 := X86.stackFrame_join_uninit_pair (base := rsp0 - 40#64) (addr2 := rsp0 - 32#64)
    (m := 8) (n := 32) (outSz := 40) (by bv_addr) rfl (by decide)
  have j2 := X86.stackFrame_join_uninit_pair (base := rsp0 - 48#64) (addr2 := rsp0 - 40#64)
    (m := 8) (n := 40) (outSz := 48) (by bv_addr) rfl (by decide)
  have j1 := X86.stackFrame_join_uninit_pair (base := sp) (addr2 := rsp0 - 48#64)
    (m := 24) (n := 48) (outSz := 72) (by dsimp only [sp]; bv_addr) rfl (by decide)
  rw [j6, j5, j4, j3, j2, j1]; exact X86.Entails.rfl

private theorem split_40_frame (rsp0 : BitVec 64) :
    let sp := rsp0 - 40#64
    X86.ptsToUninit sp 40 ⊢
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 := by
  intro sp
  have h1 := X86.stackFrame_split_step (base := rsp0 - 40#64) (nextAddr := rsp0 - 32#64)
    (sz := 8) (cap := 40) (rem := 32) (by omega) rfl (by bv_addr)
  have h2 := X86.stackFrame_split_step (base := rsp0 - 32#64) (nextAddr := rsp0 - 24#64)
    (sz := 8) (cap := 32) (rem := 24) (by omega) rfl (by bv_addr)
  have h3 := X86.stackFrame_split_step (base := rsp0 - 24#64) (nextAddr := rsp0 - 16#64)
    (sz := 8) (cap := 24) (rem := 16) (by omega) rfl (by bv_addr)
  have h4 := X86.stackFrame_split_step (base := rsp0 - 16#64) (nextAddr := rsp0 - 8#64)
    (sz := 8) (cap := 16) (rem := 8) (by omega) rfl (by bv_addr)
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
    (m := 8) (n := 8) (outSz := 16) (by bv_addr) rfl (by decide)
  have j3 := X86.stackFrame_join_uninit_pair (base := rsp0 - 24#64) (addr2 := rsp0 - 16#64)
    (m := 8) (n := 16) (outSz := 24) (by bv_addr) rfl (by decide)
  have j2 := X86.stackFrame_join_uninit_pair (base := rsp0 - 32#64) (addr2 := rsp0 - 24#64)
    (m := 8) (n := 24) (outSz := 32) (by bv_addr) rfl (by decide)
  have j1 := X86.stackFrame_join_uninit_pair (base := rsp0 - 40#64) (addr2 := rsp0 - 32#64)
    (m := 8) (n := 32) (outSz := 40) (by bv_addr) rfl (by decide)
  rw [j4, j3, j2, j1]; exact X86.Entails.rfl

private theorem ptsToU64_to_uninit (p v : BitVec 64) :
    X86.ptsToU64 p .full v ⊢ |==> X86.ptsToUninit p 8 := by
  have h := X86.ptsTo_to_uninit (addr := p) (bs := AsmCore.leBytes64 v)
  simpa only [X86.ptsToU64, show (AsmCore.leBytes64 v).length = 8 from rfl] using h

private theorem join_72_ptsToU64 (rsp0 v48 v40 v32 v24 v16 v8 : BitVec 64) {cap : Nat}
    (hCap : 72 ≤ cap) (hCap264 : cap ≤ 2 ^ 64) :
    let sp := rsp0 - 72#64
    (X86.ptsToUninit sp 24 ∗
      X86.ptsToU64 (rsp0 - 48#64) .full v48 ∗
      X86.ptsToU64 (rsp0 - 40#64) .full v40 ∗
      X86.ptsToU64 (rsp0 - 32#64) .full v32 ∗
      X86.ptsToU64 (rsp0 - 24#64) .full v24 ∗
      X86.ptsToU64 (rsp0 - 16#64) .full v16 ∗
      X86.ptsToU64 (rsp0 - 8#64) .full v8 ∗
      X86.stackBytes sp (cap - 72)) ⊢
    |==> X86.stackBytes rsp0 cap := by
  intro sp
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono (ptsToU64_to_uninit _ _)
    (X86.sepConj_mono (ptsToU64_to_uninit _ _) (X86.sepConj_mono (ptsToU64_to_uninit _ _)
      (X86.sepConj_mono (ptsToU64_to_uninit _ _) (X86.sepConj_mono (ptsToU64_to_uninit _ _)
        (X86.sepConj_mono_left _ (ptsToU64_to_uninit _ _)))))))) ?_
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

private theorem join_40_ptsToU64 (rsp0 v40 v32 v24 v16 v8 : BitVec 64) {cap : Nat}
    (hCap : 40 ≤ cap) (hCap264 : cap ≤ 2 ^ 64) :
    let sp := rsp0 - 40#64
    (X86.ptsToU64 (rsp0 - 40#64) .full v40 ∗
      X86.ptsToU64 (rsp0 - 32#64) .full v32 ∗
      X86.ptsToU64 (rsp0 - 24#64) .full v24 ∗
      X86.ptsToU64 (rsp0 - 16#64) .full v16 ∗
      X86.ptsToU64 (rsp0 - 8#64) .full v8 ∗
      X86.stackBytes sp (cap - 40)) ⊢
    |==> X86.stackBytes rsp0 cap := by
  intro sp
  refine X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit _ _)
    (X86.sepConj_mono (ptsToU64_to_uninit _ _) (X86.sepConj_mono (ptsToU64_to_uninit _ _)
      (X86.sepConj_mono (ptsToU64_to_uninit _ _) (X86.sepConj_mono_left _ (ptsToU64_to_uninit _ _)))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.bupd_sepConj _ _))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
  have hJoin := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 40) hCap hCap264
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ X86.stackBytes sp (cap - 40) ∗
      (X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
        X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
        X86.ptsToUninit (rsp0 - 8#64) 8)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (join_40_frame rsp0)) ?_
  simpa only [sp, show BitVec.ofNat 64 40 = 40#64 from rfl] using hJoin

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

private abbrev unixStderrBytes_00 : List (BitVec 8) :=
  [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8,
   0x41#8, 0x55#8, 0x41#8, 0x54#8, 0x53#8, 0x48#8, 0x83#8, 0xec#8,
   0x18#8, 0x48#8, 0x85#8, 0xd2#8, 0x0f#8, 0x84#8, 0xb1#8, 0x00#8,
   0x00#8, 0x00#8, 0x49#8, 0x89#8, 0xd6#8, 0x49#8, 0x89#8, 0xf4#8]

private abbrev unixStderrBytes_27 : List (BitVec 8) :=
  [0xeb#8, 0x10#8]

private abbrev unixStderrBytes_30 : List (BitVec 8) :=
  [0x4d#8, 0x85#8, 0xf6#8,
   0x0f#8, 0x84#8, 0x92#8, 0x00#8, 0x00#8, 0x00#8,
   0xbf#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8,
   0x4c#8, 0x89#8, 0xe6#8,
   0x4c#8, 0x89#8, 0xf2#8,
   0xff#8, 0xd3#8,
   0x48#8, 0x83#8, 0xf8#8, 0xff#8,
   0x74#8, 0x24#8,
   0x48#8, 0x85#8, 0xc0#8,
   0x0f#8, 0x84#8, 0x87#8, 0x00#8, 0x00#8, 0x00#8,
   0x4c#8, 0x89#8, 0xf1#8,
   0x48#8, 0x29#8, 0xc1#8,
   0x0f#8, 0x82#8, 0x89#8, 0x00#8, 0x00#8, 0x00#8,
   0x49#8, 0x01#8, 0xc4#8,
   0x49#8, 0x89#8, 0xce#8,
   0xeb#8, 0xc7#8]

private abbrev unixStderrBytes_cb : List (BitVec 8) :=
  [0x31#8, 0xc0#8, 0x48#8, 0x83#8, 0xc4#8, 0x18#8, 0x5b#8, 0x41#8, 0x5c#8,
   0x41#8, 0x5d#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8, 0xc3#8]

private theorem unixStderr_chunk_00 {pl : LinkPlacement} :
    CodeAtomLoaded unixStderrWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr unixStderrWriteAllAtom.id + BitVec.ofNat 64 0) unixStderrBytes_00 :=
  codeAtomLoaded_slice_bytes 0 unixStderrBytes_00
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem unixStderr_chunk_27 {pl : LinkPlacement} :
    CodeAtomLoaded unixStderrWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr unixStderrWriteAllAtom.id + BitVec.ofNat 64 0x27) unixStderrBytes_27 :=
  codeAtomLoaded_slice_bytes 0x27 unixStderrBytes_27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem unixStderr_chunk_30 {pl : LinkPlacement} :
    CodeAtomLoaded unixStderrWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr unixStderrWriteAllAtom.id + BitVec.ofNat 64 0x30) unixStderrBytes_30 :=
  codeAtomLoaded_slice_bytes 0x30 unixStderrBytes_30
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem unixStderr_chunk_cb {pl : LinkPlacement} :
    CodeAtomLoaded unixStderrWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr unixStderrWriteAllAtom.id + BitVec.ofNat 64 0xcb) unixStderrBytes_cb :=
  codeAtomLoaded_slice_bytes 0xcb unixStderrBytes_cb
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Stage 4 of `unixStderrWriteAll`: epilogue (`+0xcb..+0xdc`), restoring callee-saved registers,
    returning `0`, and rejoining the 72-byte stack frame into `stackBytes rsp0 cap`. -/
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
  have hchunk : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0xcb) unixStderrBytes_cb :=
    X86.Entails.trans hCode unixStderr_chunk_cb
  have hsub : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0xcb#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ unixStderrBytes_cb.length →
      (unixStderrBytes_cb.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk (bv64_add_ofNat base 0xcb#64 relOff off hOff) hBnd (by decide) hEq
  -- +0xcb (2B): xor eax, eax
  have hs1 := step_xor32_self (cfg := runCfg) (pc := base + 0xcb#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rbCur) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 0 [0x31#8, 0xc0#8] 0xcb#64 rfl (by decide) rfl) hs1 ?_
  refine reaches_agree_elim fun rb1 hAg1 => ?_
  have hrb1_rsp : rb1.readReg64 .rsp = sp := by rw [agreeExcept_af_gpr hAg1 .rsp]; exact hRsp
  have hrb1_rax : rb1.readReg64 .rax = 0#64 := by rw [agreeExcept_af_gpr hAg1 .rax]; rfl
  have hrb1_df : rb1.rflags.df = false := by rw [agreeExcept_af_df hAg1]; exact hDf
  -- +0xcd (4B): add rsp, 0x18
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xcb#64 2 0xcd#64]
  have hs2 := step_add64_imm (cfg := runCfg) (pc := base + 0xcd#64) (imm := 0x18#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x18#8]) (dst := .rsp) (rb := rb1)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 2 [0x48#8, 0x83#8, 0xc4#8, 0x18#8] 0xcd#64 rfl (by decide) rfl) hs2 ?_
  let rb2 := (rb1.writeReg64 .rsp (rb1.readReg64 .rsp + 0x18#64)).setRFlags
    (X86.computeAdd .Q64 (rb1.readReg64 .rsp) 0x18#64 false rb1.rflags.df).2
  have hrb2_rsp : rb2.readReg64 .rsp = rsp0 - 48#64 := by
    simp only [rb2, readReg64_setRFlags, readReg64_writeReg64_cond, hrb1_rsp, sp]
    exact bv64_sub_add rsp0 72#64 0x18#64 48#64
  -- +0xd1 (1B): pop rbx
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xcd#64 4 0xd1#64]
  have hs3 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd1#64)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb2) (v := rb0.readReg64 .rbx)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs3; rw [hrb2_rsp] at hs3
  refine step_in_ctx (hsub 6 [0x5b#8] 0xd1#64 rfl (by decide) rfl) hs3 ?_
  let rb3 := (rb2.writeReg64 .rsp (rsp0 - 48#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  -- +0xd2 (2B): pop r12
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xd1#64 1 0xd2#64]
  have hs4 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd2#64)
    (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb3) (v := rb0.readReg64 .r12)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs4
  rw [show rb3.readReg64 .rsp = rsp0 - 40#64 by
    simp only [rb3, readReg64_writeReg64_cond]; exact bv64_sub_add rsp0 48#64 8#64 40#64] at hs4
  refine step_in_ctx (hsub 7 [0x41#8, 0x5c#8] 0xd2#64 rfl (by decide) rfl) hs4 ?_
  let rb4 := (rb3.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  -- +0xd4 (2B): pop r13
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xd2#64 2 0xd4#64]
  have hs5 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd4#64)
    (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb4) (v := rb0.readReg64 .r13)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs5
  rw [show rb4.readReg64 .rsp = rsp0 - 32#64 by
    simp only [rb4, readReg64_writeReg64_cond]; exact bv64_sub_add rsp0 40#64 8#64 32#64] at hs5
  refine step_in_ctx (hsub 9 [0x41#8, 0x5d#8] 0xd4#64 rfl (by decide) rfl) hs5 ?_
  let rb5 := (rb4.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r13 (rb0.readReg64 .r13)
  -- +0xd6 (2B): pop r14
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xd4#64 2 0xd6#64]
  have hs6 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd6#64)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb5) (v := rb0.readReg64 .r14)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs6
  rw [show rb5.readReg64 .rsp = rsp0 - 24#64 by
    simp only [rb5, readReg64_writeReg64_cond]; exact bv64_sub_add rsp0 32#64 8#64 24#64] at hs6
  refine step_in_ctx (hsub 11 [0x41#8, 0x5e#8] 0xd6#64 rfl (by decide) rfl) hs6 ?_
  let rb6 := (rb5.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb0.readReg64 .r14)
  -- +0xd8 (2B): pop r15
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xd6#64 2 0xd8#64]
  have hs7 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xd8#64)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb6) (v := rb0.readReg64 .r15)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs7
  rw [show rb6.readReg64 .rsp = rsp0 - 16#64 by
    simp only [rb6, readReg64_writeReg64_cond]; exact bv64_sub_add rsp0 24#64 8#64 16#64] at hs7
  refine step_in_ctx (hsub 13 [0x41#8, 0x5f#8] 0xd8#64 rfl (by decide) rfl) hs7 ?_
  let rb7 := (rb6.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15)
  -- +0xda (1B): pop rbp
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xd8#64 2 0xda#64]
  have hs8 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xda#64)
    (bs := [0x5d#8]) (dst := .rbp) (rb := rb7) (v := rb0.readReg64 .rbp)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs8
  rw [show rb7.readReg64 .rsp = rsp0 - 8#64 by
    simp only [rb7, readReg64_writeReg64_cond]; exact bv64_sub_add rsp0 16#64 8#64 8#64] at hs8
  refine step_in_ctx (hsub 15 [0x5d#8] 0xda#64 rfl (by decide) rfl) hs8 ?_
  let rb8 := (rb7.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp)
  -- +0xdb (1B): ret
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xda#64 1 0xdb#64]
  have hs9 := X86.step_ret (cfg := runCfg) (pc := base + 0xdb#64) (retAddr := retAddr)
    (rb := rb8) (q := .full) (hNoExt _)
  dsimp only at hs9
  rw [show rb8.readReg64 .rsp = rsp0 by
    simp only [rb8, readReg64_writeReg64_cond]; exact bv64_sub_add_cancel rsp0 8#64] at hs9
  let rbF := rb8.writeReg64 .rsp (rsp0 + 8#64)
  have hPres : SysvPreserved sysv6Cc rb0 rbF :=
    sysvPreserved_of_regs
      (hrsp := by simp only [rbF, readReg64_writeReg64_cond, rsp0])
      (hdf := by
        simp only [rbF, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rflags_writeReg64, rflags_setRFlags,
          computeAdd_q64_df, hrb1_df, hDf0])
      (hrbx := by simp only [rbF, rb8, rb7, rb6, rb5, rb4, rb3, readReg64_writeReg64_cond])
      (hrbp := by simp only [rbF, rb8, readReg64_writeReg64_cond])
      (hr12 := by simp only [rbF, rb8, rb7, rb6, rb5, rb4, readReg64_writeReg64_cond])
      (hr13 := by simp only [rbF, rb8, rb7, rb6, rb5, readReg64_writeReg64_cond])
      (hr14 := by simp only [rbF, rb8, rb7, rb6, readReg64_writeReg64_cond])
      (hr15 := by simp only [rbF, rb8, rb7, readReg64_writeReg64_cond])
  have hRet : readCallConvRets sysv6Cc rbF = [.int .w64 0#64] := by
    simp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    have hrax : rbF.readReg64 .rax = 0#64 := by
      simp only [rbF, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_writeReg64_cond,
        readReg64_setRFlags, hrb1_rax]
    rw [hrax]
  refine step_in_ctx (hsub 16 [0xc3#8] 0xdb#64 rfl (by decide) rfl) hs9 ?_
    (by rw [X86.retSlot_eq_ptsTo]; sep_perm)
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
  refine X86.Entails.trans (X86.sepConj_mono_right _ (join_72_ptsToU64 rsp0 _ _ _ _ _ _ hCap hCap264)) ?_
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

/-- Stage 1 of `unixStderrWriteAll`: prologue (`+0x00..+0x14`), saving 6 callee-saved regs,
    subtracting `0x18` from `rsp`, and branching on `bufLen = 0` (`+0xcb` vs `+0x1a`). -/
private theorem unixStderr_prologue {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 : X86Regs} {bufPtr bufLen : BitVec 64}
    (hCode : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDf0 : rb0.rflags.df = false)
    (hRsi : rb0.readReg64 .rsi = bufPtr) (hRdx : rb0.readReg64 .rdx = bufLen) :
    let base := pl.atomAddr unixStderrWriteAllAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let sp := rsp0 - 72#64
    X86.Reaches runCfg base
      (ctx ∗ X86.regsOwn rb0 ∗
        X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
        X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
        X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8)
      (fun pc' =>
        ⌜pc' = if bufLen = 0#64 then base + 0xcb#64 else base + 0x1a#64⌝ ∗
        (∃ₛ rb9 : X86Regs,
          ⌜rb9.readReg64 .rsp = sp ∧ rb9.readReg64 .rsi = bufPtr ∧
           rb9.readReg64 .rdx = bufLen ∧ rb9.rflags.df = false⌝ ∗
          X86.regsOwn rb9) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx)) := by
  intro base rsp0 sp
  have hchunk : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0) unixStderrBytes_00 :=
    X86.Entails.trans hCode unixStderr_chunk_00
  have hsub : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ unixStderrBytes_00.length →
      (unixStderrBytes_00.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk (bv64_add_ofNat base 0#64 relOff off hOff) hBnd (by decide) hEq
  have hcode0 : ctx ⊢ X86.codeAt base [0x55#8] := by
    simpa only [BitVec.add_zero] using hsub 0 [0x55#8] 0#64 rfl (by decide) rfl
  -- +0x00 (1B): push rbp
  have hs0 := X86.step_push_reg64 (cfg := runCfg) (pc := base)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs0
  refine step_in_ctx hcode0 hs0 ?_
  let rb1 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  -- +0x01 (3B): mov rbp, rsp
  dsimp only [List.length]
  have hs1 := step_mov64_reg (cfg := runCfg) (pc := base + 1#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb1.readReg64 .rsp = rsp0 - 8#64 by simp only [rb1, readReg64_writeReg64_cond]] at hs1
  refine step_in_ctx (hsub 1 [0x48#8, 0x89#8, 0xe5#8] 1#64 rfl (by decide) rfl) hs1 ?_
  let rb2 := rb1.writeReg64 .rbp (rsp0 - 8#64)
  -- +0x04 (2B): push r15
  dsimp only [List.length]; rw [bv64_add_ofNat base 1#64 3 4#64]
  have hs2 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 4#64)
    (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb2) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs2
  rw [show rb2.readReg64 .rsp - 8#64 = rsp0 - 16#64 by
        simp only [rb2, rb1, readReg64_writeReg64_cond]; exact bv64_sub_sub rsp0 8#64 8#64 16#64,
      show rb2.readReg64 .r15 = rb0.readReg64 .r15 by
        simp only [rb2, rb1, readReg64_writeReg64_cond]] at hs2
  refine step_in_ctx (hsub 4 [0x41#8, 0x57#8] 4#64 rfl (by decide) rfl) hs2 ?_
  let rb3 := rb2.writeReg64 .rsp (rsp0 - 16#64)
  -- +0x06 (2B): push r14
  dsimp only [List.length]; rw [bv64_add_ofNat base 4#64 2 6#64]
  have hs3 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 6#64)
    (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb3) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs3
  rw [show rb3.readReg64 .rsp - 8#64 = rsp0 - 24#64 by
        simp only [rb3, readReg64_writeReg64_cond]; exact bv64_sub_sub rsp0 16#64 8#64 24#64,
      show rb3.readReg64 .r14 = rb0.readReg64 .r14 by
        simp only [rb3, rb2, rb1, readReg64_writeReg64_cond]] at hs3
  refine step_in_ctx (hsub 6 [0x41#8, 0x56#8] 6#64 rfl (by decide) rfl) hs3 ?_
  let rb4 := rb3.writeReg64 .rsp (rsp0 - 24#64)
  -- +0x08 (2B): push r13
  dsimp only [List.length]; rw [bv64_add_ofNat base 6#64 2 8#64]
  have hs4 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 8#64)
    (bs := [0x41#8, 0x55#8]) (src := .r13) (rb := rb4) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs4
  rw [show rb4.readReg64 .rsp - 8#64 = rsp0 - 32#64 by
        simp only [rb4, readReg64_writeReg64_cond]; exact bv64_sub_sub rsp0 24#64 8#64 32#64,
      show rb4.readReg64 .r13 = rb0.readReg64 .r13 by
        simp only [rb4, rb3, rb2, rb1, readReg64_writeReg64_cond]] at hs4
  refine step_in_ctx (hsub 8 [0x41#8, 0x55#8] 8#64 rfl (by decide) rfl) hs4 ?_
  let rb5 := rb4.writeReg64 .rsp (rsp0 - 32#64)
  -- +0x0a (2B): push r12
  dsimp only [List.length]; rw [bv64_add_ofNat base 8#64 2 0xa#64]
  have hs5 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64)
    (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb5) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs5
  rw [show rb5.readReg64 .rsp - 8#64 = rsp0 - 40#64 by
        simp only [rb5, readReg64_writeReg64_cond]; exact bv64_sub_sub rsp0 32#64 8#64 40#64,
      show rb5.readReg64 .r12 = rb0.readReg64 .r12 by
        simp only [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_cond]] at hs5
  refine step_in_ctx (hsub 0xa [0x41#8, 0x54#8] 0xa#64 rfl (by decide) rfl) hs5 ?_
  let rb6 := rb5.writeReg64 .rsp (rsp0 - 40#64)
  -- +0x0c (1B): push rbx
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xa#64 2 0xc#64]
  have hs6 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xc#64)
    (bs := [0x53#8]) (src := .rbx) (rb := rb6) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs6
  rw [show rb6.readReg64 .rsp - 8#64 = rsp0 - 48#64 by
        simp only [rb6, readReg64_writeReg64_cond]; exact bv64_sub_sub rsp0 40#64 8#64 48#64,
      show rb6.readReg64 .rbx = rb0.readReg64 .rbx by
        simp only [rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_cond]] at hs6
  refine step_in_ctx (hsub 0xc [0x53#8] 0xc#64 rfl (by decide) rfl) hs6 ?_
  let rb7 := rb6.writeReg64 .rsp (rsp0 - 48#64)
  -- +0x0d (4B): sub rsp, 0x18
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xc#64 1 0xd#64]
  have hs7 := step_sub64_imm (cfg := runCfg) (pc := base + 0xd#64) (imm := 0x18#64)
    (bs := [0x48#8, 0x83#8, 0xec#8, 0x18#8]) (dst := .rsp) (rb := rb7)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 0xd [0x48#8, 0x83#8, 0xec#8, 0x18#8] 0xd#64 rfl (by decide) rfl) hs7 ?_
  let rb8 := (rb7.writeReg64 .rsp (rb7.readReg64 .rsp - 0x18#64)).setRFlags
    (X86.computeSub .Q64 (rb7.readReg64 .rsp) 0x18#64 false rb7.rflags.df).2
  -- +0x11 (3B): test rdx, rdx
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xd#64 4 0x11#64]
  have hs8 := step_test64_self (cfg := runCfg) (pc := base + 0x11#64)
    (bs := [0x48#8, 0x85#8, 0xd2#8]) (r := .rdx) (rb := rb8) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 0x11 [0x48#8, 0x85#8, 0xd2#8] 0x11#64 rfl (by decide) rfl) hs8 ?_
  refine reaches_agree_elim fun rb9 hAg9 => ?_
  have hrb9_rsp : rb9.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg9 .rsp]
    simp only [rb8, rb7, readReg64_setRFlags, readReg64_writeReg64_cond, sp]
    exact bv64_sub_sub rsp0 48#64 0x18#64 72#64
  have hrb9_rsi : rb9.readReg64 .rsi = bufPtr := by
    rw [agreeExcept_af_gpr hAg9 .rsi]
    simp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_cond, hRsi]
  have hrb9_rdx : rb9.readReg64 .rdx = bufLen := by
    rw [agreeExcept_af_gpr hAg9 .rdx]
    simp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_cond, hRdx]
  have hrb9_df : rb9.rflags.df = false := by
    rw [agreeExcept_af_df hAg9, rflags_setRFlags, computeLogicFlags_df]
    simp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, rflags_setRFlags, computeSub_q64_df,
      rflags_writeReg64, hDf0]
  have hrb9_zf : rb9.rflags.zf = (bufLen == 0#64) := by
    rw [agreeExcept_af_zf hAg9, rflags_setRFlags]
    have hrdx8 : rb8.readReg64 .rdx = bufLen := by
      simp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_cond, hRdx]
    rw [hrdx8, computeLogicFlags_q64_zf]
  -- +0x14 (6B): je +0xcb
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x11#64 3 0x14#64]
  have hs9 := step_jcc_rel (cfg := runCfg) (pc := base + 0x14#64) (disp := 0xb1#64)
    (bs := [0x0f#8, 0x84#8, 0xb1#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb9)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 0x14 [0x0f#8, 0x84#8, 0xb1#8, 0x00#8, 0x00#8, 0x00#8] 0x14#64 rfl (by decide) rfl) hs9 ?_
  dsimp only [List.length]
  have hpc : (if X86.evalCond .e rb9.rflags then base + 0x14#64 + BitVec.ofNat 64 6 + 0xb1#64
      else base + 0x14#64 + BitVec.ofNat 64 6) =
      if bufLen = 0#64 then base + 0xcb#64 else base + 0x1a#64 := by
    by_cases hz : bufLen = 0#64
    · simp only [X86.evalCond, hrb9_zf, hz, beq_self_eq_true, ↓reduceIte]
      exact bv64_add_ofNat_disp base 0x14#64 0xb1#64 0xcb#64 6
    · simp only [X86.evalCond, hrb9_zf, beq_iff_eq, hz, ↓reduceIte]
      exact bv64_add_ofNat base 0x14#64 6 0x1a#64
  rw [hpc]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg _ _)
  refine X86.Entails.trans (X86.sepConj_elim_right ctx _) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.regsOwn rb9 ∗
    (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx))) ?_
  refine X86.sepConj_mono_left _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb9)
  exact X86.pure_sepConj_intro_left ⟨hrb9_rsp, hrb9_rsi, hrb9_rdx, hrb9_df⟩ X86.Entails.rfl

/-- Stage 2 of `unixStderrWriteAll`: non-empty setup (`+0x1a..+0x44`), loading `write@GOTPCREL`
    into `rbx` (all 3 linker relaxations) and preparing `(rdi=2, rsi=bufPtr, rdx=bufLen)`. -/
private theorem unixStderr_prep_write {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {linkedBytes : List (BitVec 8)} {rb9 : X86Regs} {sp bufPtr bufLen : BitVec 64}
    (hCode : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl)
    (hreal : codeAtomRealizesSlice unixStderrWriteAllAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteDef : pl.isUndefWeakTarget (.sym writeSym false) = false)
    (hWriteGot : ctx ⊢ GotSlotFrozen pl (.sym writeSym false))
    (hRsp : rb9.readReg64 .rsp = sp) (hRsi : rb9.readReg64 .rsi = bufPtr)
    (hRdx : rb9.readReg64 .rdx = bufLen) (hDf : rb9.rflags.df = false) :
    let base := pl.atomAddr unixStderrWriteAllAtom.id
    X86.Reaches runCfg (base + 0x1a#64)
      ((ctx ∗ X86.codeAt base linkedBytes) ∗ X86.regsOwn rb9)
      (fun pc' =>
        ⌜pc' = base + 0x44#64⌝ ∗
        ∃ₛ rb15 : X86Regs,
          ⌜rb15.readReg64 .rsp = sp ∧ rb15.readReg64 .rbx = pl.symAddr writeSym ∧
           rb15.readReg64 .rdi = 2#64 ∧ rb15.readReg64 .rsi = bufPtr ∧
           rb15.readReg64 .rdx = bufLen ∧ rb15.readReg64 .r14 = bufLen ∧
           rb15.rflags.df = false⌝ ∗
          X86.regsOwn rb15) := by
  intro base
  have hchunk00 : ctx ∗ X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + BitVec.ofNat 64 0) unixStderrBytes_00 :=
    X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.Entails.trans hCode unixStderr_chunk_00)
  have hchunk27 : ctx ∗ X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + 0x27#64) [0xeb#8, 0x10#8] :=
    X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.Entails.trans hCode unixStderr_chunk_27)
  have hchunk30 : ctx ∗ X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + BitVec.ofNat 64 0x30) unixStderrBytes_30 :=
    X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.Entails.trans hCode unixStderr_chunk_30)
  have hsub00 : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ unixStderrBytes_00.length →
      (unixStderrBytes_00.drop relOff).take sub.length = sub →
      ctx ∗ X86.codeAt base linkedBytes ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk00 (bv64_add_ofNat base 0#64 relOff off hOff) hBnd (by decide) hEq
  have hsub30 : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0x30#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ unixStderrBytes_30.length →
      (unixStderrBytes_30.drop relOff).take sub.length = sub →
      ctx ∗ X86.codeAt base linkedBytes ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk30 (bv64_add_ofNat base 0x30#64 relOff off hOff) hBnd (by decide) hEq
  -- +0x1a (3B): mov r14, rdx
  have hs10 := step_mov64_reg (cfg := runCfg) (pc := base + 0x1a#64)
    (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (rb := rb9)
    (hNoExt _) (by decide) (by decide) rfl
  rw [hRdx] at hs10
  refine step_in_ctx_only (hsub00 0x1a [0x49#8, 0x89#8, 0xd6#8] 0x1a#64 rfl (by decide) rfl) hs10 ?_
  let rb10 := rb9.writeReg64 .r14 bufLen
  -- +0x1d (3B): mov r12, rsi
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x1a#64 3 0x1d#64]
  have hs11 := step_mov64_reg (cfg := runCfg) (pc := base + 0x1d#64)
    (bs := [0x49#8, 0x89#8, 0xf4#8]) (dst := .r12) (src := .rsi) (rb := rb10)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb10.readReg64 .rsi = bufPtr by simp only [rb10, readReg64_writeReg64_cond, hRsi]] at hs11
  refine step_in_ctx_only (hsub00 0x1d [0x49#8, 0x89#8, 0xf4#8] 0x1d#64 rfl (by decide) rfl) hs11 ?_
  let rb11 := rb10.writeReg64 .r12 bufPtr
  -- +0x20 (7B): mov write@GOTPCREL(%rip), %rbx
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x1d#64 3 0x20#64]
  let rWrite : RelocSite := (sortRelocsByOffset unixStderrWriteAllAtom.relocs).head!
  have hsortEq : sortRelocsByOffset unixStderrWriteAllAtom.relocs =
      rWrite :: (sortRelocsByOffset unixStderrWriteAllAtom.relocs).tail := by
    decide +kernel
  have hrOff : rWrite.offset = 35 := by decide +kernel
  have hrTgt : rWrite.target = .sym writeSym false := by decide +kernel
  rw [show base + 0x20#64 = pl.atomAddr unixStderrWriteAllAtom.id + BitVec.ofNat 64 (rWrite.offset - 3) by
    rw [hrOff]]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl)
    (step_head_gotMov_rbx_in_ctx (cfg := runCfg)
      (atom := unixStderrWriteAllAtom) (pl := pl) (linkedBytes := linkedBytes)
      (r := rWrite) (rest := (sortRelocsByOffset unixStderrWriteAllAtom.relocs).tail)
      (ctx := ctx ∗ X86.codeAt base linkedBytes) (R := X86.emp) (rb := rb11)
      (hreal := hreal) (hsort := hsortEq)
      (hgot := by decide +kernel) (hge3 := by decide +kernel) (hadd := by decide +kernel)
      (hOrig := by decide +kernel)
      (hdef := by rw [hrTgt]; exact hWriteDef)
      (hCode := X86.sepConj_elim_right _ _)
      (hGotSlot := X86.Entails.trans (X86.sepConj_elim_left _ _) (by rw [hrTgt]; exact hWriteGot))
      (hext := hNoExt _) ?_)
  rw [hrOff, show pl.atomAddr unixStderrWriteAllAtom.id + BitVec.ofNat 64 (35 + 4) = base + 0x27#64 from rfl]
  let rb12 := rb11.writeReg64 .rbx (pl.targetBase rWrite.target)
  refine X86.Reaches.mono_pre (P' := (ctx ∗ X86.codeAt base linkedBytes) ∗ X86.regsOwn rb12)
    (by dsimp only [rb12]; sep_perm) ?_
  -- +0x27 (2B): jmp +0x39
  have hs13 := step_jmp_rel (cfg := runCfg) (pc := base + 0x27#64) (disp := 0x10#64)
    (bs := [0xeb#8, 0x10#8]) (rb := rb12) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only hchunk27 hs13 ?_
  -- +0x39 (5B): mov edi, 2
  dsimp only [List.length]; rw [bv64_add_ofNat_disp base 0x27#64 0x10#64 0x39#64 2]
  have hs14 := step_mov32_imm (cfg := runCfg) (pc := base + 0x39#64) (v := 2#64)
    (bs := [0xbf#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb12)
    (hNoExt _) (by decide) (by decide) rfl (by decide)
  refine step_in_ctx_only (hsub30 9 [0xbf#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8] 0x39#64 rfl (by decide) rfl) hs14 ?_
  let rb13 := rb12.writeReg64 .rdi 2#64
  -- +0x3e (3B): mov rsi, r12
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x39#64 5 0x3e#64]
  have hs15 := step_mov64_reg (cfg := runCfg) (pc := base + 0x3e#64)
    (bs := [0x4c#8, 0x89#8, 0xe6#8]) (dst := .rsi) (src := .r12) (rb := rb13)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb13.readReg64 .r12 = bufPtr by
    simp only [rb13, rb12, rb11, readReg64_writeReg64_cond]] at hs15
  refine step_in_ctx_only (hsub30 14 [0x4c#8, 0x89#8, 0xe6#8] 0x3e#64 rfl (by decide) rfl) hs15 ?_
  let rb14 := rb13.writeReg64 .rsi bufPtr
  -- +0x41 (3B): mov rdx, r14
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x3e#64 3 0x41#64]
  have hs16 := step_mov64_reg (cfg := runCfg) (pc := base + 0x41#64)
    (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14) (rb := rb14)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb14.readReg64 .r14 = bufLen by
    simp only [rb14, rb13, rb12, rb11, rb10, readReg64_writeReg64_cond]] at hs16
  refine step_in_ctx_only (hsub30 17 [0x4c#8, 0x89#8, 0xf2#8] 0x41#64 rfl (by decide) rfl) hs16 ?_
  let rb15 := rb14.writeReg64 .rdx bufLen
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x41#64 3 0x44#64]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg _ _)
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb15)
  refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rb15, rb14, rb13, rb12, rb11, rb10, readReg64_writeReg64_cond, hRsp]
  · simp only [rb15, rb14, rb13, rb12, readReg64_writeReg64_cond, hrTgt]; rfl
  · simp only [rb15, rb14, rb13, readReg64_writeReg64_cond]
  · simp only [rb15, rb14, readReg64_writeReg64_cond]
  · simp only [rb15, readReg64_writeReg64_cond]
  · simp only [rb15, rb14, rb13, rb12, rb11, rb10, readReg64_writeReg64_cond]
  · simp only [rb15, rb14, rb13, rb12, rb11, rb10, rflags_writeReg64, hDf]

/-- Stage 3 of `unixStderrWriteAll`: post-`write` check & loop exit (`+0x46..+0xcb`),
    verifying full-write completion (`rax = bufLen ≠ -1, 0`) and jumping to epilogue `+0xcb`. -/
private theorem unixStderr_post_write {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb16 : X86Regs} {sp bufLen : BitVec 64}
    (hCode : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hLen : bufLen ≠ 0xffffffffffffffff#64) (hZero : bufLen ≠ 0#64)
    (hRax : rb16.readReg64 .rax = bufLen) (hR14 : rb16.readReg64 .r14 = bufLen)
    (hRsp : rb16.readReg64 .rsp = sp) (hDf : rb16.rflags.df = false) :
    let base := pl.atomAddr unixStderrWriteAllAtom.id
    X86.Reaches runCfg (base + 0x46#64)
      (ctx ∗ X86.regsOwn rb16)
      (fun pc' =>
        ⌜pc' = base + 0xcb#64⌝ ∗
        ∃ₛ rb23 : X86Regs,
          ⌜rb23.readReg64 .rsp = sp ∧ rb23.rflags.df = false⌝ ∗
          X86.regsOwn rb23) := by
  intro base
  have hchunk : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0x30) unixStderrBytes_30 :=
    X86.Entails.trans hCode unixStderr_chunk_30
  have hsub : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0x30#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ unixStderrBytes_30.length →
      (unixStderrBytes_30.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk (bv64_add_ofNat base 0x30#64 relOff off hOff) hBnd (by decide) hEq
  -- +0x46 (4B): cmp rax, -1
  have hs18 := step_cmp64_imm (cfg := runCfg) (pc := base + 0x46#64)
    (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8])
    (lhs := .rax) (rb := rb16) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 22 [0x48#8, 0x83#8, 0xf8#8, 0xff#8] 0x46#64 rfl (by decide) rfl) hs18 ?_
  let rb17 := rb16.setRFlags
    (X86.computeSub .Q64 (rb16.readReg64 .rax) 0xffffffffffffffff#64 false rb16.rflags.df).2
  -- +0x4a (2B): je +0x70 (not taken: bufLen ≠ -1)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x46#64 4 0x4a#64]
  have hs19 := step_jcc_rel (cfg := runCfg) (pc := base + 0x4a#64) (disp := 0x24#64)
    (bs := [0x74#8, 0x24#8]) (cc := .e) (rb := rb17) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 26 [0x74#8, 0x24#8] 0x4a#64 rfl (by decide) rfl) hs19 ?_
  dsimp only [List.length]
  have hpc20 : (if X86.evalCond .e rb17.rflags then base + 0x4a#64 + BitVec.ofNat 64 2 + 0x24#64
      else base + 0x4a#64 + BitVec.ofNat 64 2) = base + 0x4c#64 := by
    have hzf : rb17.rflags.zf = false := by
      simp only [rb17, rflags_setRFlags, hRax, computeSub_q64_zf, beq_eq_false_iff_ne.mpr hLen]
    simp only [X86.evalCond, hzf, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0x4a#64 2 0x4c#64
  rw [hpc20]
  -- +0x4c (3B): test rax, rax
  have hs20 := step_test64_self (cfg := runCfg) (pc := base + 0x4c#64)
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb17) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 28 [0x48#8, 0x85#8, 0xc0#8] 0x4c#64 rfl (by decide) rfl) hs20 ?_
  refine reaches_agree_elim_only fun rb18 hAg18 => ?_
  have hrb18_rax : rb18.readReg64 .rax = bufLen := by
    rw [agreeExcept_af_gpr hAg18 .rax, readReg64_setRFlags]; simp only [rb17, readReg64_setRFlags, hRax]
  have hrb18_r14 : rb18.readReg64 .r14 = bufLen := by
    rw [agreeExcept_af_gpr hAg18 .r14, readReg64_setRFlags]; simp only [rb17, readReg64_setRFlags, hR14]
  have hrb18_rsp : rb18.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg18 .rsp, readReg64_setRFlags]; simp only [rb17, readReg64_setRFlags, hRsp]
  have hrb18_df : rb18.rflags.df = false := by
    rw [agreeExcept_af_df hAg18, rflags_setRFlags, computeLogicFlags_df]
    simp only [rb17, rflags_setRFlags, computeSub_q64_df, hDf]
  have hrb18_zf : rb18.rflags.zf = false := by
    rw [agreeExcept_af_zf hAg18, rflags_setRFlags]
    simp only [rb17, readReg64_setRFlags, hRax, computeLogicFlags_q64_zf, beq_eq_false_iff_ne.mpr hZero]
  -- +0x4f (6B): je +0xdc (not taken: bufLen ≠ 0)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x4c#64 3 0x4f#64]
  have hs21 := step_jcc_rel (cfg := runCfg) (pc := base + 0x4f#64) (disp := 0x87#64)
    (bs := [0x0f#8, 0x84#8, 0x87#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb18)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 31 [0x0f#8, 0x84#8, 0x87#8, 0x00#8, 0x00#8, 0x00#8] 0x4f#64 rfl (by decide) rfl) hs21 ?_
  dsimp only [List.length]
  have hpc22 : (if X86.evalCond .e rb18.rflags then base + 0x4f#64 + BitVec.ofNat 64 6 + 0x87#64
      else base + 0x4f#64 + BitVec.ofNat 64 6) = base + 0x55#64 := by
    simp only [X86.evalCond, hrb18_zf, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0x4f#64 6 0x55#64
  rw [hpc22]
  -- +0x55 (3B): mov rcx, r14
  have hs22 := step_mov64_reg (cfg := runCfg) (pc := base + 0x55#64)
    (bs := [0x4c#8, 0x89#8, 0xf1#8]) (dst := .rcx) (src := .r14) (rb := rb18)
    (hNoExt _) (by decide) (by decide) rfl
  rw [hrb18_r14] at hs22
  refine step_in_ctx_only (hsub 37 [0x4c#8, 0x89#8, 0xf1#8] 0x55#64 rfl (by decide) rfl) hs22 ?_
  let rb19 := rb18.writeReg64 .rcx bufLen
  -- +0x58 (3B): sub rcx, rax (rcx = 0, cf = false)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x55#64 3 0x58#64]
  have hs23 := step_sub64_reg (cfg := runCfg) (pc := base + 0x58#64)
    (bs := [0x48#8, 0x29#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rb19)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 40 [0x48#8, 0x29#8, 0xc1#8] 0x58#64 rfl (by decide) rfl) hs23 ?_
  let rb20 := (rb19.writeReg64 .rcx (rb19.readReg64 .rcx - rb19.readReg64 .rax)).setRFlags
    (X86.computeSub .Q64 (rb19.readReg64 .rcx) (rb19.readReg64 .rax) false rb19.rflags.df).2
  have hrb20_rcx : rb20.readReg64 .rcx = 0#64 := by
    simp only [rb20, rb19, readReg64_setRFlags, readReg64_writeReg64_cond, hrb18_rax, BitVec.sub_self]
  have hrb20_cf : rb20.rflags.cf = false := by
    simp only [rb20, rb19, rflags_setRFlags, readReg64_writeReg64_cond, hrb18_rax]
    exact computeSub_q64_cf_self bufLen _
  -- +0x5b (6B): jb +0xea (not taken: cf = false)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x58#64 3 0x5b#64]
  have hs24 := step_jcc_rel (cfg := runCfg) (pc := base + 0x5b#64) (disp := 0x89#64)
    (bs := [0x0f#8, 0x82#8, 0x89#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .b) (rb := rb20)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 43 [0x0f#8, 0x82#8, 0x89#8, 0x00#8, 0x00#8, 0x00#8] 0x5b#64 rfl (by decide) rfl) hs24 ?_
  dsimp only [List.length]
  have hpc25 : (if X86.evalCond .b rb20.rflags then base + 0x5b#64 + BitVec.ofNat 64 6 + 0x89#64
      else base + 0x5b#64 + BitVec.ofNat 64 6) = base + 0x61#64 := by
    simp only [X86.evalCond, hrb20_cf, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0x5b#64 6 0x61#64
  rw [hpc25]
  -- +0x61 (3B): add r12, rax
  have hs25 := step_add64_reg (cfg := runCfg) (pc := base + 0x61#64)
    (bs := [0x49#8, 0x01#8, 0xc4#8]) (dst := .r12) (src := .rax) (rb := rb20)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 49 [0x49#8, 0x01#8, 0xc4#8] 0x61#64 rfl (by decide) rfl) hs25 ?_
  let rb21 := (rb20.writeReg64 .r12 (rb20.readReg64 .r12 + rb20.readReg64 .rax)).setRFlags
    (X86.computeAdd .Q64 (rb20.readReg64 .r12) (rb20.readReg64 .rax) false rb20.rflags.df).2
  -- +0x64 (3B): mov r14, rcx
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x61#64 3 0x64#64]
  have hs26 := step_mov64_reg (cfg := runCfg) (pc := base + 0x64#64)
    (bs := [0x49#8, 0x89#8, 0xce#8]) (dst := .r14) (src := .rcx) (rb := rb21)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb21.readReg64 .rcx = 0#64 by
    simp only [rb21, readReg64_setRFlags, readReg64_writeReg64_cond, hrb20_rcx]] at hs26
  refine step_in_ctx_only (hsub 52 [0x49#8, 0x89#8, 0xce#8] 0x64#64 rfl (by decide) rfl) hs26 ?_
  let rb22 := rb21.writeReg64 .r14 0#64
  -- +0x67 (2B): jmp +0x30
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x64#64 3 0x67#64]
  have hs27 := step_jmp_rel (cfg := runCfg) (pc := base + 0x67#64) (disp := -0x39#64)
    (bs := [0xeb#8, 0xc7#8]) (rb := rb22) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 55 [0xeb#8, 0xc7#8] 0x67#64 rfl (by decide) rfl) hs27 ?_
  -- +0x30 (3B): test r14, r14 (r14 = 0 -> zf = true)
  dsimp only [List.length]; rw [bv64_add_ofNat_disp base 0x67#64 (-0x39#64) 0x30#64 2]
  have hs28 := step_test64_self (cfg := runCfg) (pc := base + 0x30#64)
    (bs := [0x4d#8, 0x85#8, 0xf6#8]) (r := .r14) (rb := rb22) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 0 [0x4d#8, 0x85#8, 0xf6#8] 0x30#64 rfl (by decide) rfl) hs28 ?_
  refine reaches_agree_elim_only fun rb23 hAg23 => ?_
  have hrb23_rsp : rb23.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg23 .rsp]
    simp only [rb22, rb21, rb20, rb19, readReg64_setRFlags, readReg64_writeReg64_cond, hrb18_rsp]
  have hrb23_df : rb23.rflags.df = false := by
    rw [agreeExcept_af_df hAg23, rflags_setRFlags, computeLogicFlags_df]
    simp only [rb22, rb21, rb20, rb19, rflags_writeReg64, rflags_setRFlags,
      computeAdd_q64_df, computeSub_q64_df, hrb18_df]
  have hrb23_zf : rb23.rflags.zf = true := by
    rw [agreeExcept_af_zf hAg23, rflags_setRFlags]
    simp only [rb22, readReg64_writeReg64_cond, computeLogicFlags_q64_zf]; rfl
  -- +0x33 (6B): je +0xcb (taken!)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x30#64 3 0x33#64]
  have hs29 := step_jcc_rel (cfg := runCfg) (pc := base + 0x33#64) (disp := 0x92#64)
    (bs := [0x0f#8, 0x84#8, 0x92#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb23)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx_only (hsub 3 [0x0f#8, 0x84#8, 0x92#8, 0x00#8, 0x00#8, 0x00#8] 0x33#64 rfl (by decide) rfl) hs29 ?_
  dsimp only [List.length]
  have hpcEpi : (if X86.evalCond .e rb23.rflags then base + 0x33#64 + BitVec.ofNat 64 6 + 0x92#64
      else base + 0x33#64 + BitVec.ofNat 64 6) = base + 0xcb#64 := by
    simp only [X86.evalCond, hrb23_zf, ↓reduceIte]
    exact bv64_add_ofNat_disp base 0x33#64 0x92#64 0xcb#64 6
  rw [hpcEpi]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg _ _)
  refine X86.Entails.trans (X86.sepConj_elim_right ctx _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb23)
  exact X86.pure_sepConj_intro_left ⟨hrb23_rsp, hrb23_df⟩ X86.Entails.rfl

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
  let sp := rsp0 - 72#64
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
  have hcapLe : cap ≤ rsp0.toNat := stackCap_le_rsp hCap264 hVa
  refine reaches_codeAtomLoaded_elim fun linkedBytes hreal => ?_
  have hSplit72 : X86.stackBytes rsp0 cap ⊢
      X86.stackBytes sp (cap - 72) ∗ X86.ptsToUninit sp 24 ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8 :=
    X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 72) (by omega))
      (X86.sepConj_mono_right _ (split_72_frame rsp0))
  -- Stage 1: Prologue (`+0x00..+0x14`)
  let F1 := ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
    X86.retSlot rsp0 retAddr ∗ X86.stackBytes sp (cap - 72) ∗ X86.ptsToUninit sp 24 ∗ P
  have hStage1 := X86.Reaches.frame F1 (unixStderr_prologue hCode hNoExt hDf0 hRsi hRdx)
  refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hStage1) ?_
  · have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ X86.stackBytes rsp0 cap ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono hdup (X86.sepConj_mono_left _ hSplit72)) ?_
    dsimp only [F1]; sep_perm
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb9 => ?_
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb9.readReg64 .rsp = sp ∧ rb9.readReg64 .rsi = bufPtr ∧
     rb9.readReg64 .rdx = bufLen ∧ rb9.rflags.df = false⌝ ∗
    (X86.regsOwn rb9 ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗ F1)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrb9_rsp, hrb9_rsi, hrb9_rdx, hrb9_df⟩ => ?_
  by_cases hZero : bufLen = 0#64
  · -- Empty write: straight to epilogue `+0xcb`.
    simp only [hZero, ↓reduceIte]
    have hEpi := unixStderr_epilogue (runCfg := runCfg) (pl := pl) (ctx := ctx) (Q := Q)
      (rb0 := rb0) (rbCur := rb9) (retAddr := retAddr) (cap := cap)
      hCode hNoExt (by omega) hCap264 hrb9_rsp hrb9_df hDf0
    refine reaches_conseq ?_ (fun _ => X86.Entails.rfl) hEpi
    dsimp only [F1]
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
  · -- Non-empty write: Stage 2 -> `call *rbx` -> Stage 3 -> Stage 4.
    simp only [hZero, ↓reduceIte]
    let Saved :=
      X86.retSlot rsp0 retAddr ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToUninit sp 24
    -- Stage 2: GOT load + arg prep (`+0x1a..+0x44`)
    let F2 := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.stackBytes sp (cap - 72) ∗ Saved ∗ P
    have hStage2 := X86.Reaches.frame F2
      (unixStderr_prep_write hCode hreal hNoExt hWriteDef hWriteGot hrb9_rsp hrb9_rsi hrb9_rdx hrb9_df)
    refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hStage2) ?_
    · have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
      dsimp only [F1, F2, Saved]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm
    rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rb15 => ?_
    rw [X86.sepConj_assoc]
    refine X86.Reaches.pure_left fun ⟨hrb15_rsp, hrb15_rbx, hrb15_rdi, hrb15_rsi, hrb15_rdx, hrb15_r14, hrb15_df⟩ => ?_
    -- Indirect call `call *rbx` at `+0x44`
    have hSpAlign : X86.rspAligned16 (rb15.readReg64 .rsp) := by
      rw [hrb15_rsp]; exact X86.rspAlignedEntry_sub_frame hAlign (by decide) (by omega)
    have hSpGe8 : 8 ≤ (rb15.readReg64 .rsp).toNat := by
      rw [hrb15_rsp]; dsimp only [sp]
      have hspToNat : (rsp0 - 72#64).toNat = rsp0.toNat - 72 := by rw [BitVec.toNat_sub]; simp; omega
      omega
    have hCall := call_ind_reg_fnSpecAt (runCfg := runCfg) (pc := base + 0x44#64)
      (bs := [0xff#8, 0xd3#8]) (tgt := .rbx) (ctx := ctx)
      (fnSpec := writeStderrGenericFnSpec bufPtr bufLen P Q writeStackNeed tls)
      (rb := rb15) (cap := cap - 72)
      (hNoExt _) (by decide) (by decide) rfl
      (hNoRsp := by simp [writeStderrGenericFnSpec, sysv6Cc, mkX86Cc]) (hAlign := hSpAlign) (hRspGe := hSpGe8)
      (hDf := hrb15_df) (hCap := by dsimp only [writeStderrGenericFnSpec]; omega)
      (hCallee := by rw [hrb15_rbx]; exact hWrite hZero)
    dsimp only at hCall
    have hCallPre : P ⊢ (writeStderrGenericFnSpec bufPtr bufLen P Q writeStackNeed tls).spec.pre
        (readCallConvArgs sysv6Cc rb15) := by
      dsimp only [writeStderrGenericFnSpec]
      simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      rw [hrb15_rdi, hrb15_rsi, hrb15_rdx]
      exact X86.pure_sepConj_intro_left ⟨by decide, rfl, rfl⟩ X86.Entails.rfl
    have hcode44 : ctx ⊢ X86.codeAt (base + 0x44#64) [0xff#8, 0xd3#8] :=
      codeAt_chunk_sub (X86.Entails.trans hCode unixStderr_chunk_30)
        (bv64_add_ofNat base 0x30#64 20 0x44#64) (by decide) (by decide) rfl
    have hCallFramed := X86.Reaches.frame (ctx ∗ Saved) hCall
    refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hCallFramed) ?_
    · have hdupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
      have hctx3 : ctx ⊢ ctx ∗ ctx ∗ X86.codeAt (base + 0x44#64) [0xff#8, 0xd3#8] :=
        X86.Entails.trans hdupCtx (X86.sepConj_mono_right _ (X86.Entails.trans hdupCtx (X86.sepConj_mono_right _ hcode44)))
      dsimp only [F2]; rw [hrb15_rsp]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ P ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono hctx3 (X86.sepConj_mono_left _ hCallPre)) ?_
      sep_perm
    rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rb16 => ?_
    rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun ⟨hRsp16, hPres16⟩ => ?_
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
      exact X86.pure_sepConj_intro_left (by simpa using hEq) X86.Entails.rfl
    refine X86.Reaches.mono_pre
      (P' := ⌜rb16.readReg64 .rax = bufLen⌝ ∗
        (ctx ∗ X86.regsOwn rb16) ∗ (ctx ∗ X86.stackBytes sp (cap - 72) ∗ Saved ∗ Q))
      (by
        rw [hrb15_rsp]
        have hdupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (writeStderrGenericFnSpec bufPtr bufLen P Q writeStackNeed tls).spec.post
            (readCallConvArgs sysv6Cc rb15) (readCallConvRets sysv6Cc rb16) ∗
          (ctx ∗ X86.regsOwn rb16 ∗ X86.stackBytes sp (cap - 72) ∗ Saved)) ?_
        refine X86.Entails.trans hPost16 ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCtx) ?_
        sep_perm) ?_
    refine X86.Reaches.pure_left fun hrb16_rax => ?_
    obtain ⟨_, _, _, _, hPres16_r14, _⟩ := hPres16.sysv_gprs lookup_sysv6Cc
    have hrb16_rsp : rb16.readReg64 .rsp = sp := by rw [hRsp16]; exact hrb15_rsp
    have hrb16_r14 : rb16.readReg64 .r14 = bufLen := by rw [hPres16_r14]; exact hrb15_r14
    have hrb16_df : rb16.rflags.df = false := by rw [hPres16.df_eq]; exact hrb15_df
    -- Stage 3: Post-write check & loop exit (`+0x46..+0xcb`)
    dsimp only [List.length]; rw [bv64_add_ofNat base 0x44#64 2 0x46#64]
    have hStage3 := X86.Reaches.frame (ctx ∗ X86.stackBytes sp (cap - 72) ∗ Saved ∗ Q)
      (unixStderr_post_write hCode hNoExt hLen hZero hrb16_rax hrb16_r14 hrb16_rsp hrb16_df)
    refine bind_at (reaches_conseq X86.Entails.rfl (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hStage3) ?_
    rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rb23 => ?_
    rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun ⟨hrb23_rsp, hrb23_df⟩ => ?_
    -- Stage 4: Epilogue (`+0xcb..+0xdc`)
    have hEpi := unixStderr_epilogue (runCfg := runCfg) (pl := pl) (ctx := ctx) (Q := Q)
      (rb0 := rb0) (rbCur := rb23) (retAddr := retAddr) (cap := cap)
      hCode hNoExt (by omega) hCap264 hrb23_rsp hrb23_df hDf0
    refine reaches_conseq ?_ (fun _ => X86.Entails.rfl) hEpi
    dsimp only [Saved]; sep_perm

/-! ## 4. Atom 8: `stderrRefWriteAll` (`<&Stderr as std::io::Write>::write_all`) -/

private abbrev stderrRefBytes_00 : List (BitVec 8) :=
  [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8,
   0x41#8, 0x54#8, 0x53#8, 0x49#8, 0x89#8, 0xd6#8, 0x49#8, 0x89#8,
   0xf7#8, 0x48#8, 0x8b#8, 0x07#8, 0x48#8, 0x8b#8, 0x18#8]

private abbrev stderrRefBytes_27 : List (BitVec 8) :=
  [0x4c#8, 0x8b#8, 0x20#8, 0x4d#8, 0x85#8, 0xe4#8, 0x74#8, 0x1b#8,
   0x48#8, 0x8b#8, 0x03#8, 0x49#8, 0x39#8, 0xc4#8, 0x75#8, 0x4d#8]

private abbrev stderrRefBytes_4a : List (BitVec 8) :=
  [0x48#8, 0x89#8, 0xc1#8]

private abbrev stderrRefBytes_54 : List (BitVec 8) :=
  [0x66#8, 0x66#8, 0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
   0x48#8, 0x83#8, 0xf8#8, 0xff#8,
   0x0f#8, 0x84#8, 0x9c#8, 0x00#8, 0x00#8, 0x00#8,
   0x4c#8, 0x8d#8, 0x60#8, 0x01#8]

private abbrev stderrRefBytes_77 : List (BitVec 8) :=
  [0x75#8, 0xe7#8,
   0x4c#8, 0x89#8, 0x21#8,
   0x48#8, 0x8b#8, 0x03#8,
   0x49#8, 0x39#8, 0xc4#8,
   0x74#8, 0xb3#8,
   0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8,
   0x31#8, 0xc0#8,
   0xf0#8, 0x0f#8, 0xb1#8, 0x4b#8, 0x08#8,
   0x0f#8, 0x85#8, 0x9d#8, 0x00#8, 0x00#8, 0x00#8,
   0x4c#8, 0x89#8, 0x23#8,
   0xc7#8, 0x43#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8,
   0x48#8, 0x83#8, 0x7b#8, 0x10#8, 0x00#8,
   0x75#8, 0x64#8,
   0x48#8, 0xc7#8, 0x43#8, 0x10#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
   0x4c#8, 0x89#8, 0xfe#8,
   0x4c#8, 0x89#8, 0xf2#8]

private abbrev stderrRefBytes_ba : List (BitVec 8) :=
  [0x48#8, 0x85#8, 0xc0#8, 0x74#8, 0x22#8]

private abbrev stderrRefBytes_e1 : List (BitVec 8) :=
  [0x31#8, 0xc0#8,
   0x48#8, 0xff#8, 0x43#8, 0x10#8,
   0xff#8, 0x4b#8, 0x0c#8,
   0x75#8, 0x11#8,
   0x48#8, 0xc7#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
   0x31#8, 0xc9#8,
   0x87#8, 0x4b#8, 0x08#8,
   0x83#8, 0xf9#8, 0x02#8,
   0x74#8, 0x45#8,
   0x5b#8,
   0x41#8, 0x5c#8,
   0x41#8, 0x5e#8,
   0x41#8, 0x5f#8,
   0x5d#8,
   0xc3#8]

private theorem stderrRef_chunk_00 {pl : LinkPlacement} :
    CodeAtomLoaded stderrRefWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr stderrRefWriteAllAtom.id + BitVec.ofNat 64 0) stderrRefBytes_00 :=
  codeAtomLoaded_slice_bytes 0 stderrRefBytes_00
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stderrRef_chunk_27 {pl : LinkPlacement} :
    CodeAtomLoaded stderrRefWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr stderrRefWriteAllAtom.id + BitVec.ofNat 64 0x27) stderrRefBytes_27 :=
  codeAtomLoaded_slice_bytes 0x27 stderrRefBytes_27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stderrRef_chunk_4a {pl : LinkPlacement} :
    CodeAtomLoaded stderrRefWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr stderrRefWriteAllAtom.id + BitVec.ofNat 64 0x4a) stderrRefBytes_4a :=
  codeAtomLoaded_slice_bytes 0x4a stderrRefBytes_4a
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stderrRef_chunk_54 {pl : LinkPlacement} :
    CodeAtomLoaded stderrRefWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr stderrRefWriteAllAtom.id + BitVec.ofNat 64 0x54) stderrRefBytes_54 :=
  codeAtomLoaded_slice_bytes 0x54 stderrRefBytes_54
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stderrRef_chunk_77 {pl : LinkPlacement} :
    CodeAtomLoaded stderrRefWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr stderrRefWriteAllAtom.id + BitVec.ofNat 64 0x77) stderrRefBytes_77 :=
  codeAtomLoaded_slice_bytes 0x77 stderrRefBytes_77
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stderrRef_chunk_ba {pl : LinkPlacement} :
    CodeAtomLoaded stderrRefWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr stderrRefWriteAllAtom.id + BitVec.ofNat 64 0xba) stderrRefBytes_ba :=
  codeAtomLoaded_slice_bytes 0xba stderrRefBytes_ba
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem stderrRef_chunk_e1 {pl : LinkPlacement} :
    CodeAtomLoaded stderrRefWriteAllAtom pl ⊢
      X86.codeAt (pl.atomAddr stderrRefWriteAllAtom.id + BitVec.ofNat 64 0xe1) stderrRefBytes_e1 :=
  codeAtomLoaded_slice_bytes 0xe1 stderrRefBytes_e1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Stage A of `stderrRef_lock_call_unlock`: acquire uncontended `ReentrantLock` + `RefCell`
    borrow (`+0x84..+0xb5`) and load `(rsi=bufPtr, rdx=bufLen)`. -/
private theorem stderrRef_lock_acquire {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rbCur : X86Regs} {sp lockPtr bufPtr bufLen tid r13v : BitVec 64}
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rbCur.readReg64 .rsp = sp) (hRbx : rbCur.readReg64 .rbx = lockPtr)
    (hR12 : rbCur.readReg64 .r12 = tid) (hR13 : rbCur.readReg64 .r13 = r13v)
    (hR14 : rbCur.readReg64 .r14 = bufLen) (hR15 : rbCur.readReg64 .r15 = bufPtr)
    (hDf : rbCur.rflags.df = false) :
    let base := pl.atomAddr stderrRefWriteAllAtom.id
    X86.Reaches runCfg (base + 0x84#64)
      (ctx ∗ X86.regsOwn rbCur ∗ StderrLockUnlocked lockPtr)
      (fun pc' =>
        ⌜pc' = base + 0xb5#64⌝ ∗
        (∃ₛ rb6 : X86Regs,
          ⌜rb6.readReg64 .rsp = sp ∧ rb6.readReg64 .rbx = lockPtr ∧
           rb6.readReg64 .r13 = r13v ∧ rb6.readReg64 .rsi = bufPtr ∧
           rb6.readReg64 .rdx = bufLen ∧ rb6.rflags.df = false⌝ ∗
          X86.regsOwn rb6) ∗
        X86.ptsToU64 lockPtr .full tid ∗
        X86.ptsToU32 (lockPtr + 8#64) .full 1#32 ∗
        X86.ptsToU32 (lockPtr + 12#64) .full 1#32 ∗
        X86.ptsToU64 (lockPtr + 16#64) .full 0xffffffffffffffff#64) := by
  intro base
  have hchunk : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0x77) stderrRefBytes_77 :=
    X86.Entails.trans hCode stderrRef_chunk_77
  have hsub : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0x77#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ stderrRefBytes_77.length →
      (stderrRefBytes_77.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk (bv64_add_ofNat base 0x77#64 relOff off hOff) hBnd (by decide) hEq
  dsimp only [StderrLockUnlocked]
  -- +0x84 (5B): mov ecx, 1
  have hs1 := step_mov32_imm (cfg := runCfg) (pc := base + 0x84#64) (v := 1#64)
    (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rbCur)
    (hNoExt _) (by decide) (by decide) rfl (by decide)
  refine step_in_ctx (hsub 13 [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] 0x84#64 rfl (by decide) rfl) hs1 ?_
  let rb1 := rbCur.writeReg64 .rcx 1#64
  -- +0x89 (2B): xor eax, eax
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x84#64 5 0x89#64]
  have hs2 := step_xor32_self (cfg := runCfg) (pc := base + 0x89#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb1) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 18 [0x31#8, 0xc0#8] 0x89#64 rfl (by decide) rfl) hs2 ?_
  refine reaches_agree_elim fun rb2 hAg2 => ?_
  have hrb2_rax : rb2.readReg64 .rax = 0#64 := by
    rw [agreeExcept_af_gpr hAg2 .rax, readReg64_setRFlags]; simp only [readReg64_writeReg64_cond]
  have hrb2_rcx : rb2.readReg64 .rcx = 1#64 := by
    rw [agreeExcept_af_gpr hAg2 .rcx, readReg64_setRFlags]; simp only [rb1, readReg64_writeReg64_cond]
  have hrb2_rbx : rb2.readReg64 .rbx = lockPtr := by
    rw [agreeExcept_af_gpr hAg2 .rbx, readReg64_setRFlags]; simp only [rb1, readReg64_writeReg64_cond, hRbx]
  have hrb2_r12 : rb2.readReg64 .r12 = tid := by
    rw [agreeExcept_af_gpr hAg2 .r12, readReg64_setRFlags]; simp only [rb1, readReg64_writeReg64_cond, hR12]
  have hrb2_r13 : rb2.readReg64 .r13 = r13v := by
    rw [agreeExcept_af_gpr hAg2 .r13, readReg64_setRFlags]; simp only [rb1, readReg64_writeReg64_cond, hR13]
  have hrb2_r14 : rb2.readReg64 .r14 = bufLen := by
    rw [agreeExcept_af_gpr hAg2 .r14, readReg64_setRFlags]; simp only [rb1, readReg64_writeReg64_cond, hR14]
  have hrb2_r15 : rb2.readReg64 .r15 = bufPtr := by
    rw [agreeExcept_af_gpr hAg2 .r15, readReg64_setRFlags]; simp only [rb1, readReg64_writeReg64_cond, hR15]
  have hrb2_rsp : rb2.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg2 .rsp, readReg64_setRFlags]; simp only [rb1, readReg64_writeReg64_cond, hRsp]
  have hrb2_df : rb2.rflags.df = false := by
    rw [agreeExcept_af_df hAg2, rflags_setRFlags, computeLogicFlags_df]
    simp only [rb1, rflags_writeReg64, hDf]
  -- +0x8b (5B): lock cmpxchg [rbx + 8], ecx (0 -> 1, zf = true)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x89#64 2 0x8b#64]
  have hs3 := step_lock_cmpxchg32_baseDisp_eq (cfg := runCfg) (pc := base + 0x8b#64)
    (disp := 8#64) (vOld := 0#32) (bs := [0xf0#8, 0x0f#8, 0xb1#8, 0x4b#8, 0x08#8])
    (base := .rbx) (src := .rcx) (rb := rb2)
    (hNoExt _) (by decide) (by decide) rfl (by rw [hrb2_rax]; rfl)
  dsimp only at hs3
  rw [hrb2_rbx, show (rb2.readReg64 .rcx).truncate 32 = 1#32 by rw [hrb2_rcx]; rfl] at hs3
  refine step_in_ctx (hsub 20 [0xf0#8, 0x0f#8, 0xb1#8, 0x4b#8, 0x08#8] 0x8b#64 rfl (by decide) rfl) hs3 ?_
  let rb3 := rb2.setRFlags (X86.computeSub .D32 ((0#32).zeroExtend 64) ((0#32).zeroExtend 64) false rb2.rflags.df).2
  -- +0x90 (6B): jne +0x133 (not taken: zf = true)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x8b#64 5 0x90#64]
  have hs4 := step_jcc_rel (cfg := runCfg) (pc := base + 0x90#64) (disp := 0x9d#64)
    (bs := [0x0f#8, 0x85#8, 0x9d#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .ne) (rb := rb3)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 25 [0x0f#8, 0x85#8, 0x9d#8, 0x00#8, 0x00#8, 0x00#8] 0x90#64 rfl (by decide) rfl) hs4 ?_
  dsimp only [List.length]
  have hpc5 : (if X86.evalCond .ne rb3.rflags then base + 0x90#64 + BitVec.ofNat 64 6 + 0x9d#64
      else base + 0x90#64 + BitVec.ofNat 64 6) = base + 0x96#64 := by
    have hzf : rb3.rflags.zf = true := by
      simp only [rb3, rflags_setRFlags]; exact computeSub_d32_zf_0_0 _
    simp only [X86.evalCond, hzf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0x90#64 6 0x96#64
  rw [hpc5]
  -- +0x96 (3B): mov [rbx], r12
  have hs5 := step_store64_reg_ptsTo (cfg := runCfg) (pc := base + 0x96#64) (disp := 0#64)
    (bs := [0x4c#8, 0x89#8, 0x23#8]) (base := .rbx) (src := .r12) (rb := rb3) (vOld := 0#64)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs5
  rw [show rb3.readReg64 .rbx + 0#64 = lockPtr by simp only [rb3, readReg64_setRFlags, hrb2_rbx, BitVec.add_zero],
      show rb3.readReg64 .r12 = tid by simp only [rb3, readReg64_setRFlags, hrb2_r12]] at hs5
  refine step_in_ctx (hsub 31 [0x4c#8, 0x89#8, 0x23#8] 0x96#64 rfl (by decide) rfl) hs5 ?_
  -- +0x99 (7B): movl [rbx + 0xc], 1
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x96#64 3 0x99#64]
  have hs6 := step_store32_imm_ptsTo (cfg := runCfg) (pc := base + 0x99#64) (disp := 12#64)
    (v := 1#64) (vOld := 0#32) (bs := [0xc7#8, 0x43#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8])
    (base := .rbx) (rb := rb3) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs6
  rw [show rb3.readReg64 .rbx + 12#64 = lockPtr + 12#64 by simp only [rb3, readReg64_setRFlags, hrb2_rbx]] at hs6
  refine step_in_ctx (hsub 34 [0xc7#8, 0x43#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] 0x99#64 rfl (by decide) rfl) hs6 ?_
  -- +0xa0 (5B): cmpq [rbx + 0x10], 0
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x99#64 7 0xa0#64]
  have hs7 := step_cmp64_mem_imm (cfg := runCfg) (pc := base + 0xa0#64) (disp := 16#64) (imm := 0#64)
    (bs := [0x48#8, 0x83#8, 0x7b#8, 0x10#8, 0x00#8]) (base := .rbx) (rb := rb3)
    (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs7
  rw [show rb3.readReg64 .rbx + 16#64 = lockPtr + 16#64 by simp only [rb3, readReg64_setRFlags, hrb2_rbx]] at hs7
  refine step_in_ctx (hsub 41 [0x48#8, 0x83#8, 0x7b#8, 0x10#8, 0x00#8] 0xa0#64 rfl (by decide) rfl) hs7 ?_
  let rb4 := rb3.setRFlags (X86.computeSub .Q64 0#64 0#64 false rb3.rflags.df).2
  -- +0xa5 (2B): jne +0x10b (not taken: zf = true)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xa0#64 5 0xa5#64]
  have hs8 := step_jcc_rel (cfg := runCfg) (pc := base + 0xa5#64) (disp := 0x64#64)
    (bs := [0x75#8, 0x64#8]) (cc := .ne) (rb := rb4) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 46 [0x75#8, 0x64#8] 0xa5#64 rfl (by decide) rfl) hs8 ?_
  dsimp only [List.length]
  have hpc9 : (if X86.evalCond .ne rb4.rflags then base + 0xa5#64 + BitVec.ofNat 64 2 + 0x64#64
      else base + 0xa5#64 + BitVec.ofNat 64 2) = base + 0xa7#64 := by
    have hzf : rb4.rflags.zf = true := by simp only [rb4, rflags_setRFlags, computeSub_q64_zf]; rfl
    simp only [X86.evalCond, hzf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0xa5#64 2 0xa7#64
  rw [hpc9]
  -- +0xa7 (8B): movq [rbx + 0x10], -1
  have hs9 := step_store64_imm_ptsTo (cfg := runCfg) (pc := base + 0xa7#64) (disp := 16#64)
    (vOld := 0#64) (v := 0xffffffffffffffff#64)
    (bs := [0x48#8, 0xc7#8, 0x43#8, 0x10#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8]) (base := .rbx) (rb := rb4)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs9
  rw [show rb4.readReg64 .rbx + 16#64 = lockPtr + 16#64 by
    simp only [rb4, rb3, readReg64_setRFlags, hrb2_rbx]] at hs9
  refine step_in_ctx (hsub 48 [0x48#8, 0xc7#8, 0x43#8, 0x10#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] 0xa7#64 rfl (by decide) rfl) hs9 ?_
  -- +0xaf (3B): mov rsi, r15
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xa7#64 8 0xaf#64]
  have hs10 := step_mov64_reg (cfg := runCfg) (pc := base + 0xaf#64)
    (bs := [0x4c#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .r15) (rb := rb4)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb4.readReg64 .r15 = bufPtr by simp only [rb4, rb3, readReg64_setRFlags, hrb2_r15]] at hs10
  refine step_in_ctx (hsub 56 [0x4c#8, 0x89#8, 0xfe#8] 0xaf#64 rfl (by decide) rfl) hs10 ?_
  let rb5 := rb4.writeReg64 .rsi bufPtr
  -- +0xb2 (3B): mov rdx, r14
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xaf#64 3 0xb2#64]
  have hs11 := step_mov64_reg (cfg := runCfg) (pc := base + 0xb2#64)
    (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14) (rb := rb5)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb5.readReg64 .r14 = bufLen by
    simp only [rb5, rb4, rb3, readReg64_writeReg64_cond, readReg64_setRFlags, hrb2_r14]] at hs11
  refine step_in_ctx (hsub 59 [0x4c#8, 0x89#8, 0xf2#8] 0xb2#64 rfl (by decide) rfl) hs11 ?_
  let rb6 := rb5.writeReg64 .rdx bufLen
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xb2#64 3 0xb5#64]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg _ _)
  refine X86.Entails.trans (X86.sepConj_elim_right ctx _) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.regsOwn rb6 ∗
    (X86.ptsToU64 lockPtr .full tid ∗ X86.ptsToU32 (lockPtr + 8#64) .full 1#32 ∗
      X86.ptsToU32 (lockPtr + 12#64) .full 1#32 ∗
      X86.ptsToU64 (lockPtr + 16#64) .full 0xffffffffffffffff#64)) ?_
  refine X86.sepConj_mono_left _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rb6))
  refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rb6, rb5, rb4, rb3, readReg64_writeReg64_cond, readReg64_setRFlags, hrb2_rsp]
  · simp only [rb6, rb5, rb4, rb3, readReg64_writeReg64_cond, readReg64_setRFlags, hrb2_rbx]
  · simp only [rb6, rb5, rb4, rb3, readReg64_writeReg64_cond, readReg64_setRFlags, hrb2_r13]
  · simp only [rb6, rb5, readReg64_writeReg64_cond]
  · simp only [rb6, readReg64_writeReg64_cond]
  · simp only [rb6, rb5, rb4, rb3, rflags_writeReg64, rflags_setRFlags,
      computeSub_q64_df, computeSub_d32_df, hrb2_df]

/-- Stage B of `stderrRef_lock_call_unlock`: post-call check & uncontended unlock (`+0xba..+0xfd`),
    restoring `StderrLockUnlocked lockPtr`. -/
private theorem stderrRef_unlock {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb7 : X86Regs} {sp lockPtr tid r13v : BitVec 64}
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRax : rb7.readReg64 .rax = 0#64) (hRsp : rb7.readReg64 .rsp = sp)
    (hRbx : rb7.readReg64 .rbx = lockPtr) (hR13 : rb7.readReg64 .r13 = r13v)
    (hDf : rb7.rflags.df = false) :
    let base := pl.atomAddr stderrRefWriteAllAtom.id
    X86.Reaches runCfg (base + 0xba#64)
      (ctx ∗ X86.regsOwn rb7 ∗
        X86.ptsToU64 lockPtr .full tid ∗
        X86.ptsToU32 (lockPtr + 8#64) .full 1#32 ∗
        X86.ptsToU32 (lockPtr + 12#64) .full 1#32 ∗
        X86.ptsToU64 (lockPtr + 16#64) .full 0xffffffffffffffff#64)
      (fun pc' =>
        ⌜pc' = base + 0xfd#64⌝ ∗
        (∃ₛ rb14 : X86Regs,
          ⌜rb14.readReg64 .rax = 0#64 ∧ rb14.readReg64 .r13 = r13v ∧
           rb14.readReg64 .rsp = sp ∧ rb14.rflags.df = false⌝ ∗
          X86.regsOwn rb14) ∗
        StderrLockUnlocked lockPtr) := by
  intro base
  have hchunk_ba : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0xba) stderrRefBytes_ba :=
    X86.Entails.trans hCode stderrRef_chunk_ba
  have hchunk_e1 : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0xe1) stderrRefBytes_e1 :=
    X86.Entails.trans hCode stderrRef_chunk_e1
  have hsubBa : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0xba#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ stderrRefBytes_ba.length →
      (stderrRefBytes_ba.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk_ba (bv64_add_ofNat base 0xba#64 relOff off hOff) hBnd (by decide) hEq
  have hsubE1 : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0xe1#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ stderrRefBytes_e1.length →
      (stderrRefBytes_e1.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk_e1 (bv64_add_ofNat base 0xe1#64 relOff off hOff) hBnd (by decide) hEq
  -- +0xba (3B): test rax, rax (rax = 0 -> zf = true)
  have hs13 := step_test64_self (cfg := runCfg) (pc := base + 0xba#64)
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb7) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsubBa 0 [0x48#8, 0x85#8, 0xc0#8] 0xba#64 rfl (by decide) rfl) hs13 ?_
  refine reaches_agree_elim fun rb8 hAg8 => ?_
  have hrb8_rsp : rb8.readReg64 .rsp = sp := by rw [agreeExcept_af_gpr hAg8 .rsp]; exact hRsp
  have hrb8_rbx : rb8.readReg64 .rbx = lockPtr := by rw [agreeExcept_af_gpr hAg8 .rbx]; exact hRbx
  have hrb8_r13 : rb8.readReg64 .r13 = r13v := by rw [agreeExcept_af_gpr hAg8 .r13]; exact hR13
  have hrb8_df : rb8.rflags.df = false := by rw [agreeExcept_af_df hAg8]; exact hDf
  have hrb8_zf : rb8.rflags.zf = true := by
    rw [agreeExcept_af_zf hAg8, rflags_setRFlags, hRax, computeLogicFlags_q64_zf]; rfl
  -- +0xbd (2B): je +0xe1 (taken!)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xba#64 3 0xbd#64]
  have hs14 := step_jcc_rel (cfg := runCfg) (pc := base + 0xbd#64) (disp := 0x22#64)
    (bs := [0x74#8, 0x22#8]) (cc := .e) (rb := rb8) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsubBa 3 [0x74#8, 0x22#8] 0xbd#64 rfl (by decide) rfl) hs14 ?_
  dsimp only [List.length]
  have hpc15 : (if X86.evalCond .e rb8.rflags then base + 0xbd#64 + BitVec.ofNat 64 2 + 0x22#64
      else base + 0xbd#64 + BitVec.ofNat 64 2) = base + 0xe1#64 := by
    simp only [X86.evalCond, hrb8_zf, ↓reduceIte]
    exact bv64_add_ofNat_disp base 0xbd#64 0x22#64 0xe1#64 2
  rw [hpc15]
  -- +0xe1 (2B): xor eax, eax
  have hs15 := step_xor32_self (cfg := runCfg) (pc := base + 0xe1#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb8) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsubE1 0 [0x31#8, 0xc0#8] 0xe1#64 rfl (by decide) rfl) hs15 ?_
  refine reaches_agree_elim fun rb9 hAg9 => ?_
  have hrb9_rax : rb9.readReg64 .rax = 0#64 := by rw [agreeExcept_af_gpr hAg9 .rax]; rfl
  have hrb9_rbx : rb9.readReg64 .rbx = lockPtr := by rw [agreeExcept_af_gpr hAg9 .rbx]; exact hrb8_rbx
  have hrb9_r13 : rb9.readReg64 .r13 = r13v := by rw [agreeExcept_af_gpr hAg9 .r13]; exact hrb8_r13
  have hrb9_rsp : rb9.readReg64 .rsp = sp := by rw [agreeExcept_af_gpr hAg9 .rsp]; exact hrb8_rsp
  have hrb9_df : rb9.rflags.df = false := by rw [agreeExcept_af_df hAg9]; exact hrb8_df
  -- +0xe3 (4B): incq [rbx + 0x10] (-1 + 1 = 0)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xe1#64 2 0xe3#64]
  have hs16 := step_inc64_mem_baseDisp (cfg := runCfg) (pc := base + 0xe3#64) (disp := 16#64)
    (vOld := 0xffffffffffffffff#64) (bs := [0x48#8, 0xff#8, 0x43#8, 0x10#8])
    (base := .rbx) (rb := rb9) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs16
  rw [hrb9_rbx, show (0xffffffffffffffff#64 + 1#64 : BitVec 64) = 0#64 from rfl] at hs16
  refine step_in_ctx (hsubE1 2 [0x48#8, 0xff#8, 0x43#8, 0x10#8] 0xe3#64 rfl (by decide) rfl) hs16 ?_
  let rb10 := rb9.setRFlags
    { (X86.computeAdd .Q64 0xffffffffffffffff#64 1#64 false rb9.rflags.df).2 with cf := rb9.rflags.cf }
  -- +0xe7 (3B): decl [rbx + 0xc] (1 - 1 = 0, zf = true)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xe3#64 4 0xe7#64]
  have hs17 := step_dec32_mem_baseDisp (cfg := runCfg) (pc := base + 0xe7#64) (disp := 12#64)
    (vOld := 1#32) (bs := [0xff#8, 0x4b#8, 0x0c#8]) (base := .rbx) (rb := rb10)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs17
  rw [show rb10.readReg64 .rbx = lockPtr by simp only [rb10, readReg64_setRFlags, hrb9_rbx],
      show (1#32 - 1#32 : BitVec 32) = 0#32 from rfl] at hs17
  refine step_in_ctx (hsubE1 6 [0xff#8, 0x4b#8, 0x0c#8] 0xe7#64 rfl (by decide) rfl) hs17 ?_
  let rb11 := rb10.setRFlags
    { (X86.computeSub .D32 ((1#32).zeroExtend 64) 1#64 false rb10.rflags.df).2 with cf := rb10.rflags.cf }
  -- +0xea (2B): jne +0xfd (not taken: zf = true)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xe7#64 3 0xea#64]
  have hs18 := step_jcc_rel (cfg := runCfg) (pc := base + 0xea#64) (disp := 0x11#64)
    (bs := [0x75#8, 0x11#8]) (cc := .ne) (rb := rb11) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsubE1 9 [0x75#8, 0x11#8] 0xea#64 rfl (by decide) rfl) hs18 ?_
  dsimp only [List.length]
  have hpc19 : (if X86.evalCond .ne rb11.rflags then base + 0xea#64 + BitVec.ofNat 64 2 + 0x11#64
      else base + 0xea#64 + BitVec.ofNat 64 2) = base + 0xec#64 := by
    have hzf : rb11.rflags.zf = true := by
      simp only [rb11, rflags_setRFlags, rflags_with_cf_zf]; exact computeSub_d32_zf_1_1 _
    simp only [X86.evalCond, hzf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0xea#64 2 0xec#64
  rw [hpc19]
  -- +0xec (7B): movq [rbx], 0
  have hs19 := step_store64_imm_ptsTo (cfg := runCfg) (pc := base + 0xec#64) (disp := 0#64)
    (vOld := tid) (v := 0#64) (bs := [0x48#8, 0xc7#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (base := .rbx) (rb := rb11) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs19
  rw [show rb11.readReg64 .rbx + 0#64 = lockPtr by
    simp only [rb11, rb10, readReg64_setRFlags, hrb9_rbx, BitVec.add_zero]] at hs19
  refine step_in_ctx (hsubE1 11 [0x48#8, 0xc7#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] 0xec#64 rfl (by decide) rfl) hs19 ?_
  -- +0xf3 (2B): xor ecx, ecx
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xec#64 7 0xf3#64]
  have hs20 := step_xor32_self (cfg := runCfg) (pc := base + 0xf3#64)
    (bs := [0x31#8, 0xc9#8]) (r := .rcx) (rb := rb11) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsubE1 18 [0x31#8, 0xc9#8] 0xf3#64 rfl (by decide) rfl) hs20 ?_
  refine reaches_agree_elim fun rb12 hAg12 => ?_
  have hrb12_rax : rb12.readReg64 .rax = 0#64 := by
    rw [agreeExcept_af_gpr hAg12 .rax, readReg64_setRFlags]
    simp only [rb11, rb10, readReg64_writeReg64_cond, readReg64_setRFlags, hrb9_rax]
  have hrb12_rbx : rb12.readReg64 .rbx = lockPtr := by
    rw [agreeExcept_af_gpr hAg12 .rbx, readReg64_setRFlags]
    simp only [rb11, rb10, readReg64_writeReg64_cond, readReg64_setRFlags, hrb9_rbx]
  have hrb12_r13 : rb12.readReg64 .r13 = r13v := by
    rw [agreeExcept_af_gpr hAg12 .r13, readReg64_setRFlags]
    simp only [rb11, rb10, readReg64_writeReg64_cond, readReg64_setRFlags, hrb9_r13]
  have hrb12_rcx : rb12.readReg64 .rcx = 0#64 := by
    rw [agreeExcept_af_gpr hAg12 .rcx, readReg64_setRFlags]; simp only [readReg64_writeReg64_cond]
  have hrb12_rsp : rb12.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg12 .rsp, readReg64_setRFlags]
    simp only [rb11, rb10, readReg64_writeReg64_cond, readReg64_setRFlags, hrb9_rsp]
  have hrb12_df : rb12.rflags.df = false := by
    rw [agreeExcept_af_df hAg12, rflags_setRFlags, computeLogicFlags_df]
    simp only [rb11, rb10, rflags_setRFlags, computeSub_d32_df, computeAdd_q64_df, hrb9_df]
  -- +0xf5 (3B): xchg [rbx + 8], ecx ([rbx+8]:=0, ecx:=1)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xf3#64 2 0xf5#64]
  have hs21 := step_xchgMem32_baseDisp (cfg := runCfg) (pc := base + 0xf5#64) (disp := 8#64)
    (vOld := 1#32) (bs := [0x87#8, 0x4b#8, 0x08#8]) (base := .rbx) (reg := .rcx) (rb := rb12)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs21
  rw [hrb12_rbx, show (rb12.readReg64 .rcx).truncate 32 = 0#32 by rw [hrb12_rcx]; rfl] at hs21
  refine step_in_ctx (hsubE1 20 [0x87#8, 0x4b#8, 0x08#8] 0xf5#64 rfl (by decide) rfl) hs21 ?_
  let rb13 := rb12.writeReg64 .rcx ((1#32).zeroExtend 64)
  -- +0xf8 (3B): cmp ecx, 2 (1 ≠ 2 -> zf = false)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xf5#64 3 0xf8#64]
  have hs22 := step_cmp32_imm (cfg := runCfg) (pc := base + 0xf8#64) (imm := 2#64)
    (bs := [0x83#8, 0xf9#8, 0x02#8]) (lhs := .rcx) (rb := rb13) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsubE1 23 [0x83#8, 0xf9#8, 0x02#8] 0xf8#64 rfl (by decide) rfl) hs22 ?_
  let rb14 := rb13.setRFlags
    (X86.computeSub .D32 ((rb13.readReg64 .rcx).truncate 32 |>.zeroExtend 64)
      (2#64 &&& X86.opSizeMask .D32) false rb13.rflags.df).2
  -- +0xfb (2B): je +0x142 (not taken: zf = false)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xf8#64 3 0xfb#64]
  have hs23 := step_jcc_rel (cfg := runCfg) (pc := base + 0xfb#64) (disp := 0x45#64)
    (bs := [0x74#8, 0x45#8]) (cc := .e) (rb := rb14) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsubE1 26 [0x74#8, 0x45#8] 0xfb#64 rfl (by decide) rfl) hs23 ?_
  dsimp only [List.length]
  have hpc24 : (if X86.evalCond .e rb14.rflags then base + 0xfb#64 + BitVec.ofNat 64 2 + 0x45#64
      else base + 0xfb#64 + BitVec.ofNat 64 2) = base + 0xfd#64 := by
    have hzf : rb14.rflags.zf = false := by
      simp only [rb14, rb13, rflags_setRFlags, readReg64_writeReg64_cond]
      exact computeSub_d32_zf_1_2 _
    simp only [X86.evalCond, hzf, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0xfb#64 2 0xfd#64
  rw [hpc24]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg _ _)
  refine X86.Entails.trans (X86.sepConj_elim_right ctx _) ?_
  dsimp only [StderrLockUnlocked]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.regsOwn rb14 ∗
    (X86.ptsToU64 lockPtr .full 0#64 ∗ X86.ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
      X86.ptsToU32 (lockPtr + 12#64) .full 0#32 ∗ X86.ptsToU64 (lockPtr + 16#64) .full 0#64)) ?_
  refine X86.sepConj_mono_left _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rb14))
  refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rb14, rb13, readReg64_setRFlags, readReg64_writeReg64_cond, hrb12_rax]
  · simp only [rb14, rb13, readReg64_setRFlags, readReg64_writeReg64_cond, hrb12_r13]
  · simp only [rb14, rb13, readReg64_setRFlags, readReg64_writeReg64_cond, hrb12_rsp]
  · simp only [rb14, rb13, rflags_setRFlags, computeSub_d32_df, rflags_writeReg64, hrb12_df]

/-- Stage C of `stderrRef_lock_call_unlock`: epilogue (`+0xfd..+0x106`), popping 5 callee-saved
    registers, executing `ret`, and rejoining the 40-byte stack frame. -/
private theorem stderrRef_epilogue {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 rb14 : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCap : 40 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hRax : rb14.readReg64 .rax = 0#64)
    (hR13 : rb14.readReg64 .r13 = rb0.readReg64 .r13)
    (hRsp : rb14.readReg64 .rsp = rb0.readReg64 .rsp - 40#64)
    (hDf : rb14.rflags.df = false) (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr stderrRefWriteAllAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let sp := rsp0 - 40#64
    X86.Reaches runCfg (base + 0xfd#64)
      (ctx ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
        X86.stackBytes sp (cap - 40))
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝) := by
  intro base rsp0 sp
  have hchunk : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0xe1) stderrRefBytes_e1 :=
    X86.Entails.trans hCode stderrRef_chunk_e1
  have hsub : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0xe1#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ stderrRefBytes_e1.length →
      (stderrRefBytes_e1.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk (bv64_add_ofNat base 0xe1#64 relOff off hOff) hBnd (by decide) hEq
  -- +0xfd (1B): pop rbx
  have hs24 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xfd#64)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb14) (v := rb0.readReg64 .rbx)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs24; rw [hRsp] at hs24
  refine step_in_ctx (hsub 28 [0x5b#8] 0xfd#64 rfl (by decide) rfl) hs24 ?_
  let rb15 := (rb14.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  -- +0xfe (2B): pop r12
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xfd#64 1 0xfe#64]
  have hs25 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0xfe#64)
    (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb15) (v := rb0.readReg64 .r12)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs25
  rw [show rb15.readReg64 .rsp = rsp0 - 32#64 by
    simp only [rb15, readReg64_writeReg64_cond]; exact bv64_sub_add rsp0 40#64 8#64 32#64] at hs25
  refine step_in_ctx (hsub 29 [0x41#8, 0x5c#8] 0xfe#64 rfl (by decide) rfl) hs25 ?_
  let rb16 := (rb15.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  -- +0x100 (2B): pop r14
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xfe#64 2 0x100#64]
  have hs26 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x100#64)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb16) (v := rb0.readReg64 .r14)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs26
  rw [show rb16.readReg64 .rsp = rsp0 - 24#64 by
    simp only [rb16, readReg64_writeReg64_cond]; exact bv64_sub_add rsp0 32#64 8#64 24#64] at hs26
  refine step_in_ctx (hsub 31 [0x41#8, 0x5e#8] 0x100#64 rfl (by decide) rfl) hs26 ?_
  let rb17 := (rb16.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb0.readReg64 .r14)
  -- +0x102 (2B): pop r15
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x100#64 2 0x102#64]
  have hs27 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x102#64)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb17) (v := rb0.readReg64 .r15)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs27
  rw [show rb17.readReg64 .rsp = rsp0 - 16#64 by
    simp only [rb17, readReg64_writeReg64_cond]; exact bv64_sub_add rsp0 24#64 8#64 16#64] at hs27
  refine step_in_ctx (hsub 33 [0x41#8, 0x5f#8] 0x102#64 rfl (by decide) rfl) hs27 ?_
  let rb18 := (rb17.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15)
  -- +0x104 (1B): pop rbp
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x102#64 2 0x104#64]
  have hs28 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x104#64)
    (bs := [0x5d#8]) (dst := .rbp) (rb := rb18) (v := rb0.readReg64 .rbp)
    (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs28
  rw [show rb18.readReg64 .rsp = rsp0 - 8#64 by
    simp only [rb18, readReg64_writeReg64_cond]; exact bv64_sub_add rsp0 16#64 8#64 8#64] at hs28
  refine step_in_ctx (hsub 35 [0x5d#8] 0x104#64 rfl (by decide) rfl) hs28 ?_
  let rb19 := (rb18.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp)
  -- +0x105 (1B): ret
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x104#64 1 0x105#64]
  have hs29 := X86.step_ret (cfg := runCfg) (pc := base + 0x105#64) (retAddr := retAddr)
    (rb := rb19) (q := .full) (hNoExt _)
  dsimp only at hs29
  rw [show rb19.readReg64 .rsp = rsp0 by
    simp only [rb19, readReg64_writeReg64_cond]; exact bv64_sub_add_cancel rsp0 8#64] at hs29
  let rbF := rb19.writeReg64 .rsp (rsp0 + 8#64)
  have hPres : SysvPreserved sysv6Cc rb0 rbF :=
    sysvPreserved_of_regs
      (hrsp := by simp only [rbF, readReg64_writeReg64_cond, rsp0])
      (hdf := by simp only [rbF, rb19, rb18, rb17, rb16, rb15, rflags_writeReg64, hDf, hDf0])
      (hrbx := by simp only [rbF, rb19, rb18, rb17, rb16, rb15, readReg64_writeReg64_cond])
      (hrbp := by simp only [rbF, rb19, readReg64_writeReg64_cond])
      (hr12 := by simp only [rbF, rb19, rb18, rb17, rb16, readReg64_writeReg64_cond])
      (hr13 := by simp only [rbF, rb19, rb18, rb17, rb16, rb15, readReg64_writeReg64_cond, hR13])
      (hr14 := by simp only [rbF, rb19, rb18, rb17, readReg64_writeReg64_cond])
      (hr15 := by simp only [rbF, rb19, rb18, readReg64_writeReg64_cond])
  have hRet : readCallConvRets sysv6Cc rbF = [.int .w64 0#64] := by
    simp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    have hrax : rbF.readReg64 .rax = 0#64 := by
      simp only [rbF, rb19, rb18, rb17, rb16, rb15, readReg64_writeReg64_cond, hRax]
    rw [hrax]
  refine step_in_ctx (hsub 36 [0xc3#8] 0x105#64 rfl (by decide) rfl) hs29 ?_
    (by rw [X86.retSlot_eq_ptsTo]; sep_perm)
  refine reaches_bupd (Q :=
    ∃ₛ rb' : X86Regs,
      ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes rsp0 cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝) ?_ (X86.Reaches.refl runCfg retAddr _)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (ctx ∗ X86.regsOwn rbF ∗ X86.ptsToU64 rsp0 .full retAddr) ∗
    (X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.stackBytes sp (cap - 40))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (join_40_ptsToU64 rsp0 _ _ _ _ _ hCap hCap264)) ?_
  refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbF)
  refine X86.pure_sepConj_intro_left hPres ?_
  rw [show X86.ptsToU64 rsp0 .full retAddr = X86.retSlot rsp0 retAddr from
    (X86.retSlot_eq_ptsTo rsp0 retAddr).symm]
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_right ctx _)) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ X86.regsOwn rbF ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗ X86.emp) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  exact X86.Entails.trans (X86.pure_sepConj_intro_left hRet X86.Entails.rfl) (by sep_perm)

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
  let Saved :=
    X86.retSlot rsp0 retAddr ∗
    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
    X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
    X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
    X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx)
  -- Stage A: acquire lock (`+0x84..+0xb5`)
  let FA := ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ Saved ∗ X86.stackBytes sp (cap - 40) ∗ P
  have hAcq := X86.Reaches.frame FA
    (stderrRef_lock_acquire hCode hNoExt hRsp hRbx hR12 hR13 hR14 hR15 hDf)
  refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hAcq) ?_
  · have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    dsimp only [FA, Saved]
    refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
    sep_perm
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb6 => ?_
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb6.readReg64 .rsp = sp ∧ rb6.readReg64 .rbx = lockPtr ∧
     rb6.readReg64 .r13 = rb0.readReg64 .r13 ∧ rb6.readReg64 .rsi = bufPtr ∧
     rb6.readReg64 .rdx = bufLen ∧ rb6.rflags.df = false⌝ ∗
    (X86.regsOwn rb6 ∗
      X86.ptsToU64 lockPtr .full tid ∗ X86.ptsToU32 (lockPtr + 8#64) .full 1#32 ∗
      X86.ptsToU32 (lockPtr + 12#64) .full 1#32 ∗
      X86.ptsToU64 (lockPtr + 16#64) .full 0xffffffffffffffff#64 ∗ FA)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrb6_rsp, hrb6_rbx, hrb6_r13, hrb6_rsi, hrb6_rdx, hrb6_df⟩ => ?_
  -- Call `unixStderrWriteAll` at `+0xb5` (reloc at 0xb6 = 182)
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
  let Locked :=
    X86.ptsToU64 lockPtr .full tid ∗ X86.ptsToU32 (lockPtr + 8#64) .full 1#32 ∗
    X86.ptsToU32 (lockPtr + 12#64) .full 1#32 ∗
    X86.ptsToU64 (lockPtr + 16#64) .full 0xffffffffffffffff#64
  refine X86.Reaches.mono_pre
    (P' := ⌜base + 0xb5#64 + 5#64 + dispCall.signExtend 64 = pl.atomAddr unixStderrWriteAllAtom.id⌝ ∗
      X86.codeAt (base + 0xb5#64) (0xe8#8 :: X86.Obj.leBytes32 dispCall) ∗
      ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb6 ∗
      X86.stackBytes sp (cap - 40) ∗ Saved ∗ Locked ∗ P)
    (by
      have hdup := X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
        (X86.sepConj_mono_left _ (X86.Entails.trans hCode hCallRel))
      have hTgtEq : pl.codeTargetBase rCall.target = pl.atomAddr unixStderrWriteAllAtom.id := by
        simp only [rCall, LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget,
          LinkPlacement.targetBase, Bool.false_eq_true, ↓reduceIte]; bv_addr
      rw [hTgtEq] at hdup
      dsimp only [FA, Locked]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun hCallTgt => ?_
  have hSpAlign : X86.rspAligned16 (rb6.readReg64 .rsp) := by
    rw [hrb6_rsp]; exact X86.rspAlignedEntry_sub_frame hAlign0 (by decide) hRspGe40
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
    exact X86.pure_sepConj_intro_left ⟨hrb6_rsi, hrb6_rdx⟩ X86.Entails.rfl
  have hCallFramed := X86.Reaches.frame (ctx ∗ Saved ∗ Locked) hCallStep
  refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hCallFramed) ?_
  · rw [hrb6_rsp]
    have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ P ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono hdup (X86.sepConj_mono_left _ hCallPre)) ?_
    sep_perm
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rb7 => ?_
  rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun ⟨hRsp7, hPres7⟩ => ?_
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
    exact X86.pure_sepConj_intro_left (by simpa using hEq) X86.Entails.rfl
  refine X86.Reaches.mono_pre
    (P' := ⌜rb7.readReg64 .rax = 0#64⌝ ∗
      (ctx ∗ X86.regsOwn rb7 ∗ Locked) ∗ (ctx ∗ X86.stackBytes sp (cap - 40) ∗ Saved ∗ Q))
    (by
      rw [hrb6_rsp]
      have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (unixStderrWriteAllFnSpec bufPtr bufLen P Q writeStackNeed (some tp)).spec.post
          (readCallConvArgs sysv6Cc rb6) (readCallConvRets sysv6Cc rb7) ∗
        (ctx ∗ X86.regsOwn rb7 ∗ X86.stackBytes sp (cap - 40) ∗ Saved ∗ Locked)) ?_
      refine X86.Entails.trans hPost7 ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun hrb7_rax => ?_
  obtain ⟨hPres7_rbx, _, _, hPres7_r13, _, _⟩ := hPres7.sysv_gprs lookup_sysv6Cc
  have hrb7_rsp : rb7.readReg64 .rsp = sp := by rw [hRsp7]; exact hrb6_rsp
  have hrb7_rbx : rb7.readReg64 .rbx = lockPtr := by rw [hPres7_rbx]; exact hrb6_rbx
  have hrb7_r13 : rb7.readReg64 .r13 = rb0.readReg64 .r13 := by rw [hPres7_r13]; exact hrb6_r13
  have hrb7_df : rb7.rflags.df = false := hPres7.df_eq.trans hrb6_df
  -- Stage B: unlock (`+0xba..+0xfd`)
  have hpc13 : base + 0xb5#64 + BitVec.ofNat 64 (0xe8#8 :: X86.Obj.leBytes32 dispCall).length =
      base + 0xba#64 := by
    have hlen : (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 := by simp [X86.Obj.leBytes32]
    rw [hlen]; exact bv64_add_ofNat base 0xb5#64 5 0xba#64
  rw [hpc13]
  have hUnl := X86.Reaches.frame (ctx ∗ X86.stackBytes sp (cap - 40) ∗ Saved ∗ Q)
    (stderrRef_unlock (tid := tid) hCode hNoExt hrb7_rax hrb7_rsp hrb7_rbx hrb7_r13 hrb7_df)
  refine bind_at (reaches_conseq (by dsimp only [Locked]; sep_perm)
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hUnl) ?_
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb14 => ?_
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb14.readReg64 .rax = 0#64 ∧ rb14.readReg64 .r13 = rb0.readReg64 .r13 ∧
     rb14.readReg64 .rsp = sp ∧ rb14.rflags.df = false⌝ ∗
    (ctx ∗ X86.regsOwn rb14 ∗ Saved ∗ X86.stackBytes sp (cap - 40)) ∗
    (StderrLockUnlocked lockPtr ∗ Q)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrb14_rax, hrb14_r13, hrb14_rsp, hrb14_df⟩ => ?_
  -- Stage C: epilogue (`+0xfd..+0x106`)
  have hEpi := X86.Reaches.frame (StderrLockUnlocked lockPtr ∗ Q)
    (stderrRef_epilogue (runCfg := runCfg) (pl := pl) (ctx := ctx) (rb0 := rb0) (rb14 := rb14)
      (retAddr := retAddr) (cap := cap) hCode hNoExt (by omega) hCap264
      hrb14_rax hrb14_r13 hrb14_rsp hrb14_df hDf0)
  refine reaches_conseq (by dsimp only [Saved]; sep_perm) (fun pc' => by
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜pc' = retAddr⌝ ∗
        ((∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝) ∗
        (StderrLockUnlocked lockPtr ∗ Q))) (X86.sepConj_mono_right _ ?_)
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    sep_perm) hEpi

/-- Stage 1 of `stderrRefWriteAll`: prologue + dereference `selfRef -> selfPtr -> lockPtr`
    (`+0x00..+0x17`). Shared by both `stderrRefWriteAll_fnSpecAt` and
    `stderrRefWriteAll_tidInit_fnSpecAt`. -/
private theorem stderrRef_prologue_regs {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 : X86Regs} {selfRef selfPtr lockPtr bufPtr bufLen : BitVec 64}
    {qRef qSelf : Dfrac}
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDf0 : rb0.rflags.df = false)
    (hRdi : rb0.readReg64 .rdi = selfRef) (hRsi : rb0.readReg64 .rsi = bufPtr)
    (hRdx : rb0.readReg64 .rdx = bufLen) :
    let base := pl.atomAddr stderrRefWriteAllAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let sp := rsp0 - 40#64
    X86.Reaches runCfg base
      (ctx ∗ X86.regsOwn rb0 ∗
        X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
        X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
        X86.ptsToUninit (rsp0 - 8#64) 8 ∗
        X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr)
      (fun pc' =>
        ⌜pc' = base + 0x17#64⌝ ∗
        (∃ₛ rb10 : X86Regs,
          ⌜rb10.readReg64 .rsp = sp ∧ rb10.rflags.df = false ∧
           rb10.readReg64 .rbx = lockPtr ∧ rb10.readReg64 .r13 = rb0.readReg64 .r13 ∧
           rb10.readReg64 .r14 = bufLen ∧ rb10.readReg64 .r15 = bufPtr⌝ ∗
          X86.regsOwn rb10) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr) := by
  intro base rsp0 sp
  have hchunk : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0) stderrRefBytes_00 :=
    X86.Entails.trans hCode stderrRef_chunk_00
  have hsub : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ stderrRefBytes_00.length →
      (stderrRefBytes_00.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk (bv64_add_ofNat base 0#64 relOff off hOff) hBnd (by decide) hEq
  have hcode0 : ctx ⊢ X86.codeAt base [0x55#8] := by
    simpa only [BitVec.add_zero] using hsub 0 [0x55#8] 0#64 rfl (by decide) rfl
  -- +0x00 (1B): push rbp
  have hs0 := X86.step_push_reg64 (cfg := runCfg) (pc := base)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs0
  refine step_in_ctx hcode0 hs0 ?_
  let rb1 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  -- +0x01 (3B): mov rbp, rsp
  dsimp only [List.length]
  have hs1 := step_mov64_reg (cfg := runCfg) (pc := base + 1#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb1.readReg64 .rsp = rsp0 - 8#64 by simp only [rb1, readReg64_writeReg64_cond]] at hs1
  refine step_in_ctx (hsub 1 [0x48#8, 0x89#8, 0xe5#8] 1#64 rfl (by decide) rfl) hs1 ?_
  let rb2 := rb1.writeReg64 .rbp (rsp0 - 8#64)
  -- +0x04 (2B): push r15
  dsimp only [List.length]; rw [bv64_add_ofNat base 1#64 3 4#64]
  have hs2 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 4#64)
    (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb2) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs2
  rw [show rb2.readReg64 .rsp - 8#64 = rsp0 - 16#64 by
        simp only [rb2, rb1, readReg64_writeReg64_cond]; exact bv64_sub_sub rsp0 8#64 8#64 16#64,
      show rb2.readReg64 .r15 = rb0.readReg64 .r15 by
        simp only [rb2, rb1, readReg64_writeReg64_cond]] at hs2
  refine step_in_ctx (hsub 4 [0x41#8, 0x57#8] 4#64 rfl (by decide) rfl) hs2 ?_
  let rb3 := rb2.writeReg64 .rsp (rsp0 - 16#64)
  -- +0x06 (2B): push r14
  dsimp only [List.length]; rw [bv64_add_ofNat base 4#64 2 6#64]
  have hs3 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 6#64)
    (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb3) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs3
  rw [show rb3.readReg64 .rsp - 8#64 = rsp0 - 24#64 by
        simp only [rb3, readReg64_writeReg64_cond]; exact bv64_sub_sub rsp0 16#64 8#64 24#64,
      show rb3.readReg64 .r14 = rb0.readReg64 .r14 by
        simp only [rb3, rb2, rb1, readReg64_writeReg64_cond]] at hs3
  refine step_in_ctx (hsub 6 [0x41#8, 0x56#8] 6#64 rfl (by decide) rfl) hs3 ?_
  let rb4 := rb3.writeReg64 .rsp (rsp0 - 24#64)
  -- +0x08 (2B): push r12
  dsimp only [List.length]; rw [bv64_add_ofNat base 6#64 2 8#64]
  have hs4 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 8#64)
    (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb4) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs4
  rw [show rb4.readReg64 .rsp - 8#64 = rsp0 - 32#64 by
        simp only [rb4, readReg64_writeReg64_cond]; exact bv64_sub_sub rsp0 24#64 8#64 32#64,
      show rb4.readReg64 .r12 = rb0.readReg64 .r12 by
        simp only [rb4, rb3, rb2, rb1, readReg64_writeReg64_cond]] at hs4
  refine step_in_ctx (hsub 8 [0x41#8, 0x54#8] 8#64 rfl (by decide) rfl) hs4 ?_
  let rb5 := rb4.writeReg64 .rsp (rsp0 - 32#64)
  -- +0x0a (1B): push rbx
  dsimp only [List.length]; rw [bv64_add_ofNat base 8#64 2 0xa#64]
  have hs5 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64)
    (bs := [0x53#8]) (src := .rbx) (rb := rb5) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs5
  rw [show rb5.readReg64 .rsp - 8#64 = rsp0 - 40#64 by
        simp only [rb5, readReg64_writeReg64_cond]; exact bv64_sub_sub rsp0 32#64 8#64 40#64,
      show rb5.readReg64 .rbx = rb0.readReg64 .rbx by
        simp only [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_cond]] at hs5
  refine step_in_ctx (hsub 0xa [0x53#8] 0xa#64 rfl (by decide) rfl) hs5 ?_
  let rb6 := rb5.writeReg64 .rsp (rsp0 - 40#64)
  -- +0x0b (3B): mov r14, rdx
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xa#64 1 0xb#64]
  have hs6 := step_mov64_reg (cfg := runCfg) (pc := base + 0xb#64)
    (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (rb := rb6)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb6.readReg64 .rdx = bufLen by
    simp only [rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_cond, hRdx]] at hs6
  refine step_in_ctx (hsub 0xb [0x49#8, 0x89#8, 0xd6#8] 0xb#64 rfl (by decide) rfl) hs6 ?_
  let rb7 := rb6.writeReg64 .r14 bufLen
  -- +0x0e (3B): mov r15, rsi
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xb#64 3 0xe#64]
  have hs7 := step_mov64_reg (cfg := runCfg) (pc := base + 0xe#64)
    (bs := [0x49#8, 0x89#8, 0xf7#8]) (dst := .r15) (src := .rsi) (rb := rb7)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb7.readReg64 .rsi = bufPtr by
    simp only [rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_cond, hRsi]] at hs7
  refine step_in_ctx (hsub 0xe [0x49#8, 0x89#8, 0xf7#8] 0xe#64 rfl (by decide) rfl) hs7 ?_
  let rb8 := rb7.writeReg64 .r15 bufPtr
  -- +0x11 (3B): mov rax, [rdi] (`selfRef ↦ selfPtr`)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0xe#64 3 0x11#64]
  have hs8 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x11#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x07#8]) (base := .rdi) (dst := .rax)
    (rb := rb8) (q := qRef) (v := selfPtr) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs8
  rw [show rb8.readReg64 .rdi + 0#64 = selfRef by
    simp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_cond, hRdi, BitVec.add_zero]] at hs8
  refine step_in_ctx (hsub 0x11 [0x48#8, 0x8b#8, 0x07#8] 0x11#64 rfl (by decide) rfl) hs8 ?_
  let rb9 := rb8.writeReg64 .rax selfPtr
  -- +0x14 (3B): mov rbx, [rax] (`selfPtr ↦ lockPtr`)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x11#64 3 0x14#64]
  have hs9 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x14#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x18#8]) (base := .rax) (dst := .rbx)
    (rb := rb9) (q := qSelf) (v := lockPtr) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs9
  rw [show rb9.readReg64 .rax + 0#64 = selfPtr by
    simp only [rb9, readReg64_writeReg64_cond, BitVec.add_zero]] at hs9
  refine step_in_ctx (hsub 0x14 [0x48#8, 0x8b#8, 0x18#8] 0x14#64 rfl (by decide) rfl) hs9 ?_
  let rb10 := rb9.writeReg64 .rbx lockPtr
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x14#64 3 0x17#64]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg _ _)
  refine X86.Entails.trans (X86.sepConj_elim_right ctx _) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.regsOwn rb10 ∗
    (X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr)) ?_
  refine X86.sepConj_mono_left _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rb10))
  refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rb10, rb9, rb8, rb7, rb6, readReg64_writeReg64_cond, sp]
  · simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, rflags_writeReg64, hDf0]
  · simp only [rb10, readReg64_writeReg64_cond]
  · simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_cond]
  · simp only [rb10, rb9, rb8, rb7, readReg64_writeReg64_cond]
  · simp only [rb10, rb9, rb8, readReg64_writeReg64_cond]

/-- Stage 2 of `stderrRefWriteAll`: Local-Exec TLSGD + load `tid` + branch `tid = 0`
    (`+0x17..+0x2d`), generic over `qTid : Dfrac`. Shared by both `stderrRefWriteAll_fnSpecAt`
    and `stderrRefWriteAll_tidInit_fnSpecAt`. -/
private theorem stderrRef_tlsgd_load_tid {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {linkedBytes : List (BitVec 8)} {rb10 : X86Regs}
    {sp lockPtr bufPtr bufLen r13v tp tid : BitVec 64} {qTid : Dfrac}
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hreal : codeAtomRealizesSlice stderrRefWriteAllAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rb10.readReg64 .rsp = sp) (hDf : rb10.rflags.df = false)
    (hRbx : rb10.readReg64 .rbx = lockPtr) (hR13 : rb10.readReg64 .r13 = r13v)
    (hR14 : rb10.readReg64 .r14 = bufLen) (hR15 : rb10.readReg64 .r15 = bufPtr) :
    let base := pl.atomAddr stderrRefWriteAllAtom.id
    let tidAddr := tp + pl.codeTargetBase (.sym threadIdSym false)
    X86.Reaches runCfg (base + 0x17#64)
      (ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes (some tp) ∗
        X86.regsOwn rb10 ∗ X86.ptsToU64 tp .discarded tp ∗
        X86.ptsToU64 tidAddr qTid tid)
      (fun pc' =>
        ⌜pc' = if tid = 0#64 then base + 0x4a#64 else base + 0x2f#64⌝ ∗
        (∃ₛ rb14 : X86Regs,
          ⌜rb14.readReg64 .rax = tidAddr ∧ rb14.readReg64 .rbx = lockPtr ∧
           rb14.readReg64 .r12 = tid ∧ rb14.readReg64 .r13 = r13v ∧
           rb14.readReg64 .r14 = bufLen ∧ rb14.readReg64 .r15 = bufPtr ∧
           rb14.readReg64 .rsp = sp ∧ rb14.rflags.df = false⌝ ∗
          X86.regsOwn rb14) ∗
        tlsRes (some tp) ∗ X86.ptsToU64 tp .discarded tp ∗
        X86.ptsToU64 tidAddr qTid tid) := by
  intro base tidAddr
  have hchunk27 : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0x27) stderrRefBytes_27 :=
    X86.Entails.trans hCode stderrRef_chunk_27
  have hsub27 : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0x27#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ stderrRefBytes_27.length →
      (stderrRefBytes_27.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk27 (bv64_add_ofNat base 0x27#64 relOff off hOff) hBnd (by decide) hEq
  -- +0x17..+0x26 (16B): Local-Exec TLSGD
  let rTls1 : RelocSite :=
    { offset := 27, kind := .tlsgd, target := .sym threadIdSym false, addend := -4 }
  let rTls2 : RelocSite :=
    { offset := 35, kind := .plt32, target := .sym "__tls_get_addr" false, addend := -4 }
  have hsortTlsEq : sortRelocsByOffset stderrRefWriteAllAtom.relocs =
      rTls1 :: rTls2 :: (sortRelocsByOffset stderrRefWriteAllAtom.relocs).drop 2 := by
    decide +kernel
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
    have h20 : base + 0x17#64 + BitVec.ofNat 64 9 = base + 0x20#64 := bv64_add_ofNat base 0x17#64 9 0x20#64
    simpa [h20] using X86.Entails.rfl
  have hcode17 : X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + 0x17#64) [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
    X86.Entails.trans hTlsCode16 (X86.Entails.trans hTlsSplit (X86.sepConj_elim_left _ _))
  have hcode20 : X86.codeAt base linkedBytes ⊢
      X86.codeAt (base + 0x20#64) ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff) :=
    X86.Entails.trans hTlsCode16 (X86.Entails.trans hTlsSplit (X86.sepConj_elim_right _ _))
  -- +0x17 (9B): mov rax, %fs:0x0
  have hs10 := step_mov_fs0_rax (cfg := runCfg) (pc := base + 0x17#64) (fsVal := tp) (tpVal := tp)
    (rb := rb10) (dqFs := .discarded) (q := .discarded) (hNoExt _)
  dsimp only at hs10
  refine X86.Reaches.mono_pre (P' := X86.codeAt base linkedBytes ∗ _) (by sep_perm) ?_
  refine step_in_ctx (ctx := X86.codeAt base linkedBytes) hcode17 hs10 ?_
    (by simp only [tlsRes_some]; sep_perm)
  let rb11 := rb10.writeReg64 .rax tp
  -- +0x20 (7B): lea rax, [rax + tpoff]
  rw [bv64_add_ofNat base 0x17#64 9 0x20#64]
  have hs11 := step_lea64_baseDisp (cfg := runCfg) (pc := base + 0x20#64)
    (disp := tpoff.signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff)
    (base := .rax) (dst := .rax) (rb := rb11)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by
      have hlen : ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff).length = 7 := by
        simp [X86.Obj.leBytes32]
      rw [hlen]; exact decode_lea_rax_disp32 tpoff)
  rw [show rb11.readReg64 .rax = tp by simp only [rb11, readReg64_writeReg64_cond], hTpOffEq] at hs11
  refine step_in_ctx (ctx := X86.codeAt base linkedBytes) hcode20 hs11 ?_
  let rb12 := rb11.writeReg64 .rax tidAddr
  refine X86.Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  -- +0x27 (3B): mov r12, [rax] (`tidAddr ↦ tid`)
  have hpc12 : base + 0x20#64 + BitVec.ofNat 64 ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff).length =
      base + 0x27#64 := by
    have hlen : ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff).length = 7 := by
      simp [X86.Obj.leBytes32]
    rw [hlen]; exact bv64_add_ofNat base 0x20#64 7 0x27#64
  rw [hpc12]
  have hs12 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x27#64) (disp := 0#64)
    (bs := [0x4c#8, 0x8b#8, 0x20#8]) (base := .rax) (dst := .r12)
    (rb := rb12) (q := qTid) (v := tid) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs12
  rw [show rb12.readReg64 .rax + 0#64 = tidAddr by
    simp only [rb12, readReg64_writeReg64_cond, BitVec.add_zero]] at hs12
  refine step_in_ctx (hsub27 0 [0x4c#8, 0x8b#8, 0x20#8] 0x27#64 rfl (by decide) rfl) hs12 ?_
  let rb13 := rb12.writeReg64 .r12 tid
  -- +0x2a (3B): test r12, r12
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x27#64 3 0x2a#64]
  have hs13 := step_test64_self (cfg := runCfg) (pc := base + 0x2a#64)
    (bs := [0x4d#8, 0x85#8, 0xe4#8]) (r := .r12) (rb := rb13) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub27 3 [0x4d#8, 0x85#8, 0xe4#8] 0x2a#64 rfl (by decide) rfl) hs13 ?_
  refine reaches_agree_elim fun rb14 hAg14 => ?_
  have hrb14_rax : rb14.readReg64 .rax = tidAddr := by
    rw [agreeExcept_af_gpr hAg14 .rax, readReg64_setRFlags]
    simp only [rb13, rb12, readReg64_writeReg64_cond]
  have hrb14_rbx : rb14.readReg64 .rbx = lockPtr := by
    rw [agreeExcept_af_gpr hAg14 .rbx, readReg64_setRFlags]
    simp only [rb13, rb12, rb11, readReg64_writeReg64_cond, hRbx]
  have hrb14_r12 : rb14.readReg64 .r12 = tid := by
    rw [agreeExcept_af_gpr hAg14 .r12, readReg64_setRFlags]; simp only [rb13, readReg64_writeReg64_cond]
  have hrb14_r13 : rb14.readReg64 .r13 = r13v := by
    rw [agreeExcept_af_gpr hAg14 .r13, readReg64_setRFlags]
    simp only [rb13, rb12, rb11, readReg64_writeReg64_cond, hR13]
  have hrb14_r14 : rb14.readReg64 .r14 = bufLen := by
    rw [agreeExcept_af_gpr hAg14 .r14, readReg64_setRFlags]
    simp only [rb13, rb12, rb11, readReg64_writeReg64_cond, hR14]
  have hrb14_r15 : rb14.readReg64 .r15 = bufPtr := by
    rw [agreeExcept_af_gpr hAg14 .r15, readReg64_setRFlags]
    simp only [rb13, rb12, rb11, readReg64_writeReg64_cond, hR15]
  have hrb14_rsp : rb14.readReg64 .rsp = sp := by
    rw [agreeExcept_af_gpr hAg14 .rsp, readReg64_setRFlags]
    simp only [rb13, rb12, rb11, readReg64_writeReg64_cond, hRsp]
  have hrb14_df : rb14.rflags.df = false := by
    rw [agreeExcept_af_df hAg14, rflags_setRFlags, computeLogicFlags_df]
    simp only [rb13, rb12, rb11, rflags_writeReg64, hDf]
  have hrb14_zf : rb14.rflags.zf = (tid == 0#64) := by
    rw [agreeExcept_af_zf hAg14, rflags_setRFlags]
    simp only [rb13, readReg64_writeReg64_cond, computeLogicFlags_q64_zf]
  -- +0x2d (2B): je +0x4a
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x2a#64 3 0x2d#64]
  have hs14 := step_jcc_rel (cfg := runCfg) (pc := base + 0x2d#64) (disp := 0x1b#64)
    (bs := [0x74#8, 0x1b#8]) (cc := .e) (rb := rb14) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub27 6 [0x74#8, 0x1b#8] 0x2d#64 rfl (by decide) rfl) hs14 ?_
  dsimp only [List.length]
  have hpc : (if X86.evalCond .e rb14.rflags then base + 0x2d#64 + BitVec.ofNat 64 2 + 0x1b#64
      else base + 0x2d#64 + BitVec.ofNat 64 2) =
      if tid = 0#64 then base + 0x4a#64 else base + 0x2f#64 := by
    by_cases ht : tid = 0#64
    · simp only [X86.evalCond, hrb14_zf, ht, beq_self_eq_true, ↓reduceIte]
      exact bv64_add_ofNat_disp base 0x2d#64 0x1b#64 0x4a#64 2
    · simp only [X86.evalCond, hrb14_zf, beq_iff_eq, ht, ↓reduceIte]
      exact bv64_add_ofNat base 0x2d#64 2 0x2f#64
  rw [hpc]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg _ _)
  simp only [tlsRes_some]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (ctx ∗ X86.codeAt base linkedBytes) ∗
    (X86.regsOwn rb14 ∗ X86.fsBaseOwnAt .discarded tp ∗ X86.ptsToU64 tp .discarded tp ∗
      X86.ptsToU64 tidAddr qTid tid)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.sepConj_mono_left _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rb14))
  exact X86.pure_sepConj_intro_left
    ⟨hrb14_rax, hrb14_rbx, hrb14_r12, hrb14_r13, hrb14_r14, hrb14_r15, hrb14_rsp, hrb14_df⟩
    X86.Entails.rfl

/-- Stage 3a (slow path, `tid = 0`): lazy `ThreadId::new::COUNTER` CAS + store `tidAddr` +
    owner check (`+0x4a..+0x84`). -/
private theorem stderrRef_tid_slowpath {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb14 : X86Regs} {sp lockPtr bufPtr bufLen r13v tidAddr tid counter : BitVec 64}
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCntNe : counter ≠ 0xffffffffffffffff#64)
    (hRax : rb14.readReg64 .rax = tidAddr) (hRbx : rb14.readReg64 .rbx = lockPtr)
    (hR13 : rb14.readReg64 .r13 = r13v) (hR14 : rb14.readReg64 .r14 = bufLen)
    (hR15 : rb14.readReg64 .r15 = bufPtr) (hRsp : rb14.readReg64 .rsp = sp)
    (hDf : rb14.rflags.df = false) :
    let base := pl.atomAddr stderrRefWriteAllAtom.id
    let counterAddr := pl.atomAddr threadIdCounterAtomId
    let newTid := counter + 1#64
    X86.Reaches runCfg (base + 0x4a#64)
      (ctx ∗ X86.regsOwn rb14 ∗
        X86.ptsToU64 tidAddr .full tid ∗
        X86.ptsToU64 counterAddr .full counter ∗
        X86.ptsToU64 lockPtr .full 0#64)
      (fun pc' =>
        ⌜pc' = base + 0x84#64⌝ ∗
        (∃ₛ rb21 : X86Regs,
          ⌜rb21.readReg64 .rsp = sp ∧ rb21.rflags.df = false ∧
           rb21.readReg64 .rbx = lockPtr ∧ rb21.readReg64 .r12 = newTid ∧
           rb21.readReg64 .r13 = r13v ∧ rb21.readReg64 .r14 = bufLen ∧
           rb21.readReg64 .r15 = bufPtr⌝ ∗
          X86.regsOwn rb21) ∗
        X86.ptsToU64 tidAddr .full newTid ∗
        X86.ptsToU64 counterAddr .full newTid ∗
        X86.ptsToU64 lockPtr .full 0#64) := by
  intro base counterAddr newTid
  have hNewTidNe : newTid ≠ 0#64 := fun h => hCntNe (by dsimp only [newTid] at h; bv_addr [h])
  have hchunk4a : ctx ⊢ X86.codeAt (base + 0x4a#64) [0x48#8, 0x89#8, 0xc1#8] :=
    X86.Entails.trans hCode stderrRef_chunk_4a
  have hchunk54 : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0x54) stderrRefBytes_54 :=
    X86.Entails.trans hCode stderrRef_chunk_54
  have hchunk77 : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0x77) stderrRefBytes_77 :=
    X86.Entails.trans hCode stderrRef_chunk_77
  have hsub54 : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0x54#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ stderrRefBytes_54.length →
      (stderrRefBytes_54.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk54 (bv64_add_ofNat base 0x54#64 relOff off hOff) hBnd (by decide) hEq
  have hsub77 : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0x77#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ stderrRefBytes_77.length →
      (stderrRefBytes_77.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk77 (bv64_add_ofNat base 0x77#64 relOff off hOff) hBnd (by decide) hEq
  -- +0x4a (3B): mov rcx, rax
  have hs15 := step_mov64_reg (cfg := runCfg) (pc := base + 0x4a#64)
    (bs := [0x48#8, 0x89#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rb14)
    (hNoExt _) (by decide) (by decide) rfl
  rw [hRax] at hs15
  refine step_in_ctx hchunk4a hs15 ?_
  let rb15 := rb14.writeReg64 .rcx tidAddr
  -- +0x4d (7B): mov rax, COUNTER(%rip) (reloc at 0x50 = 80)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x4a#64 3 0x4d#64]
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
      X86.codeAt (base + 0x4d#64) ([0x48#8, 0x8b#8, 0x05#8] ++ X86.Obj.leBytes32 dispCnt1) ∗
      ctx ∗ X86.regsOwn rb15 ∗ X86.ptsToU64 tidAddr .full tid ∗
      X86.ptsToU64 counterAddr .full counter ∗ X86.ptsToU64 lockPtr .full 0#64)
    (by
      dsimp only [List.length] at hCntRel1
      have hTgtEq : pl.codeTargetBase rCnt1.target = counterAddr := by
        simp only [rCnt1, counterAddr, LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget,
          LinkPlacement.targetBase, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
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
    (X86.Reaches.frame (ctx ∗ X86.ptsToU64 tidAddr .full tid ∗ X86.ptsToU64 lockPtr .full 0#64) hs16)) ?_
  refine X86.Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  let rb16 := rb15.writeReg64 .rax counter
  -- +0x54 (12B): nop
  rw [bv64_add_ofNat base 0x4d#64 7 0x54#64]
  have hs17 := step_nop (cfg := runCfg) (pc := base + 0x54#64)
    (bs := [0x66#8, 0x66#8, 0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (rb := rb16) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub54 0
      [0x66#8, 0x66#8, 0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
      0x54#64 rfl (by decide) rfl) hs17 ?_
  -- +0x60 (4B): cmp rax, -1 (counter ≠ -1 -> zf = false)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x54#64 12 0x60#64]
  have hs18 := step_cmp64_imm (cfg := runCfg) (pc := base + 0x60#64)
    (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8])
    (lhs := .rax) (rb := rb16) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub54 12 [0x48#8, 0x83#8, 0xf8#8, 0xff#8] 0x60#64 rfl (by decide) rfl) hs18 ?_
  let rb17 := rb16.setRFlags
    (X86.computeSub .Q64 (rb16.readReg64 .rax) 0xffffffffffffffff#64 false rb16.rflags.df).2
  -- +0x64 (6B): je +0x106 (not taken: counter ≠ -1)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x60#64 4 0x64#64]
  have hs19 := step_jcc_rel (cfg := runCfg) (pc := base + 0x64#64) (disp := 0x9c#64)
    (bs := [0x0f#8, 0x84#8, 0x9c#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb17)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub54 16 [0x0f#8, 0x84#8, 0x9c#8, 0x00#8, 0x00#8, 0x00#8] 0x64#64 rfl (by decide) rfl) hs19 ?_
  dsimp only [List.length]
  have hpc20 : (if X86.evalCond .e rb17.rflags then base + 0x64#64 + BitVec.ofNat 64 6 + 0x9c#64
      else base + 0x64#64 + BitVec.ofNat 64 6) = base + 0x6a#64 := by
    have hzf : rb17.rflags.zf = false := by
      simp only [rb17, rb16, rflags_setRFlags, readReg64_writeReg64_cond, computeSub_q64_zf,
        beq_eq_false_iff_ne.mpr hCntNe]
    simp only [X86.evalCond, hzf, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0x64#64 6 0x6a#64
  rw [hpc20]
  -- +0x6a (4B): lea r12, [rax + 1] (`r12 = newTid`)
  have hs20 := step_lea64_baseDisp (cfg := runCfg) (pc := base + 0x6a#64) (disp := 1#64)
    (bs := [0x4c#8, 0x8d#8, 0x60#8, 0x01#8]) (base := .rax) (dst := .r12) (rb := rb17)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb17.readReg64 .rax = counter by
    simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_cond]] at hs20
  refine step_in_ctx (hsub54 22 [0x4c#8, 0x8d#8, 0x60#8, 0x01#8] 0x6a#64 rfl (by decide) rfl) hs20 ?_
  let rb18 := rb17.writeReg64 .r12 newTid
  -- +0x6e (9B): lock cmpxchg COUNTER(%rip), r12 (reloc at 0x73 = 115)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x6a#64 4 0x6e#64]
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
      X86.codeAt (base + 0x6e#64) ([0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8] ++ X86.Obj.leBytes32 dispCnt2) ∗
      ctx ∗ X86.regsOwn rb18 ∗ X86.ptsToU64 tidAddr .full tid ∗
      X86.ptsToU64 counterAddr .full counter ∗ X86.ptsToU64 lockPtr .full 0#64)
    (by
      dsimp only [List.length] at hCntRel2
      have hTgtEq : pl.codeTargetBase rCnt2.target = counterAddr := by
        simp only [rCnt2, counterAddr, LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget,
          LinkPlacement.targetBase, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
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
    (by simp only [rb18, rb17, rb16, readReg64_writeReg64_cond, readReg64_setRFlags])
  dsimp only at hs21
  have hlen21 : ([0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8] ++ X86.Obj.leBytes32 dispCnt2).length = 9 := by
    simp [X86.Obj.leBytes32]
  rw [hlen21, show BitVec.ofNat 64 9 = 9#64 from rfl, hCntEq2,
      show rb18.readReg64 .r12 = newTid by simp only [rb18, readReg64_writeReg64_cond]] at hs21
  refine bind_at (reaches_conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (ctx ∗ X86.ptsToU64 tidAddr .full tid ∗ X86.ptsToU64 lockPtr .full 0#64) hs21)) ?_
  refine X86.Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  let rb19 := rb18.setRFlags (X86.computeSub .Q64 counter counter false rb18.rflags.df).2
  -- +0x77 (2B): jne +0x60 (not taken: zf = true)
  rw [bv64_add_ofNat base 0x6e#64 9 0x77#64]
  have hs22 := step_jcc_rel (cfg := runCfg) (pc := base + 0x77#64) (disp := -0x19#64)
    (bs := [0x75#8, 0xe7#8]) (cc := .ne) (rb := rb19) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub77 0 [0x75#8, 0xe7#8] 0x77#64 rfl (by decide) rfl) hs22 ?_
  dsimp only [List.length]
  have hpc23 : (if X86.evalCond .ne rb19.rflags then base + 0x77#64 + BitVec.ofNat 64 2 + -0x19#64
      else base + 0x77#64 + BitVec.ofNat 64 2) = base + 0x79#64 := by
    have hzf : rb19.rflags.zf = true := by simp only [rb19, rflags_setRFlags, computeSub_q64_zf]; simp
    simp only [X86.evalCond, hzf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0x77#64 2 0x79#64
  rw [hpc23]
  -- +0x79 (3B): mov [rcx], r12 (`tidAddr := newTid`)
  have hs23 := step_store64_reg_ptsTo (cfg := runCfg) (pc := base + 0x79#64) (disp := 0#64)
    (bs := [0x4c#8, 0x89#8, 0x21#8]) (base := .rcx) (src := .r12)
    (rb := rb19) (vOld := tid) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs23
  rw [show rb19.readReg64 .rcx + 0#64 = tidAddr by
        simp only [rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, BitVec.add_zero],
      show rb19.readReg64 .r12 = newTid by
        simp only [rb19, rb18, readReg64_setRFlags, readReg64_writeReg64_cond]] at hs23
  refine step_in_ctx (hsub77 2 [0x4c#8, 0x89#8, 0x21#8] 0x79#64 rfl (by decide) rfl) hs23 ?_
  -- +0x7c (3B): mov rax, [rbx] (`rax := 0`)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x79#64 3 0x7c#64]
  have hs24 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x7c#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x03#8]) (base := .rbx) (dst := .rax)
    (rb := rb19) (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs24
  rw [show rb19.readReg64 .rbx + 0#64 = lockPtr by
    simp only [rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond,
      hRbx, BitVec.add_zero]] at hs24
  refine step_in_ctx (hsub77 5 [0x48#8, 0x8b#8, 0x03#8] 0x7c#64 rfl (by decide) rfl) hs24 ?_
  let rb20 := rb19.writeReg64 .rax 0#64
  -- +0x7f (3B): cmp r12, rax (`newTid ≠ 0 -> zf = false`)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x7c#64 3 0x7f#64]
  have hs25 := step_cmp64_reg (cfg := runCfg) (pc := base + 0x7f#64)
    (bs := [0x49#8, 0x39#8, 0xc4#8]) (lhs := .r12) (rhs := .rax) (rb := rb20)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub77 8 [0x49#8, 0x39#8, 0xc4#8] 0x7f#64 rfl (by decide) rfl) hs25 ?_
  let rb21 := rb20.setRFlags
    (X86.computeSub .Q64 (rb20.readReg64 .r12) (rb20.readReg64 .rax) false rb20.rflags.df).2
  -- +0x82 (2B): je +0x37 (not taken -> falls through to +0x84!)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x7f#64 3 0x82#64]
  have hs26 := step_jcc_rel (cfg := runCfg) (pc := base + 0x82#64) (disp := -0x4d#64)
    (bs := [0x74#8, 0xb3#8]) (cc := .e) (rb := rb21) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub77 11 [0x74#8, 0xb3#8] 0x82#64 rfl (by decide) rfl) hs26 ?_
  dsimp only [List.length]
  have hpcJoin : (if X86.evalCond .e rb21.rflags then base + 0x82#64 + BitVec.ofNat 64 2 + -0x4d#64
      else base + 0x82#64 + BitVec.ofNat 64 2) = base + 0x84#64 := by
    have hzf : rb21.rflags.zf = false := by
      simp only [rb21, rb20, rb19, rb18, rflags_setRFlags, readReg64_writeReg64_cond,
        readReg64_setRFlags, computeSub_q64_zf, beq_eq_false_iff_ne.mpr hNewTidNe]
    simp only [X86.evalCond, hzf, Bool.false_eq_true, ↓reduceIte]
    exact bv64_add_ofNat base 0x82#64 2 0x84#64
  rw [hpcJoin]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg _ _)
  refine X86.Entails.trans (X86.sepConj_elim_right ctx _) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.regsOwn rb21 ∗
    (X86.ptsToU64 tidAddr .full newTid ∗ X86.ptsToU64 counterAddr .full newTid ∗
      X86.ptsToU64 lockPtr .full 0#64)) ?_
  refine X86.sepConj_mono_left _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rb21))
  refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hRsp]
  · simp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15, rflags_setRFlags, rflags_writeReg64,
      computeSub_q64_df, hDf]
  · simp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hRbx]
  · simp only [rb21, rb20, rb19, rb18, readReg64_setRFlags, readReg64_writeReg64_cond]
  · simp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hR13]
  · simp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hR14]
  · simp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hR15]

/-- Stage 3b (fast path, `tid ≠ 0`): load lock owner `0`, compare `tid ≠ 0`, jump to `+0x84`
    (`+0x2f..+0x35`). Shared by both `stderrRefWriteAll_fnSpecAt` and
    `stderrRefWriteAll_tidInit_fnSpecAt`. -/
private theorem stderrRef_tid_fastpath {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb14 : X86Regs} {sp lockPtr bufPtr bufLen r13v tid : BitVec 64}
    (hCode : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hTidNe : tid ≠ 0#64)
    (hRbx : rb14.readReg64 .rbx = lockPtr) (hR12 : rb14.readReg64 .r12 = tid)
    (hR13 : rb14.readReg64 .r13 = r13v) (hR14 : rb14.readReg64 .r14 = bufLen)
    (hR15 : rb14.readReg64 .r15 = bufPtr) (hRsp : rb14.readReg64 .rsp = sp)
    (hDf : rb14.rflags.df = false) :
    let base := pl.atomAddr stderrRefWriteAllAtom.id
    X86.Reaches runCfg (base + 0x2f#64)
      (ctx ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 lockPtr .full 0#64)
      (fun pc' =>
        ⌜pc' = base + 0x84#64⌝ ∗
        (∃ₛ rb16 : X86Regs,
          ⌜rb16.readReg64 .rsp = sp ∧ rb16.rflags.df = false ∧
           rb16.readReg64 .rbx = lockPtr ∧ rb16.readReg64 .r12 = tid ∧
           rb16.readReg64 .r13 = r13v ∧ rb16.readReg64 .r14 = bufLen ∧
           rb16.readReg64 .r15 = bufPtr⌝ ∗
          X86.regsOwn rb16) ∗
        X86.ptsToU64 lockPtr .full 0#64) := by
  intro base
  have hchunk : ctx ⊢ X86.codeAt (base + BitVec.ofNat 64 0x27) stderrRefBytes_27 :=
    X86.Entails.trans hCode stderrRef_chunk_27
  have hsub : ∀ (relOff : Nat) (sub : List (BitVec 8)) (off : BitVec 64),
      0x27#64 + BitVec.ofNat 64 relOff = off →
      relOff + sub.length ≤ stderrRefBytes_27.length →
      (stderrRefBytes_27.drop relOff).take sub.length = sub →
      ctx ⊢ X86.codeAt (base + off) sub :=
    fun relOff sub off hOff hBnd hEq =>
      codeAt_chunk_sub hchunk (bv64_add_ofNat base 0x27#64 relOff off hOff) hBnd (by decide) hEq
  -- +0x2f (3B): mov rax, [rbx] (`rax := 0`)
  have hs15 := step_load64_baseDisp (cfg := runCfg) (pc := base + 0x2f#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x03#8]) (base := .rbx) (dst := .rax)
    (rb := rb14) (q := .full) (v := 0#64) (hNoExt _) (by decide) (by decide) rfl
  dsimp only at hs15
  rw [show rb14.readReg64 .rbx + 0#64 = lockPtr by rw [hRbx, BitVec.add_zero]] at hs15
  refine step_in_ctx (hsub 8 [0x48#8, 0x8b#8, 0x03#8] 0x2f#64 rfl (by decide) rfl) hs15 ?_
  let rb15 := rb14.writeReg64 .rax 0#64
  -- +0x32 (3B): cmp r12, rax (`tid ≠ 0 -> zf = false`)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x2f#64 3 0x32#64]
  have hs16 := step_cmp64_reg (cfg := runCfg) (pc := base + 0x32#64)
    (bs := [0x49#8, 0x39#8, 0xc4#8]) (lhs := .r12) (rhs := .rax) (rb := rb15)
    (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 11 [0x49#8, 0x39#8, 0xc4#8] 0x32#64 rfl (by decide) rfl) hs16 ?_
  let rb16 := rb15.setRFlags
    (X86.computeSub .Q64 (rb15.readReg64 .r12) (rb15.readReg64 .rax) false rb15.rflags.df).2
  -- +0x35 (2B): jne +0x84 (taken!)
  dsimp only [List.length]; rw [bv64_add_ofNat base 0x32#64 3 0x35#64]
  have hs17 := step_jcc_rel (cfg := runCfg) (pc := base + 0x35#64) (disp := 0x4d#64)
    (bs := [0x75#8, 0x4d#8]) (cc := .ne) (rb := rb16) (hNoExt _) (by decide) (by decide) rfl
  refine step_in_ctx (hsub 14 [0x75#8, 0x4d#8] 0x35#64 rfl (by decide) rfl) hs17 ?_
  dsimp only [List.length]
  have hpcJoin : (if X86.evalCond .ne rb16.rflags then base + 0x35#64 + BitVec.ofNat 64 2 + 0x4d#64
      else base + 0x35#64 + BitVec.ofNat 64 2) = base + 0x84#64 := by
    have hzf : rb16.rflags.zf = false := by
      simp only [rb16, rb15, rflags_setRFlags, readReg64_writeReg64_cond, hR12,
        computeSub_q64_zf, beq_eq_false_iff_ne.mpr hTidNe]
    simp only [X86.evalCond, hzf, Bool.not_false, ↓reduceIte]
    exact bv64_add_ofNat_disp base 0x35#64 0x4d#64 0x84#64 2
  rw [hpcJoin]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg _ _)
  refine X86.Entails.trans (X86.sepConj_elim_right ctx _) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.regsOwn rb16 ∗ X86.ptsToU64 lockPtr .full 0#64) ?_
  refine X86.sepConj_mono_left _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rb16))
  refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hRsp]
  · simp only [rb16, rb15, rflags_setRFlags, computeSub_q64_df, rflags_writeReg64, hDf]
  · simp only [rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hRbx]
  · simp only [rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hR12]
  · simp only [rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hR13]
  · simp only [rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hR14]
  · simp only [rb16, rb15, readReg64_setRFlags, readReg64_writeReg64_cond, hR15]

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
  have hcapLe : cap ≤ rsp0.toNat := stackCap_le_rsp hCap264 hVa
  have hSpGe8 : 8 ≤ (rsp0 - 40#64).toNat := by
    have hspToNat : (rsp0 - 40#64).toNat = rsp0.toNat - 40 := by rw [BitVec.toNat_sub]; simp; omega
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
  have hSplit40 : X86.stackBytes rsp0 cap ⊢
      X86.stackBytes sp (cap - 40) ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 :=
    X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 40) (by omega))
      (X86.sepConj_mono_right _ (split_40_frame rsp0))
  -- Stage 1: Prologue + pointer loads (`+0x00..+0x17`)
  let F1 := ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
    X86.retSlot rsp0 retAddr ∗ X86.stackBytes sp (cap - 40) ∗
    X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗
    X86.ptsToU64 tidAddr .full tid ∗ X86.ptsToU64 counterAddr .full counter ∗ P
  have hStage1 := X86.Reaches.frame F1
    (stderrRef_prologue_regs (qRef := qRef) (qSelf := qSelf) (selfPtr := selfPtr) (lockPtr := lockPtr)
      hCode hNoExt hDf0 hRdi hRsi hRdx)
  refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hStage1) ?_
  · have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ X86.stackBytes rsp0 cap ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono hdup (X86.sepConj_mono_left _ hSplit40)) ?_
    dsimp only [F1]; sep_perm
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb10 => ?_
  let Saved :=
    X86.retSlot rsp0 retAddr ∗
    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
    X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
    X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
    X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx)
  let SelfPts := X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb10.readReg64 .rsp = sp ∧ rb10.rflags.df = false ∧
     rb10.readReg64 .rbx = lockPtr ∧ rb10.readReg64 .r13 = rb0.readReg64 .r13 ∧
     rb10.readReg64 .r14 = bufLen ∧ rb10.readReg64 .r15 = bufPtr⌝ ∗
    (ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes (some tp) ∗
      X86.regsOwn rb10 ∗ X86.ptsToU64 tp .discarded tp ∗ X86.ptsToU64 tidAddr .full tid) ∗
    (ctx ∗ x86V4Arch.ditInv .erased ∗ Saved ∗ X86.stackBytes sp (cap - 40) ∗ SelfPts ∗
      StderrLockUnlocked lockPtr ∗ X86.ptsToU64 counterAddr .full counter ∗ P))
    (by
      have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
      dsimp only [F1, Saved, SelfPts]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrb10_rsp, hrb10_df, hrb10_rbx, hrb10_r13, hrb10_r14, hrb10_r15⟩ => ?_
  -- Stage 2: TLSGD + load `tid` + branch (`+0x17..+0x2d`)
  let F2 := ctx ∗ x86V4Arch.ditInv .erased ∗ Saved ∗ X86.stackBytes sp (cap - 40) ∗ SelfPts ∗
    StderrLockUnlocked lockPtr ∗ X86.ptsToU64 counterAddr .full counter ∗ P
  have hStage2 := X86.Reaches.frame F2
    (stderrRef_tlsgd_load_tid (tp := tp) (tid := tid) (qTid := .full)
      hCode hreal hNoExt hrb10_rsp hrb10_df hrb10_rbx hrb10_r13 hrb10_r14 hrb10_r15)
  refine bind_at (reaches_conseq X86.Entails.rfl (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hStage2) ?_
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb14 => ?_
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb14.readReg64 .rax = tidAddr ∧ rb14.readReg64 .rbx = lockPtr ∧
     rb14.readReg64 .r12 = tid ∧ rb14.readReg64 .r13 = rb0.readReg64 .r13 ∧
     rb14.readReg64 .r14 = bufLen ∧ rb14.readReg64 .r15 = bufPtr ∧
     rb14.readReg64 .rsp = sp ∧ rb14.rflags.df = false⌝ ∗
    (X86.regsOwn rb14 ∗ tlsRes (some tp) ∗ X86.ptsToU64 tp .discarded tp ∗
      X86.ptsToU64 tidAddr .full tid ∗ F2)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrb14_rax, hrb14_rbx, hrb14_r12, hrb14_r13, hrb14_r14, hrb14_r15, hrb14_rsp, hrb14_df⟩ => ?_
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
          (SelfPts ∗ X86.ptsToU64 tp .discarded tp ∗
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
        (SelfPts ∗ X86.ptsToU64 tp .discarded tp ∗
          X86.ptsToU64 tidAddr .full tid' ∗ X86.ptsToU64 counterAddr .full counter')))
      (X86.sepConj_mono_right _ ?_)
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗ _)
      (X86.sepConj_mono_right _ ?_)
    dsimp only [SelfPts]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
      (⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr ∗
        X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗
        (X86.ptsToU64 tidAddr .full tid' ∗ X86.ptsToU64 counterAddr .full counter') ∗ Q)) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0#64)
    refine X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl ?_)
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ tid')
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ counter')
    exact X86.pure_sepConj_intro_left hInv' X86.Entails.rfl
  by_cases hTid0 : tid = 0#64
  · -- Slow path (`tid = 0`, `counter ≠ u64::MAX`)
    simp only [hTid0, ↓reduceIte]
    have hCntNe : counter ≠ 0xffffffffffffffff#64 := by
      rcases hTidOrCnt with h1 | h2
      · exact absurd hTid0 h1
      · exact h2
    let newTid := counter + 1#64
    have hNewTidNe : newTid ≠ 0#64 := fun h => hCntNe (by dsimp only [newTid] at h; bv_addr [h])
    let LockRest :=
      X86.ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
      X86.ptsToU32 (lockPtr + 12#64) .full 0#32 ∗
      X86.ptsToU64 (lockPtr + 16#64) .full 0#64
    let FS := ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ Saved ∗
      X86.stackBytes sp (cap - 40) ∗ SelfPts ∗ X86.ptsToU64 tp .discarded tp ∗ LockRest ∗ P
    have hSlow := X86.Reaches.frame FS
      (stderrRef_tid_slowpath (tid := 0#64) hCode hNoExt hCntNe hrb14_rax hrb14_rbx
        hrb14_r13 hrb14_r14 hrb14_r15 hrb14_rsp hrb14_df)
    refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hSlow) ?_
    · have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
      dsimp only [F2, FS, LockRest, StderrLockUnlocked]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm
    rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
    refine X86.Reaches.exists_left fun rb21 => ?_
    refine X86.Reaches.mono_pre (P' :=
      ⌜rb21.readReg64 .rsp = sp ∧ rb21.rflags.df = false ∧
       rb21.readReg64 .rbx = lockPtr ∧ rb21.readReg64 .r12 = newTid ∧
       rb21.readReg64 .r13 = rb0.readReg64 .r13 ∧ rb21.readReg64 .r14 = bufLen ∧
       rb21.readReg64 .r15 = bufPtr⌝ ∗
      (X86.regsOwn rb21 ∗ X86.ptsToU64 tidAddr .full newTid ∗
        X86.ptsToU64 counterAddr .full newTid ∗ X86.ptsToU64 lockPtr .full 0#64 ∗ FS)) (by sep_perm) ?_
    refine X86.Reaches.pure_left fun ⟨hrb21_rsp, hrb21_df, hrb21_rbx, hrb21_r12, hrb21_r13, hrb21_r14, hrb21_r15⟩ => ?_
    have hTail := stderrRef_lock_call_unlock (runCfg := runCfg) (pl := pl) (ctx := ctx)
      (P := P) (Q := Q) (rb0 := rb0) (rbCur := rb21) (retAddr := retAddr)
      (lockPtr := lockPtr) (bufPtr := bufPtr) (bufLen := bufLen) (tid := newTid) (tp := tp)
      (cap := cap) (writeStackNeed := writeStackNeed)
      hCode hNoExt hCap hCap264 (by dsimp only [rsp0] at hcapLe; omega) hSpGe8 hAlign
      hrb21_rsp hrb21_rbx hrb21_r12 hrb21_r13 hrb21_r14 hrb21_r15
      hrb21_df hDf0 hUnix
    refine reaches_conseq (by dsimp only [FS, Saved, LockRest, StderrLockUnlocked, sp, rsp0]; sep_perm)
      (hPackPost newTid newTid (Or.inl hNewTidNe))
      (X86.Reaches.frame
        (SelfPts ∗ X86.ptsToU64 tp .discarded tp ∗
          X86.ptsToU64 tidAddr .full newTid ∗ X86.ptsToU64 counterAddr .full newTid) hTail)
  · -- Fast path (`tid ≠ 0`)
    simp only [hTid0, ↓reduceIte]
    let LockRest :=
      X86.ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
      X86.ptsToU32 (lockPtr + 12#64) .full 0#32 ∗
      X86.ptsToU64 (lockPtr + 16#64) .full 0#64
    let FF := ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ Saved ∗
      X86.stackBytes sp (cap - 40) ∗ SelfPts ∗ X86.ptsToU64 tp .discarded tp ∗
      X86.ptsToU64 tidAddr .full tid ∗ X86.ptsToU64 counterAddr .full counter ∗ LockRest ∗ P
    have hFast := X86.Reaches.frame FF
      (stderrRef_tid_fastpath hCode hNoExt hTid0 hrb14_rbx hrb14_r12
        hrb14_r13 hrb14_r14 hrb14_r15 hrb14_rsp hrb14_df)
    refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hFast) ?_
    · have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
      dsimp only [F2, FF, LockRest, StderrLockUnlocked]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm
    rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
    refine X86.Reaches.exists_left fun rb16 => ?_
    refine X86.Reaches.mono_pre (P' :=
      ⌜rb16.readReg64 .rsp = sp ∧ rb16.rflags.df = false ∧
       rb16.readReg64 .rbx = lockPtr ∧ rb16.readReg64 .r12 = tid ∧
       rb16.readReg64 .r13 = rb0.readReg64 .r13 ∧ rb16.readReg64 .r14 = bufLen ∧
       rb16.readReg64 .r15 = bufPtr⌝ ∗
      (X86.regsOwn rb16 ∗ X86.ptsToU64 lockPtr .full 0#64 ∗ FF)) (by sep_perm) ?_
    refine X86.Reaches.pure_left fun ⟨hrb16_rsp, hrb16_df, hrb16_rbx, hrb16_r12, hrb16_r13, hrb16_r14, hrb16_r15⟩ => ?_
    have hTail := stderrRef_lock_call_unlock (runCfg := runCfg) (pl := pl) (ctx := ctx)
      (P := P) (Q := Q) (rb0 := rb0) (rbCur := rb16) (retAddr := retAddr)
      (lockPtr := lockPtr) (bufPtr := bufPtr) (bufLen := bufLen) (tid := tid) (tp := tp)
      (cap := cap) (writeStackNeed := writeStackNeed)
      hCode hNoExt hCap hCap264 (by dsimp only [rsp0] at hcapLe; omega) hSpGe8 hAlign
      hrb16_rsp hrb16_rbx hrb16_r12 hrb16_r13 hrb16_r14 hrb16_r15
      hrb16_df hDf0 hUnix
    refine reaches_conseq (by dsimp only [FF, Saved, LockRest, StderrLockUnlocked, sp, rsp0]; sep_perm)
      (hPackPost tid counter hTidOrCnt)
      (X86.Reaches.frame
        (SelfPts ∗ X86.ptsToU64 tp .discarded tp ∗
          X86.ptsToU64 tidAddr .full tid ∗ X86.ptsToU64 counterAddr .full counter) hTail)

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
  have hcapLe : cap ≤ rsp0.toNat := stackCap_le_rsp hCap264 hVa
  have hSpGe8 : 8 ≤ (rsp0 - 40#64).toNat := by
    have hspToNat : (rsp0 - 40#64).toNat = rsp0.toNat - 40 := by rw [BitVec.toNat_sub]; simp; omega
    omega
  refine reaches_codeAtomLoaded_elim fun linkedBytes hreal => ?_
  have hSplit40 : X86.stackBytes rsp0 cap ⊢
      X86.stackBytes sp (cap - 40) ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 :=
    X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 40) (by omega))
      (X86.sepConj_mono_right _ (split_40_frame rsp0))
  -- Stage 1: Prologue + pointer loads (`+0x00..+0x17`)
  let F1 := ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
    X86.retSlot rsp0 retAddr ∗ X86.stackBytes sp (cap - 40) ∗
    X86.ptsToU64 tp .discarded tp ∗ StderrLockUnlocked lockPtr ∗
    X86.ptsToU64 tidAddr qTid tid ∗ P
  have hStage1 := X86.Reaches.frame F1
    (stderrRef_prologue_regs (qRef := qRef) (qSelf := qSelf) (selfPtr := selfPtr) (lockPtr := lockPtr)
      hCode hNoExt hDf0 hRdi hRsi hRdx)
  refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hStage1) ?_
  · have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ X86.stackBytes rsp0 cap ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono hdup (X86.sepConj_mono_left _ hSplit40)) ?_
    dsimp only [F1]; sep_perm
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb10 => ?_
  let Saved :=
    X86.retSlot rsp0 retAddr ∗
    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
    X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
    X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r12) ∗
    X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rbx)
  let SelfPts := X86.ptsToU64 selfRef qRef selfPtr ∗ X86.ptsToU64 selfPtr qSelf lockPtr
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb10.readReg64 .rsp = sp ∧ rb10.rflags.df = false ∧
     rb10.readReg64 .rbx = lockPtr ∧ rb10.readReg64 .r13 = rb0.readReg64 .r13 ∧
     rb10.readReg64 .r14 = bufLen ∧ rb10.readReg64 .r15 = bufPtr⌝ ∗
    (ctx ∗ X86.codeAt base linkedBytes ∗ tlsRes (some tp) ∗
      X86.regsOwn rb10 ∗ X86.ptsToU64 tp .discarded tp ∗ X86.ptsToU64 tidAddr qTid tid) ∗
    (ctx ∗ x86V4Arch.ditInv .erased ∗ Saved ∗ X86.stackBytes sp (cap - 40) ∗ SelfPts ∗
      StderrLockUnlocked lockPtr ∗ P))
    (by
      have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
      dsimp only [F1, Saved, SelfPts]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrb10_rsp, hrb10_df, hrb10_rbx, hrb10_r13, hrb10_r14, hrb10_r15⟩ => ?_
  -- Stage 2: TLSGD + load `tid` + branch (`tid ≠ 0` -> `+0x2f`)
  let F2 := ctx ∗ x86V4Arch.ditInv .erased ∗ Saved ∗ X86.stackBytes sp (cap - 40) ∗ SelfPts ∗
    StderrLockUnlocked lockPtr ∗ P
  have hStage2 := X86.Reaches.frame F2
    (stderrRef_tlsgd_load_tid (tp := tp) (tid := tid) (qTid := qTid)
      hCode hreal hNoExt hrb10_rsp hrb10_df hrb10_rbx hrb10_r13 hrb10_r14 hrb10_r15)
  refine bind_at (reaches_conseq X86.Entails.rfl (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hStage2) ?_
  simp only [hTidNe, ↓reduceIte]
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb14 => ?_
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb14.readReg64 .rax = tidAddr ∧ rb14.readReg64 .rbx = lockPtr ∧
     rb14.readReg64 .r12 = tid ∧ rb14.readReg64 .r13 = rb0.readReg64 .r13 ∧
     rb14.readReg64 .r14 = bufLen ∧ rb14.readReg64 .r15 = bufPtr ∧
     rb14.readReg64 .rsp = sp ∧ rb14.rflags.df = false⌝ ∗
    (X86.regsOwn rb14 ∗ tlsRes (some tp) ∗ X86.ptsToU64 tp .discarded tp ∗
      X86.ptsToU64 tidAddr qTid tid ∗ F2)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨_, hrb14_rbx, hrb14_r12, hrb14_r13, hrb14_r14, hrb14_r15, hrb14_rsp, hrb14_df⟩ => ?_
  -- Stage 3: Fast path (`+0x2f..+0x84`)
  let LockRest :=
    X86.ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
    X86.ptsToU32 (lockPtr + 12#64) .full 0#32 ∗
    X86.ptsToU64 (lockPtr + 16#64) .full 0#64
  let FF := ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ Saved ∗
    X86.stackBytes sp (cap - 40) ∗ SelfPts ∗ X86.ptsToU64 tp .discarded tp ∗
    X86.ptsToU64 tidAddr qTid tid ∗ LockRest ∗ P
  have hFast := X86.Reaches.frame FF
    (stderrRef_tid_fastpath hCode hNoExt hTidNe hrb14_rbx hrb14_r12
      hrb14_r13 hrb14_r14 hrb14_r15 hrb14_rsp hrb14_df)
  refine bind_at (reaches_conseq ?_ (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) hFast) ?_
  · have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    dsimp only [F2, FF, LockRest, StderrLockUnlocked]
    refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
    sep_perm
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb16 => ?_
  refine X86.Reaches.mono_pre (P' :=
    ⌜rb16.readReg64 .rsp = sp ∧ rb16.rflags.df = false ∧
     rb16.readReg64 .rbx = lockPtr ∧ rb16.readReg64 .r12 = tid ∧
     rb16.readReg64 .r13 = rb0.readReg64 .r13 ∧ rb16.readReg64 .r14 = bufLen ∧
     rb16.readReg64 .r15 = bufPtr⌝ ∗
    (X86.regsOwn rb16 ∗ X86.ptsToU64 lockPtr .full 0#64 ∗ FF)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun ⟨hrb16_rsp, hrb16_df, hrb16_rbx, hrb16_r12, hrb16_r13, hrb16_r14, hrb16_r15⟩ => ?_
  -- Stage 4: Lock acquire + call + unlock + epilogue (`+0x84..+0x105`)
  have hTail := stderrRef_lock_call_unlock (runCfg := runCfg) (pl := pl) (ctx := ctx)
    (P := P) (Q := Q) (rb0 := rb0) (rbCur := rb16) (retAddr := retAddr)
    (lockPtr := lockPtr) (bufPtr := bufPtr) (bufLen := bufLen) (tid := tid) (tp := tp)
    (cap := cap) (writeStackNeed := writeStackNeed)
    hCode hNoExt hCap hCap264 (by dsimp only [rsp0] at hcapLe; omega) hSpGe8 hAlign
    hrb16_rsp hrb16_rbx hrb16_r12 hrb16_r13 hrb16_r14 hrb16_r15
    hrb16_df hDf0 hUnix
  refine reaches_conseq (by dsimp only [FF, Saved, LockRest, StderrLockUnlocked, sp, rsp0]; sep_perm)
    (fun pc' => by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜pc' = retAddr⌝ ∗
          ((∃ₛ rb' : X86Regs,
            ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
            X86.stackBytes rsp0 cap ∗
            ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
            StderrLockUnlocked lockPtr ∗ Q) ∗
          (SelfPts ∗ X86.ptsToU64 tp .discarded tp ∗ X86.ptsToU64 tidAddr qTid tid)))
        (X86.sepConj_mono_right _ ?_)
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      dsimp only [SelfPts]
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
      (SelfPts ∗ X86.ptsToU64 tp .discarded tp ∗ X86.ptsToU64 tidAddr qTid tid) hTail)

end CaseStudies.Hashbrown.X86
