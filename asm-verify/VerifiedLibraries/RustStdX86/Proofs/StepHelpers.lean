/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Hoare
public import ProofLib.X86.Logic.StackFrame
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.SymExec.StepShapes
public import VerifiedLibraries.RustStdX86.Proofs.Spec
import ProofLib.X86.Sep.Tactics

/-!
# Placement-Generic x86-64 Stepping Helpers (`VerifiedLibraries.RustStdX86.Proofs.StepHelpers`)

Reusable single-step `X86.Reaches` rules, `CodeAtomLoaded` slice extractors, unified 6-byte
`GOTPCREL` indirect `jmp`/`call` rules (`step_got_jmp`, `step_got_call`) covering unrelaxed GOT
slots and static-linker `addr32`/`nop` relaxations, `PC32`/`PLT32` decode rules, stack-frame
helpers, and `FnSpecAt` postcondition combinators for `VerifiedLibraries/RustStdX86`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStdX86.Helpers

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.Lowering ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. BitVec, Register, & Byte-Slice Helpers -/

private theorem bv64_and_mask64 (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes

private theorem bv64_and_mask32_truncate (x : BitVec 64) :
    (x &&& 0xffffffff#64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  change (BitVec.setWidth 32 (x &&& 0xffffffff#64)).getLsbD i = (BitVec.setWidth 32 x).getLsbD i
  rw [hm, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, show i < 64 by omega]

private theorem bv64_and_mask8_truncate (x : BitVec 64) :
    (x &&& 0xff#64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
  change (BitVec.setWidth 8 (x &&& 0xff#64)).getLsbD i = (BitVec.setWidth 8 x).getLsbD i
  rw [hm, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, show i < 64 by omega]

theorem readReg64_writeReg64_self (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by
  cases r <;> rfl

theorem readReg64_writeReg64_of_ne (rb : X86Regs) {r1 r2 : Reg64} (hne : r1 ≠ r2) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = rb.readReg64 r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

theorem readReg64_setRFlags (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

theorem bv64_add_ofNat (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_toNat_sub_of_le {x : BitVec 64} {k : Nat} (hle : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have hlt := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk]; omega

private theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (h : w ≤ i) :
    x.getLsbD i = false := by
  have hlt : x.toNat < 2 ^ i :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)
  simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

theorem bv32_append_eq_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [X86.Obj.word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_append]

theorem slice_word32_take4 {slice : List (BitVec 8)} {off : Nat} (h : off + 4 ≤ slice.length) :
    ∃ b0 b1 b2 b3,
      (slice.drop off).take 4 = [b0, b1, b2, b3] ∧
      X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = X86.Obj.word32OfBytesLE slice off := by
  have hlen : 4 ≤ (slice.drop off).length := by simp only [List.length_drop]; omega
  match hdrop : slice.drop off with
  | b0 :: b1 :: b2 :: b3 :: rest =>
    refine ⟨b0, b1, b2, b3, rfl, ?_⟩
    have hget : ∀ k, slice.getD (off + k) 0#8 = (slice.drop off).getD k 0#8 := fun k => by
      simp only [List.getD, List.getElem?_drop]
    have h0 : slice.getD off 0#8 = b0 := by simpa [hdrop] using hget 0
    have h1 : slice.getD (off + 1) 0#8 = b1 := by simpa [hdrop] using hget 1
    have h2 : slice.getD (off + 2) 0#8 = b2 := by simpa [hdrop] using hget 2
    have h3 : slice.getD (off + 3) 0#8 = b3 := by simpa [hdrop] using hget 3
    simp only [X86.Obj.word32OfBytesLE, h0, h1, h2, h3]; rfl
  | [] => rw [hdrop] at hlen; simp at hlen
  | [_] => rw [hdrop] at hlen; simp at hlen
  | [_, _] => rw [hdrop] at hlen; simp at hlen
  | [_, _, _] => rw [hdrop] at hlen; simp at hlen

/-! ## 2. `CodeAtomLoaded`, `FnSpecAt`, & Hoare Combinators -/

theorem codeAt_atom_subslice {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : codeAtomRealizesSlice atom pl slice = true) {off len : Nat}
    (hsub : off + len ≤ atom.bytes.length) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) ((slice.drop off).take len) := by
  have hbounds := codeAtomRealizesSlice_bounds h
  exact ProofLib.X86.Lowering.codeAt_subslice (by omega) (by omega)

theorem codeAt_atom_noReloc_eq {atom : CodeAtom} {pl : LinkPlacement} {slice sub : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true) {off len : Nat}
    (hno : sliceHasNoReloc atom.relocs off len = true) (hoff : off + len ≤ atom.bytes.length)
    (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  rw [← heq]
  exact codeAt_atom_slice_of_noReloc hreal hno hoff

theorem sysvPreserved_of_same_calleeSaved {rb rb' : X86Regs}
    (hrsp : rb'.readReg64 .rsp = rb.readReg64 .rsp + 8#64)
    (hdf : rb'.rflags.df = rb.rflags.df)
    (hrbx : rb'.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rb'.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rb'.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rb'.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb'.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rb'.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb rb' := by
  refine ⟨hrsp, hdf, fun loc hmem => ?_⟩
  simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [x86LocEnv, hrbx, hrbp, hr12, hr13, hr14, hr15]

theorem readCallConvArgs_sysv6 (rb : X86Regs) :
    readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl

theorem readCallConvRets_sysv6 (rb : X86Regs) :
    readCallConvRets sysv6Cc rb = [.int .w64 (rb.readReg64 .rax)] := rfl

theorem finish_fnSpec_post {rb rb' : X86Regs} {pc' retAddr : BitVec 64} {cap : Nat}
    {PostFn : X86Regs → X86.SepProp} {Drop P : X86.SepProp}
    (hpres : SysvPreserved sysv6Cc rb rb')
    (hsplit : P ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostFn rb') ∗ Drop) :
    P ⊢ (⌜pc' = retAddr⌝ ∗
      ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostFn rbOut) := by
  refine X86.Entails.trans hsplit ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro hpres)

theorem step_with_code {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R : X86.SepProp}
    [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)) :
    X86.Reaches cfg pc (C ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ C ∗ Q) := by
  have hdup : C ⊢ (C ∗ P) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C)) (X86.sepConj_mono_right _ hcode)
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (fun _ => by sep_perm)
    (X86.Reaches.frame C hstep)

theorem step_bind {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R F Pre : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (C ∗ R ∗ F))
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc Pre post := by
  refine X86.Reaches.mono_pre hpre ?_
  refine X86.Reaches.bind_at (nextPc := nextPc) (Q := C ∗ Q ∗ F) ?_ hcont
  refine X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
    (X86.Reaches.frame F (step_with_code hcode hstep))

theorem step_bind_exists_pure {cfg : RunCfg} {pc pcNext : BitVec 64} {α : Type}
    {C Csub P F : X86.SepProp} {p : α → Prop} {Q : α → X86.SepProp} {P0 : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg pc (Csub ∗ P) (fun pc' => ⌜pc' = pcNext⌝ ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Q x))
    (hpre : P0 ⊢ C ∗ P ∗ F)
    (hk : ∀ x : α, p x → X86.Reaches cfg pcNext (C ∗ Q x ∗ F) post) :
    X86.Reaches cfg pc P0 post := by
  refine step_bind hc hstep hpre ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((∃ₛ x : α, ⌜p x⌝ ∗ Q x) ∗ (C ∗ F))) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun x => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜p x⌝ ∗ (C ∗ Q x ∗ F))) ?_
  exact X86.reaches_pure_elim (hk x)

theorem reaches_of_codeAtomLoaded {cfg : RunCfg} {pc : BitVec 64} {atom : CodeAtom}
    {pl : LinkPlacement} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ slice : List (BitVec 8),
      codeAtomRealizesSlice atom pl slice = true →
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

/-! ## 3. Stack Frame & Memory Helpers -/

theorem stackBytes_cap_le_rsp (rsp : BitVec 64) (cap : Nat) :
    X86.stackBytes rsp cap ⊢ ⌜cap ≤ rsp.toNat ∧ cap ≤ 2 ^ 64⌝ := by
  by_cases h0 : cap = 0
  · subst h0; rw [X86.stackBytes_zero]; exact X86.pure_intro ⟨Nat.zero_le _, by decide⟩
  · have hpos : 0 < cap := Nat.pos_of_ne_zero h0
    refine X86.Entails.trans (X86.extract_pers (X86.stackBytes_length_le rsp cap)) ?_
    refine X86.pure_sepConj_elim_left fun h264 => ?_
    refine X86.Entails.trans (X86.stackBytes_va_bound hpos) ?_
    refine X86.pure_elim fun hva => X86.pure_intro ⟨?_, h264⟩
    have hlim : X86.X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have hlt := rsp.isLt
    have hsub : (rsp - BitVec.ofNat 64 cap).toNat =
        (2 ^ 64 - cap % 2 ^ 64 + rsp.toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hmod : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hsub
    by_cases hle : cap ≤ rsp.toNat
    · exact hle
    · have hwrap : (2 ^ 64 - cap + rsp.toNat) % 2 ^ 64 = 2 ^ 64 - cap + rsp.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hwrap] at hsub; omega

theorem reaches_stackBytes_bounds {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : cap ≤ rsp.toNat → cap ≤ 2 ^ 64 → X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post) :
    X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.extract_pers (stackBytes_cap_le_rsp rsp cap))) ?_
  rw [X86.sepConj_assoc]
  exact X86.reaches_pure_elim fun hb => h hb.1 hb.2

theorem rspAlignedEntry_sub8_aligned16 {rsp : BitVec 64}
    (h : X86.rspAlignedEntry rsp) (hge : 8 ≤ rsp.toNat) :
    X86.rspAligned16 (rsp - 8#64) := by
  unfold X86.rspAlignedEntry at h; unfold X86.rspAligned16
  have hsub : (rsp - 8#64).toNat = rsp.toNat - 8 := bv64_toNat_sub_of_le hge
  omega

theorem rspAligned16_sub_aligned16 {rsp : BitVec 64} {k : Nat}
    (h : X86.rspAligned16 rsp) (hk : k % 16 = 0) (hge : k ≤ rsp.toNat) :
    X86.rspAligned16 (rsp - BitVec.ofNat 64 k) := by
  unfold X86.rspAligned16 at h ⊢
  have hsub : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := bv64_toNat_sub_of_le hge
  omega

theorem ptsToU64_to_uninit (addr v : BitVec 64) :
    X86.ptsToU64 addr .full v ⊢ |==> X86.ptsToUninit addr 8 := by
  unfold X86.ptsToU64
  have hlen : (AsmCore.leBytes64 v).length = 8 := rfl
  simpa [hlen] using X86.ptsTo_to_uninit addr (AsmCore.leBytes64 v)

/-! ## 4. Single-Instruction `X86.Reaches` Step Rules -/

private theorem mem_read32_of_leBytes32 {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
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

private theorem mem_read64_of_leBytes64 {m : X86.Memory} {addr v : BitVec 64}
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

theorem step_nop1 {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    X86.Reaches cfg pc (X86.codeAt pc [0x90#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 1#64⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det hext (by decide) (by decide)
    (by decide : X86.decode [0x90#8] = some (.nop, 1)) fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 src))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg32_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 32).zeroExtend 64))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  have htr : ((s.readReg32 src).zeroExtend 64).truncate 32 = s.readReg32 src := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.setWidth 64 (s.readReg32 src))).getLsbD i = (s.readReg32 src).getLsbD i
    simp [hi]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [htr]; rfl

theorem step_mov_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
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

theorem step_mov_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst imm)) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.writeRegSize, opSizeMask]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv64_and_mask64]; rfl

theorem step_mov_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.reg8 dst) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg8 dst (imm.truncate 8))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, opSizeMask]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv64_and_mask8_truncate]; rfl

theorem step_xor_reg32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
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

theorem step_add_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg r) (.imm imm), bs.length)) :
    let res := rb.readReg64 r + imm
    let rf := (computeAdd .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro res rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeAdd .Q64 (s.readReg64 r) imm false s.rflags.df).1 = res := by
    unfold computeAdd opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq; simp [res, BitVec.toNat_add]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 r (computeAdd .Q64 (s.readReg64 r) imm false s.rflags.df).1).setRFlags
    (computeAdd .Q64 (s.readReg64 r) imm false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres]; rfl

theorem step_sub_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg r) (.imm imm), bs.length)) :
    let res := rb.readReg64 r - imm
    let rf := (computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro res rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeSub .Q64 (s.readReg64 r) imm false s.rflags.df).1 = res := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq
    have hlt1 := (s.readReg64 r).isLt; have hlt2 := imm.isLt
    simp only [res, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change (2 ^ 64 - 0 % 2 ^ 64 + (2 ^ 64 - imm.toNat + (s.readReg64 r).toNat) % 2 ^ 64) % 2 ^ 64 =
      (2 ^ 64 - imm.toNat + (s.readReg64 r).toNat) % 2 ^ 64
    omega
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 r (computeSub .Q64 (s.readReg64 r) imm false s.rflags.df).1).setRFlags
    (computeSub .Q64 (s.readReg64 r) imm false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres]; rfl

theorem step_sub_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.reg src), bs.length)) :
    let res := rb.readReg64 dst - rb.readReg64 src
    let rf := (computeSub .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst res).setRFlags rf)) := by
  intro res rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeSub .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1 = res := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq
    have hlt1 := (s.readReg64 dst).isLt; have hlt2 := (s.readReg64 src).isLt
    simp only [res, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change (2 ^ 64 - 0 % 2 ^ 64 + (2 ^ 64 - (s.readReg64 src).toNat + (s.readReg64 dst).toNat) % 2 ^ 64) % 2 ^ 64 =
      (2 ^ 64 - (s.readReg64 src).toNat + (s.readReg64 dst).toNat) % 2 ^ 64
    omega
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 dst (computeSub .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1).setRFlags
    (computeSub .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 dst res).setRFlags rf)
  rw [hres]; rfl

theorem step_add_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length)) :
    let res := rb.readReg64 dst + rb.readReg64 src
    let rf := (computeAdd .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst res).setRFlags rf)) := by
  intro res rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1 = res := by
    unfold computeAdd opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq; simp [res, BitVec.toNat_add]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 dst (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1).setRFlags
    (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 dst res).setRFlags rf)
  rw [hres]; rfl

theorem step_add_reg32_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .D32 (.reg dst) (.reg src), bs.length)) :
    let a := (rb.readReg64 dst).truncate 32
    let b := (rb.readReg64 src).truncate 32
    let rf := (computeAdd .D32 (a.zeroExtend 64) (b.zeroExtend 64) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst ((a + b).zeroExtend 64)).setRFlags rf)) := by
  intro a b rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : ((computeAdd .D32 ((s.readReg32 dst).zeroExtend 64) ((s.readReg32 src).zeroExtend 64) false s.rflags.df).1).truncate 32 =
      s.readReg32 dst + s.readReg32 src := by
    have hz : ∀ v : BitVec 32, (v.zeroExtend 64 &&& 0xffffffff#64) = v.zeroExtend 64 := fun v => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
      change (BitVec.setWidth 64 v &&& 0xffffffff#64).getLsbD i = (BitVec.setWidth 64 v).getLsbD i
      rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      by_cases h32 : i < 32
      · simp [h32, hi]
      · simp [h32, hi, bv_getLsbD_ge v (i := i) (by omega)]
    unfold computeAdd
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, opSizeMask, bv64_and_mask32_truncate, hz]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.setWidth 64 (s.readReg32 dst)).toNat + (BitVec.setWidth 64 (s.readReg32 src)).toNat) % 2 ^ 64 % 2 ^ 32 =
      ((s.readReg32 dst).toNat + (s.readReg32 src).toNat) % 2 ^ 32
    simp only [BitVec.toNat_setWidth]
    have h1 := (s.readReg32 dst).isLt; have h2 := (s.readReg32 src).isLt
    have hm1 : (s.readReg32 dst).toNat % 2 ^ 64 = (s.readReg32 dst).toNat := Nat.mod_eq_of_lt (by omega)
    have hm2 : (s.readReg32 src).toNat % 2 ^ 64 = (s.readReg32 src).toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2]; omega
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg32 dst ((computeAdd .D32 ((s.readReg32 dst).zeroExtend 64)
    ((s.readReg32 src).zeroExtend 64) false s.rflags.df).1.truncate 32)).setRFlags _).setRip _) = _
  rw [hres]; rfl

theorem step_cmp_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg r) (.imm imm), bs.length)) :
    let rf := (computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  rw [bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .D32 (.reg r) (.imm imm), bs.length)) :
    let rf := (computeSub .D32 ((rb.readReg64 r).truncate 32 |>.zeroExtend 64) (imm &&& 0xffffffff#64) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r1 r2 : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg r1) (.reg r2), bs.length)) :
    let rf := (computeSub .Q64 (rb.readReg64 r1) (rb.readReg64 r2) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_or_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .or .Q64 (.reg r) (.imm imm), bs.length)) :
    let res := rb.readReg64 r ||| imm
    let rf := (computeLogicFlags .Q64 res rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg64 r res).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro res rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64, bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_and_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .D32 (.reg r) (.imm imm), bs.length)) :
    let res := ((rb.readReg64 r).truncate 32 &&& imm.truncate 32).zeroExtend 64
    let rf := (computeLogicFlags .D32 res rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg64 r res).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro res rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hand : (((s.readReg32 r).zeroExtend 64 &&& (imm &&& 0xffffffff#64)) &&& 0xffffffff#64) =
      ((s.readReg32 r &&& imm.truncate 32).zeroExtend 64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
    change ((((BitVec.setWidth 64 (s.readReg32 r)) &&& (imm &&& 0xffffffff#64)) &&& 0xffffffff#64).getLsbD i =
      (BitVec.setWidth 64 (s.readReg32 r &&& BitVec.setWidth 32 imm)).getLsbD i)
    rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32 <;> simp [h32, hi]
  have htr : ((s.readReg32 r &&& imm.truncate 32).zeroExtend 64).truncate 32 = s.readReg32 r &&& imm.truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _
    simp [hi]
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [hand]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg32 r (((s.readReg32 r &&& imm.truncate 32).zeroExtend 64).truncate 32)).setRFlags _).setRip _) = _
  rw [htr]; rfl

theorem step_or_reg8_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .or .B8 (.reg8 dst) (.reg8 src), bs.length)) :
    let res8 := rb.readReg8 dst ||| rb.readReg8 src
    let rf := (computeLogicFlags .B8 (res8.zeroExtend 64) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg8 dst res8).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro res8 rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hor : (((s.readReg8 dst).zeroExtend 64 ||| (s.readReg8 src).zeroExtend 64) &&& 0xff#64) =
      (s.readReg8 dst ||| s.readReg8 src).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
    change (((BitVec.setWidth 64 (s.readReg8 dst) ||| BitVec.setWidth 64 (s.readReg8 src)) &&& 0xff#64).getLsbD i =
      (BitVec.setWidth 64 (s.readReg8 dst ||| s.readReg8 src)).getLsbD i)
    rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes, BitVec.getLsbD_or]
    by_cases h8 : i < 8
    · simp [h8, hi]
    · simp [h8, hi, bv_getLsbD_ge (i := i) (s.readReg8 dst) (by omega),
        bv_getLsbD_ge (i := i) (s.readReg8 src) (by omega)]
  have htr : ((s.readReg8 dst ||| s.readReg8 src).zeroExtend 64).truncate 8 =
      s.readReg8 dst ||| s.readReg8 src := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 8 (BitVec.setWidth 64 _)).getLsbD i = _
    simp [hi]
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand, opSizeMask]
  rw [hor]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg8 dst (((s.readReg8 dst ||| s.readReg8 src).zeroExtend 64).truncate 8)).setRFlags _).setRip _) = _
  rw [htr]; rfl

theorem step_test_reg8_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r1 r2 : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 r1) (.reg8 r2), bs.length)) :
    let rf := (computeLogicFlags .B8 ((rb.readReg8 r1 &&& rb.readReg8 r2).zeroExtend 64) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hand : (((s.readReg8 r1).zeroExtend 64 &&& (s.readReg8 r2).zeroExtend 64) &&& 0xff#64) =
      (s.readReg8 r1 &&& s.readReg8 r2).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
    change (((BitVec.setWidth 64 (s.readReg8 r1) &&& BitVec.setWidth 64 (s.readReg8 r2)) &&& 0xff#64).getLsbD i =
      (BitVec.setWidth 64 (s.readReg8 r1 &&& s.readReg8 r2)).getLsbD i)
    rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes, BitVec.getLsbD_and]
    by_cases h8 : i < 8
    · simp [h8, hi]
    · simp [h8, hi, bv_getLsbD_ge (i := i) (s.readReg8 r1) (by omega)]
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, opSizeMask]
  rw [hand]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_reg32_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r1 r2 : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .D32 (.reg r1) (.reg r2), bs.length)) :
    let rf := (computeLogicFlags .D32 (((rb.readReg64 r1).truncate 32 &&& (rb.readReg64 r2).truncate 32).zeroExtend 64) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hand : (((s.readReg32 r1).zeroExtend 64 &&& (s.readReg32 r2).zeroExtend 64) &&& 0xffffffff#64) =
      (s.readReg32 r1 &&& s.readReg32 r2).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
    change (((BitVec.setWidth 64 (s.readReg32 r1) &&& BitVec.setWidth 64 (s.readReg32 r2)) &&& 0xffffffff#64).getLsbD i =
      (BitVec.setWidth 64 (s.readReg32 r1 &&& s.readReg32 r2)).getLsbD i)
    rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes, BitVec.getLsbD_and]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · simp [h32, hi, bv_getLsbD_ge (i := i) (s.readReg32 r1) (by omega)]
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  rw [hand]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r1 r2 : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r1) (.reg r2), bs.length)) :
    let rf := (computeLogicFlags .Q64 (rb.readReg64 r1 &&& rb.readReg64 r2) rb.rflags.df).1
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
  rw [bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_setcc_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {dst : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.setcc cc (.reg8 dst), bs.length)) :
    let b : BitVec 8 := if X86.evalCond cc rb.rflags then 1#8 else 0#8
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.writeReg8 dst b)) := by
  intro b
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, writeRmOperand, b, X86Regs.ofState]
  by_cases hc : X86.evalCond cc s.rflags = true
  · simp only [hc, ↓reduceIte]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hcf : X86.evalCond cc s.rflags = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmovcc_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .Q64 dst (.reg src), bs.length)) :
    let rb' := if X86.evalCond cc rb.rflags then rb.writeReg64 dst (rb.readReg64 src) else rb
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, CpuState.writeRegSize, rb', X86Regs.ofState]
  by_cases hc : X86.evalCond cc s.rflags = true
  · simp only [hc, ↓reduceIte]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hcf : X86.evalCond cc s.rflags = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, show (OpSize.Q64 == OpSize.D32) = false from rfl]
    exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jcc_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length)) :
    let nextPc := if X86.evalCond cc rb.rflags
      then pc + BitVec.ofNat 64 bs.length + disp
      else pc + BitVec.ofNat 64 bs.length
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb) := by
  intro nextPc
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, nextPc, X86Regs.ofState]
  by_cases hc : X86.evalCond cc s.rflags = true
  · simp only [hc, ↓reduceIte]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hcf : X86.evalCond cc s.rflags = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jmp_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpRel disp, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length + disp⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jmp_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpInd (.reg r), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = rb.readReg64 r⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem elim_agreeExcept_zero {pc' nextPc : BitVec 64} {rb : X86Regs} {M : X86.SepProp} :
    (⌜pc' = nextPc⌝ ∗ (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗
      X86.regsOwn rb') ∗ M) ⊢
    (⌜pc' = nextPc⌝ ∗ X86.regsOwn rb ∗ M) := by
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)
  refine X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hEq => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hEq]
  exact X86.Entails.refl _

theorem step_lea_baseDisp {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst (baseDispAddr base disp), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 base + disp))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAddr, evalEffectiveOffset, baseDispAddr, CpuState.writeRegSize]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_lea_rip {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { ripRel := true, disp := disp }, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (pc + BitVec.ofNat 64 bs.length + disp))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAddr, evalEffectiveOffset, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg64_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsToU64 addr q v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64 hRdBs
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    change (match (match (if !(s.mem.canRead addr 8) then none else some (s.mem.read64 addr)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    rw [hRd8, hVal]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg32_rip_mem32 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem { ripRel := true, disp := disp }), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗ X86.ptsToU32 addr q v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.zeroExtend 64)) (q := q)
      (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd4 : s.mem.canRead addr 4 = true := hRd
  have hVal : s.mem.read32 addr = v := mem_read32_of_leBytes32 hRdBs
  have htr : (v.zeroExtend 64).truncate 32 = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
    simp [hi]
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.mem { ripRel := true, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg32 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [↓reduceIte]
    change (match (match (if !(s.mem.canRead addr 4) then none else some ((s.mem.read32 addr).zeroExtend 64)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg32 dst (v.truncate 32)).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    rw [hRd4, hVal]; simp [htr]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_add_reg64_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let res := rb.readReg64 dst + v
    let rf := (computeAdd .Q64 (rb.readReg64 dst) v false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst res).setRFlags rf) ∗ X86.ptsToU64 addr q v) := by
  intro addr res rf
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := (rb.writeReg64 dst res).setRFlags rf) (q := q)
      (memBs := AsmCore.leBytes64 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64 hRdBs
  have hsum : (computeAdd .Q64 (s.readReg64 dst) v false s.rflags.df).1 = res := by
    unfold computeAdd opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq; simp [res, BitVec.toNat_add]; rfl
  have hres : X86.execInstPure (.alu .add .Q64 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure (((s.writeReg64 dst res).setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, CpuState.readRegSize, CpuState.writeRegSize,
      OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hRd8
    have hVal' : s.mem.read64 (s.readReg64 base + disp) = v := hVal
    rw [hRd8', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hsum]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_reg64_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs} {vOld : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let val := rb.readReg64 src
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full val) := by
  intro addr val
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes64 vOld)
      (bsNew := AsmCore.leBytes64 val) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hWr _ _ => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 val))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hWr8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hWr8
    rw [hWr8', X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 val).length ≤ 2 ^ 64 := by rw [AtomSep.Pure.leBytes64_length]; decide
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_reg64_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let val := rb.readReg64 src
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full val) := by
  intro addr val
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 val)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 val))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hWr8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hWr8
    rw [hWr8', X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 val).length ≤ 2 ^ 64 := by rw [AtomSep.Pure.leBytes64_length]; decide
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_sib1_reg64_uninit {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {base idx src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some base, index := some (idx, .s1), disp := 0#64 }) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + rb.readReg64 idx
    let val := rb.readReg64 src
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full val) := by
  intro addr val
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 val)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem { base := some base, index := some (idx, .s1), disp := 0#64 }) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 val))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, Scale.shift, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.shiftLeft_zero]
    have hWr8' : s.mem.canWrite (s.readReg64 base + s.readReg64 idx) 8 = true := hWr8
    rw [hWr8', X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 val).length ≤ 2 ^ 64 := by rw [AtomSep.Pure.leBytes64_length]; decide
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem highestSetBitAux_isSome_of_bit0 {v : BitVec 64} (h0 : v.getLsbD 0 = true) :
    ∀ k, 1 ≤ k → (X86.highestSetBitAux v k).isSome = true := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    unfold X86.highestSetBitAux
    by_cases hb : v.getLsbD m = true
    · simp [hb]
    · simp only [hb]
      by_cases hm : m = 0
      · subst hm; rw [h0] at hb; contradiction
      · exact ih (by omega)

theorem highestSetBitAux_or_one_eq_some (n : BitVec 64) :
    X86.highestSetBitAux (n ||| 1#64) 64 = some (bsr64 (n ||| 1#64)) := by
  have h0 : (n ||| 1#64).getLsbD 0 = true := by simp
  have hs := highestSetBitAux_isSome_of_bit0 h0 64 (by decide)
  cases h : X86.highestSetBitAux (n ||| 1#64) 64 with
  | none => rw [h] at hs; cases hs
  | some idx => simp [bsr64, h]

theorem highestSetBitAux_lt {v : BitVec 64} {k idx : Nat}
    (h : X86.highestSetBitAux v k = some idx) : idx < k := by
  induction k with
  | zero => simp [X86.highestSetBitAux] at h
  | succ m ih =>
    unfold X86.highestSetBitAux at h
    by_cases hb : v.getLsbD m = true
    · rw [hb] at h; simp at h; omega
    · rw [Bool.eq_false_iff.mpr hb] at h; simp at h
      have := ih h; omega

theorem step_bsr_reg64_some {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs} {idx : Nat}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bsr .Q64 dst (.reg src), bs.length))
    (hfound : X86.highestSetBitAux (rb.readReg64 src) 64 = some idx) :
    let rb' := (rb.writeReg64 dst (BitVec.ofNat 64 idx)).setRFlags { rb.rflags with zf := false }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 X86.bsfBsrUndefFlags rb' rbOut⌝ ∗
          X86.regsOwn rbOut) := by
  intro rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalBitScan, readRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits]
  have hfound' : X86.highestSetBitAux (s.readReg64 src) 64 = some idx := hfound
  simp only [↓reduceIte, hfound']
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩

theorem step_shr_reg32_imm1 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .D32 (.reg dst) (.imm 1#8), bs.length)) :
    let a := ((rb.readReg64 dst).truncate 32).zeroExtend 64
    let r := a >>> 1
    let rf : RFlags :=
      { cf := a.getLsbD 0, pf := parity8 (r.truncate 8), af := false,
        zf := r == 0#64, sf := r.getLsbD 31, of := a.getLsbD 31, df := rb.rflags.df }
    let rb' := (rb.writeReg64 dst ((r.truncate 32).zeroExtend 64)).setRFlags rf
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
    · have h0 : (s.readReg32 dst).getLsbD (1 + i) = false :=
        bv_getLsbD_ge (s.readReg32 dst) (by omega)
      simp [h32, h0]
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  have hc1 : (((1#8 : BitVec 8).toNat &&& if (OpSize.D32 == OpSize.Q64) = true then 63 else 31) : Nat) = 1 := rfl
  simp only [hc1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ¬(1 ≥ 32) by decide, show (1 == 1) = true from rfl, show (1 != 1) = false from rfl]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl⟩

theorem step_shr_reg64_imm1 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .Q64 (.reg dst) (.imm 1#8), bs.length)) :
    let a := rb.readReg64 dst
    let r := a >>> 1
    let rf : RFlags :=
      { cf := a.getLsbD 0, pf := parity8 (r.truncate 8), af := false,
        zf := r == 0#64, sf := r.getLsbD 63, of := a.getLsbD 63, df := rb.rflags.df }
    let rb' := (rb.writeReg64 dst r).setRFlags rf
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbOut⌝ ∗
          X86.regsOwn rbOut) := by
  intro a r rf rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  have hc1 : (((1#8 : BitVec 8).toNat &&& if (OpSize.Q64 == OpSize.Q64) = true then 63 else 31) : Nat) = 1 := rfl
  simp only [hc1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ¬(1 ≥ 64) by decide, show (1 == 1) = true from rfl, show (1 != 1) = false from rfl]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl⟩

theorem step_shl_reg64_cl_nonzero {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {c : Nat}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg dst) .cl, bs.length))
    (hc : ((rb.readReg8 .cl).toNat &&& 63) = c) (hposc : 0 < c) (hltc : c < 64) :
    let a := rb.readReg64 dst
    let r := a <<< c
    let cf := a.getLsbD (64 - c)
    let of := if c == 1 then (r.getLsbD 63 != cf) else false
    let rf : RFlags :=
      { cf, pf := parity8 (r.truncate 8), af := false,
        zf := r == 0#64, sf := r.getLsbD 63, of, df := rb.rflags.df }
    let uf : RFlagsMask := { cf := false, af := true, of := c != 1 }
    let rb' := (rb.writeReg64 dst r).setRFlags rf
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbOut⌝ ∗ X86.regsOwn rbOut) := by
  intro a r cf of rf uf rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  have hcl : (s.readReg8 .cl).toNat &&& 63 = c := hc
  have hne0 : (c == 0) = false := beq_false_of_ne (by omega)
  have hge64 : ¬(c ≥ 64) := by omega
  have hle64 : c ≤ 64 := by omega
  simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte, hcl, hne0, hge64, hle64,
    bv64_and_mask64, decide_false]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_shr_reg64_cl_nonzero {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {c : Nat}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .Q64 (.reg dst) .cl, bs.length))
    (hc : ((rb.readReg8 .cl).toNat &&& 63) = c) (hposc : 0 < c) (hltc : c < 64) :
    let a := rb.readReg64 dst
    let r := a >>> c
    let cf := a.getLsbD (c - 1)
    let of := if c == 1 then a.getLsbD 63 else false
    let rf : RFlags :=
      { cf, pf := parity8 (r.truncate 8), af := false,
        zf := r == 0#64, sf := r.getLsbD 63, of, df := rb.rflags.df }
    let uf : RFlagsMask := { cf := false, af := true, of := c != 1 }
    let rb' := (rb.writeReg64 dst r).setRFlags rf
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbOut⌝ ∗ X86.regsOwn rbOut) := by
  intro a r cf of rf uf rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  have hcl : (s.readReg8 .cl).toNat &&& 63 = c := hc
  have hne0 : (c == 0) = false := beq_false_of_ne (by omega)
  have hge64 : ¬(c ≥ 64) := by omega
  have hle64 : c ≤ 64 := by omega
  simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte, hcl, hne0, hge64, hle64,
    decide_false]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_shr_reg64_cl_zero {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .Q64 (.reg dst) .cl, bs.length))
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

theorem step_mul_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mulDiv .mul .Q64 (.reg src), bs.length)) :
    let prod : Nat := (rb.readReg64 .rax).toNat * (rb.readReg64 src).toNat
    let lo : BitVec 64 := BitVec.ofNat 64 prod
    let hi : BitVec 64 := BitVec.ofNat 64 (prod >>> 64)
    let ovf : Bool := hi != 0#64
    let rb' := ((rb.writeReg64 .rax lo).writeReg64 .rdx hi).setRFlags
      { rb.rflags with cf := ovf, of := ovf }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 X86.mulUndefFlags rb' rbOut⌝ ∗
          X86.regsOwn rbOut) := by
  intro prod lo hi ovf rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalMulDiv, readRmOperand,
    CpuState.readRegSize, OpSize.bits, opSizeMask]
  rw [bv64_and_mask64, bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Unified 6-Byte `GOTPCREL` Indirect `jmp` & `call` Rules -/

private theorem matchVerbatimGap_drop {n : Nat} {a s a' s' : List (BitVec 8)}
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
        · exact ih h
        · cases h

private theorem checkGotWindow6_of_window7_ff {kind : X86.Obj.RelocKind}
    {pc sBase gAddr : BitVec 64} {addend : Int}
    {a0 a2 s0 s1 s2 s3 s4 s5 s6 : BitVec 8}
    (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (h : checkGotWindow7 kind pc sBase gAddr addend a0 0xff#8 a2 s0 s1 s2 s3 s4 s5 s6 = true) :
    checkGotWindow6 kind pc sBase gAddr addend 0xff#8 a2 s1 s2 s3 s4 s5 s6 = true := by
  have hdet : detectGotRelaxBytes 0xff#8 a2 s1 s2 s6 (some a0) (some s0) =
      detectGotRelaxBytes 0xff#8 a2 s1 s2 s6 none none := by
    rcases ha2 with rfl | rfl <;> simp [detectGotRelaxBytes]
  unfold checkGotWindow7 at h
  unfold checkGotWindow6
  rw [hdet] at h
  cases hd : detectGotRelaxBytes 0xff#8 a2 s1 s2 s6 none none with
  | none =>
    rw [hd] at h; simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1.2, h.1.1.2⟩, h.1.2⟩, h.2⟩
  | some rk =>
    rw [hd] at h
    cases rk with
    | movToImm32 _ =>
      rcases ha2 with rfl | rfl <;>
        (unfold detectGotRelaxBytes at hd; simp at hd; split at hd <;> simp at hd)
    | _ =>
      simp only [Bool.and_eq_true] at h
      exact h.2

private theorem checkGotWindow7_ff_s0 {kind : X86.Obj.RelocKind}
    {pc sBase gAddr : BitVec 64} {addend : Int}
    {a0 a2 s0 s1 s2 s3 s4 s5 s6 : BitVec 8}
    (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (h : checkGotWindow7 kind pc sBase gAddr addend a0 0xff#8 a2 s0 s1 s2 s3 s4 s5 s6 = true) :
    s0 = a0 := by
  unfold checkGotWindow7 at h
  cases hd : detectGotRelaxBytes 0xff#8 a2 s1 s2 s6 (some a0) (some s0) with
  | none =>
    rw [hd] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1
  | some rk =>
    rw [hd] at h
    cases rk with
    | movToImm32 _ =>
      rcases ha2 with rfl | rfl <;>
        (unfold detectGotRelaxBytes at hd; simp at hd; split at hd <;> simp at hd)
    | _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1

/-- For a `call`/`jmp *sym@GOTPCREL(%rip)` site (`[0xff, 0x15/0x25]`) at `r.offset ≥ 3`,
    the immediately preceding byte at `r.offset - 3` is guaranteed unchanged by GOT relaxation. -/
theorem codeAtomRealizesBytes_got7_s0 {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    (hsorted : rs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap3 : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset)
    (hclearAll : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 3)
    (hposAll : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → pos ≤ r'.offset - 3)
    {r : RelocSite} (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    {a2 : BitVec 8} (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOrig : (a.drop (r.offset - 2 - pos)).take 2 = [0xff#8, a2]) :
    (s.drop (r.offset - 3 - pos)).take 1 = (a.drop (r.offset - 3 - pos)).take 1 := by
  induction rs generalizing pos a s with
  | nil => cases hr
  | cons r0 rs ih =>
    rcases List.pairwise_cons.mp hsorted with ⟨hltRest, hsortedTail⟩
    have hnoTlsTail : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
      fun r' hr' => hnoTls r' (List.mem_cons_of_mem _ hr')
    have hgapTail : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset :=
      fun r' hr' => hgap3 r' (List.mem_cons_of_mem _ hr')
    have hclearTail : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
        r1.offset + relocWidth r1.kind ≤ r2.offset - 3 :=
      fun r1 hr1 r2 hr2 => hclearAll r1 (List.mem_cons_of_mem _ hr1) r2 (List.mem_cons_of_mem _ hr2)
    unfold codeAtomRealizesBytes at h
    by_cases hg0 : r0.kind.isGotPcRel = true
    · simp only [hg0, ↓reduceIte] at h
      have hw0 : relocWidth r0.kind = 4 := by
        cases hk : r0.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hg0
        all_goals rfl
      have h7 : decide (r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3) = true :=
        decide_eq_true ⟨hgap3 r0 (List.mem_cons_self ..) hg0, hposAll r0 (List.mem_cons_self ..) hg0⟩
      rw [h7] at h; simp only [↓reduceIte] at h
      have h7p := of_decide_eq_true h7
      split at h
      · rename_i a0 a1 a2' _ _ _ _ aNext s0 s1 s2 s3 s4 s5 s6 sNext hgap
        obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop hgap
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hr with rfl | hrTail
        · have hdrop1 : (a.drop (r.offset - 2 - pos)).take 2 = [a1, a2'] := by
            have := congrArg (fun l => (l.drop 1).take 2) haDrop
            rw [List.drop_drop, show r.offset - 3 - pos + 1 = r.offset - 2 - pos by omega] at this
            simpa using this.symm
          rw [hOrig] at hdrop1
          have ha1Eq : a1 = 0xff#8 := by
            have := congrArg (fun l => l.getD 0 0#8) hdrop1; simpa using this.symm
          have ha2Eq : a2' = a2 := by
            have := congrArg (fun l => l.getD 1 0#8) hdrop1; simpa using this.symm
          subst ha1Eq; subst ha2Eq
          have hs0 : s0 = a0 := checkGotWindow7_ff_s0 ha2 h.1
          have hst : (s.drop (r.offset - 3 - pos)).take 1 = [s0] := by
            simpa using (congrArg (List.take 1) hsDrop).symm
          have hat : (a.drop (r.offset - 3 - pos)).take 1 = [a0] := by
            simpa using (congrArg (List.take 1) haDrop).symm
          rw [hst, hat, hs0]
        · have hposNext : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → r0.offset + 4 ≤ r'.offset - 3 := by
            intro r' hr' hg'
            simpa [hw0] using hclearAll r0 (List.mem_cons_self ..) r' (List.mem_cons_of_mem _ hr')
              (hltRest r' hr') hg'
          have haNext : aNext = a.drop (r0.offset + 4 - pos) := by
            have := congrArg (List.drop 7) haDrop
            rw [List.drop_drop] at this
            simpa [show r0.offset - 3 - pos + 7 = r0.offset + 4 - pos by omega] using this
          have hsNext : sNext = s.drop (r0.offset + 4 - pos) := by
            have := congrArg (List.drop 7) hsDrop
            rw [List.drop_drop] at this
            simpa [show r0.offset - 3 - pos + 7 = r0.offset + 4 - pos by omega] using this
          have hposR : r0.offset + 4 ≤ r.offset - 3 := hposNext r hrTail hgot
          have hda2 : aNext.drop (r.offset - 2 - (r0.offset + 4)) = a.drop (r.offset - 2 - pos) := by
            rw [haNext, List.drop_drop]; congr 1; omega
          have hda3 : aNext.drop (r.offset - 3 - (r0.offset + 4)) = a.drop (r.offset - 3 - pos) := by
            rw [haNext, List.drop_drop]; congr 1; omega
          have hds3 : sNext.drop (r.offset - 3 - (r0.offset + 4)) = s.drop (r.offset - 3 - pos) := by
            rw [hsNext, List.drop_drop]; congr 1; omega
          have hih := ih h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposNext hrTail
            (by rw [hda2]; exact hOrig)
          rw [hda3, hds3] at hih; exact hih
      · cases h
    · have hnt0 := hnoTls r0 (List.mem_cons_self ..)
      have hnotgd : (r0.kind == .tlsgd) = false := beq_false_of_ne hnt0.1
      have hnotld : (r0.kind == .tlsld) = false := beq_false_of_ne hnt0.2
      simp only [hg0, hnotgd, hnotld, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hr with rfl | hrTail
      · simp [hgot] at hg0
      · split at h
        · rename_i hpos0
          split at h
          · rename_i aAt sAt hgap
            obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop hgap
            split at h
            · simp only [Bool.and_eq_true] at h
              have hle0 : pos ≤ r0.offset := of_decide_eq_true hpos0
              have hposNext : ∀ r' ∈ rs, r'.kind.isGotPcRel = true →
                  r0.offset + relocWidth r0.kind ≤ r'.offset - 3 := by
                intro r' hr' hg'
                exact hclearAll r0 (List.mem_cons_self ..) r' (List.mem_cons_of_mem _ hr')
                  (hltRest r' hr') hg'
              have hposR : r0.offset + relocWidth r0.kind ≤ r.offset - 3 := hposNext r hrTail hgot
              have hda2 : (aAt.drop (relocWidth r0.kind)).drop
                  (r.offset - 2 - (r0.offset + relocWidth r0.kind)) = a.drop (r.offset - 2 - pos) := by
                rw [haDrop, List.drop_drop, List.drop_drop]; congr 1; omega
              have hda3 : (aAt.drop (relocWidth r0.kind)).drop
                  (r.offset - 3 - (r0.offset + relocWidth r0.kind)) = a.drop (r.offset - 3 - pos) := by
                rw [haDrop, List.drop_drop, List.drop_drop]; congr 1; omega
              have hds3 : (sAt.drop (relocWidth r0.kind)).drop
                  (r.offset - 3 - (r0.offset + relocWidth r0.kind)) = s.drop (r.offset - 3 - pos) := by
                rw [hsDrop, List.drop_drop, List.drop_drop]; congr 1; omega
              have hih := ih h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposNext hrTail
                (by rw [hda2]; exact hOrig)
              rw [hda3, hds3] at hih; exact hih
            · cases h
          · cases h
        · cases h

/-- `X86.codeAt` extraction for an instruction slice `[off, off + len)` ending right before a
    6-byte `call`/`jmp *sym@GOTPCREL(%rip)` (`[0xff, 0x15/0x25]`, `off + len = r.offset - 2`),
    where the trailing byte `r.offset - 3` is preserved verbatim by `checkGotWindow7`. -/
theorem codeAt_atom_pre_got_eq {atom : CodeAtom} {pl : LinkPlacement} {slice sub : List (BitVec 8)}
    {off len : Nat} {r : RelocSite} {a2 : BitVec 8}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hlenPos : 1 ≤ len) (hoffEnd : off + len = r.offset - 2) (hr3 : 3 ≤ r.offset)
    (hnoPrefix : sliceHasNoReloc atom.relocs off (len - 1) = true)
    (hbound : off + len ≤ atom.bytes.length)
    (hsorted : (sortRelocsByOffset atom.relocs).Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap3 : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset)
    (hclear : ∀ r1 ∈ sortRelocsByOffset atom.relocs, ∀ r2 ∈ sortRelocsByOffset atom.relocs,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 3)
    (hr : r ∈ sortRelocsByOffset atom.relocs) (hgot : r.kind.isGotPcRel = true)
    (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOrig : (atom.bytes.drop (r.offset - 2)).take 2 = [0xff#8, a2])
    (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  have hb : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes slice
      (sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  have hs0 : (slice.drop (r.offset - 3)).take 1 = (atom.bytes.drop (r.offset - 3)).take 1 := by
    simpa using codeAtomRealizesBytes_got7_s0 hb hsorted hnoTls hgap3 hclear
      (fun _ _ _ => Nat.zero_le _) hr hgot ha2 (by simpa using hOrig)
  have hpre : (slice.drop off).take (len - 1) = (atom.bytes.drop off).take (len - 1) :=
    codeAtomRealizesSlice_slice_eq_of_bool hreal hnoPrefix
  have hsliceEq : (slice.drop off).take len = (atom.bytes.drop off).take len := by
    have hlenSplit : len = (len - 1) + 1 := by omega
    have hidx : off + (len - 1) = r.offset - 3 := by omega
    rw [hlenSplit, List.take_add, List.take_add, List.drop_drop, List.drop_drop, hidx, hpre, hs0]
  have hsub := codeAt_atom_subslice hreal (off := off) (len := len) hbound
  rw [hsliceEq, heq] at hsub
  exact hsub

/-- Extract the 6-byte `checkGotWindow6` witness for a `call`/`jmp *sym@GOTPCREL(%rip)` site
    (`atom.bytes[r.offset-2..r.offset) = [0xff, 0x15/0x25]`) from `codeAtomRealizesBytes`,
    covering both `r.offset = 2` (`checkGotWindow6`) and `r.offset ≥ 3` (`checkGotWindow7`). -/
theorem codeAtomRealizesBytes_got6 {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    (hsorted : rs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap2 : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset)
    (hclearAll : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 2)
    (hposAll : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → pos ≤ r'.offset - 2)
    {r : RelocSite} (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    {a2 : BitVec 8} (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOrig : (a.drop (r.offset - 2 - pos)).take 2 = [0xff#8, a2]) :
    ∃ s1 s2 s3 s4 s5 s6,
      (s.drop (r.offset - 2 - pos)).take 6 = [s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow6 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        0xff#8 a2 s1 s2 s3 s4 s5 s6 = true := by
  induction rs generalizing pos a s with
  | nil => cases hr
  | cons r0 rs ih =>
    rcases List.pairwise_cons.mp hsorted with ⟨hltRest, hsortedTail⟩
    have hnoTlsTail : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
      fun r' hr' => hnoTls r' (List.mem_cons_of_mem _ hr')
    have hgapTail : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset :=
      fun r' hr' => hgap2 r' (List.mem_cons_of_mem _ hr')
    have hclearTail : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
        r1.offset + relocWidth r1.kind ≤ r2.offset - 2 :=
      fun r1 hr1 r2 hr2 => hclearAll r1 (List.mem_cons_of_mem _ hr1) r2 (List.mem_cons_of_mem _ hr2)
    unfold codeAtomRealizesBytes at h
    by_cases hg0 : r0.kind.isGotPcRel = true
    · simp only [hg0, ↓reduceIte] at h
      have hw0 : relocWidth r0.kind = 4 := by
        cases hk : r0.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hg0
        all_goals rfl
      by_cases h7 : decide (r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3) = true
      · rw [h7] at h; simp only [↓reduceIte] at h
        have h7p := of_decide_eq_true h7
        split at h
        · rename_i a0 a1 a2' _ _ _ _ aNext s0 s1 s2 s3 s4 s5 s6 sNext hgap
          obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop hgap
          simp only [Bool.and_eq_true] at h
          rcases List.mem_cons.mp hr with rfl | hrTail
          · have hdrop1 : (a.drop (r.offset - 2 - pos)).take 2 = [a1, a2'] := by
              have := congrArg (fun l => (l.drop 1).take 2) haDrop
              rw [List.drop_drop, show r.offset - 3 - pos + 1 = r.offset - 2 - pos by omega] at this
              simpa using this.symm
            rw [hOrig] at hdrop1
            have ha1Eq : a1 = 0xff#8 := by
              have := congrArg (fun l => l.getD 0 0#8) hdrop1; simpa using this.symm
            have ha2Eq : a2' = a2 := by
              have := congrArg (fun l => l.getD 1 0#8) hdrop1; simpa using this.symm
            subst ha1Eq; subst ha2Eq
            have hsTake : (s.drop (r.offset - 2 - pos)).take 6 = [s1, s2, s3, s4, s5, s6] := by
              have := congrArg (fun l => (l.drop 1).take 6) hsDrop
              rw [List.drop_drop, show r.offset - 3 - pos + 1 = r.offset - 2 - pos by omega] at this
              simpa using this.symm
            exact ⟨s1, s2, s3, s4, s5, s6, hsTake, checkGotWindow6_of_window7_ff ha2 h.1⟩
          · have hposNext : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → r0.offset + 4 ≤ r'.offset - 2 := by
              intro r' hr' hg'
              simpa [hw0] using hclearAll r0 (List.mem_cons_self ..) r' (List.mem_cons_of_mem _ hr')
                (hltRest r' hr') hg'
            have haNext : aNext = a.drop (r0.offset + 4 - pos) := by
              have := congrArg (List.drop 7) haDrop
              rw [List.drop_drop] at this
              simpa [show r0.offset - 3 - pos + 7 = r0.offset + 4 - pos by omega] using this
            have hsNext : sNext = s.drop (r0.offset + 4 - pos) := by
              have := congrArg (List.drop 7) hsDrop
              rw [List.drop_drop] at this
              simpa [show r0.offset - 3 - pos + 7 = r0.offset + 4 - pos by omega] using this
            have hposR : r0.offset + 4 ≤ r.offset - 2 := hposNext r hrTail hgot
            have hda : aNext.drop (r.offset - 2 - (r0.offset + 4)) = a.drop (r.offset - 2 - pos) := by
              rw [haNext, List.drop_drop]; congr 1; omega
            have hds : sNext.drop (r.offset - 2 - (r0.offset + 4)) = s.drop (r.offset - 2 - pos) := by
              rw [hsNext, List.drop_drop]; congr 1; omega
            have hOrig' : (aNext.drop (r.offset - 2 - (r0.offset + 4))).take 2 = [0xff#8, a2] := by
              rw [hda]; exact hOrig
            obtain ⟨x1, x2, x3, x4, x5, x6, hts, hchk⟩ :=
              ih h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposNext hrTail hOrig'
            rw [hds] at hts
            exact ⟨x1, x2, x3, x4, x5, x6, hts, hchk⟩
        · cases h
      · have h7f : decide (r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3) = false := Bool.eq_false_iff.mpr h7
        rw [h7f] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have h20 : 2 ≤ r0.offset := hgap2 r0 (List.mem_cons_self ..) hg0
        have hpos0 : pos ≤ r0.offset - 2 := hposAll r0 (List.mem_cons_self ..) hg0
        have hnot7 : ¬(r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3) := fun hc => h7 (decide_eq_true hc)
        have hposEq : pos = r0.offset - 2 := by omega
        have h6 : decide (r0.offset ≥ 2 ∧ pos = r0.offset - 2) = true := decide_eq_true ⟨h20, hposEq⟩
        rw [h6] at h; simp only [↓reduceIte] at h
        split at h
        · rename_i a1 a2' a3 a4 a5 a6 aNext s1 s2 s3 s4 s5 s6 sNext
          simp only [Bool.and_eq_true] at h
          rcases List.mem_cons.mp hr with rfl | hrTail
          · have hzero : r.offset - 2 - pos = 0 := by omega
            have ha1Eq : a1 = 0xff#8 := by
              rw [hzero] at hOrig; simp at hOrig; exact hOrig.1
            have ha2Eq : a2' = a2 := by
              rw [hzero] at hOrig; simp at hOrig; exact hOrig.2
            subst ha1Eq; subst ha2Eq
            exact ⟨s1, s2, s3, s4, s5, s6, by rw [hzero]; rfl, h.1⟩
          · have hposNext : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → r0.offset + 4 ≤ r'.offset - 2 := by
              intro r' hr' hg'
              simpa [hw0] using hclearAll r0 (List.mem_cons_self ..) r' (List.mem_cons_of_mem _ hr')
                (hltRest r' hr') hg'
            have hposR : r0.offset + 4 ≤ r.offset - 2 := hposNext r hrTail hgot
            have hOrig' : (aNext.drop (r.offset - 2 - (r0.offset + 4))).take 2 = [0xff#8, a2] := by
              have hda : (a1 :: a2' :: a3 :: a4 :: a5 :: a6 :: aNext).drop (r.offset - 2 - pos) =
                  aNext.drop (r.offset - 2 - (r0.offset + 4)) := by
                have h6off : r.offset - 2 - pos = (r.offset - 2 - (r0.offset + 4)) + 6 := by omega
                rw [h6off, Nat.add_comm, ← List.drop_drop]; rfl
              rw [← hda]; exact hOrig
            obtain ⟨x1, x2, x3, x4, x5, x6, hts, hchk⟩ :=
              ih h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposNext hrTail hOrig'
            have hds : (s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext).drop (r.offset - 2 - pos) =
                sNext.drop (r.offset - 2 - (r0.offset + 4)) := by
              have h6off : r.offset - 2 - pos = (r.offset - 2 - (r0.offset + 4)) + 6 := by omega
              rw [h6off, Nat.add_comm, ← List.drop_drop]; rfl
            rw [← hds] at hts
            exact ⟨x1, x2, x3, x4, x5, x6, hts, hchk⟩
        · cases h
    · have hnt0 := hnoTls r0 (List.mem_cons_self ..)
      have hnotgd : (r0.kind == .tlsgd) = false := beq_false_of_ne hnt0.1
      have hnotld : (r0.kind == .tlsld) = false := beq_false_of_ne hnt0.2
      simp only [hg0, hnotgd, hnotld, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hr with rfl | hrTail
      · simp [hgot] at hg0
      · split at h
        · rename_i hpos0
          split at h
          · rename_i aAt sAt hgap
            obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop hgap
            split at h
            · simp only [Bool.and_eq_true] at h
              have hle0 : pos ≤ r0.offset := of_decide_eq_true hpos0
              have hposNext : ∀ r' ∈ rs, r'.kind.isGotPcRel = true →
                  r0.offset + relocWidth r0.kind ≤ r'.offset - 2 := by
                intro r' hr' hg'
                exact hclearAll r0 (List.mem_cons_self ..) r' (List.mem_cons_of_mem _ hr')
                  (hltRest r' hr') hg'
              have hposR : r0.offset + relocWidth r0.kind ≤ r.offset - 2 := hposNext r hrTail hgot
              have hda : (aAt.drop (relocWidth r0.kind)).drop (r.offset - 2 - (r0.offset + relocWidth r0.kind)) =
                  a.drop (r.offset - 2 - pos) := by
                rw [haDrop, List.drop_drop, List.drop_drop]; congr 1; omega
              have hds : (sAt.drop (relocWidth r0.kind)).drop (r.offset - 2 - (r0.offset + relocWidth r0.kind)) =
                  s.drop (r.offset - 2 - pos) := by
                rw [hsDrop, List.drop_drop, List.drop_drop]; congr 1; omega
              have hOrig' : ((aAt.drop (relocWidth r0.kind)).drop
                  (r.offset - 2 - (r0.offset + relocWidth r0.kind))).take 2 = [0xff#8, a2] := by
                rw [hda]; exact hOrig
              obtain ⟨x1, x2, x3, x4, x5, x6, hts, hchk⟩ :=
                ih h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposNext hrTail hOrig'
              rw [hds] at hts
              exact ⟨x1, x2, x3, x4, x5, x6, hts, hchk⟩
            · cases h
          · cases h
        · cases h

private theorem decode_jmp_got_unrelaxed (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xff#8, 0x25#8, b0, b1, b2, b3] =
      some (.jmpInd (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_jmp_rel32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xe9#8, b0, b1, b2, b3] =
      some (.jmpRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_jmp_addr32_rel32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x67#8, 0xe9#8, b0, b1, b2, b3] =
      some (.jmpRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_call_got_unrelaxed (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xff#8, 0x15#8, b0, b1, b2, b3] =
      some (.callInd (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_call_rel32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xe8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_call_addr32_rel32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x67#8, 0xe8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_eax_rip32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x8b#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rax) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rax_rip32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rax { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem step_jmp_rip_mem64 {cfg : RunCfg} {pc disp target : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpInd (.mem { ripRel := true, disp := disp }), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q target)
      (fun pc' => ⌜pc' = target⌝ ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q target) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := target) (addr := addr) (rb' := rb) (q := q)
      (memBs := AsmCore.leBytes64 target) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = target := mem_read64_of_leBytes64 hRdBs
  have hres : X86.execInstPure (.jmpInd (.mem { ripRel := true, disp := disp })) bs.length s =
      EvalResult.pure (s.setRip target) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOpSize, evalAddr,
      evalEffectiveOffset, OpSize.bytes]
    simp only [↓reduceIte]
    change (match (match (if !(s.mem.canRead addr 8) then none else some (s.mem.read64 addr)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure (s.setRip v)) = _
    rw [hRd8, hVal]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem patchCodeRelocBytes_got_eq {k : X86.Obj.RelocKind} (h : k.isGotPcRel = true)
    (pc target : BitVec 64) (addend : Int) :
    patchCodeRelocBytes k pc target addend = X86.Obj.leBytes32 (X86.Obj.relocWord32 k pc target addend) := by
  cases k <;> simp [X86.Obj.RelocKind.isGotPcRel] at h
  all_goals rfl

/-- Execute a 6-byte `jmp *sym@GOTPCREL(%rip)` (`ff 25 disp32`) at `base + off`
    (`r.offset = off + 2`, `r.addend = -4`), handling unrelaxed GOT loads, `jmpAddr32`
    (`67 e9 disp32`), and `jmpNop` (`e9 disp32 90/66`) uniformly, jumping to
    `pl.codeTargetBase r.target`. -/
private theorem gotSlotFrozen_eq_ptsToU64 (pl : LinkPlacement) (tgt : TargetRef)
    (hdef : pl.isUndefWeakTarget tgt = false) :
    GotSlotFrozen pl tgt = X86.ptsToU64 (pl.gotSlot tgt) .discarded (pl.codeTargetBase tgt) := by
  have hct : pl.codeTargetBase tgt = pl.targetBase tgt := by
    simp [LinkPlacement.codeTargetBase, hdef]
  rw [hct]; rfl

theorem step_got_jmp {cfg : RunCfg} {pl : LinkPlacement} {base : BitVec 64}
    {off : Nat} {r : RelocSite} {s1 s2 s3 s4 s5 s6 : BitVec 8} {rb : X86Regs}
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hgot : r.kind.isGotPcRel = true)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hoff : r.offset = off + 2)
    (hadd : r.addend = -4)
    (hchk : checkGotWindow6 r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
      0xff#8 0x25#8 s1 s2 s3 s4 s5 s6 = true) :
    let pc := base + BitVec.ofNat 64 off
    X86.Reaches cfg pc
      (X86.codeAt pc [s1, s2, s3, s4, s5, s6] ∗ GotSlotFrozen pl r.target ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pl.codeTargetBase r.target⌝ ∗ GotSlotFrozen pl r.target ∗ X86.regsOwn rb) := by
  intro pc
  unfold checkGotWindow6 detectGotRelaxBytes at hchk
  simp only [show (0xff#8 == 0x8b#8) = false from rfl, show (0x25#8 == 0x15#8) = false from rfl,
    Bool.false_and, Bool.and_false, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases haddr32 : (s1 == 0x67#8 && s2 == 0xe9#8) = true
  · rw [ite_eq_left haddr32] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at haddr32
    rcases haddr32 with ⟨rfl, rfl⟩
    simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
      X86.Obj.relocPatchBytes] at hchk
    have hword : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
        X86.Obj.relocWord32 .pc32 (base + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend := by
      rw [hchk.2]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
    have htgt : pc + BitVec.ofNat 64 6 + (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 =
        pl.codeTargetBase r.target := by
      rw [hword, show pc + BitVec.ofNat 64 6 = base + BitVec.ofNat 64 (off + 6) from bv64_add_ofNat base off 6]
      have hpcRel := pcRel_target_eq (k := .pc32) (Or.inl rfl) (base := base)
        (relocOff := r.offset) (nextOff := off + 6) hchk.1
      have hInt : r.addend + ((↑(off + 6) : Int) - (r.offset : Int)) = 0 := by omega
      rw [hInt] at hpcRel; simpa using hpcRel
    have hstep := step_jmp_rel (cfg := cfg) (pc := pc)
      (disp := (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
      (bs := [0x67#8, 0xe9#8, s3, s4, s5, s6]) (rb := rb)
      hext (by simp) (by simp) (decode_jmp_addr32_rel32 s3 s4 s5 s6)
    rw [show ([0x67#8, 0xe9#8, s3, s4, s5, s6] : List (BitVec 8)).length = 6 from rfl, htgt] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
      (X86.Reaches.frame (GotSlotFrozen pl r.target) hstep)
  · rw [ite_eq_right haddr32] at hchk
    by_cases hnop : (s1 == 0xe9#8 && (s6 == 0x90#8 || s6 == 0x66#8)) = true
    · rw [ite_eq_left hnop] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hnop
      rcases hnop with ⟨rfl, _⟩
      simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
        X86.Obj.relocPatchBytes] at hchk
      have hword : X86.Obj.word32OfBytesLE [s2, s3, s4, s5] 0 =
          X86.Obj.relocWord32 .pc32 (base + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (r.addend + 1) := by
        rw [hchk.2]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
      have htgt : pc + BitVec.ofNat 64 5 + (X86.Obj.word32OfBytesLE [s2, s3, s4, s5] 0).signExtend 64 =
          pl.codeTargetBase r.target := by
        rw [hword, show pc + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 (off + 5) from bv64_add_ofNat base off 5]
        have hpcRel := pcRel_target_eq (k := .pc32) (Or.inl rfl) (base := base)
          (relocOff := r.offset) (nextOff := off + 5) hchk.1
        have hInt : r.addend + 1 + ((↑(off + 5) : Int) - (r.offset : Int)) = 0 := by omega
        rw [hInt] at hpcRel; simpa using hpcRel
      have hsub : X86.codeAt pc [0xe9#8, s2, s3, s4, s5, s6] ⊢ X86.codeAt pc [0xe9#8, s2, s3, s4, s5] := by
        simpa [BitVec.add_zero] using
          (ProofLib.X86.Lowering.codeAt_subslice (base := pc) (bs := [0xe9#8, s2, s3, s4, s5, s6])
            (off := 0) (len := 5) (by simp) (by simp))
      have hstep := step_jmp_rel (cfg := cfg) (pc := pc)
        (disp := (X86.Obj.word32OfBytesLE [s2, s3, s4, s5] 0).signExtend 64)
        (bs := [0xe9#8, s2, s3, s4, s5]) (rb := rb)
        hext (by simp) (by simp) (decode_jmp_rel32 s2 s3 s4 s5)
      rw [show ([0xe9#8, s2, s3, s4, s5] : List (BitVec 8)).length = 5 from rfl, htgt] at hstep
      exact X86.Reaches.conseq
        (X86.Entails.trans (X86.sepConj_mono_left _ hsub) (by sep_perm))
        (fun _ => by sep_perm)
        (X86.Reaches.frame (GotSlotFrozen pl r.target) hstep)
    · rw [ite_eq_right hnop] at hchk
      rw [patchCodeRelocBytes_got_eq hgot] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨rfl, rfl⟩, hrange⟩, hdisp⟩
      have hword : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
          X86.Obj.relocWord32 r.kind (base + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend := by
        rw [hdisp]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
      have hgotAddr : pc + BitVec.ofNat 64 6 + (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 =
          pl.gotSlot r.target := by
        rw [hword, show pc + BitVec.ofNat 64 6 = base + BitVec.ofNat 64 (off + 6) from bv64_add_ofNat base off 6]
        have hpcRel := pcRel_target_eq (k := r.kind) (Or.inr (Or.inr hgot)) (base := base)
          (relocOff := r.offset) (nextOff := off + 6) hrange
        have hInt : r.addend + ((↑(off + 6) : Int) - (r.offset : Int)) = 0 := by omega
        rw [hInt] at hpcRel; simpa using hpcRel
      have hstep := step_jmp_rip_mem64 (cfg := cfg) (pc := pc)
        (disp := (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
        (target := pl.codeTargetBase r.target)
        (bs := [0xff#8, 0x25#8, s3, s4, s5, s6]) (rb := rb) (q := .discarded)
        hext (by simp) (by simp) (decode_jmp_got_unrelaxed s3 s4 s5 s6)
      rw [show ([0xff#8, 0x25#8, s3, s4, s5, s6] : List (BitVec 8)).length = 6 from rfl, hgotAddr] at hstep
      rw [gotSlotFrozen_eq_ptsToU64 pl r.target hdef]
      exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- Execute an indirect `call *[rip + disp32]` to a verified `FnSpecAt`. -/
private theorem step_call_got_mem {runCfg : RunCfg} {pc disp gotAddr targetAddr : BitVec 64}
    {bs : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hext : runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.mem { ripRel := true, disp := disp }), bs.length))
    (hGotAddr : pc + BitVec.ofNat 64 bs.length + disp = gotAddr)
    (hGotSlot : ctx ⊢ X86.ptsToU64 gotAddr .discarded targetAddr)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg targetAddr ctx fnSpec) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro nextRip rbEntry
  have h8 : 8 ≤ cap := by omega
  refine X86.Reaches.mono_pre
    (P' := ⌜cap ≤ 2 ^ 64⌝ ∗ (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗
      x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (by
      have hlen := X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap)
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ hlen)))))) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun h264 => ?_
  have hSplit := X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8
  have hDupGot : ctx ⊢ (ctx ∗ X86.ptsToU64 gotAddr .discarded targetAddr) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ hGotSlot)
  have hLen8 : (AsmCore.leBytes64 nextRip).length = 8 := rfl
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗
        X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length) ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (by
      rw [hLen8]
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono hDupGot
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ hSplit)))))) ?_
      unfold X86.ptsToU64; sep_perm) ?_
  have hStep : X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗
        X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length)
      (fun pc' => ⌜pc' = targetAddr⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rbEntry rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip)) := by
    refine X86.Reaches.step_mem_read_write_uninit (nextPc := targetAddr) (readAddr := gotAddr)
      (writeAddr := rb.readReg64 .rsp - 8#64) (rb' := rbEntry)
      (readBs := AsmCore.leBytes64 targetAddr) (bsNew := AsmCore.leBytes64 nextRip)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs hWr => ?_
    subst hrb; subst hrip
    have hRd8 : s.mem.canRead gotAddr 8 = true := hRd
    have hWr8 : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hWr
    have hVal : s.mem.read64 gotAddr = targetAddr := mem_read64_of_leBytes64 hRdBs
    have hres : X86.execInstPure (.callInd (.mem { ripRel := true, disp := disp })) bs.length s =
        EvalResult.pure (((s.writeReg64 .rsp (s.readReg64 .rsp - 8#64)).setMem
          (s.mem.writeBytes (s.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip))).setRip targetAddr) := by
      dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOpSize, writeOpSize,
        evalAddr, evalEffectiveOffset, OpSize.bytes]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpcEq : s.rip + BitVec.ofNat 64 bs.length + disp = gotAddr := hGotAddr
      rw [hpcEq, hRd8, hVal]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hWr8' : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hWr8
      rw [hWr8', X86.mem_write64_eq_writeBytes]; rfl
    dsimp only; rw [hres]
    have hlen8 : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 := by
      rw [AtomSep.Pure.leBytes64_length]; decide
    exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
      fun a => X86.mem_writeBytes_anon _ _ _ a,
      X86.mem_writeBytes_in _ _ _ hlen8,
      fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
      rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc1 => ?_
  refine X86.Reaches.mono_pre
    (P' := ⌜pc1 = targetAddr⌝ ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rbEntry ∗ X86.retSlot (rbEntry.readReg64 .rsp) nextRip ∗
        X86.stackBytes (rbEntry.readReg64 .rsp) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rbEntry)) ∗
      X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr))
    (by
      have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
      have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
        readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
      rw [hRspEntry, hArgsEq]
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_left _ (X86.sepExists_elim fun rbFinal =>
          X86.pure_sepConj_elim_left fun hEq => by
            rw [X86Regs.agreeExcept_zero_iff.mp hEq]; exact X86.Entails.refl _)))) ?_
      unfold X86.retSlot X86.ptsToU64; sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  rw [hpc1]
  have hAlignEntry : X86.rspAlignedEntry (rbEntry.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hAlign hRspGe
  have hCall := hCallee rbEntry nextRip (cap - 8) hAlignEntry hDf (by omega)
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.frame (X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr)) hCall))
  have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
  have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
    readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
  rw [hRspEntry, hArgsEq]
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans
    (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_))
    (X86.bupd_frame_l _ _)
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hRspBack : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
    have hr := hPres.rsp_eq
    rw [hRspEntry, BitVec.sub_add_cancel] at hr
    exact hr
  have hRejoin :
      (X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ⊢
      |==> X86.stackBytes (rb.readReg64 .rsp) cap :=
    X86.retSlot_pop_join h8 h264
  refine X86.Entails.trans (by sep_perm :
    (X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip ∗
      X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
      fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) ⊢
    ((X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
      X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ∗
      (X86.regsOwn rb' ∗
        fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hRejoin) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  exact X86.pure_sepConj_intro_left ⟨hRspBack, hPres⟩ (by sep_perm)

/-- Execute a 6-byte `call *sym@GOTPCREL(%rip)` (`ff 15 disp32`) at `base + off`
    (`r.offset = off + 2`, `r.addend = -4`) to a verified callee `FnSpecAt` at
    `pl.codeTargetBase r.target`, handling unrelaxed GOT calls, `callAddr32` (`67 e8 disp32`),
    and `callNop` (`e8 disp32 90`) uniformly and returning to `base + (off + 6)`. -/
theorem step_got_call {runCfg : RunCfg} {pl : LinkPlacement} {base : BitVec 64}
    {off : Nat} {r : RelocSite} {s1 s2 s3 s4 s5 s6 : BitVec 8}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hext0 : runCfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hext5 : runCfg.prog.externAt? (base + BitVec.ofNat 64 (off + 5)) = none)
    (hgot : r.kind.isGotPcRel = true)
    (hoff : r.offset = off + 2)
    (hadd : r.addend = -4)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hGotSlot : ctx ⊢ GotSlotFrozen pl r.target)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec)
    (hchk : checkGotWindow6 r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
      0xff#8 0x15#8 s1 s2 s3 s4 s5 s6 = true) :
    let pc := base + BitVec.ofNat 64 off
    let nextRip := base + BitVec.ofNat 64 (off + 6)
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc [s1, s2, s3, s4, s5, s6] ∗ ctx ∗ tlsRes fnSpec.tls ∗
        x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro pc nextRip rbEntry
  have hpc6 : pc + BitVec.ofNat 64 6 = nextRip := bv64_add_ofNat base off 6
  unfold checkGotWindow6 detectGotRelaxBytes at hchk
  simp only [show (0xff#8 == 0x8b#8) = false from rfl, Bool.false_and,
    beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases haddr32 : (s1 == 0x67#8 && s2 == 0xe8#8) = true
  · rw [ite_eq_left haddr32] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at haddr32
    rcases haddr32 with ⟨rfl, rfl⟩
    simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
      X86.Obj.relocPatchBytes] at hchk
    have hword : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
        X86.Obj.relocWord32 .pc32 (base + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend := by
      rw [hchk.2]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
    have htgt : pc + BitVec.ofNat 64 6 + (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 =
        pl.codeTargetBase r.target := by
      rw [hword, hpc6]
      have hpcRel := pcRel_target_eq (k := .pc32) (Or.inl rfl) (base := base)
        (relocOff := r.offset) (nextOff := off + 6) hchk.1
      have hInt : r.addend + ((↑(off + 6) : Int) - (r.offset : Int)) = 0 := by omega
      rw [hInt] at hpcRel; simpa using hpcRel
    have hCall := FnSpecAt.call_rel (runCfg := runCfg) (pc := pc)
      (disp := (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
      (bs := [0x67#8, 0xe8#8, s3, s4, s5, s6]) (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
      hext0 (by simp) (by simp) (decode_call_addr32_rel32 s3 s4 s5 s6)
      hNoRsp hAlign hRspGe hDf hCap
      (by rw [show ([0x67#8, 0xe8#8, s3, s4, s5, s6] : List (BitVec 8)).length = 6 from rfl, htgt]; exact hCallee)
    simpa [show ([0x67#8, 0xe8#8, s3, s4, s5, s6] : List (BitVec 8)).length = 6 from rfl, hpc6] using hCall
  · rw [ite_eq_right haddr32] at hchk
    by_cases hnop : (s1 == 0xe8#8 && s6 == 0x90#8) = true
    · rw [ite_eq_left hnop] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hnop
      rcases hnop with ⟨rfl, rfl⟩
      simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
        X86.Obj.relocPatchBytes] at hchk
      have hword : X86.Obj.word32OfBytesLE [s2, s3, s4, s5] 0 =
          X86.Obj.relocWord32 .pc32 (base + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (r.addend + 1) := by
        rw [hchk.2]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
      have hpc5 : pc + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 (off + 5) := bv64_add_ofNat base off 5
      have htgt : pc + BitVec.ofNat 64 5 + (X86.Obj.word32OfBytesLE [s2, s3, s4, s5] 0).signExtend 64 =
          pl.codeTargetBase r.target := by
        rw [hword, hpc5]
        have hpcRel := pcRel_target_eq (k := .pc32) (Or.inl rfl) (base := base)
          (relocOff := r.offset) (nextOff := off + 5) hchk.1
        have hInt : r.addend + 1 + ((↑(off + 5) : Int) - (r.offset : Int)) = 0 := by omega
        rw [hInt] at hpcRel; simpa using hpcRel
      have hSub5 : X86.codeAt pc [0xe8#8, s2, s3, s4, s5, 0x90#8] ⊢ X86.codeAt pc [0xe8#8, s2, s3, s4, s5] := by
        simpa [BitVec.add_zero] using
          (ProofLib.X86.Lowering.codeAt_subslice (base := pc) (bs := [0xe8#8, s2, s3, s4, s5, 0x90#8])
            (off := 0) (len := 5) (by simp) (by simp))
      have hSub1 : X86.codeAt pc [0xe8#8, s2, s3, s4, s5, 0x90#8] ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + 5)) [0x90#8] := by
        simpa [hpc5] using
          (ProofLib.X86.Lowering.codeAt_subslice (base := pc) (bs := [0xe8#8, s2, s3, s4, s5, 0x90#8])
            (off := 5) (len := 1) (by simp) (by simp))
      have hDup : X86.codeAt pc [0xe8#8, s2, s3, s4, s5, 0x90#8] ⊢
          (X86.codeAt pc [0xe8#8, s2, s3, s4, s5] ∗ X86.codeAt (base + BitVec.ofNat 64 (off + 5)) [0x90#8]) :=
        X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono hSub5 hSub1)
      have hCall := FnSpecAt.call_rel (runCfg := runCfg) (pc := pc)
        (disp := (X86.Obj.word32OfBytesLE [s2, s3, s4, s5] 0).signExtend 64)
        (bs := [0xe8#8, s2, s3, s4, s5]) (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
        hext0 (by simp) (by simp) (decode_call_rel32 s2 s3 s4 s5)
        hNoRsp hAlign hRspGe hDf hCap
        (by rw [show ([0xe8#8, s2, s3, s4, s5] : List (BitVec 8)).length = 5 from rfl, htgt]; exact hCallee)
      rw [show ([0xe8#8, s2, s3, s4, s5] : List (BitVec 8)).length = 5 from rfl, hpc5] at hCall
      refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hDup) (by sep_perm)) ?_
      refine X86.Reaches.bind_at (nextPc := base + BitVec.ofNat 64 (off + 5))
        (Q := X86.codeAt (base + BitVec.ofNat 64 (off + 5)) [0x90#8] ∗
          ∃ₛ rb' : X86Regs,
            ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb'))
        (X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
          (X86.Reaches.frame (X86.codeAt (base + BitVec.ofNat 64 (off + 5)) [0x90#8]) hCall)) ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) ∗
          X86.codeAt (base + BitVec.ofNat 64 (off + 5)) [0x90#8])) ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.Reaches.exists_left fun rb' => ?_
      refine X86.Reaches.mono_pre (by sep_perm) ?_
      refine X86.Reaches.pure_left fun hPres => ?_
      have hNop := step_nop1 (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off + 5)) (rb := rb') hext5
      have hpc51 : base + BitVec.ofNat 64 (off + 5) + 1#64 = nextRip := bv64_add_ofNat base (off + 5) 1
      rw [hpc51] at hNop
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
        (X86.Reaches.frame (X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) hNop)
      refine X86.Entails.trans (by sep_perm :
        ((⌜pc' = nextRip⌝ ∗ X86.regsOwn rb') ∗ _) ⊢
        (⌜pc' = nextRip⌝ ∗ (X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')))) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      exact X86.pure_sepConj_intro_left hPres (X86.Entails.refl _)
    · rw [ite_eq_right hnop] at hchk
      rw [patchCodeRelocBytes_got_eq hgot] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨rfl, rfl⟩, hrange⟩, hdisp⟩
      have hword : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
          X86.Obj.relocWord32 r.kind (base + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend := by
        rw [hdisp]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
      have hgotAddr : pc + BitVec.ofNat 64 6 + (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 =
          pl.gotSlot r.target := by
        rw [hword, hpc6]
        have hpcRel := pcRel_target_eq (k := r.kind) (Or.inr (Or.inr hgot)) (base := base)
          (relocOff := r.offset) (nextOff := off + 6) hrange
        have hInt : r.addend + ((↑(off + 6) : Int) - (r.offset : Int)) = 0 := by omega
        rw [hInt] at hpcRel; simpa using hpcRel
      have hCall := step_call_got_mem (runCfg := runCfg) (pc := pc)
        (disp := (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
        (gotAddr := pl.gotSlot r.target) (targetAddr := pl.codeTargetBase r.target)
        (bs := [0xff#8, 0x15#8, s3, s4, s5, s6]) (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
        hext0 (by simp) (by simp) (decode_call_got_unrelaxed s3 s4 s5 s6)
        (by rw [show ([0xff#8, 0x15#8, s3, s4, s5, s6] : List (BitVec 8)).length = 6 from rfl]; exact hgotAddr)
        (by rw [← gotSlotFrozen_eq_ptsToU64 pl r.target hdef]; exact hGotSlot)
        hNoRsp hAlign hRspGe hDf hCap hCallee
      simpa [show ([0xff#8, 0x15#8, s3, s4, s5, s6] : List (BitVec 8)).length = 6 from rfl, hpc6] using hCall

end VerifiedLibraries.RustStdX86.Helpers

end
