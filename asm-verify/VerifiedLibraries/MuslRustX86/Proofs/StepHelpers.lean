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
public import VerifiedLibraries.MuslRustX86.Proofs.Spec
import ProofLib.X86.Sep.Tactics

/-!
# Placement-Generic x86-64 Stepping Helpers (`VerifiedLibraries.MuslRustX86.Proofs.StepHelpers`)

Reusable single-step `X86.Reaches` rules, `CodeAtomLoaded` slice/relocation extractors,
unified `GOTPCREL` 7-byte loader (`step_got_load_reg64`, covering unrelaxed GOT slots and
linker `movToLea`/`movToImm32` relaxations), stack-frame combinators, and flag lemmas for
`VerifiedLibraries/MuslRustX86`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86.Helpers

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.X86.V4 ProofLib.X86.Lowering ProofLib.X86.ABI
open scoped X86.SepNotation

private theorem bv64_and_mask64 (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

private theorem bv64_and_mask32_getLsbD (x : BitVec 64) (i : Nat) :
    (x &&& 0xffffffff#64).getLsbD i = (decide (i < 32) && x.getLsbD i) := by
  have hmask : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  rw [hmask, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  have hall : (BitVec.allOnes 32).getLsbD i = decide (i < 32) := BitVec.getLsbD_allOnes
  rw [hall]
  by_cases hi : i < 32
  · simp [hi, show i < 64 by omega]
  · simp [hi]

private theorem bv32_truncate_zeroExtend (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
  simp [hi]

private theorem bv64_and_mask32_truncate (x : BitVec 64) :
    (x &&& 0xffffffff#64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (x &&& 0xffffffff#64)).getLsbD i = (BitVec.setWidth 32 x).getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, bv64_and_mask32_getLsbD]
  simp [hi]

private theorem bv64_and_mask8_truncate (x : BitVec 64) :
    (x &&& 0xff#64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
  change (BitVec.setWidth 8 (x &&& 0xff#64)).getLsbD i = (BitVec.setWidth 8 x).getLsbD i
  rw [hmask, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, show i < 64 by omega]

/-! ## 1. BitVec, Register, & Byte-Slice Helpers -/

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

theorem bv64_sub_sub_8 (x : BitVec 64) (k : Nat) :
    x - BitVec.ofNat 64 k - 8#64 = x - BitVec.ofNat 64 (k + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv64_toNat_sub_of_le {x : BitVec 64} {k : Nat} (hle : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have hlt := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk]; omega

theorem bv64_shl3_eq_mul8 (x : BitVec 64) : (x <<< 3) = x * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have h8 : 8 % 2 ^ 64 = 8 := by decide
  rw [h8, Nat.shiftLeft_eq]

theorem truncate32_zeroExtend64 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := bv32_truncate_zeroExtend v

theorem truncate32_signExtend64 (v : BitVec 32) :
    (v.signExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.signExtend 64 v)).getLsbD i = v.getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

theorem ofNat64_lt_errThreshold {n : Nat} (hle : n ≤ AsmCore.MAX_RW_COUNT) :
    BitVec.ofNat 64 n < syscallErrThreshold := by
  have hmax : AsmCore.MAX_RW_COUNT = 0x7ffff000 := rfl
  change (BitVec.ofNat 64 n).toNat < (0xfffffffffffff001#64).toNat
  simp only [BitVec.toNat_ofNat]
  omega

theorem bv32_append_eq_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  unfold X86.Obj.word32OfBytesLE
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

theorem slice_word32_take4 {slice : List (BitVec 8)} {off : Nat} (h : off + 4 ≤ slice.length) :
    ∃ b0 b1 b2 b3,
      (slice.drop off).take 4 = [b0, b1, b2, b3] ∧
      X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = X86.Obj.word32OfBytesLE slice off := by
  have hlen4 : ((slice.drop off).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  rcases ht : (slice.drop off).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · cases rest with
    | cons _ _ => simp [ht] at hlen4
    | nil =>
      refine ⟨b0, b1, b2, b3, rfl, ?_⟩
      unfold X86.Obj.word32OfBytesLE
      have hget : ∀ k < 4, slice.getD (off + k) 0#8 = [b0, b1, b2, b3].getD k 0#8 := by
        intro k hk
        have := congrArg (fun l => l.getD k 0#8) ht
        simp only [List.getD, List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop] at this
        exact this
      have g0 := hget 0 (by omega); have g1 := hget 1 (by omega)
      have g2 := hget 2 (by omega); have g3 := hget 3 (by omega)
      simp only [Nat.add_zero] at g0
      rw [g0, g1, g2, g3]

theorem list_take_split {α : Type _} (xs : List α) (off m n : Nat) :
    (xs.drop off).take (m + n) = (xs.drop off).take m ++ (xs.drop (off + m)).take n := by
  rw [List.take_add, List.drop_drop, Nat.add_comm]

theorem codeAt_atom_subslice {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl slice = true)
    {off len : Nat} (hsub : off + len ≤ atom.bytes.length) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) ((slice.drop off).take len) := by
  have hb := codeAtomRealizesSlice_bounds h
  have hlen : slice.length = atom.bytes.length := hb.1
  have h264 : slice.length ≤ 2 ^ 64 := by
    have : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 48 := hb.2.2
    omega
  exact ProofLib.X86.Lowering.codeAt_subslice (by omega) h264

theorem codeAt_subslice_eq {base : BitVec 64} {bs sub : List (BitVec 8)}
    {off len : Nat} (hsub : off + len ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64)
    (heq : (bs.drop off).take len = sub) :
    X86.codeAt base bs ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact ProofLib.X86.Lowering.codeAt_subslice hsub h264

theorem codeAt_atom_noReloc_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice sub : List (BitVec 8)} (hreal : codeAtomRealizesSlice atom pl slice = true)
    {off len : Nat} (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact codeAt_atom_slice_of_noReloc hreal hno hoff

/-! ## 2. `Reaches` & Stack-Frame Combinators -/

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

theorem step_with_code {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C P Q R : X86.SepProp} [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)) :
    X86.Reaches cfg pc (C ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ C ∗ Q) := by
  have hdup : C ⊢ (C ∗ P) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C)) (X86.sepConj_mono_right _ hcode)
  refine X86.Reaches.conseq ?_ (fun _ => by sep_perm) (X86.Reaches.frame C hstep)
  exact X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)

theorem step_bind {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C P Q R F Pre : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (C ∗ R ∗ F))
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc Pre post := by
  refine X86.Reaches.bind_at ?_ hcont
  refine X86.Reaches.conseq (X86.Entails.trans hpre (by sep_perm)) (fun _ => by sep_perm)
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

theorem reaches_of_codeAtomLoaded {cfg : RunCfg} {pc : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ slice : List (BitVec 8), codeAtomRealizesSlice atom pl slice = true →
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

theorem reaches_stackBytes_cap {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : cap ≤ 2 ^ 64 → X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post) :
    X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.extract_pers (X86.stackBytes_length_le rsp cap))) ?_
  rw [X86.sepConj_assoc]
  exact X86.reaches_pure_elim h

theorem reaches_stackBytes_bounds {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : cap ≤ rsp.toNat → cap ≤ 2 ^ 64 → X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post) :
    X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.extract_pers (stackBytes_cap_le_rsp rsp cap))) ?_
  rw [X86.sepConj_assoc]
  exact X86.reaches_pure_elim fun hb => h hb.1 hb.2

theorem split_stackBytes_pre {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hk : X86.Reaches cfg pc ((X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗ R) post) :
    X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post :=
  X86.Reaches.mono_pre (X86.sepConj_mono_left _ (by rw [X86.stackBytes_split_eq h8 h264]; exact X86.Entails.rfl)) hk

theorem reclaim_pushed_slot {cfg : RunCfg} {pc rsp v : BitVec 64} {cap : Nat}
    {P F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hpre : P ⊢ (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToU64 (rsp - 8#64) .full v) ∗ F)
    (hk : X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ F) post) :
    X86.Reaches cfg pc P post := by
  refine X86.Reaches.bupd_left ?_ hk
  refine X86.Entails.trans hpre ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.retSlot_pop_join (rsp := rsp) (retAddr := v) h8 h264)) ?_
  exact X86.bupd_frame_r _ _

theorem join_uninit_slot {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {P F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hpre : P ⊢ (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗ F)
    (hk : X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ F) post) :
    X86.Reaches cfg pc P post := by
  refine X86.Reaches.mono_pre (X86.Entails.trans hpre ?_) hk
  rw [← X86.stackBytes_split_eq h8 h264]
  exact X86.Entails.rfl

theorem dup_pers_pre {cfg : RunCfg} {pc : BitVec 64} {P Q R : X86.SepProp} [X86.SepPersistent Q]
    {post : BitVec 64 → X86.SepProp}
    (hpre : P ⊢ Q ∗ R)
    (hk : X86.Reaches cfg pc (Q ∗ Q ∗ R) post) :
    X86.Reaches cfg pc P post := by
  rw [← X86.pers_dup_left Q R] at hk
  exact X86.Reaches.mono_pre hpre hk

theorem elim_sepForall_pure_wand {α : Type} {P : α → Prop} {Q : α → X86.SepProp} (a : α) (hp : P a) :
    (∀ₛ x : α, ⌜P x⌝ -∗ Q x) ⊢ Q a := by
  refine X86.Entails.trans (X86.sepForall_elim _ a) ?_
  refine X86.Entails.trans (by sep_perm : (⌜P a⌝ -∗ Q a) ⊢ ((⌜P a⌝ -∗ Q a) ∗ X86.emp)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.pure_intro hp)) ?_
  exact X86.sepImp_mp _ _

theorem reaches_bind_exists_pure {cfg : RunCfg} {pc pcNext : BitVec 64} {α : Type}
    {P0 F : X86.SepProp} {p : α → Prop} {Q : α → X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hstep : X86.Reaches cfg pc P0 (fun pc' => ⌜pc' = pcNext⌝ ∗ (∃ₛ x : α, ⌜p x⌝ ∗ Q x) ∗ F))
    (hk : ∀ x : α, p x → X86.Reaches cfg pcNext (Q x ∗ F) post) :
    X86.Reaches cfg pc P0 post := by
  refine X86.Reaches.bind_at hstep ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun x => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜p x⌝ ∗ (Q x ∗ F))) ?_
  exact X86.reaches_pure_elim (hk x)

/-! ## 3. Parametric Decode Lemmas -/

theorem decode_callRel_5 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xE8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_jmpRel_5 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xE9#8, b0, b1, b2, b3] =
      some (.jmpRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rax_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8D#8, 0x05#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rax { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rcx_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8D#8, 0x0D#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rcx { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rdx_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8D#8, 0x15#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rdx { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rbx_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8D#8, 0x1D#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rbx { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rbp_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8D#8, 0x2D#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rbp { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rsi_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8D#8, 0x35#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rsi { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rdi_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8D#8, 0x3D#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rdi { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_r8_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4C#8, 0x8D#8, 0x05#8, b0, b1, b2, b3] =
      some (.lea .Q64 .r8 { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rax_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8B#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rax) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rcx_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8B#8, 0x0D#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rcx) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rbx_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8B#8, 0x1D#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rbx) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rbp_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8B#8, 0x2D#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rbp) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rdi_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8B#8, 0x3D#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rdi) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_r8_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4C#8, 0x8B#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .r8) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rcx_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xC7#8, 0xC1#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rcx) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rbx_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xC7#8, 0xC3#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rbx) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rbp_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xC7#8, 0xC5#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rbp) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_rdi_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xC7#8, 0xC7#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rdi) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_r8_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x49#8, 0xC7#8, 0xC0#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .r8) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_movsbl_ecx_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x0F#8, 0xBE#8, 0x0D#8, b0, b1, b2, b3] =
      some (.movsx .D32 .B8 .rcx (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_movsbq_r12_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4C#8, 0x0F#8, 0xBE#8, 0x25#8, b0, b1, b2, b3] =
      some (.movsx .Q64 .B8 .r12 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 8) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_mem8_imm_rip (b0 b1 b2 b3 imm : BitVec 8) :
    X86.decode [0xC6#8, 0x05#8, b0, b1, b2, b3, imm] =
      some (.mov .B8 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 })
        (.imm (imm.zeroExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

/-! ## 4. Core Single-Step `X86.Reaches` Rules -/

private theorem le_pow64_of_le16 {n : Nat} (h : n ≤ 16) : n ≤ 2 ^ 64 :=
  Nat.le_trans h (by decide)

private theorem read32_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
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

private theorem read64_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64}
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

private theorem elim_agreeExcept_zero {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbF⌝ ∗ regsOwn rbF) ∗ Q) ⊢
      (P ∗ regsOwn rb ∗ Q) :=
  sepConj_mono_right _ (sepConj_mono_left _ (sepExists_elim fun _ =>
    pure_sepConj_elim_left fun hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact Entails.rfl))

theorem step_mov_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 src))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov64_eq {cfg : RunCfg} {pc pcNext val : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb rb' : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length))
    (hpc : pc + BitVec.ofNat 64 bs.length = pcNext)
    (hval : rb.readReg64 src = val) (hrb : rb' = rb.writeReg64 dst val) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pcNext⌝ ∗ X86.regsOwn rb') := by
  subst hpc; subst hrb; rw [← hval]
  exact step_mov_reg64_reg64 hext hpos hle15 hdec

theorem step_mov_reg32_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 32).zeroExtend 64))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv32_truncate_zeroExtend]; rfl

theorem step_mov_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst ((imm.truncate 32).zeroExtend 64))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.writeRegSize, opSizeMask]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv64_and_mask32_truncate]; rfl

theorem step_mov_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.imm imm), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst imm)) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.writeRegSize, opSizeMask]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv64_and_mask64]; rfl

theorem step_movsxd_reg64_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsxd .Q64 dst (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 32).signExtend 64))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, CpuState.writeRegSize]
  have hcond : (OpSize.Q64 == OpSize.W16) = false := rfl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, sext64]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv32_truncate_zeroExtend]; rfl

theorem step_xor_reg32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .D32 0#64 rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            ((rb.writeReg64 r 0#64).setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hxor : ((s.readReg32 r).zeroExtend 64 ^^^ (s.readReg32 r).zeroExtend 64) &&& opSizeMask .D32 = 0#64 := by
    rw [BitVec.xor_self]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  rw [hxor]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_xor_reg64_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .Q64 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .Q64 0#64 rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            ((rb.writeReg64 r 0#64).setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hxor : (s.readReg64 r ^^^ s.readReg64 r) &&& opSizeMask .Q64 = 0#64 := by
    rw [BitVec.xor_self]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  rw [hxor]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_and_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .Q64 (.reg r) (.imm imm), bs.length)) :
    let res := rb.readReg64 r &&& imm
    let rf := (computeLogicFlags .Q64 res rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            ((rb.writeReg64 r res).setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro res rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64, bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_add_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg r) (.imm imm), bs.length)) :
    let res := rb.readReg64 r + imm
    let rf := (computeAdd .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeAdd .Q64 (s.readReg64 r) imm false s.rflags.df).1 = res := by
    unfold computeAdd opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq
    simp [res, BitVec.toNat_add]; rfl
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
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeSub .Q64 (s.readReg64 r) imm false s.rflags.df).1 = res := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64, res]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 r (computeSub .Q64 (s.readReg64 r) imm false s.rflags.df).1).setRFlags
    (computeSub .Q64 (s.readReg64 r) imm false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres]; rfl

theorem step_cmp_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg r) (.imm imm), bs.length)) :
    let rf := (computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  rw [bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {lhs rhs : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg lhs) (.reg rhs), bs.length)) :
    let rf := (computeSub .Q64 (rb.readReg64 lhs) (rb.readReg64 rhs) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_reg32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .D32 (.reg r) (.reg r), bs.length)) :
    let v := ((rb.readReg64 r).truncate 32).zeroExtend 64
    let rf := (computeLogicFlags .D32 v rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro v rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hand : ((s.readReg32 r).zeroExtend 64 &&& (s.readReg32 r).zeroExtend 64) &&& opSizeMask .D32 =
      (s.readReg32 r).zeroExtend 64 := by
    rw [BitVec.and_self, opSizeMask]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [bv64_and_mask32_getLsbD]
    change (decide (i < 32) && (BitVec.setWidth 64 (s.readReg32 r)).getLsbD i) =
      (BitVec.setWidth 64 (s.readReg32 r)).getLsbD i
    rw [BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · have hfalse : (s.readReg32 r).getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (s.readReg32 r).isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h32, hfalse]
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize]
  rw [hand]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_reg64_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .Q64 (rb.readReg64 r) rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hand : (s.readReg64 r &&& s.readReg64 r) &&& opSizeMask .Q64 = s.readReg64 r := by
    rw [BitVec.and_self]; exact bv64_and_mask64 _
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize]
  rw [hand]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_neg_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .neg .D32 (.reg r), bs.length)) :
    let a := ((rb.readReg64 r).truncate 32).zeroExtend 64
    let res := (0#32 - (rb.readReg64 r).truncate 32).zeroExtend 64
    let rf := (computeSub .D32 0#64 a false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro a res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have haM : a &&& 0xffffffff#64 = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [bv64_and_mask32_getLsbD]
    change (decide (i < 32) && (BitVec.setWidth 64 ((X86Regs.ofState s).readReg64 r |>.truncate 32)).getLsbD i) =
      (BitVec.setWidth 64 ((X86Regs.ofState s).readReg64 r |>.truncate 32)).getLsbD i
    rw [BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32 <;> simp [h32, hi]
  have hres32 : ((computeSub .D32 0#64 a false s.rflags.df).1).truncate 32 =
      0#32 - ((X86Regs.ofState s).readReg64 r).truncate 32 := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, haM]
    have h0 : (0#64 &&& 0xffffffff#64 : BitVec 64) = 0#64 := rfl
    rw [h0, bv64_and_mask32_truncate]
    apply BitVec.eq_of_toNat_eq
    change ((0#64 - BitVec.setWidth 64 (((X86Regs.ofState s).readReg64 r).truncate 32)).toNat % 2 ^ 32) =
      (0#32 - ((X86Regs.ofState s).readReg64 r).truncate 32).toNat
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg32 r (((computeSub .D32 0#64 a false s.rflags.df).1).truncate 32)).setRFlags
    (computeSub .D32 0#64 a false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres32]; rfl

theorem step_lea_baseDisp {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst (baseDispAddr base disp), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 base + disp))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, baseDispAddr,
    CpuState.writeRegSize]
  simp only [BitVec.add_zero]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_lea_sib8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.lea .Q64 dst { base := some base, index := some (idx, .s8), disp := disp }, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 base + (rb.readReg64 idx <<< 3) + disp))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, Scale.shift,
    CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_lea_rip {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { ripRel := true, disp := disp }, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (pc + BitVec.ofNat 64 bs.length + disp))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jmp_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpRel disp, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length + disp⌝ ∗ regsOwn rb) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jmp_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpInd (.reg r), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = rb.readReg64 r⌝ ∗ regsOwn rb) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jcc_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length)) :
    let nextPc :=
      if evalCond cc rb.rflags then pc + BitVec.ofNat 64 bs.length + disp
      else pc + BitVec.ofNat 64 bs.length
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb) := by
  intro nextPc
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_call_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.reg r), bs.length)) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let newRsp := rb.readReg64 .rsp - 8#64
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = rb.readReg64 r⌝ ∗
        regsOwn (rb.writeReg64 .rsp newRsp) ∗ ptsToU64 newRsp .full nextRip) := by
  intro nextRip newRsp
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := rb.readReg64 r)
      (addr := newRsp) (rb' := rb.writeReg64 .rsp newRsp) (bsNew := AsmCore.leBytes64 nextRip)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite newRsp 8 = true := hcw
  have hres : X86.execInstPure (.callInd (.reg r)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes newRsp (AsmCore.leBytes64 nextRip))).writeReg64
        .rsp newRsp).setRip (s.readReg64 r)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, writeOpSize, OpSize.bytes]
    have hcw8' : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hcw8
    rw [hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_push_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.push .Q64 (.imm imm), bs.length)) :
    let newRsp := rb.readReg64 .rsp - 8#64
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 .rsp newRsp) ∗ ptsToU64 newRsp .full imm) := by
  intro newRsp
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := newRsp) (rb' := rb.writeReg64 .rsp newRsp) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite newRsp 8 = true := hcw
  have hres : X86.execInstPure (.push .Q64 (.imm imm)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes newRsp (AsmCore.leBytes64 imm))).writeReg64
        .rsp newRsp).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeOpSize, OpSize.bytes, opSizeMask]
    have hcw8' : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hcw8
    rw [bv64_and_mask64, hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg64_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst v) ∗ ptsToU64 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    change (match (match (if !(s.mem.canRead addr 8) then none else some (s.mem.read64 addr)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    rw [hcr8, hr64]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg64_rip_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem { ripRel := true, disp := disp }), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst v) ∗ ptsToU64 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem { ripRel := true, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (match (match (if !(s.mem.canRead addr 8) then none else some (s.mem.read64 addr)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    rw [hcr8, hr64]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg32_mem32 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗ ptsToU32 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.zeroExtend 64)) (q := q)
      (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr32 : s.mem.read32 addr = v := read32_of_leBytes hbytes
  have hcr4 : s.mem.canRead addr 4 = true := hcr
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg32 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcr4' : s.mem.canRead (s.readReg64 base + disp) 4 = true := hcr4
    have hr32' : s.mem.read32 (s.readReg64 base + disp) = v := hr32
    rw [hcr4', hr32']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv32_truncate_zeroExtend]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_movsbl_rip {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {q : Dfrac} {b : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsx .D32 .B8 dst (.mem { ripRel := true, disp := disp }), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr q [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst ((b.signExtend 32).zeroExtend 64)) ∗ ptsTo addr q [b]) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst ((b.signExtend 32).zeroExtend 64)) (q := q)
      (memBs := [b]) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr8 : s.mem.read8 addr = b := by simpa using hbytes 0 (by simp)
  have hcr1 : s.mem.canRead addr 1 = true := hcr
  have hsext : (sext64 .B8 (b.zeroExtend 64)).truncate 32 = b.signExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold sext64
    change (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 8 (BitVec.setWidth 64 b)))).getLsbD i =
      (BitVec.signExtend 32 b).getLsbD i
    have h8 : BitVec.setWidth 8 (BitVec.setWidth 64 b) = b := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
    rw [h8, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
    simp [hi, show i < 64 by omega]
  have hres : X86.execInstPure (.movsx .D32 .B8 dst (.mem { ripRel := true, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg32 dst (b.signExtend 32)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      readOpSize, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcr1' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 1 = true := hcr1
    have hr8' : s.mem.read8 (s.rip + BitVec.ofNat 64 bs.length + disp) = b := hr8
    rw [hcr1', hr8']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsext]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_movsbq_rip {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {q : Dfrac} {b : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsx .Q64 .B8 dst (.mem { ripRel := true, disp := disp }), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr q [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (b.signExtend 64)) ∗ ptsTo addr q [b]) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (b.signExtend 64)) (q := q)
      (memBs := [b]) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr8 : s.mem.read8 addr = b := by simpa using hbytes 0 (by simp)
  have hcr1 : s.mem.canRead addr 1 = true := hcr
  have hsext : sext64 .B8 (b.zeroExtend 64) = b.signExtend 64 := by
    unfold sext64
    have h8 : (b.zeroExtend 64).truncate 8 = b := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
    rw [h8]
  have hres : X86.execInstPure (.movsx .Q64 .B8 dst (.mem { ripRel := true, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (b.signExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      readOpSize, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcr1' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 1 = true := hcr1
    have hr8' : s.mem.read8 (s.rip + BitVec.ofNat 64 bs.length + disp) = b := hr8
    rw [hcr1', hr8']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsext]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_reg64_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let val := rb.readReg64 src
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU64 addr .full val) := by
  intro addr val
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 val)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 val))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcw8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcw8
    rw [hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 val).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_reg64_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs} {vOld : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let val := rb.readReg64 src
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU64 addr .full val) := by
  intro addr val
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes64 vOld) (bsNew := AsmCore.leBytes64 val)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AtomSep.Pure.leBytes64_length])
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 val))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcw8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcw8
    rw [hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 val).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem32_reg32_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs} {vOld : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let vNew := (rb.readReg64 src).truncate 32
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU32 addr .full vNew) := by
  intro addr vNew
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes32 vOld)
      (bsNew := AsmCore.leBytes32 vNew) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AtomSep.Pure.leBytes32_length])
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 vNew))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcw4' : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hcw4
    rw [hcw4', bv32_truncate_zeroExtend, mem_write32_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 vNew).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [AtomSep.Pure.leBytes32_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem32_imm_ptsTo {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {vOld : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let vNew := imm.truncate 32
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU32 addr .full vNew) := by
  intro addr vNew
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes32 vOld)
      (bsNew := AsmCore.leBytes32 vNew) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AtomSep.Pure.leBytes32_length])
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 vNew))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, opSizeMask, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcw4' : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hcw4
    rw [hcw4', bv64_and_mask32_truncate, mem_write32_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 vNew).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [AtomSep.Pure.leBytes32_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem8_imm_rip_ptsTo {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {rb : X86Regs} {bOld : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { ripRel := true, disp := disp }) (.imm imm), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let bNew := imm.truncate 8
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr .full [bOld])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsTo addr .full [bNew]) := by
  intro addr bNew
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := [bOld]) (bsNew := [bNew])
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw1 : s.mem.canWrite addr 1 = true := hcw
  have hres : X86.execInstPure (.mov .B8 (.mem { ripRel := true, disp := disp }) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr [bNew])).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, writeOpSize, opSizeMask, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcw1' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 1 = true := hcw1
    rw [hcw1']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv64_and_mask8_truncate]
    have hwb : s.mem.writeBytes addr [bNew] = s.mem.write8 addr bNew := by
      simp [AsmCore.Mem.writeBytes]
    rw [hwb]
  dsimp only; rw [hres]
  have hlen1 : ([bNew] : List (BitVec 8)).length ≤ 2 ^ 64 := le_pow64_of_le16 (by simp)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen1,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen1 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Single-step rule for `movq %fs:0x0, %rax` (`64 48 8b 04 25 00 00 00 00`). -/
theorem step_mov_rax_fs0 {cfg : RunCfg} {pc fsVal v : BitVec 64} {rb : X86Regs}
    {dqFs q : Dfrac} (hext : cfg.prog.externAt? pc = none) :
    let bs : List (BitVec 8) := [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ fsBaseOwnAt dqFs fsVal ∗ ptsToU64 fsVal q v)
      (fun pc' => ⌜pc' = pc + 9#64⌝ ∗
        regsOwn (rb.writeReg64 .rax v) ∗ fsBaseOwnAt dqFs fsVal ∗ ptsToU64 fsVal q v) := by
  intro bs
  have hdec : X86.decode bs = some (.mov .Q64 (.reg .rax) (.mem { seg := .fs, disp := 0#64 }), 9) := by
    decide
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_fs_read (nextPc := pc + 9#64) (addr := fsVal) (fsVal := fsVal)
      (rb' := rb.writeReg64 .rax v) (dqFs := dqFs) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) hdec fun s hrun hrip hrb hfs hcr hbytes => ?_)
  subst hrb; subst hrip; subst hfs
  have hr64 : s.mem.read64 s.fsBase = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead s.fsBase 8 = true := hcr
  have hres : X86.execInstPure (.mov .Q64 (.reg .rax) (.mem { seg := .fs, disp := 0#64 })) bs.length s =
      EvalResult.pure ((s.writeReg64 .rax v).setRip (s.rip + 9#64)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    change (match (match (if !(s.mem.canRead s.fsBase 8) then none else some (s.mem.read64 s.fsBase)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 .rax v).setRip (s.rip + 9#64))) = _
    rw [hcr8, hr64]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Unified 7-Byte `GOTPCREL` Load Rule (`step_got_load_reg64`) -/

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

/-- Extract the exact 7-byte `checkGotWindow7` check for a `GOTPCREL` site from
    `codeAtomRealizesBytes` when all relocations in `rs` are strictly sorted, non-TLS, and every
    GOT relocation has at least 3 bytes of clearance from `pos` and from any preceding relocation. -/
theorem codeAtomRealizesBytes_got7 {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    (hsorted : rs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap7 : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset)
    (hclearAll : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 3)
    (hposAll : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → pos ≤ r'.offset - 3)
    {r : RelocSite} (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true) :
    ∃ a0 a1 a2 s0 s1 s2 s3 s4 s5 s6,
      (a.drop (r.offset - 3 - pos)).take 3 = [a0, a1, a2] ∧
      (s.drop (r.offset - 3 - pos)).take 7 = [s0, s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow7 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 = true := by
  induction rs generalizing pos a s with
  | nil => cases hr
  | cons r0 rs ih =>
    rcases List.pairwise_cons.mp hsorted with ⟨hltRest, hsortedTail⟩
    have hnoTlsTail : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
      fun r' hr' => hnoTls r' (List.mem_cons_of_mem _ hr')
    have hgapTail : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset :=
      fun r' hr' => hgap7 r' (List.mem_cons_of_mem _ hr')
    have hclearTail : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
        r1.offset + relocWidth r1.kind ≤ r2.offset - 3 :=
      fun r1 hr1 r2 hr2 => hclearAll r1 (List.mem_cons_of_mem _ hr1) r2 (List.mem_cons_of_mem _ hr2)
    unfold codeAtomRealizesBytes at h
    by_cases hg0 : r0.kind.isGotPcRel = true
    · simp only [hg0, ↓reduceIte] at h
      have h30 : 3 ≤ r0.offset := hgap7 r0 (List.mem_cons_self ..) hg0
      have hpos0 : pos ≤ r0.offset - 3 := hposAll r0 (List.mem_cons_self ..) hg0
      have hcond : decide (r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3) = true :=
        decide_eq_true ⟨h30, hpos0⟩
      rw [hcond] at h; simp only [↓reduceIte] at h
      split at h
      · rename_i a0 a1 a2 _ _ _ _ aNext s0 s1 s2 s3 s4 s5 s6 sNext hgap
        obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop hgap
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hr with rfl | hrTail
        · refine ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, ?_, ?_, h.1⟩
          · rw [← haDrop]; rfl
          · rw [← hsDrop]; rfl
        · have hw0 : relocWidth r0.kind = 4 := by
            cases hk : r0.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hg0
            all_goals rfl
          have hposNext : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → r0.offset + 4 ≤ r'.offset - 3 := by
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
          obtain ⟨x0, x1, x2, y0, y1, y2, y3, y4, y5, y6, hta, hts, hchk⟩ :=
            ih h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposNext hrTail
          have hposR : r0.offset + 4 ≤ r.offset - 3 := hposNext r hrTail hgot
          have hda : aNext.drop (r.offset - 3 - (r0.offset + 4)) = a.drop (r.offset - 3 - pos) := by
            rw [haNext, List.drop_drop]; congr 1; omega
          have hds : sNext.drop (r.offset - 3 - (r0.offset + 4)) = s.drop (r.offset - 3 - pos) := by
            rw [hsNext, List.drop_drop]; congr 1; omega
          rw [hda] at hta; rw [hds] at hts
          exact ⟨x0, x1, x2, y0, y1, y2, y3, y4, y5, y6, hta, hts, hchk⟩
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
              obtain ⟨x0, x1, x2, y0, y1, y2, y3, y4, y5, y6, hta, hts, hchk⟩ :=
                ih h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposNext hrTail
              have hposR : r0.offset + relocWidth r0.kind ≤ r.offset - 3 := hposNext r hrTail hgot
              have hda : (aAt.drop (relocWidth r0.kind)).drop (r.offset - 3 - (r0.offset + relocWidth r0.kind)) =
                  a.drop (r.offset - 3 - pos) := by
                rw [haDrop, List.drop_drop, List.drop_drop]; congr 1; omega
              have hds : (sAt.drop (relocWidth r0.kind)).drop (r.offset - 3 - (r0.offset + relocWidth r0.kind)) =
                  s.drop (r.offset - 3 - pos) := by
                rw [hsDrop, List.drop_drop, List.drop_drop]; congr 1; omega
              rw [hda] at hta; rw [hds] at hts
              exact ⟨x0, x1, x2, y0, y1, y2, y3, y4, y5, y6, hta, hts, hchk⟩
            · cases h
          · cases h
        · cases h

/-- Execute a 7-byte `movq sym@GOTPCREL(%rip), %dst` instruction at `pc = base + off`
    (`r.offset = off + 3`, `r.addend = -4`, `r.kind = .gotpcrel`) given `checkGotWindow7 = true`
    and persistent `GotSlotFrozen pl r.target`. Handles unrelaxed GOT loads, `mov -> lea`,
    and `mov -> mov $imm32` uniformly, setting `dst := pl.codeTargetBase r.target`. -/
theorem step_got_load_reg64 {cfg : RunCfg} {pl : LinkPlacement} {base : BitVec 64}
    {off : Nat} {r : RelocSite} {a0 a2 s0 s1 s2 s3 s4 s5 s6 : BitVec 8}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hgot : r.kind.isGotPcRel = true)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hoff : r.offset = off + 3)
    (hadd : r.addend = -4)
    (hrexMask : ((a0 &&& 0xF0#8) == 0x40#8) = true)
    (hmod : (a2 &&& 0xC7#8) = 0x05#8)
    (hdecLea : ∀ b0 b1 b2 b3, X86.decode [a0, 0x8D#8, a2, b0, b1, b2, b3] =
      some (.lea .Q64 dst { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7))
    (hdecMov : ∀ b0 b1 b2 b3, X86.decode [a0, 0x8B#8, a2, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg dst) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7))
    (hdecImm : ∀ b0 b1 b2 b3, X86.decode [expectedMovImmRex a0, 0xC7#8, 0xC0#8 ||| ((a2 >>> 3) &&& 0x07#8), b0, b1, b2, b3] =
      some (.mov .Q64 (.reg dst) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7))
    (hchk : checkGotWindow7 r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
      a0 0x8B#8 a2 s0 s1 s2 s3 s4 s5 s6 = true) :
    let pc := base + BitVec.ofNat 64 off
    let pcNext := base + BitVec.ofNat 64 (off + 7)
    Reaches cfg pc
      (codeAt pc [s0, s1, s2, s3, s4, s5, s6] ∗ GotSlotFrozen pl r.target ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pcNext⌝ ∗
        GotSlotFrozen pl r.target ∗ regsOwn (rb.writeReg64 dst (pl.codeTargetBase r.target))) := by
  intro pc pcNext
  have hpcNext : pc + BitVec.ofNat 64 7 = pcNext := bv64_add_ofNat base off 7
  have hcondOrig : ((0x8B#8 == 0x8B#8) && ((a2 &&& 0xC7#8) == 0x05#8)) = true := by
    simp [hmod]
  unfold checkGotWindow7 at hchk
  unfold detectGotRelaxBytes at hchk
  simp only [hcondOrig, ↓reduceIte] at hchk
  by_cases hlea : (s1 == 0x8D#8 && s2 == a2) = true
  · -- Case 1: linker relaxed `mov` → `lea`
    simp only [hlea, ↓reduceIte, gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hlea
    rcases hchk with ⟨hs0, hrange, hdisp⟩
    rcases hlea with ⟨hs1, hs2⟩
    have hdec := hdecLea s3 s4 s5 s6
    have hword : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
        X86.Obj.relocWord32 .pc32 (base + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend := by
      rw [hdisp]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
    have htgt : pc + BitVec.ofNat 64 7 +
        (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 =
        pl.codeTargetBase r.target := by
      rw [hpcNext, hword]
      have hpcRel := pcRel_target_eq (k := .pc32) (Or.inl rfl) (base := base)
        (relocOff := r.offset) (nextOff := off + 7) hrange
      have hInt : r.addend + ((↑(off + 7) : Int) - (r.offset : Int)) = 0 := by omega
      rw [hInt] at hpcRel
      simpa [BitVec.add_zero] using hpcRel
    have hs := step_lea_rip (cfg := cfg) (pc := pc)
      (disp := (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
      (bs := [a0, 0x8D#8, a2, s3, s4, s5, s6]) (dst := dst) (rb := rb)
      hext (by simp) (by simp) hdec
    dsimp only [List.length_cons, List.length_nil] at hs
    rw [htgt, hpcNext] at hs
    rw [hs0, hs1, hs2]
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
      (X86.Reaches.frame (GotSlotFrozen pl r.target) hs)
  · rw [ite_eq_right hlea] at hchk
    by_cases himm : (s1 == 0xC7#8) = true
    · -- Case 2: linker relaxed `mov` → `mov $imm32, %dst`
      rw [ite_eq_left himm] at hchk
      have hs1 : s1 = 0xC7#8 := beq_iff_eq.mp himm
      by_cases hmod2 : (s2 == (0xC0#8 ||| ((a2 >>> 3) &&& 0x07#8))) = true
      · rw [ite_eq_left hmod2] at hchk
        have hs2 : s2 = (0xC0#8 ||| ((a2 >>> 3) &&& 0x07#8)) := beq_iff_eq.mp hmod2
        simp only [hrexMask, ↓reduceIte] at hchk
        by_cases hs0 : (s0 == expectedMovImmRex a0) = true
        · rw [ite_eq_left hs0] at hchk
          have hs0' : s0 = expectedMovImmRex a0 := beq_iff_eq.mp hs0
          simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨hrange, himmBytes⟩
          have hdec := hdecImm s3 s4 s5 s6
          have hword : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
              X86.Obj.relocWord32 .abs32s (base + BitVec.ofNat 64 r.offset)
                (pl.codeTargetBase r.target) (r.addend + 4) := by
            rw [himmBytes]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
          have hval : (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 =
              pl.codeTargetBase r.target := by
            rw [hword]
            have ha := signExtend64_relocWord32_abs32s hrange
            simpa [hadd, BitVec.add_zero] using ha
          have hs := step_mov_reg64_imm (cfg := cfg) (pc := pc)
            (imm := (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
            (bs := [expectedMovImmRex a0, 0xC7#8, 0xC0#8 ||| ((a2 >>> 3) &&& 0x07#8), s3, s4, s5, s6])
            (dst := dst) (rb := rb) hext (by simp) (by simp) hdec
          dsimp only [List.length_cons, List.length_nil] at hs
          rw [hval, hpcNext] at hs
          rw [hs0', hs1, hs2]
          exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
            (X86.Reaches.frame (GotSlotFrozen pl r.target) hs)
        · rw [ite_eq_right hs0] at hchk
          simp [hs1] at hchk
      · rw [ite_eq_right hmod2] at hchk
        simp [hs1] at hchk
    · -- Case 3: unrelaxed GOT slot load
      rw [ite_eq_right himm] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hrange⟩, hdisp⟩
      have hdec := hdecMov s3 s4 s5 s6
      have hpatch : patchCodeRelocBytes r.kind (base + BitVec.ofNat 64 r.offset)
          (pl.gotSlot r.target) r.addend =
          X86.Obj.leBytes32 (X86.Obj.relocWord32 r.kind (base + BitVec.ofNat 64 r.offset)
            (pl.gotSlot r.target) r.addend) := by
        cases hk : r.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hgot
        all_goals rfl
      have hword : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
          X86.Obj.relocWord32 r.kind (base + BitVec.ofNat 64 r.offset)
            (pl.gotSlot r.target) r.addend := by
        rw [hdisp, hpatch]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
      have haddr : pc + BitVec.ofNat 64 7 +
          (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 =
          pl.gotSlot r.target := by
        rw [hpcNext, hword]
        have hpcRel := pcRel_target_eq (k := r.kind) (Or.inr (Or.inr hgot)) (base := base)
          (relocOff := r.offset) (nextOff := off + 7) hrange
        have hInt : r.addend + ((↑(off + 7) : Int) - (r.offset : Int)) = 0 := by omega
        rw [hInt] at hpcRel
        simpa [BitVec.add_zero] using hpcRel
      have hs := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := pc)
        (disp := (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
        (bs := [a0, 0x8B#8, a2, s3, s4, s5, s6]) (dst := dst) (rb := rb)
        (q := .discarded) (v := pl.codeTargetBase r.target)
        hext (by simp) (by simp) hdec
      dsimp only [List.length_cons, List.length_nil] at hs
      rw [haddr, hpcNext] at hs
      have hgotUnfold : GotSlotFrozen pl r.target =
          ptsToU64 (pl.gotSlot r.target) .discarded (pl.codeTargetBase r.target) := by
        have htb : pl.codeTargetBase r.target = pl.targetBase r.target := by
          unfold LinkPlacement.codeTargetBase; simp [hdef]
        rw [htb]
        change ptsTo (pl.gotSlot r.target) .discarded (AsmCore.Obj.bytesLE 8 (pl.targetBase r.target)) =
          ptsTo (pl.gotSlot r.target) .discarded (AsmCore.leBytes64 (pl.targetBase r.target))
        have hle : AsmCore.Obj.bytesLE 8 (pl.targetBase r.target) = AsmCore.leBytes64 (pl.targetBase r.target) := rfl
        rw [hle]
      rw [hgotUnfold, hs0, hs1, hs2]
      exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hs

/-! ## 6. Flag & `agreeExcept` Algebraic Lemmas -/

theorem agreeExcept_af_df {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.rflags.df = rb.rflags.df := h.2.2.1.2.2.2.2.2.2.symm

theorem agreeExcept_af_regs {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') (r : Reg64) :
    rb'.readReg64 r = rb.readReg64 r :=
  (h.1 r (by cases r <;> decide)).symm

theorem agreeExcept_af_zf {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.rflags.zf = rb.rflags.zf := (h.2.2.1.2.2.2.1 rfl).symm

theorem agreeExcept_af_sf {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.rflags.sf = rb.rflags.sf := (h.2.2.1.2.2.2.2.1 rfl).symm

theorem agreeExcept_af_cf {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.rflags.cf = rb.rflags.cf := (h.2.2.1.1 rfl).symm

theorem agreeExcept_af_of {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.rflags.of = rb.rflags.of := (h.2.2.1.2.2.2.2.2.1 rfl).symm

theorem evalCond_jb_subFlags (a b : BitVec 64) (df : Bool) :
    evalCond .b (computeSub .Q64 a b false df).2 = decide (a < b) := by
  unfold evalCond computeSub opSizeMask
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64, BitVec.lt_def]

theorem evalCond_jbe_subFlags (a b : BitVec 64) (df : Bool) :
    evalCond .be (computeSub .Q64 a b false df).2 = decide (a ≤ b) := by
  unfold evalCond computeSub opSizeMask
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.sub_zero, bv64_and_mask64,
    BitVec.le_def]
  by_cases hlt : a.toNat < b.toNat
  · simp [hlt, Nat.le_of_lt hlt]
  · by_cases heq : a.toNat = b.toNat
    · have hsub : a - b = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp; omega
      simp [heq, hsub]
    · have hne : a - b ≠ 0#64 := by
        intro h0; have := congrArg BitVec.toNat h0; rw [BitVec.toNat_sub] at this; simp at this; omega
      simp [hlt, show ¬ a.toNat ≤ b.toNat by omega, hne]

theorem evalCond_ja_subFlags (a b : BitVec 64) (df : Bool) :
    evalCond .a (computeSub .Q64 a b false df).2 = decide (b < a) := by
  have hbe := evalCond_jbe_subFlags a b df
  have ha : evalCond .a (computeSub .Q64 a b false df).2 =
      !(evalCond .be (computeSub .Q64 a b false df).2) := by
    unfold evalCond; cases (computeSub .Q64 a b false df).2.cf <;>
      cases (computeSub .Q64 a b false df).2.zf <;> rfl
  rw [ha, hbe]
  by_cases h : b < a
  · have hnot : ¬ a ≤ b := by bv_omega
    simp [h, hnot]
  · have hle : a ≤ b := by bv_omega
    simp [h, hle]

theorem evalCond_jae_subFlags (a b : BitVec 64) (df : Bool) :
    evalCond .ae (computeSub .Q64 a b false df).2 = decide (b ≤ a) := by
  unfold evalCond computeSub opSizeMask
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64, BitVec.le_def]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬ b.toNat ≤ a.toNat by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

theorem evalCond_je_subFlags (a b : BitVec 64) (df : Bool) :
    evalCond .e (computeSub .Q64 a b false df).2 = decide (a = b) := by
  unfold evalCond computeSub opSizeMask
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := by
      intro h0
      apply h
      have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_sub] at h1
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
      apply BitVec.eq_of_toNat_eq
      have := a.isLt; have := b.isLt; omega
    simp [h, hne]

theorem evalCond_je_logicFlags (sz : OpSize) (v : BitVec 64) (df : Bool) :
    evalCond .e (computeLogicFlags sz v df).1 = decide ((v &&& opSizeMask sz) = 0#64) := by
  unfold evalCond computeLogicFlags
  rfl

theorem evalCond_js_logicFlags_D32 (v : BitVec 32) (df : Bool) :
    evalCond .s (computeLogicFlags .D32 (v.zeroExtend 64) df).1 = v.msb := by
  unfold evalCond computeLogicFlags
  simp only [opSizeMask, OpSize.bits, BitVec.getLsbD_and]
  have h31 : (0xffffffff#64 : BitVec 64).getLsbD 31 = true := by decide
  rw [h31, Bool.and_true]
  change (BitVec.setWidth 64 v).getLsbD 31 = v.msb
  rw [BitVec.getLsbD_setWidth]
  simp only [show 31 < 64 by omega, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]

end VerifiedLibraries.MuslRustX86.Helpers

end
