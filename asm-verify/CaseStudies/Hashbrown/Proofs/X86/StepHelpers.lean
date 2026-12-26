/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Base
public import ProofLib.X86.SymExec.StepShapes
public import ProofLib.X86.Lowering.Placement

import ProofLib.X86.Sep.Tactics

/-!
# Shared x86-64 Direct-Stepping & Relocation Helpers (`CaseStudies.Hashbrown.Proofs.X86.StepHelpers`)

Reusable single-instruction `X86.Reaches` stepping rules, relocation-extraction lemmas
(`PLT32`, `PC32`, `ABS32`, `ABS32S`, `TLSGD` Local-Exec relaxation, `GOTPCREL*` relaxation),
and ABI helpers shared by `Main.lean`, `CliPrintU64.lean`, and `StderrUnix.lean`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open _root_.X86
open _root_.X86.Reaches (step_code_in_ctx bind_at)
open _root_.X86.ObjLink (LinkPlacement CodeAtom RelocSite CodeAtomLoaded GotSlotFrozen
  codeAtomRealizesSlice codeAtomRealizesBytes sortRelocsByOffset matchVerbatimGap
  relocWidth patchCodeRelocBytes checkTlsGdWindow16 isTlsGetAddrCallReloc
  checkGotWindow7 detectGotRelaxBytes gotRelaxDispOk expectedMovImmRex)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

public section

/-- RIP-relative flat memory address (`seg = .none`, `ripRel = true`, `disp`). -/
@[expose] def ripRelAddr (disp : BitVec 64) : MemAddr :=
  { ripRel := true, disp := disp }

/-! ## 1. Little-Endian Memory & State Helpers -/

private theorem leBytes32_len (v : BitVec 32) : (AsmCore.leBytes32 v).length = 4 := rfl
private theorem leBytes64_len (v : BitVec 64) : (AsmCore.leBytes64 v).length = 8 := rfl

private theorem le_pow64_of_le16 {n : Nat} (h : n ≤ 16) : n ≤ 2 ^ 64 :=
  Nat.le_trans h (by decide)

private theorem read32_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have h0 := h 0 (by rw [leBytes32_len]; omega); have h1 := h 1 (by rw [leBytes32_len]; omega)
  have h2 := h 2 (by rw [leBytes32_len]; omega); have h3 := h 3 (by rw [leBytes32_len]; omega)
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
  have h0 := h 0 (by rw [leBytes64_len]; omega); have h1 := h 1 (by rw [leBytes64_len]; omega)
  have h2 := h 2 (by rw [leBytes64_len]; omega); have h3 := h 3 (by rw [leBytes64_len]; omega)
  have h4 := h 4 (by rw [leBytes64_len]; omega); have h5 := h 5 (by rw [leBytes64_len]; omega)
  have h6 := h 6 (by rw [leBytes64_len]; omega); have h7 := h 7 (by rw [leBytes64_len]; omega)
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

private theorem evalAddr_baseDisp {s : X86.State} {base : Reg64} {disp : BitVec 64} {len : Nat} :
    evalAddr s (baseDispAddr base disp) len = s.readReg64 base + disp := by
  simp only [evalAddr, evalEffectiveOffset, baseDispAddr, Bool.false_eq_true, ↓reduceIte,
    BitVec.add_zero]

private theorem evalAddr_ripRel {s : X86.State} {disp : BitVec 64} {len : Nat} :
    evalAddr s (ripRelAddr disp) len = s.rip + BitVec.ofNat 64 len + disp := by
  simp only [evalAddr, evalEffectiveOffset, ripRelAddr, ↓reduceIte, Bool.false_eq_true]

private theorem elim_agreeExcept_zero {P R : SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbFinal : X86Regs,
      ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbFinal⌝ ∗ regsOwn rbFinal) ∗ R) ⊢
    (P ∗ regsOwn rb ∗ R) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun _ =>
    X86.pure_sepConj_elim_left fun hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl))

private theorem state_readReg64_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb)
    (r : Reg64) : s.readReg64 r = rb.readReg64 r := by
  rw [← hrb]; rfl

private theorem state_readReg8_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb)
    (r : Reg8) : s.readReg8 r = rb.readReg8 r := by
  rw [← hrb]; rfl

private theorem state_rflags_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb) :
    s.rflags = rb.rflags := by
  rw [← hrb]; rfl

theorem sysvPreserved_of_regs {rb rb' : X86Regs}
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

/-! ## 2. Code-Atom Slice & Relocation Extraction Helpers -/

theorem codeAtomRealizesSlice_len {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true) :
    linkedBytes.length = atom.bytes.length := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem codeAtomRealizesSlice_len_le264 {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true) :
    linkedBytes.length ≤ 2 ^ 64 := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h1 := h.1.1.1
  have h2 := h.1.2
  omega

private theorem and_opSizeMask_q64 (v : BitVec 64) : v &&& X86.opSizeMask .Q64 = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

private theorem truncate32_and_opSizeMask_d32 (v : BitVec 64) :
    (v &&& X86.opSizeMask .D32).truncate 32 = v.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [X86.opSizeMask, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true,
    Bool.true_and]
  have h1 : (0xffffffff#64).getLsbD i = true :=
    (by decide : ∀ j : Fin 32, (0xffffffff#64).getLsbD j.val = true) ⟨i, hi⟩
  rw [h1, Bool.and_true]

private theorem zeroExtend_and_opSizeMask_d32 (v : BitVec 32) :
    v.zeroExtend 64 &&& X86.opSizeMask .D32 = v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [X86.opSizeMask, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · have h1 : (0xffffffff#64).getLsbD i = true :=
      (by decide : ∀ j : Fin 32, (0xffffffff#64).getLsbD j.val = true) ⟨i, h32⟩
    rw [h1, Bool.and_true]
  · have hv : v.getLsbD i = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hv]

private theorem leBytes32_of_append4 (b0 b1 b2 b3 : BitVec 8) :
    X86.Obj.leBytes32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
  unfold X86.Obj.leBytes32
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    repeat (split <;> try (first | rfl | omega | (congr 1; omega))))

theorem codeAtomLoaded_slice_noReloc {atom : CodeAtom} {pl : LinkPlacement} {off len : Nat}
    (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) :
    CodeAtomLoaded atom pl ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) ((atom.bytes.drop off).take len) := by
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  exact codeAt_atom_slice_of_noReloc hreal hno hoff

private theorem matchVerbatimGap_drop : ∀ (n : Nat) (xs ys xr yr : List (BitVec 8)),
    matchVerbatimGap n xs ys = some (xr, yr) →
    n ≤ xs.length ∧ n ≤ ys.length ∧ xr = xs.drop n ∧ yr = ys.drop n
  | 0, xs, ys, xr, yr, hg => by
    simp only [matchVerbatimGap, Option.some.injEq, Prod.mk.injEq] at hg
    rcases hg with ⟨rfl, rfl⟩
    exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩
  | k + 1, [], _, _, _, hg => by simp [matchVerbatimGap] at hg
  | k + 1, _ :: _, [], _, _, hg => by simp [matchVerbatimGap] at hg
  | k + 1, x :: xs', y :: ys', xr, yr, hg => by
    simp only [matchVerbatimGap] at hg
    split at hg
    · obtain ⟨hx, hy, hrx, hry⟩ := matchVerbatimGap_drop k xs' ys' xr yr hg
      exact ⟨Nat.succ_le_succ hx, Nat.succ_le_succ hy,
        by simpa [List.drop_succ_cons] using hrx,
        by simpa [List.drop_succ_cons] using hry⟩
    · simp at hg

theorem codeAtomRealizesBytes_reloc4 {pl : LinkPlacement} {base : BitVec 64}
    {rs : List RelocSite} {pos : Nat} {a s : List (BitVec 8)} {r : RelocSite}
    (hb : codeAtomRealizesBytes pl base pos a s rs = true)
    (hmem : r ∈ rs) (hw4 : relocWidth r.kind = 4)
    (hcl : ∀ r' ∈ rs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld) :
    pos ≤ r.offset ∧ r.offset + 4 ≤ pos + s.length ∧
    X86.Obj.relocInRange r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) r.addend = true ∧
    (s.drop (r.offset - pos)).take 4 =
      patchCodeRelocBytes r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend := by
  induction rs generalizing pos a s with
  | nil => exact nomatch hmem
  | cons r0 rest ih =>
    have hc0 := hcl r0 (by simp)
    have hRest : ∀ r' ∈ rest, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
      fun r' hr' => hcl r' (by simp [hr'])
    unfold codeAtomRealizesBytes at hb
    have hnotTlsGd : (r0.kind == .tlsgd) = false := by cases hk : r0.kind <;> simp_all
    have hnotTlsLd : (r0.kind == .tlsld) = false := by cases hk : r0.kind <;> simp_all
    simp only [hc0.1, hnotTlsGd, hnotTlsLd, Bool.false_eq_true, ↓reduceIte] at hb
    split at hb
    · rename_i hposLe
      split at hb
      · rename_i aRest sRest hgap
        obtain ⟨_, hgapLen, _, hsRestEq⟩ := matchVerbatimGap_drop _ _ _ _ _ hgap
        split at hb
        · rename_i hlenBoth
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          rcases hb with ⟨⟨hrange, hpatch⟩, htail⟩
          have hlenS : relocWidth r0.kind ≤ sRest.length := (of_decide_eq_true hlenBoth).2
          have hposLe' : pos ≤ r0.offset := of_decide_eq_true hposLe
          rcases List.mem_cons.mp hmem with rfl | hmemRest
          · rw [hw4] at hlenS hpatch
            refine ⟨hposLe', ?_, hrange, ?_⟩
            · rw [hsRestEq, List.length_drop] at hlenS; omega
            · rw [← hsRestEq]; exact hpatch
          · obtain ⟨h1, h2, h3, h4⟩ := ih htail hmemRest hRest
            have hdropEq : (sRest.drop (relocWidth r0.kind)).drop (r.offset - (r0.offset + relocWidth r0.kind)) =
                s.drop (r.offset - pos) := by
              rw [hsRestEq, List.drop_drop, List.drop_drop]
              congr 1; omega
            rw [hsRestEq, List.length_drop] at hlenS
            refine ⟨by omega, ?_, h3, ?_⟩
            · rw [List.length_drop, hsRestEq, List.length_drop] at h2; omega
            · rw [← hdropEq]; exact h4
        · simp at hb
      · simp at hb
    · simp at hb

theorem codeAtomRealizesSlice_abs_reloc {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {r : RelocSite} (hr : r ∈ atom.relocs)
    (hkind : r.kind = .abs32 ∨ r.kind = .abs32s)
    (hclean : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset
    let tgt := pl.codeTargetBase r.target
    r.offset + 4 ≤ atom.bytes.length ∧
    X86.Obj.relocInRange r.kind pc tgt r.addend = true ∧
    (linkedBytes.drop r.offset).take 4 = patchCodeRelocBytes r.kind pc tgt r.addend := by
  have hlen := codeAtomRealizesSlice_len h
  have hbytes : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes linkedBytes
      (sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at h
    simp only [Bool.and_eq_true] at h; exact h.2
  have hrS : r ∈ sortRelocsByOffset atom.relocs := (mem_sortRelocsByOffset_iff _ _).mpr hr
  have hcleanS : ∀ r' ∈ sortRelocsByOffset atom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
    fun r' hr' => hclean r' ((mem_sortRelocsByOffset_iff _ _).mp hr')
  have hw4 : relocWidth r.kind = 4 := by
    rcases hkind with h1 | h1 <;> simp [h1, relocWidth, X86.Obj.RelocKind.patchBytes]
  obtain ⟨_, h2, h3, h4⟩ := codeAtomRealizesBytes_reloc4 hbytes hrS hw4 hcleanS
  refine ⟨by omega, h3, ?_⟩
  simpa [Nat.sub_zero] using h4

theorem codeAtomLoaded_call_plt32 {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {r : RelocSite}
    (hmem : r ∈ atom.relocs) (hoff : r.offset = off + 1) (hkind : r.kind = .plt32)
    (hadd : r.addend = -4) (hnotTls : notTlsPaired atom.relocs r)
    (hno0 : sliceHasNoReloc atom.relocs off 1 = true)
    (hop : (atom.bytes.drop off).take 1 = [0xe8#8])
    (hlen : off + 5 ≤ atom.bytes.length) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
    let disp := X86.Obj.relocWord32 .plt32 (pc + 1#64) (pl.codeTargetBase r.target) (-4)
    CodeAtomLoaded atom pl ⊢
      ⌜pc + 5#64 + disp.signExtend 64 = pl.codeTargetBase r.target⌝ ∗
      X86.codeAt pc (0xe8#8 :: X86.Obj.leBytes32 disp) := by
  intro pc disp
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hlenEq := codeAtomRealizesSlice_len hreal
  have hbyte0 : (slice.drop off).take 1 = [0xe8#8] := by
    rw [codeAtomRealizesSlice_slice_eq_of_bool hreal hno0, hop]
  have hrel := codeAtomRealizesSlice_pc32_plt32 hreal hmem (Or.inr hkind) hnotTls
  rcases hrel with ⟨_, hrange, hwordEq, _⟩
  have hpc1 : pl.atomAddr atom.id + BitVec.ofNat 64 r.offset = pc + 1#64 := by
    rw [hoff]; change pl.atomAddr atom.id + BitVec.ofNat 64 (off + 1) =
      pl.atomAddr atom.id + BitVec.ofNat 64 off + 1#64
    bv_omega
  have htarget : pc + 5#64 + disp.signExtend 64 = pl.codeTargetBase r.target := by
    have hse := signExtend64_relocWord32_pcRel (k := .plt32) (Or.inr (Or.inl rfl))
      (pc := pc + 1#64) (target := pl.codeTargetBase r.target) (addend := -4)
      (by simpa only [hkind, hadd, hpc1] using hrange)
    change pc + 5#64 + (X86.Obj.relocWord32 .plt32 (pc + 1#64) (pl.codeTargetBase r.target) (-4)).signExtend 64 = _
    rw [hse]
    have h4 : BitVec.ofInt 64 (-4) = -4#64 := by decide
    rw [h4]; bv_omega
  have htake4 : (slice.drop (off + 1)).take 4 = X86.Obj.leBytes32 disp := by
    have hlen4 : ((slice.drop (off + 1)).take 4).length = 4 := by
      rw [List.length_take, List.length_drop, hlenEq]; omega
    match hxs : (slice.drop (off + 1)).take 4 with
    | [b0, b1, b2, b3] =>
      have hw : X86.Obj.word32OfBytesLE slice r.offset = b3 ++ b2 ++ b1 ++ b0 := by
        rw [hoff]
        have hget : ∀ k, k < 4 → slice.getD (off + 1 + k) 0#8 = [b0, b1, b2, b3].getD k 0#8 := by
          intro k hk
          have := congrArg (fun l => l.getD k 0#8) hxs
          simpa [List.getD, List.getElem?_take, List.getElem?_drop, hk] using this
        unfold X86.Obj.word32OfBytesLE
        rw [show slice.getD (off + 1) 0#8 = b0 by simpa using hget 0 (by decide),
            show slice.getD (off + 1 + 1) 0#8 = b1 by simpa using hget 1 (by decide),
            show slice.getD (off + 1 + 2) 0#8 = b2 by simpa using hget 2 (by decide),
            show slice.getD (off + 1 + 3) 0#8 = b3 by simpa using hget 3 (by decide)]
      have hdispEq : b3 ++ b2 ++ b1 ++ b0 = disp := by
        rw [← hw, hwordEq]; simp only [hkind, hadd, hpc1, disp]
      rw [← hdispEq, leBytes32_of_append4]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      rw [hxs] at hlen4; simp at hlen4
  have htake5 : (slice.drop off).take 5 = 0xe8#8 :: X86.Obj.leBytes32 disp := by
    have hsplit : (slice.drop off).take (1 + 4) =
        (slice.drop off).take 1 ++ (slice.drop (off + 1)).take 4 := by
      rw [List.take_add, List.drop_drop]
    change (slice.drop off).take (1 + 4) = _
    rw [hsplit, hbyte0, htake4]; rfl
  have hsub := codeAt_subslice (base := pl.atomAddr atom.id) (bs := slice) (off := off) (len := 5)
    (by omega) (codeAtomRealizesSlice_len_le264 hreal)
  rw [htake5] at hsub
  exact X86.pure_sepConj_intro_left htarget hsub

theorem codeAtomLoaded_mov_imm32 {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {op : BitVec 8} {r : RelocSite}
    (hmem : r ∈ atom.relocs) (hoff : r.offset = off + 1) (hkind : r.kind = .abs32)
    (hadd : r.addend = 0)
    (hclean : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hno0 : sliceHasNoReloc atom.relocs off 1 = true)
    (hop : (atom.bytes.drop off).take 1 = [op])
    (hlen : off + 5 ≤ atom.bytes.length) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
    let w := X86.Obj.relocWord32 .abs32 (pc + 1#64) (pl.codeTargetBase r.target) 0
    CodeAtomLoaded atom pl ⊢
      ⌜w.zeroExtend 64 = pl.codeTargetBase r.target⌝ ∗
      X86.codeAt pc (op :: X86.Obj.leBytes32 w) := by
  intro pc w
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hlenEq := codeAtomRealizesSlice_len hreal
  have hbyte0 : (slice.drop off).take 1 = [op] := by
    rw [codeAtomRealizesSlice_slice_eq_of_bool hreal hno0, hop]
  obtain ⟨_, hrange, htake4⟩ := codeAtomRealizesSlice_abs_reloc hreal hmem (Or.inl hkind) hclean
  have hpc1 : pl.atomAddr atom.id + BitVec.ofNat 64 r.offset = pc + 1#64 := by
    rw [hoff]; change pl.atomAddr atom.id + BitVec.ofNat 64 (off + 1) =
      pl.atomAddr atom.id + BitVec.ofNat 64 off + 1#64
    bv_omega
  have hwEq : w.zeroExtend 64 = pl.codeTargetBase r.target := by
    simp only [hkind, hadd, X86.Obj.relocInRange, X86.Obj.inUnsigned32Range, Bool.and_eq_true,
      decide_eq_true_eq] at hrange
    change (X86.Obj.relocWord32 .abs32 (pc + 1#64) (pl.codeTargetBase r.target) 0).zeroExtend 64 = _
    simp only [X86.Obj.relocWord32, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have hlt : (pl.codeTargetBase r.target).toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  have htake5 : (slice.drop off).take 5 = op :: X86.Obj.leBytes32 w := by
    have hsplit : (slice.drop off).take (1 + 4) =
        (slice.drop off).take 1 ++ (slice.drop (off + 1)).take 4 := by
      rw [List.take_add, List.drop_drop]
    change (slice.drop off).take (1 + 4) = _
    rw [hsplit, hbyte0, ← hoff, htake4]
    simp only [hkind, hadd, hpc1, patchCodeRelocBytes, List.singleton_append, w]; rfl
  have hsub := codeAt_subslice (base := pl.atomAddr atom.id) (bs := slice) (off := off) (len := 5)
    (by omega) (codeAtomRealizesSlice_len_le264 hreal)
  rw [htake5] at hsub
  exact X86.pure_sepConj_intro_left hwEq hsub

theorem codeAtomLoaded_movq_imm32s {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {pfx : List (BitVec 8)} {r : RelocSite}
    (hmem : r ∈ atom.relocs) (hoff : r.offset = off + pfx.length) (hkind : r.kind = .abs32s)
    (hadd : r.addend = 0)
    (hclean : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hno0 : sliceHasNoReloc atom.relocs off pfx.length = true)
    (hpfx : (atom.bytes.drop off).take pfx.length = pfx)
    (hlen : off + pfx.length + 4 ≤ atom.bytes.length) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
    let w := X86.Obj.relocWord32 .abs32s (pc + BitVec.ofNat 64 pfx.length) (pl.codeTargetBase r.target) 0
    CodeAtomLoaded atom pl ⊢
      ⌜w.signExtend 64 = pl.codeTargetBase r.target⌝ ∗
      X86.codeAt pc (pfx ++ X86.Obj.leBytes32 w) := by
  intro pc w
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hlenEq := codeAtomRealizesSlice_len hreal
  have hbytePfx : (slice.drop off).take pfx.length = pfx := by
    rw [codeAtomRealizesSlice_slice_eq_of_bool hreal hno0, hpfx]
  obtain ⟨_, hrange, htake4⟩ := codeAtomRealizesSlice_abs_reloc hreal hmem (Or.inr hkind) hclean
  have hpcPfx : pl.atomAddr atom.id + BitVec.ofNat 64 r.offset = pc + BitVec.ofNat 64 pfx.length := by
    rw [hoff]
    change pl.atomAddr atom.id + BitVec.ofNat 64 (off + pfx.length) =
      pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 pfx.length
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have hwEq : w.signExtend 64 = pl.codeTargetBase r.target := by
    have hse := signExtend64_relocWord32_abs32s
      (pc := pc + BitVec.ofNat 64 pfx.length) (target := pl.codeTargetBase r.target) (addend := 0)
      (by simpa only [hkind, hadd, hpcPfx] using hrange)
    simpa only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hse
  have htakeAll : (slice.drop off).take (pfx.length + 4) = pfx ++ X86.Obj.leBytes32 w := by
    have hsplit : (slice.drop off).take (pfx.length + 4) =
        (slice.drop off).take pfx.length ++ (slice.drop (off + pfx.length)).take 4 := by
      rw [List.take_add, List.drop_drop]
    rw [hsplit, hbytePfx, ← hoff, htake4]
    simp only [hkind, hadd, hpcPfx, patchCodeRelocBytes, w]; rfl
  have hsub := codeAt_subslice (base := pl.atomAddr atom.id) (bs := slice) (off := off)
    (len := pfx.length + 4) (by omega) (codeAtomRealizesSlice_len_le264 hreal)
  rw [htakeAll] at hsub
  exact X86.pure_sepConj_intro_left hwEq hsub

/-- Extract the 16-byte Local-Exec relaxation of the leading `R_X86_64_TLSGD` + `__tls_get_addr`
    relocation pair from `codeAtomRealizesSlice`. -/
theorem codeAtomRealizesSlice_head_tlsgd {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r1 r2 : RelocSite} {rest : List RelocSite}
    (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hsort : sortRelocsByOffset atom.relocs = r1 :: r2 :: rest)
    (hk1 : r1.kind = .tlsgd) (hcall2 : isTlsGetAddrCallReloc r2 = true)
    (hoff2 : r2.offset = r1.offset + 8) (hge4 : 4 ≤ r1.offset) :
    let sBase := pl.codeTargetBase r1.target
    let tpoff := X86.Obj.relocWord32 .tlsgd 0#64 sBase r1.addend
    X86.Obj.relocInRange .tlsgd 0#64 sBase r1.addend = true ∧
    (linkedBytes.drop (r1.offset - 4)).take 16 = X86.Obj.tlsGdLe16Bytes tpoff := by
  intro sBase tpoff
  have hb : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes linkedBytes
      (sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at h; simp only [Bool.and_eq_true] at h; exact h.2
  rw [hsort] at hb
  unfold codeAtomRealizesBytes at hb
  simp only [hk1, X86.Obj.RelocKind.isGotPcRel, beq_self_eq_true, hcall2, hoff2, Nat.zero_le,
    hge4, and_self, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hb
  cases hgap : matchVerbatimGap (r1.offset - 4 - 0) atom.bytes linkedBytes with
  | none => rw [hgap] at hb; simp at hb
  | some p =>
    rcases p with ⟨aWin, sWin⟩
    rw [hgap] at hb
    dsimp only at hb
    obtain ⟨_, _, _, hsWin⟩ := matchVerbatimGap_drop _ _ _ _ _ hgap
    split at hb
    · simp only [checkTlsGdWindow16, Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨⟨⟨_, hrange⟩, htake⟩, _⟩
      rw [hsWin] at htake
      exact ⟨hrange, by simpa [Nat.sub_zero] using htake⟩
    · simp at hb

/-- Extract a 4-byte non-GOT/non-TLS relocation from the tail `rest` after a leading TLSGD pair. -/
theorem codeAtomRealizesSlice_after_head_tlsgd_reloc4 {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r1 r2 r : RelocSite} {rest : List RelocSite}
    (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hsort : sortRelocsByOffset atom.relocs = r1 :: r2 :: rest)
    (hk1 : r1.kind = .tlsgd) (hcall2 : isTlsGetAddrCallReloc r2 = true)
    (hoff2 : r2.offset = r1.offset + 8) (hge4 : 4 ≤ r1.offset)
    (hmem : r ∈ rest) (hw4 : relocWidth r.kind = 4)
    (hcleanRest : ∀ r' ∈ rest, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset
    let tgt := pl.codeTargetBase r.target
    r.offset + 4 ≤ linkedBytes.length ∧
    X86.Obj.relocInRange r.kind pc tgt r.addend = true ∧
    (linkedBytes.drop r.offset).take 4 = patchCodeRelocBytes r.kind pc tgt r.addend := by
  intro pc tgt
  have hb : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes linkedBytes
      (sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at h; simp only [Bool.and_eq_true] at h; exact h.2
  rw [hsort] at hb
  unfold codeAtomRealizesBytes at hb
  simp only [hk1, X86.Obj.RelocKind.isGotPcRel, beq_self_eq_true, hcall2, hoff2, Nat.zero_le,
    hge4, and_self, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hb
  cases hgap : matchVerbatimGap (r1.offset - 4 - 0) atom.bytes linkedBytes with
  | none => rw [hgap] at hb; simp at hb
  | some p =>
    rcases p with ⟨aWin, sWin⟩
    rw [hgap] at hb
    dsimp only at hb
    obtain ⟨_, hgapLen, _, hsWin⟩ := matchVerbatimGap_drop _ _ _ _ _ hgap
    split at hb
    · rename_i h16
      simp only [Bool.and_eq_true] at hb
      have h16s : 16 ≤ sWin.length := (of_decide_eq_true h16).2
      obtain ⟨hpos, hlen, hrange, htake⟩ := codeAtomRealizesBytes_reloc4 hb.2 hmem hw4 hcleanRest
      have hdrop : (sWin.drop 16).drop (r.offset - (r1.offset + 12)) = linkedBytes.drop r.offset := by
        rw [hsWin, List.drop_drop, List.drop_drop]
        congr 1; omega
      rw [hdrop] at htake
      rw [List.length_drop] at hlen
      rw [hsWin, List.length_drop] at hlen h16s
      exact ⟨by omega, hrange, htake⟩
    · simp at hb

/-- Extract the 7-byte GOT relocation window for the leading `GOTPCREL*` relocation in `atom`. -/
theorem codeAtomRealizesSlice_head_got7 {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r : RelocSite} {rest : List RelocSite}
    {a0 a1 a2 : BitVec 8}
    (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hsort : sortRelocsByOffset atom.relocs = r :: rest)
    (hgot : r.kind.isGotPcRel = true) (hge3 : 3 ≤ r.offset)
    (hOrig : (atom.bytes.drop (r.offset - 3)).take 3 = [a0, a1, a2]) :
    ∃ s0 s1 s2 s3 s4 s5 s6 : BitVec 8,
      r.offset + 4 ≤ linkedBytes.length ∧
      (linkedBytes.drop (r.offset - 3)).take 7 = [s0, s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow7 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 = true := by
  have hb : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes linkedBytes
      (sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at h; simp only [Bool.and_eq_true] at h; exact h.2
  rw [hsort] at hb
  unfold codeAtomRealizesBytes at hb
  simp only [hgot, hge3, Nat.zero_le, and_self, decide_true, ↓reduceIte] at hb
  split at hb
  · rename_i b0 b1 b2 b3 b4 b5 b6 aNext s0 s1 s2 s3 s4 s5 s6 sNext hgap
    obtain ⟨_, hgapLen, haDrop, hsDrop⟩ := matchVerbatimGap_drop _ _ _ _ _ hgap
    simp only [Nat.sub_zero] at haDrop hsDrop hgapLen
    have ha3 : [b0, b1, b2] = [a0, a1, a2] := by
      have := congrArg (List.take 3) haDrop
      simpa [hOrig] using this
    simp only [List.cons.injEq, and_true] at ha3
    rcases ha3 with ⟨rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true] at hb
    refine ⟨s0, s1, s2, s3, s4, s5, s6, ?_, ?_, hb.1⟩
    · have := congrArg List.length hsDrop; simp only [List.length_drop, List.length_cons] at this; omega
    · have := congrArg (List.take 7) hsDrop; simpa using this.symm
  · simp at hb

theorem signExtend64_relocWord32_tlsgd {sBase : BitVec 64} {addend : Int}
    (hadd : addend = -4)
    (hrange : X86.Obj.relocInRange .tlsgd 0#64 sBase addend = true) :
    (X86.Obj.relocWord32 .tlsgd 0#64 sBase addend).signExtend 64 = sBase := by
  subst hadd
  simp only [X86.Obj.relocInRange, X86.Obj.inSigned32Range] at hrange
  simp only [X86.Obj.relocWord32]
  have hzero : BitVec.ofInt 64 ((-4 : Int) + 4) = 0#64 := rfl
  rw [hzero, BitVec.add_zero]
  have h1 : (-2 ^ 31 : Int) ≤ sBase.toInt ∧ sBase.toInt < 2 ^ 31 := by
    simpa [Int.add_neg_cancel_left] using hrange
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth]
  have h2 := BitVec.toInt_eq_toNat_cond sBase
  split <;> split at h2 <;> omega

/-! ## 3. Parameterized Instruction Decoders -/

theorem reloc_word32OfBytesLE_eq (b0 b1 b2 b3 : BitVec 8) :
    X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = b3 ++ b2 ++ b1 ++ b0 := by
  unfold X86.Obj.word32OfBytesLE
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]

private theorem leBytes32_reassemble (w : BitVec 32) :
    (w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 : BitVec 32) = w := by
  have hw := ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 w
  unfold X86.Obj.leBytes32 at hw
  simpa only [reloc_word32OfBytesLE_eq] using hw

private theorem decode_call_rel_4 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xe8#8, b0, b1, b2, b3] =
      some (.callRel ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64), 5) := rfl

theorem decode_call_rel_leBytes32 (w : BitVec 32) :
    X86.decode (0xe8#8 :: X86.Obj.leBytes32 w) = some (.callRel (w.signExtend 64), 5) := by
  unfold X86.Obj.leBytes32
  rw [decode_call_rel_4, leBytes32_reassemble]

private theorem decode_mov_edi_4 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xbf#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rdi) (.imm ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).zeroExtend 64)), 5) := rfl

theorem decode_mov_edi_imm32 (w : BitVec 32) :
    X86.decode (0xbf#8 :: X86.Obj.leBytes32 w) = some (.mov .D32 (.reg .rdi) (.imm (w.zeroExtend 64)), 5) := by
  unfold X86.Obj.leBytes32
  rw [decode_mov_edi_4, leBytes32_reassemble]

private theorem decode_mov_esi_4 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xbe#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rsi) (.imm ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).zeroExtend 64)), 5) := rfl

theorem decode_mov_esi_imm32 (w : BitVec 32) :
    X86.decode (0xbe#8 :: X86.Obj.leBytes32 w) = some (.mov .D32 (.reg .rsi) (.imm (w.zeroExtend 64)), 5) := by
  unfold X86.Obj.leBytes32
  rw [decode_mov_esi_4, leBytes32_reassemble]

private theorem decode_movq_rsp0_4 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x04#8, 0x24#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem (baseDispAddr .rsp 0#64))
        (.imm ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64)), 8) := rfl

theorem decode_movq_rsp0_imm32s (w : BitVec 32) :
    X86.decode ([0x48#8, 0xc7#8, 0x04#8, 0x24#8] ++ X86.Obj.leBytes32 w) =
      some (.mov .Q64 (.mem (baseDispAddr .rsp 0#64)) (.imm (w.signExtend 64)), 8) := by
  unfold X86.Obj.leBytes32
  simpa only [List.cons_append, List.nil_append, leBytes32_reassemble] using
    decode_movq_rsp0_4 (w.extractLsb' 0 8) (w.extractLsb' 8 8) (w.extractLsb' 16 8) (w.extractLsb' 24 8)

private theorem decode_movq_rsp10_4 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x44#8, 0x24#8, 0x10#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem (baseDispAddr .rsp 0x10#64))
        (.imm ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64)), 9) := rfl

theorem decode_movq_rsp10_imm32s (w : BitVec 32) :
    X86.decode ([0x48#8, 0xc7#8, 0x44#8, 0x24#8, 0x10#8] ++ X86.Obj.leBytes32 w) =
      some (.mov .Q64 (.mem (baseDispAddr .rsp 0x10#64)) (.imm (w.signExtend 64)), 9) := by
  unfold X86.Obj.leBytes32
  simpa only [List.cons_append, List.nil_append, leBytes32_reassemble] using
    decode_movq_rsp10_4 (w.extractLsb' 0 8) (w.extractLsb' 8 8) (w.extractLsb' 16 8) (w.extractLsb' 24 8)

theorem decode_mov_fs0_rax :
    X86.decode [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .Q64 (.reg .rax) (.mem { seg := .fs, disp := 0#64 }), 9) := by
  decide

private theorem decode_lea_rax_4 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8d#8, 0x80#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rax (baseDispAddr .rax ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64)), 7) := rfl

theorem decode_lea_rax_disp32 (w : BitVec 32) :
    X86.decode ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 w) =
      some (.lea .Q64 .rax (baseDispAddr .rax (w.signExtend 64)), 7) := by
  unfold X86.Obj.leBytes32
  simpa only [List.cons_append, List.nil_append, leBytes32_reassemble] using
    decode_lea_rax_4 (w.extractLsb' 0 8) (w.extractLsb' 8 8) (w.extractLsb' 16 8) (w.extractLsb' 24 8)

theorem decode_mov_rax_rip32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64))), 7) := rfl

theorem decode_mov_rbx_rip32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rbx) (.mem (ripRelAddr ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64))), 7) := rfl

theorem decode_lea_rbx_rip32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8d#8, 0x1d#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rbx (ripRelAddr ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64)), 7) := rfl

theorem decode_mov_rbx_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0xc3#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rbx) (.imm ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64)), 7) := rfl

theorem decode_lock_cmpxchg_r12_rip32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x25#8, b0, b1, b2, b3] =
      some (.lockCmpxchg .Q64 (ripRelAddr ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64)) (.reg .r12), 9) := rfl

/-! ## 4. Direct Single-Instruction `X86.Reaches` Step Rules -/

theorem step_mov64_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 src))) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.reg src)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (rb.readReg64 src)).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize]
    rw [state_readReg64_eq hrb, hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_mov32_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst ((rb.readReg64 src).truncate 32 |>.zeroExtend 64))) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have htrunc : (((rb.readReg64 src).truncate 32).zeroExtend 64).truncate 32 = (rb.readReg64 src).truncate 32 := by
    bv_omega
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.reg src)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (((rb.readReg64 src).truncate 32).zeroExtend 64)).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg32, CpuState.writeReg32,
      CpuState.writeReg64, CpuState.setRip]
    rw [show s.regs.get src = rb.readReg64 src from state_readReg64_eq hrb src, htrunc, hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_mov32_imm {cfg : RunCfg} {pc v : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm v), bs.length))
    (hLow : (v.truncate 32).zeroExtend 64 = v) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn (rb.writeReg64 dst v)) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hmask : ((v &&& opSizeMask .D32).truncate 32).zeroExtend 64 = v := by
    rw [truncate32_and_opSizeMask_d32, hLow]
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.imm v)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand,
      CpuState.writeRegSize, CpuState.writeReg32, CpuState.writeReg64, CpuState.setRip]
    rw [hmask, hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_mov64_imm {cfg : RunCfg} {pc v : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.imm v), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn (rb.writeReg64 dst v)) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.imm v)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.writeRegSize]
    rw [and_opSizeMask_q64, hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_lea64_baseDisp {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst (baseDispAddr base disp), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 base + disp))) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have heff : evalEffectiveOffset s (baseDispAddr base disp) bs.length = rb.readReg64 base + disp := by
    simp only [evalEffectiveOffset, baseDispAddr, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [state_readReg64_eq hrb]
  have hres : X86.execInstPure (.lea .Q64 dst (baseDispAddr base disp)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (rb.readReg64 base + disp)).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, CpuState.writeRegSize]
    rw [heff, hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_lea64_ripRel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst (ripRelAddr disp), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (pc + BitVec.ofNat 64 bs.length + disp))) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have heff : evalEffectiveOffset s (ripRelAddr disp) bs.length = pc + BitVec.ofNat 64 bs.length + disp := by
    simp only [evalEffectiveOffset, ripRelAddr, ↓reduceIte, Bool.false_eq_true, hrip]
  have hres : X86.execInstPure (.lea .Q64 dst (ripRelAddr disp)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (pc + BitVec.ofNat 64 bs.length + disp)).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, CpuState.writeRegSize]
    rw [heff, hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_sub64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.imm imm), bs.length)) :
    let v := rb.readReg64 dst
    let fl := (X86.computeSub .Q64 v imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 dst (v - imm)).setRFlags fl)) := by
  intro v fl
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hsub1 : (X86.computeSub .Q64 (rb.readReg64 dst) imm false rb.rflags.df).1 = rb.readReg64 dst - imm := by
    simp only [X86.computeSub, and_opSizeMask_q64, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  have hres : X86.execInstPure (.alu .sub .Q64 (.reg dst) (.imm imm)) bs.length s =
      { state := ((s.writeReg64 dst (v - imm)).setRFlags fl).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      CpuState.readRegSize, writeRmOperand, CpuState.writeRegSize]
    rw [state_readReg64_eq hrb, state_rflags_eq hrb, and_opSizeMask_q64, hrip]
    simp only [↓reduceIte, hsub1]; rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_add64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.imm imm), bs.length)) :
    let v := rb.readReg64 dst
    let fl := (X86.computeAdd .Q64 v imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 dst (v + imm)).setRFlags fl)) := by
  intro v fl
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hadd1 : (X86.computeAdd .Q64 (rb.readReg64 dst) imm false rb.rflags.df).1 = rb.readReg64 dst + imm := by
    simp only [X86.computeAdd, and_opSizeMask_q64, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hres : X86.execInstPure (.alu .add .Q64 (.reg dst) (.imm imm)) bs.length s =
      { state := ((s.writeReg64 dst (v + imm)).setRFlags fl).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      CpuState.readRegSize, writeRmOperand, CpuState.writeRegSize]
    rw [state_readReg64_eq hrb, state_rflags_eq hrb, and_opSizeMask_q64, hrip]
    simp only [↓reduceIte, hadd1]; rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_add64_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length)) :
    let fl := (X86.computeAdd .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 dst (rb.readReg64 dst + rb.readReg64 src)).setRFlags fl)) := by
  intro fl
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hadd1 : (X86.computeAdd .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df).1 =
      rb.readReg64 dst + rb.readReg64 src := by
    simp only [X86.computeAdd, and_opSizeMask_q64, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hres : X86.execInstPure (.alu .add .Q64 (.reg dst) (.reg src)) bs.length s =
      { state := ((s.writeReg64 dst (rb.readReg64 dst + rb.readReg64 src)).setRFlags fl).setRip
          (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      CpuState.readRegSize, writeRmOperand, CpuState.writeRegSize]
    rw [state_readReg64_eq hrb dst, state_readReg64_eq hrb src, state_rflags_eq hrb, hrip]
    simp only [↓reduceIte, hadd1]; rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_sub64_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.reg src), bs.length)) :
    let fl := (X86.computeSub .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 dst (rb.readReg64 dst - rb.readReg64 src)).setRFlags fl)) := by
  intro fl
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hsub1 : (X86.computeSub .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df).1 =
      rb.readReg64 dst - rb.readReg64 src := by
    simp only [X86.computeSub, and_opSizeMask_q64, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  have hres : X86.execInstPure (.alu .sub .Q64 (.reg dst) (.reg src)) bs.length s =
      { state := ((s.writeReg64 dst (rb.readReg64 dst - rb.readReg64 src)).setRFlags fl).setRip
          (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      CpuState.readRegSize, writeRmOperand, CpuState.writeRegSize]
    rw [state_readReg64_eq hrb dst, state_readReg64_eq hrb src, state_rflags_eq hrb, hrip]
    simp only [↓reduceIte, hsub1]; rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_xor32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {r : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg r) (.reg r), bs.length)) :
    let fl := (X86.computeLogicFlags .D32 0#64 rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rbFinal : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg64 r 0#64).setRFlags fl) rbFinal⌝ ∗
          regsOwn rbFinal)) := by
  intro fl
  refine reaches_step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hxor : (((s.readReg32 r).zeroExtend 64 ^^^ (s.readReg32 r).zeroExtend 64) &&& opSizeMask .D32) = 0#64 := by
    rw [BitVec.xor_self, BitVec.zero_and]
  have hres : X86.execInstPure (.alu .xor .D32 (.reg r) (.reg r)) bs.length s =
      { state := ((s.writeReg64 r 0#64).setRFlags fl).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := { af := true } } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      CpuState.readRegSize, writeRmOperand, CpuState.writeRegSize, CpuState.writeReg32,
      CpuState.writeReg64]
    rw [hxor, state_rflags_eq hrb, hrip]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_movsxd64_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsxd .Q64 dst (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst ((rb.readReg64 src).truncate 32 |>.signExtend 64))) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hse : (((rb.readReg64 src).truncate 32).zeroExtend 64).truncate 32 = (rb.readReg64 src).truncate 32 := by
    bv_omega
  have hres : X86.execInstPure (.movsxd .Q64 dst (.reg src)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (((rb.readReg64 src).truncate 32).signExtend 64)).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize,
      CpuState.readReg32, CpuState.writeRegSize, sext64]
    rw [show (OpSize.Q64 == OpSize.W16) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show s.regs.get src = rb.readReg64 src from state_readReg64_eq hrb src, hse, hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_movzx32_8_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64}
    {src : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.reg8 src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst ((rb.readReg8 src).zeroExtend 64))) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have htrunc : (((rb.readReg8 src).zeroExtend 64).truncate 32).zeroExtend 64 =
      (rb.readReg8 src).zeroExtend 64 := by bv_omega
  have hres : X86.execInstPure (.movzx .D32 .B8 dst (.reg8 src)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst ((rb.readReg8 src).zeroExtend 64)).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.writeRegSize,
      CpuState.writeReg32, CpuState.writeReg64, CpuState.setRip]
    rw [state_readReg8_eq hrb, htrunc, hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_test64_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {r : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r) (.reg r), bs.length)) :
    let fl := (X86.computeLogicFlags .Q64 (rb.readReg64 r) rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rbFinal : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags fl) rbFinal⌝ ∗
          regsOwn rbFinal)) := by
  intro fl
  refine reaches_step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hand : ((rb.readReg64 r &&& rb.readReg64 r) &&& opSizeMask .Q64) = rb.readReg64 r := by
    rw [BitVec.and_self, and_opSizeMask_q64]
  have hres : X86.execInstPure (.test .Q64 (.reg r) (.reg r)) bs.length s =
      { state := (s.setRFlags fl).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := { af := true } } := by
    dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize]
    rw [state_readReg64_eq hrb, hand, state_rflags_eq hrb, hrip]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_cmp64_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {lhs rhs : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg lhs) (.reg rhs), bs.length)) :
    let fl := (X86.computeSub .Q64 (rb.readReg64 lhs) (rb.readReg64 rhs) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn (rb.setRFlags fl)) := by
  intro fl
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hres : X86.execInstPure (.alu .cmp .Q64 (.reg lhs) (.reg rhs)) bs.length s =
      { state := (s.setRFlags fl).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize]
    rw [state_readReg64_eq hrb lhs, state_readReg64_eq hrb rhs, state_rflags_eq hrb, hrip]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_cmp64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)} {lhs : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg lhs) (.imm imm), bs.length)) :
    let fl := (X86.computeSub .Q64 (rb.readReg64 lhs) imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn (rb.setRFlags fl)) := by
  intro fl
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hres : X86.execInstPure (.alu .cmp .Q64 (.reg lhs) (.imm imm)) bs.length s =
      { state := (s.setRFlags fl).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize]
    rw [state_readReg64_eq hrb lhs, and_opSizeMask_q64, state_rflags_eq hrb, hrip]
    simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_cmp32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)} {lhs : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .D32 (.reg lhs) (.imm imm), bs.length)) :
    let fl := (X86.computeSub .D32 ((rb.readReg64 lhs).truncate 32 |>.zeroExtend 64)
      (imm &&& opSizeMask .D32) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn (rb.setRFlags fl)) := by
  intro fl
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hres : X86.execInstPure (.alu .cmp .D32 (.reg lhs) (.imm imm)) bs.length s =
      { state := (s.setRFlags fl).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      CpuState.readRegSize, CpuState.readReg32]
    rw [show s.regs.get lhs = rb.readReg64 lhs from state_readReg64_eq hrb lhs,
      state_rflags_eq hrb, hrip]
    simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_jcc_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length)) :
    let nextPc := if X86.evalCond cc rb.rflags then pc + BitVec.ofNat 64 bs.length + disp
                  else pc + BitVec.ofNat 64 bs.length
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb) := by
  intro nextPc
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hres : X86.execInstPure (.jccRel cc disp) bs.length s = EvalResult.pure (s.setRip nextPc) := by
    dsimp only [execInstPure, execInstWithSvc]
    rw [state_rflags_eq hrb, hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, hrb, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jmp_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpRel disp, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length + disp⌝ ∗ regsOwn rb) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hres : X86.execInstPure (.jmpRel disp) bs.length s =
      EvalResult.pure (s.setRip (pc + BitVec.ofNat 64 bs.length + disp)) := by
    dsimp only [execInstPure, execInstWithSvc]; rw [hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, hrb, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_nop {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.nop, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn rb) := by
  refine reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hres : X86.execInstPure .nop bs.length s =
      EvalResult.pure (s.setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc]; rw [hrip]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, hrb, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_load64_baseDisp {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base dst : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst v) ∗ ptsToU64 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.writeReg64 dst v) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, readOpSize,
      writeRmOperand, CpuState.writeRegSize]
    rw [haddr, hcr8, hr64, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_load64_ripRel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (ripRelAddr disp)), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst v) ∗ ptsToU64 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.writeReg64 dst v) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  have haddr : evalAddr s (ripRelAddr disp) bs.length = addr := by
    rw [evalAddr_ripRel, hrip]
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem (ripRelAddr disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, readOpSize,
      writeRmOperand, CpuState.writeRegSize]
    rw [haddr, hcr8, hr64, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_store64_reg_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU64 addr .full (rb.readReg64 src)) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb) (bsNew := AsmCore.leBytes64 (rb.readReg64 src))
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 (rb.readReg64 src)))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, writeOpSize]
    rw [state_readReg64_eq hrb src, haddr, hcw8, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes]
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 (rb.readReg64 src)).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [leBytes64_len]; decide)
  refine ⟨hrun, rfl, hrb, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_store64_reg_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs} {vOld : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU64 addr .full (rb.readReg64 src)) := by
  intro addr
  refine reaches_bupd ?_ (step_store64_reg_uninit hext hpos hle15 hdec)
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
    (X86.sepConj_mono X86.Entails.rfl (X86.ptsTo_to_uninit (addr := addr) (bs := AsmCore.leBytes64 vOld)))) ?_
  exact X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_frame_l _ _)) (X86.bupd_frame_l _ _)

theorem step_store64_imm_uninit {cfg : RunCfg} {pc disp v : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm v), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn rb ∗ ptsToU64 addr .full v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb) (bsNew := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm v)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 v))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, writeOpSize]
    rw [haddr, hcw8, and_opSizeMask_q64, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes]
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 v).length ≤ 2 ^ 64 := le_pow64_of_le16 (by rw [leBytes64_len]; decide)
  refine ⟨hrun, rfl, hrb, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_store64_imm_ptsTo {cfg : RunCfg} {pc disp vOld v : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm v), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn rb ∗ ptsToU64 addr .full v) := by
  intro addr
  refine reaches_bupd ?_ (step_store64_imm_uninit hext hpos hle15 hdec)
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
    (X86.sepConj_mono X86.Entails.rfl (X86.ptsTo_to_uninit (addr := addr) (bs := AsmCore.leBytes64 vOld)))) ?_
  exact X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_frame_l _ _)) (X86.bupd_frame_l _ _)

theorem step_store32_imm_ptsTo {cfg : RunCfg} {pc disp v : BitVec 64} {vOld : BitVec 32}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.imm v), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU32 addr .full (v.truncate 32)) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb) (bsOld := AsmCore.leBytes32 vOld) (bsNew := AsmCore.leBytes32 (v.truncate 32))
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hcw _ _ => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.imm v)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 (v.truncate 32)))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, writeOpSize]
    rw [haddr, hcw4, truncate32_and_opSizeMask_d32, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write32_eq_writeBytes]
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 (v.truncate 32)).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [leBytes32_len]; decide)
  refine ⟨hrun, rfl, hrb, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp64_mem_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let fl := (X86.computeSub .Q64 v imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags fl) ∗ ptsToU64 addr q v) := by
  intro addr fl
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.setRFlags fl) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres : X86.execInstPure (.alu .cmp .Q64 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      { state := (s.setRFlags fl).setRip (pc + BitVec.ofNat 64 bs.length)
        undefFlags := RFlagsMask.none } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize]
    rw [haddr, hcr8, hr64, and_opSizeMask_q64, state_rflags_eq hrb, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_mov_fs0_rax {cfg : RunCfg} {pc fsVal tpVal : BitVec 64} {rb : X86Regs} {dqFs q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) :
    let bs := [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ fsBaseOwnAt dqFs fsVal ∗ ptsToU64 fsVal q tpVal)
      (fun pc' => ⌜pc' = pc + 9#64⌝ ∗ regsOwn (rb.writeReg64 .rax tpVal) ∗
        fsBaseOwnAt dqFs fsVal ∗ ptsToU64 fsVal q tpVal) := by
  intro bs
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_fs_read (nextPc := pc + 9#64) (addr := fsVal) (fsVal := fsVal) (bs := bs)
      (inst := .mov .Q64 (.reg .rax) (.mem { seg := .fs, disp := 0#64 }))
      (rb := rb) (rb' := rb.writeReg64 .rax tpVal) (dqFs := dqFs) (q := q)
      (memBs := AsmCore.leBytes64 tpVal) (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) decode_mov_fs0_rax fun s hrun hrip hrb hfs hcr hbytes => ?_)
  have haddr : evalAddr s { seg := .fs, disp := 0#64 } bs.length = fsVal := by
    simp [evalAddr, evalEffectiveOffset, hfs]
  have hr64 : s.mem.read64 fsVal = tpVal := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead fsVal 8 = true := hcr
  have hres : X86.execInstPure (.mov .Q64 (.reg .rax) (.mem { seg := .fs, disp := 0#64 })) bs.length s =
      EvalResult.pure ((s.writeReg64 .rax tpVal).setRip (pc + 9#64)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, readOpSize,
      writeRmOperand, CpuState.writeRegSize]
    rw [haddr, hcr8, hr64, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_lock_cmpxchg64_ripRel_eq {cfg : RunCfg} {pc disp vOld : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .Q64 (ripRelAddr disp) (.reg src), bs.length))
    (hEq : rb.readReg64 .rax = vOld) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let fl := (X86.computeSub .Q64 vOld vOld false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags fl) ∗ ptsToU64 addr .full (rb.readReg64 src)) := by
  intro addr fl
  have hzf : (X86.computeSub .Q64 vOld vOld false rb.rflags.df).2.zf = true := by
    simp [X86.computeSub, X86.opSizeMask, X86.OpSize.bits]
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.setRFlags fl) (bsOld := AsmCore.leBytes64 vOld)
      (bsNew := AsmCore.leBytes64 (rb.readReg64 src))
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hcw hcr hbytes => ?_)
  have haddr : evalAddr s (ripRelAddr disp) bs.length = addr := by
    rw [evalAddr_ripRel, hrip]
  have hr64 : s.mem.read64 addr = vOld := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hrax : s.readReg64 .rax = vOld := by rw [state_readReg64_eq hrb, hEq]
  have hres : X86.execInstPure (.lockCmpxchg .Q64 (ripRelAddr disp) (.reg src)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 (rb.readReg64 src)))).setRFlags fl).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalCmpxchg, readRmOperand, readOpSize,
      writeRmOperand, writeOpSize, CpuState.readRegSize]
    rw [haddr, hcr8, hr64, hrax, state_readReg64_eq hrb src, state_rflags_eq hrb, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hzf, hcw8, mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 (rb.readReg64 src)).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [leBytes64_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_lock_cmpxchg32_baseDisp_eq {cfg : RunCfg} {pc disp : BitVec 64} {vOld : BitVec 32}
    {bs : List (BitVec 8)} {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .D32 (baseDispAddr base disp) (.reg src), bs.length))
    (hEq : (rb.readReg64 .rax).truncate 32 = vOld) :
    let addr := rb.readReg64 base + disp
    let fl := (X86.computeSub .D32 (vOld.zeroExtend 64) (vOld.zeroExtend 64) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags fl) ∗ ptsToU32 addr .full ((rb.readReg64 src).truncate 32)) := by
  intro addr fl
  have hzf : (X86.computeSub .D32 (vOld.zeroExtend 64) (vOld.zeroExtend 64) false rb.rflags.df).2.zf = true := by
    simp [X86.computeSub, X86.opSizeMask, X86.OpSize.bits]
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.setRFlags fl) (bsOld := AsmCore.leBytes32 vOld)
      (bsNew := AsmCore.leBytes32 ((rb.readReg64 src).truncate 32))
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hcw hcr hbytes => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hr32 : s.mem.read32 addr = vOld := read32_of_leBytes hbytes
  have hcr4 : s.mem.canRead addr 4 = true := hcr
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hrax : s.readReg32 .rax = vOld := by
    change (s.regs.get .rax).truncate 32 = vOld
    rw [show s.regs.get .rax = rb.readReg64 .rax from state_readReg64_eq hrb .rax, hEq]
  have hsrc : ((s.readReg32 src).zeroExtend 64).truncate 32 = (rb.readReg64 src).truncate 32 := by
    change (((s.regs.get src).truncate 32).zeroExtend 64).truncate 32 = _
    rw [show s.regs.get src = rb.readReg64 src from state_readReg64_eq hrb src]; bv_omega
  have hres : X86.execInstPure (.lockCmpxchg .D32 (baseDispAddr base disp) (.reg src)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 ((rb.readReg64 src).truncate 32)))).setRFlags fl).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalCmpxchg, readRmOperand, readOpSize,
      writeRmOperand, writeOpSize, CpuState.readRegSize]
    rw [haddr, hcr4, hr32, hrax, state_rflags_eq hrb, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hzf, hcw4, hsrc, mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 ((rb.readReg64 src).truncate 32)).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [leBytes32_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_xchgMem32_baseDisp {cfg : RunCfg} {pc disp : BitVec 64} {vOld : BitVec 32}
    {bs : List (BitVec 8)} {base reg : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.xchgMem .D32 (baseDispAddr base disp) (.reg reg), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 reg (vOld.zeroExtend 64)) ∗
        ptsToU32 addr .full ((rb.readReg64 reg).truncate 32)) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.writeReg64 reg (vOld.zeroExtend 64))
      (bsOld := AsmCore.leBytes32 vOld)
      (bsNew := AsmCore.leBytes32 ((rb.readReg64 reg).truncate 32))
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hcw hcr hbytes => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hr32 : s.mem.read32 addr = vOld := read32_of_leBytes hbytes
  have hcr4 : s.mem.canRead addr 4 = true := hcr
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hregT : ((s.readReg32 reg).zeroExtend 64).truncate 32 = (rb.readReg64 reg).truncate 32 := by
    change (((s.regs.get reg).truncate 32).zeroExtend 64).truncate 32 = _
    rw [show s.regs.get reg = rb.readReg64 reg from state_readReg64_eq hrb reg]; bv_omega
  have hvOldT : ((vOld.zeroExtend 64).truncate 32).zeroExtend 64 = vOld.zeroExtend 64 := by bv_omega
  have hres : X86.execInstPure (.xchgMem .D32 (baseDispAddr base disp) (.reg reg)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 ((rb.readReg64 reg).truncate 32)))).writeReg64
        reg (vOld.zeroExtend 64)).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOpSize,
      writeRmOperand, writeOpSize, CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32,
      CpuState.writeReg64, CpuState.setRip]
    rw [haddr, hcr4, hr32, hcw4, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hregT, hvOldT, mem_write32_eq_writeBytes]
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 ((rb.readReg64 reg).truncate 32)).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [leBytes32_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_inc64_mem_baseDisp {cfg : RunCfg} {pc disp vOld : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .inc .Q64 (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let fl0 := (X86.computeAdd .Q64 vOld 1#64 false rb.rflags.df).2
    let fl := { fl0 with cf := rb.rflags.cf }
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags fl) ∗ ptsToU64 addr .full (vOld + 1#64)) := by
  intro addr fl0 fl
  have hadd1 : (X86.computeAdd .Q64 vOld 1#64 false rb.rflags.df).1 = vOld + 1#64 := by
    simp only [X86.computeAdd, and_opSizeMask_q64, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.setRFlags fl) (bsOld := AsmCore.leBytes64 vOld)
      (bsNew := AsmCore.leBytes64 (vOld + 1#64))
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hcw hcr hbytes => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hr64 : s.mem.read64 addr = vOld := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure (.unary .inc .Q64 (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 (vOld + 1#64)))).setRFlags fl).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, readOpSize,
      writeRmOperand, writeOpSize]
    rw [haddr, hcr8, hr64, state_rflags_eq hrb, hcw8, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadd1, mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 (vOld + 1#64)).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [leBytes64_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_dec32_mem_baseDisp {cfg : RunCfg} {pc disp : BitVec 64} {vOld : BitVec 32}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .dec .D32 (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let fl0 := (X86.computeSub .D32 (vOld.zeroExtend 64) 1#64 false rb.rflags.df).2
    let fl := { fl0 with cf := rb.rflags.cf }
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags fl) ∗ ptsToU32 addr .full (vOld - 1#32)) := by
  intro addr fl0 fl
  have hsub1 : (X86.computeSub .D32 (vOld.zeroExtend 64) 1#64 false rb.rflags.df).1.truncate 32 =
      vOld - 1#32 := by
    simp only [X86.computeSub, truncate32_and_opSizeMask_d32, zeroExtend_and_opSizeMask_d32,
      show (1#64 &&& X86.opSizeMask .D32) = 1#64 from rfl,
      Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    bv_omega
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.setRFlags fl) (bsOld := AsmCore.leBytes32 vOld)
      (bsNew := AsmCore.leBytes32 (vOld - 1#32))
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hcw hcr hbytes => ?_)
  have haddr : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    rw [evalAddr_baseDisp, state_readReg64_eq hrb]
  have hr32 : s.mem.read32 addr = vOld := read32_of_leBytes hbytes
  have hcr4 : s.mem.canRead addr 4 = true := hcr
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.unary .dec .D32 (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 (vOld - 1#32)))).setRFlags fl).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, readOpSize,
      writeRmOperand, writeOpSize]
    rw [haddr, hcr4, hr32, state_rflags_eq hrb, hcw4, hrip]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub1, mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 (vOld - 1#32)).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [leBytes32_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem step_call_ind_reg {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {tgt : Reg64}
    {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.reg tgt), bs.length)) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let newRsp := rb.readReg64 .rsp - 8#64
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = rb.readReg64 tgt⌝ ∗
        regsOwn (rb.writeReg64 .rsp newRsp) ∗ retSlot newRsp nextRip) := by
  intro nextRip newRsp
  refine Reaches.mono_post (fun _ => X86.Entails.trans elim_agreeExcept_zero
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.Entails.of_eq (retSlot_eq_ptsTo newRsp nextRip).symm))))
    (Reaches.step_mem_write_uninit (nextPc := rb.readReg64 tgt)
      (rb' := rb.writeReg64 .rsp newRsp) (bsNew := AsmCore.leBytes64 nextRip)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  have hcw8 : s.mem.canWrite newRsp 8 = true := hcw
  have hres : X86.execInstPure (.callInd (.reg tgt)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes newRsp (AsmCore.leBytes64 nextRip))).writeReg64
        .rsp newRsp).setRip (rb.readReg64 tgt)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, writeOpSize,
      OpSize.bytes]
    rw [state_readReg64_eq hrb tgt, state_readReg64_eq hrb .rsp, hrip]
    have hcw' : s.mem.canWrite (rb.readReg64 .rsp - 8#64) 8 = true := hcw8
    rw [hcw']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [leBytes64_len]; decide)
  refine ⟨hrun, rfl, ?_, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

theorem call_ind_reg_fnSpecAt {runCfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {tgt : Reg64} {ctx : X86.SepProp} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hext : runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.reg tgt), bs.length))
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false) (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (rb.readReg64 tgt) ctx fnSpec) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    Reaches runCfg pc
      (codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        regsOwn rb ∗ stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' => ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          regsOwn rb' ∗ stackBytes (rb.readReg64 .rsp) cap ∗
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
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8) ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_left _ hSplit)))))) (by sep_perm)) ?_
  have hStep := step_call_ind_reg (cfg := runCfg) (pc := pc) (bs := bs) (tgt := tgt) (rb := rb)
    hext hpos hle15 hdec
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc1 => ?_
  refine X86.Reaches.mono_pre
    (P' := ⌜pc1 = rb.readReg64 tgt⌝ ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rbEntry ∗ X86.retSlot (rbEntry.readReg64 .rsp) nextRip ∗
        X86.stackBytes (rbEntry.readReg64 .rsp) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rbEntry)))
    (by
      have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
      have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
        readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
      rw [hRspEntry, hArgsEq]
      change (((⌜pc1 = rb.readReg64 tgt⌝ ∗ X86.regsOwn rbEntry ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ∗ _) ⊢ _)
      sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  subst hpc1
  have hAlignEntry : X86.rspAlignedEntry (rbEntry.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hAlign hRspGe
  have hCall := hCallee rbEntry nextRip (cap - 8) hAlignEntry hDf (by omega)
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hCall)
  have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
  have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
    readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
  rw [hRspEntry, hArgsEq]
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
  refine X86.Entails.trans
    (by sep_perm :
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

/-- Step a leading 7-byte `mov sym@GOTPCREL(%rip), %rbx` (`[0x48, 0x8b, 0x1d, disp32]`)
    across all three static-linker encodings (unrelaxed GOT load, `mov->lea`, `mov->imm32`). -/
theorem step_head_gotMov_rbx_in_ctx {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r : RelocSite} {rest : List RelocSite}
    {ctx R : X86.SepProp} [X86.SepPersistent ctx] {rb : X86Regs} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hsort : sortRelocsByOffset atom.relocs = r :: rest)
    (hgot : r.kind.isGotPcRel = true) (hge3 : 3 ≤ r.offset) (hadd : r.addend = -4)
    (hOrig : (atom.bytes.drop (r.offset - 3)).take 3 = [0x48#8, 0x8B#8, 0x1D#8])
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hCode : ctx ⊢ X86.codeAt (pl.atomAddr atom.id) linkedBytes)
    (hGotSlot : ctx ⊢ GotSlotFrozen pl r.target)
    (hext : cfg.prog.externAt? (pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3)) = none)
    (hcont :
      Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset + 4))
        (ctx ∗ regsOwn (rb.writeReg64 .rbx (pl.targetBase r.target)) ∗ R) post) :
    Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3))
      (ctx ∗ regsOwn rb ∗ R) post := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, hbound, htake7, hchk⟩ :=
    codeAtomRealizesSlice_head_got7 hreal hsort hgot hge3 hOrig
  have hlenEq := codeAtomRealizesSlice_len hreal
  have hlen264 : linkedBytes.length ≤ 2 ^ 64 := by
    have hlt := (pl.atomAddr atom.id).isLt
    unfold codeAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hreal
    have h48 := hreal.1.2
    rw [hlenEq]; omega
  have hbaseTarget : pl.codeTargetBase r.target = pl.targetBase r.target := by
    simp [X86.ObjLink.LinkPlacement.codeTargetBase, hdef]
  have hpc7 : pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3) + 7#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset + 4) := by
    have : r.offset - 3 + 7 = r.offset + 4 := by omega
    rw [← this]; change pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3) + BitVec.ofNat 64 7 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3 + 7)
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have hsub := X86.Entails.trans hCode (codeAt_subslice (base := pl.atomAddr atom.id)
    (bs := linkedBytes) (off := r.offset - 3) (len := 7) (by omega) hlen264)
  rw [htake7] at hsub
  unfold checkGotWindow7 at hchk
  cases hdet : detectGotRelaxBytes 0x8B#8 0x1D#8 s1 s2 s6 (some 0x48#8) (some s0) with
  | none =>
    rw [hdet] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hrange⟩, hpatch⟩
    have hword : (s6 ++ s5 ++ s4 ++ s3 : BitVec 32) =
        X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.gotSlot r.target) r.addend := by
      have hp : patchCodeRelocBytes r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.gotSlot r.target) r.addend =
          X86.Obj.leBytes32 (X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.gotSlot r.target) r.addend) := by
        cases hk : r.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hgot; all_goals rfl
      rw [hp] at hpatch
      have := congrArg (fun l => X86.Obj.word32OfBytesLE l 0) hpatch
      rwa [reloc_word32OfBytesLE_eq, ProofLib.X86.Lowering.word32OfBytesLE_leBytes32] at this
    have hgotAddr : pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3) + 7#64 +
        (s6 ++ s5 ++ s4 ++ s3 : BitVec 32).signExtend 64 = pl.gotSlot r.target := by
      rw [hpc7, hword, hadd]
      have hse := pcRel_target_eq (k := r.kind) (Or.inr (Or.inr hgot))
        (base := pl.atomAddr atom.id) (target := pl.gotSlot r.target)
        (relocOff := r.offset) (nextOff := r.offset + 4) (addend := r.addend) hrange
      rw [hadd] at hse
      have h0 : (-4 : Int) + ((r.offset + 4 : Nat) - (r.offset : Nat)) = 0 := by omega
      rw [h0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hse
      exact hse
    have hstep := step_load64_ripRel (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3))
      (disp := (s6 ++ s5 ++ s4 ++ s3 : BitVec 32).signExtend 64)
      (bs := [0x48#8, 0x8B#8, 0x1D#8, s3, s4, s5, s6]) (dst := .rbx) (rb := rb)
      (q := .discarded) (v := pl.targetBase r.target)
      hext (by simp) (by simp) (decode_mov_rbx_rip32 s3 s4 s5 s6)
    rw [show ([0x48#8, 0x8B#8, 0x1D#8, s3, s4, s5, s6] : List (BitVec 8)).length = 7 from rfl,
      hgotAddr, hpc7] at hstep
    have hGotPts : ctx ⊢ X86.ptsToU64 (pl.gotSlot r.target) .discarded (pl.targetBase r.target) :=
      X86.Entails.trans hGotSlot X86.Entails.rfl
    have hpreCtx : (ctx ∗ regsOwn rb ∗ R) ⊢
        ((X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3))
          [0x48#8, 0x8B#8, 0x1D#8, s3, s4, s5, s6] ∗ regsOwn rb ∗
          X86.ptsToU64 (pl.gotSlot r.target) .discarded (pl.targetBase r.target)) ∗ (ctx ∗ R)) := by
      have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
      have hdup2 := X86.Entails.trans hdup (X86.sepConj_mono X86.Entails.rfl
        (X86.Entails.trans hdup (X86.sepConj_mono hsub hGotPts)))
      exact X86.Entails.trans (X86.sepConj_mono hdup2 X86.Entails.rfl) (by sep_perm)
    refine reaches_conseq hpreCtx (fun _ => X86.Entails.rfl)
      (bind_at (reaches_conseq X86.Entails.rfl
        (fun pc' => (by sep_perm :
          ((⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset + 4)⌝ ∗
            regsOwn (rb.writeReg64 .rbx (pl.targetBase r.target)) ∗
            X86.ptsToU64 (pl.gotSlot r.target) .discarded (pl.targetBase r.target)) ∗ (ctx ∗ R)) ⊢
          (⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset + 4)⌝ ∗
            (X86.ptsToU64 (pl.gotSlot r.target) .discarded (pl.targetBase r.target) ∗
              (ctx ∗ regsOwn (rb.writeReg64 .rbx (pl.targetBase r.target)) ∗ R)))))
        (reaches_frame (ctx ∗ R) hstep)) ?_)
    exact reaches_conseq (X86.sepConj_elim_right _ _) (fun _ => X86.Entails.rfl) hcont
  | some rk =>
    rw [hdet] at hchk
    cases rk with
    | movToLea =>
      have hs12 : s1 = 0x8D#8 ∧ s2 = 0x1D#8 := by
        unfold detectGotRelaxBytes at hdet
        simp only [beq_iff_eq] at hdet
        split at hdet
        · split at hdet
          · rename_i hEq
            simp only [Bool.and_eq_true, beq_iff_eq] at hEq
            exact hEq
          · split at hdet <;> simp at hdet
        · simp at hdet
      rcases hs12 with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, gotRelaxDispOk] at hchk
      rcases hchk with ⟨rfl, hrange, hpatch⟩
      have hword : (s6 ++ s5 ++ s4 ++ s3 : BitVec 32) =
          X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.codeTargetBase r.target) r.addend := by
        have := congrArg (fun l => X86.Obj.word32OfBytesLE l 0) hpatch
        simp only [patchCodeRelocBytes, X86.Obj.relocPatchBytes] at this
        rwa [reloc_word32OfBytesLE_eq, ProofLib.X86.Lowering.word32OfBytesLE_leBytes32] at this
      have hvalEq : pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3) + 7#64 +
          (s6 ++ s5 ++ s4 ++ s3 : BitVec 32).signExtend 64 = pl.targetBase r.target := by
        rw [hpc7, hword, hadd, hbaseTarget]
        have hse := pcRel_target_eq (k := .pc32) (Or.inl rfl)
          (base := pl.atomAddr atom.id) (target := pl.codeTargetBase r.target)
          (relocOff := r.offset) (nextOff := r.offset + 4) (addend := r.addend) hrange
        rw [hadd, hbaseTarget] at hse
        have h0 : (-4 : Int) + ((r.offset + 4 : Nat) - (r.offset : Nat)) = 0 := by omega
        rw [h0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hse
        exact hse
      have hstep := step_lea64_ripRel (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3))
        (disp := (s6 ++ s5 ++ s4 ++ s3 : BitVec 32).signExtend 64)
        (bs := [0x48#8, 0x8D#8, 0x1D#8, s3, s4, s5, s6]) (dst := .rbx) (rb := rb)
        hext (by simp) (by simp) (decode_lea_rbx_rip32 s3 s4 s5 s6)
      rw [show ([0x48#8, 0x8D#8, 0x1D#8, s3, s4, s5, s6] : List (BitVec 8)).length = 7 from rfl,
        hvalEq, hpc7] at hstep
      exact step_code_in_ctx hsub hstep hcont
    | movToImm32 hasRex =>
      have hs012 : s0 = 0x48#8 ∧ s1 = 0xC7#8 ∧ s2 = 0xC3#8 ∧ hasRex = true := by
        unfold detectGotRelaxBytes at hdet
        simp only [beq_iff_eq] at hdet
        split at hdet
        · split at hdet
          · simp at hdet
          · split at hdet
            · rename_i hs1
              split at hdet
              · rename_i hs2
                simp only [show (0x48#8 &&& 0xf0#8) = 0x40#8 by decide, ↓reduceIte] at hdet
                split at hdet
                · rename_i hs0
                  simp only [Option.some.injEq, X86.ObjLink.GotRelaxKind.movToImm32.injEq] at hdet
                  exact ⟨by simpa [expectedMovImmRex] using hs0, hs1,
                    by simpa using hs2, hdet.symm⟩
                · simp at hdet
              · simp at hdet
            · simp at hdet
        · simp at hdet
      rcases hs012 with ⟨rfl, rfl, rfl, rfl⟩
      simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨hrange, hpatch⟩
      have hword : (s6 ++ s5 ++ s4 ++ s3 : BitVec 32) =
          X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.codeTargetBase r.target) (r.addend + 4) := by
        have := congrArg (fun l => X86.Obj.word32OfBytesLE l 0) hpatch
        simp only [patchCodeRelocBytes, X86.Obj.relocPatchBytes] at this
        rwa [reloc_word32OfBytesLE_eq, ProofLib.X86.Lowering.word32OfBytesLE_leBytes32] at this
      have hvalEq : (s6 ++ s5 ++ s4 ++ s3 : BitVec 32).signExtend 64 = pl.targetBase r.target := by
        rw [hword]
        have hse := signExtend64_relocWord32_abs32s
          (pc := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (target := pl.codeTargetBase r.target) (addend := r.addend + 4) hrange
        rw [hse, hadd, hbaseTarget]
        simp
      have hstep := step_mov64_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3))
        (v := (s6 ++ s5 ++ s4 ++ s3 : BitVec 32).signExtend 64)
        (bs := [0x48#8, 0xC7#8, 0xC3#8, s3, s4, s5, s6]) (dst := .rbx) (rb := rb)
        hext (by simp) (by simp) (decode_mov_rbx_imm32s s3 s4 s5 s6)
      rw [show ([0x48#8, 0xC7#8, 0xC3#8, s3, s4, s5, s6] : List (BitVec 8)).length = 7 from rfl,
        hvalEq, hpc7] at hstep
      exact step_code_in_ctx hsub hstep hcont
    | callAddr32 | callNop | jmpAddr32 | jmpNop =>
      unfold detectGotRelaxBytes at hdet
      simp only [beq_iff_eq] at hdet
      split at hdet
      · split at hdet
        · simp at hdet
        · split at hdet
          · split at hdet
            · simp only [show (0x48#8 &&& 0xf0#8) = 0x40#8 by decide, ↓reduceIte] at hdet
              split at hdet <;> simp at hdet
            · simp at hdet
          · simp at hdet
      · simp at hdet

end

end CaseStudies.Hashbrown.X86
