/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.TlsTp
public import VerifiedLibraries.MuslX86.Proofs.TlsCopy
import VerifiedLibraries.MuslX86.Proofs.Exit
import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import VerifiedLibraries.MuslX86.Proofs.Leaves

/-!
# Static Libc Startup Proof (`VerifiedLibraries.MuslX86.Proofs.TlsInit`)

Re-exports `TlsTp` (`__init_tp`) and `TlsCopy` (`__copy_tls`, `__init_tls`), and proves
`init_libc_fnSpecAt` (`__init_libc` clearing `aux[38]` via `memset`, scanning `envp`/`auxv`/`argv[0]`,
calling `__init_tls` and `__init_ssp`, and delivering `fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl)`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open AsmCore.Process
open X86 X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

/-! ## 5. `__init_libc` (`init_libcAtom`) -/

private theorem rflags_zf_setRFlags (rb : X86Regs) (rf : RFlags) : (rb.setRFlags rf).rflags.zf = rf.zf := rfl
private theorem ptsToU64G_eq_x86 (a : BitVec 64) (q : Dfrac) (v : BitVec 64) :
    AtomSep.ptsToU64G (Prop_ := X86.SepProp) a q v = X86.ptsToU64 a q v := rfl
private theorem x86_platformBytes_le_tls : x86ElfCfg.platformBytes.length ≤ 8 := by decide
private theorem x86_taskSize_lt_tls : x86Assumptions.taskSize < 2 ^ 64 := by decide

private theorem bss8_to_ptsToU64 {atom : ObjDataAtom} {pl : LinkPlacement}
    (_hk : atom.kind = .bss) (hsz : atom.size = 8) :
    BssDataAtomInit atom pl ⊢ X86.ptsToU64 (pl.atomAddr atom.id) .full 0#64 := by
  unfold BssDataAtomInit AtomSep.ObjLink.BssDataAtomInitG
  change X86.ptsTo (pl.atomAddr atom.id) .full (List.replicate atom.size 0#8) ⊢ _
  rw [hsz]; exact X86.Entails.rfl

private theorem libc_bss_split (pl : LinkPlacement) (hlibc : pl.symAddr "__libc" = pl.atomAddr libcAtomId) :
    BssDataAtomInit libcAtom pl ⊢
      X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
      X86.ptsTo (pl.symAddr "__libc" + 0x08#64) .full (List.replicate 8 0#8) ∗
      X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
      X86.ptsTo (pl.symAddr "__libc" + 0x18#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (pl.symAddr "__libc" + 0x20#64) .full (List.replicate 8 0#8) ∗
      X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
      X86.ptsTo (pl.symAddr "__libc" + 0x30#64) .full (List.replicate 8 0#8) := by
  unfold BssDataAtomInit AtomSep.ObjLink.BssDataAtomInitG
  change X86.ptsTo (pl.atomAddr libcAtomId) .full (List.replicate 104 0#8) ⊢ _
  rw [← hlibc]
  let a := pl.symAddr "__libc"
  have ha : ∀ x y : Nat, a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) :=
    fun x y => bv64_add_ofNat a x y
  rw [ptsTo_zero_split a (k := 1) (by omega) (by decide),
      ptsTo_zero_split (a + 1#64) (k := 7) (by omega) (by decide), ha,
      ptsTo_zero_split (a + 8#64) (k := 8) (by omega) (by decide), ha,
      ptsTo_zero_split (a + 16#64) (k := 8) (by omega) (by decide), ha,
      ptsTo_zero_split (a + 24#64) (k := 8) (by omega) (by decide), ha,
      ptsTo_zero_split (a + 32#64) (k := 8) (by omega) (by decide), ha,
      ptsTo_zero_split (a + 40#64) (k := 8) (by omega) (by decide), ha,
      ptsTo_zero_split (a + 48#64) (k := 8) (by omega) (by decide), ha]
  exact X86.Entails.trans (by sep_perm : _ ⊢
    (X86.ptsTo a .full (List.replicate 1 0#8) ∗
     X86.ptsTo (a + 0x08#64) .full (List.replicate 8 0#8) ∗
     X86.ptsToU64 (a + 0x10#64) .full 0#64 ∗
     X86.ptsTo (a + 0x18#64) .full (List.replicate 8 0#8) ∗
     X86.ptsTo (a + 0x20#64) .full (List.replicate 8 0#8) ∗
     X86.ptsToU64 (a + 0x28#64) .full 0#64 ∗
     X86.ptsTo (a + 0x30#64) .full (List.replicate 8 0#8)) ∗ _) (X86.sepConj_elim_left _ _)

/-- Ownership of the stack-allocated `size_t aux[38]` array (`304` bytes). -/
@[irreducible] private def auxArray (base : BitVec 64) (aux : List (BitVec 64)) : X86.SepProp :=
  X86.ptsTo base .full (aux.flatMap AsmCore.leBytes64)

private theorem flatMap_leBytes64_length (xs : List (BitVec 64)) :
    (xs.flatMap AsmCore.leBytes64).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, AtomSep.Pure.leBytes64_length, ih]; omega

private theorem replicate_8_eq_flatMap_leBytes64 (n : Nat) :
    List.replicate (8 * n) (0#8 : BitVec 8) = (List.replicate n (0#64 : BitVec 64)).flatMap AsmCore.leBytes64 := by
  have hrepAdd : ∀ a b : Nat, List.replicate (a + b) (0#8 : BitVec 8) = List.replicate a 0#8 ++ List.replicate b 0#8 := by
    intro a b; induction a with
    | zero => simp
    | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, hrepAdd,
      show List.replicate (k + 1) (0#64 : BitVec 64) = 0#64 :: List.replicate k 0#64 from List.replicate_succ,
      List.flatMap_cons, ← ih]; rfl

private theorem auxArray_replicate_zero (base : BitVec 64) :
    X86.ptsTo base .full (List.replicate 304 0#8) = auxArray base (List.replicate 38 0#64) := by
  unfold auxArray; rw [show (304 : Nat) = 8 * 38 from rfl, replicate_8_eq_flatMap_leBytes64]

private theorem auxArray_focus (base : BitVec 64) (aux : List (BitVec 64))
    {k : Nat} (hk : k < aux.length) (h38 : aux.length ≤ 38) :
    auxArray base aux =
      (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * k)) .full (aux[k]'hk) ∗
       X86.ptsTo base .full ((aux.take k).flatMap AsmCore.leBytes64) ∗
       X86.ptsTo (base + BitVec.ofNat 64 (8 * (k + 1))) .full ((aux.drop (k + 1)).flatMap AsmCore.leBytes64)) := by
  unfold auxArray
  have hsp : aux = aux.take k ++ ([aux[k]'hk] ++ aux.drop (k + 1)) := by
    have h1 := (List.take_append_drop k aux).symm
    have h2 : aux.drop k = aux[k]'hk :: aux.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [h2] at h1; exact h1
  have hlen1 : ((aux.take k).flatMap AsmCore.leBytes64).length = 8 * k := by
    rw [flatMap_leBytes64_length, List.length_take_of_le (by omega)]
  have hlen2 : (([aux[k]'hk] ++ aux.drop (k + 1)).flatMap AsmCore.leBytes64).length ≤ 2 ^ 64 := by
    rw [flatMap_leBytes64_length]; simp; omega
  have hlenDrop : ((aux.drop (k + 1)).flatMap AsmCore.leBytes64).length ≤ 304 := by
    rw [flatMap_leBytes64_length, List.length_drop]; omega
  calc X86.ptsTo base .full (aux.flatMap AsmCore.leBytes64)
      = X86.ptsTo base .full ((aux.take k).flatMap AsmCore.leBytes64 ++
          (([aux[k]'hk] ++ aux.drop (k + 1)).flatMap AsmCore.leBytes64)) := by
          rw [← List.flatMap_append, ← hsp]
    _ = (X86.ptsTo base .full ((aux.take k).flatMap AsmCore.leBytes64) ∗
          X86.ptsTo (base + BitVec.ofNat 64 (8 * k)) .full (([aux[k]'hk] ++ aux.drop (k + 1)).flatMap AsmCore.leBytes64)) := by
          rw [X86.ptsTo_append (by rw [hlen1, flatMap_leBytes64_length]; simp; omega), hlen1]
    _ = (X86.ptsTo base .full ((aux.take k).flatMap AsmCore.leBytes64) ∗
          (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * k)) .full (aux[k]'hk) ∗
           X86.ptsTo (base + BitVec.ofNat 64 (8 * (k + 1))) .full ((aux.drop (k + 1)).flatMap AsmCore.leBytes64))) := by
          rw [List.flatMap_append, X86.ptsTo_append (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, AtomSep.Pure.leBytes64_length]; omega)]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, AtomSep.Pure.leBytes64_length, bv64_add_ofNat,
            show 8 * k + 8 = 8 * (k + 1) by omega]; rfl
    _ = _ := by rw [← X86.sepConj_assoc, X86.sepConj_comm (X86.ptsTo base .full _), X86.sepConj_assoc]

private theorem auxArray_unfocus (base : BitVec 64) (aux : List (BitVec 64))
    {k : Nat} (hk : k < aux.length) (h38 : aux.length ≤ 38) (v : BitVec 64) :
    (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * k)) .full v ∗
     X86.ptsTo base .full ((aux.take k).flatMap AsmCore.leBytes64) ∗
     X86.ptsTo (base + BitVec.ofNat 64 (8 * (k + 1))) .full ((aux.drop (k + 1)).flatMap AsmCore.leBytes64)) =
    auxArray base (aux.set k v) := by
  have hlen : (aux.set k v).length = aux.length := List.length_set
  have hk' : k < (aux.set k v).length := by omega
  have h := auxArray_focus base (aux.set k v) hk' (by omega)
  have hget : (aux.set k v)[k]'hk' = v := List.getElem_set_self hk'
  have htake : (aux.set k v).take k = aux.take k := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hik : i < k := by simp at hi2; omega
    simp [List.getElem_take, List.getElem_set_ne (by omega : k ≠ i)]
  have hdrop : (aux.set k v).drop (k + 1) = aux.drop (k + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp [List.getElem_drop, List.getElem_set_ne (by omega : k ≠ k + 1 + i)]
  rw [hget, htake, hdrop] at h; exact h.symm

private theorem auxArray_focus3 (base : BitVec 64) (aux : List (BitVec 64))
    (h38 : aux.length = 38) :
    auxArray base aux =
      (X86.ptsToU64 (base + 0x18#64) .full (aux[3]'(by omega)) ∗
       X86.ptsToU64 (base + 0x20#64) .full (aux[4]'(by omega)) ∗
       X86.ptsToU64 (base + 0x28#64) .full (aux[5]'(by omega)) ∗
       X86.ptsTo base .full ((aux.take 3).flatMap AsmCore.leBytes64) ∗
       X86.ptsTo (base + 0x30#64) .full ((aux.drop 6).flatMap AsmCore.leBytes64)) := by
  unfold auxArray
  have hsp : aux = aux.take 3 ++ ([aux[3]'(by omega), aux[4]'(by omega), aux[5]'(by omega)] ++ aux.drop 6) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    by_cases h3 : i < 3
    · rw [List.getElem_append_left (by simp; omega)]; simp [List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      have ht : (aux.take 3).length = 3 := by simp; omega
      simp only [ht]
      by_cases h6 : i < 6
      · rw [List.getElem_append_left (by simp; omega)]
        have : i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases this with rfl | rfl | rfl <;> rfl
      · rw [List.getElem_append_right (by simp; omega)]
        simp [List.getElem_drop, show 6 + (i - 3 - 3) = i by omega]
  have hlen3 : ((aux.take 3).flatMap AsmCore.leBytes64).length = 24 := by
    rw [flatMap_leBytes64_length, List.length_take_of_le (by omega)]
  have hlenDrop6 : ((aux.drop 6).flatMap AsmCore.leBytes64).length = 256 := by
    rw [flatMap_leBytes64_length, List.length_drop, h38]
  calc X86.ptsTo base .full (aux.flatMap AsmCore.leBytes64)
      = X86.ptsTo base .full ((aux.take 3).flatMap AsmCore.leBytes64 ++
          (([aux[3]'(by omega), aux[4]'(by omega), aux[5]'(by omega)] ++ aux.drop 6).flatMap AsmCore.leBytes64)) := by
          rw [← List.flatMap_append, ← hsp]
    _ = (X86.ptsTo base .full ((aux.take 3).flatMap AsmCore.leBytes64) ∗
          X86.ptsTo (base + 0x18#64) .full (([aux[3]'(by omega), aux[4]'(by omega), aux[5]'(by omega)] ++ aux.drop 6).flatMap AsmCore.leBytes64)) := by
          rw [X86.ptsTo_append (by rw [hlen3, flatMap_leBytes64_length]; simp [h38]), hlen3]
    _ = (X86.ptsTo base .full ((aux.take 3).flatMap AsmCore.leBytes64) ∗
          X86.ptsToU64 (base + 0x18#64) .full (aux[3]'(by omega)) ∗
          X86.ptsToU64 (base + 0x20#64) .full (aux[4]'(by omega)) ∗
          X86.ptsToU64 (base + 0x28#64) .full (aux[5]'(by omega)) ∗
          X86.ptsTo (base + 0x30#64) .full ((aux.drop 6).flatMap AsmCore.leBytes64)) := by
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
          rw [X86.ptsTo_append (by simp only [List.length_append, AtomSep.Pure.leBytes64_length, hlenDrop6]; decide),
              AtomSep.Pure.leBytes64_length, bv64_add_ofNat,
              X86.ptsTo_append (by simp only [List.length_append, AtomSep.Pure.leBytes64_length, hlenDrop6]; decide),
              AtomSep.Pure.leBytes64_length, bv64_add_ofNat,
              X86.ptsTo_append (by simp only [AtomSep.Pure.leBytes64_length, hlenDrop6]; decide),
              AtomSep.Pure.leBytes64_length, bv64_add_ofNat]; rfl
    _ = _ := X86.Entails.antisymm (by sep_perm) (by sep_perm)

private theorem decode_mov_eax_imm32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xb8#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rax) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

/-- `cmp QWORD PTR [addr], imm` inside `CodeAtomLoaded` on an unrelocated slice. -/
private theorem step_atom_cmp_mem64_imm {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off len : Nat} {sub : List (BitVec 8)} {addr : MemAddr} {va val imm : BitVec 64} {q : Dfrac}
    {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off len = true) (hoff : off + len ≤ atom.bytes.length)
    (hsub : (atom.bytes.drop off).take len = sub) (hl : sub.length = len)
    (hp : 1 ≤ sub.length) (h15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.alu .cmp .Q64 (.mem addr) (.imm imm), sub.length))
    (haddr : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s addr sub.length = va)
    (hperm : PreRest ⊢ X86.ptsToU64 va q val ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
      (CodeAtomLoaded atom pl ∗
        X86.regsOwn (rb.setRFlags (computeSub .Q64 val imm false rb.rflags.df).2) ∗
        X86.ptsToU64 va q val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hc := codeAtomLoaded_noReloc_sub (pl := pl) hno hoff hsub
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
    (hext _) hc hp h15 hdec (rb' := rb.setRFlags (computeSub .Q64 val imm false rb.rflags.df).2)
    (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      have ha := haddr s hrb
      have hrl : (AsmCore.leBytes64 val).length = 8 := AtomSep.Pure.leBytes64_length val
      rw [hrl] at hcr
      have hres : X86.execInstPure (.alu .cmp .Q64 (.mem addr) (.imm imm)) sub.length s =
          EvalResult.pure ((s.setRFlags (computeSub .Q64 val imm false s.rflags.df).2).setRip
            (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))) := by
        dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize,
          opSizeMask, OpSize.bytes]
        rw [ha, hcr]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, read64_of_leBytes64_tls hbytes,
          bv64_and_mask64, hrip, bv64_add_ofNat, hl]; rfl
      dsimp only; rw [hres]
      exact ⟨hrun, rfl, by rw [← hrb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]
      exact X86.Reaches.mono_pre (by sep_perm) hk)

/-- `cmp r64, QWORD PTR [addr]` inside `CodeAtomLoaded` on an unrelocated slice. -/
private theorem step_atom_cmp_reg64_mem64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off len : Nat} {sub : List (BitVec 8)} {lhs : Reg64} {addr : MemAddr} {va val : BitVec 64} {q : Dfrac}
    {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off len = true) (hoff : off + len ≤ atom.bytes.length)
    (hsub : (atom.bytes.drop off).take len = sub) (hl : sub.length = len)
    (hp : 1 ≤ sub.length) (h15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.alu .cmp .Q64 (.reg lhs) (.mem addr), sub.length))
    (haddr : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s addr sub.length = va)
    (hperm : PreRest ⊢ X86.ptsToU64 va q val ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
      (CodeAtomLoaded atom pl ∗
        X86.regsOwn (rb.setRFlags (computeSub .Q64 (rb.readReg64 lhs) val false rb.rflags.df).2) ∗
        X86.ptsToU64 va q val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hc := codeAtomLoaded_noReloc_sub (pl := pl) hno hoff hsub
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
    (hext _) hc hp h15 hdec (rb' := rb.setRFlags (computeSub .Q64 (rb.readReg64 lhs) val false rb.rflags.df).2)
    (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      have ha := haddr s hrb
      have hrl : (AsmCore.leBytes64 val).length = 8 := AtomSep.Pure.leBytes64_length val
      rw [hrl] at hcr
      have hres : X86.execInstPure (.alu .cmp .Q64 (.reg lhs) (.mem addr)) sub.length s =
          EvalResult.pure ((s.setRFlags (computeSub .Q64 (s.readReg64 lhs) val false s.rflags.df).2).setRip
            (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))) := by
        dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize,
          CpuState.readRegSize, opSizeMask, OpSize.bytes]
        rw [ha, hcr]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, read64_of_leBytes64_tls hbytes,
          hrip, bv64_add_ofNat, hl]; rfl
      dsimp only; rw [hres]
      exact ⟨hrun, rfl, by rw [← hrb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]
      exact X86.Reaches.mono_pre (by sep_perm) hk)

/-- `movzx r32, BYTE PTR [addr]` inside `CodeAtomLoaded` on an unrelocated slice. -/
private theorem step_atom_movzx32_mem8 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off len : Nat} {sub : List (BitVec 8)} {dst : Reg64} {addr : MemAddr} {va : BitVec 64} {b : BitVec 8}
    {q : Dfrac} {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off len = true) (hoff : off + len ≤ atom.bytes.length)
    (hsub : (atom.bytes.drop off).take len = sub) (hl : sub.length = len)
    (hp : 1 ≤ sub.length) (h15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.movzx .D32 .B8 dst (.mem addr), sub.length))
    (haddr : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s addr sub.length = va)
    (hperm : PreRest ⊢ X86.ptsTo va q [b] ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗
        X86.ptsTo va q [b] ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hc := codeAtomLoaded_noReloc_sub (pl := pl) hno hoff hsub
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
    (hext _) hc hp h15 hdec (rb' := rb.writeReg64 dst (b.zeroExtend 64))
    (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      have ha := haddr s hrb
      simp only [List.length_cons, List.length_nil] at hcr
      have hb0 : s.mem.read8 va = b := by
        have := hbytes 0 (by simp)
        simpa [BitVec.add_zero] using this
      have hzw : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by bv_omega
      have hres : X86.execInstPure (.movzx .D32 .B8 dst (.mem addr)) sub.length s =
          EvalResult.pure ((s.writeReg64 dst (b.zeroExtend 64)).setRip
            (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))) := by
        dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOpSize, CpuState.writeRegSize,
          CpuState.writeReg32, CpuState.writeReg64, OpSize.bytes]
        rw [ha, hcr]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb0, hzw, hrip, bv64_add_ofNat, hl]
      dsimp only; rw [hres]
      exact ⟨hrun, rfl, by rw [← hrb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]
      exact X86.Reaches.mono_pre (by sep_perm) hk)

/-- Pure 32-bit `test r32, r32` (AF unconstrained). -/
private theorem step_test32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .D32 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .D32 (((rb.readReg64 r).truncate 32).zeroExtend 64 &&& 0xffffffff#64) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro rf
  refine X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.setRFlags rf) (ug := 0#16) (uf := { af := true })
    hext hpos hle hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize, opSizeMask]
  rw [BitVec.and_self]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Saved-register stack slots and 32-byte pad held across `__init_libc` (`0x22..0x16d`). -/
private def LibcSavedStack (rb0 : X86Regs) (retAddr : BitVec 64) : X86.SepProp :=
  let sp1 := rb0.readReg64 .rsp - 8#64
  let sp2 := sp1 - 8#64; let sp3 := sp2 - 8#64
  X86.ptsToUninit (sp3 - 32#64) 32 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
  X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
  X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx)

/-- Untouched TLS/libc globals held from `0x22` until `call __init_tls` (`0xdf`). -/
private def LibcTlsGlobals (pl : LinkPlacement) (phdrAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldFs : BitVec 64) : X86.SepProp :=
  initTlsCodeBundle pl ∗ X86.ptsTo phdrAddr .discarded phdrBytes ∗
  RWDataAtomInit default_stacksizeAtom pl ∗ BssDataAtomInit main_tlsAtom pl ∗
  BssDataAtomInit builtin_tlsAtom pl ∗
  X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
  X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
  X86.ptsTo (pl.symAddr "__libc" + 0x18#64) .full (List.replicate 8 0#8) ∗
  X86.ptsTo (pl.symAddr "__libc" + 0x20#64) .full (List.replicate 8 0#8) ∗
  X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
  X86.fsBaseOwn oldFs

private theorem muslCrtGlobals_split (pl : LinkPlacement) (hpl : MuslX86TlsPlacement pl)
    (phdrAddr oldFs : BitVec 64) (phdrBytes : List (BitVec 8)) :
    (initTlsCodeBundle pl ∗ X86.ptsTo phdrAddr .discarded phdrBytes ∗
      MuslX86CrtGlobalsInit pl ∗ X86.fsBaseOwn oldFs) ⊢
      (LibcTlsGlobals pl phdrAddr phdrBytes oldFs ∗
       X86.ptsTo (pl.symAddr "__libc" + 0x08#64) .full (List.replicate 8 0#8) ∗
       X86.ptsTo (pl.symAddr "__libc" + 0x30#64) .full (List.replicate 8 0#8) ∗
       X86.ptsToU64 (pl.symAddr "__sysinfo") .full 0#64 ∗
       X86.ptsToU64 (pl.symAddr "__hwcap") .full 0#64 ∗
       X86.ptsToU64 (pl.symAddr "__environ") .full 0#64 ∗
       X86.ptsToU64 (pl.symAddr "__progname") .full 0#64 ∗
       X86.ptsToU64 (pl.symAddr "__progname_full") .full 0#64) := by
  have h5 : ∀ {a : ObjDataAtom} {s : String}, pl.symAddr s = pl.atomAddr a.id → a.kind = .bss → a.size = 8 →
      BssDataAtomInit a pl ⊢ X86.ptsToU64 (pl.symAddr s) .full 0#64 := fun ha hk hs => by
    rw [ha]; exact bss8_to_ptsToU64 hk hs
  dsimp only [MuslX86CrtGlobalsInit, LibcTlsGlobals]
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono (libc_bss_split pl hpl.libc_addr)
        (X86.sepConj_mono (h5 hpl.sysinfo_addr rfl rfl) (X86.sepConj_mono (h5 hpl.hwcap_addr rfl rfl)
          (X86.sepConj_mono (h5 hpl.environ_addr rfl rfl)
            (X86.sepConj_mono (h5 hpl.progname_addr rfl rfl) (h5 hpl.progname_full_addr rfl rfl)))))))))))) ?_
  sep_perm

/-- Bundled static context shared across all `__init_libc` stage theorems. -/
private structure LibcEnv where
  onExit : ProcessOutcome → Prop
  oom : X86.State → Prop
  onFault : String → Prop
  pl : LinkPlacement
  hpl : MuslX86TlsPlacement pl
  sp : BitVec 64
  inputs : ProcessInputs
  phdrAddr : BitVec 64
  phnum : Nat
  entryAddr : BitVec 64
  phdrBytes : List (BitVec 8)
  oldFs : BitVec 64
  rb0 : X86Regs
  retAddr : BitVec 64
  cap : Nat
  halign : X86.rspAlignedEntry (rb0.readReg64 .rsp)
  hdf0 : rb0.rflags.df = false
  hcap : 480 ≤ cap
  hcapRsp : cap ≤ (rb0.readReg64 .rsp).toNat
  hcap264 : cap ≤ 2 ^ 64
  hvalid : ProcessInputs.Valid inputs
  hphnum : phnum < 2 ^ 64
  hphlen : phdrBytes.length = 56 * phnum
  hph264 : phdrBytes.length ≤ 2 ^ 64
  hnoTls : ∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32

private abbrev LibcEnv.cfg (e : LibcEnv) : RunCfg := pureMemCfg e.onExit e.oom e.onFault
private abbrev LibcEnv.base (e : LibcEnv) : BitVec 64 := e.pl.atomAddr init_libcAtom.id
private abbrev LibcEnv.sp1 (e : LibcEnv) : BitVec 64 := e.rb0.readReg64 .rsp - 8#64
private abbrev LibcEnv.sp2 (e : LibcEnv) : BitVec 64 := e.sp1 - 8#64
private abbrev LibcEnv.sp3 (e : LibcEnv) : BitVec 64 := e.sp2 - 8#64
private abbrev LibcEnv.auxPtr (e : LibcEnv) : BitVec 64 := e.sp1 - 0x160#64
private abbrev LibcEnv.callCap (e : LibcEnv) : Nat := e.cap - 8 - 8 - 8 - 32 - 304

private abbrev LibcEnv.post (e : LibcEnv) : BitVec 64 → X86.SepProp := fun pc' =>
  ⌜pc' = e.retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc e.rb0 rb'⌝ ∗
    X86.regsOwn rb' ∗ X86.retSlot (e.rb0.readReg64 .rsp) e.retAddr ∗
    X86.stackBytes (e.rb0.readReg64 .rsp) e.cap ∗
    (X86.fsBaseOwn (staticTp e.pl) ∗ ErrnoOwn (staticTp e.pl))

private theorem LibcEnv.hauxSub (e : LibcEnv) : e.auxPtr = e.rb0.readReg64 .rsp - 360#64 := by
  dsimp only [LibcEnv.auxPtr, LibcEnv.sp1]; bv_omega

private theorem sp1_add_eq_auxPtr_add (sp1 d : BitVec 64) (k : Nat)
    (h : d = (-0x160#64 : BitVec 64) + BitVec.ofNat 64 (8 * k) := by decide) :
    sp1 + d = (sp1 - 0x160#64) + BitVec.ofNat 64 (8 * k) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← h]

private theorem bv64_pc_rel (base : BitVec 64) {off len nextOff : Nat} {disp : BitVec 64}
    (h : BitVec.ofNat 64 off + BitVec.ofNat 64 len + disp = BitVec.ofNat 64 nextOff := by decide) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 len + disp = base + BitVec.ofNat 64 nextOff := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 off), h]

private theorem LibcEnv.hle360 (e : LibcEnv) : (360#64 : BitVec 64) ≤ e.rb0.readReg64 .rsp := by
  rw [BitVec.le_def]; change 360 ≤ _; have := e.hcap; have := e.hcapRsp; omega

private theorem LibcEnv.halignAux (e : LibcEnv) : X86.rspAligned16 e.auxPtr := by
  have hsp0 : (e.rb0.readReg64 .rsp).toNat % 16 = 8 := by simpa [X86.rspAlignedEntry] using e.halign
  rw [X86.rspAligned16, e.hauxSub, BitVec.toNat_sub_of_le e.hle360]
  have := e.hcap; have := e.hcapRsp; change ((e.rb0.readReg64 .rsp).toNat - 360) % 16 = 0; omega

private theorem LibcEnv.haux8 (e : LibcEnv) : 8 ≤ e.auxPtr.toNat := by
  rw [e.hauxSub, BitVec.toNat_sub_of_le e.hle360]
  have := e.hcap; have := e.hcapRsp; change 8 ≤ (e.rb0.readReg64 .rsp).toNat - 360; omega

private theorem LibcEnv.haux304 (e : LibcEnv) : e.auxPtr.toNat + 304 ≤ 2 ^ 64 := by
  rw [e.hauxSub, BitVec.toNat_sub_of_le e.hle360]
  have := (e.rb0.readReg64 .rsp).isLt; have := e.hcap; have := e.hcapRsp
  change (e.rb0.readReg64 .rsp).toNat - 360 + 304 ≤ 2 ^ 64; omega

/-- Facts established on `aux[38]` by the auxv scan loop. -/
private structure AuxFacts (e : LibcEnv) (aux : List (BitVec 64)) : Prop where
  len : aux.length = 38
  a3 : aux[3]'(by omega) = e.phdrAddr
  a4 : aux[4]'(by omega) = 56#64
  a5 : aux[5]'(by omega) = BitVec.ofNat 64 e.phnum
  uid : aux[11]'(by omega) = aux[12]'(by omega)
  gid : aux[13]'(by omega) = aux[14]'(by omega)
  sec : aux[23]'(by omega) = 0#64

/-- Preserved callee-saved registers + `df = false` inside `__init_libc`. -/
private structure LibcSaved (rb0 rb : X86Regs) : Prop where
  rbp : rb.readReg64 .rbp = rb0.readReg64 .rsp - 8#64
  rsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 0x160#64
  r12 : rb.readReg64 .r12 = rb0.readReg64 .r12
  r13 : rb.readReg64 .r13 = rb0.readReg64 .r13
  r15 : rb.readReg64 .r15 = rb0.readReg64 .r15
  df : rb.rflags.df = false

private theorem libc_jcc {cfg : RunCfg} {pl : LinkPlacement} {off nextOff : Nat} {bs : List (BitVec 8)}
    {cc : CondCode} {disp : BitVec 64} {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (htgt : (if evalCond cc rb.rflags then pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length + disp
             else pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length) =
            pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 nextOff)
    (hno : sliceHasNoReloc init_libcAtom.relocs off bs.length = true := by decide)
    (hbnd : off + bs.length ≤ init_libcAtom.bytes.length := by rw [init_libcAtom_len]; decide)
    (heq : (init_libcAtom.bytes.drop off).take bs.length = bs := by rfl)
    (hpos : 1 ≤ bs.length := by decide) (h15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length) := by decide)
    (hk : X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 nextOff)
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗ F) post := by
  have hj := step_jcc_rel (cfg := cfg) (pc := pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 off)
    (bs := bs) (cc := cc) (disp := disp) (rb := rb) (hext _) hpos h15 hdec
  rw [htgt] at hj; exact step_atom_reg hno hbnd heq hj hk

private theorem libc_aux_ld64 {cfg : RunCfg} {pl : LinkPlacement} {off k : Nat} {bs : List (BitVec 8)}
    {dst base : Reg64} {disp auxPtr : BitVec 64} {aux : List (BitVec 64)} {rb : X86Regs}
    {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hauxLen : aux.length = 38) (hkLt : k < 38)
    (hva : rb.readReg64 base + disp = auxPtr + BitVec.ofNat 64 (8 * k))
    (hperm : PreRest ⊢ auxArray auxPtr aux ∗ F)
    (hno : sliceHasNoReloc init_libcAtom.relocs off bs.length = true := by decide)
    (hbnd : off + bs.length ≤ init_libcAtom.bytes.length := by rw [init_libcAtom_len]; decide)
    (heq : (init_libcAtom.bytes.drop off).take bs.length = bs := by rfl)
    (hpos : 1 ≤ bs.length := by decide) (h15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length) := by decide)
    (hk : X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 (off + bs.length))
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn (rb.writeReg64 dst (aux[k]'(by omega))) ∗ auxArray auxPtr aux ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine step_atom_ld64 (off := off) (bs := bs) (dst := dst) (base := base) (disp := disp)
    (va := auxPtr + BitVec.ofNat 64 (8 * k)) (val := aux[k]'(by omega)) (q := .full)
    hext hno hbnd heq hpos h15 hdec hva
    (X86.Entails.trans hperm (X86.Entails.trans (X86.sepConj_mono_left _
      (X86.Entails.of_eq (auxArray_focus auxPtr aux (k := k) (by omega) (by omega)))) (by sep_perm))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToU64 (auxPtr + BitVec.ofNat 64 (8 * k)) .full (aux[k]'(by omega)) ∗
      X86.ptsTo auxPtr .full ((aux.take k).flatMap AsmCore.leBytes64) ∗
      X86.ptsTo (auxPtr + BitVec.ofNat 64 (8 * (k + 1))) .full ((aux.drop (k + 1)).flatMap AsmCore.leBytes64)) ∗ F)
      (X86.sepConj_mono_left _ (X86.Entails.of_eq (by rw [auxArray_unfocus auxPtr aux (k := k) (by omega) (by omega), List.set_getElem_self])))))) hk

private theorem libc_aux_cmp_reg {cfg : RunCfg} {pl : LinkPlacement} {off k : Nat} {bs : List (BitVec 8)}
    {lhs base : Reg64} {disp auxPtr : BitVec 64} {aux : List (BitVec 64)} {rb : X86Regs}
    {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hauxLen : aux.length = 38) (hkLt : k < 38)
    (hva : rb.readReg64 base + disp = auxPtr + BitVec.ofNat 64 (8 * k))
    (hperm : PreRest ⊢ auxArray auxPtr aux ∗ F)
    (hno : sliceHasNoReloc init_libcAtom.relocs off bs.length = true := by decide)
    (hbnd : off + bs.length ≤ init_libcAtom.bytes.length := by rw [init_libcAtom_len]; decide)
    (heq : (init_libcAtom.bytes.drop off).take bs.length = bs := by rfl)
    (hpos : 1 ≤ bs.length := by decide) (h15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg lhs) (.mem (baseDispAddr base disp)), bs.length) := by decide)
    (hk : X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 (off + bs.length))
      (CodeAtomLoaded init_libcAtom pl ∗
        X86.regsOwn (rb.setRFlags (computeSub .Q64 (rb.readReg64 lhs) (aux[k]'(by omega)) false rb.rflags.df).2) ∗
        auxArray auxPtr aux ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine step_atom_cmp_reg64_mem64 (off := off) (len := bs.length) (sub := bs) (lhs := lhs)
    (addr := baseDispAddr base disp) (va := auxPtr + BitVec.ofNat 64 (8 * k)) (val := aux[k]'(by omega)) (q := .full)
    hext hno hbnd heq rfl hpos h15 hdec
    (fun s hrbS => by
      dsimp only [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr]
      rw [state_readReg64 hrbS base]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]; exact hva)
    (X86.Entails.trans hperm (X86.Entails.trans (X86.sepConj_mono_left _
      (X86.Entails.of_eq (auxArray_focus auxPtr aux (k := k) (by omega) (by omega)))) (by sep_perm))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToU64 (auxPtr + BitVec.ofNat 64 (8 * k)) .full (aux[k]'(by omega)) ∗
      X86.ptsTo auxPtr .full ((aux.take k).flatMap AsmCore.leBytes64) ∗
      X86.ptsTo (auxPtr + BitVec.ofNat 64 (8 * (k + 1))) .full ((aux.drop (k + 1)).flatMap AsmCore.leBytes64)) ∗ F)
      (X86.sepConj_mono_left _ (X86.Entails.of_eq (by rw [auxArray_unfocus auxPtr aux (k := k) (by omega) (by omega), List.set_getElem_self])))))) hk

private theorem libc_rst64 {cfg : RunCfg} {pl : LinkPlacement} {r : RelocSite} {off vaOff : Nat}
    {pre oldBs : List (BitVec 8)} {srcReg : Reg64} {val : BitVec 64} {rb : X86Regs}
    {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hval : rb.readReg64 srcReg = val)
    (hdec : ∀ b0 b1 b2 b3 : BitVec 8,
      X86.decode (pre ++ [b0, b1, b2, b3] ++ []) =
        some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg srcReg), pre.length + 4 + 0))
    (hperm : PreRest ⊢ X86.ptsTo (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) .full oldBs ∗ F)
    (holdLen : oldBs.length = 8 := by decide)
    (hmem : r ∈ init_libcAtom.relocs := by decide) (hkind : r.kind = .pc32 := by rfl)
    (hoffPre : off + pre.length = r.offset := by decide)
    (hnoPre : sliceHasNoReloc init_libcAtom.relocs off pre.length = true := by decide)
    (heqPre : (init_libcAtom.bytes.drop off).take pre.length = pre := by rfl)
    (hnoSuf : sliceHasNoReloc init_libcAtom.relocs (r.offset + 4) 0 = true := by decide)
    (hbnd : r.offset + 4 + 0 ≤ init_libcAtom.bytes.length := by rw [init_libcAtom_len]; decide)
    (h15 : pre.length + 4 + 0 ≤ 15 := by decide)
    (hadd : BitVec.ofNat 64 (4 + 0) + BitVec.ofInt 64 r.addend = BitVec.ofNat 64 vaOff := by decide)
    (hk : X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 (off + pre.length + 4))
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) .full val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗ PreRest) post :=
  step_reloc_st (atom := init_libcAtom) (r := r) (off := off) (vaOff := vaOff) (pre := pre) (suf := [])
    (oldBs := oldBs) (newBs := AsmCore.leBytes64 val) (sz := .Q64) (src := .reg srcReg) (val := val)
    hext hmem hkind init_libcAtom_notls hoffPre hnoPre heqPre hnoSuf rfl hbnd h15 hadd hdec
    holdLen (AtomSep.Pure.leBytes64_length val)
    (fun s hrbS => by dsimp [readOperand, readRmOperand, CpuState.readRegSize]; rw [state_readReg64 hrbS]; exact congrArg Except.ok hval)
    (fun m hcw => by dsimp [writeOpSize, OpSize.bytes] at hcw ⊢; rw [hcw]; simp [mem_write64_eq_writeBytes])
    hperm hk

/-- Epilogue of `__init_libc` (`0x16d..0x178`): `add rsp, 0x150; pop rbx; pop r14; pop rbp; ret`. -/
private theorem init_libc_epilogue (e : LibcEnv) {rb5 : X86Regs} {PostRes : X86.SepProp}
    (hrsp5 : rb5.readReg64 .rsp = e.auxPtr) (hr12 : rb5.readReg64 .r12 = e.rb0.readReg64 .r12)
    (hr13 : rb5.readReg64 .r13 = e.rb0.readReg64 .r13) (hr15 : rb5.readReg64 .r15 = e.rb0.readReg64 .r15)
    (hdf5 : rb5.rflags.df = e.rb0.rflags.df) :
    X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0x16d)
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb5 ∗
        X86.stackBytes e.sp3 (e.cap - 8 - 8 - 8) ∗ X86.retSlot (e.rb0.readReg64 .rsp) e.retAddr ∗
        X86.ptsToU64 e.sp1 .full (e.rb0.readReg64 .rbp) ∗ X86.ptsToU64 e.sp2 .full (e.rb0.readReg64 .r14) ∗
        X86.ptsToU64 e.sp3 .full (e.rb0.readReg64 .rbx) ∗ PostRes)
      (fun pc' => ⌜pc' = e.retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc e.rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (e.rb0.readReg64 .rsp) e.retAddr ∗
        X86.stackBytes (e.rb0.readReg64 .rsp) e.cap ∗ PostRes) := by
  have hext : ∀ pc, e.cfg.prog.externAt? pc = none := fun _ => rfl
  have hcap := e.hcap; have hcap264 := e.hcap264
  have ha16d := step_add_reg64_imm (cfg := e.cfg) (pc := e.base + BitVec.ofNat 64 0x16d)
    (bs := [0x48#8, 0x81#8, 0xc4#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8]) (imm := 0x150#64) (r := .rsp) (rb := rb5)
    (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at ha16d
  refine step_atom_reg (off := 0x16d) (nextOff := 0x174) rfl (by rw [init_libcAtom_len]; decide) rfl ha16d ?_
  refine abstr_regs fun rb6 hrb6 => ?_
  have hrsp6 : rb6.readReg64 .rsp = e.sp3 := by
    rw [hrb6, readReg64_setRFlags, readReg64_writeReg64_self, hrsp5]; dsimp only [LibcEnv.sp3, LibcEnv.sp2, LibcEnv.sp1, LibcEnv.auxPtr]; bv_omega
  refine step_atom_pop (off := 0x174) (bs := [0x5b#8]) (dst := .rbx) (spOld := e.sp3) (spNew := e.sp2) (v := e.rb0.readReg64 .rbx)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide) hrsp6 (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := e.sp2) (cap := e.cap - 8 - 8) (v := e.rb0.readReg64 .rbx) (by omega) (by omega) (by sep_perm) ?_
  let rb7 := (rb6.writeReg64 .rsp e.sp2).writeReg64 .rbx (e.rb0.readReg64 .rbx)
  refine step_atom_pop (off := 0x175) (bs := [0x41#8, 0x5e#8]) (dst := .r14) (spOld := e.sp2) (spNew := e.sp1) (v := e.rb0.readReg64 .r14)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := e.sp1) (cap := e.cap - 8) (v := e.rb0.readReg64 .r14) (by omega) (by omega) (by sep_perm) ?_
  let rb8 := (rb7.writeReg64 .rsp e.sp1).writeReg64 .r14 (e.rb0.readReg64 .r14)
  refine step_atom_pop (off := 0x177) (bs := [0x5d#8]) (dst := .rbp) (spOld := e.sp1) (spNew := e.rb0.readReg64 .rsp) (v := e.rb0.readReg64 .rbp)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := e.rb0.readReg64 .rsp) (cap := e.cap) (v := e.rb0.readReg64 .rbp) (by omega) hcap264 (by sep_perm) ?_
  let rb9 := (rb8.writeReg64 .rsp (e.rb0.readReg64 .rsp)).writeReg64 .rbp (e.rb0.readReg64 .rbp)
  have h6eq : ∀ r, r ≠ .rsp → rb6.readReg64 r = rb5.readReg64 r := fun r hr => by
    rw [hrb6, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ hr.symm]
  have hdf9 : rb9.rflags.df = e.rb0.rflags.df := by
    dsimp only [rb9, rb8, rb7]; rw [rflags_df_writeReg64, rflags_df_writeReg64, rflags_df_writeReg64,
      rflags_df_writeReg64, rflags_df_writeReg64, rflags_df_writeReg64, hrb6, rflags_df_setRFlags, computeAdd_df]; exact hdf5
  have hRet := step_atom_ret_finish (cfg := e.cfg) (atom := init_libcAtom) (pl := e.pl) (off := 0x178)
    (cap := e.cap) (retAddr := e.retAddr) (rb0 := e.rb0) (rb := rb9) (PostRes := PostRes)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl
    (by simp [rb9, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) hdf9
    ⟨by simp [rb9, rb8, rb7, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
     by simp [rb9, readReg64_writeReg64_self],
     by simp [rb9, rb8, rb7, readReg64_writeReg64_of_ne, h6eq .r12 (by decide), hr12],
     by simp [rb9, rb8, rb7, readReg64_writeReg64_of_ne, h6eq .r13 (by decide), hr13],
     by simp [rb9, rb8, rb7, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
     by simp [rb9, rb8, rb7, readReg64_writeReg64_of_ne, h6eq .r15 (by decide), hr15]⟩
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm))
    (X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
      X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _)))))) hRet)

/-- Epilogue check (`0xf0..0x178`): verifies `uid = euid`, `gid = egid`, `secure = 0`,
    reclaims `aux[38]` + `0x20` stack pad, and runs `init_libc_epilogue`. -/
private theorem init_libc_uid_ret (e : LibcEnv) {rb : X86Regs} {aux : List (BitVec 64)} {PostRes : X86.SepProp}
    (ha : AuxFacts e aux) (hs : LibcSaved e.rb0 rb) (hrbx : rb.readReg64 .rbx = e.auxPtr) :
    X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0xf0)
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb ∗
        auxArray e.auxPtr aux ∗ X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗ PostRes)
      (fun pc' => ⌜pc' = e.retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc e.rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (e.rb0.readReg64 .rsp) e.retAddr ∗
        X86.stackBytes (e.rb0.readReg64 .rsp) e.cap ∗ PostRes) := by
  have hext : ∀ pc, e.cfg.prog.externAt? pc = none := fun _ => rfl
  have hauxLen := ha.len; have hcap := e.hcap; have hcap264 := e.hcap264
  have hauxEq : e.auxPtr = e.sp3 - 32#64 - 304#64 := by
    dsimp only [LibcEnv.auxPtr, LibcEnv.sp3, LibcEnv.sp2, LibcEnv.sp1]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  -- 0xf0..0xf8: cmp aux[11], aux[12]; jne 0x114
  refine libc_aux_ld64 (off := 0xf0) (k := 11) (bs := [0x48#8, 0x8b#8, 0x43#8, 0x58#8]) (dst := .rax) (base := .rbx)
    (disp := 0x58#64) hext hauxLen (by decide) (by rw [hrbx]) (by sep_perm) (hk := ?_)
  let rb1 := rb.writeReg64 .rax (aux[11]'(by omega))
  refine libc_aux_cmp_reg (off := 0xf4) (k := 12) (bs := [0x48#8, 0x3b#8, 0x43#8, 0x60#8]) (lhs := .rax) (base := .rbx)
    (disp := 0x60#64) hext hauxLen (by decide) (by simp [readReg64_writeReg64_of_ne, hrbx]; rfl) (by sep_perm) (hk := ?_)
  refine abstr_regs fun rb2 hrb2 => ?_
  have hzf2 : rb2.rflags.zf = true := by rw [hrb2, rflags_zf_setRFlags]; simp [readReg64_writeReg64_self, ha.uid, computeSub]
  refine libc_jcc (off := 0xf8) (nextOff := 0xfa) (bs := [0x75#8, 0x1a#8]) (cc := .ne) (disp := 0x1a#64) hext
    (by simp [evalCond, hzf2, bv64_add_ofNat]) (hk := ?_)
  -- 0xfa..0x108: cmp aux[13], aux[14]; jne 0x114
  have hrbp2 : rb2.readReg64 .rbp = e.sp1 := by rw [hrb2]; simp [readReg64_setRFlags, readReg64_writeReg64_of_ne, hs.rbp]
  refine libc_aux_ld64 (off := 0xfa) (k := 13) (bs := [0x48#8, 0x8b#8, 0x85#8, 0x08#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .rax) (base := .rbp) (disp := 0xffffffffffffff08#64) (auxPtr := e.auxPtr) hext hauxLen (by decide)
    (by rw [hrbp2]; exact sp1_add_eq_auxPtr_add _ _ 13) (by sep_perm) (hk := ?_)
  let rb3 := rb2.writeReg64 .rax (aux[13]'(by omega))
  refine libc_aux_cmp_reg (off := 0x101) (k := 14) (bs := [0x48#8, 0x3b#8, 0x85#8, 0x10#8, 0xff#8, 0xff#8, 0xff#8])
    (lhs := .rax) (base := .rbp) (disp := 0xffffffffffffff10#64) (auxPtr := e.auxPtr) hext hauxLen (by decide)
    (by simp [readReg64_writeReg64_of_ne, hrbp2]; exact sp1_add_eq_auxPtr_add _ _ 14) (by sep_perm) (hk := ?_)
  refine abstr_regs fun rb4 hrb4 => ?_
  have hzf4 : rb4.rflags.zf = true := by rw [hrb4, rflags_zf_setRFlags]; simp [readReg64_writeReg64_self, ha.gid, computeSub]
  refine libc_jcc (off := 0x108) (nextOff := 0x10a) (bs := [0x75#8, 0x0a#8]) (cc := .ne) (disp := 0x0a#64) hext
    (by simp [evalCond, hzf4, bv64_add_ofNat]) (hk := ?_)
  -- 0x10a..0x112: cmp aux[23], 0; je 0x16d
  have hrbp4 : rb4.readReg64 .rbp = e.sp1 := by rw [hrb4]; simp [readReg64_setRFlags, readReg64_writeReg64_of_ne, hrbp2]
  refine step_atom_cmp_mem64_imm (off := 0x10a) (len := 8) (sub := [0x48#8, 0x83#8, 0xbd#8, 0x58#8, 0xff#8, 0xff#8, 0xff#8, 0x00#8])
    (addr := baseDispAddr .rbp 0xffffffffffffff58#64) (va := e.auxPtr + BitVec.ofNat 64 (8 * 23)) (val := 0#64) (imm := 0#64) (q := .full)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl rfl (by decide) (by decide) (by decide)
    (fun s hrbS => by
      dsimp only [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr]
      rw [state_readReg64 hrbS .rbp, hrbp4]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      exact sp1_add_eq_auxPtr_add _ _ 23)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (by rw [auxArray_focus e.auxPtr aux (k := 23) (by omega) (by omega), ha.sec]))) (by sep_perm)) ?_
  refine abstr_regs fun rb5 hrb5 => ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToU64 (e.auxPtr + BitVec.ofNat 64 (8 * 23)) .full 0#64 ∗
      X86.ptsTo e.auxPtr .full ((aux.take 23).flatMap AsmCore.leBytes64) ∗
      X86.ptsTo (e.auxPtr + BitVec.ofNat 64 (8 * (23 + 1))) .full ((aux.drop (23 + 1)).flatMap AsmCore.leBytes64)) ∗ _)
      (X86.sepConj_mono_left _ (X86.Entails.of_eq (by rw [← ha.sec, auxArray_unfocus e.auxPtr aux (k := 23) (by omega) (by omega), List.set_getElem_self])))))) ?_
  have hzf5 : rb5.rflags.zf = true := by rw [hrb5, rflags_zf_setRFlags]; simp [computeSub]
  refine libc_jcc (off := 0x112) (nextOff := 0x16d) (bs := [0x74#8, 0x59#8]) (cc := .e) (disp := 0x59#64) hext
    (by simp [evalCond, hzf5, bv64_add_ofNat]) (hk := ?_)
  -- Reclaim auxArray + 32 B pad into stackBytes sp3 (cap - 24)
  have haux304 : auxArray e.auxPtr aux ⊢ |==> X86.ptsToUninit e.auxPtr 304 := by
    unfold auxArray; rw [show 304 = (aux.flatMap AsmCore.leBytes64).length by rw [flatMap_leBytes64_length, hauxLen]]
    exact X86.ptsTo_to_uninit e.auxPtr _
  refine X86.Reaches.bupd_left (X86.Entails.trans (by sep_perm : _ ⊢ auxArray e.auxPtr aux ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ haux304) (X86.bupd_frame_r _ _))) ?_
  have hm1 : X86.stackBytes e.auxPtr e.callCap ∗ X86.ptsToUninit e.auxPtr 304 = X86.stackBytes (e.sp3 - 32#64) (e.cap - 8 - 8 - 8 - 32) := by
    rw [hauxEq]; exact (X86.stackBytes_split_eq (rsp := e.sp3 - 32#64) (cap := e.cap - 8 - 8 - 8 - 32) (frame := 304) (by omega) (by omega)).symm
  have hm2 : X86.stackBytes (e.sp3 - 32#64) (e.cap - 8 - 8 - 8 - 32) ∗ X86.ptsToUninit (e.sp3 - 32#64) 32 = X86.stackBytes e.sp3 (e.cap - 8 - 8 - 8) :=
    (X86.stackBytes_split_eq (rsp := e.sp3) (cap := e.cap - 8 - 8 - 8) (frame := 32) (by omega) (by omega)).symm
  refine X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [LibcSavedStack]; sep_perm : _ ⊢
      CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb5 ∗
      ((X86.stackBytes e.auxPtr e.callCap ∗ X86.ptsToUninit e.auxPtr 304) ∗ X86.ptsToUninit (e.sp3 - 32#64) 32) ∗
      X86.retSlot (e.rb0.readReg64 .rsp) e.retAddr ∗ X86.ptsToU64 e.sp1 .full (e.rb0.readReg64 .rbp) ∗
      X86.ptsToU64 e.sp2 .full (e.rb0.readReg64 .r14) ∗ X86.ptsToU64 e.sp3 .full (e.rb0.readReg64 .rbx) ∗ PostRes)
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (by rw [hm1, hm2]; exact X86.Entails.rfl))))) ?_
  have h5eq : ∀ r, r ≠ .rax → rb5.readReg64 r = rb.readReg64 r := fun r hr => by
    rw [hrb5, readReg64_setRFlags, hrb4]; simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ hr.symm]
    rw [hrb2]; simp [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ hr.symm]
  have hdf5 : rb5.rflags.df = e.rb0.rflags.df := by
    rw [hrb5, rflags_df_setRFlags, computeSub_df, hrb4, rflags_df_setRFlags, computeSub_df,
      show rb3.rflags.df = rb2.rflags.df from rfl, hrb2, rflags_df_setRFlags, computeSub_df,
      show rb1.rflags.df = rb.rflags.df from rfl, hs.df, e.hdf0]
  exact init_libc_epilogue e ((h5eq .rsp (by decide)).trans hs.rsp) ((h5eq .r12 (by decide)).trans hs.r12)
    ((h5eq .r13 (by decide)).trans hs.r13) ((h5eq .r15 (by decide)).trans hs.r15) hdf5

/-- Second half of calls stage (`0xe4..0xf0`): loads `aux[25]`, calls `__init_ssp`, then `init_libc_uid_ret`. -/
private theorem init_libc_call_ssp (e : LibcEnv) {rb3 : X86Regs} {aux : List (BitVec 64)}
    (ha : AuxFacts e aux) (hs : LibcSaved e.rb0 rb3) (hrbx3 : rb3.readReg64 .rbx = e.auxPtr) :
    X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0xe4)
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb3 ∗ CodeAtomLoaded init_sspAtom e.pl ∗
        auxArray e.auxPtr aux ∗ X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
        (X86.fsBaseOwn (staticTp e.pl) ∗ ErrnoOwn (staticTp e.pl))) e.post := by
  have hext : ∀ pc, e.cfg.prog.externAt? pc = none := fun _ => rfl
  have hsspBase : e.pl.codeTargetBase (.sym "__init_ssp" true) = e.pl.symAddr "__init_ssp" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.init_ssp_def]
  refine libc_aux_ld64 (off := 0xe4) (k := 25) (bs := [0x48#8, 0x8b#8, 0xbb#8, 0xc8#8, 0x00#8, 0x00#8, 0x00#8])
    (dst := .rdi) (base := .rbx) (disp := 0xc8#64) hext ha.len (by decide) (by rw [hrbx3]) (by sep_perm) (hk := ?_)
  let rb4 := rb3.writeReg64 .rdi (aux[25]'(by have := ha.len; omega))
  have hrsp4 : rb4.readReg64 .rsp = e.auxPtr := by simp [rb4, readReg64_writeReg64_of_ne, hs.rsp]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded init_libcAtom e.pl ∗ CodeAtomLoaded init_sspAtom e.pl ∗ _) ?_
  refine step_reloc_call (r := { offset := 0xec, kind := .plt32, target := .sym "__init_ssp" true, addend := -4 })
    (off := 0xeb) (calleeCtx := CodeAtomLoaded init_sspAtom e.pl) (fnSpec := dummyFnSpec 32) (cap := e.callCap) (rb := rb4)
    hext (by decide) rfl rfl init_libcAtom_notls rfl rfl rfl (by rw [init_libcAtom_len]; decide) rfl
    (by rw [hrsp4]; exact e.halignAux) (by rw [hrsp4]; exact e.haux8)
    (by dsimp only [rb4]; rw [rflags_df_writeReg64]; exact hs.df) (by dsimp only [dummyFnSpec, LibcEnv.callCap]; have := e.hcap; omega)
    (by rw [hsspBase, e.hpl.init_ssp_addr]; exact init_ssp_fnSpecAt rfl)
    (by dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]; rw [hrsp4, X86.emp_sepConj, X86.emp_sepConj, X86.emp_sepConj]; sep_perm)
    fun rb5 hrsp5 hpres5 => ?_
  dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]; rw [hrsp4] at hrsp5
  have hg := hpres5.sysv_gprs (id := ccSysv6) rfl
  have hs5 : LibcSaved e.rb0 rb5 :=
    ⟨hg.2.1.trans (by simp [rb4, readReg64_writeReg64_of_ne, hs.rbp]), hrsp5,
     hg.2.2.1.trans (by simp [rb4, readReg64_writeReg64_of_ne, hs.r12]),
     hg.2.2.2.1.trans (by simp [rb4, readReg64_writeReg64_of_ne, hs.r13]),
     hg.2.2.2.2.2.trans (by simp [rb4, readReg64_writeReg64_of_ne, hs.r15]),
     hpres5.df_eq.trans (by dsimp only [rb4]; rw [rflags_df_writeReg64]; exact hs.df)⟩
  refine X86.Reaches.mono_pre (X86.Entails.trans (by rw [hrsp4]; sep_perm : _ ⊢
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb5 ∗ auxArray e.auxPtr aux ∗
        X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
        (X86.fsBaseOwn (staticTp e.pl) ∗ ErrnoOwn (staticTp e.pl))) ∗ _)
    (X86.sepConj_elim_left _ _))
    (init_libc_uid_ret e ha hs5 (hg.1.trans (by simp [rb4, readReg64_writeReg64_of_ne, hrbx3])))

/-- Single `call __init_tls` step (`0xdf..0xe4`) with an opaque `Rest` frame to keep kernel checking tiny. -/
private theorem init_libc_call_tls_step (e : LibcEnv) {sysinfoVal : BitVec 64} {rb2 : X86Regs}
    {Rest : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hrdi2 : rb2.readReg64 .rdi = e.auxPtr) (hrsp2 : rb2.readReg64 .rsp = e.auxPtr) (hdf2 : rb2.rflags.df = false)
    (hk : ∀ rb3 : X86Regs, rb3.readReg64 .rsp = e.auxPtr →
      SysvPreserved sysv6Cc (rb2.writeReg64 .rsp (rb2.readReg64 .rsp - 8#64)) rb3 →
      X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0xe4)
        (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb3 ∗ X86.stackBytes e.auxPtr e.callCap ∗
          X86.ptsToU64 (e.auxPtr + 0x18#64) .full e.phdrAddr ∗
          X86.ptsToU64 (e.auxPtr + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (e.auxPtr + 0x28#64) .full (BitVec.ofNat 64 e.phnum) ∗
          X86.ptsTo e.phdrAddr .discarded e.phdrBytes ∗
          X86.fsBaseOwn (staticTp e.pl) ∗ ErrnoOwn (staticTp e.pl) ∗ Rest) post) :
    X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0xdf)
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb2 ∗ X86.stackBytes e.auxPtr e.callCap ∗
        X86.ptsToU64 (e.auxPtr + 0x18#64) .full e.phdrAddr ∗
        X86.ptsToU64 (e.auxPtr + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (e.auxPtr + 0x28#64) .full (BitVec.ofNat 64 e.phnum) ∗
        LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗
        X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full sysinfoVal ∗ Rest) post := by
  have hext : ∀ pc, e.cfg.prog.externAt? pc = none := fun _ => rfl
  have htlsBase : e.pl.codeTargetBase (.sym "__init_tls" false) = e.pl.symAddr "__init_tls" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.init_tls_def]
  refine X86.Reaches.mono_pre (by dsimp only [LibcTlsGlobals]; sep_perm : _ ⊢
      CodeAtomLoaded init_libcAtom e.pl ∗ initTlsCodeBundle e.pl ∗ _) ?_
  refine step_reloc_call (r := { offset := 0xe0, kind := .plt32, target := .sym "__init_tls" false, addend := -4 })
    (off := 0xdf) (calleeCtx := initTlsCodeBundle e.pl)
    (fnSpec := initTlsFnSpec e.pl e.auxPtr e.phdrAddr e.phnum e.phdrBytes e.oldFs sysinfoVal)
    (cap := e.callCap) (rb := rb2)
    hext (by decide) rfl rfl init_libcAtom_notls rfl rfl rfl (by rw [init_libcAtom_len]; decide) rfl
    (by rw [hrsp2]; exact e.halignAux) (by rw [hrsp2]; exact e.haux8) hdf2 (by dsimp only [initTlsFnSpec, LibcEnv.callCap]; have := e.hcap; omega)
    (by rw [htlsBase]; exact init_tls_fnSpecAt e.hpl e.auxPtr e.phdrAddr e.phnum e.phdrBytes e.oldFs sysinfoVal)
    (by
      dsimp only [initTlsFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, tlsRes, x86V4Arch, x86V4ArchWith]
      rw [hrdi2, hrsp2, X86.emp_sepConj, X86.emp_sepConj]
      have hP : e.auxPtr = e.auxPtr ∧ e.phnum < 2 ^ 64 ∧ e.phdrBytes.length = 56 * e.phnum ∧ e.phdrBytes.length ≤ 2 ^ 64 ∧
          (∀ i < e.phnum, X86.Obj.word32OfBytesLE e.phdrBytes (56 * i) ≠ 7#32) := ⟨rfl, e.hphnum, e.hphlen, e.hph264, e.hnoTls⟩
      exact X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP)) (by sep_perm)))
    fun rb3 hrsp3 hpres3 => by
      dsimp only [initTlsFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]; rw [hrsp2] at hrsp3
      exact X86.Reaches.mono_pre (X86.Entails.trans (by rw [hrsp2]; sep_perm : _ ⊢
          (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb3 ∗ X86.stackBytes e.auxPtr e.callCap ∗
            X86.ptsToU64 (e.auxPtr + 0x18#64) .full e.phdrAddr ∗ X86.ptsToU64 (e.auxPtr + 0x20#64) .full 56#64 ∗
            X86.ptsToU64 (e.auxPtr + 0x28#64) .full (BitVec.ofNat 64 e.phnum) ∗
            X86.ptsTo e.phdrAddr .discarded e.phdrBytes ∗
            X86.fsBaseOwn (staticTp e.pl) ∗ ErrnoOwn (staticTp e.pl) ∗ Rest) ∗ _)
        (X86.sepConj_elim_left _ _)) (hk rb3 hrsp3 hpres3)

/-- Two-instruction setup at `0xd5..0xdf` (`lea rbx, [rbp-0x160]; mov rdi, rbx`), generic over `Frame`. -/
private theorem init_libc_calls_setup {cfg : RunCfg} {pl : LinkPlacement}
    {rbpV rspV : BitVec 64} {rb : X86Regs} {Frame : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hrbp : rb.readReg64 .rbp = rbpV) (hrsp : rb.readReg64 .rsp = rspV) (hdf : rb.rflags.df = false)
    (hk : ∀ rb2 : X86Regs, rb2.readReg64 .rbx = rbpV - 0x160#64 → rb2.readReg64 .rdi = rbpV - 0x160#64 →
      rb2.readReg64 .rbp = rbpV → rb2.readReg64 .rsp = rspV →
      rb2.readReg64 .r12 = rb.readReg64 .r12 → rb2.readReg64 .r13 = rb.readReg64 .r13 →
      rb2.readReg64 .r15 = rb.readReg64 .r15 → rb2.rflags.df = false →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0xdf)
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb2 ∗ Frame) post) :
    X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0xd5)
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗ Frame) post := by
  let base := pl.atomAddr init_libcAtom.id
  have hd5 := step_lea_baseDisp (cfg := cfg) (pc := base + BitVec.ofNat 64 0xd5) (disp := 0xfffffffffffffea0#64)
    (bs := [0x48#8, 0x8d#8, 0x9d#8, 0xa0#8, 0xfe#8, 0xff#8, 0xff#8]) (dst := .rbx) (base := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hd5
  refine step_atom_reg (off := 0xd5) (nextOff := 0xdc) rfl (by rw [init_libcAtom_len]; decide) rfl hd5 ?_
  let rb1 := rb.writeReg64 .rbx (rb.readReg64 .rbp + 0xfffffffffffffea0#64)
  have hdc := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0xdc) (bs := [0x48#8, 0x89#8, 0xdf#8])
    (dst := .rdi) (src := .rbx) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hdc
  refine step_atom_reg (off := 0xdc) (nextOff := 0xdf) rfl (by rw [init_libcAtom_len]; decide) rfl hdc ?_
  refine hk _ (by simp only [rb1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true, hrbp]; bv_omega)
    (by simp only [rb1, readReg64_writeReg64_self, hrbp]; bv_omega)
    (by simp [rb1, readReg64_writeReg64_of_ne, hrbp]) (by simp [rb1, readReg64_writeReg64_of_ne, hrsp])
    (by simp [rb1, readReg64_writeReg64_of_ne]) (by simp [rb1, readReg64_writeReg64_of_ne])
    (by simp [rb1, readReg64_writeReg64_of_ne])
    (by rw [rflags_df_writeReg64]; dsimp only [rb1]; rw [rflags_df_writeReg64]; exact hdf)

/-- Calls stage of `__init_libc` (`0xd5..0xe4`): calls `__init_tls(&aux)`, then `init_libc_call_ssp`. -/
private theorem init_libc_calls (e : LibcEnv) {sysinfoVal : BitVec 64} {rb : X86Regs} {aux : List (BitVec 64)}
    (ha : AuxFacts e aux) (hs : LibcSaved e.rb0 rb) :
    X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0xd5)
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb ∗
        LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗ CodeAtomLoaded init_sspAtom e.pl ∗
        auxArray e.auxPtr aux ∗ X86.stackBytes e.auxPtr e.callCap ∗
        LibcSavedStack e.rb0 e.retAddr ∗ X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full sysinfoVal) e.post := by
  refine init_libc_calls_setup (fun _ => rfl) hs.rbp hs.rsp hs.df fun rb2 hrbx2 hrdi2 hrbp2 hrsp2 hr12_2 hr13_2 hr15_2 hdf2 => ?_
  let CallRest : X86.SepProp :=
    CodeAtomLoaded init_sspAtom e.pl ∗
    X86.ptsTo e.auxPtr .full ((aux.take 3).flatMap AsmCore.leBytes64) ∗
    X86.ptsTo (e.auxPtr + 0x30#64) .full ((aux.drop 6).flatMap AsmCore.leBytes64) ∗
    LibcSavedStack e.rb0 e.retAddr
  have haux3 := auxArray_focus3 e.auxPtr aux ha.len; rw [ha.a3, ha.a4, ha.a5] at haux3
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ auxArray e.auxPtr aux ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq haux3)) (by dsimp only [CallRest]; sep_perm)))
    (init_libc_call_tls_step e (sysinfoVal := sysinfoVal) (Rest := CallRest) hrdi2 hrsp2 hdf2 fun rb3 hrsp3 hpres3 => ?_)
  have hg := hpres3.sysv_gprs (id := ccSysv6) rfl
  have hs3 : LibcSaved e.rb0 rb3 :=
    ⟨hg.2.1.trans (by simpa [readReg64_writeReg64_of_ne] using hrbp2), hrsp3,
     hg.2.2.1.trans (by simp [readReg64_writeReg64_of_ne, hr12_2, hs.r12]),
     hg.2.2.2.1.trans (by simp [readReg64_writeReg64_of_ne, hr13_2, hs.r13]),
     hg.2.2.2.2.2.trans (by simp [readReg64_writeReg64_of_ne, hr15_2, hs.r15]), hpres3.df_eq.trans hdf2⟩
  refine X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [CallRest]; sep_perm : _ ⊢
      (X86.ptsToU64 (e.auxPtr + 0x18#64) .full e.phdrAddr ∗ X86.ptsToU64 (e.auxPtr + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (e.auxPtr + 0x28#64) .full (BitVec.ofNat 64 e.phnum) ∗
        X86.ptsTo e.auxPtr .full ((aux.take 3).flatMap AsmCore.leBytes64) ∗
        X86.ptsTo (e.auxPtr + 0x30#64) .full ((aux.drop 6).flatMap AsmCore.leBytes64)) ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq haux3.symm))
      (X86.Entails.trans (by sep_perm : _ ⊢
          (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb3 ∗ CodeAtomLoaded init_sspAtom e.pl ∗
            auxArray e.auxPtr aux ∗ X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
            (X86.fsBaseOwn (staticTp e.pl) ∗ ErrnoOwn (staticTp e.pl))) ∗ _)
        (X86.sepConj_elim_left _ _))))
    (init_libc_call_ssp e ha hs3 (hg.1.trans (by simpa [readReg64_writeReg64_of_ne] using hrbx2)))

/-- Basename scan loop (`0xc5..0xd5` + `0xbe`): scans a NUL-terminated C string in `rax`,
    updating `__progname` after every `'/'` (`0x2f`) and exiting to `0xd5` on `0#8`. -/
private theorem init_libc_progname_loop {cfg : RunCfg} {pl : LinkPlacement}
    {Frame : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hpnBase : pl.codeTargetBase (.sym "__progname" false) = pl.symAddr "__progname")
    (rb0 : X86Regs)
    (hk : ∀ (rbE : X86Regs) (pnVal' : BitVec 64), LibcSaved rb0 rbE →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0xd5)
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rbE ∗
          X86.ptsToU64 (pl.symAddr "__progname") .full pnVal' ∗ Frame) post) :
    ∀ (rem : List (BitVec 8)) (ptr pnVal : BitVec 64) (rb : X86Regs),
      (0#8 : BitVec 8) ∈ rem → rem.length ≤ 2 ^ 64 → rb.readReg64 .rax = ptr → LibcSaved rb0 rb →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0xc5)
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗
          X86.ptsTo ptr .discarded rem ∗ X86.ptsToU64 (pl.symAddr "__progname") .full pnVal ∗ Frame) post := by
  let base := pl.atomAddr init_libcAtom.id
  intro rem; induction rem with
  | nil => intro _ _ _ hmem; cases hmem
  | cons c rest ih =>
    intro ptr pnVal rb hmem hrem264 hrax hs
    have hsplit : X86.ptsTo ptr .discarded (c :: rest) =
        (X86.ptsTo ptr .discarded [c] ∗ X86.ptsTo (ptr + 1#64) .discarded rest) := by
      simpa using X86.ptsTo_append (addr := ptr) (q := .discarded) (bs1 := [c]) (bs2 := rest) (by simp at hrem264 ⊢; omega)
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_left _ (X86.Entails.of_eq hsplit)))) ?_
    have hc5 := step_inc64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0xc5) (bs := [0x48#8, 0xff#8, 0xc0#8])
      (r := .rax) (rb := rb) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at hc5
    refine step_atom_reg (off := 0xc5) (nextOff := 0xc8) rfl (by rw [init_libcAtom_len]; decide) rfl hc5 ?_
    refine abstr_regs fun rb1 hrb1 => ?_
    have hrax1 : rb1.readReg64 .rax = ptr + 1#64 := by rw [hrb1, readReg64_setRFlags, readReg64_writeReg64_self, hrax]
    refine step_atom_movzx32_mem8 (off := 0xc8) (len := 4) (sub := [0x0f#8, 0xb6#8, 0x48#8, 0xff#8])
      (dst := .rcx) (addr := baseDispAddr .rax 0xffffffffffffffff#64) (va := ptr) (b := c) (q := .discarded)
      hext rfl (by rw [init_libcAtom_len]; decide) rfl rfl (by decide) (by decide) (by decide)
      (fun s hrbS => by
        simp only [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr, Bool.false_eq_true, ↓reduceIte,
          (state_readReg64 hrbS .rax).trans hrax1]; bv_omega) (by sep_perm) ?_
    let rb2 := rb1.writeReg64 .rcx (c.zeroExtend 64)
    have hcc := step_cmp32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0xcc) (imm := 0x2f#64)
      (bs := [0x83#8, 0xf9#8, 0x2f#8]) (r := .rcx) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at hcc
    refine step_atom_reg (off := 0xcc) (nextOff := 0xcf) rfl (by rw [init_libcAtom_len]; decide) rfl hcc ?_
    refine abstr_regs fun rb3 hrb3 => ?_
    have hrcx2 : ((rb2.readReg64 .rcx).truncate 32).zeroExtend 64 &&& 0xffffffff#64 = c.zeroExtend 64 := by
      simp only [rb2, readReg64_writeReg64_self, bv32_and_mask32]
      bv_omega
    have h3eq : ∀ r, r ≠ .rcx → rb3.readReg64 r = rb1.readReg64 r := fun r hr => by
      rw [hrb3, readReg64_setRFlags]; exact readReg64_writeReg64_of_ne _ _ hr.symm
    have h1eq : ∀ r, r ≠ .rax → rb1.readReg64 r = rb.readReg64 r := fun r hr => by
      rw [hrb1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ hr.symm]
    have hdf3 : rb3.rflags.df = false := by
      rw [hrb3, rflags_df_setRFlags, computeSub_df, show rb2.rflags.df = rb1.rflags.df from rfl, hrb1, rflags_df_setRFlags]
      exact hs.df
    have hs3 : LibcSaved rb0 rb3 :=
      ⟨(h3eq .rbp (by decide)).trans ((h1eq .rbp (by decide)).trans hs.rbp),
       (h3eq .rsp (by decide)).trans ((h1eq .rsp (by decide)).trans hs.rsp),
       (h3eq .r12 (by decide)).trans ((h1eq .r12 (by decide)).trans hs.r12),
       (h3eq .r13 (by decide)).trans ((h1eq .r13 (by decide)).trans hs.r13),
       (h3eq .r15 (by decide)).trans ((h1eq .r15 (by decide)).trans hs.r15), hdf3⟩
    by_cases hslash : c = 0x2f#8
    · have hzf3 : rb3.rflags.zf = true := by rw [hrb3, rflags_zf_setRFlags]; simp [rb2, readReg64_writeReg64_self, hslash, computeSub]
      refine libc_jcc (off := 0xcf) (nextOff := 0xbe) (bs := [0x74#8, 0xed#8]) (cc := .e) (disp := 0xffffffffffffffed#64)
        hext (by simp only [List.length_cons, List.length_nil, evalCond, hzf3, ↓reduceIte]; exact bv64_pc_rel _) (hk := ?_)
      have hrax3 : rb3.readReg64 .rax = ptr + 1#64 := (h3eq .rax (by decide)).trans hrax1
      refine libc_rst64 (r := { offset := 0xc1, kind := .pc32, target := .sym "__progname" false, addend := -4 })
        (off := 0xbe) (vaOff := 0) (pre := [0x48#8, 0x89#8, 0x05#8]) (oldBs := AsmCore.leBytes64 pnVal)
        (srcReg := .rax) (val := ptr + 1#64) hext hrax3 decode_mov_rip64_rax
        (by rw [hpnBase, BitVec.add_zero]; sep_perm) (holdLen := AtomSep.Pure.leBytes64_length pnVal) (hk := ?_)
      have hmem' : (0#8 : BitVec 8) ∈ rest := by
        rcases List.mem_cons.mp hmem with h0 | hr
        · exfalso; rw [hslash] at h0; exact absurd h0 (by decide)
        · exact hr
      refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
        (by rw [hpnBase, BitVec.add_zero]; sep_perm : _ ⊢
          (X86.ptsTo (ptr + 1#64) .discarded rest ∗ X86.ptsToU64 (pl.symAddr "__progname") .full (ptr + 1#64) ∗ Frame) ∗ _)
        (X86.sepConj_elim_left _ _)))) (ih (ptr + 1#64) (ptr + 1#64) rb3 hmem' (by simp at hrem264; omega) hrax3 hs3)
    · have hzf3 : rb3.rflags.zf = false := by
        rw [hrb3, rflags_zf_setRFlags]
        simp only [rb2, readReg64_writeReg64_self, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte,
          BitVec.sub_zero, bv32_and_mask32, beq_eq_false_iff_ne]
        intro heq
        have hc : ((c.zeroExtend 64).truncate 32).zeroExtend 64 = c.zeroExtend 64 := by bv_omega
        rw [hc, show (0x2f#64 &&& 0xffffffff#64) = 0x2f#64 from rfl] at heq
        have h1 : (c.zeroExtend 64 - 0x2f#64 &&& 0xffffffff#64).toNat = 0 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_and, show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth,
          show (0x2f#64 : BitVec 64).toNat = 47 from rfl] at h1
        exact hslash (BitVec.eq_of_toNat_eq (by have := c.isLt; change c.toNat = 47; omega))
      refine libc_jcc (off := 0xcf) (nextOff := 0xd1) (bs := [0x74#8, 0xed#8]) (cc := .e) (disp := 0xffffffffffffffed#64)
        hext (by simp [evalCond, hzf3, bv64_add_ofNat]) (hk := ?_)
      have hd1 := step_test32_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0xd1) (bs := [0x85#8, 0xc9#8])
        (r := .rcx) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      rw [bv64_add_ofNat] at hd1
      refine step_atom_reg_af (off := 0xd1) (bs := [0x85#8, 0xc9#8]) rfl (by rw [init_libcAtom_len]; decide) rfl hd1 fun rb4 hag4 => ?_
      have hrcx3 : ((rb3.readReg64 .rcx).truncate 32).zeroExtend 64 &&& 0xffffffff#64 = c.zeroExtend 64 := by rw [hrb3, readReg64_setRFlags]; exact hrcx2
      have h4eq : ∀ r, rb4.readReg64 r = rb3.readReg64 r := fun r => by rw [agreeExcept_af_regs hag4, readReg64_setRFlags]
      have hs4 : LibcSaved rb0 rb4 :=
        ⟨(h4eq .rbp).trans hs3.rbp, (h4eq .rsp).trans hs3.rsp, (h4eq .r12).trans hs3.r12,
         (h4eq .r13).trans hs3.r13, (h4eq .r15).trans hs3.r15, by rw [agreeExcept_af_df hag4, rflags_df_setRFlags, computeLogicFlags_df]; exact hdf3⟩
      by_cases hnul : c = 0#8
      · have hzf4 : rb4.rflags.zf = true := by rw [(hag4.2.2.1.2.2.2.1 rfl).symm, rflags_zf_setRFlags, hrcx3, hnul]; simp [computeLogicFlags]
        refine libc_jcc (off := 0xd3) (nextOff := 0xd5) (bs := [0x75#8, 0xf0#8]) (cc := .ne) (disp := 0xfffffffffffffff0#64)
          hext (by simp [evalCond, hzf4, bv64_add_ofNat]) (hk := ?_)
        exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
          (by sep_perm : _ ⊢ (X86.ptsToU64 (pl.symAddr "__progname") .full pnVal ∗ Frame) ∗ _) (X86.sepConj_elim_left _ _))))
          (hk rb4 pnVal hs4)
      · have hzf4 : rb4.rflags.zf = false := by
          rw [(hag4.2.2.1.2.2.2.1 rfl).symm, rflags_zf_setRFlags, hrcx3]
          simp only [computeLogicFlags, opSizeMask, beq_eq_false_iff_ne]
          intro heq
          have h1 : (c.zeroExtend 64 &&& 0xffffffff#64).toNat = 0 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_and, show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, BitVec.zeroExtend, BitVec.toNat_setWidth] at h1
          exact hnul (BitVec.eq_of_toNat_eq (by have := c.isLt; change c.toNat = 0; omega))
        refine libc_jcc (off := 0xd3) (nextOff := 0xc5) (bs := [0x75#8, 0xf0#8]) (cc := .ne) (disp := 0xfffffffffffffff0#64)
          hext (by simp only [List.length_cons, List.length_nil, evalCond, hzf4, Bool.not_false, ↓reduceIte]; exact bv64_pc_rel _) (hk := ?_)
        have hmem' : (0#8 : BitVec 8) ∈ rest := by
          rcases List.mem_cons.mp hmem with h0 | hr
          · exact absurd h0.symm hnul
          · exact hr
        exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
          (by sep_perm : _ ⊢ (X86.ptsTo (ptr + 1#64) .discarded rest ∗ X86.ptsToU64 (pl.symAddr "__progname") .full pnVal ∗ Frame) ∗ _)
          (X86.sepConj_elim_left _ _)))) (ih (ptr + 1#64) pnVal rb4 hmem' (by simp at hrem264; omega) ((h4eq .rax).trans ((h3eq .rax (by decide)).trans hrax1)) hs4)

/-- Progname setup (`0x94..0xc5`): stores `page_size` to `[__libc+0x30]`, picks `argv[0]`,
    initializes `__progname_full`/`__progname`, scans basename, and delegates to `init_libc_calls`. -/
private theorem init_libc_progname_setup (e : LibcEnv) {sysinfoVal : BitVec 64} {rb : X86Regs} {aux : List (BitVec 64)}
    (ha : AuxFacts e aux) (hs : LibcSaved e.rb0 rb) (hrbx : rb.readReg64 .rbx = execveArgv0 e.inputs) :
    X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0x94)
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb ∗
        ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗
        LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗ CodeAtomLoaded init_sspAtom e.pl ∗
        auxArray e.auxPtr aux ∗ X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
        X86.ptsTo (e.pl.symAddr "__libc" + 0x30#64) .full (List.replicate 8 0#8) ∗
        X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.ptsToU64 (e.pl.symAddr "__progname") .full 0#64 ∗
        X86.ptsToU64 (e.pl.symAddr "__progname_full") .full 0#64) e.post := by
  have hext : ∀ pc, e.cfg.prog.externAt? pc = none := fun _ => rfl
  have hlibcBase : e.pl.codeTargetBase (.sym "__libc" false) = e.pl.symAddr "__libc" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.libc_def]
  have hpnBase : e.pl.codeTargetBase (.sym "__progname" false) = e.pl.symAddr "__progname" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.progname_def]
  have hpnfBase : e.pl.codeTargetBase (.sym "__progname_full" false) = e.pl.symAddr "__progname_full" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.progname_full_def]
  -- 0x94: mov rax, [rbp-0x130] (aux[6]); 0x9b: mov [__libc+0x30], rax
  refine libc_aux_ld64 (off := 0x94) (k := 6) (bs := [0x48#8, 0x8b#8, 0x85#8, 0xd0#8, 0xfe#8, 0xff#8, 0xff#8])
    (dst := .rax) (base := .rbp) (disp := 0xfffffffffffffed0#64) (auxPtr := e.auxPtr) hext ha.len (by decide)
    (by rw [hs.rbp]; exact sp1_add_eq_auxPtr_add _ _ 6) (by sep_perm) (hk := ?_)
  let rb1 := rb.writeReg64 .rax (aux[6]'(by have := ha.len; omega))
  refine libc_rst64 (r := { offset := 0x9e, kind := .pc32, target := .sym "__libc" false, addend := 44 })
    (off := 0x9b) (vaOff := 0x30) (pre := [0x48#8, 0x89#8, 0x05#8]) (oldBs := List.replicate 8 0#8)
    (srcReg := .rax) (val := aux[6]'(by have := ha.len; omega)) hext rfl decode_mov_rip64_rax
    (by rw [hlibcBase]; sep_perm) (hk := ?_)
  -- 0xa2..0xab: test rbx, rbx; jne 0xab (taken since argv[0] ≠ 0); test rbx, rbx
  have ha2 := step_test64_self (cfg := e.cfg) (pc := e.base + BitVec.ofNat 64 0xa2) (bs := [0x48#8, 0x85#8, 0xdb#8])
    (r := .rbx) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at ha2
  refine step_atom_reg_af (off := 0xa2) (bs := [0x48#8, 0x85#8, 0xdb#8]) rfl (by rw [init_libcAtom_len]; decide) rfl ha2 fun rb2 hag2 => ?_
  have hargv : 0 < e.inputs.argv.length := by cases h : e.inputs.argv with | nil => exact absurd h e.hvalid.1.1 | cons _ _ => simp
  have harg0Ne : execveArgv0 e.inputs ≠ 0#64 := by
    unfold execveArgv0; simp only [hargv, ↓reduceDIte]
    exact ElfInitWorldCore.execveArgvAddr_ne_zero_for x86_platformBytes_le_tls x86_taskSize_lt_tls e.hvalid hargv
  have hzf2 : rb2.rflags.zf = false := by
    rw [(hag2.2.2.1.2.2.2.1 rfl).symm, rflags_zf_setRFlags]; simp [rb1, readReg64_writeReg64_of_ne, hrbx, computeLogicFlags, opSizeMask, bv64_and_mask64, harg0Ne]
  refine libc_jcc (off := 0xa5) (nextOff := 0xab) (bs := [0x75#8, 0x04#8]) (cc := .ne) (disp := 0x04#64)
    hext (by simp [evalCond, hzf2, bv64_add_ofNat]) (hk := ?_)
  have hcstr : ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ⊢
      X86.ptsTo (execveArgv0 e.inputs) .discarded (e.inputs.argv[0]'hargv ++ [0#8]) := by
    unfold execveArgv0; simp only [hargv, ↓reduceDIte]; exact ExecveStackLayout.argv_cstr_ptsTo hargv
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
    (by sep_perm : _ ⊢ ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ hcstr) (by sep_perm))))) ?_
  have h2eq : ∀ r, r ≠ .rax → rb2.readReg64 r = rb.readReg64 r := fun r hr => by
    rw [agreeExcept_af_regs hag2, readReg64_setRFlags]; exact readReg64_writeReg64_of_ne _ _ hr.symm
  have hrbx2 : rb2.readReg64 .rbx = execveArgv0 e.inputs := (h2eq .rbx (by decide)).trans hrbx
  have hab := step_test64_self (cfg := e.cfg) (pc := e.base + BitVec.ofNat 64 0xab) (bs := [0x48#8, 0x85#8, 0xdb#8])
    (r := .rbx) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hab
  refine step_atom_reg_af (off := 0xab) (bs := [0x48#8, 0x85#8, 0xdb#8]) rfl (by rw [init_libcAtom_len]; decide) rfl hab fun rb4 hag4 => ?_
  have hzf4 : rb4.rflags.zf = false := by
    rw [(hag4.2.2.1.2.2.2.1 rfl).symm, rflags_zf_setRFlags, hrbx2]; simp [computeLogicFlags, opSizeMask, bv64_and_mask64, harg0Ne]
  -- 0xae: mov eax, <str1_1> (relocated imm ignored); 0xb3: cmovne rax, rbx (taken -> argv[0])
  have hany := codeAtomLoaded_any4_insn (atom := init_libcAtom) (pl := e.pl) (off := 0xae) (pre := [0xb8#8])
    (by decide) rfl (by rw [init_libcAtom_len]; decide) (by decide)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hany))
      (by sep_perm : _ ⊢ (∃ₛ b0 b1 b2 b3 : BitVec 8, X86.codeAt (e.base + BitVec.ofNat 64 0xae) ([0xb8#8] ++ [b0, b1, b2, b3])) ∗ _))) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun b0 => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun b1 => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun b2 => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun b3 => ?_
  have hae := step_mov_reg32_imm (cfg := e.cfg) (pc := e.base + BitVec.ofNat 64 0xae)
    (imm := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)
    (bs := [0xb8#8, b0, b1, b2, b3]) (dst := .rax) (rb := rb4) (hext _) (by simp) (by simp) (decode_mov_eax_imm32 b0 b1 b2 b3)
  rw [bv64_add_ofNat] at hae
  refine step_ctx (ctx := X86.codeAt (e.base + BitVec.ofNat 64 0xae) [0xb8#8, b0, b1, b2, b3]) (X86.Entails.refl _) hae (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rax (((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64).truncate 32 |>.zeroExtend 64)
  have hb3 := step_cmov64_rr (cfg := e.cfg) (pc := e.base + BitVec.ofNat 64 0xb3) (bs := [0x48#8, 0x0f#8, 0x45#8, 0xc3#8])
    (cc := .ne) (dst := .rax) (src := .rbx) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hb3
  have hcmov : evalCond .ne rb5.rflags = true := by simp only [evalCond, rb5, show (rb4.writeReg64 _ _).rflags = rb4.rflags from rfl, hzf4]; rfl
  simp only [hcmov, ↓reduceIte] at hb3
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb5 ∗ _) ?_
  refine step_atom_reg (off := 0xb3) (nextOff := 0xb7) rfl (by rw [init_libcAtom_len]; decide) rfl hb3 ?_
  let rb6 := rb5.writeReg64 .rax (rb5.readReg64 .rbx)
  have hrax6 : rb6.readReg64 .rax = execveArgv0 e.inputs := by
    simp only [rb6, rb5, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [agreeExcept_af_regs hag4 .rbx, readReg64_setRFlags]; exact hrbx2
  -- 0xb7: mov [__progname_full], rax; 0xbe: mov [__progname], rax
  refine libc_rst64 (r := { offset := 0xba, kind := .pc32, target := .sym "__progname_full" false, addend := -4 })
    (off := 0xb7) (vaOff := 0) (pre := [0x48#8, 0x89#8, 0x05#8]) (oldBs := AsmCore.leBytes64 0#64)
    (srcReg := .rax) (val := execveArgv0 e.inputs) hext hrax6 decode_mov_rip64_rax
    (by rw [hpnfBase, BitVec.add_zero]; sep_perm) (holdLen := AtomSep.Pure.leBytes64_length 0#64) (hk := ?_)
  refine libc_rst64 (r := { offset := 0xc1, kind := .pc32, target := .sym "__progname" false, addend := -4 })
    (off := 0xbe) (vaOff := 0) (pre := [0x48#8, 0x89#8, 0x05#8]) (oldBs := AsmCore.leBytes64 0#64)
    (srcReg := .rax) (val := execveArgv0 e.inputs) hext hrax6 decode_mov_rip64_rax
    (by rw [hpnBase, BitVec.add_zero]; sep_perm) (holdLen := AtomSep.Pure.leBytes64_length 0#64) (hk := ?_)
  have h6eq : ∀ r, r ≠ .rax → rb6.readReg64 r = rb.readReg64 r := fun r hr => by
    simp only [rb6, rb5, readReg64_writeReg64_of_ne _ _ hr.symm]
    rw [agreeExcept_af_regs hag4, readReg64_setRFlags]; exact h2eq r hr
  have hs6 : LibcSaved e.rb0 rb6 :=
    ⟨(h6eq .rbp (by decide)).trans hs.rbp, (h6eq .rsp (by decide)).trans hs.rsp, (h6eq .r12 (by decide)).trans hs.r12,
     (h6eq .r13 (by decide)).trans hs.r13, (h6eq .r15 (by decide)).trans hs.r15, by
      dsimp only [rb6, rb5]; rw [rflags_df_writeReg64, rflags_df_writeReg64, agreeExcept_af_df hag4,
        rflags_df_setRFlags, computeLogicFlags_df, agreeExcept_af_df hag2, rflags_df_setRFlags, computeLogicFlags_df]; exact hs.df⟩
  let CallsFrame : X86.SepProp :=
    LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗ CodeAtomLoaded init_sspAtom e.pl ∗
    auxArray e.auxPtr aux ∗ X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
    X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full sysinfoVal
  have hlenArg0 : (e.inputs.argv[0]'hargv ++ [0#8]).length ≤ 2 ^ 64 := by
    have := e.hvalid.1.strlen (e.inputs.argv[0]'hargv) (List.mem_append_left _ (List.getElem_mem hargv))
    have : MAX_ARG_STRLEN ≤ 2 ^ 64 := by decide
    simp; omega
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
    (by rw [hpnBase, BitVec.add_zero]; dsimp only [CallsFrame]; sep_perm : _ ⊢
      (X86.ptsTo (execveArgv0 e.inputs) .discarded (e.inputs.argv[0]'hargv ++ [0#8]) ∗
        X86.ptsToU64 (e.pl.symAddr "__progname") .full (execveArgv0 e.inputs) ∗ CallsFrame) ∗ _)
    (X86.sepConj_elim_left _ _)))) ?_
  exact init_libc_progname_loop (Frame := CallsFrame) hext hpnBase e.rb0
    (fun rbE _ hsE => X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ CallsFrame)))
      (init_libc_calls e ha hsE))
    (e.inputs.argv[0]'hargv ++ [0#8]) (execveArgv0 e.inputs) (execveArgv0 e.inputs) rb6 (by simp) hlenArg0 hrax6 hs6

/-- Post-auxv global stores (`0x69..0x94`): copies `aux[16]` to `__hwcap`, conditionally copies
    nonzero `aux[32]` to `__sysinfo`, and delegates `0x94..0x178` to `init_libc_progname_setup`. -/
private theorem init_libc_after_auxv (e : LibcEnv) {rb : X86Regs} {aux : List (BitVec 64)}
    (ha : AuxFacts e aux) (hs : LibcSaved e.rb0 rb) (hrbx : rb.readReg64 .rbx = execveArgv0 e.inputs) :
    X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0x69)
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb ∗
        ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗
        LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗ CodeAtomLoaded init_sspAtom e.pl ∗
        auxArray e.auxPtr aux ∗ X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
        X86.ptsTo (e.pl.symAddr "__libc" + 0x30#64) .full (List.replicate 8 0#8) ∗
        X86.ptsToU64 (e.pl.symAddr "__hwcap") .full 0#64 ∗
        X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full 0#64 ∗
        X86.ptsToU64 (e.pl.symAddr "__progname") .full 0#64 ∗
        X86.ptsToU64 (e.pl.symAddr "__progname_full") .full 0#64) e.post := by
  have hext : ∀ pc, e.cfg.prog.externAt? pc = none := fun _ => rfl
  have hhwBase : e.pl.codeTargetBase (.sym "__hwcap" false) = e.pl.symAddr "__hwcap" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.hwcap_def]
  have hsysBase : e.pl.codeTargetBase (.sym "__sysinfo" false) = e.pl.symAddr "__sysinfo" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.sysinfo_def]
  -- 0x69: mov rcx, aux[16]; 0x70: mov rax, aux[32]; 0x74: mov [__hwcap], rcx
  refine libc_aux_ld64 (off := 0x69) (k := 16) (bs := [0x48#8, 0x8b#8, 0x8d#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .rcx) (base := .rbp) (disp := 0xffffffffffffff20#64) (auxPtr := e.auxPtr) hext ha.len (by decide)
    (by rw [hs.rbp]; exact sp1_add_eq_auxPtr_add _ _ 16) (by sep_perm) (hk := ?_)
  let rb1 := rb.writeReg64 .rcx (aux[16]'(by have := ha.len; omega))
  refine libc_aux_ld64 (off := 0x70) (k := 32) (bs := [0x48#8, 0x8b#8, 0x45#8, 0xa0#8])
    (dst := .rax) (base := .rbp) (disp := 0xffffffffffffffa0#64) (auxPtr := e.auxPtr) hext ha.len (by decide)
    (by simp [readReg64_writeReg64_of_ne, hs.rbp]; exact sp1_add_eq_auxPtr_add _ _ 32) (by sep_perm) (hk := ?_)
  let rb2 := rb1.writeReg64 .rax (aux[32]'(by have := ha.len; omega))
  refine libc_rst64 (r := { offset := 0x77, kind := .pc32, target := .sym "__hwcap" false, addend := -4 })
    (off := 0x74) (vaOff := 0) (pre := [0x48#8, 0x89#8, 0x0d#8]) (oldBs := AsmCore.leBytes64 0#64)
    (srcReg := .rcx) (val := aux[16]'(by have := ha.len; omega)) hext
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) decode_mov_rip64_rcx
    (by rw [hhwBase, BitVec.add_zero]; sep_perm) (holdLen := AtomSep.Pure.leBytes64_length 0#64) (hk := ?_)
  -- 0x7b: test rax, rax; 0x7e: je 0x94
  have h7b := step_test64_self (cfg := e.cfg) (pc := e.base + BitVec.ofNat 64 0x7b) (bs := [0x48#8, 0x85#8, 0xc0#8])
    (r := .rax) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h7b
  refine step_atom_reg_af (off := 0x7b) (bs := [0x48#8, 0x85#8, 0xc0#8]) rfl (by rw [init_libcAtom_len]; decide) rfl h7b fun rb3 hag3 => ?_
  have h3eq : ∀ r, r ≠ .rax → r ≠ .rcx → rb3.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    rw [agreeExcept_af_regs hag3, readReg64_setRFlags]
    simp [rb2, rb1, readReg64_writeReg64_of_ne _ _ h1.symm, readReg64_writeReg64_of_ne _ _ h2.symm]
  have hs3 : LibcSaved e.rb0 rb3 :=
    ⟨(h3eq .rbp (by decide) (by decide)).trans hs.rbp, (h3eq .rsp (by decide) (by decide)).trans hs.rsp,
     (h3eq .r12 (by decide) (by decide)).trans hs.r12, (h3eq .r13 (by decide) (by decide)).trans hs.r13,
     (h3eq .r15 (by decide) (by decide)).trans hs.r15, by rw [agreeExcept_af_df hag3, rflags_df_setRFlags, computeLogicFlags_df]; exact hs.df⟩
  have hNext := init_libc_progname_setup e (sysinfoVal := aux[32]'(by have := ha.len; omega))
    ha hs3 ((h3eq .rbx (by decide) (by decide)).trans hrbx)
  by_cases hsys0 : aux[32]'(by have := ha.len; omega) = 0#64
  · have hzf3 : rb3.rflags.zf = true := by rw [(hag3.2.2.1.2.2.2.1 rfl).symm, rflags_zf_setRFlags]; simp [rb2, readReg64_writeReg64_self, hsys0, computeLogicFlags]
    refine libc_jcc (off := 0x7e) (nextOff := 0x94) (bs := [0x74#8, 0x14#8]) (cc := .e) (disp := 0x14#64)
      hext (by simp [evalCond, hzf3, bv64_add_ofNat]) (hk := ?_)
    exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
      (by rw [hsys0]; sep_perm : _ ⊢ (ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗
        LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗ CodeAtomLoaded init_sspAtom e.pl ∗
        auxArray e.auxPtr aux ∗ X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
        X86.ptsTo (e.pl.symAddr "__libc" + 0x30#64) .full (List.replicate 8 0#8) ∗
        X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full (aux[32]'(by have := ha.len; omega)) ∗
        X86.ptsToU64 (e.pl.symAddr "__progname") .full 0#64 ∗ X86.ptsToU64 (e.pl.symAddr "__progname_full") .full 0#64) ∗ _)
      (X86.sepConj_elim_left _ _)))) hNext
  · have hzf3 : rb3.rflags.zf = false := by
      rw [(hag3.2.2.1.2.2.2.1 rfl).symm, rflags_zf_setRFlags]; simp [rb2, readReg64_writeReg64_self, hsys0, computeLogicFlags, opSizeMask, bv64_and_mask64]
    refine libc_jcc (off := 0x7e) (nextOff := 0x80) (bs := [0x74#8, 0x14#8]) (cc := .e) (disp := 0x14#64)
      hext (by simp [evalCond, hzf3, bv64_add_ofNat]) (hk := ?_)
    have hrax3 : rb3.readReg64 .rax = aux[32]'(by have := ha.len; omega) := by
      rw [agreeExcept_af_regs hag3 .rax]; simp [rb2, readReg64_setRFlags, readReg64_writeReg64_self]
    refine libc_rst64 (r := { offset := 0x83, kind := .pc32, target := .sym "__sysinfo" false, addend := -4 })
      (off := 0x80) (vaOff := 0) (pre := [0x48#8, 0x89#8, 0x05#8]) (oldBs := AsmCore.leBytes64 0#64)
      (srcReg := .rax) (val := aux[32]'(by have := ha.len; omega)) hext hrax3 decode_mov_rip64_rax
      (by rw [hsysBase, BitVec.add_zero]; sep_perm) (holdLen := AtomSep.Pure.leBytes64_length 0#64) (hk := ?_)
    have hj87 := step_jmp_rel (cfg := e.cfg) (pc := e.base + BitVec.ofNat 64 0x87) (bs := [0xeb#8, 0x0b#8])
      (disp := 0x0b#64) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hj87
    refine step_atom_reg (off := 0x87) (nextOff := 0x94) rfl (by rw [init_libcAtom_len]; decide) rfl hj87 ?_
    exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
      (by rw [hsysBase, BitVec.add_zero]; sep_perm : _ ⊢ (ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗
        LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗ CodeAtomLoaded init_sspAtom e.pl ∗
        auxArray e.auxPtr aux ∗ X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
        X86.ptsTo (e.pl.symAddr "__libc" + 0x30#64) .full (List.replicate 8 0#8) ∗
        X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full (aux[32]'(by have := ha.len; omega)) ∗
        X86.ptsToU64 (e.pl.symAddr "__progname") .full 0#64 ∗ X86.ptsToU64 (e.pl.symAddr "__progname_full") .full 0#64) ∗ _)
      (X86.sepConj_elim_left _ _)))) hNext

private theorem evalCond_a_sub64 (a b : BitVec 64) (df : Bool) :
    evalCond .a (computeSub .Q64 a b false df).2 = decide (b.toNat < a.toNat) := by
  simp only [evalCond, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64]
  by_cases h : b.toNat < a.toNat
  · have hcf : decide (a.toNat < b.toNat) = false := decide_eq_false (by omega)
    have hzf : (a - b == 0#64) = false := by simp only [beq_eq_false_iff_ne]; intro heq; bv_omega
    simp [h, hcf, hzf]
  · simp only [h, decide_false, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, beq_iff_eq]
    by_cases heq : a = b; · exact Or.inr (by rw [heq, BitVec.sub_self])
    · exact Or.inl (by have : a.toNat ≠ b.toNat := fun h' => heq (BitVec.eq_of_toNat_eq h'); omega)

private theorem scanAuxvPairs_take_succ (pairs : List (BitVec 64 × BitVec 64)) {i : Nat}
    (hi : i < pairs.length) (t : BitVec 64) :
    scanAuxvPairs (pairs.take (i + 1)) t =
      if (pairs[i]'hi).1 = t then (pairs[i]'hi).2 else scanAuxvPairs (pairs.take i) t := by
  rw [List.take_succ_eq_append_getElem hi]
  induction (pairs.take i) with
  | nil => simp [scanAuxvPairs]
  | cons p ps _ih => simp only [List.cons_append, scanAuxvPairs]; by_cases h : (pairs[i]'hi).1 = t <;> simp [h]

/-- Single `0x4b..0x5d` body step of the `auxv` scan loop (shared by both last and non-last entries). -/
private theorem init_libc_auxv_step {cfg : RunCfg} {pl : LinkPlacement}
    {sp phdrAddr entryAddr : BitVec 64} {inputs : ProcessInputs} {phnum i : Nat}
    {Frame : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (rb0 : X86Regs) (rbxV : BitVec 64)
    (hi : i < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length)
    {aux : List (BitVec 64)} {rb : X86Regs}
    (hauxLen : aux.length = 38)
    (hinv : ∀ (t : Nat) (ht : t < 38), aux[t]'(by omega) = scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).take i) (BitVec.ofNat 64 t))
    (hrax : rb.readReg64 .rax = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[i]'hi).1)
    (hr14 : rb.readReg64 .r14 = execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (i + 1)))
    (hrbx : rb.readReg64 .rbx = rbxV) (hs : LibcSaved rb0 rb)
    (hk : ∀ (rb2 : X86Regs) (aux' : List (BitVec 64)) (hauxLen' : aux'.length = 38),
      (∀ (t : Nat) (ht : t < 38), aux'[t]'(by omega) = scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).take (i + 1)) (BitVec.ofNat 64 t)) →
      rb2.readReg64 .r14 = execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (i + 1)) →
      rb2.readReg64 .rbx = rbxV → LibcSaved rb0 rb2 →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0x5d)
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb2 ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
          auxArray (rb0.readReg64 .rsp - 8#64 - 0x160#64) aux' ∗ Frame) post) :
    X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0x4b)
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗
        ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
        auxArray (rb0.readReg64 .rsp - 8#64 - 0x160#64) aux ∗ Frame) post := by
  let base := pl.atomAddr init_libcAtom.id
  let auxPtr := rb0.readReg64 .rsp - 8#64 - 0x160#64
  let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  let tag := (pairs[i]'hi).1; let val := (pairs[i]'hi).2
  have h4b := step_cmp_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x4b) (imm := 0x25#64)
    (bs := [0x48#8, 0x83#8, 0xf8#8, 0x25#8]) (r := .rax) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h4b
  refine step_atom_reg (off := 0x4b) (nextOff := 0x4f) rfl (by rw [init_libcAtom_len]; decide) rfl h4b ?_
  refine abstr_regs fun rb1 hrb1 => ?_
  have hs1 : LibcSaved rb0 rb1 :=
    ⟨by rw [hrb1, readReg64_setRFlags]; exact hs.rbp, by rw [hrb1, readReg64_setRFlags]; exact hs.rsp,
     by rw [hrb1, readReg64_setRFlags]; exact hs.r12, by rw [hrb1, readReg64_setRFlags]; exact hs.r13,
     by rw [hrb1, readReg64_setRFlags]; exact hs.r15, by rw [hrb1, rflags_df_setRFlags, computeSub_df]; exact hs.df⟩
  by_cases hle37 : tag.toNat ≤ 37
  · have hja : evalCond .a rb1.rflags = false := by
      rw [hrb1]; change evalCond .a (computeSub .Q64 (rb.readReg64 .rax) 0x25#64 false rb.rflags.df).2 = false
      rw [hrax, evalCond_a_sub64]; simp only [decide_eq_false_iff_not]; change ¬(37 < tag.toNat); omega
    refine libc_jcc (off := 0x4f) (nextOff := 0x51) (bs := [0x77#8, 0x0c#8]) (cc := .a) (disp := 0x0c#64)
      hext (by simp [hja, bv64_add_ofNat]) (hk := ?_)
    have hVal : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * i + 8)) .discarded val := by
      rw [← ptsToU64G_eq_x86]; exact X86.Entails.trans (ExecveStackLayout.auxv_entry_ptsTo hi) (X86.sepConj_elim_right _ _)
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hVal)) (by sep_perm))))) ?_
    refine step_atom_ld64 (off := 0x51) (bs := [0x49#8, 0x8b#8, 0x4e#8, 0xf8#8]) (dst := .rcx) (base := .r14)
      (disp := 0xfffffffffffffff8#64) (va := execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * i + 8)) (val := val) (q := .discarded)
      hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide)
      (by rw [hrb1, readReg64_setRFlags, hr14, show 16 * (i + 1) = (16 * i + 8) + 8 by omega, ← bv64_add_ofNat,
          BitVec.add_assoc, show (BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]) (by sep_perm) ?_
    let rb2 := rb1.writeReg64 .rcx val
    refine step_atom_st64 (off := 0x55) (len := 8) (sub := [0x48#8, 0x89#8, 0x8c#8, 0xc5#8, 0xa0#8, 0xfe#8, 0xff#8, 0xff#8])
      (addr := { base := some .rbp, index := some (.rax, .s8), disp := 0xfffffffffffffea0#64 })
      (src := .reg .rcx) (va := auxPtr + BitVec.ofNat 64 (8 * tag.toNat)) (val := val)
      (oldBs := AsmCore.leBytes64 (aux[tag.toNat]'(by omega)))
      hext rfl (by rw [init_libcAtom_len]; decide) rfl rfl (by decide) (by decide) (by decide) (AtomSep.Pure.leBytes64_length _)
      (fun s hrbS => by
        have hrp : s.readReg64 .rbp = rb0.readReg64 .rsp - 8#64 := (state_readReg64 hrbS .rbp).trans hs1.rbp
        have hra : s.readReg64 .rax = tag := (state_readReg64 hrbS .rax).trans (by rw [show rb2.readReg64 .rax = rb1.readReg64 .rax from rfl, hrb1, readReg64_setRFlags]; exact hrax)
        dsimp only [X86.evalAddr, X86.evalEffectiveOffset, Scale.shift]; rw [hrp, hra]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hmul : BitVec.ofNat 64 (8 * tag.toNat) = tag <<< 3 := by
          rw [← BitVec.eq_of_toNat_eq (by simp : (BitVec.ofNat 64 tag.toNat).toNat = tag.toNat)]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
        rw [hmul]; dsimp only [auxPtr]
        rw [BitVec.sub_eq_add_neg (rb0.readReg64 .rsp - 8#64), show (-0x160#64 : BitVec 64) = 0xfffffffffffffea0#64 from rfl]
        ac_rfl)
      (fun s hrbS => by dsimp [readOperand, readRmOperand, CpuState.readRegSize]; rw [state_readReg64 hrbS]; rfl)
      (X86.Entails.trans (by sep_perm : _ ⊢ auxArray auxPtr aux ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (auxArray_focus auxPtr aux (k := tag.toNat) (by omega) (by omega)))) (by sep_perm))) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
      (by sep_perm : _ ⊢ (X86.ptsToU64 (auxPtr + BitVec.ofNat 64 (8 * tag.toNat)) .full val ∗
        X86.ptsTo auxPtr .full ((aux.take tag.toNat).flatMap AsmCore.leBytes64) ∗
        X86.ptsTo (auxPtr + BitVec.ofNat 64 (8 * (tag.toNat + 1))) .full ((aux.drop (tag.toNat + 1)).flatMap AsmCore.leBytes64)) ∗
        ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗ Frame ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (auxArray_unfocus auxPtr aux (k := tag.toNat) (by omega) (by omega) val)))
        (X86.Entails.trans (by sep_perm : _ ⊢ (ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗ auxArray auxPtr (aux.set tag.toNat val) ∗ Frame) ∗ _)
          (X86.sepConj_elim_left _ _)))))) ?_
    refine hk rb2 (aux.set tag.toNat val) (by simp [hauxLen]) (fun t ht => ?_)
      (by rw [show rb2.readReg64 .r14 = rb1.readReg64 .r14 from rfl, hrb1, readReg64_setRFlags]; exact hr14)
      (by rw [show rb2.readReg64 .rbx = rb1.readReg64 .rbx from rfl, hrb1, readReg64_setRFlags]; exact hrbx)
      ⟨hs1.rbp, hs1.rsp, hs1.r12, hs1.r13, hs1.r15, hs1.df⟩
    rw [scanAuxvPairs_take_succ pairs hi]
    by_cases heqt : tag.toNat = t
    · have hbv : (pairs[i]'hi).1 = BitVec.ofNat 64 t := BitVec.eq_of_toNat_eq (by dsimp only [tag] at heqt; rw [heqt, BitVec.toNat_ofNat]; omega)
      subst heqt; rw [List.getElem_set_self, ite_eq_left hbv]
    · have hbv : (pairs[i]'hi).1 ≠ BitVec.ofNat 64 t := fun h => heqt (by dsimp only [tag]; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at this; omega)
      rw [List.getElem_set_ne heqt, ite_eq_right hbv]; exact hinv t ht
  · have hja : evalCond .a rb1.rflags = true := by
      rw [hrb1]; change evalCond .a (computeSub .Q64 (rb.readReg64 .rax) 0x25#64 false rb.rflags.df).2 = true
      rw [hrax, evalCond_a_sub64]; simp only [decide_eq_true_eq]; change 37 < tag.toNat; omega
    refine libc_jcc (off := 0x4f) (nextOff := 0x5d) (bs := [0x77#8, 0x0c#8]) (cc := .a) (disp := 0x0c#64)
      hext (by simp [hja, bv64_add_ofNat]) (hk := ?_)
    refine hk rb1 aux hauxLen (fun t ht => ?_) (by rw [hrb1, readReg64_setRFlags]; exact hr14)
      (by rw [hrb1, readReg64_setRFlags]; exact hrbx) hs1
    rw [scanAuxvPairs_take_succ pairs hi]
    have hbv : (pairs[i]'hi).1 ≠ BitVec.ofNat 64 t := fun h => by dsimp only [tag] at hle37; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at this; omega
    rw [ite_eq_right hbv]; exact hinv t ht

/-- `auxv` scan loop (`0x4b..0x69`): stores every `auxv` entry with `tag ≤ 37` into `aux[tag]`,
    exiting at `0x69` with `aux[t] = scanAuxvPairs (execveAuxvEntries ...) t`. -/
private theorem init_libc_auxv_loop {cfg : RunCfg} {pl : LinkPlacement}
    {sp phdrAddr entryAddr : BitVec 64} {inputs : ProcessInputs} {phnum : Nat}
    {Frame : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hvalid : ProcessInputs.Valid inputs)
    (rb0 : X86Regs) (rbxV : BitVec 64)
    (hk : ∀ (rbE : X86Regs) (auxE : List (BitVec 64)) (hauxLenE : auxE.length = 38),
      (∀ (t : Nat) (ht : t < 38), auxE[t]'(by omega) = scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) (BitVec.ofNat 64 t)) →
      rbE.readReg64 .rbx = rbxV → LibcSaved rb0 rbE →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0x69)
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rbE ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
          auxArray (rb0.readReg64 .rsp - 8#64 - 0x160#64) auxE ∗ Frame) post) :
    ∀ (rem i : Nat) (aux : List (BitVec 64)) (rb : X86Regs)
      (hir : i + rem + 1 = (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length)
      (hauxLen : aux.length = 38),
      (∀ (t : Nat) (ht : t < 38), aux[t]'(by omega) = scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).take i) (BitVec.ofNat 64 t)) →
      rb.readReg64 .rax = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[i]'(by omega)).1 →
      rb.readReg64 .r14 = execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (i + 1)) →
      rb.readReg64 .rbx = rbxV → LibcSaved rb0 rb →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0x4b)
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
          auxArray (rb0.readReg64 .rsp - 8#64 - 0x160#64) aux ∗ Frame) post := by
  let base := pl.atomAddr init_libcAtom.id
  let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  have hnz : ∀ p ∈ pairs, p.1 ≠ 0#64 := ElfInitCore.execveAuxvEntries_tag_ne_zero_for phdrAddr 56 phnum entryAddr hvalid.2.1.1
  intro rem; induction rem with
  | zero =>
    intro i aux rb hir hauxLen hinv hrax hr14 hrbx hs
    refine init_libc_auxv_step hext rb0 rbxV (by omega) hauxLen hinv hrax hr14 hrbx hs fun rb2 aux' hauxLen' hinv' hr14_2 hrbx2 hs2 => ?_
    have hNull : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * pairs.length)) .discarded 0#64 := by
      rw [← ptsToU64G_eq_x86]; exact X86.Entails.trans ExecveStackLayout.auxv_null_ptsTo (X86.sepConj_elim_left _ _)
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hNull)) (by sep_perm))))) ?_
    refine step_atom_ld64 (off := 0x5d) (bs := [0x49#8, 0x8b#8, 0x06#8]) (dst := .rax) (base := .r14)
      (disp := 0#64) (va := execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * pairs.length)) (val := 0#64) (q := .discarded)
      hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide)
      (by rw [hr14_2, show i + 1 = pairs.length by omega, BitVec.add_zero]) (by sep_perm) ?_
    let rb3 := rb2.writeReg64 .rax 0#64
    have h60 := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x60) (imm := 0x10#64)
      (bs := [0x49#8, 0x83#8, 0xc6#8, 0x10#8]) (r := .r14) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at h60
    refine step_atom_reg (off := 0x60) (nextOff := 0x64) rfl (by rw [init_libcAtom_len]; decide) rfl h60 ?_
    refine abstr_regs fun rb4 hrb4 => ?_
    have h64 := step_test64_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x64) (bs := [0x48#8, 0x85#8, 0xc0#8])
      (r := .rax) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at h64
    refine step_atom_reg_af (off := 0x64) (bs := [0x48#8, 0x85#8, 0xc0#8]) rfl (by rw [init_libcAtom_len]; decide) rfl h64 fun rb5 hag5 => ?_
    have hzf5 : rb5.rflags.zf = true := by
      rw [(hag5.2.2.1.2.2.2.1 rfl).symm, rflags_zf_setRFlags, hrb4]
      simp [rb3, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, computeLogicFlags]
    refine libc_jcc (off := 0x67) (nextOff := 0x69) (bs := [0x75#8, 0xe2#8]) (cc := .ne) (disp := 0xffffffffffffffe2#64)
      hext (by simp [evalCond, hzf5, bv64_add_ofNat]) (hk := ?_)
    have h5eq : ∀ r, r ≠ .rax → r ≠ .r14 → rb5.readReg64 r = rb2.readReg64 r := fun r h1 h2 => by
      rw [agreeExcept_af_regs hag5, readReg64_setRFlags, hrb4]
      simp [rb3, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm, readReg64_writeReg64_of_ne _ _ h2.symm]
    have hs5 : LibcSaved rb0 rb5 :=
      ⟨(h5eq .rbp (by decide) (by decide)).trans hs2.rbp, (h5eq .rsp (by decide) (by decide)).trans hs2.rsp,
       (h5eq .r12 (by decide) (by decide)).trans hs2.r12, (h5eq .r13 (by decide) (by decide)).trans hs2.r13,
       (h5eq .r15 (by decide) (by decide)).trans hs2.r15,
       by rw [agreeExcept_af_df hag5, rflags_df_setRFlags, computeLogicFlags_df, hrb4, rflags_df_setRFlags, computeAdd_df]; exact hs2.df⟩
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
      (by sep_perm : _ ⊢ (ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗ auxArray (rb0.readReg64 .rsp - 8#64 - 0x160#64) aux' ∗ Frame) ∗ _)
      (X86.sepConj_elim_left _ _)))) ?_
    exact hk rb5 aux' hauxLen' (fun t ht => by
      change aux'[t] = scanAuxvPairs pairs (BitVec.ofNat 64 t)
      rw [← List.take_of_length_le (show pairs.length ≤ i + 1 by change i + 0 + 1 = pairs.length at hir; omega)]
      exact hinv' t ht)
      ((h5eq .rbx (by decide) (by decide)).trans hrbx2) hs5
  | succ rem' ih =>
    intro i aux rb hir hauxLen hinv hrax hr14 hrbx hs
    have hi1 : i + 1 < pairs.length := by change i + (rem' + 1) + 1 = pairs.length at hir; omega
    refine init_libc_auxv_step hext rb0 rbxV (by omega) hauxLen hinv hrax hr14 hrbx hs fun rb2 aux' hauxLen' hinv' hr14_2 hrbx2 hs2 => ?_
    let nextTag := (pairs[i + 1]'hi1).1
    have hNextTag : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (i + 1))) .discarded nextTag := by
      rw [← ptsToU64G_eq_x86]; exact X86.Entails.trans (ExecveStackLayout.auxv_entry_ptsTo hi1) (X86.sepConj_elim_left _ _)
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hNextTag)) (by sep_perm))))) ?_
    refine step_atom_ld64 (off := 0x5d) (bs := [0x49#8, 0x8b#8, 0x06#8]) (dst := .rax) (base := .r14)
      (disp := 0#64) (va := execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (i + 1))) (val := nextTag) (q := .discarded)
      hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide)
      (by rw [hr14_2, BitVec.add_zero]) (by sep_perm) ?_
    let rb3 := rb2.writeReg64 .rax nextTag
    have h60 := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x60) (imm := 0x10#64)
      (bs := [0x49#8, 0x83#8, 0xc6#8, 0x10#8]) (r := .r14) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at h60
    refine step_atom_reg (off := 0x60) (nextOff := 0x64) rfl (by rw [init_libcAtom_len]; decide) rfl h60 ?_
    refine abstr_regs fun rb4 hrb4 => ?_
    have h64 := step_test64_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x64) (bs := [0x48#8, 0x85#8, 0xc0#8])
      (r := .rax) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at h64
    refine step_atom_reg_af (off := 0x64) (bs := [0x48#8, 0x85#8, 0xc0#8]) rfl (by rw [init_libcAtom_len]; decide) rfl h64 fun rb5 hag5 => ?_
    have hzf5 : rb5.rflags.zf = false := by
      rw [(hag5.2.2.1.2.2.2.1 rfl).symm, rflags_zf_setRFlags, hrb4]
      simp [rb3, nextTag, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, computeLogicFlags,
        opSizeMask, bv64_and_mask64, hnz (pairs[i + 1]'hi1) (List.getElem_mem hi1)]
    refine libc_jcc (off := 0x67) (nextOff := 0x4b) (bs := [0x75#8, 0xe2#8]) (cc := .ne) (disp := 0xffffffffffffffe2#64)
      hext (by simp only [List.length_cons, List.length_nil, evalCond, hzf5, Bool.not_false, ↓reduceIte]; exact bv64_pc_rel _) (hk := ?_)
    have h5eq : ∀ r, r ≠ .rax → r ≠ .r14 → rb5.readReg64 r = rb2.readReg64 r := fun r h1 h2 => by
      rw [agreeExcept_af_regs hag5, readReg64_setRFlags, hrb4]
      simp [rb3, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm, readReg64_writeReg64_of_ne _ _ h2.symm]
    have hs5 : LibcSaved rb0 rb5 :=
      ⟨(h5eq .rbp (by decide) (by decide)).trans hs2.rbp, (h5eq .rsp (by decide) (by decide)).trans hs2.rsp,
       (h5eq .r12 (by decide) (by decide)).trans hs2.r12, (h5eq .r13 (by decide) (by decide)).trans hs2.r13,
       (h5eq .r15 (by decide) (by decide)).trans hs2.r15,
       by rw [agreeExcept_af_df hag5, rflags_df_setRFlags, computeLogicFlags_df, hrb4, rflags_df_setRFlags, computeAdd_df]; exact hs2.df⟩
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
      (by sep_perm : _ ⊢ (ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗ auxArray (rb0.readReg64 .rsp - 8#64 - 0x160#64) aux' ∗ Frame) ∗ _)
      (X86.sepConj_elim_left _ _)))) ?_
    exact ih (i + 1) aux' rb5 (by omega) hauxLen' hinv'
      (by rw [agreeExcept_af_regs hag5 .rax, readReg64_setRFlags, hrb4]; simp [rb3, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; rfl)
      (by rw [agreeExcept_af_regs hag5 .r14, readReg64_setRFlags, hrb4]
          simp only [rb3, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr14_2]
          rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat, show 16 * (i + 1) + 16 = 16 * (i + 1 + 1) by omega])
      ((h5eq .rbx (by decide) (by decide)).trans hrbx2) hs5

/-- Single iteration of the `envp` NUL-skip loop (`0x2e..0x36`). -/
private theorem init_libc_envp_step {cfg : RunCfg} {pl : LinkPlacement} {va val : BitVec 64}
    {rb0 rb : X86Regs} {rbxV : BitVec 64} {Frame : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hr14 : rb.readReg64 .r14 = va) (hrbx : rb.readReg64 .rbx = rbxV) (hs : LibcSaved rb0 rb)
    (hnext : ∀ rb2 : X86Regs, rb2.readReg64 .r14 = va + 8#64 → rb2.readReg64 .rbx = rbxV → LibcSaved rb0 rb2 →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 (if val = 0#64 then 0x38 else 0x2e))
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb2 ∗ Frame) post) :
    X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0x2e)
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗ X86.ptsToU64 va .discarded val ∗ Frame) post := by
  let base := pl.atomAddr init_libcAtom.id
  refine step_atom_cmp_mem64_imm (off := 0x2e) (len := 4) (sub := [0x49#8, 0x83#8, 0x3e#8, 0x00#8])
    (addr := baseDispAddr .r14 0#64) (va := va) (val := val) (imm := 0#64) (q := .discarded)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl rfl (by decide) (by decide) (by decide)
    (fun s hrbS => by
      dsimp only [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr]
      rw [state_readReg64 hrbS .r14, hr14]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]) (by sep_perm) ?_
  refine abstr_regs fun rb1 hrb1 => ?_
  have h32 := step_lea_baseDisp (cfg := cfg) (pc := base + BitVec.ofNat 64 0x32) (disp := 8#64)
    (bs := [0x4d#8, 0x8d#8, 0x76#8, 0x08#8]) (dst := .r14) (base := .r14) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h32
  refine step_atom_reg (off := 0x32) (nextOff := 0x36) rfl (by rw [init_libcAtom_len]; decide) rfl h32 ?_
  let rb2 := rb1.writeReg64 .r14 (rb1.readReg64 .r14 + 8#64)
  have hzf2 : rb2.rflags.zf = decide (val = 0#64) := by
    rw [show rb2.rflags.zf = rb1.rflags.zf from rfl, hrb1, rflags_zf_setRFlags]
    simp only [computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64]
    by_cases h0 : val = 0#64 <;> simp [h0]
  have h2eq : ∀ r, r ≠ .r14 → rb2.readReg64 r = rb.readReg64 r := fun r hr => by
    simp only [rb2, readReg64_writeReg64_of_ne _ _ hr.symm]; rw [hrb1, readReg64_setRFlags]
  have hs2 : LibcSaved rb0 rb2 :=
    ⟨(h2eq .rbp (by decide)).trans hs.rbp, (h2eq .rsp (by decide)).trans hs.rsp, (h2eq .r12 (by decide)).trans hs.r12,
     (h2eq .r13 (by decide)).trans hs.r13, (h2eq .r15 (by decide)).trans hs.r15,
     by rw [show rb2.rflags.df = rb1.rflags.df from rfl, hrb1, rflags_df_setRFlags, computeSub_df]; exact hs.df⟩
  have hr14_2 : rb2.readReg64 .r14 = va + 8#64 := by simp [rb2, readReg64_writeReg64_self, hrb1, readReg64_setRFlags, hr14]
  refine libc_jcc (off := 0x36) (nextOff := if val = 0#64 then 0x38 else 0x2e) (bs := [0x75#8, 0xf6#8])
    (cc := .ne) (disp := 0xfffffffffffffff6#64) (rb := rb2) hext (by
      by_cases h0 : val = 0#64
      · simp [h0, evalCond, hzf2, bv64_add_ofNat]
      · simp only [h0, ↓reduceIte, List.length_cons, List.length_nil, evalCond, hzf2, decide_false, Bool.not_false]
        exact bv64_pc_rel _) (hk := ?_)
  exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.Entails.trans (by sep_perm : _ ⊢ Frame ∗ X86.ptsToU64 va .discarded val) (X86.sepConj_elim_left _ _))))
    (hnext rb2 hr14_2 ((h2eq .rbx (by decide)).trans hrbx) hs2)

/-- `envp` NUL-skip loop (`0x2e..0x38`): advances `r14` past `inputs.envp` and its trailing `NULL` to `execveAuxvPtr`. -/
private theorem init_libc_envp_loop {cfg : RunCfg} {pl : LinkPlacement}
    {sp phdrAddr entryAddr : BitVec 64} {inputs : ProcessInputs} {phnum : Nat}
    {Frame : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hvalid : ProcessInputs.Valid inputs)
    (rb0 : X86Regs) (rbxV : BitVec 64)
    (hk : ∀ rbE : X86Regs, rbE.readReg64 .r14 = execveAuxvPtr sp inputs → rbE.readReg64 .rbx = rbxV → LibcSaved rb0 rbE →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0x38)
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rbE ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗ Frame) post) :
    ∀ (rem j : Nat) (rb : X86Regs), j + rem = inputs.envp.length →
      rb.readReg64 .r14 = execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * j) →
      rb.readReg64 .rbx = rbxV → LibcSaved rb0 rb →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0x2e)
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗ Frame) post := by
  intro rem; induction rem with
  | zero =>
    intro j rb hjr hr14 hrbx hs; obtain rfl : j = inputs.envp.length := by omega
    have hNull : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length)) .discarded 0#64 := by
      rw [← ptsToU64G_eq_x86]; exact ExecveStackLayout.envp_null_ptsTo
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hNull)) (by sep_perm))))) ?_
    refine init_libc_envp_step hext hr14 hrbx hs fun rb2 hr14_2 hrbx2 hs2 => ?_
    exact hk rb2 (by rw [hr14_2, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat, execveAuxvPtr_eq_envpPtr_add, show 8 * inputs.envp.length + 8 = 8 * (inputs.envp.length + 1) by omega]) hrbx2 hs2
  | succ rem' ih =>
    intro j rb hjr hr14 hrbx hs; have hj : j < inputs.envp.length := by omega
    let eptr := (execveEnvpAddrs inputs)[j]'(by simp [execveEnvpAddrs, ElfInitCore.length_execveEnvpAddrsFor, hj])
    have heNe : eptr ≠ 0#64 := ElfInitWorldCore.execveEnvpAddr_ne_zero_for x86_platformBytes_le_tls x86_taskSize_lt_tls hvalid hj
    have hPtr : ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        X86.ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * j)) .discarded eptr := by
      rw [← ptsToU64G_eq_x86]; exact ExecveStackLayout.envp_ptr_ptsTo hj
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hPtr)) (by sep_perm))))) ?_
    refine init_libc_envp_step hext hr14 hrbx hs fun rb2 hr14_2 hrbx2 hs2 => ?_
    rw [ite_eq_right heNe]
    exact ih (j + 1) rb2 (by omega)
      (by rw [hr14_2, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat, show 8 * j + 8 = 8 * (j + 1) by omega]) hrbx2 hs2

/-- Bridge from `0x38` (`mov [__libc+8], r14` + first `auxv` tag check) into `init_libc_auxv_loop` and `init_libc_after_auxv`. -/
private theorem init_libc_auxv_start (e : LibcEnv) {rb : X86Regs}
    (hr14 : rb.readReg64 .r14 = execveAuxvPtr e.sp e.inputs)
    (hrbx : rb.readReg64 .rbx = execveArgv0 e.inputs) (hs : LibcSaved e.rb0 rb) :
    X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0x38)
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb ∗
        ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗
        LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗ CodeAtomLoaded init_sspAtom e.pl ∗
        auxArray e.auxPtr (List.replicate 38 0#64) ∗ X86.stackBytes e.auxPtr e.callCap ∗
        LibcSavedStack e.rb0 e.retAddr ∗
        X86.ptsTo (e.pl.symAddr "__libc" + 0x08#64) .full (List.replicate 8 0#8) ∗
        X86.ptsTo (e.pl.symAddr "__libc" + 0x30#64) .full (List.replicate 8 0#8) ∗
        X86.ptsToU64 (e.pl.symAddr "__hwcap") .full 0#64 ∗ X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full 0#64 ∗
        X86.ptsToU64 (e.pl.symAddr "__progname") .full 0#64 ∗ X86.ptsToU64 (e.pl.symAddr "__progname_full") .full 0#64) e.post := by
  have hext : ∀ pc, e.cfg.prog.externAt? pc = none := fun _ => rfl
  have hlibcBase : e.pl.codeTargetBase (.sym "__libc" false) = e.pl.symAddr "__libc" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.libc_def]
  let pairs := execveAuxvEntries e.inputs e.phdrAddr 56 e.phnum e.entryAddr
  have hpPos : 0 < pairs.length := by dsimp only [pairs, execveAuxvEntries]; rw [ElfInitCore.length_execveAuxvEntriesFor]; omega
  refine libc_rst64 (r := { offset := 0x3b, kind := .pc32, target := .sym "__libc" false, addend := 4 })
    (off := 0x38) (vaOff := 0x08) (pre := [0x4c#8, 0x89#8, 0x35#8]) (oldBs := List.replicate 8 0#8)
    (srcReg := .r14) (val := execveAuxvPtr e.sp e.inputs) hext hr14 decode_mov_rip64_r14
    (by rw [hlibcBase]; sep_perm) (hk := ?_)
  have hFirst : ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ⊢
      X86.ptsToU64 (execveAuxvPtr e.sp e.inputs) .discarded (pairs[0]'hpPos).1 := by
    rw [← ptsToU64G_eq_x86]
    simpa [Nat.mul_zero, BitVec.add_zero] using X86.Entails.trans (ExecveStackLayout.auxv_entry_ptsTo (sp := e.sp) (inputs := e.inputs) (phdrAddr := e.phdrAddr) (phent := 56) (phnum := e.phnum) (entryAddr := e.entryAddr) hpPos) (X86.sepConj_elim_left _ _)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.Entails.trans (by sep_perm : _ ⊢ ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hFirst)) (by sep_perm)))))) ?_
  refine step_atom_ld64 (off := 0x3f) (bs := [0x49#8, 0x8b#8, 0x06#8]) (dst := .rax) (base := .r14)
    (disp := 0#64) (va := execveAuxvPtr e.sp e.inputs) (val := (pairs[0]'hpPos).1) (q := .discarded)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide) (by rw [hr14, BitVec.add_zero]) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax (pairs[0]'hpPos).1
  have h42 := step_test64_self (cfg := e.cfg) (pc := e.base + BitVec.ofNat 64 0x42) (bs := [0x48#8, 0x85#8, 0xc0#8])
    (r := .rax) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h42
  refine step_atom_reg_af (off := 0x42) (bs := [0x48#8, 0x85#8, 0xc0#8]) rfl (by rw [init_libcAtom_len]; decide) rfl h42 fun rb2 hag2 => ?_
  have h0Ne := ElfInitCore.execveAuxvEntries_tag_ne_zero_for e.phdrAddr 56 e.phnum e.entryAddr e.hvalid.2.1.1 (pairs[0]'hpPos) (List.getElem_mem hpPos)
  have hzf2 : rb2.rflags.zf = false := by
    rw [(hag2.2.2.1.2.2.2.1 rfl).symm, rflags_zf_setRFlags]; simp [rb1, readReg64_writeReg64_self, computeLogicFlags, opSizeMask, bv64_and_mask64, h0Ne]
  refine libc_jcc (off := 0x45) (nextOff := 0x47) (bs := [0x74#8, 0x42#8]) (cc := .e) (disp := 0x42#64)
    hext (by simp [evalCond, hzf2, bv64_add_ofNat]) (hk := ?_)
  have h47 := step_add_reg64_imm (cfg := e.cfg) (pc := e.base + BitVec.ofNat 64 0x47) (imm := 0x10#64)
    (bs := [0x49#8, 0x83#8, 0xc6#8, 0x10#8]) (r := .r14) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h47
  refine step_atom_reg (off := 0x47) (nextOff := 0x4b) rfl (by rw [init_libcAtom_len]; decide) rfl h47 ?_
  refine abstr_regs fun rb3 hrb3 => ?_
  have h3eq : ∀ r, r ≠ .rax → r ≠ .r14 → rb3.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    rw [hrb3, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h2.symm, agreeExcept_af_regs hag2]
    simp [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm]
  have hs3 : LibcSaved e.rb0 rb3 :=
    ⟨(h3eq .rbp (by decide) (by decide)).trans hs.rbp, (h3eq .rsp (by decide) (by decide)).trans hs.rsp,
     (h3eq .r12 (by decide) (by decide)).trans hs.r12, (h3eq .r13 (by decide) (by decide)).trans hs.r13,
     (h3eq .r15 (by decide) (by decide)).trans hs.r15,
     by rw [hrb3, rflags_df_setRFlags, computeAdd_df, agreeExcept_af_df hag2, rflags_df_setRFlags, computeLogicFlags_df]; exact hs.df⟩
  let AuxFrame : X86.SepProp :=
    LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗ CodeAtomLoaded init_sspAtom e.pl ∗
    X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
    X86.ptsTo (e.pl.symAddr "__libc" + 0x30#64) .full (List.replicate 8 0#8) ∗
    X86.ptsToU64 (e.pl.symAddr "__hwcap") .full 0#64 ∗ X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full 0#64 ∗
    X86.ptsToU64 (e.pl.symAddr "__progname") .full 0#64 ∗ X86.ptsToU64 (e.pl.symAddr "__progname_full") .full 0#64
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
    (by dsimp only [AuxFrame]; sep_perm : _ ⊢
      (ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗ auxArray e.auxPtr (List.replicate 38 0#64) ∗ AuxFrame) ∗ _)
    (X86.sepConj_elim_left _ _)))) ?_
  have hscan := ElfInitCore.scanAuxvPairs_execveAuxvEntries_for (cfg := x86ElfCfg) e.phdrAddr 56 e.phnum e.entryAddr e.hvalid.2.1.1
  refine init_libc_auxv_loop (Frame := AuxFrame) hext e.hvalid e.rb0 (execveArgv0 e.inputs)
    (fun rbE auxE hauxLen hinv hrbxE hsE =>
      X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [AuxFrame]; sep_perm)))
        (init_libc_after_auxv e
          ⟨hauxLen, by rw [hinv 3 (by decide)]; exact hscan.2.1,
           by rw [hinv 4 (by decide)]; exact hscan.2.2.1,
           by rw [hinv 5 (by decide)]; exact hscan.2.2.2.1,
           by rw [hinv 11 (by decide), hinv 12 (by decide)]
              exact hscan.2.2.2.2.2.2.2.2.1.trans (hscan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hscan.2.2.2.2.2.2.2.2.2.1.symm),
           by rw [hinv 13 (by decide), hinv 14 (by decide)]
              exact hscan.2.2.2.2.2.2.2.2.2.2.1.trans (hscan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hscan.2.2.2.2.2.2.2.2.2.2.2.1.symm),
           by rw [hinv 23 (by decide)]; exact hscan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ hsE hrbxE))
    (pairs.length - 1) 0 (List.replicate 38 0#64) rb3 (by dsimp only [pairs] at hpPos ⊢; omega) (by simp)
    (fun t ht => by rw [List.getElem_replicate]; rfl)
    (by rw [hrb3, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide), agreeExcept_af_regs hag2 .rax]; simp [rb1, readReg64_setRFlags, readReg64_writeReg64_self]; rfl)
    (by rw [hrb3, readReg64_setRFlags, readReg64_writeReg64_self, agreeExcept_af_regs hag2 .r14]; simp [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr14])
    ((h3eq .rbx (by decide) (by decide)).trans hrbx) hs3

/-- `__init_libc` `0x22..0x2e`: `call memset(&aux, 0, 0x130)`, `mov [__environ], r14`, then `envp` loop. -/
private theorem init_libc_memset_envp (e : LibcEnv) {rb10 : X86Regs}
    (hs10 : LibcSaved e.rb0 rb10)
    (hrdi10 : rb10.readReg64 .rdi = e.auxPtr) (hrsi10 : rb10.readReg64 .rsi = 0#64)
    (hrdx10 : rb10.readReg64 .rdx = 0x130#64) (hrbx10 : rb10.readReg64 .rbx = execveArgv0 e.inputs)
    (hr14_10 : rb10.readReg64 .r14 = execveEnvpPtr e.sp e.inputs) :
    X86.Reaches e.cfg (e.base + BitVec.ofNat 64 0x22)
      (CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb10 ∗
        CodeAtomLoaded memsetAtom e.pl ∗ initTlsCodeBundle e.pl ∗ CodeAtomLoaded init_sspAtom e.pl ∗
        ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗
        X86.ptsToUninit e.auxPtr 304 ∗ X86.stackBytes e.auxPtr e.callCap ∗
        LibcSavedStack e.rb0 e.retAddr ∗ X86.ptsTo e.phdrAddr .discarded e.phdrBytes ∗
        MuslX86CrtGlobalsInit e.pl ∗ X86.fsBaseOwn e.oldFs) e.post := by
  have hext : ∀ pc, e.cfg.prog.externAt? pc = none := fun _ => rfl
  have hmemBase : e.pl.codeTargetBase (.sym "memset" false) = e.pl.symAddr "memset" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.memset_def]
  have henvBase : e.pl.codeTargetBase (.sym "__environ" false) = e.pl.symAddr "__environ" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, e.hpl.environ_def]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded init_libcAtom e.pl ∗ CodeAtomLoaded memsetAtom e.pl ∗ _) ?_
  refine step_reloc_call (r := { offset := 0x23, kind := .plt32, target := .sym "memset" false, addend := -4 })
    (off := 0x22) (calleeCtx := CodeAtomLoaded memsetAtom e.pl) (fnSpec := memsetUninitFnSpec e.auxPtr 0#8 304)
    (cap := e.callCap) (rb := rb10)
    hext (by decide) rfl rfl init_libcAtom_notls rfl rfl rfl (by rw [init_libcAtom_len]; decide) rfl
    (by rw [hs10.rsp]; exact e.halignAux) (by rw [hs10.rsp]; exact e.haux8) hs10.df
    (by dsimp only [memsetUninitFnSpec, LibcEnv.callCap]; have := e.hcap; omega)
    (by rw [hmemBase, e.hpl.memset_addr]; exact memset_uninit_fnSpecAt e.auxPtr 0#8 304)
    (by
      dsimp only [memsetUninitFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, tlsRes, x86V4Arch, x86V4ArchWith]
      rw [hrdi10, hrsi10, hrdx10, hs10.rsp, X86.emp_sepConj, X86.emp_sepConj]
      have hP : e.auxPtr = e.auxPtr ∧ (0#64 : BitVec 64).truncate 8 = 0#8 ∧ (0x130#64 : BitVec 64).toNat = 304 ∧ e.auxPtr.toNat + 304 ≤ 2 ^ 64 :=
        ⟨rfl, rfl, rfl, e.haux304⟩
      exact X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP)) (by sep_perm)))
    fun rb11 hrsp11 hpres11 => ?_
  dsimp only [memsetUninitFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]; rw [hs10.rsp] at hrsp11
  rw [auxArray_replicate_zero]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded init_libcAtom e.pl ∗ X86.regsOwn rb11 ∗ _) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
    (by sep_perm : _ ⊢ (initTlsCodeBundle e.pl ∗ X86.ptsTo e.phdrAddr .discarded e.phdrBytes ∗
      MuslX86CrtGlobalsInit e.pl ∗ X86.fsBaseOwn e.oldFs) ∗ _)
    (X86.sepConj_mono_left _ (muslCrtGlobals_split e.pl e.hpl e.phdrAddr e.oldFs e.phdrBytes))))) ?_
  have hg := hpres11.sysv_gprs (id := ccSysv6) rfl
  have hr14_11 : rb11.readReg64 .r14 = execveEnvpPtr e.sp e.inputs := hg.2.2.2.2.1.trans (by simp [readReg64_writeReg64_of_ne, hr14_10])
  refine libc_rst64 (r := { offset := 0x2a, kind := .pc32, target := .sym "__environ" false, addend := -4 })
    (off := 0x27) (vaOff := 0) (pre := [0x4c#8, 0x89#8, 0x35#8]) (oldBs := AsmCore.leBytes64 0#64)
    (srcReg := .r14) (val := execveEnvpPtr e.sp e.inputs) hext hr14_11 decode_mov_rip64_r14
    (by rw [henvBase, BitVec.add_zero]; sep_perm) (holdLen := AtomSep.Pure.leBytes64_length 0#64) (hk := ?_)
  let EnvpFrame : X86.SepProp :=
    LibcTlsGlobals e.pl e.phdrAddr e.phdrBytes e.oldFs ∗ CodeAtomLoaded init_sspAtom e.pl ∗
    auxArray e.auxPtr (List.replicate 38 0#64) ∗ X86.stackBytes e.auxPtr e.callCap ∗ LibcSavedStack e.rb0 e.retAddr ∗
    X86.ptsTo (e.pl.symAddr "__libc" + 0x08#64) .full (List.replicate 8 0#8) ∗
    X86.ptsTo (e.pl.symAddr "__libc" + 0x30#64) .full (List.replicate 8 0#8) ∗
    X86.ptsToU64 (e.pl.symAddr "__hwcap") .full 0#64 ∗ X86.ptsToU64 (e.pl.symAddr "__sysinfo") .full 0#64 ∗
    X86.ptsToU64 (e.pl.symAddr "__progname") .full 0#64 ∗ X86.ptsToU64 (e.pl.symAddr "__progname_full") .full 0#64
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
    (by dsimp only [EnvpFrame]; rw [hs10.rsp]; sep_perm : _ ⊢ (ExecveStackLayout e.sp e.inputs e.phdrAddr 56 e.phnum e.entryAddr ∗ EnvpFrame) ∗ _)
    (X86.sepConj_elim_left _ _)))) ?_
  have hs11 : LibcSaved e.rb0 rb11 :=
    ⟨hg.2.1.trans (by simp [readReg64_writeReg64_of_ne, hs10.rbp]), hrsp11,
     hg.2.2.1.trans (by simp [readReg64_writeReg64_of_ne, hs10.r12]),
     hg.2.2.2.1.trans (by simp [readReg64_writeReg64_of_ne, hs10.r13]),
     hg.2.2.2.2.2.trans (by simp [readReg64_writeReg64_of_ne, hs10.r15]), hpres11.df_eq.trans hs10.df⟩
  exact init_libc_envp_loop (Frame := EnvpFrame) hext e.hvalid e.rb0 (execveArgv0 e.inputs)
    (fun rbE hr14E hrbxE hsE => X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [EnvpFrame]; sep_perm)))
      (init_libc_auxv_start e hr14E hrbxE hsE))
    e.inputs.envp.length 0 rb11 (by omega) (by simpa [Nat.mul_zero, BitVec.add_zero] using hr14_11)
    (hg.1.trans (by simp [readReg64_writeReg64_of_ne, hrbx10])) hs11

/-- Setup of `memset(&aux, 0, 0x130)` arguments (`0xe..0x22`), generic over `Frame`. -/
private theorem init_libc_setup_memset {cfg : RunCfg} {pl : LinkPlacement}
    {envpV argv0V : BitVec 64} {rb0 rb5 : X86Regs} {Frame : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hrdi5 : rb5.readReg64 .rdi = envpV) (hrsi5 : rb5.readReg64 .rsi = argv0V) (hs5 : LibcSaved rb0 rb5)
    (hk : ∀ rb10 : X86Regs, LibcSaved rb0 rb10 →
      rb10.readReg64 .rdi = rb0.readReg64 .rsp - 8#64 - 0x160#64 → rb10.readReg64 .rsi = 0#64 →
      rb10.readReg64 .rdx = 0x130#64 → rb10.readReg64 .rbx = argv0V → rb10.readReg64 .r14 = envpV →
      X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0x22)
        (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb10 ∗ Frame) post) :
    X86.Reaches cfg (pl.atomAddr init_libcAtom.id + BitVec.ofNat 64 0xe)
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb5 ∗ Frame) post := by
  let base := pl.atomAddr init_libcAtom.id
  have h0e := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0xe) (bs := [0x48#8, 0x89#8, 0xf3#8])
    (dst := .rbx) (src := .rsi) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h0e
  refine step_atom_reg (off := 0xe) (nextOff := 0x11) rfl (by rw [init_libcAtom_len]; decide) rfl h0e ?_
  let rb6 := rb5.writeReg64 .rbx (rb5.readReg64 .rsi)
  have h11 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x11) (bs := [0x49#8, 0x89#8, 0xfe#8])
    (dst := .r14) (src := .rdi) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h11
  refine step_atom_reg (off := 0x11) (nextOff := 0x14) rfl (by rw [init_libcAtom_len]; decide) rfl h11 ?_
  let rb7 := rb6.writeReg64 .r14 (rb6.readReg64 .rdi)
  have h14 := step_lea_baseDisp (cfg := cfg) (pc := base + BitVec.ofNat 64 0x14) (disp := 0xfffffffffffffea0#64)
    (bs := [0x48#8, 0x8d#8, 0xbd#8, 0xa0#8, 0xfe#8, 0xff#8, 0xff#8]) (dst := .rdi) (base := .rbp) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h14
  refine step_atom_reg (off := 0x14) (nextOff := 0x1b) rfl (by rw [init_libcAtom_len]; decide) rfl h14 ?_
  refine abstr_regs fun rb8 hrb8 => ?_
  have h1b := step_mov_reg32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x1b) (imm := 0x130#64)
    (bs := [0xba#8, 0x30#8, 0x01#8, 0x00#8, 0x00#8]) (dst := .rdx) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h1b
  refine step_atom_reg (off := 0x1b) (nextOff := 0x20) rfl (by rw [init_libcAtom_len]; decide) rfl h1b ?_
  let rb9 := rb8.writeReg64 .rdx (((0x130#64 : BitVec 64).truncate 32).zeroExtend 64)
  have h20 := step_xor_reg32_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x20) (bs := [0x31#8, 0xf6#8])
    (r := .rsi) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h20
  refine step_atom_reg_af (off := 0x20) (bs := [0x31#8, 0xf6#8]) rfl (by rw [init_libcAtom_len]; decide) rfl h20 fun rb10 hag10 => ?_
  have h10eq : ∀ r, r ≠ .rsi → r ≠ .rdx → r ≠ .rdi → r ≠ .r14 → r ≠ .rbx → rb10.readReg64 r = rb5.readReg64 r :=
    fun r h1 h2 h3 h4 h5 => by
      rw [agreeExcept_af_regs hag10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm]
      dsimp only [rb9]; rw [readReg64_writeReg64_of_ne _ _ h2.symm, hrb8, readReg64_writeReg64_of_ne _ _ h3.symm]
      dsimp only [rb7, rb6]; rw [readReg64_writeReg64_of_ne _ _ h4.symm, readReg64_writeReg64_of_ne _ _ h5.symm]
  have hs10 : LibcSaved rb0 rb10 :=
    ⟨(h10eq .rbp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5.rbp,
     (h10eq .rsp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5.rsp,
     (h10eq .r12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5.r12,
     (h10eq .r13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5.r13,
     (h10eq .r15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5.r15,
     by rw [agreeExcept_af_df hag10, rflags_df_setRFlags, computeLogicFlags_df]; dsimp only [rb9]
        rw [rflags_df_writeReg64, hrb8]; dsimp only [rb7, rb6]
        rw [rflags_df_writeReg64, rflags_df_writeReg64, rflags_df_writeReg64]; exact hs5.df⟩
  refine hk rb10 hs10
    (by rw [agreeExcept_af_regs hag10 .rdi, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide)]; dsimp only [rb9]; rw [readReg64_writeReg64_of_ne _ _ (by decide), hrb8, readReg64_writeReg64_self]; simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs5.rbp]; rw [BitVec.sub_eq_add_neg (rb0.readReg64 .rsp - 8#64), show (-0x160#64 : BitVec 64) = 0xfffffffffffffea0#64 from rfl])
    (by rw [agreeExcept_af_regs hag10 .rsi, readReg64_setRFlags, readReg64_writeReg64_self])
    (by rw [agreeExcept_af_regs hag10 .rdx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide)]; dsimp only [rb9]; rw [readReg64_writeReg64_self]; rfl)
    (by rw [agreeExcept_af_regs hag10 .rbx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide)]; dsimp only [rb9]; rw [readReg64_writeReg64_of_ne _ _ (by decide), hrb8, readReg64_writeReg64_of_ne _ _ (by decide)]; simp only [rb7, rb6, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true, hrsi5])
    (by rw [agreeExcept_af_regs hag10 .r14, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide)]; dsimp only [rb9]; rw [readReg64_writeReg64_of_ne _ _ (by decide), hrb8, readReg64_writeReg64_of_ne _ _ (by decide)]; simp only [rb7, rb6, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true, hrdi5])

/-- `__init_libc(envp, argv0)` satisfies `initLibcFnSpec` on static x86-64 binaries without `PT_TLS`. -/
public theorem init_libc_fnSpecAt
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (hpl : MuslX86TlsPlacement pl)
    (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldFs : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc")
      (initLibcCodeBundle pl) (initLibcFnSpec pl sp inputs phdrAddr phnum entryAddr phdrBytes oldFs) := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  rw [hpl.init_libc_addr]
  intro rb0 retAddr cap halign hdf0 hcap
  dsimp only [initLibcFnSpec] at hcap
  dsimp only [initLibcFnSpec, initLibcCodeBundle, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [X86.emp_sepConj, X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded init_libcAtom pl ∗
    ⌜rb0.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rb0.readReg64 .rsi = execveArgv0 inputs ∧
     phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
     (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗ _) ?_
  refine pure_right_elim fun ⟨hrdi0, hrsi0, hphnum, hphlen, hphBnd, hnoTls⟩ => ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.Entails.trans
    (by sep_perm : _ ⊢ ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ ExecveStackLayout.valid_and_sp)) (by sep_perm))))) ?_
  refine pure_right_elim fun ⟨hvalid, _, _⟩ => ?_
  refine stackBytes_bounds_ctx (sp := rb0.readReg64 .rsp) (cap := cap) (by sep_perm) fun hcapRsp hcap264 => ?_
  let e : LibcEnv := ⟨onExit, oom, onFault, pl, hpl, sp, inputs, phdrAddr, phnum, entryAddr, phdrBytes, oldFs,
    rb0, retAddr, cap, halign, hdf0, hcap, hcapRsp, hcap264, hvalid, hphnum, hphlen, by omega, hnoTls⟩
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp) (by omega : 8 ≤ cap) hcap264 (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := e.sp1) (by omega : 8 ≤ cap - 8) (by omega) (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := e.sp2) (by omega : 8 ≤ cap - 8 - 8) (by omega) (by sep_perm) ?_
  have hauxEq : e.auxPtr = e.sp3 - 32#64 - 304#64 := by
    dsimp only [LibcEnv.auxPtr, LibcEnv.sp3, LibcEnv.sp2, LibcEnv.sp1]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsplit336 : X86.stackBytes e.sp3 (cap - 8 - 8 - 8) =
      (X86.stackBytes e.auxPtr e.callCap ∗ X86.ptsToUninit e.auxPtr 304 ∗ X86.ptsToUninit (e.sp3 - 32#64) 32) := by
    rw [X86.stackBytes_split_eq (rsp := e.sp3) (cap := cap - 8 - 8 - 8) (frame := 32) (by omega) (by omega),
        X86.stackBytes_split_eq (rsp := e.sp3 - 32#64) (cap := cap - 8 - 8 - 8 - 32) (frame := 304) (by omega) (by omega), ← hauxEq]
    exact X86.Entails.antisymm (by sep_perm) (by sep_perm)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.Entails.trans
    (by sep_perm : _ ⊢ X86.stackBytes e.sp3 (cap - 8 - 8 - 8) ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq hsplit336)) (by sep_perm)))) ?_
  rw [show pl.atomAddr init_libcAtomId = e.base + BitVec.ofNat 64 0 from (BitVec.add_zero e.base).symm]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢ X86.regsOwn rb0 ∗ _)) ?_
  -- 0x00..0x0e: push rbp; mov rbp, rsp; push r14; push rbx; sub rsp, 0x150
  refine step_atom_push (off := 0) (bs := [0x55#8]) (src := .rbp) (spNew := e.sp1) (v := rb0.readReg64 .rbp)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide) rfl rfl (by sep_perm) ?_
  let rb1 := rb0.writeReg64 .rsp e.sp1
  have h01 := step_mov_reg64_reg64 (cfg := cfg) (pc := e.base + BitVec.ofNat 64 1) (bs := [0x48#8, 0x89#8, 0xe5#8])
    (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h01
  refine step_atom_reg (off := 1) (nextOff := 4) rfl (by rw [init_libcAtom_len]; decide) rfl h01 ?_
  let rb2 := rb1.writeReg64 .rbp e.sp1
  refine step_atom_push (off := 4) (bs := [0x41#8, 0x56#8]) (src := .r14) (spNew := e.sp2) (v := rb0.readReg64 .r14)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [rb1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
    (by simp [rb1, readReg64_writeReg64_of_ne]) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp e.sp2
  refine step_atom_push (off := 6) (bs := [0x53#8]) (src := .rbx) (spNew := e.sp3) (v := rb0.readReg64 .rbx)
    hext rfl (by rw [init_libcAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [readReg64_writeReg64_self]) (by simp [rb1, readReg64_writeReg64_of_ne]) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp e.sp3
  have h07 := step_sub_reg64_imm (cfg := cfg) (pc := e.base + BitVec.ofNat 64 7) (imm := 0x150#64)
    (bs := [0x48#8, 0x81#8, 0xec#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h07
  refine step_atom_reg (off := 7) (nextOff := 0xe) rfl (by rw [init_libcAtom_len]; decide) rfl h07 ?_
  refine abstr_regs fun rb5 hrb5 => ?_
  have h5eq : ∀ r, r ≠ .rsp → r ≠ .rbp → rb5.readReg64 r = rb0.readReg64 r := fun r h1 h2 => by
    rw [hrb5, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm]
    dsimp only [rb4, rb3, rb2, rb1]; rw [readReg64_writeReg64_of_ne _ _ h1.symm, readReg64_writeReg64_of_ne _ _ h1.symm,
      readReg64_writeReg64_of_ne _ _ h2.symm, readReg64_writeReg64_of_ne _ _ h1.symm]
  have hs5 : LibcSaved rb0 rb5 :=
    ⟨by rw [hrb5, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide)]; simp [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; rfl,
     by rw [hrb5, readReg64_setRFlags, readReg64_writeReg64_self]; simp only [rb4, readReg64_writeReg64_self]; dsimp only [LibcEnv.sp3, LibcEnv.sp2, LibcEnv.sp1]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
     h5eq .r12 (by decide) (by decide), h5eq .r13 (by decide) (by decide), h5eq .r15 (by decide) (by decide),
     by rw [hrb5, rflags_df_setRFlags, computeSub_df]; dsimp only [rb4, rb3, rb2, rb1]
        rw [rflags_df_writeReg64, rflags_df_writeReg64, rflags_df_writeReg64, rflags_df_writeReg64]; exact hdf0⟩
  refine init_libc_setup_memset hext ((h5eq .rdi (by decide) (by decide)).trans hrdi0) ((h5eq .rsi (by decide) (by decide)).trans hrsi0) hs5
    fun rb10 hs10 hrdi10 hrsi10 hrdx10 hrbx10 hr14_10 => ?_
  exact X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [LibcSavedStack, e]; sep_perm : _ ⊢
      (CodeAtomLoaded init_libcAtom pl ∗ X86.regsOwn rb10 ∗
        CodeAtomLoaded memsetAtom pl ∗ initTlsCodeBundle pl ∗ CodeAtomLoaded init_sspAtom pl ∗
        ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
        X86.ptsToUninit e.auxPtr 304 ∗ X86.stackBytes e.auxPtr e.callCap ∗
        LibcSavedStack rb0 retAddr ∗ X86.ptsTo phdrAddr .discarded phdrBytes ∗
        MuslX86CrtGlobalsInit pl ∗ X86.fsBaseOwn oldFs) ∗ _)
    (X86.sepConj_elim_left _ _)) (init_libc_memset_envp e hs10 hrdi10 hrsi10 hrdx10 hrbx10 hr14_10)

end VerifiedLibraries.MuslX86
