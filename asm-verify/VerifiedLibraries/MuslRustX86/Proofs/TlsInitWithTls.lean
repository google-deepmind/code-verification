/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.TlsCopyWithTls
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.TlsHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl `__init_tls` with Static `PT_TLS`
(`VerifiedLibraries.MuslRustX86.Proofs.TlsInitWithTls`)

Proves `init_tls_with_tls_fnSpecAt` (`__init_tls` on static ELF binaries carrying a single
`PT_TLS` program header with `p_align = 8`, 8-byte-aligned `p_vaddr` and `p_memsz ≤ 0x70`, and no
`PT_DYNAMIC`), copying `.tdata` and zero-initializing `.tbss` inside `builtin_tls` at
`staticTpWithTls pl memsz - memsz` and installing `FS_BASE` + `ErrnoOwn (staticTpWithTls pl memsz)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open VerifiedLibraries.MuslRustX86.TlsHelpers
open scoped X86.SepNotation

/-! ## 1. Static `PT_TLS` Program-Header Predicate & Decidable Checker -/

/-- Well-formedness of the program header table `phdrBytes` for a static non-PIE ELF binary
    carrying a single `PT_TLS` segment at index `tlsIdx` with `p_align = 8`, 8-byte-aligned
    `p_vaddr = tdataVaddr`, `filesz ≤ memsz ≤ 0x70` (`memsz % 8 = 0`), and no `PT_DYNAMIC`. -/
@[expose] def HasPtTls (phdrBytes : List (BitVec 8)) (phnum : Nat) (phdrAddr : BitVec 64)
    (tlsIdx : Nat) (tdataVaddr : BitVec 64) (filesz memsz : Nat) : Prop :=
  phnum < 2 ^ 64 ∧
  phdrBytes.length = 56 * phnum ∧
  phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
  tlsIdx < phnum ∧
  phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) ≠ 0#64 ∧
  (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32) ∧
  (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) = 6#32 →
    (phdrBytes.drop (56 * i + 0x10)).take 8 = AsmCore.leBytes64 phdrAddr) ∧
  X86.Obj.word32OfBytesLE phdrBytes (56 * tlsIdx) = 7#32 ∧
  (∀ i < phnum, i ≠ tlsIdx → X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32) ∧
  (phdrBytes.drop (56 * tlsIdx + 0x10)).take 8 = AsmCore.leBytes64 tdataVaddr ∧
  (phdrBytes.drop (56 * tlsIdx + 0x20)).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 filesz) ∧
  (phdrBytes.drop (56 * tlsIdx + 0x28)).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 memsz) ∧
  (phdrBytes.drop (56 * tlsIdx + 0x30)).take 8 = AsmCore.leBytes64 8#64 ∧
  tdataVaddr.toNat % 8 = 0 ∧
  filesz ≤ memsz ∧ memsz % 8 = 0 ∧ memsz ≤ 0x70

/-- Decidable Boolean checker certifying `HasPtTls` on concrete static ELF program headers. -/
@[expose] def checkPtTlsPhdr (phdrBytes : List (BitVec 8)) (phnum : Nat) (phdrAddr : BitVec 64)
    (tlsIdx : Nat) (tdataVaddr : BitVec 64) (filesz memsz : Nat) : Bool :=
  decide (phnum < 2 ^ 64) &&
  decide (phdrBytes.length = 56 * phnum) &&
  decide (phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64) &&
  decide (tlsIdx < phnum) &&
  decide (phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) ≠ 0#64) &&
  (List.range phnum).all (fun i =>
    let ty := X86.Obj.word32OfBytesLE phdrBytes (56 * i)
    decide (ty ≠ 2#32) &&
    (if ty == 6#32 then decide ((phdrBytes.drop (56 * i + 0x10)).take 8 = AsmCore.leBytes64 phdrAddr)
     else true) &&
    (if i == tlsIdx then decide (ty = 7#32) else decide (ty ≠ 7#32))) &&
  decide ((phdrBytes.drop (56 * tlsIdx + 0x10)).take 8 = AsmCore.leBytes64 tdataVaddr) &&
  decide ((phdrBytes.drop (56 * tlsIdx + 0x20)).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 filesz)) &&
  decide ((phdrBytes.drop (56 * tlsIdx + 0x28)).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 memsz)) &&
  decide ((phdrBytes.drop (56 * tlsIdx + 0x30)).take 8 = AsmCore.leBytes64 8#64) &&
  decide (tdataVaddr.toNat % 8 = 0 ∧ filesz ≤ memsz ∧ memsz % 8 = 0 ∧ memsz ≤ 0x70)

/-- Lift `checkPtTlsPhdr ... = true` into `HasPtTls`. -/
theorem hasPtTls_of_check {phdrBytes : List (BitVec 8)} {phnum : Nat} {phdrAddr : BitVec 64}
    {tlsIdx : Nat} {tdataVaddr : BitVec 64} {filesz memsz : Nat}
    (h : checkPtTlsPhdr phdrBytes phnum phdrAddr tlsIdx tdataVaddr filesz memsz = true) :
    HasPtTls phdrBytes phnum phdrAddr tlsIdx tdataVaddr filesz memsz := by
  unfold checkPtTlsPhdr at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hall⟩, h10⟩, h20⟩, h28⟩, h30⟩, halign, hfl, hm8, hm70⟩
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, h10, h20, h28, h30, halign, hfl, hm8, hm70⟩
  · intro i hi; exact (hall i hi).1.1
  · intro i hi h6
    have hp := (hall i hi).1.2
    simp only [h6, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hp
    exact hp
  · have ht := (hall tlsIdx h4).2
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at ht
    exact ht
  · intro i hi hne
    have ht := (hall i hi).2
    have hbeq : (i == tlsIdx) = false := beq_eq_false_iff_ne.mpr hne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at ht
    exact ht

/-! ## 2. Code Bundle, Specification, & Spatial Split Helpers -/

/-- Persistent code bundle required by `__init_tls` on static binaries carrying `PT_TLS`
    (`initTlsCodeBundle pl` plus `memcpyAtom` for copying `.tdata`). -/
@[expose] def initTlsWithTlsCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  initTlsCodeBundle pl ∗ CodeAtomLoaded memcpyAtom pl

instance sepPersistent_initTlsWithTlsCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (initTlsWithTlsCodeBundle pl) := by
  unfold initTlsWithTlsCodeBundle; infer_instance

/-- Contract for `__init_tls(aux)` on static binaries carrying a single `PT_TLS` segment.
    Preserves `aux[3..5]` and installs `fsBaseOwn tp`, `ErrnoOwn tp`, and the initialized
    static TLS block `[tp - memsz, tp)` (`tdataBytes ++ 0^(memsz - filesz)`). -/
@[expose] def initTlsWithTlsFnSpec (pl : LinkPlacement) (auxBase phdrAddr : BitVec 64)
    (phnum : Nat) (phdrBytes : List (BitVec 8)) (tlsIdx : Nat) (tdataVaddr : BitVec 64)
    (tdataBytes : List (BitVec 8)) (memsz : Nat) (oldFs sysinfoVal : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 auxPtr :: _ =>
          ⌜auxPtr = auxBase ∧
           HasPtTls phdrBytes phnum phdrAddr tlsIdx tdataVaddr tdataBytes.length memsz ∧
           tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64⌝ ∗
          X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗
          X86.ptsTo tdataVaddr .discarded tdataBytes ∗
          RWDataAtomInit default_stacksizeAtom pl ∗
          BssDataAtomInit main_tlsAtom pl ∗
          BssDataAtomInit builtin_tlsAtom pl ∗
          X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
          X86.ptsTo (pl.symAddr "__libc" + 0x10#64) .full (List.replicate 0x20 0#8) ∗
          X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
          X86.fsBaseOwn oldFs
        | _ => ⌜False⌝
      post := fun _ _ =>
        let tp := staticTpWithTls pl memsz
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.fsBaseOwn tp ∗
        ErrnoOwn tp ∗
        X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
          (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8) }

private theorem builtin_tls_split_wt (base : BitVec 64) {filesz memsz : Nat}
    (hfl : filesz ≤ memsz) (hm70 : memsz ≤ 0x70) :
    let tp := base + BitVec.ofNat 64 (0x18 + memsz)
    X86.ptsTo base .full (List.replicate 336 0#8) ⊢
      (X86.ptsToU64 base .full 0#64 ∗
       X86.ptsToU64 (base + 8#64) .full 0#64 ∗
       X86.ptsTo (base + 0x18#64) .full (List.replicate filesz 0#8) ∗
       X86.ptsTo (base + 0x18#64 + BitVec.ofNat 64 filesz) .full (List.replicate (memsz - filesz) 0#8) ∗
       X86.ptsToU64 tp .full 0#64 ∗
       X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
       X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8)) := by
  intro tp
  have h1 := ptsTo_zero_split base (k := 8) (n := 336) (by decide) (by decide)
  have h2 := ptsTo_zero_split (base + 8#64) (k := 8) (n := 328) (by decide) (by decide)
  have h3 := ptsTo_zero_split (base + 0x10#64) (k := 8) (n := 320) (by decide) (by decide)
  have h4 := ptsTo_zero_split (base + 0x18#64) (k := filesz) (n := 312) (by omega) (by decide)
  have h5 := ptsTo_zero_split (base + 0x18#64 + BitVec.ofNat 64 filesz)
    (k := memsz - filesz) (n := 312 - filesz) (by omega) (by omega)
  have h6 := ptsTo_zero_split tp (k := 8) (n := 312 - memsz) (by omega) (by omega)
  have h7 := ptsTo_zero_split (tp + 8#64) (k := 8) (n := 312 - memsz - 8) (by omega) (by omega)
  have h8 := ptsTo_zero_split (tp + 0x10#64) (k := 0xb8) (n := 312 - memsz - 16) (by omega) (by omega)
  have ha2 : base + 8#64 + 8#64 = base + 0x10#64 := bv64_add_ofNat base 8 8
  have ha3 : base + 0x10#64 + 8#64 = base + 0x18#64 := bv64_add_ofNat base 0x10 8
  have ha5 : base + 0x18#64 + BitVec.ofNat 64 filesz + BitVec.ofNat 64 (memsz - filesz) = tp := by
    dsimp only [tp]; rw [bv64_add_ofNat, bv64_add_ofNat]; congr 2; omega
  have ha7 : tp + 8#64 + 8#64 = tp + 0x10#64 := bv64_add_ofNat tp 8 8
  have hn5 : 312 - filesz - (memsz - filesz) = 312 - memsz := by omega
  have hn7 : 312 - memsz - 8 - 8 = 312 - memsz - 16 := by omega
  rw [h1, h2, ha2, h3, ha3, h4, h5, ha5, hn5, h6, h7, ha7, hn7, h8]
  rw [ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 base .full 0#64 ∗ X86.ptsToU64 (base + 8#64) .full 0#64 ∗
            X86.ptsTo (base + 0x18#64) .full (List.replicate filesz 0#8) ∗
            X86.ptsTo (base + 0x18#64 + BitVec.ofNat 64 filesz) .full (List.replicate (memsz - filesz) 0#8) ∗
            X86.ptsToU64 tp .full 0#64 ∗ X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
            X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8)) ∗ _))
    (X86.sepConj_elim_left _ _)

private theorem main_tls_split_all (base : BitVec 64) :
    X86.ptsTo base .full (List.replicate 48 0#8) ⊢
      (X86.ptsToU64 base .full 0#64 ∗
       X86.ptsToU64 (base + 8#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x10#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x20#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x28#64) .full 0#64) := by
  have h1 := ptsTo_zero_split base (k := 8) (n := 48) (by decide) (by decide)
  have h2 := ptsTo_zero_split (base + 8#64) (k := 8) (n := 40) (by decide) (by decide)
  have h3 := ptsTo_zero_split (base + 0x10#64) (k := 8) (n := 32) (by decide) (by decide)
  have h4 := ptsTo_zero_split (base + 0x18#64) (k := 8) (n := 24) (by decide) (by decide)
  have h5 := ptsTo_zero_split (base + 0x20#64) (k := 8) (n := 16) (by decide) (by decide)
  have ha2 : base + 8#64 + 8#64 = base + 0x10#64 := bv64_add_ofNat base 8 8
  have ha3 : base + 0x10#64 + 8#64 = base + 0x18#64 := bv64_add_ofNat base 0x10 8
  have ha4 : base + 0x18#64 + 8#64 = base + 0x20#64 := bv64_add_ofNat base 0x18 8
  have ha5 : base + 0x20#64 + 8#64 = base + 0x28#64 := bv64_add_ofNat base 0x20 8
  rw [h1, h2, ha2, h3, ha3, h4, ha4, h5, ha5]
  rw [ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64,
      ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64]
  sep_perm

private theorem libc_tls_fields_split_wt (base : BitVec 64) :
    X86.ptsTo (base + 0x10#64) .full (List.replicate 0x20 0#8) ⊢
      (X86.ptsToU64 (base + 0x10#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x20#64) .full 0#64 ∗
       X86.ptsToU64 (base + 0x28#64) .full 0#64) := by
  have h1 := ptsTo_zero_split (base + 0x10#64) (k := 8) (n := 0x20) (by decide) (by decide)
  have h2 := ptsTo_zero_split (base + 0x18#64) (k := 8) (n := 0x18) (by decide) (by decide)
  have h3 := ptsTo_zero_split (base + 0x20#64) (k := 8) (n := 0x10) (by decide) (by decide)
  have ha1 : base + 0x10#64 + 8#64 = base + 0x18#64 := bv64_add_ofNat base 0x10 8
  have ha2 : base + 0x18#64 + 8#64 = base + 0x20#64 := bv64_add_ofNat base 0x18 8
  have ha3 : base + 0x20#64 + 8#64 = base + 0x28#64 := bv64_add_ofNat base 0x20 8
  rw [h1, ha1, h2, ha2, h3, ha3]
  rw [ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64, ptsTo_zero_eq_u64]
  sep_perm

/-! ## 3. Pure Bit-Vector & Decode Helpers -/

private theorem readReg64_setRFlags_itw (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

private theorem rflags_df_writeReg64_itw (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem rflags_df_setRFlags_itw (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags.df = rf.df := rfl

private theorem computeSub_df_itw (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl

private theorem computeAdd_df_itw (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (computeAdd sz a b cin df).2.df = df := rfl

private theorem decode_mov_rip_rcx (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x0d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .rcx), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_mov_rip_imm64_1 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x05#8, b0, b1, b2, b3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.imm 1#64), 11) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem bv64_neg_and7_eq_zero (x : BitVec 64) (h8 : x.toNat % 8 = 0) :
    (0#64 - x) &&& 7#64 = 0#64 := by
  have hneg8 : (0#64 - x).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  have hlt : i < 3 ∨ 3 ≤ i := by omega
  rcases hlt with h3 | h3
  · have hb : (0#64 - x).getLsbD i = false := by
      rw [BitVec.getLsbD]
      have hd : (0#64 - x).toNat = 8 * ((0#64 - x).toNat / 8) := by omega
      rw [hd]
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> (simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega)
    rw [hb, Bool.false_and]; simp
  · have h7 : (7#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by decide : (7#64 : BitVec 64).toNat < 2 ^ 3)
          (Nat.pow_le_pow_right (by decide) h3))
    rw [h7, Bool.and_false]; simp

private theorem bv64_memsz_add_e7_and_neg8 {memsz : Nat} (hm8 : memsz % 8 = 0) (_hm70 : memsz ≤ 0x70) :
    (BitVec.ofNat 64 memsz + 0xe7#64) &&& 0xfffffffffffffff8#64 = BitVec.ofNat 64 (0xe0 + memsz) := by
  have hsum : BitVec.ofNat 64 memsz + 0xe7#64 = BitVec.ofNat 64 (memsz + 0xe7) := by
    rw [BitVec.ofNat_add]
  rw [hsum]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  have hlt : i < 3 ∨ 3 ≤ i := by omega
  rcases hlt with h3 | h3
  · have hmask : (0xfffffffffffffff8#64 : BitVec 64).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    have hrhs : (BitVec.ofNat 64 (0xe0 + memsz)).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
      have hd : 0xe0 + memsz = 8 * (28 + memsz / 8) := by omega
      rw [hd]
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> (simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega)
    rw [hmask, hrhs, Bool.and_false]
  · have hmask : (0xfffffffffffffff8#64 : BitVec 64).getLsbD i = true := by
      rw [show (0xfffffffffffffff8#64 : BitVec 64) = ~~~7#64 from rfl]
      simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      have h7 : (7#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : (7#64 : BitVec 64).toNat < 2 ^ 3)
            (Nat.pow_le_pow_right (by decide) h3))
      rw [h7]; rfl
    rw [hmask, Bool.and_true]
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (memsz + 0xe7) / 2 ^ i = (0xe0 + memsz) / 2 ^ i := by
      have hp : 8 ∣ 2 ^ i := by
        have : 2 ^ i = 8 * 2 ^ (i - 3) := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
        exact ⟨2 ^ (i - 3), this⟩
      rcases hp with ⟨k, hk⟩
      rw [hk, show memsz + 0xe7 = 8 * (memsz / 8 + 28) + 7 by omega,
          show 0xe0 + memsz = 8 * (memsz / 8 + 28) by omega]
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h8 : (8 * (memsz / 8 + 28) + 7) / 8 = memsz / 8 + 28 := by omega
      have h8' : (8 * (memsz / 8 + 28)) / 8 = memsz / 8 + 28 := by omega
      rw [h8, h8']
    rw [hdiv]

private theorem ptsTo_u64_of_take8 {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {val : BitVec 64}
    (hoff : off + 8 ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64)
    (heq : (bs.drop off).take 8 = AsmCore.leBytes64 val) :
    X86.ptsTo base .discarded bs ⊢ X86.ptsToU64 (base + BitVec.ofNat 64 off) .discarded val := by
  have h := ptsTo_subslice_discarded (base := base) (bs := bs) (off := off) (len := 8) hoff h264
  rw [heq] at h; exact h

private theorem init_tlsAtom_len_wt : init_tlsAtom.bytes.length = 391 := by decide +kernel

private theorem init_tlsAtom_relocs_wt : init_tlsAtom.relocs = [
    { offset := 0x49, kind := X86.Obj.RelocKind.gotpcrel, target := .sym "_DYNAMIC" true, addend := (-4) },
    { offset := 0x6a, kind := X86.Obj.RelocKind.pc32, target := .sym "__default_stacksize" false, addend := (-4) },
    { offset := 0x80, kind := X86.Obj.RelocKind.pc32, target := .sym "__default_stacksize" false, addend := (-4) },
    { offset := 0x9a, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := (-4) },
    { offset := 0xa5, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 4 },
    { offset := 0xac, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 12 },
    { offset := 0xb7, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 32 },
    { offset := 0xc2, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 28 },
    { offset := 0xc9, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 12 },
    { offset := 0xe7, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 20 },
    { offset := 0xee, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 36 },
    { offset := 0xfb, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 24 },
    { offset := 0x114, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 28 },
    { offset := 0x11b, kind := X86.Obj.RelocKind.pc32, target := .atom builtin_tlsAtomId 0, addend := (-4) },
    { offset := 0x126, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 20 },
    { offset := 0x155, kind := X86.Obj.RelocKind.plt32, target := .sym "__copy_tls" false, addend := (-4) },
    { offset := 0x15d, kind := X86.Obj.RelocKind.plt32, target := .sym "__init_tp" false, addend := (-4) },
    { offset := 0x16d, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 20 },
    { offset := 0x174, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 4 },
    { offset := 0x17b, kind := X86.Obj.RelocKind.pc32, target := .atom main_tlsAtomId 0, addend := 28 }
  ] := rfl

/-! ## 4. Program-Header Scan Loop with Single `PT_TLS` (`0x35`..`0x86`) -/

private theorem phdr_loop_pt_tls {cfg : RunCfg} {base phdrAddr auxBase dssAddr tdataVaddr : BitVec 64}
    {slice phdrBytes : List (BitVec 8)} {phnum tlsIdx filesz memsz : Nat}
    {r9b0 r9b1 r9b2 r9b3 edb0 edb1 edb2 edb3 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hpt : HasPtTls phdrBytes phnum phdrAddr tlsIdx tdataVaddr filesz memsz)
    (hTgtDssR : (base + BitVec.ofNat 64 0x6e) + (X86.Obj.word32OfBytesLE [r9b0, r9b1, r9b2, r9b3] 0).signExtend 64 = dssAddr)
    (hTgtDssW : (base + BitVec.ofNat 64 0x84) + (X86.Obj.word32OfBytesLE [edb0, edb1, edb2, edb3] 0).signExtend 64 = dssAddr)
    (hc1c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1c#64) [0x4c#8, 0x89#8, 0xd6#8])
    (hc1f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1f#64) [0x48#8, 0x2b#8, 0x70#8, 0x10#8])
    (hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x23#64) [0xeb#8, 0x08#8])
    (hc25 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x25#64) [0x83#8, 0xfa#8, 0x07#8])
    (hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x28#64) [0x75#8, 0x31#8])
    (hc2a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2a#64) [0x49#8, 0x89#8, 0xc0#8])
    (hc2d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2d#64) [0x48#8, 0x83#8, 0xe9#8, 0x01#8])
    (hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x31#64) [0x48#8, 0x03#8, 0x47#8, 0x20#8])
    (hc35 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x35#64) [0x48#8, 0x85#8, 0xc9#8])
    (hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x38#64) [0x74#8, 0x4c#8])
    (hc3a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3a#64) [0x8b#8, 0x10#8])
    (hc3c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3c#64) [0x83#8, 0xfa#8, 0x06#8])
    (hc3f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3f#64) [0x74#8, 0xdb#8])
    (hc41 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x41#64) [0x83#8, 0xfa#8, 0x02#8])
    (hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x44#64) [0x75#8, 0xdf#8])
    (hc5b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x5b#64) [0x81#8, 0xfa#8, 0x51#8, 0xe5#8, 0x74#8, 0x64#8])
    (hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x61#64) [0x75#8, 0xca#8])
    (hc63 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x63#64) [0x48#8, 0x8b#8, 0x50#8, 0x28#8])
    (hc67 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x67#64) [0x44#8, 0x8b#8, 0x0d#8, r9b0, r9b1, r9b2, r9b3])
    (hc6e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x6e#64) [0x4c#8, 0x39#8, 0xca#8])
    (hc71 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x71#64) [0x76#8, 0xba#8])
    (hc73 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x73#64) [0x48#8, 0x81#8, 0xfa#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8])
    (hc7a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7a#64) [0x49#8, 0x0f#8, 0x47#8, 0xd3#8])
    (hc7e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7e#64) [0x89#8, 0x15#8, edb0, edb1, edb2, edb3])
    (hc84 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x84#64) [0xeb#8, 0xa7#8]) :
    ∀ (rem : Nat) (rb : X86Regs) (dss : BitVec 32),
      rem ≤ phnum →
      rb.readReg64 .rcx = BitVec.ofNat 64 rem →
      rb.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * (phnum - rem)) →
      rb.readReg64 .rdi = auxBase →
      rb.readReg64 .rsi = 0#64 →
      rb.readReg64 .r8 = (if tlsIdx < phnum - rem then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) →
      rb.readReg64 .r10 = phdrAddr →
      rb.readReg64 .r11 = 0x800000#64 →
      X86.Reaches cfg (base + 0x35#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗
          X86.ptsToU32 dssAddr .full dss)
        (fun pc' => ⌜pc' = base + 0x86#64⌝ ∗
          ∃ₛ rbOut : X86Regs, ∃ₛ dssOut : BitVec 32,
            ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
             rbOut.rflags.df = rb.rflags.df ∧
             rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
             rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
             rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
             rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
             rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
             rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
             rbOut.readReg64 .rsi = 0#64 ∧
             rbOut.readReg64 .r8 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx)⌝ ∗
            X86.regsOwn rbOut ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
            X86.ptsToU32 dssAddr .full dssOut) := by
  obtain ⟨_hphnum, hphLen, hph264, htlsLt, _, hnoDyn, hphdrSelf, htlsEq, htlsUniq, _, _, _, _, _, _, _, _⟩ := hpt
  intro rem
  induction rem with
  | zero =>
    intro rb dss _ hrcx _ _ hrsi hr8 _ _
    refine step_bind_exists_pure hc35 (step_test_reg64_self (cfg := cfg) (pc := base + 0x35#64)
      (bs := [0x48#8, 0x85#8, 0xc9#8]) (r := .rcx) (rb := rb)
      (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb1 hag1 => ?_
    have hr1 : ∀ r, rb1.readReg64 r = rb.readReg64 r := fun r => agreeExcept_af_regs hag1 r
    have h1df : rb1.rflags.df = rb.rflags.df := by
      have h := agreeExcept_af_df hag1; simp only [X86Regs.setRFlags, computeLogicFlags] at h; exact h
    have hje : evalCond .e rb1.rflags = true := by
      have hzf := agreeExcept_af_zf hag1; dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, hrcx]; decide
    have hs38 : X86.Reaches cfg (base + 0x38#64)
        (X86.codeAt (base + 0x38#64) [0x74#8, 0x4c#8] ∗ X86.regsOwn rb1)
        (fun pc' => ⌜pc' = base + 0x86#64⌝ ∗ X86.regsOwn rb1) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x38#64) (disp := 0x4c#64)
        (bs := [0x74#8, 0x4c#8]) (cc := .e) (rb := rb1) (hext _) (by decide) (by decide) rfl
      have hpc : base + 0x38#64 + 2#64 + 0x4c#64 = base + 0x86#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
      simpa [hje, hpc] using h
    rw [bv64_add_ofNat]
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame _ (step_with_code hc38 hs38))
    have hr8' : rb.readReg64 .r8 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) := by
      simp only [Nat.sub_zero, htlsLt, ↓reduceIte] at hr8; exact hr8
    have hinv : rb1.readReg64 .rsp = rb.readReg64 .rsp ∧ rb1.rflags.df = rb.rflags.df ∧
        rb1.readReg64 .rbx = rb.readReg64 .rbx ∧ rb1.readReg64 .rbp = rb.readReg64 .rbp ∧
        rb1.readReg64 .r12 = rb.readReg64 .r12 ∧ rb1.readReg64 .r13 = rb.readReg64 .r13 ∧
        rb1.readReg64 .r14 = rb.readReg64 .r14 ∧ rb1.readReg64 .r15 = rb.readReg64 .r15 ∧
        rb1.readReg64 .rsi = 0#64 ∧ rb1.readReg64 .r8 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) :=
      ⟨hr1 .rsp, h1df, hr1 .rbx, hr1 .rbp, hr1 .r12, hr1 .r13, hr1 .r14, hr1 .r15,
       (hr1 .rsi).trans hrsi, (hr1 .r8).trans hr8'⟩
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((⌜pc' = base + 0x86#64⌝ ∗
          (X86.regsOwn rb1 ∗ X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗ X86.ptsToU32 dssAddr .full dss)) ∗ _))
      (X86.Entails.trans (X86.sepConj_elim_left _ _)
        (X86.sepConj_mono_right _
          (X86.Entails.trans (X86.pure_sepConj_intro_left hinv X86.Entails.rfl)
            (X86.Entails.trans
              (X86.sepExists_intro (fun dssOut => ⌜_⌝ ∗ X86.regsOwn rb1 ∗
                X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗ X86.ptsToU32 dssAddr .full dssOut) dss)
              (X86.sepExists_intro (fun rbOut => ∃ₛ dssOut : BitVec 32,
                ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
                 rbOut.rflags.df = rb.rflags.df ∧
                 rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
                 rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
                 rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
                 rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
                 rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
                 rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
                 rbOut.readReg64 .rsi = 0#64 ∧
                 rbOut.readReg64 .r8 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx)⌝ ∗
                X86.regsOwn rbOut ∗
                X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                X86.ptsToU32 dssAddr .full dssOut) rb1)))))
  | succ k ih =>
    intro rb dss hk hrcx hrax hrdi hrsi hr8 hr10 hr11
    let idx := phnum - (k + 1)
    have hidxLt : idx < phnum := by omega
    have hph264' : phdrBytes.length ≤ 2 ^ 64 := by omega
    -- Helper: from `0x2d` (`sub rcx, 1; add rax, [rdi + 0x20]`) apply `ih`
    have hTail : ∀ (rbT : X86Regs) (dssT : BitVec 32),
        rbT.readReg64 .rcx = BitVec.ofNat 64 (k + 1) →
        rbT.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * idx) →
        rbT.readReg64 .rdi = auxBase →
        rbT.readReg64 .rsi = 0#64 →
        rbT.readReg64 .r8 = (if tlsIdx < phnum - k then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) →
        rbT.readReg64 .r10 = phdrAddr →
        rbT.readReg64 .r11 = 0x800000#64 →
        rbT.readReg64 .rsp = rb.readReg64 .rsp →
        rbT.rflags.df = rb.rflags.df →
        rbT.readReg64 .rbx = rb.readReg64 .rbx →
        rbT.readReg64 .rbp = rb.readReg64 .rbp →
        rbT.readReg64 .r12 = rb.readReg64 .r12 →
        rbT.readReg64 .r13 = rb.readReg64 .r13 →
        rbT.readReg64 .r14 = rb.readReg64 .r14 →
        rbT.readReg64 .r15 = rb.readReg64 .r15 →
        X86.Reaches cfg (base + 0x2d#64)
          (X86.codeAt base slice ∗ X86.regsOwn rbT ∗
            X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
            X86.ptsTo phdrAddr .discarded phdrBytes ∗
            X86.ptsToU32 dssAddr .full dssT)
          (fun pc' => ⌜pc' = base + 0x86#64⌝ ∗
            ∃ₛ rbOut : X86Regs, ∃ₛ dssOut : BitVec 32,
              ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
               rbOut.rflags.df = rb.rflags.df ∧
               rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
               rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
               rbOut.readReg64 .r12 = rb.readReg64 .r12 ∧
               rbOut.readReg64 .r13 = rb.readReg64 .r13 ∧
               rbOut.readReg64 .r14 = rb.readReg64 .r14 ∧
               rbOut.readReg64 .r15 = rb.readReg64 .r15 ∧
               rbOut.readReg64 .rsi = 0#64 ∧
               rbOut.readReg64 .r8 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx)⌝ ∗
              X86.regsOwn rbOut ∗
              X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
              X86.ptsToU32 dssAddr .full dssOut) := by
      intro rbT dssT hTcx hTax hTdi hTsi hTr8 hTr10 hTr11 hTsp hTdf hTbx hTbp hT12 hT13 hT14 hT15
      have hSubK : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      let rbA := (rbT.writeReg64 .rcx (BitVec.ofNat 64 k)).setRFlags
        (computeSub .Q64 (BitVec.ofNat 64 (k + 1)) 1#64 false rbT.rflags.df).2
      have hs2d : X86.Reaches cfg (base + 0x2d#64)
          (X86.codeAt (base + 0x2d#64) [0x48#8, 0x83#8, 0xe9#8, 0x01#8] ∗ X86.regsOwn rbT)
          (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗ X86.regsOwn rbA) := by
        have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 0x2d#64) (imm := 1#64)
          (bs := [0x48#8, 0x83#8, 0xe9#8, 0x01#8]) (r := .rcx) (rb := rbT)
          (hext _) (by decide) (by decide) rfl
        rw [hTcx, hSubK] at h; simpa [rbA, bv64_add_ofNat] using h
      refine step_bind hc2d hs2d (by sep_perm) ?_
      have hAdd56 : phdrAddr + BitVec.ofNat 64 (56 * idx) + 56#64 =
          phdrAddr + BitVec.ofNat 64 (56 * (phnum - k)) := by
        rw [bv64_add_ofNat]; congr 2; omega
      let rbB := (rbA.writeReg64 .rax (phdrAddr + BitVec.ofNat 64 (56 * (phnum - k)))).setRFlags
        (computeAdd .Q64 (phdrAddr + BitVec.ofNat 64 (56 * idx)) 56#64 false rbA.rflags.df).2
      have hs31 : X86.Reaches cfg (base + 0x31#64)
          (X86.codeAt (base + 0x31#64) [0x48#8, 0x03#8, 0x47#8, 0x20#8] ∗
            X86.regsOwn rbA ∗ X86.ptsToU64 (auxBase + 0x20#64) .full 56#64)
          (fun pc' => ⌜pc' = base + 0x35#64⌝ ∗
            X86.regsOwn rbB ∗ X86.ptsToU64 (auxBase + 0x20#64) .full 56#64) := by
        have h := step_add_reg64_mem64 (cfg := cfg) (pc := base + 0x31#64) (disp := 0x20#64)
          (bs := [0x48#8, 0x03#8, 0x47#8, 0x20#8]) (dst := .rax) (base := .rdi) (rb := rbA)
          (q := .full) (v := 56#64) (hext _) (by decide) (by decide) rfl
        have hAdi : rbA.readReg64 .rdi = auxBase := by
          simp only [rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTdi]
        have hAax : rbA.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * idx) := by
          simp only [rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTax]
        dsimp only at h; rw [hAdi, hAax, hAdd56] at h; simpa [rbB, bv64_add_ofNat] using h
      refine step_bind hc31 hs31 (by sep_perm) ?_
      have hBdf : rbB.rflags.df = rb.rflags.df := by
        simp only [rbB, rbA, rflags_df_setRFlags_itw, computeAdd_df_itw, computeSub_df_itw, hTdf]
      have hRec := ih rbB dssT (by omega)
        (by simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true])
        (by simp only [rbB, readReg64_setRFlags_itw, readReg64_writeReg64_self])
        (by simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTdi])
        (by simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTsi])
        (by simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTr8])
        (by simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTr10])
        (by simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTr11])
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hRec
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => X86.sepExists_mono fun dssOut =>
        X86.sepConj_mono_left _ (X86.pure_elim fun h => X86.pure_intro ?_))
      have hBsp : rbB.readReg64 .rsp = rb.readReg64 .rsp := by
        simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTsp]
      have hBbx : rbB.readReg64 .rbx = rb.readReg64 .rbx := by
        simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTbx]
      have hBbp : rbB.readReg64 .rbp = rb.readReg64 .rbp := by
        simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hTbp]
      have hB12 : rbB.readReg64 .r12 = rb.readReg64 .r12 := by
        simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hT12]
      have hB13 : rbB.readReg64 .r13 = rb.readReg64 .r13 := by
        simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hT13]
      have hB14 : rbB.readReg64 .r14 = rb.readReg64 .r14 := by
        simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hT14]
      have hB15 : rbB.readReg64 .r15 = rb.readReg64 .r15 := by
        simp only [rbB, rbA, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hT15]
      exact ⟨h.1.trans hBsp, h.2.1.trans hBdf, h.2.2.1.trans hBbx, h.2.2.2.1.trans hBbp,
             h.2.2.2.2.1.trans hB12, h.2.2.2.2.2.1.trans hB13, h.2.2.2.2.2.2.1.trans hB14,
             h.2.2.2.2.2.2.2.1.trans hB15, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
    -- 0x35: test rcx, rcx (rcx = k + 1 ≠ 0)
    refine step_bind_exists_pure hc35 (step_test_reg64_self (cfg := cfg) (pc := base + 0x35#64)
      (bs := [0x48#8, 0x85#8, 0xc9#8]) (r := .rcx) (rb := rb)
      (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb1 hag1 => ?_
    have hr1 : ∀ r, rb1.readReg64 r = rb.readReg64 r := fun r => agreeExcept_af_regs hag1 r
    have h1df : rb1.rflags.df = rb.rflags.df := by
      have h := agreeExcept_af_df hag1; simp only [X86Regs.setRFlags, computeLogicFlags] at h; exact h
    have hkNe : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
      intro heq; have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h1; omega
    have hje38 : evalCond .e rb1.rflags = false := by
      have hzf := agreeExcept_af_zf hag1; dsimp only [evalCond]; rw [hzf]
      simp only [X86Regs.setRFlags, computeLogicFlags, hrcx, opSizeMask]
      rw [show BitVec.ofNat 64 (k + 1) &&& 0xffffffffffffffff#64 = BitVec.ofNat 64 (k + 1) from BitVec.and_allOnes]
      exact beq_eq_false_iff_ne.mpr hkNe
    have hs38 : X86.Reaches cfg (base + 0x38#64)
        (X86.codeAt (base + 0x38#64) [0x74#8, 0x4c#8] ∗ X86.regsOwn rb1)
        (fun pc' => ⌜pc' = base + 0x3a#64⌝ ∗ X86.regsOwn rb1) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x38#64) (disp := 0x4c#64)
        (bs := [0x74#8, 0x4c#8]) (cc := .e) (rb := rb1) (hext _) (by decide) (by decide) rfl
      simpa [hje38, bv64_add_ofNat] using h
    rw [bv64_add_ofNat]
    refine step_bind hc38 hs38 (by sep_perm) ?_
    -- 0x3a: mov edx, [rax] (`p_type`)
    let pType := X86.Obj.word32OfBytesLE phdrBytes (56 * idx)
    have hPTypeEnt : X86.ptsTo phdrAddr .discarded phdrBytes ⊢
        X86.ptsToU32 (phdrAddr + BitVec.ofNat 64 (56 * idx)) .discarded pType :=
      ptsTo_u32_of_discarded_slice (by omega) hph264'
    refine dup_pers_pre (Q := X86.ptsTo phdrAddr .discarded phdrBytes) (by sep_perm) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hPTypeEnt) ?_
    let rb2 := rb1.writeReg64 .rdx (pType.zeroExtend 64)
    have hs3a : X86.Reaches cfg (base + 0x3a#64)
        (X86.codeAt (base + 0x3a#64) [0x8b#8, 0x10#8] ∗ X86.regsOwn rb1 ∗
          X86.ptsToU32 (phdrAddr + BitVec.ofNat 64 (56 * idx)) .discarded pType)
        (fun pc' => ⌜pc' = base + 0x3c#64⌝ ∗ X86.regsOwn rb2 ∗
          X86.ptsToU32 (phdrAddr + BitVec.ofNat 64 (56 * idx)) .discarded pType) := by
      have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 0x3a#64) (disp := 0#64)
        (bs := [0x8b#8, 0x10#8]) (dst := .rdx) (base := .rax) (rb := rb1) (q := .discarded) (v := pType)
        (hext _) (by decide) (by decide) rfl
      have h1ax : rb1.readReg64 .rax + 0#64 = phdrAddr + BitVec.ofNat 64 (56 * idx) := by
        rw [(hr1 .rax).trans hrax, BitVec.add_zero]
      dsimp only at h; rw [h1ax] at h; simpa [rb2, bv64_add_ofNat] using h
    refine step_bind hc3a hs3a (by sep_perm) ?_
    have htr2 : ((rb2.readReg64 .rdx).truncate 32).zeroExtend 64 = pType.zeroExtend 64 := by
      change ((pType.zeroExtend 64).truncate 32).zeroExtend 64 = pType.zeroExtend 64
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hCmp32Eq : ∀ (imm : BitVec 32) (df : Bool), pType = imm →
        evalCond .e (computeSub .D32 (pType.zeroExtend 64) (imm.zeroExtend 64) false df).2 = true := by
      intro imm df heq; subst heq
      simp only [evalCond, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte,
        BitVec.sub_self, BitVec.zero_and, beq_self_eq_true]
    have hCmp32Ne : ∀ (imm : BitVec 32) (df : Bool), pType ≠ imm →
        evalCond .e (computeSub .D32 (pType.zeroExtend 64) (imm.zeroExtend 64) false df).2 = false := by
      intro imm df hne
      simp only [evalCond, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
      apply beq_eq_false_iff_ne.mpr; intro h0
      apply hne
      have ht := congrArg (fun x => x.truncate 32) h0
      have h2 : ((((pType.zeroExtend 64 &&& 0xffffffff#64) - (imm.zeroExtend 64 &&& 0xffffffff#64)) &&& 0xffffffff#64).truncate 32) =
          pType - imm := by
        apply BitVec.eq_of_toNat_eq
        have hpLt := pType.isLt; have hcLt := imm.isLt
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and,
          BitVec.toNat_sub, BitVec.toNat_ofNat]
        have h32 : (0xffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
        rw [h32, Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.and_two_pow_sub_one_eq_mod _ 32,
          Nat.and_two_pow_sub_one_eq_mod _ 32]
        omega
      rw [h2] at ht
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat ht
      have hpLt := pType.isLt; have hcLt := imm.isLt
      rw [BitVec.toNat_sub] at h1; change (2 ^ 32 - imm.toNat + pType.toNat) % 2 ^ 32 = 0 at h1; omega
    -- 0x3c: cmp edx, 6
    let rb3 := rb2.setRFlags (computeSub .D32 (pType.zeroExtend 64) 6#64 false rb2.rflags.df).2
    have hs3c : X86.Reaches cfg (base + 0x3c#64)
        (X86.codeAt (base + 0x3c#64) [0x83#8, 0xfa#8, 0x06#8] ∗ X86.regsOwn rb2)
        (fun pc' => ⌜pc' = base + 0x3f#64⌝ ∗ X86.regsOwn rb3) := by
      have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x3c#64) (imm := 6#64)
        (bs := [0x83#8, 0xfa#8, 0x06#8]) (r := .rdx) (rb := rb2) (hext _) (by decide) (by decide) rfl
      dsimp only at h; rw [htr2] at h; simpa [rb3, opSizeMask, bv64_add_ofNat] using h
    refine step_bind hc3c hs3c (by sep_perm) ?_
    have h3df : rb3.rflags.df = rb.rflags.df := by
      simp only [rb3, rb2, rflags_df_setRFlags_itw, computeSub_df_itw, rflags_df_writeReg64_itw, h1df]
    have hr8_same : idx ≠ tlsIdx →
        (if tlsIdx < phnum - (k + 1) then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) =
        (if tlsIdx < phnum - k then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) := by
      intro hne
      by_cases hlt : tlsIdx < phnum - (k + 1)
      · have hlt2 : tlsIdx < phnum - k := by omega
        simp only [hlt, hlt2, ↓reduceIte]
      · have hlt2 : ¬ tlsIdx < phnum - k := by omega
        simp only [hlt, hlt2, ↓reduceIte]
    by_cases h6 : pType = 6#32
    · -- `PT_PHDR`: 0x3f je 0x1c taken -> `rsi := r10 - [rax + 0x10] = phdrAddr - phdrAddr = 0`
      have hneTls : idx ≠ tlsIdx := by intro heq; subst heq; exact absurd (h6.symm.trans htlsEq) (by decide)
      have hje3f : evalCond .e rb3.rflags = true := hCmp32Eq 6#32 rb2.rflags.df h6
      have hs3f : X86.Reaches cfg (base + 0x3f#64)
          (X86.codeAt (base + 0x3f#64) [0x74#8, 0xdb#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x1c#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x3f#64) (disp := 0xffffffffffffffdb#64)
          (bs := [0x74#8, 0xdb#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) rfl
        have hpc : base + 0x3f#64 + 2#64 + 0xffffffffffffffdb#64 = base + 0x1c#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simpa [hje3f, hpc] using h
      refine step_bind hc3f hs3f (by sep_perm) ?_
      -- 0x1c: mov rsi, r10 (= phdrAddr)
      let rb4 := rb3.writeReg64 .rsi phdrAddr
      have hs1c : X86.Reaches cfg (base + 0x1c#64)
          (X86.codeAt (base + 0x1c#64) [0x4c#8, 0x89#8, 0xd6#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x1f#64⌝ ∗ X86.regsOwn rb4) := by
        have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x1c#64) (bs := [0x4c#8, 0x89#8, 0xd6#8])
          (dst := .rsi) (src := .r10) (rb := rb3) (hext _) (by decide) (by decide) rfl
        have h3_10 : rb3.readReg64 .r10 = phdrAddr := by
          simp only [rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r10).trans hr10]
        rw [h3_10] at h; simpa [rb4, bv64_add_ofNat] using h
      refine step_bind hc1c hs1c (by sep_perm) ?_
      -- 0x1f: sub rsi, [rax + 0x10] (= phdrAddr - phdrAddr = 0)
      have hVaddrEnt : X86.ptsTo phdrAddr .discarded phdrBytes ⊢
          X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * idx + 0x10)) .discarded phdrAddr :=
        ptsTo_u64_of_take8 (by omega) hph264' (hphdrSelf idx hidxLt h6)
      refine dup_pers_pre (Q := X86.ptsTo phdrAddr .discarded phdrBytes) (by sep_perm) ?_
      refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hVaddrEnt) ?_
      let rb5 := (rb4.writeReg64 .rsi 0#64).setRFlags (computeSub .Q64 phdrAddr phdrAddr false rb4.rflags.df).2
      have hs1f : X86.Reaches cfg (base + 0x1f#64)
          (X86.codeAt (base + 0x1f#64) [0x48#8, 0x2b#8, 0x70#8, 0x10#8] ∗ X86.regsOwn rb4 ∗
            X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * idx + 0x10)) .discarded phdrAddr)
          (fun pc' => ⌜pc' = base + 0x23#64⌝ ∗ X86.regsOwn rb5 ∗
            X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * idx + 0x10)) .discarded phdrAddr) := by
        have h := step_sub_reg64_mem64 (cfg := cfg) (pc := base + 0x1f#64) (disp := 0x10#64)
          (bs := [0x48#8, 0x2b#8, 0x70#8, 0x10#8]) (dst := .rsi) (base := .rax) (rb := rb4)
          (q := .discarded) (v := phdrAddr) (hext _) (by decide) (by decide) rfl
        have h4ax : rb4.readReg64 .rax + 0x10#64 = phdrAddr + BitVec.ofNat 64 (56 * idx + 0x10) := by
          have ha : rb4.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * idx) := by
            simp only [rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rax).trans hrax]; rfl
          rw [ha, bv64_add_ofNat]
        have h4si : rb4.readReg64 .rsi = phdrAddr := readReg64_writeReg64_self _ _ _
        dsimp only at h; rw [h4ax, h4si, BitVec.sub_self] at h; simpa [rb5, bv64_add_ofNat] using h
      refine step_bind hc1f hs1f (by sep_perm) ?_
      -- 0x23: jmp 0x2d
      have hs23 : X86.Reaches cfg (base + 0x23#64)
          (X86.codeAt (base + 0x23#64) [0xeb#8, 0x08#8] ∗ X86.regsOwn rb5)
          (fun pc' => ⌜pc' = base + 0x2d#64⌝ ∗ X86.regsOwn rb5) := by
        have h := step_jmp_rel (cfg := cfg) (pc := base + 0x23#64) (disp := 8#64)
          (bs := [0xeb#8, 0x08#8]) (rb := rb5) (hext _) (by decide) (by decide) rfl
        have hpc : base + 0x23#64 + 2#64 + 8#64 = base + 0x2d#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
        simpa [hpc] using h
      refine step_bind hc23 hs23 (by sep_perm) ?_
      refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb5 ∗
                X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsToU32 dssAddr .full dss) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
      exact hTail rb5 dss
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rcx).trans hrcx])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rax).trans hrax]; rfl)
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rdi).trans hrdi])
        (by simp only [rb5, readReg64_setRFlags_itw, readReg64_writeReg64_self])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r8).trans hr8, hr8_same hneTls])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r10).trans hr10])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r11).trans hr11])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rsp])
        (by simp only [rb5, rb4, rflags_df_setRFlags_itw, computeSub_df_itw, rflags_df_writeReg64_itw, h3df])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbx])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbp])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r12])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r13])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r14])
        (by simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r15])
    · -- `pType ≠ 6`: 0x3f je 0x1c not taken -> 0x41 cmp edx, 2 (`pType ≠ 2`) -> 0x44 jne 0x25 taken -> 0x25 cmp edx, 7
      have hje3f : evalCond .e rb3.rflags = false := hCmp32Ne 6#32 rb2.rflags.df h6
      have hs3f : X86.Reaches cfg (base + 0x3f#64)
          (X86.codeAt (base + 0x3f#64) [0x74#8, 0xdb#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x41#64⌝ ∗ X86.regsOwn rb3) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x3f#64) (disp := 0xffffffffffffffdb#64)
          (bs := [0x74#8, 0xdb#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) rfl
        simpa [hje3f, bv64_add_ofNat] using h
      refine step_bind hc3f hs3f (by sep_perm) ?_
      let rb4 := rb3.setRFlags (computeSub .D32 (pType.zeroExtend 64) 2#64 false rb3.rflags.df).2
      have hs41 : X86.Reaches cfg (base + 0x41#64)
          (X86.codeAt (base + 0x41#64) [0x83#8, 0xfa#8, 0x02#8] ∗ X86.regsOwn rb3)
          (fun pc' => ⌜pc' = base + 0x44#64⌝ ∗ X86.regsOwn rb4) := by
        have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x41#64) (imm := 2#64)
          (bs := [0x83#8, 0xfa#8, 0x02#8]) (r := .rdx) (rb := rb3) (hext _) (by decide) (by decide) rfl
        have htr3 : ((rb3.readReg64 .rdx).truncate 32).zeroExtend 64 = pType.zeroExtend 64 := by
          simpa only [rb3, readReg64_setRFlags_itw] using htr2
        dsimp only at h; rw [htr3] at h; simpa [rb4, opSizeMask, bv64_add_ofNat] using h
      refine step_bind hc41 hs41 (by sep_perm) ?_
      have hne44 : evalCond .ne rb4.rflags = true := by
        have he := hCmp32Ne 2#32 rb3.rflags.df (hnoDyn idx hidxLt)
        change !evalCond .e (computeSub .D32 (pType.zeroExtend 64) ((2#32 : BitVec 32).zeroExtend 64) false rb3.rflags.df).2 = true
        rw [he]; rfl
      have hs44 : X86.Reaches cfg (base + 0x44#64)
          (X86.codeAt (base + 0x44#64) [0x75#8, 0xdf#8] ∗ X86.regsOwn rb4)
          (fun pc' => ⌜pc' = base + 0x25#64⌝ ∗ X86.regsOwn rb4) := by
        have h := step_jcc_rel (cfg := cfg) (pc := base + 0x44#64) (disp := 0xffffffffffffffdf#64)
          (bs := [0x75#8, 0xdf#8]) (cc := .ne) (rb := rb4) (hext _) (by decide) (by decide) rfl
        have hpc : base + 0x44#64 + 2#64 + 0xffffffffffffffdf#64 = base + 0x25#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simpa [hne44, hpc] using h
      refine step_bind hc44 hs44 (by sep_perm) ?_
      -- 0x25: cmp edx, 7
      let rb5 := rb4.setRFlags (computeSub .D32 (pType.zeroExtend 64) 7#64 false rb4.rflags.df).2
      have hs25 : X86.Reaches cfg (base + 0x25#64)
          (X86.codeAt (base + 0x25#64) [0x83#8, 0xfa#8, 0x07#8] ∗ X86.regsOwn rb4)
          (fun pc' => ⌜pc' = base + 0x28#64⌝ ∗ X86.regsOwn rb5) := by
        have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x25#64) (imm := 7#64)
          (bs := [0x83#8, 0xfa#8, 0x07#8]) (r := .rdx) (rb := rb4) (hext _) (by decide) (by decide) rfl
        have htr4 : ((rb4.readReg64 .rdx).truncate 32).zeroExtend 64 = pType.zeroExtend 64 := by
          simpa only [rb4, rb3, readReg64_setRFlags_itw] using htr2
        dsimp only at h; rw [htr4] at h; simpa [rb5, opSizeMask, bv64_add_ofNat] using h
      refine step_bind hc25 hs25 (by sep_perm) ?_
      have h5df : rb5.rflags.df = rb.rflags.df := by
        simp only [rb5, rb4, rflags_df_setRFlags_itw, computeSub_df_itw, h3df]
      by_cases h7 : pType = 7#32
      · -- `PT_TLS`: `idx = tlsIdx`, 0x28 jne 0x5b not taken -> 0x2a `mov r8, rax` -> 0x2d
        have hIdxEq : idx = tlsIdx :=
          if h : idx = tlsIdx then h else absurd h7 (htlsUniq idx hidxLt h)
        have hne28 : evalCond .ne rb5.rflags = false := by
          have he := hCmp32Eq 7#32 rb4.rflags.df h7
          change (!evalCond .e (computeSub .D32 (pType.zeroExtend 64) ((7#32 : BitVec 32).zeroExtend 64) false rb4.rflags.df).2) = false
          rw [he]; rfl
        have hs28 : X86.Reaches cfg (base + 0x28#64)
            (X86.codeAt (base + 0x28#64) [0x75#8, 0x31#8] ∗ X86.regsOwn rb5)
            (fun pc' => ⌜pc' = base + 0x2a#64⌝ ∗ X86.regsOwn rb5) := by
          have h := step_jcc_rel (cfg := cfg) (pc := base + 0x28#64) (disp := 0x31#64)
            (bs := [0x75#8, 0x31#8]) (cc := .ne) (rb := rb5) (hext _) (by decide) (by decide) rfl
          simpa [hne28, bv64_add_ofNat] using h
        refine step_bind hc28 hs28 (by sep_perm) ?_
        -- 0x2a: mov r8, rax (`r8 := phdrAddr + 56 * tlsIdx`)
        let rb6 := rb5.writeReg64 .r8 (phdrAddr + BitVec.ofNat 64 (56 * tlsIdx))
        have hs2a : X86.Reaches cfg (base + 0x2a#64)
            (X86.codeAt (base + 0x2a#64) [0x49#8, 0x89#8, 0xc0#8] ∗ X86.regsOwn rb5)
            (fun pc' => ⌜pc' = base + 0x2d#64⌝ ∗ X86.regsOwn rb6) := by
          have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x2a#64) (bs := [0x49#8, 0x89#8, 0xc0#8])
            (dst := .r8) (src := .rax) (rb := rb5) (hext _) (by decide) (by decide) rfl
          have h5ax : rb5.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) := by
            rw [← hIdxEq]
            simp only [rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rax).trans hrax]; rfl
          rw [h5ax] at h; simpa [rb6, bv64_add_ofNat] using h
        refine step_bind hc2a hs2a (by sep_perm) ?_
        refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb6 ∗
                  X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                  X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsToU32 dssAddr .full dss) ∗ _))
          (X86.sepConj_elim_left _ _)) ?_
        exact hTail rb6 dss
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rcx).trans hrcx])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rax).trans hrax]; rfl)
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rdi).trans hrdi])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rsi).trans hrsi])
          (by have hlt' : tlsIdx < phnum - k := by omega
              simp only [hlt', ↓reduceIte]; exact readReg64_writeReg64_self _ _ _)
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r10).trans hr10])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r11).trans hr11])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rsp])
          (by simp only [rb6, rflags_df_writeReg64_itw, h5df])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbx])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbp])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r12])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r13])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r14])
          (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r15])
      · -- `pType ≠ 7`: 0x28 jne 0x5b taken -> 0x5b cmp edx, PT_GNU_STACK
        have hneTls : idx ≠ tlsIdx := by intro heq; subst heq; exact h7 htlsEq
        have hne28 : evalCond .ne rb5.rflags = true := by
          have he := hCmp32Ne 7#32 rb4.rflags.df h7
          change !evalCond .e (computeSub .D32 (pType.zeroExtend 64) ((7#32 : BitVec 32).zeroExtend 64) false rb4.rflags.df).2 = true
          rw [he]; rfl
        have hs28 : X86.Reaches cfg (base + 0x28#64)
            (X86.codeAt (base + 0x28#64) [0x75#8, 0x31#8] ∗ X86.regsOwn rb5)
            (fun pc' => ⌜pc' = base + 0x5b#64⌝ ∗ X86.regsOwn rb5) := by
          have h := step_jcc_rel (cfg := cfg) (pc := base + 0x28#64) (disp := 0x31#64)
            (bs := [0x75#8, 0x31#8]) (cc := .ne) (rb := rb5) (hext _) (by decide) (by decide) rfl
          have hpc : base + 0x28#64 + 2#64 + 0x31#64 = base + 0x5b#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
          simpa [hne28, hpc] using h
        refine step_bind hc28 hs28 (by sep_perm) ?_
        let rb6 := rb5.setRFlags (computeSub .D32 (pType.zeroExtend 64) 0x6474e551#64 false rb5.rflags.df).2
        have hs5b : X86.Reaches cfg (base + 0x5b#64)
            (X86.codeAt (base + 0x5b#64) [0x81#8, 0xfa#8, 0x51#8, 0xe5#8, 0x74#8, 0x64#8] ∗ X86.regsOwn rb5)
            (fun pc' => ⌜pc' = base + 0x61#64⌝ ∗ X86.regsOwn rb6) := by
          have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 0x5b#64) (imm := 0x6474e551#64)
            (bs := [0x81#8, 0xfa#8, 0x51#8, 0xe5#8, 0x74#8, 0x64#8]) (r := .rdx) (rb := rb5)
            (hext _) (by decide) (by decide) rfl
          have htr5 : ((rb5.readReg64 .rdx).truncate 32).zeroExtend 64 = pType.zeroExtend 64 := by
            simpa only [rb5, rb4, rb3, readReg64_setRFlags_itw] using htr2
          dsimp only at h; rw [htr5] at h; simpa [rb6, opSizeMask, bv64_add_ofNat] using h
        refine step_bind hc5b hs5b (by sep_perm) ?_
        have h6df : rb6.rflags.df = rb.rflags.df := by
          simp only [rb6, rflags_df_setRFlags_itw, computeSub_df_itw, h5df]
        by_cases hGnu : pType = 0x6474e551#32
        · -- `PT_GNU_STACK`: optionally update `__default_stacksize`
          have hne61 : evalCond .ne rb6.rflags = false := by
            have he := hCmp32Eq 0x6474e551#32 rb5.rflags.df hGnu
            change (!evalCond .e (computeSub .D32 (pType.zeroExtend 64) ((0x6474e551#32 : BitVec 32).zeroExtend 64) false rb5.rflags.df).2) = false
            rw [he]; rfl
          have hs61 : X86.Reaches cfg (base + 0x61#64)
              (X86.codeAt (base + 0x61#64) [0x75#8, 0xca#8] ∗ X86.regsOwn rb6)
              (fun pc' => ⌜pc' = base + 0x63#64⌝ ∗ X86.regsOwn rb6) := by
            have h := step_jcc_rel (cfg := cfg) (pc := base + 0x61#64) (disp := 0xffffffffffffffca#64)
              (bs := [0x75#8, 0xca#8]) (cc := .ne) (rb := rb6) (hext _) (by decide) (by decide) rfl
            simpa [hne61, bv64_add_ofNat] using h
          refine step_bind hc61 hs61 (by sep_perm) ?_
          refine dup_pers_pre (Q := X86.ptsTo phdrAddr .discarded phdrBytes) (by sep_perm) ?_
          refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
            (ptsTo_u64_exists_of_discarded_slice (off := 56 * idx + 0x28) (by omega) hph264')) ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.reaches_exists_elim fun pmemsz => ?_
          let rb7 := rb6.writeReg64 .rdx pmemsz
          have hs63 : X86.Reaches cfg (base + 0x63#64)
              (X86.codeAt (base + 0x63#64) [0x48#8, 0x8b#8, 0x50#8, 0x28#8] ∗ X86.regsOwn rb6 ∗
                X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * idx + 0x28)) .discarded pmemsz)
              (fun pc' => ⌜pc' = base + 0x67#64⌝ ∗ X86.regsOwn rb7 ∗
                X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * idx + 0x28)) .discarded pmemsz) := by
            have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x63#64) (disp := 0x28#64)
              (bs := [0x48#8, 0x8b#8, 0x50#8, 0x28#8]) (dst := .rdx) (base := .rax) (rb := rb6)
              (q := .discarded) (v := pmemsz) (hext _) (by decide) (by decide) rfl
            have h6ax : rb6.readReg64 .rax + 0x28#64 = phdrAddr + BitVec.ofNat 64 (56 * idx + 0x28) := by
              have ha : rb6.readReg64 .rax = phdrAddr + BitVec.ofNat 64 (56 * idx) := by
                simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rax).trans hrax]; rfl
              rw [ha, bv64_add_ofNat]
            dsimp only at h; rw [h6ax] at h; simpa [rb7, bv64_add_ofNat] using h
          refine step_bind hc63 hs63 (by sep_perm) ?_
          let rb8 := rb7.writeReg64 .r9 (dss.zeroExtend 64)
          have hs67 : X86.Reaches cfg (base + 0x67#64)
              (X86.codeAt (base + 0x67#64) [0x44#8, 0x8b#8, 0x0d#8, r9b0, r9b1, r9b2, r9b3] ∗
                X86.regsOwn rb7 ∗ X86.ptsToU32 dssAddr .full dss)
              (fun pc' => ⌜pc' = base + 0x6e#64⌝ ∗ X86.regsOwn rb8 ∗ X86.ptsToU32 dssAddr .full dss) := by
            have h := step_mov_reg32_rip_mem32 (cfg := cfg) (pc := base + 0x67#64)
              (disp := (X86.Obj.word32OfBytesLE [r9b0, r9b1, r9b2, r9b3] 0).signExtend 64)
              (bs := [0x44#8, 0x8b#8, 0x0d#8, r9b0, r9b1, r9b2, r9b3]) (dst := .r9) (rb := rb7) (q := .full) (v := dss)
              (hext _) (by simp) (by simp) (decode_mov_r9d_rip r9b0 r9b1 r9b2 r9b3)
            dsimp only [List.length_cons, List.length_nil] at h
            rw [bv64_add_ofNat, hTgtDssR] at h; simpa [rb8] using h
          refine step_bind hc67 hs67 (by sep_perm) ?_
          let rb9 := rb8.setRFlags (computeSub .Q64 pmemsz (dss.zeroExtend 64) false rb8.rflags.df).2
          have hs6e : X86.Reaches cfg (base + 0x6e#64)
              (X86.codeAt (base + 0x6e#64) [0x4c#8, 0x39#8, 0xca#8] ∗ X86.regsOwn rb8)
              (fun pc' => ⌜pc' = base + 0x71#64⌝ ∗ X86.regsOwn rb9) := by
            have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x6e#64)
              (bs := [0x4c#8, 0x39#8, 0xca#8]) (lhs := .rdx) (rhs := .r9) (rb := rb8)
              (hext _) (by decide) (by decide) rfl
            have h8dx : rb8.readReg64 .rdx = pmemsz := by
              simp only [rb8, rb7, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
            have h8r9 : rb8.readReg64 .r9 = dss.zeroExtend 64 := readReg64_writeReg64_self _ _ _
            dsimp only at h; rw [h8dx, h8r9] at h; simpa [rb9, bv64_add_ofNat] using h
          refine step_bind hc6e hs6e (by sep_perm) ?_
          have h9df : rb9.rflags.df = rb.rflags.df := by
            simp only [rb9, rb8, rb7, rflags_df_setRFlags_itw, computeSub_df_itw, rflags_df_writeReg64_itw, h6df]
          by_cases hjbe : evalCond .be rb9.rflags = true
          · have hs71 : X86.Reaches cfg (base + 0x71#64)
                (X86.codeAt (base + 0x71#64) [0x76#8, 0xba#8] ∗ X86.regsOwn rb9)
                (fun pc' => ⌜pc' = base + 0x2d#64⌝ ∗ X86.regsOwn rb9) := by
              have h := step_jcc_rel (cfg := cfg) (pc := base + 0x71#64) (disp := 0xffffffffffffffba#64)
                (bs := [0x76#8, 0xba#8]) (cc := .be) (rb := rb9) (hext _) (by decide) (by decide) rfl
              have hpc : base + 0x71#64 + 2#64 + 0xffffffffffffffba#64 = base + 0x2d#64 := by
                rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
              simpa [hjbe, hpc] using h
            refine step_bind hc71 hs71 (by sep_perm) ?_
            refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
                _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb9 ∗
                      X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                      X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsToU32 dssAddr .full dss) ∗ _))
              (X86.sepConj_elim_left _ _)) ?_
            exact hTail rb9 dss
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rcx).trans hrcx])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rax).trans hrax]; rfl)
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rdi).trans hrdi])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rsi).trans hrsi])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r8).trans hr8, hr8_same hneTls])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r10).trans hr10])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r11).trans hr11])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rsp])
              h9df
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbx])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbp])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r12])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r13])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r14])
              (by simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r15])
          · have hjbeF : evalCond .be rb9.rflags = false := Bool.eq_false_iff.mpr hjbe
            have hs71 : X86.Reaches cfg (base + 0x71#64)
                (X86.codeAt (base + 0x71#64) [0x76#8, 0xba#8] ∗ X86.regsOwn rb9)
                (fun pc' => ⌜pc' = base + 0x73#64⌝ ∗ X86.regsOwn rb9) := by
              have h := step_jcc_rel (cfg := cfg) (pc := base + 0x71#64) (disp := 0xffffffffffffffba#64)
                (bs := [0x76#8, 0xba#8]) (cc := .be) (rb := rb9) (hext _) (by decide) (by decide) rfl
              simpa [hjbeF, bv64_add_ofNat] using h
            refine step_bind hc71 hs71 (by sep_perm) ?_
            let rb10 := rb9.setRFlags (computeSub .Q64 pmemsz 0x800000#64 false rb9.rflags.df).2
            have hs73 : X86.Reaches cfg (base + 0x73#64)
                (X86.codeAt (base + 0x73#64) [0x48#8, 0x81#8, 0xfa#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8] ∗ X86.regsOwn rb9)
                (fun pc' => ⌜pc' = base + 0x7a#64⌝ ∗ X86.regsOwn rb10) := by
              have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x73#64) (imm := 0x800000#64)
                (bs := [0x48#8, 0x81#8, 0xfa#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8]) (r := .rdx) (rb := rb9)
                (hext _) (by decide) (by decide) rfl
              have h9dx : rb9.readReg64 .rdx = pmemsz := by
                simp only [rb9, rb8, rb7, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
              dsimp only at h; rw [h9dx] at h; simpa [rb10, bv64_add_ofNat] using h
            refine step_bind hc73 hs73 (by sep_perm) ?_
            let rb11 := if evalCond .a rb10.rflags then rb10.writeReg64 .rdx (rb10.readReg64 .r11) else rb10
            have hs7a : X86.Reaches cfg (base + 0x7a#64)
                (X86.codeAt (base + 0x7a#64) [0x49#8, 0x0f#8, 0x47#8, 0xd3#8] ∗ X86.regsOwn rb10)
                (fun pc' => ⌜pc' = base + 0x7e#64⌝ ∗ X86.regsOwn rb11) := by
              have h := step_cmovcc_reg64_reg64 (cfg := cfg) (pc := base + 0x7a#64)
                (bs := [0x49#8, 0x0f#8, 0x47#8, 0xd3#8]) (cc := .a) (dst := .rdx) (src := .r11)
                (rb := rb10) (hext _) (by decide) (by decide) rfl
              simpa [rb11, bv64_add_ofNat] using h
            refine step_bind hc7a hs7a (by sep_perm) ?_
            let dss' := (rb11.readReg64 .rdx).truncate 32
            have hs7e : X86.Reaches cfg (base + 0x7e#64)
                (X86.codeAt (base + 0x7e#64) [0x89#8, 0x15#8, edb0, edb1, edb2, edb3] ∗
                  X86.regsOwn rb11 ∗ X86.ptsToU32 dssAddr .full dss)
                (fun pc' => ⌜pc' = base + 0x84#64⌝ ∗ X86.regsOwn rb11 ∗ X86.ptsToU32 dssAddr .full dss') := by
              have h := step_mov_mem32_reg32_rip_ptsTo (cfg := cfg) (pc := base + 0x7e#64)
                (disp := (X86.Obj.word32OfBytesLE [edb0, edb1, edb2, edb3] 0).signExtend 64)
                (bs := [0x89#8, 0x15#8, edb0, edb1, edb2, edb3]) (src := .rdx) (rb := rb11) (vOld := dss)
                (hext _) (by simp) (by simp) (decode_mov_rip_edx edb0 edb1 edb2 edb3)
              dsimp only [List.length_cons, List.length_nil] at h
              rw [bv64_add_ofNat, hTgtDssW] at h; simpa [dss'] using h
            refine step_bind hc7e hs7e (by sep_perm) ?_
            have hs84 : X86.Reaches cfg (base + 0x84#64)
                (X86.codeAt (base + 0x84#64) [0xeb#8, 0xa7#8] ∗ X86.regsOwn rb11)
                (fun pc' => ⌜pc' = base + 0x2d#64⌝ ∗ X86.regsOwn rb11) := by
              have h := step_jmp_rel (cfg := cfg) (pc := base + 0x84#64) (disp := 0xffffffffffffffa7#64)
                (bs := [0xeb#8, 0xa7#8]) (rb := rb11) (hext _) (by decide) (by decide) rfl
              have hpc : base + 0x84#64 + 2#64 + 0xffffffffffffffa7#64 = base + 0x2d#64 := by
                rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
              simpa [hpc] using h
            refine step_bind hc84 hs84 (by sep_perm) ?_
            have h11reg : ∀ r, r ≠ .rdx → rb11.readReg64 r = rb10.readReg64 r := by
              intro r hne; dsimp only [rb11]; split
              · cases r <;> first | exact absurd rfl hne | rfl
              · rfl
            have h11df : rb11.rflags.df = rb.rflags.df := by
              dsimp only [rb11]; split
              · simp only [rb10, rflags_df_writeReg64_itw, rflags_df_setRFlags_itw, computeSub_df_itw, h9df]
              · simp only [rb10, rflags_df_setRFlags_itw, computeSub_df_itw, h9df]
            refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
                _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb11 ∗
                      X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                      X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsToU32 dssAddr .full dss') ∗ _))
              (X86.sepConj_elim_left _ _)) ?_
            exact hTail rb11 dss'
              (by rw [h11reg .rcx (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rcx).trans hrcx])
              (by rw [h11reg .rax (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rax).trans hrax]; rfl)
              (by rw [h11reg .rdi (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rdi).trans hrdi])
              (by rw [h11reg .rsi (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rsi).trans hrsi])
              (by rw [h11reg .r8 (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r8).trans hr8, hr8_same hneTls])
              (by rw [h11reg .r10 (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r10).trans hr10])
              (by rw [h11reg .r11 (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r11).trans hr11])
              (by rw [h11reg .rsp (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rsp])
              h11df
              (by rw [h11reg .rbx (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbx])
              (by rw [h11reg .rbp (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbp])
              (by rw [h11reg .r12 (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r12])
              (by rw [h11reg .r13 (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r13])
              (by rw [h11reg .r14 (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r14])
              (by rw [h11reg .r15 (by decide)]; simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r15])
        · -- `pType ≠ PT_GNU_STACK`: 0x61 jne 0x2d taken
          have hne61 : evalCond .ne rb6.rflags = true := by
            have he := hCmp32Ne 0x6474e551#32 rb5.rflags.df hGnu
            change !evalCond .e (computeSub .D32 (pType.zeroExtend 64) ((0x6474e551#32 : BitVec 32).zeroExtend 64) false rb5.rflags.df).2 = true
            rw [he]; rfl
          have hs61 : X86.Reaches cfg (base + 0x61#64)
              (X86.codeAt (base + 0x61#64) [0x75#8, 0xca#8] ∗ X86.regsOwn rb6)
              (fun pc' => ⌜pc' = base + 0x2d#64⌝ ∗ X86.regsOwn rb6) := by
            have h := step_jcc_rel (cfg := cfg) (pc := base + 0x61#64) (disp := 0xffffffffffffffca#64)
              (bs := [0x75#8, 0xca#8]) (cc := .ne) (rb := rb6) (hext _) (by decide) (by decide) rfl
            have hpc : base + 0x61#64 + 2#64 + 0xffffffffffffffca#64 = base + 0x2d#64 := by
              rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
            simpa [hne61, hpc] using h
          refine step_bind hc61 hs61 (by sep_perm) ?_
          refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb6 ∗
                    X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
                    X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsToU32 dssAddr .full dss) ∗ _))
            (X86.sepConj_elim_left _ _)) ?_
          exact hTail rb6 dss
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rcx).trans hrcx])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rax).trans hrax]; rfl)
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rdi).trans hrdi])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .rsi).trans hrsi])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r8).trans hr8, hr8_same hneTls])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r10).trans hr10])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr1 .r11).trans hr11])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rsp])
            h6df
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbx])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .rbp])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r12])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r13])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r14])
            (by simp only [rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr1 .r15])

/-! ## 5. Tail (`0x154`..`0x169`: `__copy_tls` + `__init_tp` + `ret`) -/

private theorem init_tls_wt_tail
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86PtTlsPlacement pl)
    (auxBase phdrAddr tdataVaddr : BitVec 64) (phnum memsz : Nat)
    (tdataBytes : List (BitVec 8)) (oldFs sysinfoVal : BitVec 64)
    {rb rb25 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {cpb0 cpb1 cpb2 cpb3 tpb0 tpb1 tpb2 tpb3 : BitVec 8}
    (hdf : rb.rflags.df = false)
    (hcap : 64 ≤ cap) (_hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hAlign2 : ((rb.readReg64 .rsp - 8#64 - 8#64).toNat) % 16 = 8)
    (hfl : tdataBytes.length ≤ memsz) (hm8 : memsz % 8 = 0) (hm70 : memsz ≤ 0x70)
    (hsrcLim : tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64)
    (h25sp : rb25.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h25di : rb25.readReg64 .rdi = pl.atomAddr builtin_tlsAtomId)
    (h25df : rb25.rflags.df = false)
    (h25bx : rb25.readReg64 .rbx = rb.readReg64 .rbx)
    (h25bp : rb25.readReg64 .rbp = rb.readReg64 .rbp)
    (h25_12 : rb25.readReg64 .r12 = rb.readReg64 .r12)
    (h25_13 : rb25.readReg64 .r13 = rb.readReg64 .r13)
    (h25_14 : rb25.readReg64 .r14 = rb.readReg64 .r14)
    (h25_15 : rb25.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtCopy : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x159) +
      (X86.Obj.word32OfBytesLE [cpb0, cpb1, cpb2, cpb3] 0).signExtend 64 = pl.atomAddr copy_tlsAtomId)
    (hTgtTp : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x161) +
      (X86.Obj.word32OfBytesLE [tpb0, tpb1, tpb2, tpb3] 0).signExtend 64 = pl.atomAddr init_tpAtomId)
    (hc154 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3])
    (hc159 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x159#64) [0x48#8, 0x89#8, 0xc7#8])
    (hc15c : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3])
    (hc161 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x161#64) [0x85#8, 0xc0#8])
    (hc163 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x163#64) [0x78#8, 0x1f#8])
    (hc165 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc169 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x169#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr init_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let bTls := pl.atomAddr builtin_tlsAtomId
    let mTls := pl.atomAddr main_tlsAtomId
    let tp := staticTpWithTls pl memsz
    X86.Reaches cfg (base + 0x154#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb25 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full mTls ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full (BitVec.ofNat 64 (0xe0 + memsz)) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
        X86.ptsToU64 mTls .full 0#64 ∗
        X86.ptsToU64 (mTls + 8#64) .full tdataVaddr ∗
        X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length) ∗
        X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz) ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
        X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
        X86.ptsTo (bTls + 0x18#64 + BitVec.ofNat 64 tdataBytes.length) .full
          (List.replicate (memsz - tdataBytes.length) 0#8) ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
          X86.fsBaseOwn tp ∗ ErrnoOwn tp ∗
          X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
            (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8)) := by
  intro cfg base rsp rsp1 bTls mTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let rsp2 := rsp1 - 8#64
  -- Split 8-byte return slot at `rsp2`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  -- 0x154: call __copy_tls
  let rb26 := rb25.writeReg64 .rsp rsp2
  have hs154 : X86.Reaches cfg (base + 0x154#64)
      (X86.codeAt (base + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3] ∗ X86.regsOwn rb25 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr copy_tlsAtomId⌝ ∗ X86.regsOwn rb26 ∗ X86.retSlot rsp2 (base + 0x159#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x154#64)
      (disp := (X86.Obj.word32OfBytesLE [cpb0, cpb1, cpb2, cpb3] 0).signExtend 64)
      (bs := [0xe8#8, cpb0, cpb1, cpb2, cpb3]) (rb := rb25) (hext _) (by simp) (by simp)
      (decode_callRel_5 cpb0 cpb1 cpb2 cpb3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h25sp, bv64_add_ofNat, hTgtCopy] at h; simpa [rb26, rsp2, X86.retSlot] using h
  refine step_bind hc154 hs154 (by sep_perm) ?_
  have hCopy := copy_tls_with_tls_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    hpl tdataVaddr tdataBytes memsz rb26 (base + 0x159#64) (cap - 8 - 8) hAlign2 h25df (by change 48 ≤ _; omega)
  have h26sp : rb26.readReg64 .rsp = rsp2 := readReg64_writeReg64_self _ _ _
  rw [h26sp] at hCopy
  dsimp only [copyTlsWithTlsFnSpec, x86V4Arch, x86V4ArchWith, tlsRes] at hCopy
  rw [show readCallConvArgs sysv6Cc rb26 =
      [.int .w64 (rb26.readReg64 .rdi), .int .w64 (rb26.readReg64 .rsi),
       .int .w64 (rb26.readReg64 .rdx), .int .w64 (rb26.readReg64 .rcx),
       .int .w64 (rb26.readReg64 .r8), .int .w64 (rb26.readReg64 .r9)] from rfl] at hCopy
  simp only [X86.emp_sepConj] at hCopy
  have hCopyPure : X86.emp ⊢
      ⌜rb26.readReg64 .rdi = bTls ∧ tdataBytes.length ≤ memsz ∧ memsz % 8 = 0 ∧ memsz ≤ 0x70 ∧
       tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64⌝ :=
    X86.pure_intro ⟨by simp only [rb26, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h25di]; rfl,
      hfl, hm8, hm70, hsrcLim⟩
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq
      (X86.Entails.trans (by sep_perm :
          _ ⊢ (((CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
            X86.regsOwn rb26 ∗ X86.retSlot rsp2 (base + 0x159#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
            (X86.emp ∗
              X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full mTls ∗
              X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full (BitVec.ofNat 64 (0xe0 + memsz)) ∗
              X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
              X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
              X86.ptsToU64 mTls .full 0#64 ∗
              X86.ptsToU64 (mTls + 8#64) .full tdataVaddr ∗
              X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length) ∗
              X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz) ∗
              X86.ptsToU64 bTls .full 0#64 ∗
              X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
              X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
              X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
              X86.ptsTo tdataVaddr .discarded tdataBytes)) ∗ _))
        (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hCopyPure)))))))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hCopy)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb27 : X86Regs, ⌜SysvPreserved sysv6Cc rb26 rb27⌝ ∗ X86.regsOwn rb27 ∗
        X86.retSlot rsp2 (base + 0x159#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        ⌜readCallConvRets sysv6Cc rb27 = [.int .w64 tp]⌝ ∗
        X86.ptsTo (bTls + 0x18#64) .full tdataBytes) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb27 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜SysvPreserved sysv6Cc rb26 rb27⌝ ∗ ⌜readCallConvRets sysv6Cc rb27 = [.int .w64 tp]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres27 => ?_
  refine X86.reaches_pure_elim fun hret27 => ?_
  have h27ax : rb27.readReg64 .rax = tp := by
    dsimp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hret27
    injection hret27 with h1; injection h1
  have h27sp : rb27.readReg64 .rsp = rsp1 := by
    have h := hpres27.1; rw [h26sp] at h
    rw [h]; exact BitVec.sub_add_cancel _ _
  have h27df : rb27.rflags.df = false := hpres27.2.1.trans h25df
  -- Reclaim `retSlot rsp2` to `ptsToUninit rsp2 8` for `call __init_tp`
  refine X86.Reaches.mono_pre (by dsimp only [X86.retSlot]; sep_perm :
      _ ⊢ (X86.ptsToU64 rsp2 .full (base + 0x159#64) ∗ _)) ?_
  dsimp only [X86.ptsToU64]
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit rsp2 (AsmCore.leBytes64 (base + 0x159#64))))
      (X86.bupd_frame_r _ _)) ?_
  -- 0x159: mov rdi, rax
  let rb28 := rb27.writeReg64 .rdi tp
  have hs159 : X86.Reaches cfg (base + 0x159#64)
      (X86.codeAt (base + 0x159#64) [0x48#8, 0x89#8, 0xc7#8] ∗ X86.regsOwn rb27)
      (fun pc' => ⌜pc' = base + 0x15c#64⌝ ∗ X86.regsOwn rb28) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x159#64) (bs := [0x48#8, 0x89#8, 0xc7#8])
      (dst := .rdi) (src := .rax) (rb := rb27) (hext _) (by decide) (by decide) rfl
    rw [h27ax] at h; simpa [rb28, bv64_add_ofNat] using h
  refine step_bind hc159 hs159 (by sep_perm) ?_
  -- 0x15c: call __init_tp
  let rb29 := rb28.writeReg64 .rsp rsp2
  have hs15c : X86.Reaches cfg (base + 0x15c#64)
      (X86.codeAt (base + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3] ∗ X86.regsOwn rb28 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr init_tpAtomId⌝ ∗ X86.regsOwn rb29 ∗ X86.retSlot rsp2 (base + 0x161#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x15c#64)
      (disp := (X86.Obj.word32OfBytesLE [tpb0, tpb1, tpb2, tpb3] 0).signExtend 64)
      (bs := [0xe8#8, tpb0, tpb1, tpb2, tpb3]) (rb := rb28) (hext _) (by simp) (by simp)
      (decode_callRel_5 tpb0 tpb1 tpb2 tpb3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h28sp : rb28.readReg64 .rsp = rsp1 := by
      simp only [rb28, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h27sp]
    rw [h28sp, bv64_add_ofNat, hTgtTp] at h; simpa [rb29, rsp2, X86.retSlot] using h
  refine step_bind hc15c hs15c (by sep_perm) ?_
  have hTpVa : tp.toNat < X86.X86_USER_VA_LIMIT.toNat := by
    have hva : bTls.toNat + 0x150 < X86.X86_USER_VA_LIMIT.toNat := hpl.builtin_tls_va_full
    have hlim : X86.X86_USER_VA_LIMIT.toNat < 2 ^ 64 := X86.X86_USER_VA_LIMIT.isLt
    change (bTls + BitVec.ofNat 64 (0x18 + memsz)).toNat < X86.X86_USER_VA_LIMIT.toNat
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
    have hlt : bTls.toNat + (0x18 + memsz) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : 0x18 + memsz < 2 ^ 64), Nat.mod_eq_of_lt hlt]; omega
  have hTp := init_tp_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    hpl.toMuslRustX86TlsPlacement tp oldFs sysinfoVal
    rb29 (base + 0x161#64) (cap - 8 - 8) hAlign2 h27df (by change 16 ≤ _; omega)
  have h29sp : rb29.readReg64 .rsp = rsp2 := readReg64_writeReg64_self _ _ _
  rw [h29sp] at hTp
  dsimp only [initTpFnSpec, x86V4Arch, x86V4ArchWith, tlsRes] at hTp
  rw [show readCallConvArgs sysv6Cc rb29 =
      [.int .w64 (rb29.readReg64 .rdi), .int .w64 (rb29.readReg64 .rsi),
       .int .w64 (rb29.readReg64 .rdx), .int .w64 (rb29.readReg64 .rcx),
       .int .w64 (rb29.readReg64 .r8), .int .w64 (rb29.readReg64 .r9)] from rfl] at hTp
  simp only [X86.emp_sepConj] at hTp
  have hTpPre : X86.emp ⊢ ⌜rb29.readReg64 .rdi = tp ∧ tp.toNat < X86.X86_USER_VA_LIMIT.toNat⌝ :=
    X86.pure_intro ⟨by simp only [rb29, rb28, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
      ne_eq, reduceCtorEq, not_false_eq_true], hTpVa⟩
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq
      (X86.Entails.trans (by sep_perm :
          _ ⊢ (((CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl) ∗
            X86.regsOwn rb29 ∗ X86.retSlot rsp2 (base + 0x161#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
            (X86.emp ∗ X86.fsBaseOwn oldFs ∗
              X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
              X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
              X86.ptsToU64 tp .full 0#64 ∗
              X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8))) ∗ _))
        (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hTpPre)))))))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hTp)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb30 : X86Regs, ⌜SysvPreserved sysv6Cc rb29 rb30⌝ ∗ X86.regsOwn rb30 ∗
        X86.retSlot rsp2 (base + 0x161#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        ⌜readCallConvRets sysv6Cc rb30 = [.int .w64 0#64]⌝ ∗ X86.fsBaseOwn tp ∗ ErrnoOwn tp) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb30 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜SysvPreserved sysv6Cc rb29 rb30⌝ ∗ ⌜readCallConvRets sysv6Cc rb30 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres30 => ?_
  refine X86.reaches_pure_elim fun hret30 => ?_
  have h30ax : rb30.readReg64 .rax = 0#64 := by
    dsimp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hret30
    injection hret30 with h1; injection h1
  have h30sp : rb30.readReg64 .rsp = rsp1 := by
    have h := hpres30.1; rw [h29sp] at h
    rw [h]; exact BitVec.sub_add_cancel _ _
  have h30df : rb30.rflags.df = false := hpres30.2.1.trans h27df
  refine reclaim_pushed_slot (rsp := rsp1) (v := base + 0x161#64) (cap := cap - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; sep_perm) ?_
  -- 0x161: test eax, eax (= 0)
  refine step_bind_exists_pure hc161 (step_test_reg32_self (cfg := cfg) (pc := base + 0x161#64)
    (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rb30) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb31 hag31 => ?_
  have hr31 : ∀ r, rb31.readReg64 r = rb30.readReg64 r := fun r => agreeExcept_af_regs hag31 r
  have h31df : rb31.rflags.df = false := by
    have h := agreeExcept_af_df hag31; simp only [rflags_df_setRFlags_itw, computeLogicFlags] at h; exact h.trans h30df
  have hjs31 : evalCond .s rb31.rflags = false := by
    have hsf := agreeExcept_af_sf hag31; dsimp only [evalCond]; rw [hsf]
    simp only [X86Regs.setRFlags, computeLogicFlags, h30ax]; decide
  -- 0x163: js 0x184 (not taken)
  have hs163 : X86.Reaches cfg (base + 0x163#64)
      (X86.codeAt (base + 0x163#64) [0x78#8, 0x1f#8] ∗ X86.regsOwn rb31)
      (fun pc' => ⌜pc' = base + 0x165#64⌝ ∗ X86.regsOwn rb31) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x163#64) (disp := 0x1f#64)
      (bs := [0x78#8, 0x1f#8]) (cc := .s) (rb := rb31) (hext _) (by decide) (by decide) rfl
    simpa [hjs31, bv64_add_ofNat] using h
  rw [bv64_add_ofNat]
  refine step_bind_c hc163 hs163 (by sep_perm) ?_
  -- 0x165: add rsp, 8
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  let rb32 := (rb31.writeReg64 .rsp rsp).setRFlags (computeAdd .Q64 rsp1 8#64 false false).2
  have hs165 : X86.Reaches cfg (base + 0x165#64)
      (X86.codeAt (base + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb31)
      (fun pc' => ⌜pc' = base + 0x169#64⌝ ∗ X86.regsOwn rb32) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x165#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb31)
      (hext _) (by decide) (by decide) rfl
    have h31sp : rb31.readReg64 .rsp = rsp1 := (hr31 .rsp).trans h30sp
    rw [h31sp, hrsp10, h31df] at h; simpa [rb32, bv64_add_ofNat] using h
  refine step_bind_c hc165 hs165 (by sep_perm) ?_
  refine join_uninit_slot (rsp := rsp) (cap := cap) (by omega) h264 (by sep_perm) ?_
  -- 0x169: ret
  let rb33 := rb32.writeReg64 .rsp (rsp + 8#64)
  have hret : X86.Reaches cfg (base + 0x169#64)
      (X86.codeAt (base + 0x169#64) [0xc3#8] ∗ X86.regsOwn rb32 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb33 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x169#64) (retAddr := retAddr) (rb := rb32)
      (q := .full) (hext _)
    have h32sp : rb32.readReg64 .rsp = rsp := by
      simp only [rb32, readReg64_setRFlags_itw, readReg64_writeReg64_self]
    dsimp only [X86.retSlot] at h ⊢; rw [h32sp] at h; exact h
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc169 hret))
  have hGpr : ∀ {r1 r2 : X86Regs}, SysvPreserved sysv6Cc r1 r2 →
      ∀ (r : Reg64), X86Loc.gpr r ∈ x86PreservedLocs → r2.readReg64 r = r1.readReg64 r := by
    intro r1 r2 hp r hr
    have heq := hp.2.2 (.gpr r) hr
    simp only [x86LocEnv] at heq; injection heq
  have hCalleeSaved : ∀ (r : Reg64), X86Loc.gpr r ∈ x86PreservedLocs →
      rb33.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hmem : r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 := by
      simp only [x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> injection h with h' <;> simp [h']
    have h30 : rb30.readReg64 r = rb27.readReg64 r := by
      refine (hGpr hpres30 r hr).trans ?_
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [rb29, rb28, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have h27 : rb27.readReg64 r = rb25.readReg64 r := by
      refine (hGpr hpres27 r hr).trans ?_
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [rb26, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have h33 : rb33.readReg64 r = rb30.readReg64 r := by
      have h1 : rb33.readReg64 r = rb31.readReg64 r := by
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [rb33, rb32, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      exact h1.trans (hr31 r)
    rw [h33, h30, h27]
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h25bx
    · exact h25bp
    · exact h25_12
    · exact h25_13
    · exact h25_14
    · exact h25_15
  have hpres33 : SysvPreserved sysv6Cc rb rb33 := by
    refine sysvPreserved_of_same_calleeSaved (by simp only [rb33, readReg64_writeReg64_self, rsp]) ?_
      (hCalleeSaved .rbx (by simp [x86PreservedLocs]))
      (hCalleeSaved .rbp (by simp [x86PreservedLocs]))
      (hCalleeSaved .r12 (by simp [x86PreservedLocs]))
      (hCalleeSaved .r13 (by simp [x86PreservedLocs]))
      (hCalleeSaved .r14 (by simp [x86PreservedLocs]))
      (hCalleeSaved .r15 (by simp [x86PreservedLocs]))
    simp only [rb33, rb32, rflags_df_writeReg64_itw, rflags_df_setRFlags_itw, computeAdd_df_itw, hdf]
  -- Join `.tdata` and zeroed `.tbss` into `[tp - memsz, tp)`
  have hSubTp : tp - BitVec.ofNat 64 memsz = bTls + 0x18#64 := by
    dsimp only [tp, staticTpWithTls, bTls]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hTlsJoin :
      (X86.ptsTo (bTls + 0x18#64) .full tdataBytes ∗
       X86.ptsTo (bTls + 0x18#64 + BitVec.ofNat 64 tdataBytes.length) .full
         (List.replicate (memsz - tdataBytes.length) 0#8)) ⊢
      X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
        (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8) := by
    rw [hSubTp, X86.ptsTo_append (by simp only [List.length_replicate]; omega)]; exact X86.Entails.rfl
  refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.emp ∗ X86.regsOwn rb33 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.fsBaseOwn tp ∗ ErrnoOwn tp ∗
        (X86.ptsTo (bTls + 0x18#64) .full tdataBytes ∗
         X86.ptsTo (bTls + 0x18#64 + BitVec.ofNat 64 tdataBytes.length) .full
           (List.replicate (memsz - tdataBytes.length) 0#8))) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb33)
  refine X86.sepConj_mono (X86.pure_intro hpres33) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hTlsJoin)))))))

/-! ## 6. Post-Loop `PT_TLS` Metadata Computation (`0x86`..`0x154`) -/

private theorem init_tls_wt_after_and
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86PtTlsPlacement pl)
    (auxBase phdrAddr tdataVaddr : BitVec 64) (phnum memsz : Nat)
    (tdataBytes : List (BitVec 8)) (oldFs sysinfoVal : BitVec 64)
    {rb rb17 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {m18b0 m18b1 m18b2 m18b3 m28b0 m28b1 m28b2 m28b3
     l20b0 l20b1 l20b2 l20b3 btb0 btb1 btb2 btb3 l18b0 l18b1 l18b2 l18b3
     cpb0 cpb1 cpb2 cpb3 tpb0 tpb1 tpb2 tpb3 : BitVec 8}
    (hdf : rb.rflags.df = false)
    (hcap : 64 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hAlign2 : ((rb.readReg64 .rsp - 8#64 - 8#64).toNat) % 16 = 8)
    (hfl : tdataBytes.length ≤ memsz) (hm8 : memsz % 8 = 0) (hm70 : memsz ≤ 0x70)
    (hsrcLim : tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64)
    (h17s : rb17.readReg64 .rsi = 0#64)
    (h17d : rb17.readReg64 .rdx = BitVec.ofNat 64 memsz)
    (h17a : rb17.readReg64 .rax = 8#64)
    (h17r9 : rb17.readReg64 .r9 = 0xe7#64)
    (h17sp : rb17.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h17df : rb17.rflags.df = false)
    (h17bx : rb17.readReg64 .rbx = rb.readReg64 .rbx)
    (h17bp : rb17.readReg64 .rbp = rb.readReg64 .rbp)
    (h17_12 : rb17.readReg64 .r12 = rb.readReg64 .r12)
    (h17_13 : rb17.readReg64 .r13 = rb.readReg64 .r13)
    (h17_14 : rb17.readReg64 .r14 = rb.readReg64 .r14)
    (h17_15 : rb17.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtMt18w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xeb) +
      (X86.Obj.word32OfBytesLE [m18b0, m18b1, m18b2, m18b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x18#64)
    (hTgtMt28w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xf2) +
      (X86.Obj.word32OfBytesLE [m28b0, m28b1, m28b2, m28b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x28#64)
    (hTgtLibc20 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x118) +
      (X86.Obj.word32OfBytesLE [l20b0, l20b1, l20b2, l20b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x20#64)
    (hTgtBt : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x11f) +
      (X86.Obj.word32OfBytesLE [btb0, btb1, btb2, btb3] 0).signExtend 64 = pl.atomAddr builtin_tlsAtomId)
    (hTgtLibc18 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x12a) +
      (X86.Obj.word32OfBytesLE [l18b0, l18b1, l18b2, l18b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x18#64)
    (hTgtCopy : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x159) +
      (X86.Obj.word32OfBytesLE [cpb0, cpb1, cpb2, cpb3] 0).signExtend 64 = pl.atomAddr copy_tlsAtomId)
    (hTgtTp : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x161) +
      (X86.Obj.word32OfBytesLE [tpb0, tpb1, tpb2, tpb3] 0).signExtend 64 = pl.atomAddr init_tpAtomId)
    (hce1 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8])
    (hce4 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3])
    (hceb : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3])
    (hcf2 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8])
    (hcf6 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf6#64) [0x77#8, 0x16#8])
    (hc10e : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8])
    (hc111 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3])
    (hc118 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3])
    (hc11f : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x11f#64) [0x48#8, 0x83#8, 0xe6#8, 0xf8#8])
    (hc123 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3])
    (hc12a : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8])
    (hc131 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x131#64) [0x76#8, 0x21#8])
    (hc154 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3])
    (hc159 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x159#64) [0x48#8, 0x89#8, 0xc7#8])
    (hc15c : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3])
    (hc161 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x161#64) [0x85#8, 0xc0#8])
    (hc163 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x163#64) [0x78#8, 0x1f#8])
    (hc165 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc169 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x169#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr init_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let bTls := pl.atomAddr builtin_tlsAtomId
    let mTls := pl.atomAddr main_tlsAtomId
    let tp := staticTpWithTls pl memsz
    X86.Reaches cfg (base + 0xe1#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb17 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full mTls ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
        X86.ptsToU64 mTls .full 0#64 ∗
        X86.ptsToU64 (mTls + 8#64) .full tdataVaddr ∗
        X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length) ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
        X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
        X86.ptsTo (bTls + 0x18#64 + BitVec.ofNat 64 tdataBytes.length) .full
          (List.replicate (memsz - tdataBytes.length) 0#8) ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
          X86.fsBaseOwn tp ∗ ErrnoOwn tp ∗
          X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
            (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8)) := by
  intro cfg base rsp rsp1 bTls mTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  -- 0xe1: add rsi, rdx -> rsi = memsz
  let rb18 := (rb17.writeReg64 .rsi (BitVec.ofNat 64 memsz)).setRFlags
    (computeAdd .Q64 0#64 (BitVec.ofNat 64 memsz) false false).2
  have hse1 : X86.Reaches cfg (base + 0xe1#64)
      (X86.codeAt (base + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8] ∗ X86.regsOwn rb17)
      (fun pc' => ⌜pc' = base + 0xe4#64⌝ ∗ X86.regsOwn rb18) := by
    have h := step_add_reg64_reg64 (cfg := cfg) (pc := base + 0xe1#64) (bs := [0x48#8, 0x01#8, 0xd6#8])
      (dst := .rsi) (src := .rdx) (rb := rb17) (hext _) (by decide) (by decide) rfl
    dsimp only at h; rw [h17s, h17d, h17df, BitVec.zero_add] at h; simpa [rb18, bv64_add_ofNat] using h
  refine step_bind_c hce1 hse1 (by sep_perm) ?_
  -- 0xe4: mov [main_tls + 0x18], rsi; 0xeb: mov [main_tls + 0x28], rsi
  have h18s : rb18.readReg64 .rsi = BitVec.ofNat 64 memsz := by
    simp only [rb18, readReg64_setRFlags_itw, readReg64_writeReg64_self]
  have hse4 : X86.Reaches cfg (base + 0xe4#64)
      (X86.codeAt (base + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3] ∗
        X86.regsOwn rb18 ∗ X86.ptsToU64 (mTls + 0x18#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xeb#64⌝ ∗ X86.regsOwn rb18 ∗
        X86.ptsToU64 (mTls + 0x18#64) .full (BitVec.ofNat 64 memsz)) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0xe4#64)
      (disp := (X86.Obj.word32OfBytesLE [m18b0, m18b1, m18b2, m18b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3]) (src := .rsi) (rb := rb18) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rsi m18b0 m18b1 m18b2 m18b3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h18s, bv64_add_ofNat, hTgtMt18w] at h; exact h
  refine step_bind_c hce4 hse4 (by sep_perm) ?_
  have hseb : X86.Reaches cfg (base + 0xeb#64)
      (X86.codeAt (base + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3] ∗
        X86.regsOwn rb18 ∗ X86.ptsToU64 (mTls + 0x28#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xf2#64⌝ ∗ X86.regsOwn rb18 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz)) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0xeb#64)
      (disp := (X86.Obj.word32OfBytesLE [m28b0, m28b1, m28b2, m28b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3]) (src := .rsi) (rb := rb18) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rsi m28b0 m28b1 m28b2 m28b3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h18s, bv64_add_ofNat, hTgtMt28w] at h; exact h
  refine step_bind_c hceb hseb (by sep_perm) ?_
  -- 0xf2: cmp rax, 7 (`8 > 7`) -> 0xf6: ja 0x10e TAKEN!
  have h18df : rb18.rflags.df = false := by simp only [rb18, rflags_df_setRFlags_itw, computeAdd_df_itw]
  let rb19 := rb18.setRFlags (computeSub .Q64 8#64 7#64 false false).2
  have hsf2 : X86.Reaches cfg (base + 0xf2#64)
      (X86.codeAt (base + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8] ∗ X86.regsOwn rb18)
      (fun pc' => ⌜pc' = base + 0xf6#64⌝ ∗ X86.regsOwn rb19) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0xf2#64) (imm := 7#64)
      (bs := [0x48#8, 0x83#8, 0xf8#8, 0x07#8]) (r := .rax) (rb := rb18)
      (hext _) (by decide) (by decide) rfl
    have h18a : rb18.readReg64 .rax = 8#64 := by
      simp only [rb18, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17a]
    rw [h18a, h18df] at h; simpa [rb19, bv64_add_ofNat] using h
  refine step_bind_c hcf2 hsf2 (by sep_perm) ?_
  have hja19 : evalCond .a rb19.rflags = true := by
    change evalCond .a (computeSub .Q64 8#64 7#64 false false).2 = true
    rw [evalCond_ja_subFlags]; decide
  have hsf6 : X86.Reaches cfg (base + 0xf6#64)
      (X86.codeAt (base + 0xf6#64) [0x77#8, 0x16#8] ∗ X86.regsOwn rb19)
      (fun pc' => ⌜pc' = base + 0x10e#64⌝ ∗ X86.regsOwn rb19) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0xf6#64) (disp := 0x16#64)
      (bs := [0x77#8, 0x16#8]) (cc := .a) (rb := rb19) (hext _) (by decide) (by decide) rfl
    have hpc : base + 0xf6#64 + 2#64 + 0x16#64 = base + 0x10e#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
    simpa [hja19, hpc] using h
  refine step_bind_c hcf6 hsf6 (by sep_perm) ?_
  -- 0x10e: add rsi, r9 -> rsi = memsz + 0xe7
  have h19df : rb19.rflags.df = false := by simp only [rb19, rflags_df_setRFlags_itw, computeSub_df_itw]
  let rb22 := (rb19.writeReg64 .rsi (BitVec.ofNat 64 memsz + 0xe7#64)).setRFlags
    (computeAdd .Q64 (BitVec.ofNat 64 memsz) 0xe7#64 false false).2
  have hs10e : X86.Reaches cfg (base + 0x10e#64)
      (X86.codeAt (base + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8] ∗ X86.regsOwn rb19)
      (fun pc' => ⌜pc' = base + 0x111#64⌝ ∗ X86.regsOwn rb22) := by
    have h := step_add_reg64_reg64 (cfg := cfg) (pc := base + 0x10e#64) (bs := [0x4c#8, 0x01#8, 0xce#8])
      (dst := .rsi) (src := .r9) (rb := rb19) (hext _) (by decide) (by decide) rfl
    have h19s : rb19.readReg64 .rsi = BitVec.ofNat 64 memsz := h18s
    have h19r9 : rb19.readReg64 .r9 = 0xe7#64 := by
      simp only [rb19, rb18, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17r9]
    dsimp only at h; rw [h19s, h19r9, h19df] at h; simpa [rb22, bv64_add_ofNat] using h
  refine step_bind_c hc10e hs10e (by sep_perm) ?_
  -- 0x111: mov [__libc + 0x20], rax (= 8)
  have hs111 : X86.Reaches cfg (base + 0x111#64)
      (X86.codeAt (base + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3] ∗
        X86.regsOwn rb22 ∗ X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x118#64⌝ ∗ X86.regsOwn rb22 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0x111#64)
      (disp := (X86.Obj.word32OfBytesLE [l20b0, l20b1, l20b2, l20b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3]) (src := .rax) (rb := rb22) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rax l20b0 l20b1 l20b2 l20b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h22a : rb22.readReg64 .rax = 8#64 := by
      simp only [rb22, rb19, rb18, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17a]
    rw [h22a, bv64_add_ofNat, hTgtLibc20] at h; exact h
  refine step_bind_c hc111 hs111 (by sep_perm) ?_
  -- 0x118: lea rdi, [builtin_tls]
  let rb23 := rb22.writeReg64 .rdi bTls
  have hs118 : X86.Reaches cfg (base + 0x118#64)
      (X86.codeAt (base + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3] ∗ X86.regsOwn rb22)
      (fun pc' => ⌜pc' = base + 0x11f#64⌝ ∗ X86.regsOwn rb23) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 0x118#64)
      (disp := (X86.Obj.word32OfBytesLE [btb0, btb1, btb2, btb3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3]) (dst := .rdi) (rb := rb22)
      (hext _) (by simp) (by simp) (decode_lea_rdi_rip btb0 btb1 btb2 btb3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtBt] at h; simpa [rb23] using h
  refine step_bind_c hc118 hs118 (by sep_perm) ?_
  -- 0x11f: and rsi, -8 -> rsi = 0xe0 + memsz
  refine step_bind_exists_pure_c hc11f (step_and_reg64_imm (cfg := cfg) (pc := base + 0x11f#64)
    (imm := 0xfffffffffffffff8#64) (bs := [0x48#8, 0x83#8, 0xe6#8, 0xf8#8]) (r := .rsi) (rb := rb23)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb24 hag24 => ?_
  have hr24 : ∀ r, rb24.readReg64 r = (rb23.writeReg64 .rsi (BitVec.ofNat 64 (0xe0 + memsz))).readReg64 r := by
    intro r
    have h := agreeExcept_af_regs hag24 r
    have h23s : rb23.readReg64 .rsi = BitVec.ofNat 64 memsz + 0xe7#64 := by
      simp only [rb23, rb22, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    change rb24.readReg64 r = (rb23.writeReg64 .rsi (rb23.readReg64 .rsi &&& 0xfffffffffffffff8#64)).readReg64 r at h
    rw [h23s, bv64_memsz_add_e7_and_neg8 hm8 hm70] at h; exact h
  have h24df : rb24.rflags.df = false := by
    have h := agreeExcept_af_df hag24
    simp only [rflags_df_setRFlags_itw, computeLogicFlags] at h
    rw [h]; simp only [rb23, rb22, rflags_df_writeReg64_itw, rflags_df_setRFlags_itw, computeAdd_df_itw]
  -- 0x123: mov [__libc + 0x18], rsi (= 0xe0 + memsz)
  have hs123 : X86.Reaches cfg (base + 0x123#64)
      (X86.codeAt (base + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3] ∗
        X86.regsOwn rb24 ∗ X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x12a#64⌝ ∗ X86.regsOwn rb24 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full (BitVec.ofNat 64 (0xe0 + memsz))) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0x123#64)
      (disp := (X86.Obj.word32OfBytesLE [l18b0, l18b1, l18b2, l18b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3]) (src := .rsi) (rb := rb24) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rsi l18b0 l18b1 l18b2 l18b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h24s : rb24.readReg64 .rsi = BitVec.ofNat 64 (0xe0 + memsz) := by rw [hr24 .rsi]; exact readReg64_writeReg64_self _ _ _
    rw [h24s, bv64_add_ofNat, hTgtLibc18] at h; exact h
  rw [bv64_add_ofNat]
  refine step_bind_c hc123 hs123 (by sep_perm) ?_
  -- 0x12a: cmp rsi, 0x150 (`0xe0 + memsz ≤ 0x150`) -> 0x131: jbe 0x154 TAKEN!
  let rb25 := rb24.setRFlags (computeSub .Q64 (BitVec.ofNat 64 (0xe0 + memsz)) 0x150#64 false false).2
  have hs12a : X86.Reaches cfg (base + 0x12a#64)
      (X86.codeAt (base + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb24)
      (fun pc' => ⌜pc' = base + 0x131#64⌝ ∗ X86.regsOwn rb25) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x12a#64) (imm := 0x150#64)
      (bs := [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8]) (r := .rsi) (rb := rb24)
      (hext _) (by decide) (by decide) rfl
    have h24s : rb24.readReg64 .rsi = BitVec.ofNat 64 (0xe0 + memsz) := by rw [hr24 .rsi]; exact readReg64_writeReg64_self _ _ _
    rw [h24s, h24df] at h; simpa [rb25, bv64_add_ofNat] using h
  refine step_bind_c hc12a hs12a (by sep_perm) ?_
  have hjbe25 : evalCond .be rb25.rflags = true := by
    change evalCond .be (computeSub .Q64 (BitVec.ofNat 64 (0xe0 + memsz)) 0x150#64 false false).2 = true
    rw [evalCond_jbe_subFlags, decide_eq_true_iff, BitVec.le_def]
    simp only [BitVec.toNat_ofNat]; omega
  have hs131 : X86.Reaches cfg (base + 0x131#64)
      (X86.codeAt (base + 0x131#64) [0x76#8, 0x21#8] ∗ X86.regsOwn rb25)
      (fun pc' => ⌜pc' = base + 0x154#64⌝ ∗ X86.regsOwn rb25) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x131#64) (disp := 0x21#64)
      (bs := [0x76#8, 0x21#8]) (cc := .be) (rb := rb25) (hext _) (by decide) (by decide) rfl
    have hpc : base + 0x131#64 + 2#64 + 0x21#64 = base + 0x154#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
    simpa [hjbe25, hpc] using h
  refine step_bind_c hc131 hs131 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb25 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full mTls ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full (BitVec.ofNat 64 (0xe0 + memsz)) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
        X86.ptsToU64 mTls .full 0#64 ∗
        X86.ptsToU64 (mTls + 8#64) .full tdataVaddr ∗
        X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length) ∗
        X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz) ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
        X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
        X86.ptsTo (bTls + 0x18#64 + BitVec.ofNat 64 tdataBytes.length) .full
          (List.replicate (memsz - tdataBytes.length) 0#8) ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs) ∗ _))
    (X86.sepConj_elim_left _ _)) ?_
  exact init_tls_wt_tail hpl auxBase phdrAddr tdataVaddr phnum memsz tdataBytes oldFs sysinfoVal
    hdf hcap hcapRsp h264 hAlign2 hfl hm8 hm70 hsrcLim
    (by simp only [rb25, readReg64_setRFlags_itw, hr24, rb23, rb22, rb19, rb18, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17sp])
    (by simp only [rb25, readReg64_setRFlags_itw, hr24, rb23, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]; rfl)
    (by simp only [rb25, rflags_df_setRFlags_itw, computeSub_df_itw])
    (by simp only [rb25, readReg64_setRFlags_itw, hr24, rb23, rb22, rb19, rb18, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17bx])
    (by simp only [rb25, readReg64_setRFlags_itw, hr24, rb23, rb22, rb19, rb18, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17bp])
    (by simp only [rb25, readReg64_setRFlags_itw, hr24, rb23, rb22, rb19, rb18, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17_12])
    (by simp only [rb25, readReg64_setRFlags_itw, hr24, rb23, rb22, rb19, rb18, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17_13])
    (by simp only [rb25, readReg64_setRFlags_itw, hr24, rb23, rb22, rb19, rb18, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17_14])
    (by simp only [rb25, readReg64_setRFlags_itw, hr24, rb23, rb22, rb19, rb18, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h17_15])
    hTgtCopy hTgtTp hc154 hc159 hc15c hc161 hc163 hc165 hc169

private theorem init_tls_wt_after_loop
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86PtTlsPlacement pl)
    (auxBase phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx memsz : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldFs sysinfoVal : BitVec 64)
    {rb rb8 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {mt0 mt1 mt2 mt3 m8b0 m8b1 m8b2 m8b3 m10b0 m10b1 m10b2 m10b3
     l28b0 l28b1 l28b2 l28b3 m20b0 m20b1 m20b2 m20b3 l10b0 l10b1 l10b2 l10b3
     m18b0 m18b1 m18b2 m18b3 m28b0 m28b1 m28b2 m28b3
     l20b0 l20b1 l20b2 l20b3 btb0 btb1 btb2 btb3 l18b0 l18b1 l18b2 l18b3
     cpb0 cpb1 cpb2 cpb3 tpb0 tpb1 tpb2 tpb3 : BitVec 8}
    (hdf : rb.rflags.df = false)
    (hcap : 64 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hAlign2 : ((rb.readReg64 .rsp - 8#64 - 8#64).toNat) % 16 = 8)
    (hpt : HasPtTls phdrBytes phnum phdrAddr tlsIdx tdataVaddr tdataBytes.length memsz)
    (hsrcLim : tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64)
    (h8sp : rb8.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h8df : rb8.rflags.df = false)
    (h8si : rb8.readReg64 .rsi = 0#64)
    (h8r8 : rb8.readReg64 .r8 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx))
    (h8bx : rb8.readReg64 .rbx = rb.readReg64 .rbx)
    (h8bp : rb8.readReg64 .rbp = rb.readReg64 .rbp)
    (h8_12 : rb8.readReg64 .r12 = rb.readReg64 .r12)
    (h8_13 : rb8.readReg64 .r13 = rb.readReg64 .r13)
    (h8_14 : rb8.readReg64 .r14 = rb.readReg64 .r14)
    (h8_15 : rb8.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtMt : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x9e) +
      (X86.Obj.word32OfBytesLE [mt0, mt1, mt2, mt3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId)
    (hTgtMt8 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xa9) +
      (X86.Obj.word32OfBytesLE [m8b0, m8b1, m8b2, m8b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 8#64)
    (hTgtMt10 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xb0) +
      (X86.Obj.word32OfBytesLE [m10b0, m10b1, m10b2, m10b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x10#64)
    (hTgtLibc28 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xbf) +
      (X86.Obj.word32OfBytesLE [l28b0, l28b1, l28b2, l28b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x28#64)
    (hTgtMt20 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xc6) +
      (X86.Obj.word32OfBytesLE [m20b0, m20b1, m20b2, m20b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x20#64)
    (hTgtLibc10 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xcd) +
      (X86.Obj.word32OfBytesLE [l10b0, l10b1, l10b2, l10b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x10#64)
    (hTgtMt18w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xeb) +
      (X86.Obj.word32OfBytesLE [m18b0, m18b1, m18b2, m18b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x18#64)
    (hTgtMt28w : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0xf2) +
      (X86.Obj.word32OfBytesLE [m28b0, m28b1, m28b2, m28b3] 0).signExtend 64 = pl.atomAddr main_tlsAtomId + 0x28#64)
    (hTgtLibc20 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x118) +
      (X86.Obj.word32OfBytesLE [l20b0, l20b1, l20b2, l20b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x20#64)
    (hTgtBt : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x11f) +
      (X86.Obj.word32OfBytesLE [btb0, btb1, btb2, btb3] 0).signExtend 64 = pl.atomAddr builtin_tlsAtomId)
    (hTgtLibc18 : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x12a) +
      (X86.Obj.word32OfBytesLE [l18b0, l18b1, l18b2, l18b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x18#64)
    (hTgtCopy : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x159) +
      (X86.Obj.word32OfBytesLE [cpb0, cpb1, cpb2, cpb3] 0).signExtend 64 = pl.atomAddr copy_tlsAtomId)
    (hTgtTp : (pl.atomAddr init_tlsAtomId + BitVec.ofNat 64 0x161) +
      (X86.Obj.word32OfBytesLE [tpb0, tpb1, tpb2, tpb3] 0).signExtend 64 = pl.atomAddr init_tpAtomId)
    (hc86 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x86#64) [0x4d#8, 0x85#8, 0xc0#8])
    (hc89 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x89#64) [0x0f#8, 0x84#8, 0xdb#8, 0x00#8, 0x00#8, 0x00#8])
    (hc8f : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x8f#64) [0x49#8, 0x8b#8, 0x40#8, 0x20#8])
    (hc93 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x93#64) [0x49#8, 0x03#8, 0x70#8, 0x10#8])
    (hc97 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x97#64) [0x48#8, 0x8d#8, 0x0d#8, mt0, mt1, mt2, mt3])
    (hc9e : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x9e#64) [0x49#8, 0x8b#8, 0x50#8, 0x28#8])
    (hca2 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xa2#64) [0x48#8, 0x89#8, 0x35#8, m8b0, m8b1, m8b2, m8b3])
    (hca9 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xa9#64) [0x48#8, 0x89#8, 0x05#8, m10b0, m10b1, m10b2, m10b3])
    (hcb0 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xb0#64) [0x49#8, 0x8b#8, 0x40#8, 0x30#8])
    (hcb4 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xb4#64) [0x48#8, 0xc7#8, 0x05#8, l28b0, l28b1, l28b2, l28b3, 0x01#8, 0x00#8, 0x00#8, 0x00#8])
    (hcbf : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xbf#64) [0x48#8, 0x89#8, 0x05#8, m20b0, m20b1, m20b2, m20b3])
    (hcc6 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xc6#64) [0x48#8, 0x89#8, 0x0d#8, l10b0, l10b1, l10b2, l10b3])
    (hccd : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xcd#64) [0x48#8, 0x01#8, 0xd6#8])
    (hcd0 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xd0#64) [0x48#8, 0x8d#8, 0x48#8, 0xff#8])
    (hcd4 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xd4#64) [0x4c#8, 0x8d#8, 0x88#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8])
    (hcdb : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xdb#64) [0x48#8, 0xf7#8, 0xde#8])
    (hcde : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xde#64) [0x48#8, 0x21#8, 0xce#8])
    (hce1 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe1#64) [0x48#8, 0x01#8, 0xd6#8])
    (hce4 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3])
    (hceb : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3])
    (hcf2 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf2#64) [0x48#8, 0x83#8, 0xf8#8, 0x07#8])
    (hcf6 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0xf6#64) [0x77#8, 0x16#8])
    (hc10e : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x10e#64) [0x4c#8, 0x01#8, 0xce#8])
    (hc111 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3])
    (hc118 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3])
    (hc11f : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x11f#64) [0x48#8, 0x83#8, 0xe6#8, 0xf8#8])
    (hc123 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3])
    (hc12a : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x12a#64) [0x48#8, 0x81#8, 0xfe#8, 0x50#8, 0x01#8, 0x00#8, 0x00#8])
    (hc131 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x131#64) [0x76#8, 0x21#8])
    (hc154 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3])
    (hc159 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x159#64) [0x48#8, 0x89#8, 0xc7#8])
    (hc15c : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3])
    (hc161 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x161#64) [0x85#8, 0xc0#8])
    (hc163 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x163#64) [0x78#8, 0x1f#8])
    (hc165 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x165#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc169 : X86.codeAt (pl.atomAddr init_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr init_tlsAtomId + 0x169#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr init_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let bTls := pl.atomAddr builtin_tlsAtomId
    let mTls := pl.atomAddr main_tlsAtomId
    let tp := staticTpWithTls pl memsz
    X86.Reaches cfg (base + 0x86#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb8 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsTo phdrAddr .discarded phdrBytes ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 mTls .full 0#64 ∗
        X86.ptsToU64 (mTls + 8#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
        X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
        X86.ptsTo (bTls + 0x18#64 + BitVec.ofNat 64 tdataBytes.length) .full
          (List.replicate (memsz - tdataBytes.length) 0#8) ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
          X86.fsBaseOwn tp ∗ ErrnoOwn tp ∗
          X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
            (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8)) := by
  intro cfg base rsp rsp1 bTls mTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  obtain ⟨_, hphLen, hph264, htlsLt, htlsNe0, _, _, _, _, h10, h20, h28, h30, htAlign, hfl, hm8, hm70⟩ := hpt
  have hph264' : phdrBytes.length ≤ 2 ^ 64 := by omega
  let tlsPhdr := phdrAddr + BitVec.ofNat 64 (56 * tlsIdx)
  -- Extract the 4 persistent u64 fields of `phdr[tlsIdx]` once and drop `phdrBytes`
  have hPhdrFields : X86.ptsTo phdrAddr .discarded phdrBytes ⊢
      (X86.ptsToU64 (tlsPhdr + 0x10#64) .discarded tdataVaddr ∗
       X86.ptsToU64 (tlsPhdr + 0x20#64) .discarded (BitVec.ofNat 64 tdataBytes.length) ∗
       X86.ptsToU64 (tlsPhdr + 0x28#64) .discarded (BitVec.ofNat 64 memsz) ∗
       X86.ptsToU64 (tlsPhdr + 0x30#64) .discarded 8#64) := by
    have ha10 : tlsPhdr + 0x10#64 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx + 0x10) := bv64_add_ofNat phdrAddr (56 * tlsIdx) 0x10
    have ha20 : tlsPhdr + 0x20#64 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx + 0x20) := bv64_add_ofNat phdrAddr (56 * tlsIdx) 0x20
    have ha28 : tlsPhdr + 0x28#64 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx + 0x28) := bv64_add_ofNat phdrAddr (56 * tlsIdx) 0x28
    have ha30 : tlsPhdr + 0x30#64 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx + 0x30) := bv64_add_ofNat phdrAddr (56 * tlsIdx) 0x30
    rw [ha10, ha20, ha28, ha30]
    have hdup : ∀ (P : X86.SepProp) [X86.SepPersistent P], P ⊢ P ∗ P := fun P _ => by
      have h := X86.pers_dup_left P X86.emp
      rw [X86.sepConj_emp] at h
      exact X86.Entails.of_eq h
    refine X86.Entails.trans (hdup (X86.ptsTo phdrAddr .discarded phdrBytes)) ?_
    refine X86.sepConj_mono (ptsTo_u64_of_take8 (by omega) hph264' h10) ?_
    refine X86.Entails.trans (hdup (X86.ptsTo phdrAddr .discarded phdrBytes)) ?_
    refine X86.sepConj_mono (ptsTo_u64_of_take8 (by omega) hph264' h20) ?_
    refine X86.Entails.trans (hdup (X86.ptsTo phdrAddr .discarded phdrBytes)) ?_
    exact X86.sepConj_mono (ptsTo_u64_of_take8 (by omega) hph264' h28) (ptsTo_u64_of_take8 (by omega) hph264' h30)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsTo phdrAddr .discarded phdrBytes ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hPhdrFields) ?_
  -- 0x86: test r8, r8 (r8 = tlsPhdr ≠ 0) -> 0x89: je 0x16a NOT taken
  refine step_bind_exists_pure hc86 (step_test_reg64_self (cfg := cfg) (pc := base + 0x86#64)
    (bs := [0x4d#8, 0x85#8, 0xc0#8]) (r := .r8) (rb := rb8)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb9 hag9 => ?_
  have hr9 : ∀ r, rb9.readReg64 r = rb8.readReg64 r := fun r => agreeExcept_af_regs hag9 r
  have h9df : rb9.rflags.df = false := by
    have h := agreeExcept_af_df hag9; simp only [rflags_df_setRFlags_itw, computeLogicFlags] at h; exact h.trans h8df
  have hje89 : evalCond .e rb9.rflags = false := by
    have hzf := agreeExcept_af_zf hag9; dsimp only [evalCond]; rw [hzf]
    simp only [X86Regs.setRFlags, computeLogicFlags, h8r8, opSizeMask]
    rw [show tlsPhdr &&& 0xffffffffffffffff#64 = tlsPhdr from BitVec.and_allOnes]
    exact beq_eq_false_iff_ne.mpr htlsNe0
  have hs89 : X86.Reaches cfg (base + 0x89#64)
      (X86.codeAt (base + 0x89#64) [0x0f#8, 0x84#8, 0xdb#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb9)
      (fun pc' => ⌜pc' = base + 0x8f#64⌝ ∗ X86.regsOwn rb9) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x89#64) (disp := 0xdb#64)
      (bs := [0x0f#8, 0x84#8, 0xdb#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb9)
      (hext _) (by decide) (by decide) rfl
    simpa [hje89, bv64_add_ofNat] using h
  rw [bv64_add_ofNat]
  refine step_bind_c hc89 hs89 (by sep_perm) ?_
  -- 0x8f: mov rax, [r8 + 0x20] (= filesz)
  let rb10 := rb9.writeReg64 .rax (BitVec.ofNat 64 tdataBytes.length)
  have hs8f : X86.Reaches cfg (base + 0x8f#64)
      (X86.codeAt (base + 0x8f#64) [0x49#8, 0x8b#8, 0x40#8, 0x20#8] ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (tlsPhdr + 0x20#64) .discarded (BitVec.ofNat 64 tdataBytes.length))
      (fun pc' => ⌜pc' = base + 0x93#64⌝ ∗ X86.regsOwn rb10 ∗
        X86.ptsToU64 (tlsPhdr + 0x20#64) .discarded (BitVec.ofNat 64 tdataBytes.length)) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x8f#64) (disp := 0x20#64)
      (bs := [0x49#8, 0x8b#8, 0x40#8, 0x20#8]) (dst := .rax) (base := .r8) (rb := rb9)
      (q := .discarded) (v := BitVec.ofNat 64 tdataBytes.length) (hext _) (by decide) (by decide) rfl
    rw [(hr9 .r8).trans h8r8] at h; simpa [rb10, tlsPhdr, bv64_add_ofNat] using h
  refine step_bind_c hc8f hs8f (by sep_perm) ?_
  -- 0x93: add rsi, [r8 + 0x10] (`rsi := 0 + tdataVaddr = tdataVaddr`)
  let rb11 := (rb10.writeReg64 .rsi tdataVaddr).setRFlags (computeAdd .Q64 0#64 tdataVaddr false false).2
  have hs93 : X86.Reaches cfg (base + 0x93#64)
      (X86.codeAt (base + 0x93#64) [0x49#8, 0x03#8, 0x70#8, 0x10#8] ∗ X86.regsOwn rb10 ∗
        X86.ptsToU64 (tlsPhdr + 0x10#64) .discarded tdataVaddr)
      (fun pc' => ⌜pc' = base + 0x97#64⌝ ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (tlsPhdr + 0x10#64) .discarded tdataVaddr) := by
    have h := step_add_reg64_mem64 (cfg := cfg) (pc := base + 0x93#64) (disp := 0x10#64)
      (bs := [0x49#8, 0x03#8, 0x70#8, 0x10#8]) (dst := .rsi) (base := .r8) (rb := rb10)
      (q := .discarded) (v := tdataVaddr) (hext _) (by decide) (by decide) rfl
    have h10r8 : rb10.readReg64 .r8 = tlsPhdr := by
      simp only [rb10, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .r8).trans h8r8]; rfl
    have h10si : rb10.readReg64 .rsi = 0#64 := by
      simp only [rb10, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .rsi).trans h8si]
    have h10df : rb10.rflags.df = false := h9df
    dsimp only at h; rw [h10r8, h10si, h10df, BitVec.zero_add] at h; simpa [rb11, bv64_add_ofNat] using h
  refine step_bind_c hc93 hs93 (by sep_perm) ?_
  -- 0x97: lea rcx, main_tls(%rip)
  let rb12 := rb11.writeReg64 .rcx mTls
  have hs97 : X86.Reaches cfg (base + 0x97#64)
      (X86.codeAt (base + 0x97#64) [0x48#8, 0x8d#8, 0x0d#8, mt0, mt1, mt2, mt3] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 0x9e#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 0x97#64)
      (disp := (X86.Obj.word32OfBytesLE [mt0, mt1, mt2, mt3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x0d#8, mt0, mt1, mt2, mt3]) (dst := .rcx) (rb := rb11)
      (hext _) (by simp) (by simp) (decode_lea_rcx_rip mt0 mt1 mt2 mt3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtMt] at h; simpa [rb12] using h
  refine step_bind_c hc97 hs97 (by sep_perm) ?_
  -- 0x9e: mov rdx, [r8 + 0x28] (= memsz)
  let rb13 := rb12.writeReg64 .rdx (BitVec.ofNat 64 memsz)
  have hs9e : X86.Reaches cfg (base + 0x9e#64)
      (X86.codeAt (base + 0x9e#64) [0x49#8, 0x8b#8, 0x50#8, 0x28#8] ∗ X86.regsOwn rb12 ∗
        X86.ptsToU64 (tlsPhdr + 0x28#64) .discarded (BitVec.ofNat 64 memsz))
      (fun pc' => ⌜pc' = base + 0xa2#64⌝ ∗ X86.regsOwn rb13 ∗
        X86.ptsToU64 (tlsPhdr + 0x28#64) .discarded (BitVec.ofNat 64 memsz)) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x9e#64) (disp := 0x28#64)
      (bs := [0x49#8, 0x8b#8, 0x50#8, 0x28#8]) (dst := .rdx) (base := .r8) (rb := rb12)
      (q := .discarded) (v := BitVec.ofNat 64 memsz) (hext _) (by decide) (by decide) rfl
    have h12r8 : rb12.readReg64 .r8 = tlsPhdr := by
      simp only [rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .r8).trans h8r8]; rfl
    rw [h12r8] at h; simpa [rb13, bv64_add_ofNat] using h
  refine step_bind_c hc9e hs9e (by sep_perm) ?_
  -- 0xa2: mov [main_tls + 8], rsi (= tdataVaddr)
  have hsa2 : X86.Reaches cfg (base + 0xa2#64)
      (X86.codeAt (base + 0xa2#64) [0x48#8, 0x89#8, 0x35#8, m8b0, m8b1, m8b2, m8b3] ∗
        X86.regsOwn rb13 ∗ X86.ptsToU64 (mTls + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xa9#64⌝ ∗ X86.regsOwn rb13 ∗ X86.ptsToU64 (mTls + 8#64) .full tdataVaddr) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0xa2#64)
      (disp := (X86.Obj.word32OfBytesLE [m8b0, m8b1, m8b2, m8b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x35#8, m8b0, m8b1, m8b2, m8b3]) (src := .rsi) (rb := rb13) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rsi m8b0 m8b1 m8b2 m8b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h13si : rb13.readReg64 .rsi = tdataVaddr := by
      simp only [rb13, rb12, rb11, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h13si, bv64_add_ofNat, hTgtMt8] at h; exact h
  refine step_bind_c hca2 hsa2 (by sep_perm) ?_
  -- 0xa9: mov [main_tls + 0x10], rax (= filesz)
  have hsa9 : X86.Reaches cfg (base + 0xa9#64)
      (X86.codeAt (base + 0xa9#64) [0x48#8, 0x89#8, 0x05#8, m10b0, m10b1, m10b2, m10b3] ∗
        X86.regsOwn rb13 ∗ X86.ptsToU64 (mTls + 0x10#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xb0#64⌝ ∗ X86.regsOwn rb13 ∗
        X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length)) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0xa9#64)
      (disp := (X86.Obj.word32OfBytesLE [m10b0, m10b1, m10b2, m10b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x05#8, m10b0, m10b1, m10b2, m10b3]) (src := .rax) (rb := rb13) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rax m10b0 m10b1 m10b2 m10b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h13ax : rb13.readReg64 .rax = BitVec.ofNat 64 tdataBytes.length := by
      simp only [rb13, rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h13ax, bv64_add_ofNat, hTgtMt10] at h; exact h
  refine step_bind_c hca9 hsa9 (by sep_perm) ?_
  -- 0xb0: mov rax, [r8 + 0x30] (= 8)
  let rb14 := rb13.writeReg64 .rax 8#64
  have hsb0 : X86.Reaches cfg (base + 0xb0#64)
      (X86.codeAt (base + 0xb0#64) [0x49#8, 0x8b#8, 0x40#8, 0x30#8] ∗ X86.regsOwn rb13 ∗
        X86.ptsToU64 (tlsPhdr + 0x30#64) .discarded 8#64)
      (fun pc' => ⌜pc' = base + 0xb4#64⌝ ∗ X86.regsOwn rb14 ∗
        X86.ptsToU64 (tlsPhdr + 0x30#64) .discarded 8#64) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0xb0#64) (disp := 0x30#64)
      (bs := [0x49#8, 0x8b#8, 0x40#8, 0x30#8]) (dst := .rax) (base := .r8) (rb := rb13)
      (q := .discarded) (v := 8#64) (hext _) (by decide) (by decide) rfl
    have h13r8 : rb13.readReg64 .r8 = tlsPhdr := by
      simp only [rb13, rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .r8).trans h8r8]; rfl
    rw [h13r8] at h; simpa [rb14, bv64_add_ofNat] using h
  refine step_bind_c hcb0 hsb0 (by sep_perm) ?_
  -- 0xb4: movq $1, [__libc + 0x28]
  have hsb4 : X86.Reaches cfg (base + 0xb4#64)
      (X86.codeAt (base + 0xb4#64) [0x48#8, 0xc7#8, 0x05#8, l28b0, l28b1, l28b2, l28b3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb14 ∗ X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xbf#64⌝ ∗ X86.regsOwn rb14 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64) := by
    have h := step_mov_mem64_imm_rip_ptsTo (cfg := cfg) (pc := base + 0xb4#64)
      (disp := (X86.Obj.word32OfBytesLE [l28b0, l28b1, l28b2, l28b3] 0).signExtend 64)
      (imm := 1#64) (bs := [0x48#8, 0xc7#8, 0x05#8, l28b0, l28b1, l28b2, l28b3, 0x01#8, 0x00#8, 0x00#8, 0x00#8])
      (rb := rb14) (vOld := 0#64) (hext _) (by simp) (by simp) (decode_mov_rip_imm64_1 l28b0 l28b1 l28b2 l28b3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtLibc28] at h; exact h
  refine step_bind_c hcb4 hsb4 (by sep_perm) ?_
  -- 0xbf: mov [main_tls + 0x20], rax (= 8)
  have hsbf : X86.Reaches cfg (base + 0xbf#64)
      (X86.codeAt (base + 0xbf#64) [0x48#8, 0x89#8, 0x05#8, m20b0, m20b1, m20b2, m20b3] ∗
        X86.regsOwn rb14 ∗ X86.ptsToU64 (mTls + 0x20#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xc6#64⌝ ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 (mTls + 0x20#64) .full 8#64) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0xbf#64)
      (disp := (X86.Obj.word32OfBytesLE [m20b0, m20b1, m20b2, m20b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x05#8, m20b0, m20b1, m20b2, m20b3]) (src := .rax) (rb := rb14) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rax m20b0 m20b1 m20b2 m20b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h14ax : rb14.readReg64 .rax = 8#64 := readReg64_writeReg64_self _ _ _
    rw [h14ax, bv64_add_ofNat, hTgtMt20] at h; exact h
  refine step_bind_c hcbf hsbf (by sep_perm) ?_
  -- 0xc6: mov [__libc + 0x10], rcx (= mTls)
  have hsc6 : X86.Reaches cfg (base + 0xc6#64)
      (X86.codeAt (base + 0xc6#64) [0x48#8, 0x89#8, 0x0d#8, l10b0, l10b1, l10b2, l10b3] ∗
        X86.regsOwn rb14 ∗ X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xcd#64⌝ ∗ X86.regsOwn rb14 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full mTls) := by
    have h := step_mov_mem64_reg64_rip_ptsTo (cfg := cfg) (pc := base + 0xc6#64)
      (disp := (X86.Obj.word32OfBytesLE [l10b0, l10b1, l10b2, l10b3] 0).signExtend 64)
      (bs := [0x48#8, 0x89#8, 0x0d#8, l10b0, l10b1, l10b2, l10b3]) (src := .rcx) (rb := rb14) (vOld := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rip_rcx l10b0 l10b1 l10b2 l10b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h14cx : rb14.readReg64 .rcx = mTls := by
      simp only [rb14, rb13, rb12, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h14cx, bv64_add_ofNat, hTgtLibc10] at h; exact h
  refine step_bind_c hcc6 hsc6 (by sep_perm) ?_
  -- 0xcd: add rsi, rdx -> `rsi = tdataVaddr + memsz`
  have h14df : rb14.rflags.df = false := by
    simp only [rb14, rb13, rb12, rb11, rflags_df_writeReg64_itw, rflags_df_setRFlags_itw, computeAdd_df_itw]
  let endV := tdataVaddr + BitVec.ofNat 64 memsz
  let rb15 := (rb14.writeReg64 .rsi endV).setRFlags (computeAdd .Q64 tdataVaddr (BitVec.ofNat 64 memsz) false false).2
  have hscd : X86.Reaches cfg (base + 0xcd#64)
      (X86.codeAt (base + 0xcd#64) [0x48#8, 0x01#8, 0xd6#8] ∗ X86.regsOwn rb14)
      (fun pc' => ⌜pc' = base + 0xd0#64⌝ ∗ X86.regsOwn rb15) := by
    have h := step_add_reg64_reg64 (cfg := cfg) (pc := base + 0xcd#64) (bs := [0x48#8, 0x01#8, 0xd6#8])
      (dst := .rsi) (src := .rdx) (rb := rb14) (hext _) (by decide) (by decide) rfl
    have h14si : rb14.readReg64 .rsi = tdataVaddr := by
      simp only [rb14, rb13, rb12, rb11, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    have h14dx : rb14.readReg64 .rdx = BitVec.ofNat 64 memsz := by
      simp only [rb14, rb13, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [h14si, h14dx, h14df] at h; simpa [rb15, endV, bv64_add_ofNat] using h
  refine step_bind_c hccd hscd (by sep_perm) ?_
  -- 0xd0: lea rcx, [rax - 1] (= 7)
  let rb15b := rb15.writeReg64 .rcx 7#64
  have hsd0 : X86.Reaches cfg (base + 0xd0#64)
      (X86.codeAt (base + 0xd0#64) [0x48#8, 0x8d#8, 0x48#8, 0xff#8] ∗ X86.regsOwn rb15)
      (fun pc' => ⌜pc' = base + 0xd4#64⌝ ∗ X86.regsOwn rb15b) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0xd0#64) (disp := 0xffffffffffffffff#64)
      (bs := [0x48#8, 0x8d#8, 0x48#8, 0xff#8]) (dst := .rcx) (base := .rax) (rb := rb15)
      (hext _) (by decide) (by decide) rfl
    have h15ax : rb15.readReg64 .rax = 8#64 := by
      simp only [rb15, rb14, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h15ax, show (8#64 : BitVec 64) + 0xffffffffffffffff#64 = 7#64 from rfl] at h
    simpa [rb15b, bv64_add_ofNat] using h
  refine step_bind_c hcd0 hsd0 (by sep_perm) ?_
  -- 0xd4: lea r9, [rax + 0xdf] (= 0xe7)
  let rb15c := rb15b.writeReg64 .r9 0xe7#64
  have hsd4 : X86.Reaches cfg (base + 0xd4#64)
      (X86.codeAt (base + 0xd4#64) [0x4c#8, 0x8d#8, 0x88#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb15b)
      (fun pc' => ⌜pc' = base + 0xdb#64⌝ ∗ X86.regsOwn rb15c) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0xd4#64) (disp := 0xdf#64)
      (bs := [0x4c#8, 0x8d#8, 0x88#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r9) (base := .rax) (rb := rb15b)
      (hext _) (by decide) (by decide) rfl
    have h15bax : rb15b.readReg64 .rax = 8#64 := by
      simp only [rb15b, rb15, rb14, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h15bax, show (8#64 : BitVec 64) + 0xdf#64 = 0xe7#64 from rfl] at h
    simpa [rb15c, bv64_add_ofNat] using h
  refine step_bind_c hcd4 hsd4 (by sep_perm) ?_
  -- 0xdb: neg rsi
  have h15cdf : rb15c.rflags.df = false := by
    simp only [rb15c, rb15b, rb15, rflags_df_writeReg64_itw, rflags_df_setRFlags_itw, computeAdd_df_itw]
  let rb16 := (rb15c.writeReg64 .rsi (0#64 - endV)).setRFlags (computeSub .Q64 0#64 endV false false).2
  have hsdb : X86.Reaches cfg (base + 0xdb#64)
      (X86.codeAt (base + 0xdb#64) [0x48#8, 0xf7#8, 0xde#8] ∗ X86.regsOwn rb15c)
      (fun pc' => ⌜pc' = base + 0xde#64⌝ ∗ X86.regsOwn rb16) := by
    have h := step_neg_reg64 (cfg := cfg) (pc := base + 0xdb#64) (bs := [0x48#8, 0xf7#8, 0xde#8])
      (r := .rsi) (rb := rb15c) (hext _) (by decide) (by decide) rfl
    have h15csi : rb15c.readReg64 .rsi = endV := by
      simp only [rb15c, rb15b, rb15, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [h15csi, h15cdf] at h; simpa [rb16, bv64_add_ofNat] using h
  refine step_bind_c hcdb hsdb (by sep_perm) ?_
  -- 0xde: and rsi, rcx (`(-endV) &&& 7 = 0`)
  refine step_bind_exists_pure_c hcde (step_and_reg64_reg64 (cfg := cfg) (pc := base + 0xde#64)
    (bs := [0x48#8, 0x21#8, 0xce#8]) (dst := .rsi) (src := .rcx) (rb := rb16)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb17 hag17 => ?_
  have hEndV8 : endV.toNat % 8 = 0 := by
    dsimp only [endV]; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hr17 : ∀ r, rb17.readReg64 r = (rb16.writeReg64 .rsi 0#64).readReg64 r := by
    intro r
    have h := agreeExcept_af_regs hag17 r
    have h16si : rb16.readReg64 .rsi = 0#64 - endV := by
      simp only [rb16, readReg64_setRFlags_itw, readReg64_writeReg64_self]
    have h16cx : rb16.readReg64 .rcx = 7#64 := by
      simp only [rb16, rb15c, rb15b, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    change rb17.readReg64 r = (rb16.writeReg64 .rsi (rb16.readReg64 .rsi &&& rb16.readReg64 .rcx)).readReg64 r at h
    rw [h16si, h16cx, bv64_neg_and7_eq_zero endV hEndV8] at h; exact h
  have h17df : rb17.rflags.df = false := by
    have h := agreeExcept_af_df hag17
    simp only [rflags_df_setRFlags_itw, computeLogicFlags] at h
    rw [h]; simp only [rb16, rflags_df_setRFlags_itw, computeSub_df_itw]
  rw [bv64_add_ofNat]
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb17 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full mTls ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
        X86.ptsToU64 mTls .full 0#64 ∗
        X86.ptsToU64 (mTls + 8#64) .full tdataVaddr ∗
        X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length) ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
        X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
        X86.ptsTo (bTls + 0x18#64 + BitVec.ofNat 64 tdataBytes.length) .full
          (List.replicate (memsz - tdataBytes.length) 0#8) ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs) ∗ _))
    (X86.sepConj_elim_left _ _)) ?_
  exact init_tls_wt_after_and hpl auxBase phdrAddr tdataVaddr phnum memsz tdataBytes oldFs sysinfoVal
    hdf hcap hcapRsp h264 hAlign2 hfl hm8 hm70 hsrcLim
    (by rw [hr17 .rsi]; exact readReg64_writeReg64_self _ _ _)
    (by rw [hr17 .rdx]; simp only [rb16, rb15c, rb15b, rb15, rb14, rb13, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true])
    (by rw [hr17 .rax]; simp only [rb16, rb15c, rb15b, rb15, rb14, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true])
    (by rw [hr17 .r9]; simp only [rb16, rb15c, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true])
    (by rw [hr17 .rsp]; simp only [rb16, rb15c, rb15b, rb15, rb14, rb13, rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .rsp).trans h8sp])
    h17df
    (by rw [hr17 .rbx]; simp only [rb16, rb15c, rb15b, rb15, rb14, rb13, rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .rbx).trans h8bx])
    (by rw [hr17 .rbp]; simp only [rb16, rb15c, rb15b, rb15, rb14, rb13, rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .rbp).trans h8bp])
    (by rw [hr17 .r12]; simp only [rb16, rb15c, rb15b, rb15, rb14, rb13, rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .r12).trans h8_12])
    (by rw [hr17 .r13]; simp only [rb16, rb15c, rb15b, rb15, rb14, rb13, rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .r13).trans h8_13])
    (by rw [hr17 .r14]; simp only [rb16, rb15c, rb15b, rb15, rb14, rb13, rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .r14).trans h8_14])
    (by rw [hr17 .r15]; simp only [rb16, rb15c, rb15b, rb15, rb14, rb13, rb12, rb11, rb10, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, (hr9 .r15).trans h8_15])
    hTgtMt18w hTgtMt28w hTgtLibc20 hTgtBt hTgtLibc18 hTgtCopy hTgtTp
    hce1 hce4 hceb hcf2 hcf6 hc10e hc111 hc118 hc11f hc123 hc12a hc131
    hc154 hc159 hc15c hc161 hc163 hc165 hc169

/-! ## 7. Main Proof of `init_tls_with_tls_fnSpecAt` -/

set_option maxHeartbeats 1600000 in
/-- `__init_tls(aux)` (`init_tlsAtom`) on static binaries carrying a single `PT_TLS` segment
    fitting in `builtin_tls`: initializes `main_tls` / `__libc.tls_*`, copies `.tdata` and zeros
    `.tbss` into `[staticTpWithTls pl memsz - memsz, staticTpWithTls pl memsz)`, and installs
    `FS_BASE` and `ErrnoOwn (staticTpWithTls pl memsz)`. -/
theorem init_tls_with_tls_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86PtTlsPlacement pl)
    (auxBase phdrAddr : BitVec 64) (phnum : Nat) (phdrBytes : List (BitVec 8))
    (tlsIdx : Nat) (tdataVaddr : BitVec 64) (tdataBytes : List (BitVec 8)) (memsz : Nat)
    (oldFs sysinfoVal : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault)
      (pl.atomAddr init_tlsAtomId)
      (initTlsWithTlsCodeBundle pl)
      (initTlsWithTlsFnSpec pl auxBase phdrAddr phnum phdrBytes tlsIdx tdataVaddr tdataBytes memsz oldFs sysinfoVal) := by
  intro rb retAddr cap halign hdf hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr init_tlsAtomId
  let rsp := rb.readReg64 .rsp
  let bTls := pl.atomAddr builtin_tlsAtomId
  let mTls := pl.atomAddr main_tlsAtomId
  let tp := staticTpWithTls pl memsz
  dsimp only [initTlsWithTlsCodeBundle, initTlsCodeBundle, initTlsWithTlsFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [show readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] from rfl]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = auxBase ∧
            HasPtTls phdrBytes phnum phdrAddr tlsIdx tdataVaddr tdataBytes.length memsz ∧
            tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hpt, hsrcLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded init_tlsAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 391 := hb.1.trans init_tlsAtom_len_wt
  have hnotTls : ∀ r : RelocSite, notTlsPaired init_tlsAtom.relocs r := fun _ r1 hr1 => by
    rw [init_tlsAtom_relocs_wt] at hr1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  -- Relocations
  have hTgtDssR : (base + BitVec.ofNat 64 0x6e) + (X86.Obj.word32OfBytesLE slice 0x6a).signExtend 64 =
      pl.atomAddr default_stacksizeAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x6a, kind := .pc32, target := .sym "__default_stacksize" false, addend := -4 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.default_stacksize_def 0x6e
    refine h.trans ?_; simp [LinkPlacement.targetBase, hpl.default_stacksize_addr]
  have hTgtDssW : (base + BitVec.ofNat 64 0x84) + (X86.Obj.word32OfBytesLE slice 0x80).signExtend 64 =
      pl.atomAddr default_stacksizeAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x80, kind := .pc32, target := .sym "__default_stacksize" false, addend := -4 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.default_stacksize_def 0x84
    refine h.trans ?_; simp [LinkPlacement.targetBase, hpl.default_stacksize_addr]
  have hTgtMt : (base + BitVec.ofNat 64 0x9e) + (X86.Obj.word32OfBytesLE slice 0x9a).signExtend 64 = mTls := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x9a, kind := .pc32, target := .atom main_tlsAtomId 0, addend := -4 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) rfl 0x9e
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtMt8 : (base + BitVec.ofNat 64 0xa9) + (X86.Obj.word32OfBytesLE slice 0xa5).signExtend 64 = mTls + 8#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xa5, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 4 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) rfl 0xa9
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtMt10 : (base + BitVec.ofNat 64 0xb0) + (X86.Obj.word32OfBytesLE slice 0xac).signExtend 64 = mTls + 0x10#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xac, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 12 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) rfl 0xb0
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtLibc28 : (base + BitVec.ofNat 64 0xbf) + (X86.Obj.word32OfBytesLE slice 0xb7).signExtend 64 =
      pl.symAddr "__libc" + 0x28#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xb7, kind := .pc32, target := .sym "__libc" false, addend := 32 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0xbf
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtMt20 : (base + BitVec.ofNat 64 0xc6) + (X86.Obj.word32OfBytesLE slice 0xc2).signExtend 64 = mTls + 0x20#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xc2, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 28 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) rfl 0xc6
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtLibc10 : (base + BitVec.ofNat 64 0xcd) + (X86.Obj.word32OfBytesLE slice 0xc9).signExtend 64 =
      pl.symAddr "__libc" + 0x10#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xc9, kind := .pc32, target := .sym "__libc" false, addend := 12 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0xcd
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtMt18w : (base + BitVec.ofNat 64 0xeb) + (X86.Obj.word32OfBytesLE slice 0xe7).signExtend 64 = mTls + 0x18#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xe7, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 20 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) rfl 0xeb
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtMt28w : (base + BitVec.ofNat 64 0xf2) + (X86.Obj.word32OfBytesLE slice 0xee).signExtend 64 = mTls + 0x28#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xee, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 36 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) rfl 0xf2
    refine h.trans ?_; simp [LinkPlacement.targetBase, mTls]
  have hTgtLibc20 : (base + BitVec.ofNat 64 0x118) + (X86.Obj.word32OfBytesLE slice 0x114).signExtend 64 =
      pl.symAddr "__libc" + 0x20#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x114, kind := .pc32, target := .sym "__libc" false, addend := 28 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x118
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtBt : (base + BitVec.ofNat 64 0x11f) + (X86.Obj.word32OfBytesLE slice 0x11b).signExtend 64 = bTls := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x11b, kind := .pc32, target := .atom builtin_tlsAtomId 0, addend := -4 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) rfl 0x11f
    refine h.trans ?_; simp [LinkPlacement.targetBase, bTls]
  have hTgtLibc18 : (base + BitVec.ofNat 64 0x12a) + (X86.Obj.word32OfBytesLE slice 0x126).signExtend 64 =
      pl.symAddr "__libc" + 0x18#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x126, kind := .pc32, target := .sym "__libc" false, addend := 20 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x12a
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtCopy : (base + BitVec.ofNat 64 0x159) + (X86.Obj.word32OfBytesLE slice 0x155).signExtend 64 =
      pl.atomAddr copy_tlsAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x155, kind := .plt32, target := .sym "__copy_tls" false, addend := -4 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inr rfl) (hnotTls _) hpl.copy_tls_def 0x159
    refine h.trans ?_; simp [LinkPlacement.targetBase, hpl.copy_tls_addr]
  have hTgtTp : (base + BitVec.ofNat 64 0x161) + (X86.Obj.word32OfBytesLE slice 0x15d).signExtend 64 =
      pl.atomAddr init_tpAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x15d, kind := .plt32, target := .sym "__init_tp" false, addend := -4 })
      (by rw [init_tlsAtom_relocs_wt]; simp) (Or.inr rfl) (hnotTls _) hpl.init_tp_def 0x161
    refine h.trans ?_; simp [LinkPlacement.targetBase, hpl.init_tp_addr]
  obtain ⟨r9b0, r9b1, r9b2, r9b3, hR9Bs, hR9W⟩ := slice_word32_take4 (slice := slice) (off := 0x6a) (by omega)
  obtain ⟨edb0, edb1, edb2, edb3, hEdBs, hEdW⟩ := slice_word32_take4 (slice := slice) (off := 0x80) (by omega)
  obtain ⟨mt0, mt1, mt2, mt3, hMtBs, hMtW⟩ := slice_word32_take4 (slice := slice) (off := 0x9a) (by omega)
  obtain ⟨m8b0, m8b1, m8b2, m8b3, hM8Bs, hM8W⟩ := slice_word32_take4 (slice := slice) (off := 0xa5) (by omega)
  obtain ⟨m10b0, m10b1, m10b2, m10b3, hM10Bs, hM10W⟩ := slice_word32_take4 (slice := slice) (off := 0xac) (by omega)
  obtain ⟨l28b0, l28b1, l28b2, l28b3, hL28Bs, hL28W⟩ := slice_word32_take4 (slice := slice) (off := 0xb7) (by omega)
  obtain ⟨m20b0, m20b1, m20b2, m20b3, hM20Bs, hM20W⟩ := slice_word32_take4 (slice := slice) (off := 0xc2) (by omega)
  obtain ⟨l10b0, l10b1, l10b2, l10b3, hL10Bs, hL10W⟩ := slice_word32_take4 (slice := slice) (off := 0xc9) (by omega)
  obtain ⟨m18b0, m18b1, m18b2, m18b3, hM18Bs, hM18W⟩ := slice_word32_take4 (slice := slice) (off := 0xe7) (by omega)
  obtain ⟨m28b0, m28b1, m28b2, m28b3, hM28Bs, hM28W⟩ := slice_word32_take4 (slice := slice) (off := 0xee) (by omega)
  obtain ⟨l20b0, l20b1, l20b2, l20b3, hL20Bs, hL20W⟩ := slice_word32_take4 (slice := slice) (off := 0x114) (by omega)
  obtain ⟨btb0, btb1, btb2, btb3, hBtBs, hBtW⟩ := slice_word32_take4 (slice := slice) (off := 0x11b) (by omega)
  obtain ⟨l18b0, l18b1, l18b2, l18b3, hL18Bs, hL18W⟩ := slice_word32_take4 (slice := slice) (off := 0x126) (by omega)
  obtain ⟨cpb0, cpb1, cpb2, cpb3, hCpBs, hCpW⟩ := slice_word32_take4 (slice := slice) (off := 0x155) (by omega)
  obtain ⟨tpb0, tpb1, tpb2, tpb3, hTpBs, hTpW⟩ := slice_word32_take4 (slice := slice) (off := 0x15d) (by omega)
  -- Relocated code slices
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x08#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0x0) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) rfl (by rw [← hb.1]; omega) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc67 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x67#64) [0x44#8, 0x8b#8, 0x0d#8, r9b0, r9b1, r9b2, r9b3] := by
    have h := codeAt_atom_subslice hreal (off := 0x67) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x67 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x67) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x67).take 3 = [0x44#8, 0x8b#8, 0x0d#8] from rfl] at hp
    rw [hsp, hp, hR9Bs] at h; exact h
  have hc7e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7e#64) [0x89#8, 0x15#8, edb0, edb1, edb2, edb3] := by
    have h := codeAt_atom_subslice hreal (off := 0x7e) (len := 6) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x7e 2 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x7e) (len := 2) rfl
    rw [show (init_tlsAtom.bytes.drop 0x7e).take 2 = [0x89#8, 0x15#8] from rfl] at hp
    rw [hsp, hp, hEdBs] at h; exact h
  have hc97 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x97#64) [0x48#8, 0x8d#8, 0x0d#8, mt0, mt1, mt2, mt3] := by
    have h := codeAt_atom_subslice hreal (off := 0x97) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x97 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x97) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x97).take 3 = [0x48#8, 0x8d#8, 0x0d#8] from rfl] at hp
    rw [hsp, hp, hMtBs] at h; exact h
  have hca2 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa2#64) [0x48#8, 0x89#8, 0x35#8, m8b0, m8b1, m8b2, m8b3] := by
    have h := codeAt_atom_subslice hreal (off := 0xa2) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0xa2 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xa2) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0xa2).take 3 = [0x48#8, 0x89#8, 0x35#8] from rfl] at hp
    rw [hsp, hp, hM8Bs] at h; exact h
  have hca9 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa9#64) [0x48#8, 0x89#8, 0x05#8, m10b0, m10b1, m10b2, m10b3] := by
    have h := codeAt_atom_subslice hreal (off := 0xa9) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0xa9 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xa9) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0xa9).take 3 = [0x48#8, 0x89#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hM10Bs] at h; exact h
  have hcb4 : X86.codeAt base slice ⊢
      X86.codeAt (base + 0xb4#64) [0x48#8, 0xc7#8, 0x05#8, l28b0, l28b1, l28b2, l28b3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] := by
    have h := codeAt_atom_subslice hreal (off := 0xb4) (len := 11) (by rw [← hb.1]; omega)
    have hsp1 := list_take_split slice 0xb4 3 8
    have hsp2 := list_take_split slice 0xb7 4 4
    have hp1 := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xb4) (len := 3) rfl
    have hp2 := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xbb) (len := 4) rfl
    rw [show (init_tlsAtom.bytes.drop 0xb4).take 3 = [0x48#8, 0xc7#8, 0x05#8] from rfl] at hp1
    rw [show (init_tlsAtom.bytes.drop 0xbb).take 4 = [0x01#8, 0x00#8, 0x00#8, 0x00#8] from rfl] at hp2
    rw [hsp1, hsp2, hp1, hL28Bs, hp2] at h; exact h
  have hcbf : X86.codeAt base slice ⊢ X86.codeAt (base + 0xbf#64) [0x48#8, 0x89#8, 0x05#8, m20b0, m20b1, m20b2, m20b3] := by
    have h := codeAt_atom_subslice hreal (off := 0xbf) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0xbf 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xbf) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0xbf).take 3 = [0x48#8, 0x89#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hM20Bs] at h; exact h
  have hcc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc6#64) [0x48#8, 0x89#8, 0x0d#8, l10b0, l10b1, l10b2, l10b3] := by
    have h := codeAt_atom_subslice hreal (off := 0xc6) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0xc6 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xc6) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0xc6).take 3 = [0x48#8, 0x89#8, 0x0d#8] from rfl] at hp
    rw [hsp, hp, hL10Bs] at h; exact h
  have hce4 : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe4#64) [0x48#8, 0x89#8, 0x35#8, m18b0, m18b1, m18b2, m18b3] := by
    have h := codeAt_atom_subslice hreal (off := 0xe4) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0xe4 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xe4) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0xe4).take 3 = [0x48#8, 0x89#8, 0x35#8] from rfl] at hp
    rw [hsp, hp, hM18Bs] at h; exact h
  have hceb : X86.codeAt base slice ⊢ X86.codeAt (base + 0xeb#64) [0x48#8, 0x89#8, 0x35#8, m28b0, m28b1, m28b2, m28b3] := by
    have h := codeAt_atom_subslice hreal (off := 0xeb) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0xeb 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xeb) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0xeb).take 3 = [0x48#8, 0x89#8, 0x35#8] from rfl] at hp
    rw [hsp, hp, hM28Bs] at h; exact h
  have hc111 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x111#64) [0x48#8, 0x89#8, 0x05#8, l20b0, l20b1, l20b2, l20b3] := by
    have h := codeAt_atom_subslice hreal (off := 0x111) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x111 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x111) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x111).take 3 = [0x48#8, 0x89#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hL20Bs] at h; exact h
  have hc118 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x118#64) [0x48#8, 0x8d#8, 0x3d#8, btb0, btb1, btb2, btb3] := by
    have h := codeAt_atom_subslice hreal (off := 0x118) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x118 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x118) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x118).take 3 = [0x48#8, 0x8d#8, 0x3d#8] from rfl] at hp
    rw [hsp, hp, hBtBs] at h; exact h
  have hc123 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x123#64) [0x48#8, 0x89#8, 0x35#8, l18b0, l18b1, l18b2, l18b3] := by
    have h := codeAt_atom_subslice hreal (off := 0x123) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x123 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x123) (len := 3) rfl
    rw [show (init_tlsAtom.bytes.drop 0x123).take 3 = [0x48#8, 0x89#8, 0x35#8] from rfl] at hp
    rw [hsp, hp, hL18Bs] at h; exact h
  have hc154 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x154#64) [0xe8#8, cpb0, cpb1, cpb2, cpb3] := by
    have h := codeAt_atom_subslice hreal (off := 0x154) (len := 5) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x154 1 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x154) (len := 1) rfl
    rw [show (init_tlsAtom.bytes.drop 0x154).take 1 = [0xe8#8] from rfl] at hp
    rw [hsp, hp, hCpBs] at h; exact h
  have hc15c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x15c#64) [0xe8#8, tpb0, tpb1, tpb2, tpb3] := by
    have h := codeAt_atom_subslice hreal (off := 0x15c) (len := 5) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x15c 1 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x15c) (len := 1) rfl
    rw [show (init_tlsAtom.bytes.drop 0x15c).take 1 = [0xe8#8] from rfl] at hp
    rw [hsp, hp, hTpBs] at h; exact h
  -- Unpack data atoms (`default_stacksize`, `main_tls`, `builtin_tls`, `__libc+0x10..0x30`)
  have hDssInit : RWDataAtomInit default_stacksizeAtom pl ⊢
      X86.ptsToU32 (pl.atomAddr default_stacksizeAtomId) .full 0x20000#32 := by
    refine X86.sepExists_elim fun s => X86.pure_sepConj_elim_left fun hr => ?_
    rw [X86.ObjLink.dataAtomRealizesSlice_noRelocs_eq hr rfl rfl]
    exact X86.Entails.rfl
  have hMainTlsInit : BssDataAtomInit main_tlsAtom pl ⊢
      (X86.ptsToU64 mTls .full 0#64 ∗ X86.ptsToU64 (mTls + 8#64) .full 0#64 ∗
       X86.ptsToU64 (mTls + 0x10#64) .full 0#64 ∗ X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗ X86.ptsToU64 (mTls + 0x28#64) .full 0#64) :=
    X86.Entails.trans bssDataAtomInit_ptsTo (main_tls_split_all mTls)
  have hBuiltinTlsInit : BssDataAtomInit builtin_tlsAtom pl ⊢
      (X86.ptsToU64 bTls .full 0#64 ∗ X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
       X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
       X86.ptsTo (bTls + 0x18#64 + BitVec.ofNat 64 tdataBytes.length) .full
         (List.replicate (memsz - tdataBytes.length) 0#8) ∗
       X86.ptsToU64 tp .full 0#64 ∗ X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
       X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8)) :=
    X86.Entails.trans bssDataAtomInit_ptsTo (builtin_tls_split_wt bTls hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (RWDataAtomInit default_stacksizeAtom pl ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hDssInit) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (BssDataAtomInit main_tlsAtom pl ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hMainTlsInit) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (BssDataAtomInit builtin_tlsAtom pl ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hBuiltinTlsInit) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsTo (pl.symAddr "__libc" + 0x10#64) .full (List.replicate 0x20 0#8) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (libc_tls_fields_split_wt (pl.symAddr "__libc"))) ?_
  -- Split 8-byte stack slot at `rsp1`
  let rsp1 := rsp - 8#64
  have hAlign2 : ((rsp - 8#64 - 8#64).toNat) % 16 = 8 := by
    have ha : rsp.toNat % 16 = 8 := halign
    have hcapRsp' : cap ≤ rsp.toNat := hcapRsp
    have heq : rsp - 8#64 - 8#64 = rsp - 16#64 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [heq, bv64_toNat_sub_of_le (by omega)]; omega
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  -- 0x00..0x1c: prologue
  let rb1 := (rb.writeReg64 .rsp rsp1).setRFlags (computeSub .Q64 rsp 8#64 false false).2
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb) (hext _) (by decide) (by decide) rfl
    rw [hdf] at h; simpa [rb1, rsp1, rsp] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .r10 phdrAddr
  have hs4 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x4c#8, 0x8b#8, 0x57#8, 0x18#8] ∗ X86.regsOwn rb1 ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 4#64) (disp := 0x18#64)
      (bs := [0x4c#8, 0x8b#8, 0x57#8, 0x18#8]) (dst := .r10) (base := .rdi) (rb := rb1)
      (q := .full) (v := phdrAddr) (hext _) (by decide) (by decide) rfl
    have h1di : rb1.readReg64 .rdi = auxBase := by
      simp only [rb1, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrdi]
    dsimp only at h; rw [h1di] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind_c (codeAt_atom_noReloc_eq hreal (off := 0x4) (len := 4) rfl (by rw [← hb.1]; omega) rfl) hs4 (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rcx (BitVec.ofNat 64 phnum)
  have hs8 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0x48#8, 0x8b#8, 0x4f#8, 0x28#8] ∗ X86.regsOwn rb2 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum))
      (fun pc' => ⌜pc' = base + 0xc#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum)) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 8#64) (disp := 0x28#64)
      (bs := [0x48#8, 0x8b#8, 0x4f#8, 0x28#8]) (dst := .rcx) (base := .rdi) (rb := rb2)
      (q := .full) (v := BitVec.ofNat 64 phnum) (hext _) (by decide) (by decide) rfl
    have h2di : rb2.readReg64 .rdi = auxBase := by
      simp only [rb2, rb1, readReg64_setRFlags_itw, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrdi]
    dsimp only at h; rw [h2di] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind_c (codeAt_atom_noReloc_eq hreal (off := 0x8) (len := 4) rfl (by rw [← hb.1]; omega) rfl) hs8 (by sep_perm) ?_
  refine step_bind_exists_pure_c (codeAt_atom_noReloc_eq hreal (off := 0xc) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (step_xor_reg32_self (cfg := cfg) (pc := base + 0xc#64) (bs := [0x31#8, 0xf6#8]) (r := .rsi) (rb := rb3)
      (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb4 hag4 => ?_
  have hr4 : ∀ r, rb4.readReg64 r = (rb3.writeReg64 .rsi 0#64).readReg64 r := fun r => agreeExcept_af_regs hag4 r
  have h4df : rb4.rflags.df = false := by
    have h := agreeExcept_af_df hag4
    simp only [rflags_df_setRFlags_itw, computeLogicFlags, rb3, rb2, rb1, rflags_df_writeReg64_itw, computeSub_df_itw] at h; exact h
  rw [bv64_add_ofNat]
  refine step_bind_exists_pure_c (codeAt_atom_noReloc_eq hreal (off := 0xe) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (step_xor_reg32_self (cfg := cfg) (pc := base + 0xe#64) (bs := [0x45#8, 0x31#8, 0xc0#8]) (r := .r8) (rb := rb4)
      (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb5 hag5 => ?_
  have hr5 : ∀ r, rb5.readReg64 r = (rb4.writeReg64 .r8 0#64).readReg64 r := fun r => agreeExcept_af_regs hag5 r
  have h5df : rb5.rflags.df = false := by
    have h := agreeExcept_af_df hag5; simp only [rflags_df_setRFlags_itw, computeLogicFlags] at h; exact h.trans h4df
  rw [bv64_add_ofNat]
  let rb6 := rb5.writeReg64 .r11 0x800000#64
  have hs11 : X86.Reaches cfg (base + 0x11#64)
      (X86.codeAt (base + 0x11#64) [0x41#8, 0xbb#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 0x17#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x11#64) (imm := 0x800000#64)
      (bs := [0x41#8, 0xbb#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8]) (dst := .r11) (rb := rb5)
      (hext _) (by decide) (by decide) rfl
    simpa [rb6, bv64_add_ofNat] using h
  refine step_bind_c (codeAt_atom_noReloc_eq hreal (off := 0x11) (len := 6) rfl (by rw [← hb.1]; omega) rfl) hs11 (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rax phdrAddr
  have hs17 : X86.Reaches cfg (base + 0x17#64)
      (X86.codeAt (base + 0x17#64) [0x4c#8, 0x89#8, 0xd0#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 0x1a#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x17#64) (bs := [0x4c#8, 0x89#8, 0xd0#8])
      (dst := .rax) (src := .r10) (rb := rb6) (hext _) (by decide) (by decide) rfl
    have h6_10 : rb6.readReg64 .r10 = phdrAddr := by
      simp only [rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, readReg64_writeReg64_self]
    rw [h6_10] at h; simpa [rb7, bv64_add_ofNat] using h
  refine step_bind_c (codeAt_atom_noReloc_eq hreal (off := 0x17) (len := 3) rfl (by rw [← hb.1]; omega) rfl) hs17 (by sep_perm) ?_
  have hs1a : X86.Reaches cfg (base + 0x1a#64)
      (X86.codeAt (base + 0x1a#64) [0xeb#8, 0x19#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x35#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 0x1a#64) (disp := 0x19#64)
      (bs := [0xeb#8, 0x19#8]) (rb := rb7) (hext _) (by decide) (by decide) rfl
    have hpc : base + 0x1a#64 + 2#64 + 0x19#64 = base + 0x35#64 := by rw [bv64_add_ofNat, bv64_add_ofNat]
    simpa [hpc] using h
  refine step_bind_c (codeAt_atom_noReloc_eq hreal (off := 0x1a) (len := 2) rfl (by rw [← hb.1]; omega) rfl) hs1a (by sep_perm) ?_
  -- 0x35..0x86: program-header scan loop
  have hLoop := phdr_loop_pt_tls (cfg := cfg) (base := base) (phdrAddr := phdrAddr) (auxBase := auxBase)
    (dssAddr := pl.atomAddr default_stacksizeAtomId) (tdataVaddr := tdataVaddr) (slice := slice)
    (phdrBytes := phdrBytes) (phnum := phnum) (tlsIdx := tlsIdx) (filesz := tdataBytes.length) (memsz := memsz)
    hext hpt (by rw [hR9W]; exact hTgtDssR) (by rw [hEdW]; exact hTgtDssW)
    (codeAt_atom_noReloc_eq hreal (off := 0x1c) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x1f) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x23) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x25) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x28) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x2a) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x2d) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x31) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x35) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x38) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x3a) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x3c) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x3f) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x41) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x44) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x5b) (len := 6) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x61) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x63) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    hc67
    (codeAt_atom_noReloc_eq hreal (off := 0x6e) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x71) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x73) (len := 7) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x7a) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    hc7e
    (codeAt_atom_noReloc_eq hreal (off := 0x84) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    phnum rb7 0x20000#32 (Nat.le_refl _)
    (by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, readReg64_writeReg64_self])
    (by simp only [rb7, readReg64_writeReg64_self, Nat.sub_self, Nat.mul_zero, BitVec.add_zero])
    (by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_itw, hrdi])
    (by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, readReg64_writeReg64_self])
    (by simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, readReg64_writeReg64_self])
    (by simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, readReg64_writeReg64_self])
    (by simp only [rb7, rb6, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true])
  refine dup_pers_pre (Q := X86.codeAt base slice) (by sep_perm) ?_
  refine dup_pers_pre (Q := X86.ptsTo phdrAddr .discarded phdrBytes) (by sep_perm) ?_
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hLoop)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb8 => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun _dssOut => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨h8sp, h8df, h8bx, h8bp, h8_12, h8_13, h8_14, h8_15, h8si, h8r8⟩ => ?_
  have h7sp : rb7.readReg64 .rsp = rsp1 := by
    simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_itw, readReg64_writeReg64_self]
  have h7df : rb7.rflags.df = false := h5df
  have h7bx : rb7.readReg64 .rbx = rb.readReg64 .rbx := by
    simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_itw]
  have h7bp : rb7.readReg64 .rbp = rb.readReg64 .rbp := by
    simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_itw]
  have h7_12 : rb7.readReg64 .r12 = rb.readReg64 .r12 := by
    simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_itw]
  have h7_13 : rb7.readReg64 .r13 = rb.readReg64 .r13 := by
    simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_itw]
  have h7_14 : rb7.readReg64 .r14 = rb.readReg64 .r14 := by
    simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_itw]
  have h7_15 : rb7.readReg64 .r15 = rb.readReg64 .r15 := by
    simp only [rb7, rb6, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr5, hr4, rb3, rb2, rb1, readReg64_setRFlags_itw]
  -- 0x86..0x169: `PT_TLS` setup, `__copy_tls`, `__init_tp`, `ret`
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb8 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToUninit rsp1 8 ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.ptsToU64 (auxBase + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxBase + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxBase + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.ptsTo phdrAddr .discarded phdrBytes ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 mTls .full 0#64 ∗
        X86.ptsToU64 (mTls + 8#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x18#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x20#64) .full 0#64 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
        X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
        X86.ptsTo (bTls + 0x18#64 + BitVec.ofNat 64 tdataBytes.length) .full
          (List.replicate (memsz - tdataBytes.length) 0#8) ∗
        X86.ptsToU64 tp .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗
        X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs) ∗ _))
    (X86.sepConj_elim_left _ _)) ?_
  exact init_tls_wt_after_loop hpl auxBase phdrAddr tdataVaddr phnum tlsIdx memsz phdrBytes tdataBytes oldFs sysinfoVal
    hdf hcap hcapRsp h264 hAlign2 hpt hsrcLim
    (h8sp.trans h7sp) (h8df.trans h7df) h8si h8r8
    (h8bx.trans h7bx) (h8bp.trans h7bp) (h8_12.trans h7_12) (h8_13.trans h7_13) (h8_14.trans h7_14) (h8_15.trans h7_15)
    (by rw [hMtW]; exact hTgtMt) (by rw [hM8W]; exact hTgtMt8) (by rw [hM10W]; exact hTgtMt10)
    (by rw [hL28W]; exact hTgtLibc28) (by rw [hM20W]; exact hTgtMt20) (by rw [hL10W]; exact hTgtLibc10)
    (by rw [hM18W]; exact hTgtMt18w) (by rw [hM28W]; exact hTgtMt28w)
    (by rw [hL20W]; exact hTgtLibc20) (by rw [hBtW]; exact hTgtBt) (by rw [hL18W]; exact hTgtLibc18)
    (by rw [hCpW]; exact hTgtCopy) (by rw [hTpW]; exact hTgtTp)
    (codeAt_atom_noReloc_eq hreal (off := 0x86) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x89) (len := 6) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x8f) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x93) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    hc97
    (codeAt_atom_noReloc_eq hreal (off := 0x9e) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    hca2 hca9
    (codeAt_atom_noReloc_eq hreal (off := 0xb0) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    hcb4 hcbf hcc6
    (codeAt_atom_noReloc_eq hreal (off := 0xcd) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0xd0) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0xd4) (len := 7) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0xdb) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0xde) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0xe1) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    hce4 hceb
    (codeAt_atom_noReloc_eq hreal (off := 0xf2) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0xf6) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x10e) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    hc111 hc118
    (codeAt_atom_noReloc_eq hreal (off := 0x11f) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    hc123
    (codeAt_atom_noReloc_eq hreal (off := 0x12a) (len := 7) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x131) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    hc154
    (codeAt_atom_noReloc_eq hreal (off := 0x159) (len := 3) rfl (by rw [← hb.1]; omega) rfl)
    hc15c
    (codeAt_atom_noReloc_eq hreal (off := 0x161) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x163) (len := 2) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x165) (len := 4) rfl (by rw [← hb.1]; omega) rfl)
    (codeAt_atom_noReloc_eq hreal (off := 0x169) (len := 1) rfl (by rw [← hb.1]; omega) rfl)

end VerifiedLibraries.MuslRustX86

end
