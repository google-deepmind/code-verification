/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
import ProofLib.Arm64.Effects.SubroutineCt
import ProofLib.Arm64.Effects.SubroutineCtAlloc
import ProofLib.Arm64.Effects.SubroutineCtDeclass
import ProofLib.Arm64.Effects.Tactics
import ProofLib.Arm64.Process.FastElf
import ProofLib.Arm64.Sep.Tactics

/-!
# Real Compiled AArch64 Cryptographic Constant-Time Acid Tests (`ProofLib.Testing.Effects.CryptoAcidTestCt`)

End-to-end functional correctness and constant-time proofs directly over the SHA-256-pinned
Clang `-O2` compiled AArch64 ELF64 binary `Fixtures/crypto_acid_arm64.elf` (built from portable
C source `Fixtures/crypto_acid.c` via `Fixtures/rebuild_crypto_acid.sh`):
1. **`chacha20_quarter_round`** (`0x201120`, 17 insns): RFC 8439 §2.1 ChaCha20 quarter round —
   strict `Specs.Dsl.ComputesCT (.armFeatDit .callerEnabled) .noSyscalls` and
   `ElfLib.computesCt ... "chacha20_quarter_round"`.
2. **`chacha20_qr_self_dit`** (`0x201204`, 18 insns): `MSR DIT, #1` + ChaCha20 quarter round —
   strict `Specs.Dsl.ComputesCT (.armFeatDit .selfEnabled) .noSyscalls` and
   `ElfLib.computesCt ... "chacha20_qr_self_dit"`.
3. **`chacha20_xor_stream`** (`0x201164`, 8 insns): arbitrary public-length stream XOR —
   strict `Specs.Dsl.ComputesCT (.armFeatDit .callerEnabled) .noSyscalls` and
   `ElfLib.computesCt ... "chacha20_xor_stream"`.
4. **`aead_open`** (`0x201184`, 25 insns): constant-time 16-byte AEAD tag verification hardened
   with a compiler value barrier + single-`.branch` verdict cut (`0x2011a8`) decrypting or
   zeroizing arbitrary-length output — `Specs.Dsl.ComputesCTDeclass (.armFeatDit .callerEnabled)
   .noSyscalls` and `ElfLib.computesCtDeclass ... "aead_open"`.
5. **`chacha20_qr_alloc_scratch`** (`0x20124c`, 38 insns): non-fixed `SYS_mmap(4096)` scratch
   page + ChaCha20 quarter round + scratch zeroization + `SYS_munmap(4096)` —
   `Specs.Dsl.ComputesCT (.armFeatDit .callerEnabled) EnvModel.linuxAlloc` via
   `ProofLib.Effects.SubroutineCtAlloc`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.CryptoAcidTestCt

open Arm64 Arm64.Process AtomSep AtomSep.Effects AtomSep.DslBridge AtomSep.Process Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. SHA-256-Pinned ELF64 Binary & Kernel-Verified Symbol/Segment Checks -/

/-- Deterministically compiled Clang `-O2` AArch64 static `ET_EXEC` ELF64 binary for `crypto_acid.c`. -/
@[expose] def cryptoAcidArm64Bytes : List (BitVec 8) :=
  file_bytes% "Fixtures/crypto_acid_arm64.elf"
    sha256 "378df23015787092cd4a6f90a01a09af358e7ffc174f617a84c2edc571856db0"

/-- `Specs.Dsl.ElfLib` wrapper over `crypto_acid_arm64.elf`. -/
@[expose] def cryptoAcidArm64Lib : Specs.Dsl.ElfLib := ⟨cryptoAcidArm64Bytes⟩

/-- Base virtual address of the `.text` section inside `crypto_acid_arm64.elf`. -/
@[expose] def arm64TextBase : BitVec 64 := 0x201120#64

/-- Byte length of `.text` (`0x1c4 = 452` bytes). -/
@[expose] def arm64TextLen : Nat := 0x1c4

/-- Exact compiled `.text` machine bytes extracted directly from `crypto_acid_arm64.elf`. -/
@[expose] def arm64TextBytes : List (BitVec 8) :=
  (cryptoAcidArm64Bytes.drop 0x120).take arm64TextLen

private def arm64RoSeg : FastSegDesc :=
  { start := 0x200000#64, perm := Perm.ro, regionSize := 0x1000,
    fileStart := 0, fileLen := 0x700, padLen := 0x900, nonAnonLen := 0x1000 }

private def arm64RxSeg : FastSegDesc :=
  { start := 0x201000#64, perm := Perm.rx, regionSize := 0x1000,
    fileStart := 0, fileLen := 0x700, padLen := 0x900, nonAnonLen := 0x1000 }

private def cryptoAcidArm64Desc : FastElfDesc :=
  { entry := 0x201120#64
    phdrVaddr := 0x200040#64
    phent := 56
    phnum := 4
    segments := [arm64RoSeg, arm64RxSeg]
    brkStart := 0x202000#64 }

private def asciiBytes (s : String) : List (BitVec 8) :=
  s.toList.map fun c => BitVec.ofNat 8 c.toNat

section FastChecks
set_option maxRecDepth 200000

private theorem cryptoAcidArm64_fastCheck_ok :
    fastCheckElfDesc cryptoAcidArm64Bytes cryptoAcidArm64Desc = true :=
  Eq.refl true

private theorem cryptoAcidArm64_hasRx :
    fastHasRxSegment cryptoAcidArm64Bytes 0x201000 0x1000 = true :=
  Eq.refl true

private theorem cryptoAcidArm64_sym_qr :
    fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes "chacha20_quarter_round") 0x201120#64 = true :=
  Eq.refl true

private theorem cryptoAcidArm64_sym_xor :
    fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes "chacha20_xor_stream") 0x201164#64 = true :=
  Eq.refl true

private theorem cryptoAcidArm64_sym_aead :
    fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes "aead_open") 0x201184#64 = true :=
  Eq.refl true

private theorem cryptoAcidArm64_sym_selfDit :
    fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes "chacha20_qr_self_dit") 0x201204#64 = true :=
  Eq.refl true

private theorem cryptoAcidArm64_sym_alloc :
    fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes "chacha20_qr_alloc_scratch") 0x20124c#64 = true :=
  Eq.refl true

private theorem arm64TextBytes_len : arm64TextBytes.length = arm64TextLen :=
  Eq.refl arm64TextLen

private theorem arm64RxSeg_text_slice :
    ((FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RxSeg).drop 0x120).take arm64TextLen =
      arm64TextBytes :=
  Eq.refl arm64TextBytes

end FastChecks

/-- Canonical parsed `ElfImage` for `crypto_acid_arm64.elf` (existence witnessed by
    `cryptoAcidArm64_fastCheck_ok`). -/
private theorem cryptoAcidArm64_parse_exists :
    ∃ syms, ElfImage.parse cryptoAcidArm64Bytes =
      .ok { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } :=
  ElfImage.exists_parse_of_fastCheckDesc cryptoAcidArm64_fastCheck_ok

private theorem arm64TextBytes_len_le : arm64TextBytes.length ≤ 2 ^ 64 := by
  rw [arm64TextBytes_len]; decide

private theorem elfCodeLoaded_to_textLoaded {syms} {m : Memory}
    (hm : ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } m) :
    CodeBytesLoaded arm64TextBase arm64TextBytes m := by
  let img := { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms }
  let reg := arm64RxSeg.toRegion cryptoAcidArm64Bytes
  have hreg_mem : reg ∈ img.segments := by
    simp [img, FastElfDesc.toElfImage, cryptoAcidArm64Desc, reg]
  have hreg_rx : reg.perm = Perm.rx := rfl
  have hreg_start : reg.start = 0x201000#64 := rfl
  have hreg_len : reg.bytes.length = 0x1000 := by
    change (FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RxSeg).length = 0x1000
    decide +kernel
  intro i hi
  have hi_len : i < 0x1c4 := by rwa [arm64TextBytes_len] at hi
  have hc := hm reg hreg_mem (Or.inl hreg_rx) (0x120 + i) (by rw [hreg_len]; omega)
  have hadd : arm64TextBase + BitVec.ofNat 64 i = reg.start + BitVec.ofNat 64 (0x120 + i) := by
    rw [hreg_start, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [hadd]
  refine ⟨hreg_rx ▸ hc.1, hc.2.1, ?_⟩
  rw [hc.2.2]
  have hslice : (reg.bytes.drop 0x120).take arm64TextLen = arm64TextBytes := arm64RxSeg_text_slice
  have hget : ((reg.bytes.drop 0x120).take arm64TextLen)[i]'(by simp [hreg_len, arm64TextLen]; omega) =
      reg.bytes[0x120 + i]'(by rw [hreg_len]; omega) := by
    simp [List.getElem_take, List.getElem_drop]
  rw [← hget]
  have heq := congrArg (fun l => l.getD i 0#8) hslice
  simpa [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < ((reg.bytes.drop 0x120).take arm64TextLen).length by
      simp [hreg_len, arm64TextLen]; omega),
    List.getElem?_eq_getElem hi] using heq

private theorem codeBytesLoaded_frozen {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    (hcode : CodeBytesLoaded base bs m) :
    ∀ a, addrRangeDom base bs.length a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  intro a ha
  simp only [addrRangeDom, decide_eq_true_eq] at ha
  have heq : base + BitVec.ofNat 64 (a - base).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hc := hcode (a - base).toNat ha
  rw [heq] at hc
  exact ⟨Or.inl hc.1, hc.2.1⟩

private theorem codeBytesLoaded_to_codeAt {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    (hbound : bs.length ≤ 2 ^ 64) (hcode : CodeBytesLoaded base bs m) :
    memPool m (addrRangeDom base bs.length) ⊢ |==> codeAt base bs := by
  rw [memPool_range_rx m base bs hbound hcode]
  exact Entails.trans (sepConj_elim_left _ _) (bupd_intro _)

private theorem codeBytesLoaded_isRxWord {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    {off : Nat} (hcode : CodeBytesLoaded base bs m) (hoff : off + 4 ≤ bs.length) :
    isRxWord m (base + BitVec.ofNat 64 off) = true := by
  have hat : ∀ j, j < 4 → m.perm ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) = some Perm.rx := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hcode (off + j) (by omega)).1
  have h0 := hat 0 (by omega); have h1 := hat 1 (by omega)
  have h2 := hat 2 (by omega); have h3 := hat 3 (by omega)
  have ha0 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 0 = base + BitVec.ofNat 64 off := by bv_omega
  have ha1 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 1 = (base + BitVec.ofNat 64 off) + 1#64 := rfl
  have ha2 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 2 = (base + BitVec.ofNat 64 off) + 1#64 + 1#64 := by
    bv_omega
  have ha3 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 3 = (base + BitVec.ofNat 64 off) + 1#64 + 1#64 + 1#64 := by
    bv_omega
  rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  simp [isRxWord, Mem.allPerm, h0, h1, h2, h3]

private theorem codeBytesLoaded_fetchMemStatic {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    {off : Nat} {w : BitVec 32}
    (hcode : CodeBytesLoaded base bs m) (hoff : off + 4 ≤ bs.length)
    (halign : (base + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hslice : (bs.drop off).take 4 = leBytes32 w) :
    fetchMemStatic m (base + BitVec.ofNat 64 off) = Arm64.decode w := by
  have hrx := codeBytesLoaded_isRxWord hcode hoff
  have hcan : m.canExec (base + BitVec.ofNat 64 off) 4 = true := by
    have haux : ∀ a n, m.allPerm (· == some Perm.rx) a n = true → m.allPerm (fun p => p.x) a n = true := by
      intro a n h
      induction n generalizing a with
      | zero => rfl
      | succ n ih =>
        simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at h ⊢
        exact ⟨by rw [h.1]; rfl, ih _ h.2⟩
    exact haux _ 4 hrx
  have hb : ∀ j (hj : j < 4), m.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) =
      (leBytes32 w)[j]'(by simp [leBytes32]; omega) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [(hcode (off + j) (by omega)).2.2]
    have hget : ((bs.drop off).take 4)[j]'(by simp; omega) = bs[off + j]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    rw [← hget]
    have heq := congrArg (fun l => l.getD j 0#8) hslice
    simpa [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j < ((bs.drop off).take 4).length by simp; omega),
      List.getElem?_eq_getElem (show j < (leBytes32 w).length by simp [leBytes32]; omega)] using heq
  have hread : m.read32 (base + BitVec.ofNat 64 off) = w := by
    have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
    have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
    simp only [Mem.read32]
    change m.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 3) ++
      m.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 2) ++
      m.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 1) ++
      m.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 0) = w
    rw [h0, h1, h2, h3]
    simp only [leBytes32, List.getElem_cons_zero, List.getElem_cons_succ]
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    rw [← BitVec.getLsbD_eq_getElem]
    repeat (first | (congr 1; omega) | split)
  simp only [fetchMemStatic, CpuProgram.fetchMem, halign, ne_eq, not_true_eq_false, ↓reduceIte,
    hcan, Bool.not_true, Bool.false_eq_true, hread]

/-- Witness memory containing both segments of `crypto_acid_arm64.elf` plus caller RW buffers in
    `rwRanges` (assumed disjoint from `[0x200000, 0x202000)` and within `USER_VA_LIMIT`). -/
private def mkElfRwMem (rwRanges : List (BitVec 64 × Nat)) : Memory :=
  let roBytes := FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RoSeg
  let rxBytes := FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RxSeg
  ⟨fun a =>
    if (0x200000#64).toNat ≤ a.toNat ∧ a.toNat < 0x201000 then
      some (some (Perm.ro, {}), roBytes.getD (a.toNat - 0x200000) 0#8)
    else if (0x201000#64).toNat ≤ a.toNat ∧ a.toNat < 0x202000 then
      some (some (Perm.rx, {}), rxBytes.getD (a.toNat - 0x201000) 0#8)
    else if rwRanges.any (fun r => decide ((a - r.1).toNat < r.2)) then
      some (some (Perm.rw, {}), 0#8)
    else none⟩

private theorem mkElfRwMem_elfCodeLoaded {syms} (rwRanges : List (BitVec 64 × Nat)) :
    ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms }
      (mkElfRwMem rwRanges) := by
  intro r hr hrxro i hi
  simp only [FastElfDesc.toElfImage, cryptoAcidArm64Desc, List.map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hlen : (arm64RoSeg.toRegion cryptoAcidArm64Bytes).bytes.length = 0x1000 := by
      change (FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RoSeg).length = 0x1000
      decide +kernel
    have hi' : i < 0x1000 := hlen ▸ hi
    have ha_nat : ((0x200000#64 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x200000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [BitVec.toNat_ofNat]
      omega
    have hcond : (0x200000#64).toNat ≤ (0x200000#64 + BitVec.ofNat 64 i).toNat ∧
        (0x200000#64 + BitVec.ofNat 64 i).toNat < 0x201000 := by
      rw [ha_nat]; simp only [BitVec.toNat_ofNat]; omega
    have hsub : (0x200000#64 + BitVec.ofNat 64 i).toNat - 0x200000 = i := by rw [ha_nat]; omega
    have hcell : (mkElfRwMem rwRanges).cells (0x200000#64 + BitVec.ofNat 64 i) =
        some (some (Perm.ro, {}), (FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RoSeg)[i]'hi) := by
      simp only [mkElfRwMem, hcond, and_self, ↓reduceIte, hsub, List.getD_eq_getElem?_getD]
      have hge : (FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RoSeg)[i]? =
          some ((FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RoSeg)[i]'hi) :=
        List.getElem?_eq_getElem hi
      rw [hge]; rfl
    have hcell' : (mkElfRwMem rwRanges).cells
        ((arm64RoSeg.toRegion cryptoAcidArm64Bytes).start + BitVec.ofNat 64 i) =
        some (some (Perm.ro, {}), (FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RoSeg)[i]'hi) := hcell
    exact ⟨by simp only [Mem.perm, hcell']; rfl, by simp only [Mem.isLazyFree, hcell'],
      by simp only [Mem.read8, hcell']; rfl⟩
  · have hlen : (arm64RxSeg.toRegion cryptoAcidArm64Bytes).bytes.length = 0x1000 := by
      change (FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RxSeg).length = 0x1000
      decide +kernel
    have hi' : i < 0x1000 := hlen ▸ hi
    have ha_nat : ((0x201000#64 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x201000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [BitVec.toNat_ofNat]
      omega
    have hnot1 : ¬ ((0x200000#64).toNat ≤ (0x201000#64 + BitVec.ofNat 64 i).toNat ∧
        (0x201000#64 + BitVec.ofNat 64 i).toNat < 0x201000) := by
      rw [ha_nat]; simp only [BitVec.toNat_ofNat]; omega
    have hcond2 : (0x201000#64).toNat ≤ (0x201000#64 + BitVec.ofNat 64 i).toNat ∧
        (0x201000#64 + BitVec.ofNat 64 i).toNat < 0x202000 := by
      rw [ha_nat]; simp only [BitVec.toNat_ofNat]; omega
    have hsub : (0x201000#64 + BitVec.ofNat 64 i).toNat - 0x201000 = i := by rw [ha_nat]; omega
    have hcell : (mkElfRwMem rwRanges).cells (0x201000#64 + BitVec.ofNat 64 i) =
        some (some (Perm.rx, {}), (FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RxSeg)[i]'hi) := by
      simp only [mkElfRwMem, hnot1, ↓reduceIte, hcond2, and_self, hsub, List.getD_eq_getElem?_getD]
      have hge : (FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RxSeg)[i]? =
          some ((FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RxSeg)[i]'hi) :=
        List.getElem?_eq_getElem hi
      rw [hge]; rfl
    have hcell' : (mkElfRwMem rwRanges).cells
        ((arm64RxSeg.toRegion cryptoAcidArm64Bytes).start + BitVec.ofNat 64 i) =
        some (some (Perm.rx, {}), (FastSegDesc.toBytes cryptoAcidArm64Bytes arm64RxSeg)[i]'hi) := hcell
    exact ⟨by simp only [Mem.perm, hcell']; rfl, by simp only [Mem.isLazyFree, hcell'],
      by simp only [Mem.read8, hcell']; rfl⟩

private theorem mkElfRwMem_userVa (rwRanges : List (BitVec 64 × Nat))
    (hva : ∀ r ∈ rwRanges, r.1.toNat + r.2 ≤ USER_VA_LIMIT) :
    Specs.Dsl.UserVaMapped (mkElfRwMem rwRanges) := by
  intro a hmap
  by_cases hc1 : (0x200000#64).toNat ≤ a.toNat ∧ a.toNat < 0x201000
  · have : 0x201000 ≤ USER_VA_LIMIT := by decide
    omega
  · by_cases hc2 : (0x201000#64).toNat ≤ a.toNat ∧ a.toNat < 0x202000
    · have : 0x202000 ≤ USER_VA_LIMIT := by decide
      omega
    · by_cases hany : rwRanges.any (fun r => decide ((a - r.1).toNat < r.2)) = true
      · rw [List.any_eq_true] at hany
        obtain ⟨r, hrmem, hlt⟩ := hany
        simp only [decide_eq_true_eq] at hlt
        have hrva := hva r hrmem
        have hsub : (a - r.1).toNat = (2 ^ 64 - r.1.toNat + a.toNat) % 2 ^ 64 := by
          simp [BitVec.toNat_sub]
        have ha := a.isLt; have hr := r.1.isLt; have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
        omega
      · exfalso
        have hcell : (mkElfRwMem rwRanges).cells a = none := by
          simp only [mkElfRwMem, hc1, hc2, hany, Bool.false_eq_true, ↓reduceIte]
        simp [Mem.perm, hcell] at hmap

private theorem mkElfRwMem_rw_at (rwRanges : List (BitVec 64 × Nat)) (a : BitVec 64)
    (hnotElf : ¬ (0x200000 ≤ a.toNat ∧ a.toNat < 0x202000))
    (hin : ∃ r ∈ rwRanges, (a - r.1).toNat < r.2) :
    (mkElfRwMem rwRanges).perm a = some Perm.rw ∧ (mkElfRwMem rwRanges).isLazyFree a = false := by
  have h1 : ¬ ((0x200000#64).toNat ≤ a.toNat ∧ a.toNat < 0x201000) := by
    simp only [BitVec.toNat_ofNat]; omega
  have h2 : ¬ ((0x201000#64).toNat ≤ a.toNat ∧ a.toNat < 0x202000) := by
    simp only [BitVec.toNat_ofNat]; omega
  have hany : rwRanges.any (fun r => decide ((a - r.1).toNat < r.2)) = true := by
    rw [List.any_eq_true]
    obtain ⟨r, hm, hlt⟩ := hin
    exact ⟨r, hm, decide_eq_true hlt⟩
  have hcell : (mkElfRwMem rwRanges).cells a = some (some (Perm.rw, {}), 0#8) := by
    simp only [mkElfRwMem, h1, h2, hany, ↓reduceIte]
  exact ⟨by simp only [Mem.perm, hcell], by simp only [Mem.isLazyFree, hcell]⟩

/-! ## 2. Pure Cryptographic Specifications & RFC 8439 Test Vector -/

/-- 32-bit left bit-rotation `ROTL(x, n)` (`0 < n < 32`). -/
@[expose] def rotl32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- Official RFC 8439 Section 2.1 ChaCha20 Quarter Round on 4 × `BitVec 32` words. -/
@[expose] def chacha20QuarterRound (a b c d : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b; let d := rotl32 (d ^^^ a) 16
  let c := c + d; let b := rotl32 (b ^^^ c) 12
  let a := a + b; let d := rotl32 (d ^^^ a) 8
  let c := c + d; let b := rotl32 (b ^^^ c) 7
  (a, b, c, d)

-- Official RFC 8439 Section 2.1.1 ChaCha20 Quarter Round test vector:
example :
    chacha20QuarterRound 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 =
      (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  decide

/-- Encode four 32-bit ChaCha20 state words as 16 little-endian bytes. -/
@[expose] def pack4u32 (a b c d : BitVec 32) : List (BitVec 8) :=
  leBytes32 a ++ leBytes32 b ++ leBytes32 c ++ leBytes32 d

/-- Bytewise XOR of two equal-length byte streams. -/
@[expose] def xorBytes (a b : List (BitVec 8)) : List (BitVec 8) :=
  List.zipWith (· ^^^ ·) a b

/-! ## 3. Shared Bitvector, Little-Endian, & Stepping Helpers -/

private theorem extr32_shr_eq_rotl32 (x : BitVec 32) (k : Nat) (hk : k < 32) :
    ((x ++ x) >>> (k % 32)).truncate 32 = rotl32 x (32 - k) := by
  unfold rotl32
  have hkm : k % 32 = k := Nat.mod_eq_of_lt hk
  have hsub : 32 - (32 - k) = k := by omega
  rw [hkm, hsub]
  ext i hi
  simp only [BitVec.truncate, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_shiftLeft,
    BitVec.getElem_ushiftRight]
  have hlt64 : k + i < 64 := by omega
  have happ : ((x ++ x) >>> k).getLsbD i = (x ++ x)[k + i]'hlt64 := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_eq_getElem]
  rw [happ, BitVec.getElem_append]
  by_cases h : k + i < 32
  · have hlt3 : i < 32 - k := by omega
    have hlt4 : x.getLsbD (k + i) = x[k + i]'h := by rw [BitVec.getLsbD_eq_getElem]
    rw [hlt4]
    simp only [h, ↓reduceDIte, hlt3, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
  · have hge : ¬ (i < 32 - k) := by omega
    have hidx : k + i - 32 = i - (32 - k) := by omega
    have hfalse : x.getLsbD (k + i) = false := by
      have hdiv : x.toNat / 2 ^ (k + i) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hfalse]
    simp only [h, ↓reduceDIte, hge, decide_false, Bool.not_false, Bool.true_and, Bool.or_false, hidx]

private theorem trunc32_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem trunc32_xor_zext64 (x y : BitVec 32) :
    (x.zeroExtend 64 ^^^ y.zeroExtend 64).truncate 32 = x ^^^ y := by
  ext i hi
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem word32OfBytesLE_pair0 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by
  simp only [word32OfBytesLE, leBytes32, List.cons_append, List.nil_append, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  rw [← BitVec.getLsbD_eq_getElem]
  repeat (first | (congr 1; omega) | split)
  all_goals simp [BitVec.getLsbD_eq_getElem]; congr 1; omega

private theorem word32OfBytesLE_pair4 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by
  simp only [word32OfBytesLE, leBytes32, List.cons_append, List.nil_append, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  rw [← BitVec.getLsbD_eq_getElem]
  repeat (first | (congr 1; omega) | split)
  all_goals simp [BitVec.getLsbD_eq_getElem]; congr 1; omega

private theorem encodeMemSizedPure_W32 (v : BitVec 64) :
    encodeMemSizedPure .W32 v = leBytes32 (v.truncate 32) := rfl

private theorem pack4u32_split (a b c d : BitVec 32) :
    pack4u32 a b c d = (leBytes32 a ++ leBytes32 b) ++ (leBytes32 c ++ leBytes32 d) := by
  simp [pack4u32, List.append_assoc]

private theorem pack4u32_len (a b c d : BitVec 32) : (pack4u32 a b c d).length = 16 := by
  simp [pack4u32, leBytes32]

private theorem align4_textOff (off : Nat) (h4 : off % 4 = 0) :
    (arm64TextBase + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  have hbase : arm64TextBase.toNat % 4 = 0 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h4d : 4 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ h4d]
  have hm : (off % 2 ^ 64) % 4 = 0 := by rw [Nat.mod_mod_of_dvd _ h4d]; omega
  omega

private theorem pc_add_off (off k : Nat) :
    (arm64TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 k =
      arm64TextBase + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## 4. Real Compiled `chacha20_quarter_round` & `chacha20_qr_self_dit` -/

/-- Exact public-only `FEAT_DIT` trace of the 17-instruction compiled ChaCha20 quarter round
    starting at `arm64TextBase + fnOff` on state pointer `stPtr`. -/
@[expose] def chacha20QrTrace (fnOff : Nat) (stPtr : BitVec 64) : List Effect :=
  [ .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x00)), .memRead stPtr 4, .memRead (stPtr + 4#64) 4,
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x04)), .memRead (stPtr + 8#64) 4, .memRead (stPtr + 12#64) 4,
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x08)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x0c)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x10)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x14)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x18)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x1c)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x20)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x24)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x28)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x2c)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x30)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x34)), .memWrite (stPtr + 8#64) 4, .memWrite (stPtr + 12#64) 4,
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x38)),
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x3c)), .memWrite stPtr 4, .memWrite (stPtr + 4#64) 4,
    .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x40)) ]

private abbrev wordQr00 : BitVec 32 := 0x29402408#32
private abbrev wordQr04 : BitVec 32 := 0x2941280b#32
private abbrev wordQr08 : BitVec 32 := 0x0b080128#32
private abbrev wordQr0c : BitVec 32 := 0x4a08014a#32
private abbrev wordQr10 : BitVec 32 := 0x138a414a#32
private abbrev wordQr14 : BitVec 32 := 0x0b0b014b#32
private abbrev wordQr18 : BitVec 32 := 0x4a090169#32
private abbrev wordQr1c : BitVec 32 := 0x13895129#32
private abbrev wordQr24 : BitVec 32 := 0x4a0a010a#32
private abbrev wordQr28 : BitVec 32 := 0x138a614a#32
private abbrev wordQr34 : BitVec 32 := 0x2901280b#32
private abbrev wordQr38 : BitVec 32 := 0x13896529#32
private abbrev wordQr3c : BitVec 32 := 0x29002408#32
private abbrev wordRetLr : BitVec 32 := 0xd65f03c0#32
private abbrev wordMsrDit1 : BitVec 32 := 0xd503415f#32

private theorem dec_qr_00 : Arm64.decode wordQr00 = some (.ldp .W32 false .x8 .x9 (.Offset .x0 0#64)) := by decide
private theorem dec_qr_04 : Arm64.decode wordQr04 = some (.ldp .W32 false .x11 .x10 (.Offset .x0 8#64)) := by decide
private theorem dec_qr_08 : Arm64.decode wordQr08 = some (.addSubShift .W32 .ADD .x8 .x9 .x8 .LSL 0) := by decide
private theorem dec_qr_0c : Arm64.decode wordQr0c = some (.logicalShift .W32 .EOR .x10 .x10 .x8 .LSL 0) := by decide
private theorem dec_qr_10 : Arm64.decode wordQr10 = some (.extr .W32 .x10 .x10 .x10 16) := by decide
private theorem dec_qr_14 : Arm64.decode wordQr14 = some (.addSubShift .W32 .ADD .x11 .x10 .x11 .LSL 0) := by decide
private theorem dec_qr_18 : Arm64.decode wordQr18 = some (.logicalShift .W32 .EOR .x9 .x11 .x9 .LSL 0) := by decide
private theorem dec_qr_1c : Arm64.decode wordQr1c = some (.extr .W32 .x9 .x9 .x9 20) := by decide
private theorem dec_qr_24 : Arm64.decode wordQr24 = some (.logicalShift .W32 .EOR .x10 .x8 .x10 .LSL 0) := by decide
private theorem dec_qr_28 : Arm64.decode wordQr28 = some (.extr .W32 .x10 .x10 .x10 24) := by decide
private theorem dec_qr_34 : Arm64.decode wordQr34 = some (.stp .W32 .x11 .x10 (.Offset .x0 8#64)) := by decide
private theorem dec_qr_38 : Arm64.decode wordQr38 = some (.extr .W32 .x9 .x9 .x9 25) := by decide
private theorem dec_qr_3c : Arm64.decode wordQr3c = some (.stp .W32 .x8 .x9 (.Offset .x0 0#64)) := by decide
private theorem dec_qr_40 : Arm64.decode wordRetLr = some (.ret .lr) := by decide
private theorem dec_msr_dit1 : Arm64.decode wordMsrDit1 = some (.msrDitImm 1#4) := by decide

/-- Expected 17-word byte sequence of the compiled ChaCha20 quarter round. -/
private def qrBodyBytes : List (BitVec 8) :=
  leBytes32 0x29402408#32 ++ leBytes32 0x2941280b#32 ++ leBytes32 0x0b080128#32 ++
  leBytes32 0x4a08014a#32 ++ leBytes32 0x138a414a#32 ++ leBytes32 0x0b0b014b#32 ++
  leBytes32 0x4a090169#32 ++ leBytes32 0x13895129#32 ++ leBytes32 0x0b080128#32 ++
  leBytes32 0x4a0a010a#32 ++ leBytes32 0x138a614a#32 ++ leBytes32 0x0b0b014b#32 ++
  leBytes32 0x4a090169#32 ++ leBytes32 0x2901280b#32 ++ leBytes32 0x13896529#32 ++
  leBytes32 0x29002408#32 ++ leBytes32 0xd65f03c0#32

private theorem arm64Text_qr_at_00 :
    (arm64TextBytes.drop 0x00).take 0x44 = qrBodyBytes := by decide +kernel

private theorem arm64Text_selfDit_msr :
    (arm64TextBytes.drop 0xe4).take 4 = leBytes32 0xd503415f#32 := by decide +kernel

private theorem arm64Text_qr_at_e8 :
    (arm64TextBytes.drop 0xe8).take 0x44 = qrBodyBytes := by decide +kernel

private theorem qr_word_slice {fnOff : Nat} (hbody : (arm64TextBytes.drop fnOff).take 0x44 = qrBodyBytes)
    (idx : Nat) (w : BitVec 32) (hidx : idx + 4 ≤ 0x44)
    (hw : (qrBodyBytes.drop idx).take 4 = leBytes32 w) :
    (arm64TextBytes.drop (fnOff + idx)).take 4 = leBytes32 w := by
  rw [← hw, ← hbody, List.drop_take, List.drop_drop, List.take_take]
  have hmin : min 4 (0x44 - idx) = 4 := Nat.min_eq_left (by omega)
  rw [hmin]

/-- Flat single-level register update for the four scratch GPRs (`x8..x11`) used by the compiled
    ChaCha20 quarter round, preventing nested record expansion during symbolic evaluation. -/
private def setQrRegs (rb : MachineRegs) (v8 v9 v10 v11 : BitVec 64) : MachineRegs :=
  { rb with x8 := v8, x9 := v9, x10 := v10, x11 := v11 }

/-- Shared `ReachesEffAt` proof for the 17-instruction compiled ChaCha20 quarter round at
    `arm64TextBase + fnOff` (reused by both `chacha20_quarter_round` and `chacha20_qr_self_dit`). -/
private theorem chacha20Qr_reachesEffAt {onExit : ProcessOutcome → List Effect → Prop}
    (fnOff : Nat) (hfn4 : fnOff % 4 = 0) (hfnBound : fnOff + 0x44 ≤ arm64TextLen)
    (hbody : (arm64TextBytes.drop fnOff).take 0x44 = qrBodyBytes)
    (rb : MachineRegs) (stPtr : BitVec 64) (a b c d : BitVec 32)
    (hx0 : rb.x0 = stPtr) (dqDit : Dfrac) (ct0 : List Effect) :
    let (a', b', c', d') := chacha20QuarterRound a b c d
    ∃ rb',
      CalleeSavedPreserved rb rb' ∧
      rb'.x18 = rb.x18 ∧
      ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 fnOff)
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
          ditOwn dqDit true ∗ regsOwn rb ∗ ptsTo stPtr .full (pack4u32 a b c d))
        rb.x30
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ chacha20QrTrace fnOff stPtr) ∗
          ditOwn dqDit true ∗ regsOwn rb' ∗ ptsTo stPtr .full (pack4u32 a' b' c' d')) := by
  let a1 : BitVec 32 := a + b
  let d1 : BitVec 32 := rotl32 (d ^^^ a1) 16
  let c1 : BitVec 32 := c + d1
  let b1 : BitVec 32 := rotl32 (b ^^^ c1) 12
  let a2 : BitVec 32 := a1 + b1
  let d2 : BitVec 32 := rotl32 (d1 ^^^ a2) 8
  let c2 : BitVec 32 := c1 + d2
  let b2 : BitVec 32 := rotl32 (b1 ^^^ c2) 7
  let rbEnd := setQrRegs rb (a2.zeroExtend 64) (b2.zeroExtend 64) (d2.zeroExtend 64) (c2.zeroExtend 64)
  refine ⟨rbEnd, ?_, rfl, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hclen : arm64TextBytes.length ≤ 2 ^ 64 := arm64TextBytes_len_le
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  have hpts_in : ptsTo stPtr .full (pack4u32 a b c d) =
      (ptsTo stPtr .full (leBytes32 a ++ leBytes32 b) ∗
        ptsTo (stPtr + 8#64) .full (leBytes32 c ++ leBytes32 d)) := by
    rw [pack4u32_split, ptsTo_append (by simp [leBytes32])]; rfl
  have hpts_out : ptsTo stPtr .full (pack4u32 a2 b2 c2 d2) =
      (ptsTo stPtr .full (leBytes32 a2 ++ leBytes32 b2) ∗
        ptsTo (stPtr + 8#64) .full (leBytes32 c2 ++ leBytes32 d2)) := by
    rw [pack4u32_split, ptsTo_append (by simp [leBytes32])]; rfl
  -- Step 0: `ldp w8, w9, [x0]`
  let rb1 := setQrRegs rb (a.zeroExtend 64) (b.zeroExtend 64) rb.x10 rb.x11
  have hs0 : ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x00))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
        ditOwn dqDit true ∗ regsOwn rb ∗ ptsTo stPtr .full (leBytes32 a ++ leBytes32 b))
      (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x04))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
        ctTraceOwn (ct0 ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x00)),
          .memRead stPtr 4, .memRead (stPtr + 4#64) 4]) ∗
        ditOwn dqDit true ∗ regsOwn rb1 ∗ ptsTo stPtr .full (leBytes32 a ++ leBytes32 b)) := by
    refine step_mem_read_ct_unbounded_ctx hclen (by rw [hlenEq]; omega) rfl
      (align4_textOff _ (by omega)) (qr_word_slice hbody 0x00 _ (by omega) (by decide)) dec_qr_00
      rfl (by eff_eval_gpr; rw [hx0, BitVec.add_zero]) (by simp [leBytes32])
      (by eff_eval_gpr; simp only [word32OfBytesLE_pair0, word32OfBytesLE_pair4, trunc32_zext64,
            setQrRegs, rb1]; rw [pc_add_off])
      (by eff_eval_gpr; rw [hx0, BitVec.add_zero])
  -- Step 1: `ldp w11, w10, [x0, #8]`
  let rb2 := setQrRegs rb (a.zeroExtend 64) (b.zeroExtend 64) (d.zeroExtend 64) (c.zeroExtend 64)
  have hs1 : ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x04))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
        ctTraceOwn (ct0 ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x00)),
          .memRead stPtr 4, .memRead (stPtr + 4#64) 4]) ∗
        ditOwn dqDit true ∗ regsOwn rb1 ∗ ptsTo (stPtr + 8#64) .full (leBytes32 c ++ leBytes32 d))
      (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x08))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
        ctTraceOwn ((ct0 ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x00)),
          .memRead stPtr 4, .memRead (stPtr + 4#64) 4]) ++
          [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x04)),
            .memRead (stPtr + 8#64) 4, .memRead (stPtr + 12#64) 4]) ∗
        ditOwn dqDit true ∗ regsOwn rb2 ∗ ptsTo (stPtr + 8#64) .full (leBytes32 c ++ leBytes32 d)) := by
    have h12 : (stPtr + 8#64) + 4#64 = stPtr + 12#64 := by bv_omega
    refine step_mem_read_ct_unbounded_ctx hclen (by rw [hlenEq]; omega) rfl
      (align4_textOff _ (by omega)) (qr_word_slice hbody 0x04 _ (by omega) (by decide)) dec_qr_04
      rfl (by eff_eval_gpr; rw [show rb1.x0 = stPtr from hx0]) (by simp [leBytes32])
      (by eff_eval_gpr; simp only [word32OfBytesLE_pair0, word32OfBytesLE_pair4, trunc32_zext64,
            setQrRegs, rb1, rb2]; rw [pc_add_off])
      (by eff_eval_gpr; rw [show rb1.x0 = stPtr from hx0, h12])
  let stepP := fun (idx : Nat) (hidx4 : idx % 4 = 0) (hidxB : idx + 4 ≤ 0x44)
      (w : BitVec 32) (hw : (qrBodyBytes.drop idx).take 4 = leBytes32 w)
      (inst : Instr) (hdec : Arm64.decode w = some inst)
      (rbA rbB : MachineRegs) (nextPc : BitVec 64)
      (heval : evalPureInstr? (arm64TextBase + BitVec.ofNat 64 (fnOff + idx)) inst rbA = some (nextPc, rbB))
      (hpure : isCtPureNoEff inst = true) (hdit : ∀ s : State, (execInstPure inst s).dit = s.dit)
      (hcpu : instrSupportedBy .baseline inst = true)
      (ct : List Effect) =>
    step_pure_ct_unbounded_ctx (onExit := onExit) (dq := dqDit) (ct0 := ct)
      hclen (by rw [hlenEq]; omega) rfl (align4_textOff _ (by omega))
      (qr_word_slice hbody idx w hidxB hw) hdec heval hpure hdit hcpu
  -- Steps 2..12: pure ARX operations
  let rb3 := setQrRegs rb (a1.zeroExtend 64) (b.zeroExtend 64) (d.zeroExtend 64) (c.zeroExtend 64)
  let rb4 := setQrRegs rb (a1.zeroExtend 64) (b.zeroExtend 64) ((d ^^^ a1).zeroExtend 64) (c.zeroExtend 64)
  let rb5 := setQrRegs rb (a1.zeroExtend 64) (b.zeroExtend 64) (d1.zeroExtend 64) (c.zeroExtend 64)
  let rb6 := setQrRegs rb (a1.zeroExtend 64) (b.zeroExtend 64) (d1.zeroExtend 64) (c1.zeroExtend 64)
  let rb7 := setQrRegs rb (a1.zeroExtend 64) ((b ^^^ c1).zeroExtend 64) (d1.zeroExtend 64) (c1.zeroExtend 64)
  let rb8 := setQrRegs rb (a1.zeroExtend 64) (b1.zeroExtend 64) (d1.zeroExtend 64) (c1.zeroExtend 64)
  let rb9 := setQrRegs rb (a2.zeroExtend 64) (b1.zeroExtend 64) (d1.zeroExtend 64) (c1.zeroExtend 64)
  let rb10 := setQrRegs rb (a2.zeroExtend 64) (b1.zeroExtend 64) ((d1 ^^^ a2).zeroExtend 64) (c1.zeroExtend 64)
  let rb11 := setQrRegs rb (a2.zeroExtend 64) (b1.zeroExtend 64) (d2.zeroExtend 64) (c1.zeroExtend 64)
  let rb12 := setQrRegs rb (a2.zeroExtend 64) (b1.zeroExtend 64) (d2.zeroExtend 64) (c2.zeroExtend 64)
  let rb13 := setQrRegs rb (a2.zeroExtend 64) ((b1 ^^^ c2).zeroExtend 64) (d2.zeroExtend 64) (c2.zeroExtend 64)
  have hs2 := stepP 0x08 (by decide) (by decide) _ (by decide) _ dec_qr_08 rb2 rb3
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x0c))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb2, rb3, setQrRegs, trunc32_zext64, a1, BitVec.add_comm])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs3 := stepP 0x0c (by decide) (by decide) _ (by decide) _ dec_qr_0c rb3 rb4
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x10))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb3, rb4, setQrRegs, trunc32_zext64, trunc32_xor_zext64])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs4 := stepP 0x10 (by decide) (by decide) _ (by decide) _ dec_qr_10 rb4 rb5
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x14))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb4, rb5, setQrRegs, trunc32_zext64,
          extr32_shr_eq_rotl32 _ 16 (by decide), d1])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs5 := stepP 0x14 (by decide) (by decide) _ (by decide) _ dec_qr_14 rb5 rb6
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x18))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb5, rb6, setQrRegs, trunc32_zext64, c1, BitVec.add_comm])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs6 := stepP 0x18 (by decide) (by decide) _ (by decide) _ dec_qr_18 rb6 rb7
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x1c))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb6, rb7, setQrRegs, trunc32_zext64, trunc32_xor_zext64, BitVec.xor_comm])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs7 := stepP 0x1c (by decide) (by decide) _ (by decide) _ dec_qr_1c rb7 rb8
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x20))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb7, rb8, setQrRegs, trunc32_zext64,
          extr32_shr_eq_rotl32 _ 20 (by decide), b1])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs8 := stepP 0x20 (by decide) (by decide) _ (by decide) _ dec_qr_08 rb8 rb9
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x24))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb8, rb9, setQrRegs, trunc32_zext64, a2, BitVec.add_comm])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs9 := stepP 0x24 (by decide) (by decide) _ (by decide) _ dec_qr_24 rb9 rb10
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x28))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb9, rb10, setQrRegs, trunc32_zext64, trunc32_xor_zext64, BitVec.xor_comm])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs10 := stepP 0x28 (by decide) (by decide) _ (by decide) _ dec_qr_28 rb10 rb11
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x2c))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb10, rb11, setQrRegs, trunc32_zext64,
          extr32_shr_eq_rotl32 _ 24 (by decide), d2])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs11 := stepP 0x2c (by decide) (by decide) _ (by decide) _ dec_qr_14 rb11 rb12
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x30))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb11, rb12, setQrRegs, trunc32_zext64, c2, BitVec.add_comm])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  have hs12 := stepP 0x30 (by decide) (by decide) _ (by decide) _ dec_qr_18 rb12 rb13
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x34))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb12, rb13, setQrRegs, trunc32_zext64, trunc32_xor_zext64, BitVec.xor_comm])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  -- Step 13: `stp w11, w10, [x0, #8]`
  have hs13 : ∀ ct, ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x34))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct ∗
        ditOwn dqDit true ∗ regsOwn rb13 ∗ ptsTo (stPtr + 8#64) .full (leBytes32 c ++ leBytes32 d))
      (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x38))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
        ctTraceOwn (ct ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x34)),
          .memWrite (stPtr + 8#64) 4, .memWrite (stPtr + 12#64) 4]) ∗
        ditOwn dqDit true ∗ regsOwn rb13 ∗ ptsTo (stPtr + 8#64) .full (leBytes32 c2 ++ leBytes32 d2)) := fun ct => by
    have h12 : (stPtr + 8#64) + 4#64 = stPtr + 12#64 := by bv_omega
    refine step_mem_write_ct_unbounded_ctx hclen (by rw [hlenEq]; omega) rfl
      (align4_textOff _ (by omega)) (qr_word_slice hbody 0x34 _ (by omega) (by decide)) dec_qr_34
      rfl (by eff_eval_gpr; simp only [rb13, setQrRegs, hx0, trunc32_zext64, pc_add_off])
      (by simp [leBytes32])
      (by eff_eval_gpr; simp only [rb13, setQrRegs, hx0, h12])
  -- Step 14: `ror w9, w9, #25`
  have hs14 := stepP 0x38 (by decide) (by decide) _ (by decide) _ dec_qr_38 rb13 rbEnd
    (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x3c))
    (by eff_eval_gpr; rw [pc_add_off]; simp only [rb13, rbEnd, setQrRegs, trunc32_zext64,
          extr32_shr_eq_rotl32 _ 25 (by decide), b2])
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  -- Step 15: `stp w8, w9, [x0]`
  have hs15 : ∀ ct, ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x3c))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct ∗
        ditOwn dqDit true ∗ regsOwn rbEnd ∗ ptsTo stPtr .full (leBytes32 a ++ leBytes32 b))
      (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x40))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
        ctTraceOwn (ct ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x3c)),
          .memWrite stPtr 4, .memWrite (stPtr + 4#64) 4]) ∗
        ditOwn dqDit true ∗ regsOwn rbEnd ∗ ptsTo stPtr .full (leBytes32 a2 ++ leBytes32 b2)) := fun ct => by
    refine step_mem_write_ct_unbounded_ctx hclen (by rw [hlenEq]; omega) rfl
      (align4_textOff _ (by omega)) (qr_word_slice hbody 0x3c _ (by omega) (by decide)) dec_qr_3c
      rfl (by eff_eval_gpr; simp only [rbEnd, setQrRegs, hx0, BitVec.add_zero, trunc32_zext64, pc_add_off])
      (by simp [leBytes32])
      (by eff_eval_gpr; simp only [rbEnd, setQrRegs, hx0, BitVec.add_zero])
  -- Step 16: `ret`
  have hs16 := stepP 0x40 (by decide) (by decide) _ (by decide) _ dec_qr_40 rbEnd rbEnd rb.x30
    (by eff_eval_gpr; rfl)
    (by decide) (execInstPure_dit_of_isPureAluBranch (by decide)) rfl
  rw [hpts_in, hpts_out]
  let P_hi0 := ptsTo (stPtr + 8#64) .full (leBytes32 c ++ leBytes32 d)
  let P_lo0 := ptsTo stPtr .full (leBytes32 a ++ leBytes32 b)
  let P_hi1 := ptsTo (stPtr + 8#64) .full (leBytes32 c2 ++ leBytes32 d2)
  let P_lo1 := ptsTo stPtr .full (leBytes32 a2 ++ leBytes32 b2)
  have h01 := ReachesEffAt.bind
    (ReachesEffAt.frame P_hi0 hs0)
    (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame P_lo0 hs1) (by sep_perm))
  have h2_12 : ∀ ct, ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x08))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct ∗
        ditOwn dqDit true ∗ regsOwn rb2)
      (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x34))
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
        ctTraceOwn (ct ++
          [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x08)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x0c)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x10)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x14)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x18)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x1c)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x20)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x24)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x28)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x2c)),
           .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x30))]) ∗
        ditOwn dqDit true ∗ regsOwn rb13) := fun ct => by
    have h := (hs2 ct).bind ((hs3 _).bind ((hs4 _).bind ((hs5 _).bind ((hs6 _).bind
      ((hs7 _).bind ((hs8 _).bind ((hs9 _).bind ((hs10 _).bind ((hs11 _).bind (hs12 _))))))))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  have h0_12 := ReachesEffAt.bind h01
    (ReachesEffAt.conseq (by sep_perm)
      (ReachesEffAt.frame (P_lo0 ∗ P_hi0)
        (h2_12 ((ct0 ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x00)),
          .memRead stPtr 4, .memRead (stPtr + 4#64) 4]) ++
          [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x04)),
            .memRead (stPtr + 8#64) 4, .memRead (stPtr + 12#64) 4])))
      (by sep_perm))
  let ct12 := ((ct0 ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x00)),
      .memRead stPtr 4, .memRead (stPtr + 4#64) 4]) ++
      [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x04)),
        .memRead (stPtr + 8#64) 4, .memRead (stPtr + 12#64) 4]) ++
      [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x08)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x0c)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x10)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x14)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x18)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x1c)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x20)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x24)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x28)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x2c)),
       .pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x30))]
  have h0_13 := ReachesEffAt.bind h0_12
    (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame P_lo0 (hs13 ct12)) (by sep_perm))
  let ct13 := ct12 ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x34)),
      .memWrite (stPtr + 8#64) 4, .memWrite (stPtr + 12#64) 4]
  have h0_14 := ReachesEffAt.bind h0_13
    (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame (P_lo0 ∗ P_hi1) (hs14 ct13)) (by sep_perm))
  let ct14 := ct13 ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x38))]
  have h0_15 := ReachesEffAt.bind h0_14
    (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame P_hi1 (hs15 ct14)) (by sep_perm))
  let ct15 := ct14 ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x3c)),
      .memWrite stPtr 4, .memWrite (stPtr + 4#64) 4]
  have h0_16 := ReachesEffAt.bind h0_15
    (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame (P_lo1 ∗ P_hi1) (hs16 ct15)) (by sep_perm))
  have hfin : ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 fnOff)
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
        ditOwn dqDit true ∗ regsOwn rb ∗ (P_lo0 ∗ P_hi0))
      rb.x30
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
        ctTraceOwn (ct0 ++ chacha20QrTrace fnOff stPtr) ∗
        ditOwn dqDit true ∗ regsOwn rbEnd ∗ (P_lo1 ∗ P_hi1)) := by
    have h0_16' : ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 fnOff)
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
          ditOwn dqDit true ∗ regsOwn rb ∗ (P_lo0 ∗ P_hi0))
        rb.x30
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct15 ++ [.pc (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x40))]) ∗
          ditOwn dqDit true ∗ regsOwn rbEnd ∗ (P_lo1 ∗ P_hi1)) :=
      ReachesEffAt.conseq (by sep_perm) h0_16 (by sep_perm)
    simpa only [chacha20QrTrace, ct15, ct14, ct13, ct12,
      List.append_assoc, List.cons_append, List.nil_append] using h0_16'
  exact hfin

/-- `FnEncoding` for in-place `chacha20_quarter_round(uint32_t st[4])` and `chacha20_qr_self_dit`. -/
@[expose] def chacha20QrEnc :
    FnEncoding (BitVec 64) Unit
      (fun _ => BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
      (fun _ => BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) where
  validLayout := fun _ stPtr _ =>
    stPtr.toNat + 16 ≤ USER_VA_LIMIT ∧
    (∀ i, i < 16 → ¬ (0x200000 ≤ (stPtr + BitVec.ofNat 64 i).toNat ∧
      (stPtr + BitVec.ofNat 64 i).toNat < 0x202000))
  pre := fun stPtr _ s s0 =>
    Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = stPtr) ∗
    (stPtr ↦ₛ pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2)
  post := fun stPtr _ _ out _ _ =>
    stPtr ↦ₛ pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2

/-- Construct a `Specs.Dsl.Heap` witnessing `(addr ↦ₛ bs)` whenever `addr.toNat + bs.length ≤ 2^64`. -/
private theorem pointsToBytes_exists_exact_heap (addr : BitVec 64) (bs : List (BitVec 8))
    (hbound : addr.toNat + bs.length ≤ 2 ^ 64) :
    ∃ h : Specs.Dsl.Heap,
      (addr ↦ₛ bs).holds h ∧
      (∀ a, h.phys a = if hlt : (a - addr).toNat < bs.length then
        some (.rw (bs[(a - addr).toNat]'hlt)) else none) ∧
      h.auth = (fun _ => none) ∧
      h.frag = (fun _ _ => none) := by
  induction bs generalizing addr with
  | nil =>
    exact ⟨Specs.Dsl.Heap.empty, rfl, fun _ => by simp [Specs.Dsl.Heap.empty], rfl, rfl⟩
  | cons b rest ih =>
    have hnext : (addr + 1#64).toNat + rest.length ≤ 2 ^ 64 := by
      have ha := addr.isLt; simp only [List.length_cons] at hbound
      by_cases hmax : addr.toNat + 1 < 2 ^ 64
      · have h1 : (addr + 1#64).toNat = addr.toNat + 1 := by
          rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        omega
      · have h0 : rest.length = 0 := by omega
        have := (addr + 1#64).isLt; omega
    obtain ⟨h2, hh2, hdom2, hau2, hfr2⟩ := ih (addr + 1#64) hnext
    have hd : (Specs.Dsl.Heap.singleton addr b).Disjoint h2 := by
      refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
        fun _ _ _ _ hc => by rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩
      by_cases ha : a = addr
      · subst ha; right; left; rw [hdom2]
        have hsub : ¬ (a - (a + 1#64)).toNat < rest.length := by
          have heq : (a - (a + 1#64)).toNat = 2 ^ 64 - 1 := by
            have h1 : a - (a + 1#64) = 0xffffffffffffffff#64 := by bv_omega
            rw [h1]; decide
          rw [heq]; simp only [List.length_cons] at hbound; omega
        simp only [hsub, ↓reduceDIte]
      · left; simp only [Specs.Dsl.Heap.singleton, beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
    refine ⟨(Specs.Dsl.Heap.singleton addr b).union h2,
      ⟨Specs.Dsl.Heap.singleton addr b, h2, hd, rfl, rfl, hh2⟩, ?_, ?_, ?_⟩
    · intro a
      dsimp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton]
      by_cases ha : a = addr
      · subst ha; simp
      · have hne : (a == addr) = false := beq_false_of_ne ha
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hdom2, List.length_cons]
        have hpos : 0 < (a - addr).toNat := by
          by_cases hz : (a - addr).toNat = 0
          · exfalso; apply ha
            have h0 : a - addr = 0#64 := BitVec.eq_of_toNat_eq (by simp [hz])
            rw [← BitVec.sub_add_cancel a addr, h0, BitVec.zero_add]
          · omega
        have hstep : (a - (addr + 1#64)).toNat = (a - addr).toNat - 1 := by
          have h1' : a - (addr + 1#64) = (a - addr) - 1#64 := by bv_omega
          rw [h1', BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega))]
          simp only [BitVec.toNat_ofNat]
        by_cases hlt : (a - (addr + 1#64)).toNat < rest.length
        · have hlt' : (a - addr).toNat < rest.length + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte]
          have hidx : (a - addr).toNat = (a - (addr + 1#64)).toNat + 1 := by omega
          congr 2; simp only [hidx, List.getElem_cons_succ]
        · have hlt' : ¬ (a - addr).toNat < rest.length + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte]
    · funext γ; simp [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton, hau2]
    · funext γ k; simp [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton, hfr2]

private theorem pointsToBytes_holds_exact_dom {addr : BitVec 64} {bs : List (BitVec 8)}
    {h : Specs.Dsl.Heap} (hbound : addr.toNat + bs.length ≤ 2 ^ 64)
    (hp : (addr ↦ₛ bs).holds h) :
    (∀ a, h.phys a = if hlt : (a - addr).toNat < bs.length then
      some (.rw (bs[(a - addr).toNat]'hlt)) else none) ∧
    h.auth = (fun _ => none) ∧ h.frag = (fun _ _ => none) := by
  induction bs generalizing addr h with
  | nil =>
    have hh : h = Specs.Dsl.Heap.empty := hp
    subst hh; exact ⟨fun _ => by simp [Specs.Dsl.Heap.empty], rfl, rfl⟩
  | cons b rest ih =>
    rcases hp with ⟨h1, h2, _, rfl, hp1, hp2⟩
    have hh1 : h1 = Specs.Dsl.Heap.singleton addr b := hp1
    subst hh1
    have hnext : (addr + 1#64).toNat + rest.length ≤ 2 ^ 64 := by
      have ha := addr.isLt; simp only [List.length_cons] at hbound
      by_cases hmax : addr.toNat + 1 < 2 ^ 64
      · have h1 : (addr + 1#64).toNat = addr.toNat + 1 := by
          rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        omega
      · have h0 : rest.length = 0 := by omega
        have := (addr + 1#64).isLt; omega
    obtain ⟨hdom2, hau2, hfr2⟩ := ih hnext hp2
    refine ⟨fun a => ?_, by funext γ; simp [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton, hau2],
      by funext γ k; simp [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton, hfr2]⟩
    dsimp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton]
    by_cases ha : a = addr
    · subst ha; simp
    · have hne : (a == addr) = false := beq_false_of_ne ha
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hdom2, List.length_cons]
      have hpos : 0 < (a - addr).toNat := by
        by_cases hz : (a - addr).toNat = 0
        · exfalso; apply ha
          have h0 : a - addr = 0#64 := BitVec.eq_of_toNat_eq (by simp [hz])
          rw [← BitVec.sub_add_cancel a addr, h0, BitVec.zero_add]
        · omega
      have hstep : (a - (addr + 1#64)).toNat = (a - addr).toNat - 1 := by
        have h1' : a - (addr + 1#64) = (a - addr) - 1#64 := by bv_omega
        rw [h1', BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega))]
        simp only [BitVec.toNat_ofNat]
      by_cases hlt : (a - (addr + 1#64)).toNat < rest.length
      · have hlt' : (a - addr).toNat < rest.length + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte]
        have hidx : (a - addr).toNat = (a - (addr + 1#64)).toNat + 1 := by omega
        congr 2; simp only [hidx, List.getElem_cons_succ]
      · have hlt' : ¬ (a - addr).toNat < rest.length + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte]

private theorem metaReadable_iff_not_lazy (m : Memory) (a : BitVec 64) :
    m.metaReadable a = true ↔ m.isLazyFree a = false := by
  unfold Mem.metaReadable Mem.isLazyFree
  cases m.cells a with
  | none => simp
  | some c =>
    rcases c with ⟨p, _⟩
    cases p with
    | none => simp
    | some pv => rcases pv with ⟨_, v⟩; simp [VmMeta.readable]

private theorem dsl_heap_empty_disjoint (h : Specs.Dsl.Heap) : Specs.Dsl.Heap.empty.Disjoint h :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   fun _ _ _ _ hc => by rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩

private theorem dsl_heap_disjoint_empty (h : Specs.Dsl.Heap) : h.Disjoint Specs.Dsl.Heap.empty :=
  ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
   fun _ _ _ _ hc => by rcases hc with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h⟩

private theorem dsl_heap_union_empty_right (h : Specs.Dsl.Heap) : h.union Specs.Dsl.Heap.empty = h := by
  cases h with | mk p a f =>
  simp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.empty]
  congr 1
  · funext x; cases p x <;> rfl
  · funext x; cases a x <;> rfl
  · funext x y; cases f x y <;> rfl

private theorem dsl_heap_union_empty_left (h : Specs.Dsl.Heap) : Specs.Dsl.Heap.empty.union h = h := by
  cases h; rfl

private theorem pointsToBytes_holds_of_rw_patch {m : Memory} {addr : BitVec 64}
    {bs : List (BitVec 8)}
    (hbound : addr.toNat + bs.length ≤ 2 ^ 64)
    (hrw : ∀ i, i < bs.length →
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    let m' := patchRwBytesOnly m addr bs
    m' ⊨ (addr ↦ₛ bs) ∗ Specs.Dsl.emp := by
  intro m'
  obtain ⟨h, hh, hdom, hau, hfr⟩ := pointsToBytes_exists_exact_heap addr bs hbound
  have hself := patchRwBytesOnly_self hbound hrw
  refine ⟨h, ⟨h, Specs.Dsl.Heap.empty, dsl_heap_disjoint_empty h, dsl_heap_union_empty_right h |>.symm, hh, rfl⟩,
    ⟨fun a c hc => ?_, ?_⟩⟩
  · rw [hdom a] at hc
    split at hc
    · rename_i hlt
      injection hc with hc; subst hc
      have haEq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hsi := hself (a - addr).toNat hlt
      rw [haEq] at hsi
      exact ⟨hsi.2.2, hsi.1, (metaReadable_iff_not_lazy _ _).mpr hsi.2.1⟩
    · cases hc
  · refine ⟨⟨0, fun _ _ => ⟨by rw [hau], fun _ => by rw [hfr]⟩⟩,
      fun _ => ⟨0, fun _ _ => by rw [hfr]⟩,
      fun _ _ _ _ ha => by rw [hau] at ha; cases ha⟩

private theorem chacha20QrEnc_total {syms} (ditPol : DitPolicy) (entry : BitVec 64) :
    chacha20QrEnc.TotalOnSecrets (.armFeatDit ditPol) .noSyscalls
      (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
      entry := by
  refine totalOnSecrets_of_patchRw
    (hpub_vm := fun _ _ _ => rfl)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
    (mkLayout := fun _ => (0x300000#64, 0x400000#64))
    (hlayout_ok := fun _ => ⟨by decide, by decide, fun i hi => by
      · have h0 : (0x400000#64 : BitVec 64).toNat = 0x400000 := by decide
        have hi_lt : i < 16 := hi
        rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat]
        omega⟩)
    (baseMem := fun _ stPtr _ => mkElfRwMem [(stPtr, 16)])
    (baseOs := fun _ _ _ => {})
    (baseTpidr := fun _ _ _ => 0#64)
    (mkRegs := fun cenv stPtr _ _ => (RegFile.empty.write 30#5 cenv.lr).write 0#5 stPtr)
    (mkVRegs := fun _ _ _ _ => VRegFile.empty)
    (mkPatches := fun stPtr _ s => [(stPtr, pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2)])
    (hbase_wf := fun _ stPtr _ _ hvl =>
      ⟨mkElfRwMem_userVa [(stPtr, 16)] (by intro r hm; cases hm with | head => exact hvl.1 | tail _ h => cases h),
       by decide, by decide, rfl, rfl, rfl, mkElfRwMem_elfCodeLoaded _⟩)
    (hmkRegs_lr := fun _ _ _ _ => rfl)
    (hbase_pre := fun _ stPtr _ _ _ _ _ s _ hvl _ => by
      have hbound : stPtr.toNat + (pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2).length ≤ 2 ^ 64 := by
        have h1 := hvl.1
        have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
        rw [pack4u32_len]; omega
      have hrw : ∀ i, i < (pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2).length →
          (mkElfRwMem [(stPtr, 16)]).perm (stPtr + BitVec.ofNat 64 i) = some Perm.rw ∧
          (mkElfRwMem [(stPtr, 16)]).isLazyFree (stPtr + BitVec.ofNat 64 i) = false := by
        intro i hi
        rw [pack4u32_len] at hi
        refine mkElfRwMem_rw_at [(stPtr, 16)] _ (hvl.2 i hi) ⟨(stPtr, 16), List.mem_cons_self, ?_⟩
        have hsub : (stPtr + BitVec.ofNat 64 i) - stPtr = BitVec.ofNat 64 i := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]
        rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi
      have hsat := pointsToBytes_holds_of_rw_patch hbound hrw
      refine ⟨Specs.Dsl.emp, ?_⟩
      rcases hsat with ⟨h, ⟨hbuf, hemp, hd, rfl, hhbuf, hhemp⟩, hm⟩
      refine ⟨hbuf.union hemp,
        ⟨hbuf, hemp, hd, rfl,
          ⟨Specs.Dsl.Heap.empty, hbuf, dsl_heap_empty_disjoint hbuf,
            (dsl_heap_union_empty_left hbuf).symm, ⟨rfl, rfl⟩, hhbuf⟩, hhemp⟩,
        by simpa [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil] using hm⟩)
    (hfiber := fun cenv stPtr _ s₁ R₁ s0₁ s₂ hvl _ hsat₁ => by
      rcases hsat₁ with ⟨_, ⟨h_pre, h_R, hd_pR, rfl, ⟨_, h_buf, _, hpeq, ⟨rfl, _⟩, hhbuf⟩, hhR⟩, hm₁⟩
      rw [dsl_heap_union_empty_left] at hpeq; subst hpeq
      let bs₁ := pack4u32 s₁.1 s₁.2.1 s₁.2.2.1 s₁.2.2.2
      let bs₂ := pack4u32 s₂.1 s₂.2.1 s₂.2.2.1 s₂.2.2.2
      have hlen₁ : bs₁.length = 16 := pack4u32_len ..
      have hlen₂ : bs₂.length = 16 := pack4u32_len ..
      have hbound₁ : stPtr.toNat + bs₁.length ≤ 2 ^ 64 := by
        have h1 := hvl.1
        have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
        rw [hlen₁]; omega
      have hbound₂ : stPtr.toNat + bs₂.length ≤ 2 ^ 64 := by
        have h1 := hvl.1
        have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
        rw [hlen₂]; omega
      obtain ⟨hdom₁, hau₁, hfr₁⟩ := pointsToBytes_holds_exact_dom hbound₁ hhbuf
      obtain ⟨h_buf₂, hhbuf₂, hdom₂, hau₂, hfr₂⟩ := pointsToBytes_exists_exact_heap stPtr bs₂ hbound₂
      have hd₂ : h_buf₂.Disjoint h_R := by
        refine ⟨fun a => ?_, fun _ => Or.inl (by rw [hau₂]), fun _ _ => Or.inl (by rw [hfr₂]),
          fun _ _ _ _ h => by
            rcases h with ⟨h, _⟩ | ⟨_, h⟩
            · rw [hau₂] at h; cases h
            · rw [hfr₂] at h; cases h⟩
        rcases hd_pR.1 a with h1 | h2 | ⟨b, h1, _⟩
        · left; rw [hdom₁ a] at h1; rw [hdom₂ a]
          by_cases hlt : (a - stPtr).toNat < bs₂.length
          · have hlt1 : (a - stPtr).toNat < bs₁.length := by omega
            simp only [hlt1, ↓reduceDIte] at h1; cases h1
          · simp only [hlt, ↓reduceDIte]
        · exact Or.inr (Or.inl h2)
        · rw [hdom₁ a] at h1; split at h1 <;> cases h1
      have hrw₁ : ∀ i, i < bs₂.length →
          s0₁.mem.perm (stPtr + BitVec.ofNat 64 i) = some Perm.rw ∧
          s0₁.mem.isLazyFree (stPtr + BitVec.ofNat 64 i) = false := by
        intro i hi
        have hsub : ((stPtr + BitVec.ofNat 64 i) - stPtr).toNat = i := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hlt1 : ((stPtr + BitVec.ofNat 64 i) - stPtr).toNat < bs₁.length := by omega
        have hp1 := hdom₁ (stPtr + BitVec.ofNat 64 i)
        simp only [hlt1, ↓reduceDIte] at hp1
        have hmat := hm₁.1 _ (.rw _) (by dsimp only [Specs.Dsl.Heap.union]; rw [hp1])
        exact ⟨hmat.2.1, (metaReadable_iff_not_lazy _ _).mp hmat.2.2⟩
      have hself₂ := patchRwBytesOnly_self hbound₂ hrw₁
      have hm_R₂ : h_R.Matches (patchRwBytesOnly s0₁.mem stPtr bs₂) := by
        have hm_R₁ : h_R.Matches s0₁.mem := by
          refine ⟨fun a c hc => hm₁.1 a c ?_, ?_⟩
          · dsimp only [Specs.Dsl.Heap.union]
            cases hb1 : h_pre.phys a with
            | none => exact hc
            | some c1 =>
              rcases hd_pR.1 a with h | h | ⟨b, h1, _⟩
              · rw [h] at hb1; cases hb1
              · rw [h] at hc; cases hc
              · rw [hdom₁ a] at h1; split at h1 <;> cases h1
          · have hg := hm₁.2
            have hau : (h_pre.union h_R).auth = h_R.auth := by
              funext γ; dsimp only [Specs.Dsl.Heap.union]; rw [hau₁]
            have hfr : (h_pre.union h_R).frag = h_R.frag := by
              funext γ k; dsimp only [Specs.Dsl.Heap.union]; rw [hfr₁]
            exact ⟨by rw [← hau, ← hfr]; exact hg.1, by rw [← hfr]; exact hg.2.1,
              fun γ m k v h1 h2 => hg.2.2 γ m k v (hau ▸ h1) (hfr ▸ h2)⟩
        refine patchRwBytesOnly_matches_of_disjoint hm_R₁ fun a b hab hlt => ?_
        have hlt1 : (a - stPtr).toNat < bs₁.length := by omega
        have hp1 := hdom₁ a; simp only [hlt1, ↓reduceDIte] at hp1
        rcases hd_pR.1 a with h | h | ⟨_, h1, _⟩
        · rw [h] at hp1; cases hp1
        · rcases hab with hrw | hro <;> rw [h] at * <;> cases ‹_›
        · rw [hp1] at h1; cases h1
      have hm₂ : (h_buf₂.union h_R).Matches (patchRwBytesOnly s0₁.mem stPtr bs₂) := by
        refine ⟨fun a c hc => ?_, ?_⟩
        · dsimp only [Specs.Dsl.Heap.union] at hc
          cases hb2 : h_buf₂.phys a with
          | some c2 =>
            rw [hb2] at hc; injection hc with hc; subst hc
            rw [hdom₂ a] at hb2
            split at hb2
            · rename_i hlt
              injection hb2 with hc2; subst hc2
              have haEq : stPtr + BitVec.ofNat 64 (a - stPtr).toNat = a := by
                rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
              have hsi := hself₂ (a - stPtr).toNat hlt
              rw [haEq] at hsi
              exact ⟨hsi.2.2, hsi.1, (metaReadable_iff_not_lazy _ _).mpr hsi.2.1⟩
            · cases hb2
          | none =>
            rw [hb2] at hc
            exact hm_R₂.1 a c hc
        · have hau : (h_buf₂.union h_R).auth = h_R.auth := by
            funext γ; dsimp only [Specs.Dsl.Heap.union]; rw [hau₂]
          have hfr : (h_buf₂.union h_R).frag = h_R.frag := by
            funext γ k; dsimp only [Specs.Dsl.Heap.union]; rw [hfr₂]
          exact ⟨by rw [hau, hfr]; exact hm_R₂.2.1, by rw [hfr]; exact hm_R₂.2.2.1,
            fun γ m k v h1 h2 => hm_R₂.2.2.2 γ m k v (hau ▸ h1) (hfr ▸ h2)⟩
      refine ⟨R₁, h_buf₂.union h_R,
        ⟨h_buf₂, h_R, hd₂, rfl,
          ⟨Specs.Dsl.Heap.empty, h_buf₂, dsl_heap_empty_disjoint h_buf₂,
            (dsl_heap_union_empty_left h_buf₂).symm, ⟨rfl, rfl⟩, hhbuf₂⟩, hhR⟩,
        by simpa [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil] using hm₂⟩)

/-- Helper: every `.pc p` in `chacha20QrTrace fnOff stPtr` is an `rx` non-`STXR` word in `m`. -/
private theorem chacha20QrTrace_noSvc_noStxr {m : Memory} {fnOff : Nat} {stPtr : BitVec 64}
    (hcode : CodeBytesLoaded arm64TextBase arm64TextBytes m)
    (hfn4 : fnOff % 4 = 0) (hfnB : fnOff + 0x44 ≤ arm64TextLen)
    (hbody : (arm64TextBytes.drop fnOff).take 0x44 = qrBodyBytes) :
    noSvcEffects (chacha20QrTrace fnOff stPtr) ∧
    (∀ pc0, Effect.pc pc0 ∈ chacha20QrTrace fnOff stPtr →
      isRxWord m pc0 = true ∧
      ∀ inst, fetchMemStatic m pc0 = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) := by
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  refine ⟨by intro e he; simp only [chacha20QrTrace, List.mem_cons, List.not_mem_nil, or_false] at he
             rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
    fun pc0 hmem => ?_⟩
  have hcheck : ∀ (idx : Nat) (w : BitVec 32) (inst : Instr),
      idx % 4 = 0 → idx + 4 ≤ 0x44 →
      (qrBodyBytes.drop idx).take 4 = leBytes32 w →
      Arm64.decode w = some inst →
      isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false →
      isRxWord m (arm64TextBase + BitVec.ofNat 64 (fnOff + idx)) = true ∧
      ∀ inst', fetchMemStatic m (arm64TextBase + BitVec.ofNat 64 (fnOff + idx)) = some inst' →
        isStxrInstr inst' = false ∧ isFpsrWriteInstr inst' = false := fun idx w inst hi4 hiB hw hdec hns => by
    refine ⟨codeBytesLoaded_isRxWord hcode (by rw [hlenEq]; omega), fun inst' hf => ?_⟩
    have hf' := codeBytesLoaded_fetchMemStatic hcode (by rw [hlenEq]; omega)
      (align4_textOff _ (by omega)) (qr_word_slice hbody idx w hiB hw)
    rw [hf', hdec] at hf; injection hf with hi; subst hi; exact hns
  simp only [chacha20QrTrace, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (injection h with h; subst h)
  · exact hcheck 0x00 _ _ (by decide) (by decide) (by decide) dec_qr_00 ⟨rfl, rfl⟩
  · exact hcheck 0x04 _ _ (by decide) (by decide) (by decide) dec_qr_04 ⟨rfl, rfl⟩
  · exact hcheck 0x08 _ _ (by decide) (by decide) (by decide) dec_qr_08 ⟨rfl, rfl⟩
  · exact hcheck 0x0c _ _ (by decide) (by decide) (by decide) dec_qr_0c ⟨rfl, rfl⟩
  · exact hcheck 0x10 _ _ (by decide) (by decide) (by decide) dec_qr_10 ⟨rfl, rfl⟩
  · exact hcheck 0x14 _ _ (by decide) (by decide) (by decide) dec_qr_14 ⟨rfl, rfl⟩
  · exact hcheck 0x18 _ _ (by decide) (by decide) (by decide) dec_qr_18 ⟨rfl, rfl⟩
  · exact hcheck 0x1c _ _ (by decide) (by decide) (by decide) dec_qr_1c ⟨rfl, rfl⟩
  · exact hcheck 0x20 _ _ (by decide) (by decide) (by decide) dec_qr_08 ⟨rfl, rfl⟩
  · exact hcheck 0x24 _ _ (by decide) (by decide) (by decide) dec_qr_24 ⟨rfl, rfl⟩
  · exact hcheck 0x28 _ _ (by decide) (by decide) (by decide) dec_qr_28 ⟨rfl, rfl⟩
  · exact hcheck 0x2c _ _ (by decide) (by decide) (by decide) dec_qr_14 ⟨rfl, rfl⟩
  · exact hcheck 0x30 _ _ (by decide) (by decide) (by decide) dec_qr_18 ⟨rfl, rfl⟩
  · exact hcheck 0x34 _ _ (by decide) (by decide) (by decide) dec_qr_34 ⟨rfl, rfl⟩
  · exact hcheck 0x38 _ _ (by decide) (by decide) (by decide) dec_qr_38 ⟨rfl, rfl⟩
  · exact hcheck 0x3c _ _ (by decide) (by decide) (by decide) dec_qr_3c ⟨rfl, rfl⟩
  · exact hcheck 0x40 _ _ (by decide) (by decide) (by decide) dec_qr_40 ⟨rfl, rfl⟩

/-- End-to-end strict `Specs.Dsl.ComputesCT (.armFeatDit .callerEnabled) .noSyscalls` on real
    Clang `-O2` compiled `chacha20_quarter_round` (`0x201120`, 17 instructions). -/
private theorem chacha20_quarter_round_elf_computesCt {syms} :
    ComputesCT (.armFeatDit .callerEnabled) .noSyscalls
      (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
      0x201120#64
      (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2)
      chacha20QrEnc := by
  refine computesCt_of_reachesEff_dit .callerEnabled .noSyscalls
    (pureMemEnvRefines_ofProgram Program.noSyscalls) .sysvPreserveTpidr _ 0x201120#64 _ chacha20QrEnc
    (frozenDom := addrRangeDom arm64TextBase arm64TextBytes.length)
    (ctx := codeAt arm64TextBase arm64TextBytes)
    (chacha20QrEnc_total .callerEnabled 0x201120#64)
    (fun _ h => h)
    (fun m hm => codeBytesLoaded_frozen (elfCodeLoaded_to_textLoaded hm))
    (fun m hm => codeBytesLoaded_to_codeAt arm64TextBytes_len_le (elfCodeLoaded_to_textLoaded hm))
    ?_
  intro _ _ cenv _ stPtr _ _
  refine ⟨chacha20QrTrace 0 stPtr, true, (fun _ => rfl), (fun h _ => by cases h),
    (fun _ e he => by
      simp only [chacha20QrTrace, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), ?_⟩
  intro s s0 h_pre hentry _ hpre_dsl _
  rcases hpre_dsl with ⟨_, h_buf, _, rfl, ⟨rfl, hx0⟩, hhbuf⟩
  have hpre_eq : Specs.Dsl.Heap.empty.union h_buf = h_buf := by cases h_buf; rfl
  rw [hpre_eq]
  have hdit : s0.dit = true := hentry.2.2.1.1
  have hcode := elfCodeLoaded_to_textLoaded hentry.2.2.2.2.1
  have ⟨_, hnoStxr⟩ := chacha20QrTrace_noSvc_noStxr (stPtr := stPtr) hcode (by decide) (by decide) arm64Text_qr_at_00
  let out := chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2
  obtain ⟨rb', hcs, hx18, hstep⟩ := chacha20Qr_reachesEffAt (onExit := fun _ _ => False)
    0 (by decide) (by decide) arm64Text_qr_at_00 (MachineRegs.ofState s0) stPtr
    s.1 s.2.1 s.2.2.1 s.2.2.2 hx0 .discarded []
  have hexact : GroundHoldsExactBupd (toGroundHeap h_buf)
      (ptsTo stPtr .full (pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2)) :=
    dsl_pointsToBytes_to_exact (by rw [pack4u32_len]; decide) hhbuf
  refine ⟨.discarded, Or.inr rfl, hnoStxr,
    ptsTo stPtr .full (pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2),
    fun _ _ => ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2),
    fun _ _ => inferInstance, hexact, ?_, ?_⟩
  · rw [hdit]
    have hstep' : ReachesEff (fun _ _ => False) 0x201120#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
          ditOwn .discarded true ∗ regsOwn (MachineRegs.ofState s0) ∗
          ptsTo stPtr .full (pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2))
        (fun pc' => ⌜pc' = (MachineRegs.ofState s0).x30⌝ ∗
          codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (chacha20QrTrace 0 stPtr) ∗ ditOwn .discarded true ∗
          regsOwn rb' ∗ ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2)) := by
      dsimp only [out, chacha20QuarterRound]
      simpa only [arm64TextBase, BitVec.add_zero, List.nil_append, ReachesEffAt] using hstep
    refine ReachesEff.conseq (by sep_perm) hstep' fun pc' => ?_
    refine pure_sepConj_elim_left fun hpc' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_intro_left ⟨hpc', hcs, fun h => nomatch h⟩ ?_
    refine Entails.trans (by sep_perm :
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
        ctTraceOwn (chacha20QrTrace 0 stPtr) ∗ ditOwn .discarded true ∗
        regsOwn rb' ∗ ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2)) ⊢
      (codeAt arm64TextBase arm64TextBytes ∗
        (regsOwn rb' ∗ ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2) ∗
          (ctUnboundedCtx ∗ ctTraceOwn (chacha20QrTrace 0 stPtr) ∗ ditOwn .discarded true))))
      (sepConj_elim_right _ _)
  · intro sf h_post _ _ _ _ _ _ hpost_at
    have hbuf_emp : GroundHoldsAt sf h_post
        (ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2) ∗ AtomSep.emp) :=
      hpost_at.entails (by rw [sepConj_emp]; exact Entails.refl _)
    obtain ⟨h_dsl, h_rem, _, hsub, hdsl_pts, _⟩ := peel_ptsTo_full_to_pointsToBytes hbuf_emp
    exact ⟨h_dsl, GroundHeap.sub_trans (gh_sub_union_left (toGroundHeap h_dsl) h_rem) hsub, hdsl_pts⟩

/-- Whole-ELF `ElfLib.computesCt` certificate for Clang `-O2` compiled `chacha20_quarter_round`. -/
theorem chacha20_quarter_round_elfLib_computesCt :
    cryptoAcidArm64Lib.computesCt (.armFeatDit .callerEnabled) .noSyscalls
      "chacha20_quarter_round"
      (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2)
      chacha20QrEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidArm64_parse_exists
  simpa [asciiBytes] using
    elfLib_computesCt_of_fastCheck (lib := cryptoAcidArm64Lib)
      (target := asciiBytes "chacha20_quarter_round") (entry := 0x201120#64)
      (segStart := 0x201000) (segLen := 0x1000)
      hparse cryptoAcidArm64_sym_qr cryptoAcidArm64_hasRx
      (by decide) (by decide) (by decide) (chacha20_quarter_round_elf_computesCt (syms := syms))

private theorem modelStepReaches_prepend_pc_selfEnabled {done1 done2 : State → List Effect → Prop}
    {pc0 : BitVec 64} {s : State} {tr : List Effect}
    (h : ModelStepReaches (.armFeatDit .callerEnabled) .noSyscalls () done1 s tr)
    (himp : ∀ sf tr', done1 sf tr' → done2 sf (.pc pc0 :: tr')) :
    ModelStepReaches (.armFeatDit .selfEnabled) .noSyscalls () done2 s (.pc pc0 :: tr) := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | @step s tr hrun hprog _ ih =>
    refine .step hrun hprog fun s' hs' => ?_
    have heff : (.pc pc0 :: tr) ++
          LeakageModel.stepEffects (.armFeatDit .selfEnabled) EnvModel.noSyscalls.prog s s' =
        .pc pc0 :: (tr ++
          LeakageModel.stepEffects (.armFeatDit .callerEnabled) EnvModel.noSyscalls.prog s s') := rfl
    rw [heff]
    exact ih s' hs'

/-- Lift a `callerEnabled` `subroutine_ct_with` proof at `entry + 4` across a leading
    `MSR DIT, #1` at `entry` into `.armFeatDit .selfEnabled`. -/
private theorem subroutine_ct_selfEnabled_of_msrDit1_prefix {Layout Pub : Type} {Sec : Pub → Type}
    {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    (hRxMsr : ∀ m, codeLoaded m → isRxWord m entry = true)
    (hFetchMsr : ∀ m, codeLoaded m → fetchMemStatic m entry = some (.msrDitImm 1#4))
    (hPreDit : ∀ x s0, spec.pre x (s0.setDit true).advancePC = spec.pre x s0)
    (hPostDit : ∀ x s0 sf, spec.post x (s0.setDit true).advancePC sf = spec.post x s0 sf)
    (hPanicDit : ∀ x s0 sf, spec.onPanic x (s0.setDit true).advancePC sf = spec.onPanic x s0 sf)
    (hExitDit : ∀ x c s0 sf, spec.onExit x c (s0.setDit true).advancePC sf = spec.onExit x c s0 sf)
    (hOomDit : ∀ x s0 sf, spec.onOom x (s0.setDit true).advancePC sf = spec.onOom x s0 sf)
    (hTail : subroutine_ct_with (.armFeatDit .callerEnabled) .noSyscalls .sysvPreserveTpidr
      codeLoaded (entry + 4#64) validLayout spec WellFormedEntry) :
    subroutine_ct_with (.armFeatDit .selfEnabled) .noSyscalls .sysvPreserveTpidr
      codeLoaded entry validLayout spec WellFormedEntry := by
  intro () _ cenv () loc p hvl
  obtain ⟨tailTrace, exitEnv, exitStatus, hBody⟩ :=
    hTail () trivial { cenv with dit := true } () loc p hvl
  refine ⟨.pc entry :: tailTrace, exitEnv, exitStatus, fun s R s0 hentry _ hpre => ?_⟩
  rcases hentry with ⟨⟨hpc, hrun, hsp, hmov⟩, hcenv, ⟨_, hcpuVal, hcpuDit⟩, hwf, hcode, hic⟩
  have hic0 := codeIcacheSynced_word_of_isRxWord hic hRxMsr
  have hfetch : Program.noSyscalls.fetchState s0 = some (.msrDitImm 1#4) := by
    have h1 := fetchState_eq_of_keepsFrozen_rx_word (prog := Program.noSyscalls) (m0 := s0.mem)
      (fun _ _ => rfl) (by simpa [hpc] using hic0) (by simpa [hpc] using hRxMsr s0.mem hcode)
    rw [h1, hpc]
    exact hFetchMsr s0.mem hcode
  let s1 : State := (s0.setDit true).advancePC
  have hstep1 : Step Program.noSyscalls s0 s1 :=
    Step.exec hrun hfetch (by decide)
      (by simp [execInst, hmov, execInstCore, execInstPure, hcpuDit, ExecResult.Rel, s1])
  have hOk1 : CtEntryOk (.armFeatDit .callerEnabled) codeLoaded (entry + 4#64)
      WellFormedEntry { cenv with dit := true } s1 := by
    refine ⟨⟨by simp [s1, CpuState.advancePC, CpuState.setDit, hpc], hrun, hsp, hmov⟩,
      by cases hcenv; rfl, ⟨rfl, hcpuVal, hcpuDit⟩, hwf, hcode, hic⟩
  have hpre1 : s1.mem ⊨ spec.pre (loc, ⟨p, s⟩) s1 ∗ R := by
    change s0.mem ⊨ spec.pre (loc, ⟨p, s⟩) (s0.setDit true).advancePC ∗ R
    rw [hPreDit]; exact hpre
  have htailRun := hBody s R s1 hOk1 rfl hpre1
  refine .step hrun ⟨s1, hstep1⟩ fun s' hs' => ?_
  have hs'_eq : s' = s1 := by
    cases hs' with
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
    | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
    | exec_svc_movprfx _ hf _ => rw [hfetch] at hf; cases hf
    | exec _ hf _ hrel =>
      rw [hfetch] at hf; injection hf with hi; subst hi
      simpa [execInst, hmov, execInstCore, execInstPure, hcpuDit, ExecResult.Rel, s1] using hrel
  subst hs'_eq
  have heff0 : [] ++ LeakageModel.stepEffects (.armFeatDit .selfEnabled) EnvModel.noSyscalls.prog s0 s1 =
      [.pc entry] := by
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, List.nil_append,
      LeakageModel.stepEffects, stepEffects, hfetch, hpc]
    simp [instEffects, instEffectsBase, nonDitDataVals, hcpuDit]
  rw [heff0]
  refine modelStepReaches_prepend_pc_selfEnabled htailRun fun sf tr' ⟨hout, hst, hexit, htr⟩ => ?_
  refine ⟨?_, hst, ?_, ?_⟩
  · rcases hout with ⟨hret, hcc, hpost⟩ | ⟨hpan, hpp⟩ | ⟨c, hex, hpe⟩ | ⟨hoom, hpo⟩
    · exact .inl ⟨hret, hcc, by simpa [s1, hPostDit] using hpost⟩
    · exact .inr (.inl ⟨hpan, by simpa [s1, hPanicDit] using hpp⟩)
    · exact .inr (.inr (.inl ⟨c, hex, by simpa [s1, hExitDit] using hpe⟩))
    · exact .inr (.inr (.inr ⟨hoom, by simpa [s1, hOomDit] using hpo⟩))
  · intro hret
    have hx := hexit hret
    exact ⟨fun _ => hx.1, hx.2⟩
  · simp only [ctTrace?, List.mapM_cons, ctEffect?]
    change (ctTrace? tr').bind (fun t => some (.pc entry :: t)) = _
    rw [htr]; rfl

/-- End-to-end strict `Specs.Dsl.ComputesCT (.armFeatDit .selfEnabled) .noSyscalls` on real
    Clang `-O2` compiled `chacha20_qr_self_dit` (`0x201204`: `MSR DIT, #1` + 17-insn quarter round). -/
private theorem chacha20_qr_self_dit_elf_computesCt {syms} :
    ComputesCT (.armFeatDit .selfEnabled) .noSyscalls
      (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
      0x201204#64
      (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2)
      chacha20QrEnc := by
  refine ⟨chacha20QrEnc_total .selfEnabled 0x201204#64, ?_⟩
  have hSub : ∀ (codeLoaded : Memory → Prop),
      (∀ m, codeLoaded m → CodeBytesLoaded arm64TextBase arm64TextBytes m) →
      subroutine_ct_with (.armFeatDit .selfEnabled) .noSyscalls .sysvPreserveTpidr
        codeLoaded 0x201204#64 chacha20QrEnc.validLayout
        (chacha20QrEnc.toSpec (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2))
        WellFormedEntry := by
    intro codeLoaded hText
    refine subroutine_ct_selfEnabled_of_msrDit1_prefix
      (fun m hm => by
        have hcode := hText m hm
        simpa [arm64TextBase] using codeBytesLoaded_isRxWord (off := 0xe4) hcode (by rw [arm64TextBytes_len]; decide))
      (fun m hm => by
        have hcode := hText m hm
        have hf := codeBytesLoaded_fetchMemStatic (off := 0xe4) (w := 0xd503415f#32) hcode
          (by rw [arm64TextBytes_len]; decide) (by decide) arm64Text_selfDit_msr
        simpa [arm64TextBase, dec_msr_dit1] using hf)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) ?_
    refine subroutine_ct_with_of_reachesEff_dit .callerEnabled .noSyscalls
      (pureMemEnvRefines_ofProgram Program.noSyscalls) .sysvPreserveTpidr
      codeLoaded (0x201204#64 + 4#64) _ _
      (frozenDom := addrRangeDom arm64TextBase arm64TextBytes.length)
      (ctx := codeAt arm64TextBase arm64TextBytes)
      (fun _ h => h)
      (fun m hm => codeBytesLoaded_frozen (hText m hm))
      (fun m hm => codeBytesLoaded_to_codeAt arm64TextBytes_len_le (hText m hm))
      ?_
    intro _ _ cenv _ stPtr _ _
    refine ⟨chacha20QrTrace 0xe8 stPtr, true, (fun _ => rfl), (fun h _ => by cases h),
      (fun _ e he => by
        simp only [chacha20QrTrace, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), ?_⟩
    intro s s0 h_pre hentry _ hpre_dsl _
    rcases hpre_dsl with ⟨_, h_buf, _, rfl, ⟨rfl, hx0⟩, hhbuf⟩
    have hpre_eq : Specs.Dsl.Heap.empty.union h_buf = h_buf := by cases h_buf; rfl
    rw [hpre_eq]
    have hdit : s0.dit = true := hentry.2.2.1.1
    have hcode := hText s0.mem hentry.2.2.2.2.1
    have ⟨_, hnoStxr⟩ := chacha20QrTrace_noSvc_noStxr (stPtr := stPtr) hcode (by decide) (by decide) arm64Text_qr_at_e8
    let out := chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2
    obtain ⟨rb', hcs, hx18, hqr⟩ := chacha20Qr_reachesEffAt (onExit := fun _ _ => False)
      0xe8 (by decide) (by decide) arm64Text_qr_at_e8 (MachineRegs.ofState s0) stPtr
      s.1 s.2.1 s.2.2.1 s.2.2.2 hx0 .discarded []
    have hexact : GroundHoldsExactBupd (toGroundHeap h_buf)
        (ptsTo stPtr .full (pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2)) :=
      dsl_pointsToBytes_to_exact (by rw [pack4u32_len]; decide) hhbuf
    refine ⟨.discarded, Or.inr rfl, hnoStxr,
      ptsTo stPtr .full (pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2),
      fun _ _ => ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2),
      fun _ _ => inferInstance, hexact, ?_, ?_⟩
    · rw [hdit]
      have hqr' : ReachesEff (fun _ _ => False) (0x201204#64 + 4#64)
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
            ditOwn .discarded true ∗ regsOwn (MachineRegs.ofState s0) ∗
            ptsTo stPtr .full (pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2))
          (fun pc' => ⌜pc' = (MachineRegs.ofState s0).x30⌝ ∗
            codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
            ctTraceOwn (chacha20QrTrace 0xe8 stPtr) ∗ ditOwn .discarded true ∗
            regsOwn rb' ∗ ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2)) := by
        dsimp only [out, chacha20QuarterRound]
        have hpc_eq : arm64TextBase + BitVec.ofNat 64 0xe8 = 0x201204#64 + 4#64 := rfl
        rw [hpc_eq, List.nil_append] at hqr
        exact hqr
      refine ReachesEff.conseq (by sep_perm) hqr' fun pc' => ?_
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine pure_sepConj_intro_left ⟨hpc', hcs, fun h => nomatch h⟩ ?_
      refine Entails.trans (by sep_perm :
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (chacha20QrTrace 0xe8 stPtr) ∗ ditOwn .discarded true ∗
          regsOwn rb' ∗ ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2)) ⊢
        (codeAt arm64TextBase arm64TextBytes ∗
          (regsOwn rb' ∗ ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2) ∗
            (ctUnboundedCtx ∗ ctTraceOwn (chacha20QrTrace 0xe8 stPtr) ∗ ditOwn .discarded true))))
        (sepConj_elim_right _ _)
    · intro sf h_post _ _ _ _ _ _ hpost_at
      have hbuf_emp : GroundHoldsAt sf h_post
          (ptsTo stPtr .full (pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2) ∗ AtomSep.emp) :=
        hpost_at.entails (by rw [sepConj_emp]; exact Entails.refl _)
      obtain ⟨h_dsl, h_rem, _, hsub, hdsl_pts, _⟩ := peel_ptsTo_full_to_pointsToBytes hbuf_emp
      exact ⟨h_dsl, GroundHeap.sub_trans (gh_sub_union_left (toGroundHeap h_dsl) h_rem) hsub, hdsl_pts⟩
  exact hSub _ (fun _ hm => elfCodeLoaded_to_textLoaded hm)

/-- Whole-ELF `ElfLib.computesCt` certificate for Clang `-O2` compiled `chacha20_qr_self_dit`. -/
theorem chacha20_qr_self_dit_elfLib_computesCt :
    cryptoAcidArm64Lib.computesCt (.armFeatDit .selfEnabled) .noSyscalls
      "chacha20_qr_self_dit"
      (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2)
      chacha20QrEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidArm64_parse_exists
  simpa [asciiBytes] using
    elfLib_computesCt_of_fastCheck (lib := cryptoAcidArm64Lib)
      (target := asciiBytes "chacha20_qr_self_dit") (entry := 0x201204#64)
      (segStart := 0x201000) (segLen := 0x1000)
      hparse cryptoAcidArm64_sym_selfDit cryptoAcidArm64_hasRx
      (by decide) (by decide) (by decide) (chacha20_qr_self_dit_elf_computesCt (syms := syms))

/-! ## 5. Reusable Multi-Buffer `patchRwBytesOnly` Framing Helpers -/

private theorem sat_patchRwBytesOnly_frame {m : Memory} {addr : BitVec 64}
    {bs₁ bs₂ : List (BitVec 8)} {R : Specs.Dsl.SepProp}
    (hbound : addr.toNat + bs₁.length ≤ 2 ^ 64)
    (hlen : bs₂.length = bs₁.length)
    (hsat : m ⊨ (addr ↦ₛ bs₁) ∗ R) :
    patchRwBytesOnly m addr bs₂ ⊨ (addr ↦ₛ bs₂) ∗ R := by
  rcases hsat with ⟨_, ⟨h₁, h_R, hd, rfl, hh₁, hhR⟩, hm₁⟩
  have hbound₂ : addr.toNat + bs₂.length ≤ 2 ^ 64 := by omega
  obtain ⟨hdom₁, hau₁, hfr₁⟩ := pointsToBytes_holds_exact_dom hbound hh₁
  obtain ⟨h₂, hh₂, hdom₂, hau₂, hfr₂⟩ := pointsToBytes_exists_exact_heap addr bs₂ hbound₂
  have hd₂ : h₂.Disjoint h_R := by
    refine ⟨fun a => ?_, fun _ => Or.inl (by rw [hau₂]), fun _ _ => Or.inl (by rw [hfr₂]),
      fun _ _ _ _ h => by
        rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · rw [hau₂] at h; cases h
        · rw [hfr₂] at h; cases h⟩
    rcases hd.1 a with h1 | h2 | ⟨_, h1, _⟩
    · left; rw [hdom₁ a] at h1; rw [hdom₂ a]
      by_cases hlt : (a - addr).toNat < bs₂.length
      · have hlt1 : (a - addr).toNat < bs₁.length := by omega
        simp only [hlt1, ↓reduceDIte] at h1; cases h1
      · simp only [hlt, ↓reduceDIte]
    · exact Or.inr (Or.inl h2)
    · rw [hdom₁ a] at h1; split at h1 <;> cases h1
  have hrw₁ : ∀ i, i < bs₂.length →
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false := by
    intro i hi
    have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlt1 : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs₁.length := by omega
    have hp1 := hdom₁ (addr + BitVec.ofNat 64 i)
    simp only [hlt1, ↓reduceDIte] at hp1
    have hmat := hm₁.1 _ (.rw _) (by dsimp only [Specs.Dsl.Heap.union]; rw [hp1])
    exact ⟨hmat.2.1, (metaReadable_iff_not_lazy _ _).mp hmat.2.2⟩
  have hself₂ := patchRwBytesOnly_self hbound₂ hrw₁
  have hm_R₁ : h_R.Matches m := by
    refine ⟨fun a c hc => hm₁.1 a c ?_, ?_⟩
    · dsimp only [Specs.Dsl.Heap.union]
      cases hb1 : h₁.phys a with
      | none => exact hc
      | some c1 =>
        rcases hd.1 a with h | h | ⟨_, h1, _⟩
        · rw [h] at hb1; cases hb1
        · rw [h] at hc; cases hc
        · rw [hdom₁ a] at h1; split at h1 <;> cases h1
    · have hg := hm₁.2
      have hau : (h₁.union h_R).auth = h_R.auth := by
        funext γ; dsimp only [Specs.Dsl.Heap.union]; rw [hau₁]
      have hfr : (h₁.union h_R).frag = h_R.frag := by
        funext γ k; dsimp only [Specs.Dsl.Heap.union]; rw [hfr₁]
      exact ⟨by rw [← hau, ← hfr]; exact hg.1, by rw [← hfr]; exact hg.2.1,
        fun γ m0 k v h1 h2 => hg.2.2 γ m0 k v (hau ▸ h1) (hfr ▸ h2)⟩
  have hm_R₂ : h_R.Matches (patchRwBytesOnly m addr bs₂) :=
    patchRwBytesOnly_matches_of_disjoint hm_R₁ fun a b hab hlt => by
      have hlt1 : (a - addr).toNat < bs₁.length := by omega
      have hp1 := hdom₁ a; simp only [hlt1, ↓reduceDIte] at hp1
      rcases hd.1 a with h | h | ⟨_, h1, _⟩
      · rw [h] at hp1; cases hp1
      · rcases hab with hrw | hro <;> rw [h] at * <;> cases ‹_›
      · rw [hp1] at h1; cases h1
  have hm₂ : (h₂.union h_R).Matches (patchRwBytesOnly m addr bs₂) := by
    refine ⟨fun a c hc => ?_, ?_⟩
    · dsimp only [Specs.Dsl.Heap.union] at hc
      cases hb2 : h₂.phys a with
      | some c2 =>
        rw [hb2] at hc; injection hc with hc; subst hc
        rw [hdom₂ a] at hb2
        split at hb2
        · rename_i hlt
          injection hb2 with hc2; subst hc2
          have haEq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have hsi := hself₂ (a - addr).toNat hlt
          rw [haEq] at hsi
          exact ⟨hsi.2.2, hsi.1, (metaReadable_iff_not_lazy _ _).mpr hsi.2.1⟩
        · cases hb2
      | none =>
        rw [hb2] at hc
        exact hm_R₂.1 a c hc
    · have hau : (h₂.union h_R).auth = h_R.auth := by
        funext γ; dsimp only [Specs.Dsl.Heap.union]; rw [hau₂]
      have hfr : (h₂.union h_R).frag = h_R.frag := by
        funext γ k; dsimp only [Specs.Dsl.Heap.union]; rw [hfr₂]
      exact ⟨by rw [hau, hfr]; exact hm_R₂.2.1, by rw [hfr]; exact hm_R₂.2.2.1,
        fun γ m0 k v h1 h2 => hm_R₂.2.2.2 γ m0 k v (hau ▸ h1) (hfr ▸ h2)⟩
  exact ⟨h₂.union h_R, ⟨h₂, h_R, hd₂, rfl, hh₂, hhR⟩, hm₂⟩

private theorem dsl_sep_comm (P Q : Specs.Dsl.SepProp) :
    Specs.Dsl.sepConj P Q = Specs.Dsl.sepConj Q P :=
  sepProp_sepConj_comm P Q

private theorem dsl_sep_assoc (P Q R : Specs.Dsl.SepProp) :
    Specs.Dsl.sepConj (Specs.Dsl.sepConj P Q) R =
      Specs.Dsl.sepConj P (Specs.Dsl.sepConj Q R) :=
  sepProp_sepConj_assoc P Q R

/-- Helper: given pairwise-disjoint RW buffers in `mkElfRwMem`, `mkElfRwMem` holds their
    zero-initialized separating conjunction `bufs.foldr (fun r acc => (r.1 ↦ₛ replicate r.2 0) ∗ acc) emp`. -/
private def zeroBufSep : List (BitVec 64 × Nat) → Specs.Dsl.SepProp
  | [] => Specs.Dsl.emp
  | (a, n) :: rs => (a ↦ₛ List.replicate n 0#8) ∗ zeroBufSep rs

/-- Disjointness of two address intervals `[a1, a1 + n1)` and `[a2, a2 + n2)`. -/
@[expose] def rangesDisjoint (a1 : BitVec 64) (n1 : Nat) (a2 : BitVec 64) (n2 : Nat) : Prop :=
  ∀ x : BitVec 64, (x - a1).toNat < n1 → ¬ (x - a2).toNat < n2

private theorem mkElfRwMem_sat_zeroBufSep (allRanges rs : List (BitVec 64 × Nat))
    (hsub : ∀ r ∈ rs, r ∈ allRanges)
    (hbounds : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 2 ^ 64)
    (hnoElf : ∀ r ∈ rs, ∀ i, i < r.2 →
      ¬ ((0x200000#64).toNat ≤ (r.1 + BitVec.ofNat 64 i).toNat ∧
          (r.1 + BitVec.ofNat 64 i).toNat < 0x202000))
    (hpair : rs.Pairwise fun r1 r2 => rangesDisjoint r1.1 r1.2 r2.1 r2.2) :
    ∃ h : Specs.Dsl.Heap,
      (zeroBufSep rs).holds h ∧
      (∀ a, h.phys a ≠ none → ∃ r ∈ rs, (a - r.1).toNat < r.2) ∧
      (∀ γ, h.auth γ = none) ∧
      (∀ γ k, h.frag γ k = none) ∧
      h.Matches (mkElfRwMem allRanges) := by
  induction rs with
  | nil =>
    refine ⟨Specs.Dsl.Heap.empty, rfl, fun _ h => absurd rfl h, fun _ => rfl, fun _ _ => rfl,
      ⟨fun _ _ h => by simp [Specs.Dsl.Heap.empty] at h,
       ⟨⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ => ⟨0, fun _ _ => rfl⟩,
        fun _ _ _ _ h => by simp [Specs.Dsl.Heap.empty] at h⟩⟩⟩
  | cons r rest ih =>
    cases r with
    | mk addr len =>
    rw [List.pairwise_cons] at hpair
    obtain ⟨h_rest, hh_rest, hdom_rest, hau_rest, hfr_rest, hm_rest⟩ :=
      ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
         (fun x hx => hbounds x (List.mem_cons_of_mem _ hx))
         (fun x hx => hnoElf x (List.mem_cons_of_mem _ hx))
         hpair.2
    have hb0 : addr.toNat + (List.replicate len 0#8).length ≤ 2 ^ 64 := by
      rw [List.length_replicate]; exact hbounds (addr, len) List.mem_cons_self
    obtain ⟨h0, hh0, hdom0, hau0, hfr0⟩ :=
      pointsToBytes_exists_exact_heap addr (List.replicate len 0#8) hb0
    have hd : h0.Disjoint h_rest := by
      refine ⟨fun a => ?_, fun γ => Or.inl (congrFun hau0 γ), fun γ k => Or.inl (congrFun (congrFun hfr0 γ) k),
        fun γ m k v h => ?_⟩
      · by_cases hlt : (a - addr).toNat < len
        · right; left
          cases hpa : h_rest.phys a with
          | none => rfl
          | some _ =>
            obtain ⟨r', hr', hlt'⟩ := hdom_rest a (by rw [hpa]; intro h; cases h)
            exact absurd hlt' (hpair.1 r' hr' a hlt)
        · left
          have hnot : ¬ (a - addr).toNat < (List.replicate len 0#8).length := by
            rw [List.length_replicate]; exact hlt
          simp only [hdom0 a, hnot, ↓reduceDIte]
      · rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · rw [congrFun hau0 γ] at h; cases h
        · rw [congrFun (congrFun hfr0 γ) k] at h; cases h
    refine ⟨h0.union h_rest, ⟨h0, h_rest, hd, rfl, hh0, hh_rest⟩, ?_, ?_, ?_, ?_⟩
    · intro a hne
      dsimp only [Specs.Dsl.Heap.union] at hne
      cases hc0 : h0.phys a with
      | some _ =>
        rw [hdom0 a] at hc0
        split at hc0
        · rename_i hlt; exact ⟨(addr, len), List.mem_cons_self, by simpa using hlt⟩
        · cases hc0
      | none =>
        rw [hc0] at hne
        obtain ⟨r', hr', hlt'⟩ := hdom_rest a hne
        exact ⟨r', List.mem_cons_of_mem _ hr', hlt'⟩
    · intro γ; dsimp only [Specs.Dsl.Heap.union]; rw [congrFun hau0 γ, hau_rest]
    · intro γ k; dsimp only [Specs.Dsl.Heap.union]; rw [congrFun (congrFun hfr0 γ) k, hfr_rest]
    · refine ⟨fun a c hc => ?_, ?_⟩
      · dsimp only [Specs.Dsl.Heap.union] at hc
        cases hc0 : h0.phys a with
        | some c0 =>
          rw [hc0] at hc; injection hc with hc; subst hc
          rw [hdom0 a] at hc0
          split at hc0
          · rename_i hlt
            injection hc0 with hc0; subst hc0
            have hlt' : (a - addr).toNat < len := by simpa using hlt
            have haEq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
            have hno := hnoElf (addr, len) List.mem_cons_self (a - addr).toNat hlt'
            rw [haEq] at hno
            have hmem := hsub (addr, len) List.mem_cons_self
            have h200 : (0x200000#64 : BitVec 64).toNat = 0x200000 := by decide
            have h201 : (0x201000#64 : BitVec 64).toNat = 0x201000 := by decide
            have hcond1 : ¬ ((0x200000#64).toNat ≤ a.toNat ∧ a.toNat < 0x201000) := by omega
            have hcond2 : ¬ ((0x201000#64).toNat ≤ a.toNat ∧ a.toNat < 0x202000) := by omega
            have hany : allRanges.any (fun r => decide ((a - r.1).toNat < r.2)) = true :=
              List.any_eq_true.mpr ⟨(addr, len), hmem, decide_eq_true hlt'⟩
            have hcell : (mkElfRwMem allRanges).cells a = some (some (Perm.rw, {}), 0#8) := by
              simp only [mkElfRwMem, hcond1, hcond2, hany, ↓reduceIte]
            have hget0 : (List.replicate len 0#8)[(a - addr).toNat]'hlt = 0#8 :=
              List.getElem_replicate ..
            rw [hget0]
            exact ⟨by simp [Mem.read8, hcell], by simp [Mem.perm, hcell],
              by simp [Mem.metaReadable, VmMeta.readable, hcell]⟩
          · cases hc0
        | none =>
          rw [hc0] at hc; exact hm_rest.1 a c hc
      · have hau : (h0.union h_rest).auth = h_rest.auth := by
          funext γ; dsimp only [Specs.Dsl.Heap.union]; rw [congrFun hau0 γ]
        have hfr : (h0.union h_rest).frag = h_rest.frag := by
          funext γ k; dsimp only [Specs.Dsl.Heap.union]; rw [congrFun (congrFun hfr0 γ) k]
        exact ⟨by rw [hau, hfr]; exact hm_rest.2.1, by rw [hfr]; exact hm_rest.2.2.1,
          fun γ m0 k v h1 h2 => hm_rest.2.2.2 γ m0 k v (hau ▸ h1) (hfr ▸ h2)⟩

/-! ## 6. Acid Test 3: `chacha20_xor_stream` (`0x201164`, Arbitrary Public Length) -/

private theorem xorBytes_length {xs ks : List (BitVec 8)} (h : xs.length = ks.length) :
    (xorBytes xs ks).length = xs.length := by
  simp [xorBytes, List.length_zipWith, h]

/-- Exact 7-instruction compiled XOR-stream loop bytes (`cbz .. b.ne`, `0x1c = 28` bytes), shared
    verbatim between `chacha20_xor_stream` (`off = 0x44`) and `aead_open`'s accept branch (`off = 0xa4`). -/
private def xorLoopBytes : List (BitVec 8) :=
  leBytes32 0xb40000e3#32 ++ leBytes32 0x38401428#32 ++ leBytes32 0xf1000463#32 ++
  leBytes32 0x38401449#32 ++ leBytes32 0x4a080128#32 ++ leBytes32 0x38001408#32 ++
  leBytes32 0x54ffff61#32

private theorem arm64Text_xorLoop_at_44 :
    (arm64TextBytes.drop 0x44).take 0x1c = xorLoopBytes := by decide +kernel

private theorem arm64Text_xorLoop_at_a4 :
    (arm64TextBytes.drop 0xa4).take 0x1c = xorLoopBytes := by decide +kernel

private theorem arm64Text_xor_ret :
    (arm64TextBytes.drop 0x60).take 4 = leBytes32 0xd65f03c0#32 := by decide +kernel

private theorem xorLoop_word_slice {fnOff : Nat}
    (hbody : (arm64TextBytes.drop fnOff).take 0x1c = xorLoopBytes)
    (idx : Nat) (w : BitVec 32) (hidx : idx + 4 ≤ 0x1c)
    (hw : (xorLoopBytes.drop idx).take 4 = leBytes32 w) :
    (arm64TextBytes.drop (fnOff + idx)).take 4 = leBytes32 w := by
  have h1 : (arm64TextBytes.drop (fnOff + idx)).take 4 =
      (((arm64TextBytes.drop fnOff).take 0x1c).drop idx).take 4 := by
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  rw [h1, hbody, hw]

private abbrev wordXorCbz : BitVec 32 := 0xb40000e3#32
private abbrev wordXorLdrb1 : BitVec 32 := 0x38401428#32
private abbrev wordXorSubs : BitVec 32 := 0xf1000463#32
private abbrev wordXorLdrb2 : BitVec 32 := 0x38401449#32
private abbrev wordXorEor : BitVec 32 := 0x4a080128#32
private abbrev wordXorStrb : BitVec 32 := 0x38001408#32
private abbrev wordXorBne : BitVec 32 := 0x54ffff61#32

private theorem dec_xor_cbz : Arm64.decode wordXorCbz =
    some (.cbz .W64 false (.gpr 3#5) 0x1c#64) := by decide +kernel
private theorem dec_xor_ldrb1 : Arm64.decode wordXorLdrb1 =
    some (.ldr .W32 .B8 false (.gpr 8#5) (.PostIndex (.gpr 1#5) 1#64)) := by decide +kernel
private theorem dec_xor_subs : Arm64.decode wordXorSubs =
    some (.addSubImm .W64 .SUBS (.gpr 3#5) (.gpr 3#5) 1#12 false) := by decide +kernel
private theorem dec_xor_ldrb2 : Arm64.decode wordXorLdrb2 =
    some (.ldr .W32 .B8 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 1#64)) := by decide +kernel
private theorem dec_xor_eor : Arm64.decode wordXorEor =
    some (.logicalShift .W32 .EOR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0) := by decide +kernel
private theorem dec_xor_strb : Arm64.decode wordXorStrb =
    some (.str .B8 (.gpr 8#5) (.PostIndex (.gpr 0#5) 1#64)) := by decide +kernel
private theorem dec_xor_bne : Arm64.decode wordXorBne =
    some (.bCond .NE 0xffffffffffffffec#64) := by decide +kernel

/-- Exact public CT trace of the inner XOR loop body (`n ≥ 1` iterations). -/
private def xorInnerTrace (fnOff : Nat) (outPtr inPtr ksPtr : BitVec 64) : Nat → List Effect
  | 0 => []
  | 1 =>
    let p := fun k => arm64TextBase + BitVec.ofNat 64 (fnOff + k)
    [.pc (p 0x04), .memRead inPtr 1,
     .pc (p 0x08),
     .pc (p 0x0c), .memRead ksPtr 1,
     .pc (p 0x10),
     .pc (p 0x14), .memWrite outPtr 1,
     .pc (p 0x18), .branch false]
  | n + 2 =>
    let p := fun k => arm64TextBase + BitVec.ofNat 64 (fnOff + k)
    [.pc (p 0x04), .memRead inPtr 1,
     .pc (p 0x08),
     .pc (p 0x0c), .memRead ksPtr 1,
     .pc (p 0x10),
     .pc (p 0x14), .memWrite outPtr 1,
     .pc (p 0x18), .branch true] ++
    xorInnerTrace fnOff (outPtr + 1#64) (inPtr + 1#64) (ksPtr + 1#64) (n + 1)

/-- Exact public CT trace of the full `cbz .. b.ne` XOR loop for any length `len`. -/
private def xorLoopTrace (fnOff : Nat) (outPtr inPtr ksPtr : BitVec 64) (len : Nat) : List Effect :=
  let p0 := arm64TextBase + BitVec.ofNat 64 fnOff
  match len with
  | 0 => [.pc p0, .branch true]
  | n + 1 => [.pc p0, .branch false] ++ xorInnerTrace fnOff outPtr inPtr ksPtr (n + 1)

private theorem trunc32_zext64_bv8 (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_zext64_32 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem bv8_eor_w32_zext64 (a k : BitVec 8) :
    ((k.zeroExtend 64 ^^^ a.zeroExtend 64).truncate 32).zeroExtend 64 =
      (a ^^^ k).zeroExtend 64 := by
  have h1 : k.zeroExtend 64 ^^^ a.zeroExtend 64 = (a ^^^ k).zeroExtend 64 := by
    simp only [BitVec.zeroExtend, ← BitVec.setWidth_xor, BitVec.xor_comm k a]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  have hlt : (a ^^^ k).toNat < 256 := (a ^^^ k).isLt
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

private theorem bv8_zext64_trunc8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 8 = b := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem subPState_z_eq (a b : BitVec 64) :
    (subPState a b).z = (a - b == 0#64) := by
  simp only [subPState, AddWithCarry]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat, ↓reduceIte]
  have ha := a.isLt; have hb := b.isLt
  omega

private theorem xorInner_reachesEffAt {onExit : ProcessOutcome → List Effect → Prop}
    (fnOff : Nat) (hfn4 : fnOff % 4 = 0) (hfnB : fnOff + 0x1c ≤ arm64TextLen)
    (hbody : (arm64TextBytes.drop fnOff).take 0x1c = xorLoopBytes)
    (dqDit : Dfrac) (F : AtomSep.SepProp)
    (outBs inBs ksBs : List (BitVec 8))
    (hne : 0 < outBs.length) (hfit : outBs.length < 2 ^ 64)
    (hEqIn : inBs.length = outBs.length) (hEqKs : ksBs.length = outBs.length)
    (rb : MachineRegs) (outPtr inPtr ksPtr : BitVec 64)
    (hx0 : rb.x0 = outPtr) (hx1 : rb.x1 = inPtr) (hx2 : rb.x2 = ksPtr)
    (hx3 : rb.x3 = BitVec.ofNat 64 outBs.length)
    (ct0 : List Effect) :
    ∃ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' ∧ rb'.x18 = rb.x18 ∧ rb'.x30 = rb.x30 ∧
      ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x04))
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
          ditOwn dqDit true ∗ regsOwn rb ∗
          ptsTo outPtr .full outBs ∗ ptsTo inPtr .full inBs ∗ ptsTo ksPtr .full ksBs ∗ F)
        (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x1c))
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ xorInnerTrace fnOff outPtr inPtr ksPtr outBs.length) ∗
          ditOwn dqDit true ∗ regsOwn rb' ∗
          ptsTo outPtr .full (xorBytes inBs ksBs) ∗ ptsTo inPtr .full inBs ∗
          ptsTo ksPtr .full ksBs ∗ F) := by
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  induction outBs generalizing inBs ksBs rb outPtr inPtr ksPtr ct0 F with
  | nil => simp at hne
  | cons ob oRest ih =>
    cases inBs with
    | nil => simp at hEqIn
    | cons ab aRest =>
      cases ksBs with
      | nil => simp at hEqKs
      | cons kb kRest =>
        have hEqIn' : aRest.length = oRest.length := by simpa using hEqIn
        have hEqKs' : kRest.length = oRest.length := by simpa using hEqKs
        have hfit' : oRest.length < 2 ^ 64 := by simp at hfit; omega
        have hpc4 : (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x04)) + 4#64 =
            arm64TextBase + BitVec.ofNat 64 (fnOff + 0x08) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hpc8 : (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x08)) + 4#64 =
            arm64TextBase + BitVec.ofNat 64 (fnOff + 0x0c) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hpcc : (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x0c)) + 4#64 =
            arm64TextBase + BitVec.ofNat 64 (fnOff + 0x10) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hpc10 : (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x10)) + 4#64 =
            arm64TextBase + BitVec.ofNat 64 (fnOff + 0x14) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hpc14 : (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x14)) + 4#64 =
            arm64TextBase + BitVec.ofNat 64 (fnOff + 0x18) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hpc18_fall : (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x18)) + 4#64 =
            arm64TextBase + BitVec.ofNat 64 (fnOff + 0x1c) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hpc18_back : (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x18)) + 0xffffffffffffffec#64 =
            arm64TextBase + BitVec.ofNat 64 (fnOff + 0x04) := by
          have h1 : BitVec.ofNat 64 (fnOff + 0x18) + 0xffffffffffffffec#64 =
              BitVec.ofNat 64 (fnOff + 0x04) := by
            rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]; rfl
          rw [BitVec.add_assoc, h1]
        have hsub1 : BitVec.ofNat 64 (oRest.length + 1) - 1#64 = BitVec.ofNat 64 oRest.length := by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
        let p := fun k => arm64TextBase + BitVec.ofNat 64 (fnOff + k)
        let rb1 : MachineRegs := { rb with x1 := inPtr + 1#64, x8 := ab.zeroExtend 64 }
        let ps2 : PState := subPState (BitVec.ofNat 64 (oRest.length + 1)) 1#64
        let rb2 : MachineRegs := { rb1 with x3 := BitVec.ofNat 64 oRest.length, pstate := ps2 }
        let rb3 : MachineRegs := { rb2 with x2 := ksPtr + 1#64, x9 := kb.zeroExtend 64 }
        let rb4 : MachineRegs := { rb3 with x8 := (ab ^^^ kb).zeroExtend 64 }
        let rb5 : MachineRegs := { rb4 with x0 := outPtr + 1#64 }
        have hcs5 : CalleeSavedPreserved rb rb5 ∧ rb5.x18 = rb.x18 ∧ rb5.x30 = rb.x30 :=
          ⟨{}, rfl, rfl⟩
        have h1_12 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
        have hs1 := step_mem_read_ct_unbounded_ctx (onExit := onExit)
          (off := fnOff + 0x04) (w := 0x38401428#32)
          (nextPc := p 0x08) (ea := inPtr) (rb := rb) (rb' := rb1)
          (dq := .full) (dqDit := dqDit) (width := 1) (bs := [ab]) (ct0 := ct0)
          (effs := [.memRead inPtr 1])
          arm64TextBytes_len_le (by rw [hlenEq]; omega) rfl (align4_textOff _ (by omega))
          (xorLoop_word_slice hbody 0x04 _ (by decide) (by decide)) dec_xor_ldrb1
          rfl
          (by eff_eval_gpr; rw [hx1])
          rfl
          (by eff_eval_gpr; rw [hx1, hpc4]; simp only [List.getD_cons_zero, trunc32_zext64_bv8]; rfl)
          (by eff_eval_gpr; rw [hx1])
        have hs2 := step_pure_ct_unbounded_ctx (onExit := onExit)
          (off := fnOff + 0x08) (w := 0xf1000463#32)
          (nextPc := p 0x0c) (rb := rb1) (rb' := rb2) (dq := dqDit)
          (ct0 := ct0 ++ [.pc (p 0x04), .memRead inPtr 1])
          arm64TextBytes_len_le (by rw [hlenEq]; omega) rfl (align4_textOff _ (by omega))
          (xorLoop_word_slice hbody 0x08 _ (by decide) (by decide)) dec_xor_subs
          (by eff_eval_gpr; dsimp only [rb1]; rw [hx3, List.length_cons, h1_12, hsub1, hpc8])
        have hs3 := step_mem_read_ct_unbounded_ctx (onExit := onExit)
          (off := fnOff + 0x0c) (w := 0x38401449#32)
          (nextPc := p 0x10) (ea := ksPtr) (rb := rb2) (rb' := rb3)
          (dq := .full) (dqDit := dqDit) (width := 1) (bs := [kb])
          (ct0 := ct0 ++ [.pc (p 0x04), .memRead inPtr 1, .pc (p 0x08)])
          (effs := [.memRead ksPtr 1])
          arm64TextBytes_len_le (by rw [hlenEq]; omega) rfl (align4_textOff _ (by omega))
          (xorLoop_word_slice hbody 0x0c _ (by decide) (by decide)) dec_xor_ldrb2
          rfl
          (by eff_eval_gpr; dsimp only [rb2, rb1]; rw [hx2])
          rfl
          (by eff_eval_gpr; dsimp only [rb2, rb1]; rw [hx2, hpcc]; simp only [List.getD_cons_zero, trunc32_zext64_bv8]; rfl)
          (by eff_eval_gpr; dsimp only [rb2, rb1]; rw [hx2])
        have hs4 := step_pure_ct_unbounded_ctx (onExit := onExit)
          (off := fnOff + 0x10) (w := 0x4a080128#32)
          (nextPc := p 0x14) (rb := rb3) (rb' := rb4) (dq := dqDit)
          (ct0 := ct0 ++ [.pc (p 0x04), .memRead inPtr 1, .pc (p 0x08), .pc (p 0x0c), .memRead ksPtr 1])
          arm64TextBytes_len_le (by rw [hlenEq]; omega) rfl (align4_textOff _ (by omega))
          (xorLoop_word_slice hbody 0x10 _ (by decide) (by decide)) dec_xor_eor
          (by eff_eval_gpr; dsimp only [rb3, rb2, rb1]; rw [hpc10]
              simp only [trunc32_zext64_bv8, bv8_eor_w32_zext64]; rfl)
        have hs5 := step_mem_write_ct_unbounded_ctx (onExit := onExit)
          (off := fnOff + 0x14) (w := 0x38001408#32)
          (nextPc := p 0x18) (ea := outPtr) (rb := rb4) (rb' := rb5)
          (oldBs := [ob]) (newBs := [ab ^^^ kb]) (dqDit := dqDit)
          (ct0 := ct0 ++ [.pc (p 0x04), .memRead inPtr 1, .pc (p 0x08), .pc (p 0x0c),
            .memRead ksPtr 1, .pc (p 0x10)])
          (effs := [.memWrite outPtr 1])
          arm64TextBytes_len_le (by rw [hlenEq]; omega) rfl (align4_textOff _ (by omega))
          (xorLoop_word_slice hbody 0x14 _ (by decide) (by decide)) dec_xor_strb
          rfl
          (by eff_eval_gpr; dsimp only [rb4, rb3, rb2, rb1]; rw [hx0, hpc14, bv8_zext64_trunc8])
          rfl
          (by eff_eval_gpr; dsimp only [rb4, rb3, rb2, rb1]; rw [hx0])
        have hsplitOut : ptsTo outPtr .full (ob :: oRest) =
            (ptsTo outPtr .full [ob] ∗ ptsTo (outPtr + 1#64) .full oRest) := by
          have h1 : ob :: oRest = [ob] ++ oRest := rfl
          rw [h1, ptsTo_append (by simp at hfit ⊢; omega)]; simp
        have hsplitIn : ptsTo inPtr .full (ab :: aRest) =
            (ptsTo inPtr .full [ab] ∗ ptsTo (inPtr + 1#64) .full aRest) := by
          have h1 : ab :: aRest = [ab] ++ aRest := rfl
          rw [h1, ptsTo_append (by simp at hfit hEqIn ⊢; omega)]; simp
        have hsplitKs : ptsTo ksPtr .full (kb :: kRest) =
            (ptsTo ksPtr .full [kb] ∗ ptsTo (ksPtr + 1#64) .full kRest) := by
          have h1 : kb :: kRest = [kb] ++ kRest := rfl
          rw [h1, ptsTo_append (by simp at hfit hEqKs ⊢; omega)]; simp
        let ctMid := ct0 ++ [.pc (p 0x04), .memRead inPtr 1, .pc (p 0x08), .pc (p 0x0c),
          .memRead ksPtr 1, .pc (p 0x10), .pc (p 0x14), .memWrite outPtr 1]
        have hbody5 : ReachesEffAt onExit (p 0x04)
            (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
              ditOwn dqDit true ∗ regsOwn rb ∗
              ptsTo outPtr .full [ob] ∗ ptsTo (outPtr + 1#64) .full oRest ∗
              ptsTo inPtr .full [ab] ∗ ptsTo (inPtr + 1#64) .full aRest ∗
              ptsTo ksPtr .full [kb] ∗ ptsTo (ksPtr + 1#64) .full kRest ∗ F)
            (p 0x18)
            (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ctMid ∗
              ditOwn dqDit true ∗ regsOwn rb5 ∗
              ptsTo outPtr .full [ab ^^^ kb] ∗ ptsTo (outPtr + 1#64) .full oRest ∗
              ptsTo inPtr .full [ab] ∗ ptsTo (inPtr + 1#64) .full aRest ∗
              ptsTo ksPtr .full [kb] ∗ ptsTo (ksPtr + 1#64) .full kRest ∗ F) := by
          have hf1 := ReachesEffAt.frame
            (ptsTo outPtr .full [ob] ∗ ptsTo (outPtr + 1#64) .full oRest ∗
             ptsTo (inPtr + 1#64) .full aRest ∗
             ptsTo ksPtr .full [kb] ∗ ptsTo (ksPtr + 1#64) .full kRest ∗ F) hs1
          have hf2 := ReachesEffAt.frame
            (ptsTo outPtr .full [ob] ∗ ptsTo (outPtr + 1#64) .full oRest ∗
             ptsTo inPtr .full [ab] ∗ ptsTo (inPtr + 1#64) .full aRest ∗
             ptsTo ksPtr .full [kb] ∗ ptsTo (ksPtr + 1#64) .full kRest ∗ F) hs2
          have hf3 := ReachesEffAt.frame
            (ptsTo outPtr .full [ob] ∗ ptsTo (outPtr + 1#64) .full oRest ∗
             ptsTo inPtr .full [ab] ∗ ptsTo (inPtr + 1#64) .full aRest ∗
             ptsTo (ksPtr + 1#64) .full kRest ∗ F) hs3
          have hf4 := ReachesEffAt.frame
            (ptsTo outPtr .full [ob] ∗ ptsTo (outPtr + 1#64) .full oRest ∗
             ptsTo inPtr .full [ab] ∗ ptsTo (inPtr + 1#64) .full aRest ∗
             ptsTo ksPtr .full [kb] ∗ ptsTo (ksPtr + 1#64) .full kRest ∗ F) hs4
          have hf5 := ReachesEffAt.frame
            (ptsTo (outPtr + 1#64) .full oRest ∗
             ptsTo inPtr .full [ab] ∗ ptsTo (inPtr + 1#64) .full aRest ∗
             ptsTo ksPtr .full [kb] ∗ ptsTo (ksPtr + 1#64) .full kRest ∗ F) hs5
          have h12 := ReachesEffAt.bind hf1
            (ReachesEffAt.conseq (by sep_perm) hf2 (Entails.refl _))
          have h123 := ReachesEffAt.bind h12
            (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
              hf3 (Entails.refl _))
          have h1234 := ReachesEffAt.bind h123
            (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
              hf4 (Entails.refl _))
          have h12345 := ReachesEffAt.bind h1234
            (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
              hf5 (Entails.refl _))
          exact ReachesEffAt.conseq (by sep_perm) h12345
            (by simp only [List.append_assoc, List.cons_append, List.nil_append, ctMid]; sep_perm)
        cases oRest with
        | nil =>
          cases aRest with
          | cons _ _ => simp at hEqIn'
          | nil =>
            cases kRest with
            | cons _ _ => simp at hEqKs'
            | nil =>
              have hs6 := step_condBr_ct_unbounded_ctx (onExit := onExit)
                (off := fnOff + 0x18) (w := 0x54ffff61#32)
                (nextPc := p 0x1c) (rb := rb5) (rb' := rb5) (taken := false)
                (dq := dqDit) (ct0 := ctMid)
                arm64TextBytes_len_le (by rw [hlenEq]; omega) rfl (align4_textOff _ (by omega))
                (xorLoop_word_slice hbody 0x18 _ (by decide) (by decide)) dec_xor_bne
                (by eff_eval_gpr
                    simp only [rb5, rb4, rb3, rb2, ps2, ConditionHolds, subPState_z_eq, hsub1,
                      hpc18_fall]; rfl)
                (by simp only [condBrTaken?, rb5, rb4, rb3, rb2, ps2, ConditionHolds,
                      subPState_z_eq, hsub1]; rfl)
              refine ⟨rb5, hcs5.1, hcs5.2.1, hcs5.2.2, ?_⟩
              rw [hsplitOut, hsplitIn, hsplitKs]
              simp only [xorBytes, List.zipWith_cons_cons, List.zipWith_nil_left,
                List.length_singleton, xorInnerTrace]
              have hnilOut : ptsTo (outPtr + 1#64) .full [] = AtomSep.emp := ptsTo_nil _ .full
              have hf6 := ReachesEffAt.frame
                (ptsTo outPtr .full [ab ^^^ kb] ∗ ptsTo (outPtr + 1#64) .full [] ∗
                 ptsTo inPtr .full [ab] ∗ ptsTo (inPtr + 1#64) .full [] ∗
                 ptsTo ksPtr .full [kb] ∗ ptsTo (ksPtr + 1#64) .full [] ∗ F) hs6
              have hfin := ReachesEffAt.bind hbody5
                (ReachesEffAt.conseq (by sep_perm) hf6 (Entails.refl _))
              refine ReachesEffAt.conseq (by sep_perm) hfin ?_
              simp only [ctMid, List.append_assoc, List.cons_append, List.nil_append, p, hnilOut,
                emp_sepConj]
              sep_perm
        | cons o2 oRest2 =>
          have hne0 : BitVec.ofNat 64 (o2 :: oRest2).length ≠ 0#64 := by
            intro h0
            have := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit'] at this
            simp at this
          have hbeq0 : (BitVec.ofNat 64 (o2 :: oRest2).length == 0#64) = false :=
            beq_false_of_ne hne0
          have hs6 := step_condBr_ct_unbounded_ctx (onExit := onExit)
            (off := fnOff + 0x18) (w := 0x54ffff61#32)
            (nextPc := p 0x04) (rb := rb5) (rb' := rb5) (taken := true)
            (dq := dqDit) (ct0 := ctMid)
            arm64TextBytes_len_le (by rw [hlenEq]; omega) rfl (align4_textOff _ (by omega))
            (xorLoop_word_slice hbody 0x18 _ (by decide) (by decide)) dec_xor_bne
            (by eff_eval_gpr
                simp only [rb5, rb4, rb3, rb2, ps2, ConditionHolds, subPState_z_eq, hsub1, hbeq0,
                  Bool.not_false, ↓reduceIte, hpc18_back, p])
            (by simp only [condBrTaken?, rb5, rb4, rb3, rb2, ps2, ConditionHolds, subPState_z_eq,
                  hsub1, hbeq0, Bool.not_false])
          let ctNext := ctMid ++ [.pc (p 0x18), .branch true]
          let F_next := ptsTo outPtr .full [ab ^^^ kb] ∗ ptsTo inPtr .full [ab] ∗
            ptsTo ksPtr .full [kb] ∗ F
          obtain ⟨rbFinal, hcsF, hx18F, hx30F, hih⟩ := ih F_next aRest kRest (by simp) hfit' hEqIn' hEqKs'
            rb5 (outPtr + 1#64) (inPtr + 1#64) (ksPtr + 1#64) rfl rfl rfl rfl ctNext
          refine ⟨rbFinal, CalleeSavedPreserved.trans hcs5.1 hcsF, hx18F.trans hcs5.2.1,
            hx30F.trans hcs5.2.2, ?_⟩
          have hsplitOutNew : ptsTo outPtr .full ((ab ^^^ kb) :: xorBytes aRest kRest) =
              (ptsTo outPtr .full [ab ^^^ kb] ∗ ptsTo (outPtr + 1#64) .full (xorBytes aRest kRest)) := by
            have h1 : (ab ^^^ kb) :: xorBytes aRest kRest = [ab ^^^ kb] ++ xorBytes aRest kRest := rfl
            rw [h1, ptsTo_append (by rw [xorBytes_length (by omega)]; simp at hfit hEqIn ⊢; omega)]; simp
          rw [hsplitOut, hsplitIn, hsplitKs]
          have hxorCons : xorBytes (ab :: aRest) (kb :: kRest) =
              (ab ^^^ kb) :: xorBytes aRest kRest := rfl
          rw [hxorCons, hsplitOutNew]
          have htrEq : ctNext ++ xorInnerTrace fnOff (outPtr + 1#64) (inPtr + 1#64) (ksPtr + 1#64)
                (o2 :: oRest2).length =
              ct0 ++ xorInnerTrace fnOff outPtr inPtr ksPtr (ob :: o2 :: oRest2).length := by
            simp only [ctNext, ctMid, xorInnerTrace, List.length_cons, List.append_assoc,
              List.cons_append, List.nil_append, p]
          rw [← htrEq]
          have hf6 := ReachesEffAt.frame
            (ptsTo outPtr .full [ab ^^^ kb] ∗ ptsTo (outPtr + 1#64) .full (o2 :: oRest2) ∗
             ptsTo inPtr .full [ab] ∗ ptsTo (inPtr + 1#64) .full aRest ∗
             ptsTo ksPtr .full [kb] ∗ ptsTo (ksPtr + 1#64) .full kRest ∗ F) hs6
          have hstep6 := ReachesEffAt.bind hbody5
            (ReachesEffAt.conseq (by sep_perm) hf6 (Entails.refl _))
          have hstepAll := ReachesEffAt.bind hstep6
            (ReachesEffAt.conseq (by dsimp only [F_next, ctNext]; sep_perm) hih (Entails.refl _))
          exact ReachesEffAt.conseq (by sep_perm) hstepAll (by dsimp only [F_next]; sep_perm)

/-- Full `cbz .. b.ne` XOR loop (`len = 0` or `len ≥ 1`), reusable by BOTH `chacha20_xor_stream`
    and `aead_open`'s accept path. -/
private theorem xorLoop_reachesEffAt {onExit : ProcessOutcome → List Effect → Prop}
    (fnOff : Nat) (hfn4 : fnOff % 4 = 0) (hfnB : fnOff + 0x1c ≤ arm64TextLen)
    (hbody : (arm64TextBytes.drop fnOff).take 0x1c = xorLoopBytes)
    (dqDit : Dfrac) (F : AtomSep.SepProp)
    (outBs inBs ksBs : List (BitVec 8))
    (hfit : outBs.length < 2 ^ 64)
    (hEqIn : inBs.length = outBs.length) (hEqKs : ksBs.length = outBs.length)
    (rb : MachineRegs) (outPtr inPtr ksPtr : BitVec 64)
    (hx0 : rb.x0 = outPtr) (hx1 : rb.x1 = inPtr) (hx2 : rb.x2 = ksPtr)
    (hx3 : rb.x3 = BitVec.ofNat 64 outBs.length)
    (ct0 : List Effect) :
    ∃ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' ∧ rb'.x18 = rb.x18 ∧ rb'.x30 = rb.x30 ∧
      ReachesEffAt onExit (arm64TextBase + BitVec.ofNat 64 fnOff)
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
          ditOwn dqDit true ∗ regsOwn rb ∗
          ptsTo outPtr .full outBs ∗ ptsTo inPtr .full inBs ∗ ptsTo ksPtr .full ksBs ∗ F)
        (arm64TextBase + BitVec.ofNat 64 (fnOff + 0x1c))
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ xorLoopTrace fnOff outPtr inPtr ksPtr outBs.length) ∗
          ditOwn dqDit true ∗ regsOwn rb' ∗
          ptsTo outPtr .full (xorBytes inBs ksBs) ∗ ptsTo inPtr .full inBs ∗
          ptsTo ksPtr .full ksBs ∗ F) := by
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  let p := fun k => arm64TextBase + BitVec.ofNat 64 (fnOff + k)
  have hpc0_taken : (arm64TextBase + BitVec.ofNat 64 fnOff) + 0x1c#64 = p 0x1c := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpc0_fall : (arm64TextBase + BitVec.ofNat 64 fnOff) + 4#64 = p 0x04 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  cases outBs with
  | nil =>
    cases inBs with
    | cons _ _ => simp at hEqIn
    | nil =>
      cases ksBs with
      | cons _ _ => simp at hEqKs
      | nil =>
        have hx3' : rb.x3 = 0#64 := hx3
        have hs0 := step_condBr_ct_unbounded_ctx (onExit := onExit)
          (off := fnOff) (w := 0xb40000e3#32)
          (nextPc := p 0x1c) (rb := rb) (rb' := rb) (taken := true)
          (dq := dqDit) (ct0 := ct0)
          arm64TextBytes_len_le (by rw [hlenEq]; omega) rfl (align4_textOff _ hfn4)
          (by simpa using xorLoop_word_slice hbody 0 _ (by decide) (by decide)) dec_xor_cbz
          (by eff_eval_gpr; simp only [hx3', hpc0_taken]; rfl)
          (by simp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64,
                MachineRegs.readGpr, hx3']; rfl)
        refine ⟨rb, CalleeSavedPreserved.refl rb, rfl, rfl, ?_⟩
        have hf0 := ReachesEffAt.frame
          (ptsTo outPtr .full [] ∗ ptsTo inPtr .full [] ∗ ptsTo ksPtr .full [] ∗ F) hs0
        exact ReachesEffAt.conseq (by sep_perm) hf0
          (by simp only [xorBytes, List.zipWith_nil_left, xorLoopTrace, List.length_nil]; sep_perm)
  | cons ob oRest =>
    have hne0 : BitVec.ofNat 64 (ob :: oRest).length ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit] at this
      simp at this
    have hbeq0 : (BitVec.ofNat 64 (ob :: oRest).length == 0#64) = false :=
      beq_false_of_ne hne0
    have hs0 := step_condBr_ct_unbounded_ctx (onExit := onExit)
      (off := fnOff) (w := 0xb40000e3#32)
      (nextPc := p 0x04) (rb := rb) (rb' := rb) (taken := false)
      (dq := dqDit) (ct0 := ct0)
      arm64TextBytes_len_le (by rw [hlenEq]; omega) rfl (align4_textOff _ hfn4)
      (by simpa using xorLoop_word_slice hbody 0 _ (by decide) (by decide)) dec_xor_cbz
      (by eff_eval_gpr; simp only [hx3, hbeq0, Bool.false_eq_true, ↓reduceIte, hpc0_fall, p])
      (by change some (rb.x3 == 0#64) = some false; rw [hx3, hbeq0])
    obtain ⟨rb', hcs, hx18, hx30, hinner⟩ := xorInner_reachesEffAt (onExit := onExit)
      fnOff hfn4 hfnB hbody dqDit F (ob :: oRest) inBs ksBs (by simp) hfit hEqIn hEqKs
      rb outPtr inPtr ksPtr hx0 hx1 hx2 hx3
      (ct0 ++ [.pc (arm64TextBase + BitVec.ofNat 64 fnOff), .branch false])
    refine ⟨rb', hcs, hx18, hx30, ?_⟩
    have hf0 := ReachesEffAt.frame
      (ptsTo outPtr .full (ob :: oRest) ∗ ptsTo inPtr .full inBs ∗ ptsTo ksPtr .full ksBs ∗ F) hs0
    have hboth := ReachesEffAt.bind hf0 (ReachesEffAt.conseq (by sep_perm) hinner (Entails.refl _))
    exact ReachesEffAt.conseq (by sep_perm) hboth
      (by simp only [xorLoopTrace, List.length_cons, List.append_assoc]; sep_perm)

/-- Helper: every `.pc p` in `xorLoopTrace` is an `rx` non-`STXR` word in `m` and trace is `noSvc`. -/
private theorem xorLoopTrace_noSvc_noStxr {m : Memory} {fnOff : Nat}
    {outPtr inPtr ksPtr : BitVec 64} {len : Nat}
    (hcode : CodeBytesLoaded arm64TextBase arm64TextBytes m)
    (hfn4 : fnOff % 4 = 0) (hfnB : fnOff + 0x1c ≤ arm64TextLen)
    (hbody : (arm64TextBytes.drop fnOff).take 0x1c = xorLoopBytes) :
    noSvcEffects (xorLoopTrace fnOff outPtr inPtr ksPtr len) ∧
    (∀ pc0, Effect.pc pc0 ∈ xorLoopTrace fnOff outPtr inPtr ksPtr len →
      isRxWord m pc0 = true ∧
      ∀ inst, fetchMemStatic m pc0 = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) := by
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  have hcheck : ∀ (idx : Nat) (w : BitVec 32) (inst : Instr),
      idx % 4 = 0 → idx + 4 ≤ 0x1c →
      (xorLoopBytes.drop idx).take 4 = leBytes32 w →
      Arm64.decode w = some inst →
      isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false →
      isRxWord m (arm64TextBase + BitVec.ofNat 64 (fnOff + idx)) = true ∧
      ∀ inst', fetchMemStatic m (arm64TextBase + BitVec.ofNat 64 (fnOff + idx)) = some inst' →
        isStxrInstr inst' = false ∧ isFpsrWriteInstr inst' = false := fun idx w inst hi4 hiB hw hdec hns => by
    refine ⟨codeBytesLoaded_isRxWord hcode (by rw [hlenEq]; omega), fun inst' hf => ?_⟩
    have hf' := codeBytesLoaded_fetchMemStatic hcode (by rw [hlenEq]; omega)
      (align4_textOff _ (by omega)) (xorLoop_word_slice hbody idx w hiB hw)
    rw [hf', hdec] at hf; injection hf with hi; subst hi; exact hns
  have hinner : ∀ n o i k,
      noSvcEffects (xorInnerTrace fnOff o i k n) ∧
      (∀ pc0, Effect.pc pc0 ∈ xorInnerTrace fnOff o i k n →
        isRxWord m pc0 = true ∧
        ∀ inst, fetchMemStatic m pc0 = some inst →
          isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) := by
    intro n
    induction n with
    | zero => intro o i k; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | succ m0 ih =>
      intro o i k
      cases m0 with
      | zero =>
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [xorInnerTrace, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro pc0 hmem
          simp only [xorInnerTrace, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with h | h | h | h | h | h <;> (injection h with h; subst h)
          · exact hcheck 0x04 _ _ (by decide) (by decide) (by decide) dec_xor_ldrb1 ⟨rfl, rfl⟩
          · exact hcheck 0x08 _ _ (by decide) (by decide) (by decide) dec_xor_subs ⟨rfl, rfl⟩
          · exact hcheck 0x0c _ _ (by decide) (by decide) (by decide) dec_xor_ldrb2 ⟨rfl, rfl⟩
          · exact hcheck 0x10 _ _ (by decide) (by decide) (by decide) dec_xor_eor ⟨rfl, rfl⟩
          · exact hcheck 0x14 _ _ (by decide) (by decide) (by decide) dec_xor_strb ⟨rfl, rfl⟩
          · exact hcheck 0x18 _ _ (by decide) (by decide) (by decide) dec_xor_bne ⟨rfl, rfl⟩
      | succ m1 =>
        obtain ⟨ih1, ih2⟩ := ih (o + 1#64) (i + 1#64) (k + 1#64)
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [xorInnerTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | htail
          all_goals first | rfl | exact ih1 e htail
        · intro pc0 hmem
          simp only [xorInnerTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            false_or, reduceCtorEq] at hmem
          rcases hmem with (h | h | h | h | h | h) | htail
          · injection h with h; subst h; exact hcheck 0x04 _ _ (by decide) (by decide) (by decide) dec_xor_ldrb1 ⟨rfl, rfl⟩
          · injection h with h; subst h; exact hcheck 0x08 _ _ (by decide) (by decide) (by decide) dec_xor_subs ⟨rfl, rfl⟩
          · injection h with h; subst h; exact hcheck 0x0c _ _ (by decide) (by decide) (by decide) dec_xor_ldrb2 ⟨rfl, rfl⟩
          · injection h with h; subst h; exact hcheck 0x10 _ _ (by decide) (by decide) (by decide) dec_xor_eor ⟨rfl, rfl⟩
          · injection h with h; subst h; exact hcheck 0x14 _ _ (by decide) (by decide) (by decide) dec_xor_strb ⟨rfl, rfl⟩
          · injection h with h; subst h; exact hcheck 0x18 _ _ (by decide) (by decide) (by decide) dec_xor_bne ⟨rfl, rfl⟩
          · exact ih2 pc0 htail
  cases len with
  | zero =>
    refine ⟨by intro e he; simp only [xorLoopTrace, List.mem_cons, List.not_mem_nil, or_false] at he
               rcases he with rfl | rfl <;> rfl,
      fun pc0 hmem => ?_⟩
    simp only [xorLoopTrace, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hmem
    injection hmem with h; subst h
    simpa using hcheck 0 _ _ (by decide) (by decide) (by decide) dec_xor_cbz ⟨rfl, rfl⟩
  | succ n =>
    obtain ⟨h1, h2⟩ := hinner (n + 1) outPtr inPtr ksPtr
    refine ⟨by intro e he
               simp only [xorLoopTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
               rcases he with (rfl | rfl) | ht
               · rfl
               · rfl
               · exact h1 e ht,
      fun pc0 hmem => ?_⟩
    simp only [xorLoopTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq] at hmem
    rcases hmem with h | ht
    · injection h with h; subst h
      simpa using hcheck 0 _ _ (by decide) (by decide) (by decide) dec_xor_cbz ⟨rfl, rfl⟩
    · exact h2 pc0 ht

/-- Public stream length (`len < 2 ^ 32`, supporting buffers up to 4 GiB). -/
abbrev StreamLen : Type := { n : Nat // n < 2 ^ 32 }

/-- Secret inputs to `chacha20_xor_stream`: `(out0, inBytes, ksBytes)` each of public length `p.val`. -/
structure XorStreamSec (p : StreamLen) where
  out0 : { bs : List (BitVec 8) // bs.length = p.val }
  inBs : { bs : List (BitVec 8) // bs.length = p.val }
  ksBs : { bs : List (BitVec 8) // bs.length = p.val }

/-- AAPCS64 pointer layout `(outPtr, inPtr, ksPtr)` for `chacha20_xor_stream`. -/
structure XorStreamLayout where
  outPtr : BitVec 64
  inPtr  : BitVec 64
  ksPtr  : BitVec 64

/-- AAPCS64 `FnEncoding` for `chacha20_xor_stream(out, in, ks, len)` on real compiled code. -/
@[expose] def chacha20XorEnc :
    FnEncoding XorStreamLayout StreamLen XorStreamSec (fun _ => List (BitVec 8)) where
  validLayout _ loc p :=
    loc.outPtr.toNat + p.val ≤ USER_VA_LIMIT ∧
    loc.inPtr.toNat + p.val ≤ USER_VA_LIMIT ∧
    loc.ksPtr.toNat + p.val ≤ USER_VA_LIMIT ∧
    (∀ i, i < p.val → ¬ ((0x200000#64).toNat ≤ (loc.outPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.outPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.val → ¬ ((0x200000#64).toNat ≤ (loc.inPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.inPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.val → ¬ ((0x200000#64).toNat ≤ (loc.ksPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.ksPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    rangesDisjoint loc.outPtr p.val loc.inPtr p.val ∧
    rangesDisjoint loc.outPtr p.val loc.ksPtr p.val ∧
    rangesDisjoint loc.inPtr p.val loc.ksPtr p.val
  pre loc p s s0 :=
    ⌜s0.readReg64 .x0 = loc.outPtr ∧ s0.readReg64 .x1 = loc.inPtr ∧
     s0.readReg64 .x2 = loc.ksPtr ∧ s0.readReg64 .x3 = BitVec.ofNat 64 p.val⌝ ∗
    (loc.outPtr ↦ₛ s.out0.val) ∗ (loc.inPtr ↦ₛ s.inBs.val) ∗ (loc.ksPtr ↦ₛ s.ksBs.val)
  post loc _ s out _ _ :=
    (loc.outPtr ↦ₛ out) ∗ (loc.inPtr ↦ₛ s.inBs.val) ∗ (loc.ksPtr ↦ₛ s.ksBs.val)

private theorem dsl_sep_pure_left {φ : Prop} {P : Specs.Dsl.SepProp} (hφ : φ) :
    (⌜φ⌝ ∗ P) = P := by
  apply Specs.Dsl.SepProp.ext; funext h; apply propext
  constructor
  · rintro ⟨h1, h2, _, rfl, ⟨rfl, _⟩, hp⟩; rwa [dsl_heap_union_empty_left]
  · intro hp
    exact ⟨Specs.Dsl.Heap.empty, h, dsl_heap_empty_disjoint h,
      (dsl_heap_union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

private theorem dsl_sat_pure_elim {m : Memory} {φ : Prop} {P : Specs.Dsl.SepProp}
    (hsat : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ (m ⊨ P) := by
  rcases hsat with ⟨_, ⟨_, h2, _, rfl, ⟨rfl, hφ⟩, hp⟩, hm⟩
  rw [dsl_heap_union_empty_left] at hm
  exact ⟨hφ, h2, hp, hm⟩

private theorem sat_patchRwBytesOnly_2 {m : Memory} {a1 a2 : BitVec 64}
    {b1 b2 c1 c2 : List (BitVec 8)} {R : Specs.Dsl.SepProp}
    (hb1 : a1.toNat + b1.length ≤ 2 ^ 64) (hb2 : a2.toNat + b2.length ≤ 2 ^ 64)
    (hl1 : c1.length = b1.length) (hl2 : c2.length = b2.length)
    (hsat : m ⊨ (a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗ R) :
    patchRwBytesOnlyList m [(a1, c1), (a2, c2)] ⊨ (a1 ↦ₛ c1) ∗ (a2 ↦ₛ c2) ∗ R := by
  have h1 := sat_patchRwBytesOnly_frame hb1 hl1 hsat
  rw [← dsl_sep_assoc, dsl_sep_comm (a1 ↦ₛ c1), dsl_sep_assoc] at h1
  have h2 := sat_patchRwBytesOnly_frame hb2 hl2 h1
  rw [← dsl_sep_assoc, dsl_sep_comm (a2 ↦ₛ c2), dsl_sep_assoc] at h2
  simpa [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil] using h2

private theorem sat_patchRwBytesOnly_3 {m : Memory} {a1 a2 a3 : BitVec 64}
    {b1 b2 b3 c1 c2 c3 : List (BitVec 8)} {R : Specs.Dsl.SepProp}
    (hb1 : a1.toNat + b1.length ≤ 2 ^ 64) (hb2 : a2.toNat + b2.length ≤ 2 ^ 64)
    (hb3 : a3.toNat + b3.length ≤ 2 ^ 64)
    (hl1 : c1.length = b1.length) (hl2 : c2.length = b2.length) (hl3 : c3.length = b3.length)
    (hsat : m ⊨ (a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗ (a3 ↦ₛ b3) ∗ R) :
    patchRwBytesOnlyList m [(a1, c1), (a2, c2), (a3, c3)] ⊨
      (a1 ↦ₛ c1) ∗ (a2 ↦ₛ c2) ∗ (a3 ↦ₛ c3) ∗ R := by
  have h12 := sat_patchRwBytesOnly_2 hb1 hb2 hl1 hl2 hsat
  rw [← dsl_sep_assoc, ← dsl_sep_assoc, dsl_sep_comm ((a1 ↦ₛ c1) ∗ (a2 ↦ₛ c2)), dsl_sep_assoc] at h12
  have h3 := sat_patchRwBytesOnly_frame hb3 hl3 h12
  rw [← dsl_sep_assoc, dsl_sep_comm (a3 ↦ₛ c3), dsl_sep_assoc, dsl_sep_assoc] at h3
  simpa [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil] using h3

private theorem dsl_sep_swap12 (A B R : Specs.Dsl.SepProp) :
    (A ∗ B ∗ R) = (B ∗ A ∗ R) := by
  rw [← dsl_sep_assoc, dsl_sep_comm A B, dsl_sep_assoc]

private theorem sat_patchRwBytesOnly_5 {m : Memory} {a1 a2 a3 a4 a5 : BitVec 64}
    {b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 : List (BitVec 8)} {R : Specs.Dsl.SepProp}
    (hb1 : a1.toNat + b1.length ≤ 2 ^ 64) (hb2 : a2.toNat + b2.length ≤ 2 ^ 64)
    (hb3 : a3.toNat + b3.length ≤ 2 ^ 64) (hb4 : a4.toNat + b4.length ≤ 2 ^ 64)
    (hb5 : a5.toNat + b5.length ≤ 2 ^ 64)
    (hl1 : c1.length = b1.length) (hl2 : c2.length = b2.length) (hl3 : c3.length = b3.length)
    (hl4 : c4.length = b4.length) (hl5 : c5.length = b5.length)
    (hsat : m ⊨ (a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗ (a3 ↦ₛ b3) ∗ (a4 ↦ₛ b4) ∗ (a5 ↦ₛ b5) ∗ R) :
    patchRwBytesOnlyList m [(a1, c1), (a2, c2), (a3, c3), (a4, c4), (a5, c5)] ⊨
      (a1 ↦ₛ c1) ∗ (a2 ↦ₛ c2) ∗ (a3 ↦ₛ c3) ∗ (a4 ↦ₛ c4) ∗ (a5 ↦ₛ c5) ∗ R := by
  have h123 := sat_patchRwBytesOnly_3 hb1 hb2 hb3 hl1 hl2 hl3 hsat
  have hrw1 : ∀ (X1 X2 X3 X4 X5 R0 : Specs.Dsl.SepProp),
      (X1 ∗ X2 ∗ X3 ∗ X4 ∗ X5 ∗ R0) = (X4 ∗ X5 ∗ (X1 ∗ X2 ∗ X3) ∗ R0) := fun X1 X2 X3 X4 X5 R0 => by
    calc (X1 ∗ X2 ∗ X3 ∗ X4 ∗ X5 ∗ R0)
        = ((X1 ∗ X2 ∗ X3) ∗ (X4 ∗ X5) ∗ R0) := by simp only [dsl_sep_assoc]
      _ = ((X4 ∗ X5) ∗ (X1 ∗ X2 ∗ X3) ∗ R0) := dsl_sep_swap12 _ _ _
      _ = (X4 ∗ X5 ∗ (X1 ∗ X2 ∗ X3) ∗ R0) := by simp only [dsl_sep_assoc]
  rw [hrw1] at h123
  have h45 := sat_patchRwBytesOnly_2 hb4 hb5 hl4 hl5 h123
  rw [← hrw1] at h45
  simpa [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil] using h45

private theorem chacha20XorEnc_total {syms} :
    chacha20XorEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls
      (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
      0x201164#64 := by
  have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  refine totalOnSecrets_of_patchRw
    (hpub_vm := fun _ _ _ => rfl)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
    (mkLayout := fun _ => (0x500000000#64, ⟨0x100000000#64, 0x200000000#64, 0x300000000#64⟩))
    (hlayout_ok := fun p => by
      have hp := p.property
      have h1 : (0x100000000#64 : BitVec 64).toNat = 0x100000000 := by decide
      have h2 : (0x200000000#64 : BitVec 64).toNat = 0x200000000 := by decide
      have h3 : (0x300000000#64 : BitVec 64).toNat = 0x300000000 := by decide
      have hlimV : USER_VA_LIMIT = 2 ^ 48 := rfl
      refine ⟨by decide, by rw [h1, hlimV]; omega, by rw [h2, hlimV]; omega,
        by rw [h3, hlimV]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
      · intro i hi; simp only [BitVec.toNat_add, h2, BitVec.toNat_ofNat]; omega
      · intro i hi; simp only [BitVec.toNat_add, h3, BitVec.toNat_ofNat]; omega
      · intro x hx1 hx2; bv_omega
      · intro x hx1 hx2; bv_omega
      · intro x hx1 hx2; bv_omega)
    (baseMem := fun _ loc p => mkElfRwMem [(loc.outPtr, p.val), (loc.inPtr, p.val), (loc.ksPtr, p.val)])
    (baseOs := fun _ _ _ => {})
    (baseTpidr := fun _ _ _ => 0#64)
    (mkRegs := fun cenv loc p _ =>
      ((((RegFile.empty.write 30#5 cenv.lr).write 0#5 loc.outPtr).write 1#5 loc.inPtr).write
        2#5 loc.ksPtr).write 3#5 (BitVec.ofNat 64 p.val))
    (mkVRegs := fun _ _ _ _ => VRegFile.empty)
    (mkPatches := fun loc _ s => [(loc.outPtr, s.out0.val), (loc.inPtr, s.inBs.val), (loc.ksPtr, s.ksBs.val)])
    (hbase_wf := fun _ loc p _ hvl =>
      ⟨mkElfRwMem_userVa [(loc.outPtr, p.val), (loc.inPtr, p.val), (loc.ksPtr, p.val)]
        (by intro r hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            · exact hvl.1
            · exact hvl.2.1
            · exact hvl.2.2.1),
       by decide, by decide, rfl, rfl, rfl, mkElfRwMem_elfCodeLoaded _⟩)
    (hmkRegs_lr := fun _ _ _ _ => rfl)
    (hbase_pre := fun _ loc p _ _ _ _ s _ hvl _ => by
      let rs := [(loc.outPtr, p.val), (loc.inPtr, p.val), (loc.ksPtr, p.val)]
      obtain ⟨h0, hh0, _, _, _, hm0⟩ := mkElfRwMem_sat_zeroBufSep rs rs (fun _ h => h)
        (by intro r hr
            simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact Nat.le_trans hvl.1 hlim
            · exact Nat.le_trans hvl.2.1 hlim
            · exact Nat.le_trans hvl.2.2.1 hlim)
        (by intro r hr
            simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact hvl.2.2.2.1
            · exact hvl.2.2.2.2.1
            · exact hvl.2.2.2.2.2.1)
        (by simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
            exact ⟨⟨hvl.2.2.2.2.2.2.1, hvl.2.2.2.2.2.2.2.1⟩,
              hvl.2.2.2.2.2.2.2.2, fun _ h => False.elim h⟩)
      have hsat0 : mkElfRwMem rs ⊨
          (loc.outPtr ↦ₛ List.replicate p.val 0#8) ∗
          (loc.inPtr ↦ₛ List.replicate p.val 0#8) ∗
          (loc.ksPtr ↦ₛ List.replicate p.val 0#8) ∗ Specs.Dsl.emp := ⟨h0, hh0, hm0⟩
      have hpatched := sat_patchRwBytesOnly_3
        (c1 := s.out0.val) (c2 := s.inBs.val) (c3 := s.ksBs.val)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.1 hlim)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.2.1 hlim)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.2.2.1 hlim)
        (by rw [List.length_replicate, s.out0.property])
        (by rw [List.length_replicate, s.inBs.property])
        (by rw [List.length_replicate, s.ksBs.property])
        hsat0
      refine ⟨Specs.Dsl.emp, ?_⟩
      dsimp only [chacha20XorEnc]
      rw [dsl_sep_pure_left ⟨rfl, rfl, rfl, rfl⟩, dsl_sep_assoc, dsl_sep_assoc]
      exact hpatched)
    (hfiber := fun cenv loc p s₁ R₁ s0₁ s₂ hvl _ hsat₁ => by
      dsimp only [chacha20XorEnc] at hsat₁ ⊢
      rw [dsl_sep_assoc] at hsat₁
      have ⟨_, hbufs₁⟩ := dsl_sat_pure_elim hsat₁
      rw [dsl_sep_assoc, dsl_sep_assoc] at hbufs₁
      have hpatched := sat_patchRwBytesOnly_3
        (c1 := s₂.out0.val) (c2 := s₂.inBs.val) (c3 := s₂.ksBs.val)
        (by rw [s₁.out0.property]; exact Nat.le_trans hvl.1 hlim)
        (by rw [s₁.inBs.property]; exact Nat.le_trans hvl.2.1 hlim)
        (by rw [s₁.ksBs.property]; exact Nat.le_trans hvl.2.2.1 hlim)
        (by rw [s₁.out0.property, s₂.out0.property])
        (by rw [s₁.inBs.property, s₂.inBs.property])
        (by rw [s₁.ksBs.property, s₂.ksBs.property])
        hbufs₁
      refine ⟨R₁, ?_⟩
      rw [dsl_sep_pure_left ⟨rfl, rfl, rfl, rfl⟩, dsl_sep_assoc, dsl_sep_assoc]
      exact hpatched)
    (hpubNe := ⟨⟨0, by decide⟩⟩)
    (hsecNe := fun p => ⟨⟨⟨List.replicate p.val 0#8, List.length_replicate⟩,
      ⟨List.replicate p.val 0#8, List.length_replicate⟩,
      ⟨List.replicate p.val 0#8, List.length_replicate⟩⟩⟩)

private theorem xorLoopTrace_noSvc (fnOff : Nat) (outPtr inPtr ksPtr : BitVec 64) (len : Nat) :
    noSvcEffects (xorLoopTrace fnOff outPtr inPtr ksPtr len) := by
  have hinner : ∀ n o i k, noSvcEffects (xorInnerTrace fnOff o i k n) := by
    intro n; induction n with
    | zero => intro _ _ _ _ h; cases h
    | succ m0 ih =>
      intro o i k
      cases m0 with
      | zero =>
        intro e he; simp only [xorInnerTrace, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      | succ m1 =>
        intro e he
        simp only [xorInnerTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ht
        all_goals first | rfl | exact ih _ _ _ e ht
  cases len with
  | zero =>
    intro e he; simp only [xorLoopTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  | succ n =>
    intro e he
    simp only [xorLoopTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl) | ht
    · rfl
    · rfl
    · exact hinner (n + 1) outPtr inPtr ksPtr e ht

/-- End-to-end strict `Specs.Dsl.ComputesCT (.armFeatDit .callerEnabled) .noSyscalls` on real
    Clang `-O2` compiled `chacha20_xor_stream` (`0x201164`, arbitrary public length `< 2^32`). -/
private theorem chacha20_xor_stream_elf_computesCt {syms} :
    ComputesCT (.armFeatDit .callerEnabled) .noSyscalls
      (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
      0x201164#64
      (fun _ s => xorBytes s.inBs.val s.ksBs.val)
      chacha20XorEnc := by
  refine computesCt_of_reachesEff_dit .callerEnabled .noSyscalls
    (pureMemEnvRefines_ofProgram Program.noSyscalls) .sysvPreserveTpidr _ 0x201164#64 _ chacha20XorEnc
    (frozenDom := addrRangeDom arm64TextBase arm64TextBytes.length)
    (ctx := codeAt arm64TextBase arm64TextBytes)
    chacha20XorEnc_total
    (fun _ h => h)
    (fun m hm => codeBytesLoaded_frozen (elfCodeLoaded_to_textLoaded hm))
    (fun m hm => codeBytesLoaded_to_codeAt arm64TextBytes_len_le (elfCodeLoaded_to_textLoaded hm))
    ?_
  intro _ _ cenv _ loc p _
  let fullTrace := xorLoopTrace 0x44 loc.outPtr loc.inPtr loc.ksPtr p.val ++ [.pc 0x201180#64]
  refine ⟨fullTrace, true, (fun _ => rfl), (fun h _ => by cases h), ?_, ?_⟩
  · intro _ e he
    have hno := xorLoopTrace_noSvc 0x44 loc.outPtr loc.inPtr loc.ksPtr p.val
    simp only [fullTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | rfl
    · exact hno e h
    · rfl
  · intro s s0 h_pre hentry _ hpre_dsl _
    have hdit : s0.dit = true := hentry.2.2.1.1
    have hcode := elfCodeLoaded_to_textLoaded hentry.2.2.2.2.1
    have ⟨_, hnoStxr_loop⟩ := xorLoopTrace_noSvc_noStxr (outPtr := loc.outPtr) (inPtr := loc.inPtr)
      (ksPtr := loc.ksPtr) (len := p.val) hcode (by decide) (by decide) arm64Text_xorLoop_at_44
    have hnoStxr : ∀ pc0, Effect.pc pc0 ∈ fullTrace →
        isRxWord s0.mem pc0 = true ∧
        ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
          isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false := by
      intro pc0 hmem
      simp only [fullTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact hnoStxr_loop pc0 h
      · injection h with h; subst h
        have haddr : (0x201180#64 : BitVec 64) = arm64TextBase + BitVec.ofNat 64 0x60 := rfl
        rw [haddr]
        refine ⟨codeBytesLoaded_isRxWord (off := 0x60) hcode (by rw [arm64TextBytes_len]; decide),
          fun inst hf => ?_⟩
        have hf' := codeBytesLoaded_fetchMemStatic (off := 0x60) hcode
          (by rw [arm64TextBytes_len]; decide) (align4_textOff 0x60 (by decide)) arm64Text_xor_ret
        rw [dec_qr_40] at hf'
        rw [hf'] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    rcases hpre_dsl with ⟨_, h_bufs, _, rfl, ⟨rfl, hx0, hx1, hx2, hx3⟩,
      ⟨h_out, h_inks, hd_oi, rfl, hh_out, ⟨h_in, h_ks, hd_ik, rfl, hh_in, hh_ks⟩⟩⟩
    rw [dsl_heap_union_empty_left]
    have hfit : p.val < 2 ^ 64 := Nat.lt_trans p.property (by decide)
    obtain ⟨rb1, hcs1, hx18_1, hlr_eq, hloop⟩ := xorLoop_reachesEffAt (onExit := fun _ _ => False)
      0x44 (by decide) (by decide) arm64Text_xorLoop_at_44 .discarded AtomSep.emp
      s.out0.val s.inBs.val s.ksBs.val (by rw [s.out0.property]; exact hfit)
      (by rw [s.inBs.property, s.out0.property]) (by rw [s.ksBs.property, s.out0.property])
      (MachineRegs.ofState s0) loc.outPtr loc.inPtr loc.ksPtr hx0 hx1 hx2
      (by rw [s.out0.property]; exact hx3) []
    have hret := step_pure_ct_unbounded_ctx (onExit := fun _ _ => False)
      (off := 0x60) (w := 0xd65f03c0#32)
      (nextPc := rb1.x30) (rb := rb1) (rb' := rb1) (dq := .discarded)
      (ct0 := xorLoopTrace 0x44 loc.outPtr loc.inPtr loc.ksPtr p.val)
      arm64TextBytes_len_le (by rw [arm64TextBytes_len]; decide) rfl
      (align4_textOff 0x60 (by decide)) arm64Text_xor_ret dec_qr_40
      (by eff_eval_gpr)
    have hcomb : ReachesEffAt (fun _ _ => False) 0x201164#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
          ditOwn .discarded true ∗ regsOwn (MachineRegs.ofState s0) ∗
          ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.inPtr .full s.inBs.val ∗
          ptsTo loc.ksPtr .full s.ksBs.val)
        (MachineRegs.ofState s0).x30
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn fullTrace ∗
          ditOwn .discarded true ∗ regsOwn rb1 ∗
          ptsTo loc.outPtr .full (xorBytes s.inBs.val s.ksBs.val) ∗
          ptsTo loc.inPtr .full s.inBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val) := by
      have hloop' : ReachesEffAt (fun _ _ => False) 0x201164#64
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
            ditOwn .discarded true ∗ regsOwn (MachineRegs.ofState s0) ∗
            ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.inPtr .full s.inBs.val ∗
            ptsTo loc.ksPtr .full s.ksBs.val)
          0x201180#64
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
            ctTraceOwn (xorLoopTrace 0x44 loc.outPtr loc.inPtr loc.ksPtr p.val) ∗
            ditOwn .discarded true ∗ regsOwn rb1 ∗
            ptsTo loc.outPtr .full (xorBytes s.inBs.val s.ksBs.val) ∗
            ptsTo loc.inPtr .full s.inBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val) := by
        have h := ReachesEffAt.conseq (by rw [sepConj_emp]; exact Entails.refl _) hloop
          (by rw [sepConj_emp]; exact Entails.refl _)
        have hpc1 : arm64TextBase + BitVec.ofNat 64 0x44 = 0x201164#64 := rfl
        have hpc2 : arm64TextBase + BitVec.ofNat 64 (0x44 + 0x1c) = 0x201180#64 := rfl
        rw [hpc1, hpc2, List.nil_append, s.out0.property] at h
        exact h
      have hret' := ReachesEffAt.frame
        (ptsTo loc.outPtr .full (xorBytes s.inBs.val s.ksBs.val) ∗
         ptsTo loc.inPtr .full s.inBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val) hret
      have hret'' : ReachesEffAt (fun _ _ => False) 0x201180#64
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
            ctTraceOwn (xorLoopTrace 0x44 loc.outPtr loc.inPtr loc.ksPtr p.val) ∗
            ditOwn .discarded true ∗ regsOwn rb1 ∗
            ptsTo loc.outPtr .full (xorBytes s.inBs.val s.ksBs.val) ∗
            ptsTo loc.inPtr .full s.inBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val)
          (MachineRegs.ofState s0).x30
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn fullTrace ∗
            ditOwn .discarded true ∗ regsOwn rb1 ∗
            ptsTo loc.outPtr .full (xorBytes s.inBs.val s.ksBs.val) ∗
            ptsTo loc.inPtr .full s.inBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val) := by
        have hpc2 : arm64TextBase + BitVec.ofNat 64 0x60 = 0x201180#64 := rfl
        rw [hpc2] at hret'
        rw [← hlr_eq]
        exact ReachesEffAt.conseq (by sep_perm) hret'
          (by simp only [fullTrace]; sep_perm)
      exact ReachesEffAt.bind hloop' hret''
    have hexOut : GroundHoldsExactBupd (toGroundHeap h_out) (ptsTo loc.outPtr .full s.out0.val) :=
      dsl_pointsToBytes_to_exact (by rw [s.out0.property]; omega) hh_out
    have hexIn : GroundHoldsExactBupd (toGroundHeap h_in) (ptsTo loc.inPtr .full s.inBs.val) :=
      dsl_pointsToBytes_to_exact (by rw [s.inBs.property]; omega) hh_in
    have hexKs : GroundHoldsExactBupd (toGroundHeap h_ks) (ptsTo loc.ksPtr .full s.ksBs.val) :=
      dsl_pointsToBytes_to_exact (by rw [s.ksBs.property]; omega) hh_ks
    have hexact : GroundHoldsExactBupd (toGroundHeap (h_out.union (h_in.union h_ks)))
        (ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.inPtr .full s.inBs.val ∗
          ptsTo loc.ksPtr .full s.ksBs.val) := by
      rw [toGroundHeap_union, toGroundHeap_union]
      exact hexOut.sep (toGroundHeap_union h_in h_ks ▸ (toGroundHeap_disjoint_iff _ _).mpr hd_oi)
        (hexIn.sep ((toGroundHeap_disjoint_iff _ _).mpr hd_ik) hexKs)
    refine ⟨.discarded, Or.inr rfl, hnoStxr,
      ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.inPtr .full s.inBs.val ∗
        ptsTo loc.ksPtr .full s.ksBs.val,
      fun _ _ =>
        ptsTo loc.outPtr .full (xorBytes s.inBs.val s.ksBs.val) ∗
        ptsTo loc.inPtr .full s.inBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val,
      fun _ _ => inferInstance, hexact, ?_, ?_⟩
    · rw [hdit]
      refine ReachesEff.conseq (by sep_perm) hcomb fun pc' => ?_
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine Entails.trans ?_ (sepExists_intro _ rb1)
      refine pure_sepConj_intro_left ⟨hpc', hcs1, fun h => nomatch h⟩ ?_
      refine Entails.trans (by sep_perm :
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn fullTrace ∗
          ditOwn .discarded true ∗ regsOwn rb1 ∗
          ptsTo loc.outPtr .full (xorBytes s.inBs.val s.ksBs.val) ∗
          ptsTo loc.inPtr .full s.inBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val) ⊢
        (codeAt arm64TextBase arm64TextBytes ∗
          (regsOwn rb1 ∗
            (ptsTo loc.outPtr .full (xorBytes s.inBs.val s.ksBs.val) ∗
              ptsTo loc.inPtr .full s.inBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val) ∗
            (ctUnboundedCtx ∗ ctTraceOwn fullTrace ∗ ditOwn .discarded true))))
        (sepConj_elim_right _ _)
    · intro sf h_post _ _ _ _ _ _ hpost_at
      obtain ⟨h_o, h_rem1, hd1, hsub1, hho, hrem1_at⟩ := peel_ptsTo_full_to_pointsToBytes hpost_at
      obtain ⟨h_i, h_rem2, hd2, hsub2, hhi, hrem2_at⟩ := peel_ptsTo_full_to_pointsToBytes hrem1_at
      have hks_emp : GroundHoldsAt sf h_rem2 (ptsTo loc.ksPtr .full s.ksBs.val ∗ AtomSep.emp) :=
        hrem2_at.entails (by rw [sepConj_emp]; exact Entails.refl _)
      obtain ⟨h_k, h_rem3, _, hsub3, hhk, _⟩ := peel_ptsTo_full_to_pointsToBytes hks_emp
      have hsub_k : (toGroundHeap h_k).Sub h_rem2 :=
        GroundHeap.sub_trans (gh_sub_union_left (toGroundHeap h_k) h_rem3) hsub3
      have hd_ik' : (toGroundHeap h_i).Disjoint (toGroundHeap h_k) :=
        GroundHeap.disjoint_symm (GroundHeap.sub_disjoint_left hsub_k (GroundHeap.disjoint_symm hd2))
      have hsub_ik : ((toGroundHeap h_i).union (toGroundHeap h_k)).Sub h_rem1 :=
        GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hsub_k hd2) hsub2
      have hd_o_ik : (toGroundHeap h_o).Disjoint ((toGroundHeap h_i).union (toGroundHeap h_k)) :=
        GroundHeap.disjoint_symm (GroundHeap.sub_disjoint_left hsub_ik (GroundHeap.disjoint_symm hd1))
      have hsub_all : ((toGroundHeap h_o).union ((toGroundHeap h_i).union (toGroundHeap h_k))).Sub h_post :=
        GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hsub_ik hd1) hsub1
      refine ⟨h_o.union (h_i.union h_k), by rwa [toGroundHeap_union, toGroundHeap_union],
        ⟨h_o, h_i.union h_k, (toGroundHeap_disjoint_iff _ _).mp (by rwa [toGroundHeap_union]),
          rfl, hho, ⟨h_i, h_k, (toGroundHeap_disjoint_iff _ _).mp hd_ik', rfl, hhi, hhk⟩⟩⟩

/-- Whole-ELF `ElfLib.computesCt` certificate for Clang `-O2` compiled `chacha20_xor_stream`. -/
theorem chacha20_xor_stream_elfLib_computesCt :
    cryptoAcidArm64Lib.computesCt (.armFeatDit .callerEnabled) .noSyscalls
      "chacha20_xor_stream"
      (fun _ s => xorBytes s.inBs.val s.ksBs.val)
      chacha20XorEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidArm64_parse_exists
  simpa [asciiBytes] using
    elfLib_computesCt_of_fastCheck (lib := cryptoAcidArm64Lib)
      (target := asciiBytes "chacha20_xor_stream") (entry := 0x201164#64)
      (segStart := 0x201000) (segLen := 0x1000)
      hparse cryptoAcidArm64_sym_xor cryptoAcidArm64_hasRx
      (by decide) (by decide) (by decide) (chacha20_xor_stream_elf_computesCt (syms := syms))

/-! ## 7. Acid Test 4: `aead_open` (`0x201184`, `ComputesCTDeclass` across Single Verdict Cut) -/

/-- Branchless bytewise OR-of-XOR accumulator matching `aead_open`'s 16-byte tag check loop. -/
@[expose] def tagDiffFold (acc : BitVec 8) : List (BitVec 8) → List (BitVec 8) → BitVec 8
  | a :: aRest, b :: bRest => tagDiffFold (acc ||| (a ^^^ b)) aRest bRest
  | _, _ => acc

private theorem bv8_or_eq_zero_iff (x y : BitVec 8) : (x ||| y = 0#8) ↔ x = 0#8 ∧ y = 0#8 := by
  constructor
  · intro h
    constructor
    · ext i hi
      have h' := congrArg (fun v : BitVec 8 => v[i]'hi) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h' ⊢
      exact h'.1
    · ext i hi
      have h' := congrArg (fun v : BitVec 8 => v[i]'hi) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h' ⊢
      exact h'.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv8_xor_eq_zero_iff (x y : BitVec 8) : (x ^^^ y = 0#8) ↔ x = y := by
  constructor
  · intro h
    ext i hi
    have h' := congrArg (fun v : BitVec 8 => v[i]'hi) h
    simp only [BitVec.getElem_xor, BitVec.getElem_zero] at h'
    cases hx : x[i]'hi <;> cases hy : y[i]'hi <;> simp [hx, hy] at h' ⊢
  · rintro rfl; exact BitVec.xor_self

private theorem tagDiffFold_eq_zero_iff {acc : BitVec 8} {ts es : List (BitVec 8)}
    (hlen : ts.length = es.length) :
    tagDiffFold acc ts es = 0#8 ↔ acc = 0#8 ∧ ts = es := by
  induction ts generalizing acc es with
  | nil =>
    cases es with
    | nil => simp [tagDiffFold]
    | cons _ _ => simp at hlen
  | cons t tRest ih =>
    cases es with
    | nil => simp at hlen
    | cons e eRest =>
      simp only [tagDiffFold]
      rw [ih (by simpa using hlen), bv8_or_eq_zero_iff, bv8_xor_eq_zero_iff, List.cons.injEq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private theorem bv8_orr_w32_zext64 (a b : BitVec 8) :
    ((a.zeroExtend 64 ||| b.zeroExtend 64).truncate 32).zeroExtend 64 =
      (a ||| b).zeroExtend 64 := by
  have h1 : a.zeroExtend 64 ||| b.zeroExtend 64 = (a ||| b).zeroExtend 64 := by
    simp only [BitVec.zeroExtend, ← BitVec.setWidth_or]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  have hlt : (a ||| b).toNat < 256 := (a ||| b).isLt
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

private theorem bv8_zext64_trunc32_eq_zero_iff (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32 == 0#32) = (b == 0#8) := by
  by_cases h : b = 0#8
  · subst h; rfl
  · have hne32 : (b.zeroExtend 64).truncate 32 ≠ 0#32 := by
      intro hz
      apply h
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat hz
      have hlt : b.toNat < 256 := b.isLt
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
      omega
    rw [beq_false_of_ne hne32, beq_false_of_ne h]

-- Exact compiled words of `aead_open` (`0x201184..0x2011e4`, offsets `0x64..0xc4`).
private theorem arm64Text_aead_64 : (arm64TextBytes.drop 0x64).take 4 = leBytes32 0xaa1f03e9#32 := by decide +kernel
private theorem arm64Text_aead_68 : (arm64TextBytes.drop 0x68).take 4 = leBytes32 0x2a1f03e8#32 := by decide +kernel
private theorem arm64Text_aead_6c : (arm64TextBytes.drop 0x6c).take 4 = leBytes32 0x3869688a#32 := by decide +kernel
private theorem arm64Text_aead_70 : (arm64TextBytes.drop 0x70).take 4 = leBytes32 0x386968ab#32 := by decide +kernel
private theorem arm64Text_aead_74 : (arm64TextBytes.drop 0x74).take 4 = leBytes32 0x91000529#32 := by decide +kernel
private theorem arm64Text_aead_78 : (arm64TextBytes.drop 0x78).take 4 = leBytes32 0xf100413f#32 := by decide +kernel
private theorem arm64Text_aead_7c : (arm64TextBytes.drop 0x7c).take 4 = leBytes32 0x4a0a016a#32 := by decide +kernel
private theorem arm64Text_aead_80 : (arm64TextBytes.drop 0x80).take 4 = leBytes32 0x2a0a0108#32 := by decide +kernel
private theorem arm64Text_aead_84 : (arm64TextBytes.drop 0x84).take 4 = leBytes32 0x54ffff41#32 := by decide +kernel
private theorem arm64Text_aead_88 : (arm64TextBytes.drop 0x88).take 4 = leBytes32 0x340000e8#32 := by decide +kernel
private theorem arm64Text_aead_8c : (arm64TextBytes.drop 0x8c).take 4 = leBytes32 0xb4000083#32 := by decide +kernel
private theorem arm64Text_aead_90 : (arm64TextBytes.drop 0x90).take 4 = leBytes32 0xf1000463#32 := by decide +kernel
private theorem arm64Text_aead_94 : (arm64TextBytes.drop 0x94).take 4 = leBytes32 0x3800141f#32 := by decide +kernel
private theorem arm64Text_aead_98 : (arm64TextBytes.drop 0x98).take 4 = leBytes32 0x54ffffc1#32 := by decide +kernel
private theorem arm64Text_aead_9c : (arm64TextBytes.drop 0x9c).take 4 = leBytes32 0xaa1f03e0#32 := by decide +kernel
private theorem arm64Text_aead_a0 : (arm64TextBytes.drop 0xa0).take 4 = leBytes32 0xd65f03c0#32 := by decide +kernel
private theorem arm64Text_aead_c0 : (arm64TextBytes.drop 0xc0).take 4 = leBytes32 0x52800020#32 := by decide +kernel
private theorem arm64Text_aead_c4 : (arm64TextBytes.drop 0xc4).take 4 = leBytes32 0xd65f03c0#32 := by decide +kernel

private abbrev wordAeadMovX9 : BitVec 32 := 0xaa1f03e9#32
private abbrev wordAeadMovW8 : BitVec 32 := 0x2a1f03e8#32
private abbrev wordAeadLdrbT : BitVec 32 := 0x3869688a#32
private abbrev wordAeadLdrbE : BitVec 32 := 0x386968ab#32
private abbrev wordAeadAddX9 : BitVec 32 := 0x91000529#32
private abbrev wordAeadCmp16 : BitVec 32 := 0xf100413f#32
private abbrev wordAeadEor10 : BitVec 32 := 0x4a0a016a#32
private abbrev wordAeadOrr8 : BitVec 32 := 0x2a0a0108#32
private abbrev wordAeadBneTag : BitVec 32 := 0x54ffff41#32
private abbrev wordAeadCbzW8 : BitVec 32 := 0x340000e8#32
private abbrev wordAeadCbzX3 : BitVec 32 := 0xb4000083#32
private abbrev wordAeadStrbZ : BitVec 32 := 0x3800141f#32
private abbrev wordAeadBneZ : BitVec 32 := 0x54ffffc1#32
private abbrev wordAeadMovX0Z : BitVec 32 := 0xaa1f03e0#32
private abbrev wordAeadMovW01 : BitVec 32 := 0x52800020#32

private theorem dec_aead_mov_x9 : Arm64.decode wordAeadMovX9 =
    some (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) := by decide +kernel
private theorem dec_aead_mov_w8 : Arm64.decode wordAeadMovW8 =
    some (.logicalShift .W32 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) := by decide +kernel
private theorem dec_aead_ldrb_t : Arm64.decode wordAeadLdrbT =
    some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 4#5) (.gpr 9#5) .UXTX 0)) := by decide +kernel
private theorem dec_aead_ldrb_e : Arm64.decode wordAeadLdrbE =
    some (.ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 5#5) (.gpr 9#5) .UXTX 0)) := by decide +kernel
private theorem dec_aead_add_x9 : Arm64.decode wordAeadAddX9 =
    some (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) := by decide +kernel
private theorem dec_aead_cmp_16 : Arm64.decode wordAeadCmp16 =
    some (.addSubImm .W64 .SUBS .xzr (.gpr 9#5) 0x10#12 false) := by decide +kernel
private theorem dec_aead_eor_10 : Arm64.decode wordAeadEor10 =
    some (.logicalShift .W32 .EOR (.gpr 10#5) (.gpr 11#5) (.gpr 10#5) .LSL 0) := by decide +kernel
private theorem dec_aead_orr_8 : Arm64.decode wordAeadOrr8 =
    some (.logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .LSL 0) := by decide +kernel
private theorem dec_aead_bne_tag : Arm64.decode wordAeadBneTag =
    some (.bCond .NE 0xffffffffffffffe8#64) := by decide +kernel
private theorem dec_aead_cbz_w8 : Arm64.decode wordAeadCbzW8 =
    some (.cbz .W32 false (.gpr 8#5) 0x1c#64) := by decide +kernel
private theorem dec_aead_cbz_x3 : Arm64.decode wordAeadCbzX3 =
    some (.cbz .W64 false (.gpr 3#5) 0x10#64) := by decide +kernel
private theorem dec_aead_strb_z : Arm64.decode wordAeadStrbZ =
    some (.str .B8 .xzr (.PostIndex (.gpr 0#5) 1#64)) := by decide +kernel
private theorem dec_aead_bne_z : Arm64.decode wordAeadBneZ =
    some (.bCond .NE 0xfffffffffffffff8#64) := by decide +kernel
private theorem dec_aead_mov_x0_z : Arm64.decode wordAeadMovX0Z =
    some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) := by decide +kernel
private theorem dec_aead_mov_w0_1 : Arm64.decode wordAeadMovW01 =
    some (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) := by decide +kernel

/-- Exact public CT trace of `aead_open`'s 16-byte tag-compare loop starting at index `idx`
    with `rem` iterations remaining (`idx + rem = 16`). -/
private def aeadTagLoopTrace (tagPtr expPtr : BitVec 64) (idx : Nat) : Nat → List Effect
  | 0 => []
  | 1 =>
    [.pc 0x20118c#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x201190#64, .memRead (expPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x201194#64, .pc 0x201198#64, .pc 0x20119c#64, .pc 0x2011a0#64,
     .pc 0x2011a4#64, .branch false]
  | n + 2 =>
    [.pc 0x20118c#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x201190#64, .memRead (expPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x201194#64, .pc 0x201198#64, .pc 0x20119c#64, .pc 0x2011a0#64,
     .pc 0x2011a4#64, .branch true] ++
    aeadTagLoopTrace tagPtr expPtr (idx + 1) (n + 1)

/-- Exact public Phase-1 CT trace of `aead_open` (`0x201184..0x2011a4`, stopping before cut `0x2011a8`). -/
private def aeadPhase1Trace (tagPtr expPtr : BitVec 64) : List Effect :=
  [.pc 0x201184#64, .pc 0x201188#64] ++ aeadTagLoopTrace tagPtr expPtr 0 16

/-- Exact public CT trace of `aead_open`'s reject zeroization inner loop (`n ≥ 1` bytes). -/
private def aeadZeroInnerTrace (outPtr : BitVec 64) : Nat → List Effect
  | 0 => []
  | 1 => [.pc 0x2011b0#64, .pc 0x2011b4#64, .memWrite outPtr 1, .pc 0x2011b8#64, .branch false]
  | n + 2 =>
    [.pc 0x2011b0#64, .pc 0x2011b4#64, .memWrite outPtr 1, .pc 0x2011b8#64, .branch true] ++
    aeadZeroInnerTrace (outPtr + 1#64) (n + 1)

/-- Exact public Phase-2 reject trace of `aead_open` (`0x2011ac..0x2011c0`). -/
private def aeadRejectTrace (outPtr : BitVec 64) (len : Nat) : List Effect :=
  (match len with
   | 0 => [.pc 0x2011ac#64, .branch true]
   | n + 1 => [.pc 0x2011ac#64, .branch false] ++ aeadZeroInnerTrace outPtr (n + 1)) ++
  [.pc 0x2011bc#64, .pc 0x2011c0#64]

/-- Exact public Phase-2 accept trace of `aead_open` (`0x2011c4..0x2011e4`). -/
private def aeadAcceptTrace (outPtr ctPtr ksPtr : BitVec 64) (len : Nat) : List Effect :=
  xorLoopTrace 0xa4 outPtr ctPtr ksPtr len ++ [.pc 0x2011e0#64, .pc 0x2011e4#64]

private theorem aeadTagLoop_reachesEffAt {onExit : ProcessOutcome → List Effect → Prop}
    (dqDit : Dfrac) (F : AtomSep.SepProp)
    (tagPtr expPtr : BitVec 64)
    (tRem eRem : List (BitVec 8)) (idx : Nat) (acc : BitVec 8)
    (hne : 0 < tRem.length) (hsum : idx + tRem.length = 16)
    (hEq : eRem.length = tRem.length)
    (rb : MachineRegs)
    (hx4 : rb.x4 = tagPtr) (hx5 : rb.x5 = expPtr)
    (hx8 : rb.x8 = acc.zeroExtend 64) (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (ct0 : List Effect) :
    ∃ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' ∧
      rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧
      rb'.x18 = rb.x18 ∧ rb'.x30 = rb.x30 ∧
      rb'.x8 = (tagDiffFold acc tRem eRem).zeroExtend 64 ∧
      ReachesEffAt onExit 0x20118c#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
          ditOwn dqDit true ∗ regsOwn rb ∗
          ptsTo (tagPtr + BitVec.ofNat 64 idx) .full tRem ∗
          ptsTo (expPtr + BitVec.ofNat 64 idx) .full eRem ∗ F)
        0x2011a8#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ aeadTagLoopTrace tagPtr expPtr idx tRem.length) ∗
          ditOwn dqDit true ∗ regsOwn rb' ∗
          ptsTo (tagPtr + BitVec.ofNat 64 idx) .full tRem ∗
          ptsTo (expPtr + BitVec.ofNat 64 idx) .full eRem ∗ F) := by
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  induction tRem generalizing eRem idx acc rb ct0 F with
  | nil => simp at hne
  | cons tb tRest ih =>
    cases eRem with
    | nil => simp at hEq
    | cons eb eRest =>
      have hEq' : eRest.length = tRest.length := by simpa using hEq
      have hsum' : (idx + 1) + tRest.length = 16 := by simp at hsum; omega
      have h1_12 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
      have h16_12 : (0x10#12 : BitVec 12).zeroExtend 64 = 16#64 := rfl
      have hidx_add1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        rw [BitVec.ofNat_add]
      have htag_add1 : (tagPtr + BitVec.ofNat 64 idx) + 1#64 = tagPtr + BitVec.ofNat 64 (idx + 1) := by
        rw [BitVec.add_assoc, hidx_add1]
      have hexp_add1 : (expPtr + BitVec.ofNat 64 idx) + 1#64 = expPtr + BitVec.ofNat 64 (idx + 1) := by
        rw [BitVec.add_assoc, hidx_add1]
      let rb1 : MachineRegs := { rb with x10 := tb.zeroExtend 64 }
      let rb2 : MachineRegs := { rb1 with x11 := eb.zeroExtend 64 }
      let rb3 : MachineRegs := { rb2 with x9 := BitVec.ofNat 64 (idx + 1) }
      let ps4 : PState := subPState (BitVec.ofNat 64 (idx + 1)) 16#64
      let rb4 : MachineRegs := { rb3 with pstate := ps4 }
      let rb5 : MachineRegs := { rb4 with x10 := (tb ^^^ eb).zeroExtend 64 }
      let rb6 : MachineRegs := { rb5 with x8 := (acc ||| (tb ^^^ eb)).zeroExtend 64 }
      have hsplitT : ptsTo (tagPtr + BitVec.ofNat 64 idx) .full (tb :: tRest) =
          (ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
           ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full tRest) := by
        have h1 : tb :: tRest = [tb] ++ tRest := rfl
        rw [h1, ptsTo_append (by simp at hsum ⊢; omega)]; simp [htag_add1]
      have hsplitE : ptsTo (expPtr + BitVec.ofNat 64 idx) .full (eb :: eRest) =
          (ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗
           ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full eRest) := by
        have h1 : eb :: eRest = [eb] ++ eRest := rfl
        rw [h1, ptsTo_append (by simp at hsum hEq ⊢; omega)]; simp [hexp_add1]
      have hpc6c : arm64TextBase + BitVec.ofNat 64 0x6c = 0x20118c#64 := rfl
      have hpc70 : arm64TextBase + BitVec.ofNat 64 0x70 = 0x201190#64 := rfl
      have hpc74 : arm64TextBase + BitVec.ofNat 64 0x74 = 0x201194#64 := rfl
      have hpc78 : arm64TextBase + BitVec.ofNat 64 0x78 = 0x201198#64 := rfl
      have hpc7c : arm64TextBase + BitVec.ofNat 64 0x7c = 0x20119c#64 := rfl
      have hpc80 : arm64TextBase + BitVec.ofNat 64 0x80 = 0x2011a0#64 := rfl
      have hpc84 : arm64TextBase + BitVec.ofNat 64 0x84 = 0x2011a4#64 := rfl
      have huxtx : extendVal .W64 (BitVec.ofNat 64 idx) .UXTX 0 = BitVec.ofNat 64 idx := by
        simp [extendVal]
      have hs1 := step_mem_read_ct_unbounded_ctx (onExit := onExit)
        (off := 0x6c) (w := 0x3869688a#32) (nextPc := 0x201190#64)
        (ea := tagPtr + BitVec.ofNat 64 idx) (rb := rb) (rb' := rb1)
        (dq := .full) (dqDit := dqDit) (width := 1) (bs := [tb]) (ct0 := ct0)
        (effs := [.memRead (tagPtr + BitVec.ofNat 64 idx) 1])
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x6c (by decide))
        arm64Text_aead_6c dec_aead_ldrb_t rfl
        (by eff_eval_gpr; rw [hx4, hx9, huxtx]) rfl
        (by eff_eval_gpr; simp only [List.getD_cons_zero, trunc32_zext64_bv8]; rfl)
        (by eff_eval_gpr; rw [hx4, hx9, huxtx])
      have hs2 := step_mem_read_ct_unbounded_ctx (onExit := onExit)
        (off := 0x70) (w := 0x386968ab#32) (nextPc := 0x201194#64)
        (ea := expPtr + BitVec.ofNat 64 idx) (rb := rb1) (rb' := rb2)
        (dq := .full) (dqDit := dqDit) (width := 1) (bs := [eb])
        (ct0 := ct0 ++ [.pc 0x20118c#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1])
        (effs := [.memRead (expPtr + BitVec.ofNat 64 idx) 1])
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x70 (by decide))
        arm64Text_aead_70 dec_aead_ldrb_e rfl
        (by eff_eval_gpr; dsimp only [rb1]; rw [hx5, hx9, huxtx]) rfl
        (by eff_eval_gpr; dsimp only [rb1]; simp only [List.getD_cons_zero, trunc32_zext64_bv8]; rfl)
        (by eff_eval_gpr; dsimp only [rb1]; rw [hx5, hx9, huxtx])
      have hs3 := step_pure_ct_unbounded_ctx (onExit := onExit)
        (off := 0x74) (w := 0x91000529#32) (nextPc := 0x201198#64)
        (rb := rb2) (rb' := rb3) (dq := dqDit)
        (ct0 := ct0 ++ [.pc 0x20118c#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1,
          .pc 0x201190#64, .memRead (expPtr + BitVec.ofNat 64 idx) 1])
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x74 (by decide))
        arm64Text_aead_74 dec_aead_add_x9
        (by eff_eval_gpr; dsimp only [rb2, rb1]; rw [hx9, h1_12, hidx_add1]; rfl)
      have hs4 := step_pure_ct_unbounded_ctx (onExit := onExit)
        (off := 0x78) (w := 0xf100413f#32) (nextPc := 0x20119c#64)
        (rb := rb3) (rb' := rb4) (dq := dqDit)
        (ct0 := ct0 ++ [.pc 0x20118c#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1,
          .pc 0x201190#64, .memRead (expPtr + BitVec.ofNat 64 idx) 1, .pc 0x201194#64])
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x78 (by decide))
        arm64Text_aead_78 dec_aead_cmp_16
        (by eff_eval_gpr; dsimp only [rb3, rb2, rb1]; rw [h16_12]; rfl)
      have hs5 := step_pure_ct_unbounded_ctx (onExit := onExit)
        (off := 0x7c) (w := 0x4a0a016a#32) (nextPc := 0x2011a0#64)
        (rb := rb4) (rb' := rb5) (dq := dqDit)
        (ct0 := ct0 ++ [.pc 0x20118c#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1,
          .pc 0x201190#64, .memRead (expPtr + BitVec.ofNat 64 idx) 1, .pc 0x201194#64, .pc 0x201198#64])
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x7c (by decide))
        arm64Text_aead_7c dec_aead_eor_10
        (by eff_eval_gpr; dsimp only [rb4, rb3, rb2, rb1]
            simp only [trunc32_zext64_bv8, bv8_eor_w32_zext64]; rfl)
      have hs6 := step_pure_ct_unbounded_ctx (onExit := onExit)
        (off := 0x80) (w := 0x2a0a0108#32) (nextPc := 0x2011a4#64)
        (rb := rb5) (rb' := rb6) (dq := dqDit)
        (ct0 := ct0 ++ [.pc 0x20118c#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1,
          .pc 0x201190#64, .memRead (expPtr + BitVec.ofNat 64 idx) 1,
          .pc 0x201194#64, .pc 0x201198#64, .pc 0x20119c#64])
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x80 (by decide))
        arm64Text_aead_80 dec_aead_orr_8
        (by eff_eval_gpr; dsimp only [rb5, rb4, rb3, rb2, rb1]; rw [hx8]
            simp only [trunc32_zext64_bv8, bv8_orr_w32_zext64]; rfl)
      rw [hpc6c] at hs1; rw [hpc70] at hs2; rw [hpc74] at hs3
      rw [hpc78] at hs4; rw [hpc7c] at hs5; rw [hpc80] at hs6
      let ctMid := ct0 ++ [.pc 0x20118c#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1,
        .pc 0x201190#64, .memRead (expPtr + BitVec.ofNat 64 idx) 1,
        .pc 0x201194#64, .pc 0x201198#64, .pc 0x20119c#64, .pc 0x2011a0#64]
      have hbody6 : ReachesEffAt onExit 0x20118c#64
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
            ditOwn dqDit true ∗ regsOwn rb ∗
            ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
            ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full tRest ∗
            ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗
            ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full eRest ∗ F)
          0x2011a4#64
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ctMid ∗
            ditOwn dqDit true ∗ regsOwn rb6 ∗
            ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
            ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full tRest ∗
            ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗
            ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full eRest ∗ F) := by
        have hf1 := ReachesEffAt.frame
          (ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full tRest ∗
           ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗
           ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full eRest ∗ F) hs1
        have hf2 := ReachesEffAt.frame
          (ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
           ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full tRest ∗
           ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full eRest ∗ F) hs2
        have hfAll := fun {pcA pcB P1 P2} (h : ReachesEffAt onExit pcA P1 pcB P2) =>
          ReachesEffAt.frame
            (ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
             ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full tRest ∗
             ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗
             ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full eRest ∗ F) h
        have h12 := ReachesEffAt.bind hf1 (ReachesEffAt.conseq (by sep_perm) hf2 (Entails.refl _))
        have h123 := ReachesEffAt.bind h12
          (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
            (hfAll hs3) (Entails.refl _))
        have h1234 := ReachesEffAt.bind h123
          (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
            (hfAll hs4) (Entails.refl _))
        have h12345 := ReachesEffAt.bind h1234
          (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
            (hfAll hs5) (Entails.refl _))
        have h123456 := ReachesEffAt.bind h12345
          (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
            (hfAll hs6) (Entails.refl _))
        exact ReachesEffAt.conseq (by sep_perm) h123456
          (by simp only [List.append_assoc, List.cons_append, List.nil_append, ctMid]; sep_perm)
      cases tRest with
      | nil =>
        cases eRest with
        | cons _ _ => simp at hEq'
        | nil =>
          have hidx16 : idx + 1 = 16 := by simp at hsum'; omega
          have hs7 := step_condBr_ct_unbounded_ctx (onExit := onExit)
            (off := 0x84) (w := 0x54ffff41#32) (nextPc := 0x2011a8#64)
            (rb := rb6) (rb' := rb6) (taken := false) (dq := dqDit) (ct0 := ctMid)
            arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x84 (by decide))
            arm64Text_aead_84 dec_aead_bne_tag
            (by eff_eval_gpr
                simp only [rb6, rb5, rb4, ps4, ConditionHolds, subPState_z_eq, hidx16]; rfl)
            (by simp only [condBrTaken?, rb6, rb5, rb4, ps4, ConditionHolds, subPState_z_eq, hidx16]; rfl)
          rw [hpc84] at hs7
          refine ⟨rb6, {}, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          rw [hsplitT, hsplitE]
          simp only [List.length_singleton, aeadTagLoopTrace]
          have hf7 := ReachesEffAt.frame
            (ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
             ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full [] ∗
             ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗
             ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full [] ∗ F) hs7
          have hfin := ReachesEffAt.bind hbody6
            (ReachesEffAt.conseq (by sep_perm) hf7 (Entails.refl _))
          exact ReachesEffAt.conseq (by sep_perm) hfin
            (by simp only [ctMid, List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
      | cons t2 tRest2 =>
        have hlt16 : idx + 1 < 16 := by simp at hsum'; omega
        have hne16 : BitVec.ofNat 64 (idx + 1) - 16#64 ≠ 0#64 := by
          intro h0
          have h1 : BitVec.ofNat 64 (idx + 1) = 16#64 := by bv_omega
          have h2 := congrArg BitVec.toNat h1
          simp only [BitVec.toNat_ofNat] at h2; omega
        have hbeq16 : (BitVec.ofNat 64 (idx + 1) - 16#64 == 0#64) = false :=
          beq_false_of_ne hne16
        have hs7 := step_condBr_ct_unbounded_ctx (onExit := onExit)
          (off := 0x84) (w := 0x54ffff41#32) (nextPc := 0x20118c#64)
          (rb := rb6) (rb' := rb6) (taken := true) (dq := dqDit) (ct0 := ctMid)
          arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x84 (by decide))
          arm64Text_aead_84 dec_aead_bne_tag
          (by eff_eval_gpr
              simp only [rb6, rb5, rb4, ps4, ConditionHolds, subPState_z_eq, hbeq16,
                Bool.not_false, ↓reduceIte]; rfl)
          (by simp only [condBrTaken?, rb6, rb5, rb4, ps4, ConditionHolds, subPState_z_eq, hbeq16]; rfl)
        rw [hpc84] at hs7
        let ctNext := ctMid ++ [.pc 0x2011a4#64, .branch true]
        let F_next := ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
          ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗ F
        obtain ⟨rbFin, hcsF, hx0F, hx1F, hx2F, hx3F, hx18F, hx30F, hx8F, hih⟩ :=
          ih F_next eRest (idx + 1) (acc ||| (tb ^^^ eb)) (by simp) hsum' hEq'
            rb6 hx4 hx5 rfl rfl ctNext
        refine ⟨rbFin, CalleeSavedPreserved.trans {} hcsF, hx0F, hx1F, hx2F, hx3F, hx18F, hx30F,
          by simpa [tagDiffFold] using hx8F, ?_⟩
        rw [hsplitT, hsplitE]
        have htrEq : ctNext ++ aeadTagLoopTrace tagPtr expPtr (idx + 1) (t2 :: tRest2).length =
            ct0 ++ aeadTagLoopTrace tagPtr expPtr idx (tb :: t2 :: tRest2).length := by
          simp only [ctNext, ctMid, aeadTagLoopTrace, List.length_cons, List.append_assoc,
            List.cons_append, List.nil_append]
        rw [← htrEq]
        have hf7 := ReachesEffAt.frame
          (ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
           ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full (t2 :: tRest2) ∗
           ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗
           ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full eRest ∗ F) hs7
        have hstep7 := ReachesEffAt.bind hbody6
          (ReachesEffAt.conseq (by sep_perm) hf7 (Entails.refl _))
        have hstepAll := ReachesEffAt.bind hstep7
          (ReachesEffAt.conseq (by dsimp only [F_next, ctNext]; sep_perm) hih (Entails.refl _))
        exact ReachesEffAt.conseq (by sep_perm) hstepAll (by dsimp only [F_next]; sep_perm)

private theorem aeadZeroInner_reachesEffAt {onExit : ProcessOutcome → List Effect → Prop}
    (dqDit : Dfrac) (F : AtomSep.SepProp)
    (outBs : List (BitVec 8)) (hne : 0 < outBs.length) (hfit : outBs.length < 2 ^ 64)
    (rb : MachineRegs) (outPtr : BitVec 64)
    (hx0 : rb.x0 = outPtr) (hx3 : rb.x3 = BitVec.ofNat 64 outBs.length)
    (ct0 : List Effect) :
    ∃ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' ∧ rb'.x18 = rb.x18 ∧ rb'.x30 = rb.x30 ∧
      ReachesEffAt onExit 0x2011b0#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
          ditOwn dqDit true ∗ regsOwn rb ∗ ptsTo outPtr .full outBs ∗ F)
        0x2011bc#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ aeadZeroInnerTrace outPtr outBs.length) ∗
          ditOwn dqDit true ∗ regsOwn rb' ∗
          ptsTo outPtr .full (List.replicate outBs.length 0#8) ∗ F) := by
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  induction outBs generalizing rb outPtr ct0 F with
  | nil => simp at hne
  | cons ob oRest ih =>
    have hfit' : oRest.length < 2 ^ 64 := by simp at hfit; omega
    have h1_12 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
    have hsub1 : BitVec.ofNat 64 (oRest.length + 1) - 1#64 = BitVec.ofNat 64 oRest.length := by
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    let ps1 : PState := subPState (BitVec.ofNat 64 (oRest.length + 1)) 1#64
    let rb1 : MachineRegs := { rb with x3 := BitVec.ofNat 64 oRest.length, pstate := ps1 }
    let rb2 : MachineRegs := { rb1 with x0 := outPtr + 1#64 }
    have hpc90 : arm64TextBase + BitVec.ofNat 64 0x90 = 0x2011b0#64 := rfl
    have hpc94 : arm64TextBase + BitVec.ofNat 64 0x94 = 0x2011b4#64 := rfl
    have hpc98 : arm64TextBase + BitVec.ofNat 64 0x98 = 0x2011b8#64 := rfl
    have hs1 := step_pure_ct_unbounded_ctx (onExit := onExit)
      (off := 0x90) (w := 0xf1000463#32) (nextPc := 0x2011b4#64)
      (rb := rb) (rb' := rb1) (dq := dqDit) (ct0 := ct0)
      arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x90 (by decide))
      arm64Text_aead_90 dec_xor_subs
      (by eff_eval_gpr; rw [hx3, List.length_cons, h1_12, hsub1]; rfl)
    have hs2 := step_mem_write_ct_unbounded_ctx (onExit := onExit)
      (off := 0x94) (w := 0x3800141f#32) (nextPc := 0x2011b8#64)
      (ea := outPtr) (rb := rb1) (rb' := rb2) (oldBs := [ob]) (newBs := [0#8])
      (dqDit := dqDit) (ct0 := ct0 ++ [.pc 0x2011b0#64]) (effs := [.memWrite outPtr 1])
      arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x94 (by decide))
      arm64Text_aead_94 dec_aead_strb_z rfl
      (by eff_eval_gpr; dsimp only [rb1]; rw [hx0]; rfl) rfl
      (by eff_eval_gpr; dsimp only [rb1]; rw [hx0])
    rw [hpc90] at hs1; rw [hpc94] at hs2
    have hsplitOut : ptsTo outPtr .full (ob :: oRest) =
        (ptsTo outPtr .full [ob] ∗ ptsTo (outPtr + 1#64) .full oRest) := by
      have h1 : ob :: oRest = [ob] ++ oRest := rfl
      rw [h1, ptsTo_append (by simp at hfit ⊢; omega)]; simp
    let ctMid := ct0 ++ [.pc 0x2011b0#64, .pc 0x2011b4#64, .memWrite outPtr 1]
    have hbody2 : ReachesEffAt onExit 0x2011b0#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗
          ditOwn dqDit true ∗ regsOwn rb ∗
          ptsTo outPtr .full [ob] ∗ ptsTo (outPtr + 1#64) .full oRest ∗ F)
        0x2011b8#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ctMid ∗
          ditOwn dqDit true ∗ regsOwn rb2 ∗
          ptsTo outPtr .full [0#8] ∗ ptsTo (outPtr + 1#64) .full oRest ∗ F) := by
      have hf1 := ReachesEffAt.frame (ptsTo outPtr .full [ob] ∗ ptsTo (outPtr + 1#64) .full oRest ∗ F) hs1
      have hf2 := ReachesEffAt.frame (ptsTo (outPtr + 1#64) .full oRest ∗ F) hs2
      have h12 := ReachesEffAt.bind hf1 (ReachesEffAt.conseq (by sep_perm) hf2 (Entails.refl _))
      exact ReachesEffAt.conseq (by sep_perm) h12
        (by simp only [ctMid, List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
    cases oRest with
    | nil =>
      have hs3 := step_condBr_ct_unbounded_ctx (onExit := onExit)
        (off := 0x98) (w := 0x54ffffc1#32) (nextPc := 0x2011bc#64)
        (rb := rb2) (rb' := rb2) (taken := false) (dq := dqDit) (ct0 := ctMid)
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x98 (by decide))
        arm64Text_aead_98 dec_aead_bne_z
        (by eff_eval_gpr; simp only [rb2, rb1, ps1, ConditionHolds, subPState_z_eq, hsub1]; rfl)
        (by simp only [condBrTaken?, rb2, rb1, ps1, ConditionHolds, subPState_z_eq, hsub1]; rfl)
      rw [hpc98] at hs3
      refine ⟨rb2, {}, rfl, rfl, ?_⟩
      rw [hsplitOut]
      simp only [List.length_singleton, List.replicate_one, aeadZeroInnerTrace]
      have hnilOut : ptsTo (outPtr + 1#64) .full [] = AtomSep.emp := ptsTo_nil _ .full
      have hf3 := ReachesEffAt.frame (ptsTo outPtr .full [0#8] ∗ ptsTo (outPtr + 1#64) .full [] ∗ F) hs3
      have hfin := ReachesEffAt.bind hbody2 (ReachesEffAt.conseq (by sep_perm) hf3 (Entails.refl _))
      exact ReachesEffAt.conseq (by sep_perm) hfin
        (by simp only [ctMid, List.append_assoc, List.cons_append, List.nil_append, hnilOut, emp_sepConj]; sep_perm)
    | cons o2 oRest2 =>
      have hne0 : BitVec.ofNat 64 (o2 :: oRest2).length ≠ 0#64 := by
        intro h0
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit'] at this
        simp at this
      have hbeq0 : (BitVec.ofNat 64 (o2 :: oRest2).length == 0#64) = false := beq_false_of_ne hne0
      have hs3 := step_condBr_ct_unbounded_ctx (onExit := onExit)
        (off := 0x98) (w := 0x54ffffc1#32) (nextPc := 0x2011b0#64)
        (rb := rb2) (rb' := rb2) (taken := true) (dq := dqDit) (ct0 := ctMid)
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x98 (by decide))
        arm64Text_aead_98 dec_aead_bne_z
        (by eff_eval_gpr
            simp only [rb2, rb1, ps1, ConditionHolds, subPState_z_eq, hsub1, hbeq0,
              Bool.not_false, ↓reduceIte]; rfl)
        (by simp only [condBrTaken?, rb2, rb1, ps1, ConditionHolds, subPState_z_eq, hsub1, hbeq0]; rfl)
      rw [hpc98] at hs3
      let ctNext := ctMid ++ [.pc 0x2011b8#64, .branch true]
      let F_next := ptsTo outPtr .full [0#8] ∗ F
      obtain ⟨rbFin, hcsF, hx18F, hx30F, hih⟩ :=
        ih F_next (by simp) hfit' rb2 (outPtr + 1#64) rfl rfl ctNext
      refine ⟨rbFin, CalleeSavedPreserved.trans {} hcsF, hx18F, hx30F, ?_⟩
      have hsplitZ : ptsTo outPtr .full (List.replicate (ob :: o2 :: oRest2).length 0#8) =
          (ptsTo outPtr .full [0#8] ∗ ptsTo (outPtr + 1#64) .full (List.replicate (o2 :: oRest2).length 0#8)) := by
        have h1 : List.replicate (ob :: o2 :: oRest2).length 0#8 =
            [0#8] ++ List.replicate (o2 :: oRest2).length 0#8 := rfl
        rw [h1, ptsTo_append (by simp at hfit ⊢; omega)]; simp
      rw [hsplitOut, hsplitZ]
      have htrEq : ctNext ++ aeadZeroInnerTrace (outPtr + 1#64) (o2 :: oRest2).length =
          ct0 ++ aeadZeroInnerTrace outPtr (ob :: o2 :: oRest2).length := by
        simp only [ctNext, ctMid, aeadZeroInnerTrace, List.length_cons, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [← htrEq]
      have hf3 := ReachesEffAt.frame
        (ptsTo outPtr .full [0#8] ∗ ptsTo (outPtr + 1#64) .full (o2 :: oRest2) ∗ F) hs3
      have hstep3 := ReachesEffAt.bind hbody2 (ReachesEffAt.conseq (by sep_perm) hf3 (Entails.refl _))
      have hstepAll := ReachesEffAt.bind hstep3
        (ReachesEffAt.conseq (by dsimp only [F_next, ctNext]; sep_perm) hih (Entails.refl _))
      exact ReachesEffAt.conseq (by sep_perm) hstepAll (by dsimp only [F_next]; sep_perm)

/-- Secret inputs to `aead_open`: `(out0, ct, ks)` of public length `p.val`, plus 16-byte `tag` and `expTag`. -/
structure AeadOpenSec (p : StreamLen) where
  out0   : { bs : List (BitVec 8) // bs.length = p.val }
  ctBs   : { bs : List (BitVec 8) // bs.length = p.val }
  ksBs   : { bs : List (BitVec 8) // bs.length = p.val }
  tag    : { bs : List (BitVec 8) // bs.length = 16 }
  expTag : { bs : List (BitVec 8) // bs.length = 16 }

/-- AAPCS64 pointer layout `(outPtr, ctPtr, ksPtr, tagPtr, expPtr)` for `aead_open`. -/
structure AeadOpenLayout where
  outPtr : BitVec 64
  ctPtr  : BitVec 64
  ksPtr  : BitVec 64
  tagPtr : BitVec 64
  expPtr : BitVec 64

/-- Pure specification of `aead_open`: returns `(true, xorBytes ct ks)` iff `tag = expTag`,
    otherwise `(false, List.replicate len 0#8)`. -/
@[expose] def aeadOpenSpec (p : StreamLen) (s : AeadOpenSec p) : Bool × List (BitVec 8) :=
  if s.tag.val = s.expTag.val then
    (true, xorBytes s.ctBs.val s.ksBs.val)
  else
    (false, List.replicate p.val 0#8)

/-- AAPCS64 `FnEncoding` for `aead_open(out, ct, ks, len, tag, exp)` on real compiled code. -/
@[expose] def aeadOpenEnc :
    FnEncoding AeadOpenLayout StreamLen AeadOpenSec (fun _ => Bool × List (BitVec 8)) where
  validLayout _ loc p :=
    loc.outPtr.toNat + p.val ≤ USER_VA_LIMIT ∧
    loc.ctPtr.toNat + p.val ≤ USER_VA_LIMIT ∧
    loc.ksPtr.toNat + p.val ≤ USER_VA_LIMIT ∧
    loc.tagPtr.toNat + 16 ≤ USER_VA_LIMIT ∧
    loc.expPtr.toNat + 16 ≤ USER_VA_LIMIT ∧
    (∀ i, i < p.val → ¬ ((0x200000#64).toNat ≤ (loc.outPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.outPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.val → ¬ ((0x200000#64).toNat ≤ (loc.ctPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.ctPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.val → ¬ ((0x200000#64).toNat ≤ (loc.ksPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.ksPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < 16 → ¬ ((0x200000#64).toNat ≤ (loc.tagPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.tagPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < 16 → ¬ ((0x200000#64).toNat ≤ (loc.expPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.expPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    [(loc.outPtr, p.val), (loc.ctPtr, p.val), (loc.ksPtr, p.val),
     (loc.tagPtr, 16), (loc.expPtr, 16)].Pairwise fun r1 r2 => rangesDisjoint r1.1 r1.2 r2.1 r2.2
  pre loc p s s0 :=
    ⌜s0.readReg64 .x0 = loc.outPtr ∧ s0.readReg64 .x1 = loc.ctPtr ∧
     s0.readReg64 .x2 = loc.ksPtr ∧ s0.readReg64 .x3 = BitVec.ofNat 64 p.val ∧
     s0.readReg64 .x4 = loc.tagPtr ∧ s0.readReg64 .x5 = loc.expPtr⌝ ∗
    (loc.outPtr ↦ₛ s.out0.val) ∗ (loc.ctPtr ↦ₛ s.ctBs.val) ∗ (loc.ksPtr ↦ₛ s.ksBs.val) ∗
    (loc.tagPtr ↦ₛ s.tag.val) ∗ (loc.expPtr ↦ₛ s.expTag.val)
  post loc _ s out _ sf :=
    ⌜sf.readReg64 .x0 = (if out.1 then 1#64 else 0#64)⌝ ∗
    (loc.outPtr ↦ₛ out.2) ∗ (loc.ctPtr ↦ₛ s.ctBs.val) ∗ (loc.ksPtr ↦ₛ s.ksBs.val) ∗
    (loc.tagPtr ↦ₛ s.tag.val) ∗ (loc.expPtr ↦ₛ s.expTag.val)

private theorem aeadOpenEnc_total {syms} :
    aeadOpenEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls
      (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
      0x201184#64 := by
  have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  refine totalOnSecrets_of_patchRw
    (hpub_vm := fun _ _ _ => rfl)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
    (mkLayout := fun _ =>
      (0x600000000#64,
       ⟨0x100000000#64, 0x200000000#64, 0x300000000#64, 0x400000000#64, 0x500000000#64⟩))
    (hlayout_ok := fun p => by
      have hp := p.property
      have h1 : (0x100000000#64 : BitVec 64).toNat = 0x100000000 := by decide
      have h2 : (0x200000000#64 : BitVec 64).toNat = 0x200000000 := by decide
      have h3 : (0x300000000#64 : BitVec 64).toNat = 0x300000000 := by decide
      have h4 : (0x400000000#64 : BitVec 64).toNat = 0x400000000 := by decide
      have h5 : (0x500000000#64 : BitVec 64).toNat = 0x500000000 := by decide
      have hlimV : USER_VA_LIMIT = 2 ^ 48 := rfl
      refine ⟨by decide, by rw [h1, hlimV]; omega, by rw [h2, hlimV]; omega,
        by rw [h3, hlimV]; omega, by rw [h4, hlimV]; omega, by rw [h5, hlimV]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
      · intro i hi; simp only [BitVec.toNat_add, h2, BitVec.toNat_ofNat]; omega
      · intro i hi; simp only [BitVec.toNat_add, h3, BitVec.toNat_ofNat]; omega
      · intro i hi; simp only [BitVec.toNat_add, h4, BitVec.toNat_ofNat]; omega
      · intro i hi; simp only [BitVec.toNat_add, h5, BitVec.toNat_ofNat]; omega
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ h => False.elim h⟩
        all_goals (intro x hx1 hx2; bv_omega))
    (baseMem := fun _ loc p =>
      mkElfRwMem [(loc.outPtr, p.val), (loc.ctPtr, p.val), (loc.ksPtr, p.val),
        (loc.tagPtr, 16), (loc.expPtr, 16)])
    (baseOs := fun _ _ _ => {})
    (baseTpidr := fun _ _ _ => 0#64)
    (mkRegs := fun cenv loc p _ =>
      ((((((RegFile.empty.write 30#5 cenv.lr).write 0#5 loc.outPtr).write 1#5 loc.ctPtr).write
        2#5 loc.ksPtr).write 3#5 (BitVec.ofNat 64 p.val)).write 4#5 loc.tagPtr).write 5#5 loc.expPtr)
    (mkVRegs := fun _ _ _ _ => VRegFile.empty)
    (mkPatches := fun loc _ s =>
      [(loc.outPtr, s.out0.val), (loc.ctPtr, s.ctBs.val), (loc.ksPtr, s.ksBs.val),
       (loc.tagPtr, s.tag.val), (loc.expPtr, s.expTag.val)])
    (hbase_wf := fun _ loc p _ hvl =>
      ⟨mkElfRwMem_userVa
        [(loc.outPtr, p.val), (loc.ctPtr, p.val), (loc.ksPtr, p.val),
         (loc.tagPtr, 16), (loc.expPtr, 16)]
        (by intro r hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact hvl.1
            · exact hvl.2.1
            · exact hvl.2.2.1
            · exact hvl.2.2.2.1
            · exact hvl.2.2.2.2.1),
       by decide, by decide, rfl, rfl, rfl, mkElfRwMem_elfCodeLoaded _⟩)
    (hmkRegs_lr := fun _ _ _ _ => rfl)
    (hbase_pre := fun _ loc p _ _ _ _ s _ hvl _ => by
      let rs := [(loc.outPtr, p.val), (loc.ctPtr, p.val), (loc.ksPtr, p.val),
        (loc.tagPtr, 16), (loc.expPtr, 16)]
      obtain ⟨h0, hh0, _, _, _, hm0⟩ := mkElfRwMem_sat_zeroBufSep rs rs (fun _ h => h)
        (by intro r hr
            simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · exact Nat.le_trans hvl.1 hlim
            · exact Nat.le_trans hvl.2.1 hlim
            · exact Nat.le_trans hvl.2.2.1 hlim
            · exact Nat.le_trans hvl.2.2.2.1 hlim
            · exact Nat.le_trans hvl.2.2.2.2.1 hlim)
        (by intro r hr
            simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · exact hvl.2.2.2.2.2.1
            · exact hvl.2.2.2.2.2.2.1
            · exact hvl.2.2.2.2.2.2.2.1
            · exact hvl.2.2.2.2.2.2.2.2.1
            · exact hvl.2.2.2.2.2.2.2.2.2.1)
        hvl.2.2.2.2.2.2.2.2.2.2
      have hsat0 : mkElfRwMem rs ⊨
          (loc.outPtr ↦ₛ List.replicate p.val 0#8) ∗
          (loc.ctPtr ↦ₛ List.replicate p.val 0#8) ∗
          (loc.ksPtr ↦ₛ List.replicate p.val 0#8) ∗
          (loc.tagPtr ↦ₛ List.replicate 16 0#8) ∗
          (loc.expPtr ↦ₛ List.replicate 16 0#8) ∗ Specs.Dsl.emp := ⟨h0, hh0, hm0⟩
      have hpatched := sat_patchRwBytesOnly_5
        (c1 := s.out0.val) (c2 := s.ctBs.val) (c3 := s.ksBs.val)
        (c4 := s.tag.val) (c5 := s.expTag.val)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.1 hlim)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.2.1 hlim)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.2.2.1 hlim)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.2.2.2.1 hlim)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.2.2.2.2.1 hlim)
        (by rw [List.length_replicate, s.out0.property])
        (by rw [List.length_replicate, s.ctBs.property])
        (by rw [List.length_replicate, s.ksBs.property])
        (by rw [List.length_replicate, s.tag.property])
        (by rw [List.length_replicate, s.expTag.property])
        hsat0
      refine ⟨Specs.Dsl.emp, ?_⟩
      dsimp only [aeadOpenEnc]
      rw [dsl_sep_pure_left ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        dsl_sep_assoc, dsl_sep_assoc, dsl_sep_assoc, dsl_sep_assoc]
      exact hpatched)
    (hfiber := fun cenv loc p s₁ R₁ s0₁ s₂ hvl _ hsat₁ => by
      dsimp only [aeadOpenEnc] at hsat₁ ⊢
      rw [dsl_sep_assoc] at hsat₁
      have ⟨_, hbufs₁⟩ := dsl_sat_pure_elim hsat₁
      rw [dsl_sep_assoc, dsl_sep_assoc, dsl_sep_assoc, dsl_sep_assoc] at hbufs₁
      have hpatched := sat_patchRwBytesOnly_5
        (c1 := s₂.out0.val) (c2 := s₂.ctBs.val) (c3 := s₂.ksBs.val)
        (c4 := s₂.tag.val) (c5 := s₂.expTag.val)
        (by rw [s₁.out0.property]; exact Nat.le_trans hvl.1 hlim)
        (by rw [s₁.ctBs.property]; exact Nat.le_trans hvl.2.1 hlim)
        (by rw [s₁.ksBs.property]; exact Nat.le_trans hvl.2.2.1 hlim)
        (by rw [s₁.tag.property]; exact Nat.le_trans hvl.2.2.2.1 hlim)
        (by rw [s₁.expTag.property]; exact Nat.le_trans hvl.2.2.2.2.1 hlim)
        (by rw [s₁.out0.property, s₂.out0.property])
        (by rw [s₁.ctBs.property, s₂.ctBs.property])
        (by rw [s₁.ksBs.property, s₂.ksBs.property])
        (by rw [s₁.tag.property, s₂.tag.property])
        (by rw [s₁.expTag.property, s₂.expTag.property])
        hbufs₁
      refine ⟨R₁, ?_⟩
      rw [dsl_sep_pure_left ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        dsl_sep_assoc, dsl_sep_assoc, dsl_sep_assoc, dsl_sep_assoc]
      exact hpatched)
    (hpubNe := ⟨⟨0, by decide⟩⟩)
    (hsecNe := fun p => ⟨⟨⟨List.replicate p.val 0#8, List.length_replicate⟩,
      ⟨List.replicate p.val 0#8, List.length_replicate⟩,
      ⟨List.replicate p.val 0#8, List.length_replicate⟩,
      ⟨List.replicate 16 0#8, List.length_replicate⟩,
      ⟨List.replicate 16 0#8, List.length_replicate⟩⟩⟩)

private theorem aead_check_word {m : Memory} (hcode : CodeBytesLoaded arm64TextBase arm64TextBytes m)
    (off : Nat) (w : BitVec 32) (inst : Instr) (pc0 : BitVec 64)
    (halign : off % 4 = 0) (hoff : off + 4 ≤ arm64TextLen)
    (haddr : pc0 = arm64TextBase + BitVec.ofNat 64 off)
    (hbytes : (arm64TextBytes.drop off).take 4 = leBytes32 w)
    (hdec : Arm64.decode w = some inst) (hns : isStxrInstr inst = false)
    (hnf : isFpsrWriteInstr inst = false := by rfl) :
    isRxWord m pc0 = true ∧
    ∀ inst', fetchMemStatic m pc0 = some inst' →
      isStxrInstr inst' = false ∧ isFpsrWriteInstr inst' = false := by
  subst haddr
  refine ⟨codeBytesLoaded_isRxWord (off := off) hcode (by rw [arm64TextBytes_len]; omega), fun inst' hf => ?_⟩
  have hf' := codeBytesLoaded_fetchMemStatic (off := off) hcode (by rw [arm64TextBytes_len]; omega)
    (align4_textOff off halign) hbytes
  rw [hf', hdec] at hf; injection hf with hi; subst hi; exact ⟨hns, hnf⟩

private theorem aeadPhase1Trace_props {m : Memory} (hcode : CodeBytesLoaded arm64TextBase arm64TextBytes m)
    (tagPtr expPtr : BitVec 64) :
    traceAvoidsSites [(0x2011a8#64, .branch false)] (aeadPhase1Trace tagPtr expPtr) ∧
    noSvcEffects (aeadPhase1Trace tagPtr expPtr) ∧
    (∀ pc0, Effect.pc pc0 ∈ aeadPhase1Trace tagPtr expPtr →
      isRxWord m pc0 = true ∧
      ∀ inst, fetchMemStatic m pc0 = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) := by
  have hloop : ∀ n idx,
      traceAvoidsSites [(0x2011a8#64, .branch false)] (aeadTagLoopTrace tagPtr expPtr idx n) ∧
      noSvcEffects (aeadTagLoopTrace tagPtr expPtr idx n) ∧
      (∀ pc0, Effect.pc pc0 ∈ aeadTagLoopTrace tagPtr expPtr idx n →
        isRxWord m pc0 = true ∧
        ∀ inst, fetchMemStatic m pc0 = some inst →
          isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) := by
    intro n; induction n with
    | zero => intro _; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | succ m0 ih =>
      intro idx
      cases m0 with
      | zero =>
        refine ⟨?_, ?_, ?_⟩
        · intro pc0 hmem
          simp only [aeadTagLoopTrace, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with h | h | h | h | h | h | h <;> (injection h with h; subst h; rfl)
        · intro e he
          simp only [aeadTagLoopTrace, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro pc0 hmem
          simp only [aeadTagLoopTrace, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with h | h | h | h | h | h | h <;> (injection h with h; subst h)
          · exact aead_check_word hcode 0x6c _ _ _ (by decide) (by decide) rfl arm64Text_aead_6c dec_aead_ldrb_t rfl
          · exact aead_check_word hcode 0x70 _ _ _ (by decide) (by decide) rfl arm64Text_aead_70 dec_aead_ldrb_e rfl
          · exact aead_check_word hcode 0x74 _ _ _ (by decide) (by decide) rfl arm64Text_aead_74 dec_aead_add_x9 rfl
          · exact aead_check_word hcode 0x78 _ _ _ (by decide) (by decide) rfl arm64Text_aead_78 dec_aead_cmp_16 rfl
          · exact aead_check_word hcode 0x7c _ _ _ (by decide) (by decide) rfl arm64Text_aead_7c dec_aead_eor_10 rfl
          · exact aead_check_word hcode 0x80 _ _ _ (by decide) (by decide) rfl arm64Text_aead_80 dec_aead_orr_8 rfl
          · exact aead_check_word hcode 0x84 _ _ _ (by decide) (by decide) rfl arm64Text_aead_84 dec_aead_bne_tag rfl
      | succ m1 =>
        obtain ⟨ih1, ih2, ih3⟩ := ih (idx + 1)
        refine ⟨?_, ?_, ?_⟩
        · intro pc0 hmem
          simp only [aeadTagLoopTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with (h | h | h | h | h | h | h) | ht
          · injection h with h; subst h; rfl
          · injection h with h; subst h; rfl
          · injection h with h; subst h; rfl
          · injection h with h; subst h; rfl
          · injection h with h; subst h; rfl
          · injection h with h; subst h; rfl
          · injection h with h; subst h; rfl
          · exact ih1 pc0 ht
        · intro e he
          simp only [aeadTagLoopTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ht
          all_goals first | rfl | exact ih2 e ht
        · intro pc0 hmem
          simp only [aeadTagLoopTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with (h | h | h | h | h | h | h) | ht
          · injection h with h; subst h; exact aead_check_word hcode 0x6c _ _ _ (by decide) (by decide) rfl arm64Text_aead_6c dec_aead_ldrb_t rfl
          · injection h with h; subst h; exact aead_check_word hcode 0x70 _ _ _ (by decide) (by decide) rfl arm64Text_aead_70 dec_aead_ldrb_e rfl
          · injection h with h; subst h; exact aead_check_word hcode 0x74 _ _ _ (by decide) (by decide) rfl arm64Text_aead_74 dec_aead_add_x9 rfl
          · injection h with h; subst h; exact aead_check_word hcode 0x78 _ _ _ (by decide) (by decide) rfl arm64Text_aead_78 dec_aead_cmp_16 rfl
          · injection h with h; subst h; exact aead_check_word hcode 0x7c _ _ _ (by decide) (by decide) rfl arm64Text_aead_7c dec_aead_eor_10 rfl
          · injection h with h; subst h; exact aead_check_word hcode 0x80 _ _ _ (by decide) (by decide) rfl arm64Text_aead_80 dec_aead_orr_8 rfl
          · injection h with h; subst h; exact aead_check_word hcode 0x84 _ _ _ (by decide) (by decide) rfl arm64Text_aead_84 dec_aead_bne_tag rfl
          · exact ih3 pc0 ht
  obtain ⟨hl1, hl2, hl3⟩ := hloop 16 0
  refine ⟨?_, ?_, ?_⟩
  · intro pc0 hmem
    simp only [aeadPhase1Trace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (h | h) | ht
    · injection h with h; subst h; rfl
    · injection h with h; subst h; rfl
    · exact hl1 pc0 ht
  · intro e he
    simp only [aeadPhase1Trace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl) | ht
    · rfl
    · rfl
    · exact hl2 e ht
  · intro pc0 hmem
    simp only [aeadPhase1Trace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (h | h) | ht
    · injection h with h; subst h; exact aead_check_word hcode 0x64 _ _ _ (by decide) (by decide) rfl arm64Text_aead_64 dec_aead_mov_x9 rfl
    · injection h with h; subst h; exact aead_check_word hcode 0x68 _ _ _ (by decide) (by decide) rfl arm64Text_aead_68 dec_aead_mov_w8 rfl
    · exact hl3 pc0 ht

private theorem aeadPhase2Trace_avoid (loc : AeadOpenLayout) (len : Nat) (b : Bool) :
    traceAvoidsSites [(0x2011a8#64, .branch false)]
      (if b then aeadAcceptTrace loc.outPtr loc.ctPtr loc.ksPtr len
       else aeadRejectTrace loc.outPtr len) := by
  cases b with
  | true =>
    have hinner : ∀ n o i k, traceAvoidsSites [(0x2011a8#64, .branch false)] (xorInnerTrace 0xa4 o i k n) := by
      intro n; induction n with
      | zero => intro _ _ _ _ h; cases h
      | succ m0 ih =>
        intro o i k
        cases m0 with
        | zero =>
          intro pc0 hmem
          simp only [xorInnerTrace, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with h | h | h | h | h | h <;> (injection h with h; subst h; decide)
        | succ m1 =>
          intro pc0 hmem
          simp only [xorInnerTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with (h | h | h | h | h | h) | ht
          · injection h with h; subst h; decide
          · injection h with h; subst h; decide
          · injection h with h; subst h; decide
          · injection h with h; subst h; decide
          · injection h with h; subst h; decide
          · injection h with h; subst h; decide
          · exact ih _ _ _ pc0 ht
    intro pc0 hmem
    simp only [↓reduceIte, aeadAcceptTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hloop | (h | h)
    · cases len with
      | zero =>
        simp only [xorLoopTrace, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hloop
        injection hloop with h; subst h; decide
      | succ n =>
        simp only [xorLoopTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, reduceCtorEq] at hloop
        rcases hloop with h | ht
        · injection h with h; subst h; decide
        · exact hinner (n + 1) _ _ _ pc0 ht
    · injection h with h; subst h; rfl
    · injection h with h; subst h; rfl
  | false =>
    have hinner : ∀ n o, traceAvoidsSites [(0x2011a8#64, .branch false)] (aeadZeroInnerTrace o n) := by
      intro n; induction n with
      | zero => intro _ _ h; cases h
      | succ m0 ih =>
        intro o
        cases m0 with
        | zero =>
          intro pc0 hmem
          simp only [aeadZeroInnerTrace, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with h | h | h <;> (injection h with h; subst h; rfl)
        | succ m1 =>
          intro pc0 hmem
          simp only [aeadZeroInnerTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with (h | h | h) | ht
          · injection h with h; subst h; rfl
          · injection h with h; subst h; rfl
          · injection h with h; subst h; rfl
          · exact ih _ pc0 ht
    intro pc0 hmem
    simp only [Bool.false_eq_true, ↓reduceIte, aeadRejectTrace, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with hloop | (h | h)
    · cases len with
      | zero =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hloop
        injection hloop with h; subst h; rfl
      | succ n =>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hloop
        rcases hloop with h | ht
        · injection h with h; subst h; rfl
        · exact hinner (n + 1) _ pc0 ht
    · injection h with h; subst h; rfl
    · injection h with h; subst h; rfl

private theorem aeadRejectTrace_noSvc_noStxr {m : Memory}
    (hcode : CodeBytesLoaded arm64TextBase arm64TextBytes m) (outPtr : BitVec 64) (len : Nat) :
    noSvcEffects (aeadRejectTrace outPtr len) ∧
    (∀ pc0, Effect.pc pc0 ∈ aeadRejectTrace outPtr len →
      isRxWord m pc0 = true ∧
      ∀ inst, fetchMemStatic m pc0 = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) := by
  have hinner : ∀ n o, noSvcEffects (aeadZeroInnerTrace o n) ∧
      (∀ pc0, Effect.pc pc0 ∈ aeadZeroInnerTrace o n →
        isRxWord m pc0 = true ∧
        ∀ inst, fetchMemStatic m pc0 = some inst →
          isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) := by
    intro n; induction n with
    | zero => intro _; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | succ m0 ih =>
      intro o
      cases m0 with
      | zero =>
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [aeadZeroInnerTrace, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro pc0 hmem
          simp only [aeadZeroInnerTrace, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with h | h | h <;> (injection h with h; subst h)
          · exact aead_check_word hcode 0x90 _ _ _ (by decide) (by decide) rfl arm64Text_aead_90 dec_xor_subs rfl
          · exact aead_check_word hcode 0x94 _ _ _ (by decide) (by decide) rfl arm64Text_aead_94 dec_aead_strb_z rfl
          · exact aead_check_word hcode 0x98 _ _ _ (by decide) (by decide) rfl arm64Text_aead_98 dec_aead_bne_z rfl
      | succ m1 =>
        obtain ⟨ih1, ih2⟩ := ih (o + 1#64)
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [aeadZeroInnerTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with (rfl | rfl | rfl | rfl | rfl) | ht
          all_goals first | rfl | exact ih1 e ht
        · intro pc0 hmem
          simp only [aeadZeroInnerTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, false_or, reduceCtorEq] at hmem
          rcases hmem with (h | h | h) | ht
          · injection h with h; subst h; exact aead_check_word hcode 0x90 _ _ _ (by decide) (by decide) rfl arm64Text_aead_90 dec_xor_subs rfl
          · injection h with h; subst h; exact aead_check_word hcode 0x94 _ _ _ (by decide) (by decide) rfl arm64Text_aead_94 dec_aead_strb_z rfl
          · injection h with h; subst h; exact aead_check_word hcode 0x98 _ _ _ (by decide) (by decide) rfl arm64Text_aead_98 dec_aead_bne_z rfl
          · exact ih2 pc0 ht
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [aeadRejectTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with hloop | (rfl | rfl)
    · cases len with
      | zero =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hloop
        rcases hloop with rfl | rfl <;> rfl
      | succ n =>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hloop
        rcases hloop with (rfl | rfl) | ht
        · rfl
        · rfl
        · exact (hinner (n + 1) outPtr).1 e ht
    · rfl
    · rfl
  · intro pc0 hmem
    simp only [aeadRejectTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hloop | (h | h)
    · cases len with
      | zero =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hloop
        injection hloop with h; subst h
        exact aead_check_word hcode 0x8c _ _ _ (by decide) (by decide) rfl arm64Text_aead_8c dec_aead_cbz_x3 rfl
      | succ n =>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hloop
        rcases hloop with h | ht
        · injection h with h; subst h
          exact aead_check_word hcode 0x8c _ _ _ (by decide) (by decide) rfl arm64Text_aead_8c dec_aead_cbz_x3 rfl
        · exact (hinner (n + 1) outPtr).2 pc0 ht
    · injection h with h; subst h
      exact aead_check_word hcode 0x9c _ _ _ (by decide) (by decide) rfl arm64Text_aead_9c dec_aead_mov_x0_z rfl
    · injection h with h; subst h
      exact aead_check_word hcode 0xa0 _ _ _ (by decide) (by decide) rfl arm64Text_aead_a0 dec_qr_40 rfl

private theorem aeadAcceptTrace_noSvc_noStxr {m : Memory}
    (hcode : CodeBytesLoaded arm64TextBase arm64TextBytes m)
    (outPtr ctPtr ksPtr : BitVec 64) (len : Nat) :
    noSvcEffects (aeadAcceptTrace outPtr ctPtr ksPtr len) ∧
    (∀ pc0, Effect.pc pc0 ∈ aeadAcceptTrace outPtr ctPtr ksPtr len →
      isRxWord m pc0 = true ∧
      ∀ inst, fetchMemStatic m pc0 = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) := by
  obtain ⟨hnoSvcL, hnoStxrL⟩ := xorLoopTrace_noSvc_noStxr (outPtr := outPtr) (inPtr := ctPtr)
    (ksPtr := ksPtr) (len := len) hcode (by decide) (by decide) arm64Text_xorLoop_at_a4
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [aeadAcceptTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | (rfl | rfl)
    · exact hnoSvcL e h
    · rfl
    · rfl
  · intro pc0 hmem
    simp only [aeadAcceptTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | (h | h)
    · exact hnoStxrL pc0 h
    · injection h with h; subst h
      exact aead_check_word hcode 0xc0 _ _ _ (by decide) (by decide) rfl arm64Text_aead_c0 dec_aead_mov_w0_1 rfl
    · injection h with h; subst h
      exact aead_check_word hcode 0xc4 _ _ _ (by decide) (by decide) rfl arm64Text_aead_c4 dec_qr_40 rfl

private theorem peel_ptsTo_5 {s : State} {h : GroundHeap}
    {p1 p2 p3 p4 p5 : BitVec 64} {b1 b2 b3 b4 b5 : List (BitVec 8)}
    (hl1 : b1.length ≤ 2 ^ 64) (hl2 : b2.length ≤ 2 ^ 64) (hl3 : b3.length ≤ 2 ^ 64)
    (hl4 : b4.length ≤ 2 ^ 64) (hl5 : b5.length ≤ 2 ^ 64)
    (hat : GroundHoldsAt s h
      (ptsTo p1 .full b1 ∗ ptsTo p2 .full b2 ∗ ptsTo p3 .full b3 ∗
       ptsTo p4 .full b4 ∗ ptsTo p5 .full b5)) :
    ∃ h_dsl : Specs.Dsl.Heap,
      (toGroundHeap h_dsl).Sub h ∧
      GroundHoldsExactBupd (toGroundHeap h_dsl)
        (ptsTo p1 .full b1 ∗ ptsTo p2 .full b2 ∗ ptsTo p3 .full b3 ∗
         ptsTo p4 .full b4 ∗ ptsTo p5 .full b5) ∧
      ((p1 ↦ₛ b1) ∗ (p2 ↦ₛ b2) ∗ (p3 ↦ₛ b3) ∗ (p4 ↦ₛ b4) ∗ (p5 ↦ₛ b5)).holds h_dsl := by
  obtain ⟨h1, hr1, hd1, hsub1, hh1, hrat1⟩ := peel_ptsTo_full_to_pointsToBytes hat
  obtain ⟨h2, hr2, hd2, hsub2, hh2, hrat2⟩ := peel_ptsTo_full_to_pointsToBytes hrat1
  obtain ⟨h3, hr3, hd3, hsub3, hh3, hrat3⟩ := peel_ptsTo_full_to_pointsToBytes hrat2
  obtain ⟨h4, hr4, hd4, hsub4, hh4, hrat4⟩ := peel_ptsTo_full_to_pointsToBytes hrat3
  have h5_emp : GroundHoldsAt s hr4 (ptsTo p5 .full b5 ∗ AtomSep.emp) :=
    hrat4.entails (by rw [sepConj_emp]; exact Entails.refl _)
  obtain ⟨h5, hr5, _, hsub5, hh5, _⟩ := peel_ptsTo_full_to_pointsToBytes h5_emp
  have hs5 : (toGroundHeap h5).Sub hr4 :=
    GroundHeap.sub_trans (gh_sub_union_left (toGroundHeap h5) hr5) hsub5
  have hd45 : (toGroundHeap h4).Disjoint (toGroundHeap h5) :=
    GroundHeap.disjoint_symm (GroundHeap.sub_disjoint_left hs5 (GroundHeap.disjoint_symm hd4))
  have hs45 : ((toGroundHeap h4).union (toGroundHeap h5)).Sub hr3 :=
    GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hs5 hd4) hsub4
  have hd345 : (toGroundHeap h3).Disjoint ((toGroundHeap h4).union (toGroundHeap h5)) :=
    GroundHeap.disjoint_symm (GroundHeap.sub_disjoint_left hs45 (GroundHeap.disjoint_symm hd3))
  have hs345 : ((toGroundHeap h3).union ((toGroundHeap h4).union (toGroundHeap h5))).Sub hr2 :=
    GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hs45 hd3) hsub3
  have hd2345 : (toGroundHeap h2).Disjoint
      ((toGroundHeap h3).union ((toGroundHeap h4).union (toGroundHeap h5))) :=
    GroundHeap.disjoint_symm (GroundHeap.sub_disjoint_left hs345 (GroundHeap.disjoint_symm hd2))
  have hs2345 : ((toGroundHeap h2).union
      ((toGroundHeap h3).union ((toGroundHeap h4).union (toGroundHeap h5)))).Sub hr1 :=
    GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hs345 hd2) hsub2
  have hd12345 : (toGroundHeap h1).Disjoint
      ((toGroundHeap h2).union ((toGroundHeap h3).union ((toGroundHeap h4).union (toGroundHeap h5)))) :=
    GroundHeap.disjoint_symm (GroundHeap.sub_disjoint_left hs2345 (GroundHeap.disjoint_symm hd1))
  have hsAll : ((toGroundHeap h1).union ((toGroundHeap h2).union
      ((toGroundHeap h3).union ((toGroundHeap h4).union (toGroundHeap h5))))).Sub h :=
    GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hs2345 hd1) hsub1
  have hex1 := dsl_pointsToBytes_to_exact hl1 hh1
  have hex2 := dsl_pointsToBytes_to_exact hl2 hh2
  have hex3 := dsl_pointsToBytes_to_exact hl3 hh3
  have hex4 := dsl_pointsToBytes_to_exact hl4 hh4
  have hex5 := dsl_pointsToBytes_to_exact hl5 hh5
  refine ⟨h1.union (h2.union (h3.union (h4.union h5))),
    by rwa [toGroundHeap_union, toGroundHeap_union, toGroundHeap_union, toGroundHeap_union],
    by rw [toGroundHeap_union, toGroundHeap_union, toGroundHeap_union, toGroundHeap_union]
       exact hex1.sep hd12345 (hex2.sep hd2345 (hex3.sep hd345 (hex4.sep hd45 hex5))),
    ⟨h1, h2.union (h3.union (h4.union h5)),
      (toGroundHeap_disjoint_iff _ _).mp (by rwa [toGroundHeap_union, toGroundHeap_union, toGroundHeap_union]),
      rfl, hh1,
      ⟨h2, h3.union (h4.union h5),
        (toGroundHeap_disjoint_iff _ _).mp (by rwa [toGroundHeap_union, toGroundHeap_union]),
        rfl, hh2,
        ⟨h3, h4.union h5,
          (toGroundHeap_disjoint_iff _ _).mp (by rwa [toGroundHeap_union]),
          rfl, hh3,
          ⟨h4, h5, (toGroundHeap_disjoint_iff _ _).mp hd45, rfl, hh4, hh5⟩⟩⟩⟩⟩

private theorem codeBytesLoaded_of_atomKeepsFrozen {base : BitVec 64} {bs : List (BitVec 8)}
    {m m' : Memory} (hkf : AtomSep.KeepsFrozen m m') (hload : CodeBytesLoaded base bs m) :
    CodeBytesLoaded base bs m' := by
  intro i hi
  obtain ⟨hp, hlf, hr⟩ := hload i hi
  have hc := hkf (base + BitVec.ofNat 64 i) (by simp [hp, Perm.rx, Perm.frozen])
  exact ⟨by unfold Mem.perm; rw [hc]; exact hp,
         by unfold Mem.isLazyFree; rw [hc]; exact hlf,
         by unfold Mem.read8; rw [hc]; exact hr⟩

/-- End-to-end `Specs.Dsl.ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls` on real
    Clang `-O2` compiled `aead_open` (`0x201184`, arbitrary public length `< 2^32`), declassifying
    ONLY the boolean authentication verdict `[.bit (decide (tag = expTag))]` across the single
    verdict branch `cbz w8, 0x2011c4` at `0x2011a8`. -/
private theorem aead_open_elf_computesCtDeclass {syms} :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
      (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
      0x201184#64
      aeadOpenSpec
      (fun _ s => [.bit (decide (s.tag.val = s.expTag.val))])
      aeadOpenEnc := by
  let Mid : CallEnv → AeadOpenLayout → (p : StreamLen) → AeadOpenSec p →
      State → State → GroundHeap → Prop :=
    fun _ loc p s s0 s1 h1 =>
      CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState s1) ∧
      (MachineRegs.ofState s1).x0 = loc.outPtr ∧
      (MachineRegs.ofState s1).x1 = loc.ctPtr ∧
      (MachineRegs.ofState s1).x2 = loc.ksPtr ∧
      (MachineRegs.ofState s1).x3 = BitVec.ofNat 64 p.val ∧
      (MachineRegs.ofState s1).x18 = (MachineRegs.ofState s0).x18 ∧
      (MachineRegs.ofState s1).x30 = (MachineRegs.ofState s0).x30 ∧
      ∃ h1_use : GroundHeap,
        h1_use.Sub h1 ∧
        GroundHoldsExactBupd h1_use
          (ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.ctPtr .full s.ctBs.val ∗
           ptsTo loc.ksPtr .full s.ksBs.val ∗ ptsTo loc.tagPtr .full s.tag.val ∗
           ptsTo loc.expPtr .full s.expTag.val)
  refine computesCTDeclass_ofProgram_of_single_branch_reachesEff
    (.armFeatDit .callerEnabled) Program.noSyscalls
    (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
    0x201184#64 aeadOpenSpec (fun _ s => decide (s.tag.val = s.expTag.val))
    aeadOpenEnc 0x2011a8#64 false [] .sysvPreserveTpidr
    (frozenDom := addrRangeDom arm64TextBase arm64TextBytes.length)
    (ctx := codeAt arm64TextBase arm64TextBytes)
    (hEntryWf := fun _ h => h)
    (hfrozen := fun m hm => codeBytesLoaded_frozen (elfCodeLoaded_to_textLoaded hm))
    (hcut_rx := fun m hm => by
      have haddr : (0x2011a8#64 : BitVec 64) = arm64TextBase + BitVec.ofNat 64 0x88 := rfl
      rw [haddr]
      exact codeBytesLoaded_isRxWord (off := 0x88) (elfCodeLoaded_to_textLoaded hm)
        (by rw [arm64TextBytes_len]; decide))
    (hctx := fun m0 m hm0 hkf =>
      codeBytesLoaded_to_codeAt arm64TextBytes_len_le
        (codeBytesLoaded_of_atomKeepsFrozen hkf (elfCodeLoaded_to_textLoaded hm0)))
    (htotal := aeadOpenEnc_total)
    (t1Of := fun _ loc _ => aeadPhase1Trace loc.tagPtr loc.expPtr)
    (dit1Of := fun _ _ _ => true)
    (tCutOf := fun _ _ _ b => [.pc 0x2011a8#64, .branch b])
    (t2Of := fun _ loc p b =>
      if b then aeadAcceptTrace loc.outPtr loc.ctPtr loc.ksPtr p.val
      else aeadRejectTrace loc.outPtr p.val)
    (exitDitOf := fun _ _ _ _ => true)
    (hExitDit := fun _ _ _ _ => rfl)
    (Mid := Mid)
    (ht1_avoid := fun _ loc _ => by
      have hcode := elfCodeLoaded_to_textLoaded (syms := []) (mkElfRwMem_elfCodeLoaded [])
      exact (aeadPhase1Trace_props hcode loc.tagPtr loc.expPtr).1)
    (ht2_avoid := fun _ loc p b => aeadPhase2Trace_avoid loc p.val b)
    ?_ ?_
  · -- Phase 1: `0x201184..0x2011a4` → cut at `0x2011a8`
    intro cenv loc p _ s s0 h_pre hentry hpre_dsl _
    have hdit0 : s0.dit = true := hentry.2.2.1.1
    have hcode := elfCodeLoaded_to_textLoaded hentry.2.2.2.2.1
    have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
    obtain ⟨_, hnoSvc1, hnoStxr1⟩ := aeadPhase1Trace_props hcode loc.tagPtr loc.expPtr
    rcases hpre_dsl with ⟨_, h_bufs, _, rfl, ⟨rfl, hx0, hx1, hx2, hx3, hx4, hx5⟩,
      ⟨h_out, h_r1, hd1, rfl, hh_out,
       ⟨h_ct, h_r2, hd2, rfl, hh_ct,
        ⟨h_ks, h_r3, hd3, rfl, hh_ks,
         ⟨h_tag, h_exp, hd4, rfl, hh_tag, hh_exp⟩⟩⟩⟩⟩
    rw [dsl_heap_union_empty_left]
    have hfit : p.val < 2 ^ 64 := Nat.lt_trans p.property (by decide)
    have hexOut : GroundHoldsExactBupd (toGroundHeap h_out) (ptsTo loc.outPtr .full s.out0.val) :=
      dsl_pointsToBytes_to_exact (by rw [s.out0.property]; omega) hh_out
    have hexCt : GroundHoldsExactBupd (toGroundHeap h_ct) (ptsTo loc.ctPtr .full s.ctBs.val) :=
      dsl_pointsToBytes_to_exact (by rw [s.ctBs.property]; omega) hh_ct
    have hexKs : GroundHoldsExactBupd (toGroundHeap h_ks) (ptsTo loc.ksPtr .full s.ksBs.val) :=
      dsl_pointsToBytes_to_exact (by rw [s.ksBs.property]; omega) hh_ks
    have hexTag : GroundHoldsExactBupd (toGroundHeap h_tag) (ptsTo loc.tagPtr .full s.tag.val) :=
      dsl_pointsToBytes_to_exact (by rw [s.tag.property]; decide) hh_tag
    have hexExp : GroundHoldsExactBupd (toGroundHeap h_exp) (ptsTo loc.expPtr .full s.expTag.val) :=
      dsl_pointsToBytes_to_exact (by rw [s.expTag.property]; decide) hh_exp
    let P_bufs : AtomSep.SepProp :=
      ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.ctPtr .full s.ctBs.val ∗
      ptsTo loc.ksPtr .full s.ksBs.val ∗ ptsTo loc.tagPtr .full s.tag.val ∗
      ptsTo loc.expPtr .full s.expTag.val
    have hexact : GroundHoldsExactBupd
        (toGroundHeap (h_out.union (h_ct.union (h_ks.union (h_tag.union h_exp))))) P_bufs := by
      rw [toGroundHeap_union, toGroundHeap_union, toGroundHeap_union, toGroundHeap_union]
      have hd_te := (toGroundHeap_disjoint_iff _ _).mpr hd4
      have hd_kte := toGroundHeap_union h_tag h_exp ▸ (toGroundHeap_disjoint_iff _ _).mpr hd3
      have hd_ckte := by
        have h := (toGroundHeap_disjoint_iff _ _).mpr hd2
        rwa [toGroundHeap_union, toGroundHeap_union] at h
      have hd_ockte := by
        have h := (toGroundHeap_disjoint_iff _ _).mpr hd1
        rwa [toGroundHeap_union, toGroundHeap_union, toGroundHeap_union] at h
      exact hexOut.sep hd_ockte (hexCt.sep hd_ckte (hexKs.sep hd_kte (hexTag.sep hd_te hexExp)))
    let rb0 := MachineRegs.ofState s0
    let rb1 : MachineRegs := { rb0 with x9 := 0#64 }
    let rb2 : MachineRegs := { rb1 with x8 := 0#64 }
    have hpc64 : arm64TextBase + BitVec.ofNat 64 0x64 = 0x201184#64 := rfl
    have hpc68 : arm64TextBase + BitVec.ofNat 64 0x68 = 0x201188#64 := rfl
    have hs_init1 := step_pure_ct_unbounded_ctx (onExit := fun _ _ => False)
      (off := 0x64) (w := 0xaa1f03e9#32) (nextPc := 0x201188#64)
      (rb := rb0) (rb' := rb1) (dq := .discarded) (ct0 := [])
      arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x64 (by decide))
      arm64Text_aead_64 dec_aead_mov_x9 (by eff_eval_gpr; rfl)
    have hs_init2 := step_pure_ct_unbounded_ctx (onExit := fun _ _ => False)
      (off := 0x68) (w := 0x2a1f03e8#32) (nextPc := 0x20118c#64)
      (rb := rb1) (rb' := rb2) (dq := .discarded) (ct0 := [.pc 0x201184#64])
      arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x68 (by decide))
      arm64Text_aead_68 dec_aead_mov_w8 (by eff_eval_gpr; rfl)
    rw [hpc64] at hs_init1; rw [hpc68] at hs_init2
    let F_pre : AtomSep.SepProp :=
      ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.ctPtr .full s.ctBs.val ∗
      ptsTo loc.ksPtr .full s.ksBs.val
    obtain ⟨rbCut, hcsCut, hx0Cut, hx1Cut, hx2Cut, hx3Cut, hx18Cut, hx30Cut, hx8Cut, hloop⟩ :=
      aeadTagLoop_reachesEffAt (onExit := fun _ _ => False)
        .discarded F_pre loc.tagPtr loc.expPtr s.tag.val s.expTag.val 0 0#8
        (by rw [s.tag.property]; decide) (by rw [s.tag.property])
        (by rw [s.tag.property, s.expTag.property])
        rb2 hx4 hx5 rfl rfl [.pc 0x201184#64, .pc 0x201188#64]
    have htag0 : loc.tagPtr + BitVec.ofNat 64 0 = loc.tagPtr := BitVec.add_zero _
    have hexp0 : loc.expPtr + BitVec.ofNat 64 0 = loc.expPtr := BitVec.add_zero _
    rw [htag0, hexp0, s.tag.property] at hloop
    have hinit12 : ReachesEffAt (fun _ _ => False) 0x201184#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
          ditOwn .discarded true ∗ regsOwn rb0 ∗ P_bufs)
        0x2011a8#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (aeadPhase1Trace loc.tagPtr loc.expPtr) ∗
          ditOwn .discarded true ∗ regsOwn rbCut ∗ P_bufs) := by
      have hf1 := ReachesEffAt.frame P_bufs hs_init1
      have hf2 := ReachesEffAt.frame P_bufs hs_init2
      have h12 := ReachesEffAt.bind hf1 (ReachesEffAt.conseq (by sep_perm) hf2 (Entails.refl _))
      have h123 := ReachesEffAt.bind h12
        (ReachesEffAt.conseq (by dsimp only [P_bufs, F_pre]; simp only [List.nil_append, List.cons_append]; sep_perm)
          hloop (Entails.refl _))
      exact ReachesEffAt.conseq (by sep_perm) h123
        (by dsimp only [P_bufs, F_pre, aeadPhase1Trace]; sep_perm)
    let P_reg1 : BitVec 64 → MachineRegs → Prop := fun _ rb' =>
      CalleeSavedPreserved rb0 rb' ∧
      rb'.x0 = loc.outPtr ∧ rb'.x1 = loc.ctPtr ∧ rb'.x2 = loc.ksPtr ∧
      rb'.x3 = BitVec.ofNat 64 p.val ∧ rb'.x18 = rb0.x18 ∧ rb'.x30 = rb0.x30 ∧
      rb'.x8 = (tagDiffFold 0#8 s.tag.val s.expTag.val).zeroExtend 64
    refine ⟨.discarded, aeadPhase1Trace loc.tagPtr loc.expPtr, P_bufs, P_reg1,
      fun _ _ => P_bufs, Or.inr rfl, rfl, hnoSvc1, hnoStxr1, (fun _ h => by cases h),
      fun _ _ => inferInstance, hexact, ?_, ?_⟩
    · rw [hdit0]
      refine ReachesEff.conseq (by sep_perm) hinit12 fun pc' => ?_
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine Entails.trans ?_ (sepExists_intro _ rbCut)
      refine pure_sepConj_intro_left
        ⟨hpc', CalleeSavedPreserved.trans {} hcsCut, hx0Cut.trans hx0, hx1Cut.trans hx1,
         hx2Cut.trans hx2, hx3Cut.trans hx3, hx18Cut, hx30Cut, hx8Cut⟩ ?_
      refine Entails.trans (by sep_perm :
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (aeadPhase1Trace loc.tagPtr loc.expPtr) ∗
          ditOwn .discarded true ∗ regsOwn rbCut ∗ P_bufs) ⊢
        (codeAt arm64TextBase arm64TextBytes ∗
          (regsOwn rbCut ∗ P_bufs ∗
            (ctUnboundedCtx ∗ ctTraceOwn (aeadPhase1Trace loc.tagPtr loc.expPtr) ∗
              ditOwn .discarded true))))
        (sepConj_elim_right _ _)
    · intro s1 h1 _ _ _ hPreg1 hkf1 hmov1 hRmid1
      have hcode1 : CodeBytesLoaded arm64TextBase arm64TextBytes s1.mem :=
        codeBytesLoaded_of_atomKeepsFrozen hkf1 hcode
      have hfetch_cut : Program.noSyscalls.fetchMem s1.mem 0x2011a8#64 =
          some (.cbz .W32 false (.gpr 8#5) 0x1c#64) := by
        have haddr : (0x2011a8#64 : BitVec 64) = arm64TextBase + BitVec.ofNat 64 0x88 := rfl
        rw [haddr]
        have hf := codeBytesLoaded_fetchMemStatic (off := 0x88) hcode1
          (by rw [hlenEq]; decide) (align4_textOff 0x88 (by decide)) arm64Text_aead_88
        rw [dec_aead_cbz_w8] at hf
        exact hf
      have hact_eq : (s1.readReg .W32 (.gpr 8#5) == 0#64) = decide (s.tag.val = s.expTag.val) := by
        have hx8_1 : s1.readReg64 (.gpr 8#5) = (tagDiffFold 0#8 s.tag.val s.expTag.val).zeroExtend 64 :=
          hPreg1.2.2.2.2.2.2.2
        have hread32 : s1.readReg .W32 (.gpr 8#5) =
            (((tagDiffFold 0#8 s.tag.val s.expTag.val).zeroExtend 64).truncate 32).zeroExtend 64 := by
          simp only [CpuState.readReg, CpuState.readReg32, hx8_1]
        rw [hread32]
        have hzero : (((tagDiffFold 0#8 s.tag.val s.expTag.val).zeroExtend 64).truncate 32).zeroExtend 64 == 0#64 ↔
            (tagDiffFold 0#8 s.tag.val s.expTag.val == 0#8) = true := by
          rw [beq_iff_eq, beq_iff_eq]
          constructor
          · intro hz
            have h1 := congrArg BitVec.toNat hz
            have hlt : (tagDiffFold 0#8 s.tag.val s.expTag.val).toNat < 256 :=
              (tagDiffFold 0#8 s.tag.val s.expTag.val).isLt
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
            omega
          · intro hz; rw [hz]; rfl
        have hiff : (tagDiffFold 0#8 s.tag.val s.expTag.val = 0#8) ↔ (s.tag.val = s.expTag.val) := by
          rw [tagDiffFold_eq_zero_iff (by rw [s.tag.property, s.expTag.property])]; simp
        by_cases heq : s.tag.val = s.expTag.val
        · have h0 : tagDiffFold 0#8 s.tag.val s.expTag.val = 0#8 := hiff.mpr heq
          rw [h0]; simp [heq]
        · have hne0 : tagDiffFold 0#8 s.tag.val s.expTag.val ≠ 0#8 := fun h => heq (hiff.mp h)
          have hbf : ((((tagDiffFold 0#8 s.tag.val s.expTag.val).zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) = false := by
            cases hc : ((((tagDiffFold 0#8 s.tag.val s.expTag.val).zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp (hzero.mp hc)) hne0
          rw [hbf]; simp [heq]
      obtain ⟨h_dsl_mid, hsub_mid, hex_mid, _⟩ := peel_ptsTo_5
        (by rw [s.out0.property]; omega) (by rw [s.ctBs.property]; omega)
        (by rw [s.ksBs.property]; omega) (by rw [s.tag.property]; decide)
        (by rw [s.expTag.property]; decide) hRmid1
      exact ⟨⟨.cbz .W32 false (.gpr 8#5) 0x1c#64, decide (s.tag.val = s.expTag.val), 0x1c#64,
        hfetch_cut, by simp [condBranchInfo?, hmov1, hact_eq], by simp⟩,
        hPreg1.1, hPreg1.2.1, hPreg1.2.2.1, hPreg1.2.2.2.1, hPreg1.2.2.2.2.1,
        hPreg1.2.2.2.2.2.1, hPreg1.2.2.2.2.2.2.1, toGroundHeap h_dsl_mid, hsub_mid, hex_mid⟩
  · -- Phase 2: post-cut accept (`b = true`, `0x2011c4..0x2011e4`) and reject (`b = false`, `0x2011ac..0x2011c0`)
    intro cenv loc p _ b _ s s0 s1 h1 inst actual offset hentry hMid _ hpc1 hdit1 hkf1
      hfetch1 hinfo1 _
    obtain ⟨hcs01, hx0_1, hx1_1, hx2_1, hx3_1, hx18_1, hx30_1, h1_use, hsub1, hexMid⟩ := hMid
    have hcode0 := elfCodeLoaded_to_textLoaded hentry.2.2.2.2.1
    have hcode1 := codeBytesLoaded_of_atomKeepsFrozen hkf1 hcode0
    have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
    have hfit : p.val < 2 ^ 64 := Nat.lt_trans p.property (by decide)
    have hfetch_cut : Program.noSyscalls.fetchMem s1.mem 0x2011a8#64 =
        some (.cbz .W32 false (.gpr 8#5) 0x1c#64) := by
      have haddr : (0x2011a8#64 : BitVec 64) = arm64TextBase + BitVec.ofNat 64 0x88 := rfl
      rw [haddr]
      have hf := codeBytesLoaded_fetchMemStatic (off := 0x88) hcode1
        (by rw [hlenEq]; decide) (align4_textOff 0x88 (by decide)) arm64Text_aead_88
      rw [dec_aead_cbz_w8] at hf
      exact hf
    rw [hfetch_cut] at hfetch1; injection hfetch1 with hinst; subst hinst
    have h_off : offset = 0x1c#64 := by
      unfold condBranchInfo? at hinfo1
      cases hmp1 : s1.sve.pendingMovprfx with
      | some _ => simp [hmp1] at hinfo1
      | none =>
        simp only [hmp1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hinfo1
        injection hinfo1 with hp_info; exact (Prod.mk.inj hp_info).2.symm
    subst h_off
    refine ⟨by simp [forcedBranchEffects, hpc1, hdit1, ctTrace?, ctEffect?], ?_⟩
    let P_mid : AtomSep.SepProp :=
      ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.ctPtr .full s.ctBs.val ∗
      ptsTo loc.ksPtr .full s.ksBs.val ∗ ptsTo loc.tagPtr .full s.tag.val ∗
      ptsTo loc.expPtr .full s.expTag.val
    let rb1 := MachineRegs.ofState s1
    cases b with
    | true =>
      obtain ⟨hnoSvcA, hnoStxrA⟩ := aeadAcceptTrace_noSvc_noStxr hcode0 loc.outPtr loc.ctPtr loc.ksPtr p.val
      let F_tags : AtomSep.SepProp :=
        ptsTo loc.tagPtr .full s.tag.val ∗ ptsTo loc.expPtr .full s.expTag.val
      obtain ⟨rb2, hcs12, hx18_2, hlr_2, hloop⟩ := xorLoop_reachesEffAt (onExit := fun _ _ => False)
        0xa4 (by decide) (by decide) arm64Text_xorLoop_at_a4 .discarded F_tags
        s.out0.val s.ctBs.val s.ksBs.val (by rw [s.out0.property]; exact hfit)
        (by rw [s.ctBs.property, s.out0.property]) (by rw [s.ksBs.property, s.out0.property])
        rb1 loc.outPtr loc.ctPtr loc.ksPtr hx0_1 hx1_1 hx2_1
        (by rw [s.out0.property]; exact hx3_1) []
      let rb3 : MachineRegs := { rb2 with x0 := 1#64 }
      have hpc_c0 : arm64TextBase + BitVec.ofNat 64 0xc0 = 0x2011e0#64 := rfl
      have hpc_c4 : arm64TextBase + BitVec.ofNat 64 0xc4 = 0x2011e4#64 := rfl
      have hs_mov1 := step_pure_ct_unbounded_ctx (onExit := fun _ _ => False)
        (off := 0xc0) (w := 0x52800020#32) (nextPc := 0x2011e4#64)
        (rb := rb2) (rb' := rb3) (dq := .discarded)
        (ct0 := xorLoopTrace 0xa4 loc.outPtr loc.ctPtr loc.ksPtr p.val)
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0xc0 (by decide))
        arm64Text_aead_c0 dec_aead_mov_w0_1 (by eff_eval_gpr; rfl)
      have hs_ret := step_pure_ct_unbounded_ctx (onExit := fun _ _ => False)
        (off := 0xc4) (w := 0xd65f03c0#32) (nextPc := rb3.x30)
        (rb := rb3) (rb' := rb3) (dq := .discarded)
        (ct0 := xorLoopTrace 0xa4 loc.outPtr loc.ctPtr loc.ksPtr p.val ++ [.pc 0x2011e0#64])
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0xc4 (by decide))
        arm64Text_aead_c4 dec_qr_40 (by eff_eval_gpr)
      rw [hpc_c0] at hs_mov1; rw [hpc_c4] at hs_ret
      let P_acc : AtomSep.SepProp :=
        ptsTo loc.outPtr .full (xorBytes s.ctBs.val s.ksBs.val) ∗
        ptsTo loc.ctPtr .full s.ctBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val ∗
        ptsTo loc.tagPtr .full s.tag.val ∗ ptsTo loc.expPtr .full s.expTag.val
      have hcomb : ReachesEffAt (fun _ _ => False) 0x2011c4#64
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
            ditOwn .discarded true ∗ regsOwn rb1 ∗ P_mid)
          (MachineRegs.ofState s0).x30
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
            ctTraceOwn (aeadAcceptTrace loc.outPtr loc.ctPtr loc.ksPtr p.val) ∗
            ditOwn .discarded true ∗ regsOwn rb3 ∗ P_acc) := by
        have hpcA1 : arm64TextBase + BitVec.ofNat 64 0xa4 = 0x2011c4#64 := rfl
        have hpcA2 : arm64TextBase + BitVec.ofNat 64 (0xa4 + 0x1c) = 0x2011e0#64 := rfl
        rw [hpcA1, hpcA2, List.nil_append, s.out0.property] at hloop
        have hlr3 : rb3.x30 = (MachineRegs.ofState s0).x30 := hlr_2.trans hx30_1
        rw [hlr3] at hs_ret
        have hf_mov := ReachesEffAt.frame P_acc hs_mov1
        have hf_ret := ReachesEffAt.frame P_acc hs_ret
        have h12 := ReachesEffAt.bind hloop
          (ReachesEffAt.conseq (by dsimp only [P_acc, F_tags]; sep_perm) hf_mov (Entails.refl _))
        have h123 := ReachesEffAt.bind h12 (ReachesEffAt.conseq (by sep_perm) hf_ret (Entails.refl _))
        exact ReachesEffAt.conseq (by dsimp only [P_mid, F_tags]; sep_perm) h123
          (by simp only [aeadAcceptTrace, List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
      refine ⟨.discarded, aeadAcceptTrace loc.outPtr loc.ctPtr loc.ksPtr p.val, h1_use, P_mid,
        fun _ rb' => ⌜rb'.x0 = 1#64⌝ ∗ P_acc,
        Or.inr rfl, rfl, hnoSvcA, hnoStxrA, (fun _ h => by cases h),
        fun _ _ => inferInstance, hsub1, hexMid, ?_, ?_⟩
      · have hst_pc : (s1.setPC (0x2011a8#64 + 0x1c#64)).pc = 0x2011c4#64 := rfl
        have hst_rb : MachineRegs.ofState (s1.setPC (0x2011a8#64 + 0x1c#64)) = rb1 := rfl
        simp only [Bool.bne_false, ↓reduceIte, hst_pc, hst_rb]
        refine ReachesEff.conseq (by sep_perm) hcomb fun pc' => ?_
        refine pure_sepConj_elim_left fun hpc' => ?_
        refine Entails.trans ?_ (sepExists_intro _ rb3)
        refine pure_sepConj_intro_left
          ⟨hpc', CalleeSavedPreserved.trans hcs01 (CalleeSavedPreserved.trans hcs12 {}),
           fun h => nomatch h⟩ ?_
        refine Entails.trans (by sep_perm :
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
            ctTraceOwn (aeadAcceptTrace loc.outPtr loc.ctPtr loc.ksPtr p.val) ∗
            ditOwn .discarded true ∗ regsOwn rb3 ∗ P_acc) ⊢
          (codeAt arm64TextBase arm64TextBytes ∗
            (regsOwn rb3 ∗ P_acc ∗
              (ctUnboundedCtx ∗ ctTraceOwn (aeadAcceptTrace loc.outPtr loc.ctPtr loc.ksPtr p.val) ∗
                ditOwn .discarded true))))
          (Entails.trans (sepConj_elim_right _ _) ?_)
        refine sepConj_mono (Entails.refl _) (sepConj_mono ?_ (Entails.refl _))
        exact pure_sepConj_intro_left rfl (Entails.refl _)
      · intro sf h_post hbeq _ _ _ _ _ _ hRpost
        have hteq : s.tag.val = s.expTag.val := of_decide_eq_true hbeq
        obtain ⟨hx0_f, hbufs_f⟩ := GroundHoldsAt.pure_sep_elim hRpost
        have hxor_len : (xorBytes s.ctBs.val s.ksBs.val).length = p.val := by
          rw [xorBytes_length (by rw [s.ctBs.property, s.ksBs.property]), s.ctBs.property]
        obtain ⟨h_dsl, hsub_dsl, _, hdsl_bufs⟩ := peel_ptsTo_5
          (by rw [hxor_len]; omega) (by rw [s.ctBs.property]; omega)
          (by rw [s.ksBs.property]; omega) (by rw [s.tag.property]; decide)
          (by rw [s.expTag.property]; decide) hbufs_f
        refine ⟨h_dsl, hsub_dsl, ?_⟩
        change sf.readReg64 .x0 = 1#64 at hx0_f
        dsimp only [aeadOpenEnc, aeadOpenSpec]
        simp only [hteq, ↓reduceIte]
        rw [dsl_sep_pure_left hx0_f]
        simpa [hteq] using hdsl_bufs
    | false =>
      obtain ⟨hnoSvcR, hnoStxrR⟩ := aeadRejectTrace_noSvc_noStxr hcode0 loc.outPtr p.val
      have hpc_8c : arm64TextBase + BitVec.ofNat 64 0x8c = 0x2011ac#64 := rfl
      have hpc_9c : arm64TextBase + BitVec.ofNat 64 0x9c = 0x2011bc#64 := rfl
      have hpc_a0 : arm64TextBase + BitVec.ofNat 64 0xa0 = 0x2011c0#64 := rfl
      let P_rej : AtomSep.SepProp :=
        ptsTo loc.outPtr .full (List.replicate p.val 0#8) ∗
        ptsTo loc.ctPtr .full s.ctBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val ∗
        ptsTo loc.tagPtr .full s.tag.val ∗ ptsTo loc.expPtr .full s.expTag.val
      have hzeroStep : ∃ rb2 : MachineRegs,
          CalleeSavedPreserved rb1 rb2 ∧ rb2.x30 = rb1.x30 ∧
          ReachesEffAt (fun _ _ => False) 0x2011ac#64
            (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
              ditOwn .discarded true ∗ regsOwn rb1 ∗ P_mid)
            0x2011bc#64
            (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
              ctTraceOwn (match p.val with
                | 0 => [.pc 0x2011ac#64, .branch true]
                | n + 1 => [.pc 0x2011ac#64, .branch false] ++ aeadZeroInnerTrace loc.outPtr (n + 1)) ∗
              ditOwn .discarded true ∗ regsOwn rb2 ∗ P_rej) := by
        cases hlenP : p.val with
        | zero =>
          have hout_nil : s.out0.val = [] := List.eq_nil_of_length_eq_zero (by rw [s.out0.property, hlenP])
          have hrep0 : List.replicate p.val 0#8 = [] := by rw [hlenP]; rfl
          have hx3_zero : rb1.x3 = 0#64 := by rw [hx3_1, hlenP]
          have hs_cbz := step_condBr_ct_unbounded_ctx (onExit := fun _ _ => False)
            (off := 0x8c) (w := 0xb4000083#32) (nextPc := 0x2011bc#64)
            (rb := rb1) (rb' := rb1) (taken := true) (dq := .discarded) (ct0 := [])
            arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x8c (by decide))
            arm64Text_aead_8c dec_aead_cbz_x3
            (by eff_eval_gpr
                change some (if (if false = true then (rb1.x3 == 0#64) != true else rb1.x3 == 0#64) = true
                  then arm64TextBase + 140#64 + 16#64 else arm64TextBase + 140#64 + 4#64, rb1) =
                  some (0x2011bc#64, rb1)
                rw [hx3_zero]; rfl)
            (by change some (rb1.x3 == 0#64) = some true; rw [hx3_zero]; rfl)
          rw [hpc_8c] at hs_cbz
          refine ⟨rb1, {}, rfl, ?_⟩
          have hP_eq : P_mid = P_rej := by dsimp only [P_mid, P_rej]; rw [hout_nil, hrep0]
          rw [hP_eq]
          exact ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame P_rej hs_cbz)
            (by simp only [List.nil_append]; sep_perm)
        | succ n =>
          have hn_lt : n + 1 < 2 ^ 64 := hlenP ▸ hfit
          have hne0 : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
            intro h0
            have htn := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt] at htn
            exact Nat.succ_ne_zero n htn
          have hbeq0 : (BitVec.ofNat 64 (n + 1) == 0#64) = false := beq_false_of_ne hne0
          have hx3_succ : rb1.x3 = BitVec.ofNat 64 (n + 1) := by rw [hx3_1, hlenP]
          have hs_cbz := step_condBr_ct_unbounded_ctx (onExit := fun _ _ => False)
            (off := 0x8c) (w := 0xb4000083#32) (nextPc := 0x2011b0#64)
            (rb := rb1) (rb' := rb1) (taken := false) (dq := .discarded) (ct0 := [])
            arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x8c (by decide))
            arm64Text_aead_8c dec_aead_cbz_x3
            (by eff_eval_gpr
                change some (if (if false = true then (rb1.x3 == 0#64) != true else rb1.x3 == 0#64) = true
                  then arm64TextBase + 140#64 + 16#64 else arm64TextBase + 140#64 + 4#64, rb1) =
                  some (0x2011b0#64, rb1)
                rw [hx3_succ, hbeq0]; rfl)
            (by change some (rb1.x3 == 0#64) = some false; rw [hx3_succ, hbeq0])
          rw [hpc_8c] at hs_cbz
          let F_rest : AtomSep.SepProp :=
            ptsTo loc.ctPtr .full s.ctBs.val ∗ ptsTo loc.ksPtr .full s.ksBs.val ∗
            ptsTo loc.tagPtr .full s.tag.val ∗ ptsTo loc.expPtr .full s.expTag.val
          obtain ⟨rb2, hcs12, _, hlr_2, hzero⟩ := aeadZeroInner_reachesEffAt (onExit := fun _ _ => False)
            .discarded F_rest s.out0.val (by rw [s.out0.property, hlenP]; omega)
            (by rw [s.out0.property]; exact hfit) rb1 loc.outPtr hx0_1
            (by rw [s.out0.property]; exact hx3_1) [.pc 0x2011ac#64, .branch false]
          have htr_succ : aeadZeroInnerTrace loc.outPtr s.out0.val.length =
              aeadZeroInnerTrace loc.outPtr (n + 1) := by rw [s.out0.property, hlenP]
          have hrep_succ : List.replicate s.out0.val.length 0#8 = List.replicate p.val 0#8 := by
            rw [s.out0.property]
          rw [htr_succ, hrep_succ] at hzero
          refine ⟨rb2, hcs12, hlr_2, ?_⟩
          have hf_cbz := ReachesEffAt.frame P_mid hs_cbz
          have h12 := ReachesEffAt.bind hf_cbz
            (ReachesEffAt.conseq (by dsimp only [P_mid, F_rest]; simp only [List.nil_append]; sep_perm)
              hzero (Entails.refl _))
          exact ReachesEffAt.conseq (by sep_perm) h12 (by dsimp only [P_rej, F_rest]; sep_perm)
      obtain ⟨rb2, hcs12, hlr_2, hzero⟩ := hzeroStep
      let rb3 : MachineRegs := { rb2 with x0 := 0#64 }
      let trPrefix : List Effect := match p.val with
        | 0 => [.pc 0x2011ac#64, .branch true]
        | n + 1 => [.pc 0x2011ac#64, .branch false] ++ aeadZeroInnerTrace loc.outPtr (n + 1)
      have hs_mov0 := step_pure_ct_unbounded_ctx (onExit := fun _ _ => False)
        (off := 0x9c) (w := 0xaa1f03e0#32) (nextPc := 0x2011c0#64)
        (rb := rb2) (rb' := rb3) (dq := .discarded) (ct0 := trPrefix)
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x9c (by decide))
        arm64Text_aead_9c dec_aead_mov_x0_z (by eff_eval_gpr; rfl)
      have hs_ret := step_pure_ct_unbounded_ctx (onExit := fun _ _ => False)
        (off := 0xa0) (w := 0xd65f03c0#32) (nextPc := rb3.x30)
        (rb := rb3) (rb' := rb3) (dq := .discarded) (ct0 := trPrefix ++ [.pc 0x2011bc#64])
        arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0xa0 (by decide))
        arm64Text_aead_a0 dec_qr_40 (by eff_eval_gpr)
      rw [hpc_9c] at hs_mov0; rw [hpc_a0] at hs_ret
      have hcomb : ReachesEffAt (fun _ _ => False) 0x2011ac#64
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
            ditOwn .discarded true ∗ regsOwn rb1 ∗ P_mid)
          (MachineRegs.ofState s0).x30
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
            ctTraceOwn (aeadRejectTrace loc.outPtr p.val) ∗
            ditOwn .discarded true ∗ regsOwn rb3 ∗ P_rej) := by
        have hlr3 : rb3.x30 = (MachineRegs.ofState s0).x30 := hlr_2.trans hx30_1
        rw [hlr3] at hs_ret
        have hf_mov := ReachesEffAt.frame P_rej hs_mov0
        have hf_ret := ReachesEffAt.frame P_rej hs_ret
        have h12 := ReachesEffAt.bind hzero (ReachesEffAt.conseq (by sep_perm) hf_mov (Entails.refl _))
        have h123 := ReachesEffAt.bind h12 (ReachesEffAt.conseq (by sep_perm) hf_ret (Entails.refl _))
        exact ReachesEffAt.conseq (by sep_perm) h123
          (by simp only [aeadRejectTrace, trPrefix, List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
      refine ⟨.discarded, aeadRejectTrace loc.outPtr p.val, h1_use, P_mid,
        fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ P_rej,
        Or.inr rfl, rfl, hnoSvcR, hnoStxrR, (fun _ h => by cases h),
        fun _ _ => inferInstance, hsub1, hexMid, ?_, ?_⟩
      · have hst_pc : s1.advancePC.pc = 0x2011ac#64 := by
          simp only [CpuState.advancePC, hpc1]; rfl
        have hst_rb : MachineRegs.ofState s1.advancePC = rb1 := rfl
        simp only [Bool.bne_false, Bool.false_eq_true, ↓reduceIte, hst_pc, hst_rb]
        refine ReachesEff.conseq (by sep_perm) hcomb fun pc' => ?_
        refine pure_sepConj_elim_left fun hpc' => ?_
        refine Entails.trans ?_ (sepExists_intro _ rb3)
        refine pure_sepConj_intro_left
          ⟨hpc', CalleeSavedPreserved.trans hcs01 (CalleeSavedPreserved.trans hcs12 {}),
           fun h => nomatch h⟩ ?_
        refine Entails.trans (by sep_perm :
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
            ctTraceOwn (aeadRejectTrace loc.outPtr p.val) ∗
            ditOwn .discarded true ∗ regsOwn rb3 ∗ P_rej) ⊢
          (codeAt arm64TextBase arm64TextBytes ∗
            (regsOwn rb3 ∗ P_rej ∗
              (ctUnboundedCtx ∗ ctTraceOwn (aeadRejectTrace loc.outPtr p.val) ∗
                ditOwn .discarded true))))
          (Entails.trans (sepConj_elim_right _ _) ?_)
        refine sepConj_mono (Entails.refl _) (sepConj_mono ?_ (Entails.refl _))
        exact pure_sepConj_intro_left rfl (Entails.refl _)
      · intro sf h_post hbeq _ _ _ _ _ _ hRpost
        have htne : s.tag.val ≠ s.expTag.val := of_decide_eq_false hbeq
        obtain ⟨hx0_f, hbufs_f⟩ := GroundHoldsAt.pure_sep_elim hRpost
        obtain ⟨h_dsl, hsub_dsl, _, hdsl_bufs⟩ := peel_ptsTo_5
          (by rw [List.length_replicate]; omega) (by rw [s.ctBs.property]; omega)
          (by rw [s.ksBs.property]; omega) (by rw [s.tag.property]; decide)
          (by rw [s.expTag.property]; decide) hbufs_f
        refine ⟨h_dsl, hsub_dsl, ?_⟩
        change sf.readReg64 .x0 = 0#64 at hx0_f
        dsimp only [aeadOpenEnc, aeadOpenSpec]
        simp only [htne, ↓reduceIte, Bool.false_eq_true]
        rw [dsl_sep_pure_left hx0_f]
        exact hdsl_bufs

/-- Whole-ELF `ElfLib.computesCtDeclass` certificate for Clang `-O2` compiled `aead_open`,
    declassifying ONLY the boolean authentication verdict `[.bit (decide (tag = expTag))]`. -/
theorem aead_open_elfLib_computesCtDeclass :
    cryptoAcidArm64Lib.computesCtDeclass (.armFeatDit .callerEnabled) .noSyscalls
      "aead_open"
      aeadOpenSpec
      (fun _ s => [.bit (decide (s.tag.val = s.expTag.val))])
      aeadOpenEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidArm64_parse_exists
  simpa [asciiBytes] using
    elfLib_computesCtDeclass_of_fastCheck (lib := cryptoAcidArm64Lib)
      (target := asciiBytes "aead_open") (entry := 0x201184#64)
      (segStart := 0x201000) (segLen := 0x1000)
      hparse cryptoAcidArm64_sym_aead cryptoAcidArm64_hasRx
      (by decide) (by decide) (by decide) (aead_open_elf_computesCtDeclass (syms := syms))

/-! ## 8. Acid Test 5: `chacha20_qr_alloc_scratch` (`0x20124c`, `EnvModel.linuxAlloc` via `SubroutineCtAlloc`) -/

-- Exact compiled words of `chacha20_qr_alloc_scratch` (`0x20124c..0x2012e0`, offsets `0x12c..0x1c0`).
private theorem arm64Text_alloc_12c : (arm64TextBytes.drop 0x12c).take 4 = leBytes32 0xaa0103ea#32 := by decide +kernel
private theorem arm64Text_alloc_130 : (arm64TextBytes.drop 0x130).take 4 = leBytes32 0xaa0003e9#32 := by decide +kernel
private theorem arm64Text_alloc_134 : (arm64TextBytes.drop 0x134).take 4 = leBytes32 0xaa1f03e0#32 := by decide +kernel
private theorem arm64Text_alloc_138 : (arm64TextBytes.drop 0x138).take 4 = leBytes32 0x52820001#32 := by decide +kernel
private theorem arm64Text_alloc_13c : (arm64TextBytes.drop 0x13c).take 4 = leBytes32 0x52800062#32 := by decide +kernel
private theorem arm64Text_alloc_140 : (arm64TextBytes.drop 0x140).take 4 = leBytes32 0x52800443#32 := by decide +kernel
private theorem arm64Text_alloc_144 : (arm64TextBytes.drop 0x144).take 4 = leBytes32 0x92800004#32 := by decide +kernel
private theorem arm64Text_alloc_148 : (arm64TextBytes.drop 0x148).take 4 = leBytes32 0xaa1f03e5#32 := by decide +kernel
private theorem arm64Text_alloc_14c : (arm64TextBytes.drop 0x14c).take 4 = leBytes32 0x52801bc8#32 := by decide +kernel
private theorem arm64Text_alloc_150 : (arm64TextBytes.drop 0x150).take 4 = leBytes32 0xd4000001#32 := by decide +kernel
private theorem arm64Text_alloc_154 : (arm64TextBytes.drop 0x154).take 4 = leBytes32 0xb7f80360#32 := by decide +kernel
private theorem arm64Text_alloc_158 : (arm64TextBytes.drop 0x158).take 4 = leBytes32 0xb9400148#32 := by decide +kernel
private theorem arm64Text_alloc_15c : (arm64TextBytes.drop 0x15c).take 4 = leBytes32 0x52820001#32 := by decide +kernel
private theorem arm64Text_alloc_160 : (arm64TextBytes.drop 0x160).take 4 = leBytes32 0xb9000008#32 := by decide +kernel
private theorem arm64Text_alloc_164 : (arm64TextBytes.drop 0x164).take 4 = leBytes32 0xb940054b#32 := by decide +kernel
private theorem arm64Text_alloc_168 : (arm64TextBytes.drop 0x168).take 4 = leBytes32 0xb900040b#32 := by decide +kernel
private theorem arm64Text_alloc_16c : (arm64TextBytes.drop 0x16c).take 4 = leBytes32 0x0b080168#32 := by decide +kernel
private theorem arm64Text_alloc_170 : (arm64TextBytes.drop 0x170).take 4 = leBytes32 0xb940094c#32 := by decide +kernel
private theorem arm64Text_alloc_174 : (arm64TextBytes.drop 0x174).take 4 = leBytes32 0xb900080c#32 := by decide +kernel
private theorem arm64Text_alloc_178 : (arm64TextBytes.drop 0x178).take 4 = leBytes32 0xb9400d4a#32 := by decide +kernel
private theorem arm64Text_alloc_17c : (arm64TextBytes.drop 0x17c).take 4 = leBytes32 0x4a08014a#32 := by decide +kernel
private theorem arm64Text_alloc_180 : (arm64TextBytes.drop 0x180).take 4 = leBytes32 0x138a414a#32 := by decide +kernel
private theorem arm64Text_alloc_184 : (arm64TextBytes.drop 0x184).take 4 = leBytes32 0x0b0c014c#32 := by decide +kernel
private theorem arm64Text_alloc_188 : (arm64TextBytes.drop 0x188).take 4 = leBytes32 0x4a0b018b#32 := by decide +kernel
private theorem arm64Text_alloc_18c : (arm64TextBytes.drop 0x18c).take 4 = leBytes32 0x138b516b#32 := by decide +kernel
private theorem arm64Text_alloc_190 : (arm64TextBytes.drop 0x190).take 4 = leBytes32 0x0b080168#32 := by decide +kernel
private theorem arm64Text_alloc_194 : (arm64TextBytes.drop 0x194).take 4 = leBytes32 0x4a0a010a#32 := by decide +kernel
private theorem arm64Text_alloc_198 : (arm64TextBytes.drop 0x198).take 4 = leBytes32 0x138a614a#32 := by decide +kernel
private theorem arm64Text_alloc_19c : (arm64TextBytes.drop 0x19c).take 4 = leBytes32 0x0b0c014c#32 := by decide +kernel
private theorem arm64Text_alloc_1a0 : (arm64TextBytes.drop 0x1a0).take 4 = leBytes32 0x4a0b018b#32 := by decide +kernel
private theorem arm64Text_alloc_1a4 : (arm64TextBytes.drop 0x1a4).take 4 = leBytes32 0x2901292c#32 := by decide +kernel
private theorem arm64Text_alloc_1a8 : (arm64TextBytes.drop 0x1a8).take 4 = leBytes32 0x138b656a#32 := by decide +kernel
private theorem arm64Text_alloc_1ac : (arm64TextBytes.drop 0x1ac).take 4 = leBytes32 0x29002928#32 := by decide +kernel
private theorem arm64Text_alloc_1b0 : (arm64TextBytes.drop 0x1b0).take 4 = leBytes32 0x52801ae8#32 := by decide +kernel
private theorem arm64Text_alloc_1b4 : (arm64TextBytes.drop 0x1b4).take 4 = leBytes32 0xa9007c1f#32 := by decide +kernel
private theorem arm64Text_alloc_1b8 : (arm64TextBytes.drop 0x1b8).take 4 = leBytes32 0xd4000001#32 := by decide +kernel
private theorem arm64Text_alloc_1bc : (arm64TextBytes.drop 0x1bc).take 4 = leBytes32 0xaa1f03e0#32 := by decide +kernel
private theorem arm64Text_alloc_1c0 : (arm64TextBytes.drop 0x1c0).take 4 = leBytes32 0xd65f03c0#32 := by decide +kernel

private abbrev wordAllocMovX10X1 : BitVec 32 := 0xaa0103ea#32
private abbrev wordAllocMovX9X0 : BitVec 32 := 0xaa0003e9#32
private abbrev wordAllocMovW1_4k : BitVec 32 := 0x52820001#32
private abbrev wordAllocMovW2_3 : BitVec 32 := 0x52800062#32
private abbrev wordAllocMovW3_22 : BitVec 32 := 0x52800443#32
private abbrev wordAllocMovX4M1 : BitVec 32 := 0x92800004#32
private abbrev wordAllocMovX5_0 : BitVec 32 := 0xaa1f03e5#32
private abbrev wordAllocMovW8_222 : BitVec 32 := 0x52801bc8#32
private abbrev wordAllocSvc0 : BitVec 32 := 0xd4000001#32
private abbrev wordAllocTbnz : BitVec 32 := 0xb7f80360#32
private abbrev wordAllocLdrW8 : BitVec 32 := 0xb9400148#32
private abbrev wordAllocStrW8 : BitVec 32 := 0xb9000008#32
private abbrev wordAllocLdrW11 : BitVec 32 := 0xb940054b#32
private abbrev wordAllocStrW11 : BitVec 32 := 0xb900040b#32
private abbrev wordAllocAddW8 : BitVec 32 := 0x0b080168#32
private abbrev wordAllocLdrW12 : BitVec 32 := 0xb940094c#32
private abbrev wordAllocStrW12 : BitVec 32 := 0xb900080c#32
private abbrev wordAllocLdrW10 : BitVec 32 := 0xb9400d4a#32
private abbrev wordAllocAddW12 : BitVec 32 := 0x0b0c014c#32
private abbrev wordAllocEorW11 : BitVec 32 := 0x4a0b018b#32
private abbrev wordAllocRorW11_20 : BitVec 32 := 0x138b516b#32
private abbrev wordAllocStpHi : BitVec 32 := 0x2901292c#32
private abbrev wordAllocRorW10_25 : BitVec 32 := 0x138b656a#32
private abbrev wordAllocStpLo : BitVec 32 := 0x29002928#32
private abbrev wordAllocMovW8_215 : BitVec 32 := 0x52801ae8#32
private abbrev wordAllocStpZero : BitVec 32 := 0xa9007c1f#32

private theorem dec_alloc_mov_x10_x1 : Arm64.decode wordAllocMovX10X1 =
    some (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 1#5) .LSL 0) := by decide +kernel
private theorem dec_alloc_mov_x9_x0 : Arm64.decode wordAllocMovX9X0 =
    some (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 0#5) .LSL 0) := by decide +kernel
private theorem dec_alloc_mov_w1_4k : Arm64.decode wordAllocMovW1_4k =
    some (.moveWide .W32 .MOVZ (.gpr 1#5) 0x1000#16 0) := by decide +kernel
private theorem dec_alloc_mov_w2_3 : Arm64.decode wordAllocMovW2_3 =
    some (.moveWide .W32 .MOVZ (.gpr 2#5) 3#16 0) := by decide +kernel
private theorem dec_alloc_mov_w3_22 : Arm64.decode wordAllocMovW3_22 =
    some (.moveWide .W32 .MOVZ (.gpr 3#5) 0x22#16 0) := by decide +kernel
private theorem dec_alloc_mov_x4_m1 : Arm64.decode wordAllocMovX4M1 =
    some (.moveWide .W64 .MOVN (.gpr 4#5) 0#16 0) := by decide +kernel
private theorem dec_alloc_mov_x5_0 : Arm64.decode wordAllocMovX5_0 =
    some (.logicalShift .W64 .ORR (.gpr 5#5) .xzr .xzr .LSL 0) := by decide +kernel
private theorem dec_alloc_mov_w8_222 : Arm64.decode wordAllocMovW8_222 =
    some (.moveWide .W32 .MOVZ (.gpr 8#5) 0xde#16 0) := by decide +kernel
private theorem dec_alloc_svc0 : Arm64.decode wordAllocSvc0 =
    some (.system false 0#16) := by decide +kernel
private theorem dec_alloc_tbnz : Arm64.decode wordAllocTbnz =
    some (.tbz .W64 true (.gpr 0#5) 63 0x6c#64) := by decide +kernel
private theorem dec_alloc_ldr_w8 : Arm64.decode wordAllocLdrW8 =
    some (.ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 10#5) 0#64)) := by decide +kernel
private theorem dec_alloc_str_w8 : Arm64.decode wordAllocStrW8 =
    some (.str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0#64)) := by decide +kernel
private theorem dec_alloc_ldr_w11 : Arm64.decode wordAllocLdrW11 =
    some (.ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 10#5) 4#64)) := by decide +kernel
private theorem dec_alloc_str_w11 : Arm64.decode wordAllocStrW11 =
    some (.str .W32 (.gpr 11#5) (.Offset (.gpr 0#5) 4#64)) := by decide +kernel
private theorem dec_alloc_add_w8 : Arm64.decode wordAllocAddW8 =
    some (.addSubShift .W32 .ADD (.gpr 8#5) (.gpr 11#5) (.gpr 8#5) .LSL 0) := by decide +kernel
private theorem dec_alloc_ldr_w12 : Arm64.decode wordAllocLdrW12 =
    some (.ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 10#5) 8#64)) := by decide +kernel
private theorem dec_alloc_str_w12 : Arm64.decode wordAllocStrW12 =
    some (.str .W32 (.gpr 12#5) (.Offset (.gpr 0#5) 8#64)) := by decide +kernel
private theorem dec_alloc_ldr_w10 : Arm64.decode wordAllocLdrW10 =
    some (.ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 10#5) 0xc#64)) := by decide +kernel
private theorem dec_alloc_add_w12 : Arm64.decode wordAllocAddW12 =
    some (.addSubShift .W32 .ADD (.gpr 12#5) (.gpr 10#5) (.gpr 12#5) .LSL 0) := by decide +kernel
private theorem dec_alloc_eor_w11 : Arm64.decode wordAllocEorW11 =
    some (.logicalShift .W32 .EOR (.gpr 11#5) (.gpr 12#5) (.gpr 11#5) .LSL 0) := by decide +kernel
private theorem dec_alloc_ror_w11_20 : Arm64.decode wordAllocRorW11_20 =
    some (.extr .W32 (.gpr 11#5) (.gpr 11#5) (.gpr 11#5) 20) := by decide +kernel
private theorem dec_alloc_stp_hi : Arm64.decode wordAllocStpHi =
    some (.stp .W32 (.gpr 12#5) (.gpr 10#5) (.Offset (.gpr 9#5) 8#64)) := by decide +kernel
private theorem dec_alloc_ror_w10_25 : Arm64.decode wordAllocRorW10_25 =
    some (.extr .W32 (.gpr 10#5) (.gpr 11#5) (.gpr 11#5) 25) := by decide +kernel
private theorem dec_alloc_stp_lo : Arm64.decode wordAllocStpLo =
    some (.stp .W32 (.gpr 8#5) (.gpr 10#5) (.Offset (.gpr 9#5) 0#64)) := by decide +kernel
private theorem dec_alloc_mov_w8_215 : Arm64.decode wordAllocMovW8_215 =
    some (.moveWide .W32 .MOVZ (.gpr 8#5) 0xd7#16 0) := by decide +kernel
private theorem dec_alloc_stp_zero : Arm64.decode wordAllocStpZero =
    some (.stp .W64 .xzr .xzr (.Offset (.gpr 0#5) 0#64)) := by decide +kernel

/-- Entry invariant for `chacha20_qr_alloc_scratch` under `EnvModel.linuxAlloc`: standard
    `WellFormedEntry` plus sufficient RLIMIT/RAM/VA headroom for one 4 KiB scratch page. -/
@[expose] def allocQrEntryInv (s0 : State) : Prop :=
  WellFormedEntry s0 ∧
  s0.os.rlimitAsExceeded 4096 = false ∧
  s0.os.rlimitDataExceeded 4096 = false ∧
  4096 ≤ s0.os.physMemAvail ∧
  ∃ b : BitVec 64, ValidMmapAddr s0.mem b 4096

/-- Secret input to `chacha20_qr_alloc_scratch`: initial 16-byte `out0` plus 4 input words `(a,b,c,d)`. -/
structure AllocQrSec where
  out0 : { bs : List (BitVec 8) // bs.length = 16 }
  a    : BitVec 32
  b    : BitVec 32
  c    : BitVec 32
  d    : BitVec 32

/-- AAPCS64 pointer layout `(outPtr, inPtr)` for `chacha20_qr_alloc_scratch`. -/
structure AllocQrLayout where
  outPtr : BitVec 64
  inPtr  : BitVec 64

/-- AAPCS64 `FnEncoding` for `chacha20_qr_alloc_scratch(out, in)` returning `0` on success. -/
@[expose] def allocQrEnc :
    FnEncoding AllocQrLayout Unit (fun _ => AllocQrSec)
      (fun _ => BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) where
  validLayout _ loc _ :=
    loc.outPtr.toNat + 16 ≤ USER_VA_LIMIT ∧
    loc.inPtr.toNat + 16 ≤ USER_VA_LIMIT ∧
    (∀ i, i < 16 → ¬ ((0x200000#64).toNat ≤ (loc.outPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.outPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < 16 → ¬ ((0x200000#64).toNat ≤ (loc.inPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.inPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    rangesDisjoint loc.outPtr 16 loc.inPtr 16
  pre loc _ s s0 :=
    ⌜s0.readReg64 .x0 = loc.outPtr ∧ s0.readReg64 .x1 = loc.inPtr⌝ ∗
    (loc.outPtr ↦ₛ s.out0.val) ∗ (loc.inPtr ↦ₛ pack4u32 s.a s.b s.c s.d)
  post loc _ s res _ sf :=
    ⌜sf.readReg64 .x0 = 0#64⌝ ∗
    (loc.outPtr ↦ₛ pack4u32 res.1 res.2.1 res.2.2.1 res.2.2.2) ∗
    (loc.inPtr ↦ₛ pack4u32 s.a s.b s.c s.d)

private theorem mkElfRwMem_exists_free_4k (outPtr inPtr : BitVec 64)
    (ho : outPtr.toNat + 16 ≤ USER_VA_LIMIT) (hi : inPtr.toNat + 16 ≤ USER_VA_LIMIT) :
    ∃ b : BitVec 64, ValidMmapAddr (mkElfRwMem [(outPtr, 16), (inPtr, 16)]) b 4096 := by
  -- Any two 16-byte buffers overlap at most 4 distinct 4 KiB pages, so at least one of the 5
  -- aligned pages `0x600000, 0x601000, 0x602000, 0x603000, 0x604000` is completely free.
  have hcheckPage : ∀ (b : BitVec 64),
      0x600000 ≤ b.toNat → b.toNat ≤ 0x604000 → b.toNat % 4096 = 0 →
      (∀ x : BitVec 64, (x - b).toNat < 4096 →
        ¬ (x - outPtr).toNat < 16 ∧ ¬ (x - inPtr).toNat < 16) →
      ValidMmapAddr (mkElfRwMem [(outPtr, 16), (inPtr, 16)]) b 4096 := by
    intro b hlo hhi hpg hdisj
    have hlim : b.toNat + 4096 ≤ USER_VA_LIMIT := by
      have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
    refine ⟨by decide, by decide, by have : MMAP_MIN_ADDR = 0x10000 := rfl; omega, hpg, hlim, ?_⟩
    have haux : ∀ (addr : BitVec 64) (n : Nat),
        b.toNat ≤ addr.toNat → addr.toNat + n ≤ b.toNat + 4096 →
        (mkElfRwMem [(outPtr, 16), (inPtr, 16)]).canMap addr n = true := by
      intro addr n; induction n generalizing addr with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro ha_lo ha_hi
        simp only [Mem.canMap, Mem.allPerm, Bool.and_eq_true]
        have hsub : (addr - b).toNat < 4096 := by
          rw [BitVec.toNat_sub]; have := addr.isLt; have := b.isLt; omega
        have ⟨hnoO, hnoI⟩ := hdisj addr hsub
        have hc1 : ¬ ((0x200000#64).toNat ≤ addr.toNat ∧ addr.toNat < 0x201000) := by
          simp only [BitVec.toNat_ofNat]; omega
        have hc2 : ¬ ((0x201000#64).toNat ≤ addr.toNat ∧ addr.toNat < 0x202000) := by
          simp only [BitVec.toNat_ofNat]; omega
        have hany : ([(outPtr, 16), (inPtr, 16)] : List (BitVec 64 × Nat)).any
            (fun r => decide ((addr - r.1).toNat < r.2)) = false := by
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
            decide_eq_false_iff_not]
          exact ⟨hnoO, hnoI⟩
        have hp : (mkElfRwMem [(outPtr, 16), (inPtr, 16)]).perm addr = none := by
          simp only [Mem.perm, mkElfRwMem, hc1, hc2, hany, Bool.false_eq_true, ↓reduceIte]
        have hadd1 : (addr + 1#64).toNat = addr.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        exact ⟨by rw [hp]; rfl, ih (addr + 1#64) (by omega) (by omega)⟩
    exact haux b 4096 (Nat.le_refl _) (Nat.le_refl _)
  have hdisjOf : ∀ (b p : BitVec 64),
      0x600000 ≤ b.toNat → b.toNat ≤ 0x604000 → p.toNat + 16 ≤ USER_VA_LIMIT →
      (p.toNat + 16 ≤ b.toNat ∨ b.toNat + 4096 ≤ p.toNat) →
      ∀ x : BitVec 64, (x - b).toNat < 4096 → ¬ (x - p).toNat < 16 := by
    intro b p hlo hhi hpva hsep x hxb hxp
    have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hx := x.isLt; have hb := b.isLt; have hp := p.isLt
    rw [BitVec.toNat_sub] at hxb hxp
    omega
  -- Partition `0x600000..0x605000` into 5 aligned pages; pigeonhole on `outPtr` and `inPtr`.
  by_cases h0 : (outPtr.toNat + 16 ≤ 0x600000 ∨ 0x601000 ≤ outPtr.toNat) ∧
                (inPtr.toNat + 16 ≤ 0x600000 ∨ 0x601000 ≤ inPtr.toNat)
  · exact ⟨0x600000#64, hcheckPage 0x600000#64 (by decide) (by decide) (by decide)
      fun x hx => ⟨hdisjOf 0x600000#64 outPtr (by decide) (by decide) ho h0.1 x hx,
                   hdisjOf 0x600000#64 inPtr (by decide) (by decide) hi h0.2 x hx⟩⟩
  · by_cases h1 : (outPtr.toNat + 16 ≤ 0x601000 ∨ 0x602000 ≤ outPtr.toNat) ∧
                  (inPtr.toNat + 16 ≤ 0x601000 ∨ 0x602000 ≤ inPtr.toNat)
    · exact ⟨0x601000#64, hcheckPage 0x601000#64 (by decide) (by decide) (by decide)
        fun x hx => ⟨hdisjOf 0x601000#64 outPtr (by decide) (by decide) ho h1.1 x hx,
                     hdisjOf 0x601000#64 inPtr (by decide) (by decide) hi h1.2 x hx⟩⟩
    · by_cases h2 : (outPtr.toNat + 16 ≤ 0x602000 ∨ 0x603000 ≤ outPtr.toNat) ∧
                    (inPtr.toNat + 16 ≤ 0x602000 ∨ 0x603000 ≤ inPtr.toNat)
      · exact ⟨0x602000#64, hcheckPage 0x602000#64 (by decide) (by decide) (by decide)
          fun x hx => ⟨hdisjOf 0x602000#64 outPtr (by decide) (by decide) ho h2.1 x hx,
                       hdisjOf 0x602000#64 inPtr (by decide) (by decide) hi h2.2 x hx⟩⟩
      · by_cases h3 : (outPtr.toNat + 16 ≤ 0x603000 ∨ 0x604000 ≤ outPtr.toNat) ∧
                      (inPtr.toNat + 16 ≤ 0x603000 ∨ 0x604000 ≤ inPtr.toNat)
        · exact ⟨0x603000#64, hcheckPage 0x603000#64 (by decide) (by decide) (by decide)
            fun x hx => ⟨hdisjOf 0x603000#64 outPtr (by decide) (by decide) ho h3.1 x hx,
                         hdisjOf 0x603000#64 inPtr (by decide) (by decide) hi h3.2 x hx⟩⟩
        · have h4 : (outPtr.toNat + 16 ≤ 0x604000 ∨ 0x605000 ≤ outPtr.toNat) ∧
                    (inPtr.toNat + 16 ≤ 0x604000 ∨ 0x605000 ≤ inPtr.toNat) := by omega
          exact ⟨0x604000#64, hcheckPage 0x604000#64 (by decide) (by decide) (by decide)
            fun x hx => ⟨hdisjOf 0x604000#64 outPtr (by decide) (by decide) ho h4.1 x hx,
                         hdisjOf 0x604000#64 inPtr (by decide) (by decide) hi h4.2 x hx⟩⟩

private theorem allocQrEnc_total {syms} :
    allocQrEnc.TotalOnSecrets (.armFeatDit .callerEnabled) EnvModel.linuxAlloc
      (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
      0x20124c#64 allocQrEntryInv := by
  have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  refine totalOnSecrets_of_patchRw_entryInv
    (hpub_vm := fun _ _ h => h)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
    (hinv_patch := fun s regs' vregs' patches hinv => by
      obtain ⟨hwf, has, hdata, hphys, b, hvb⟩ := hinv
      have hperm : ∀ a, (patchRwBytesOnlyList s.mem patches).perm a = s.mem.perm a :=
        patchRwBytesOnlyList_perm s.mem patches
      refine ⟨⟨fun a hmap => hwf.1 a (by rwa [hperm] at hmap), hwf.2.1, hwf.2.2⟩,
        has, hdata, hphys, b, (validMmapAddr_congr_perm hperm).mpr hvb⟩)
    (mkLayout := fun _ => (0x500000#64, ⟨0x400000#64, 0x401000#64⟩))
    (hlayout_ok := fun _ => by
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
      · intro i hi; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · intro i hi; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · intro x hx1 hx2; bv_omega)
    (baseMem := fun _ loc _ => mkElfRwMem [(loc.outPtr, 16), (loc.inPtr, 16)])
    (baseOs := fun _ _ _ => { physMemAvail := 16384 })
    (baseTpidr := fun _ _ _ => 0#64)
    (mkRegs := fun cenv loc _ _ =>
      ((RegFile.empty.write 30#5 cenv.lr).write 0#5 loc.outPtr).write 1#5 loc.inPtr)
    (mkVRegs := fun _ _ _ _ => VRegFile.empty)
    (mkPatches := fun loc _ s => [(loc.outPtr, s.out0.val), (loc.inPtr, pack4u32 s.a s.b s.c s.d)])
    (hbase_inv := fun _ loc _ _ _ _ _ _ hvl _ =>
      ⟨⟨⟨mkElfRwMem_userVa [(loc.outPtr, 16), (loc.inPtr, 16)]
          (by intro r hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact hvl.1
              · exact hvl.2.1),
         ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
        rfl, rfl, Nat.le_trans (by decide : 4096 ≤ 16384) (Nat.le_refl _),
        mkElfRwMem_exists_free_4k loc.outPtr loc.inPtr hvl.1 hvl.2.1⟩,
       mkElfRwMem_elfCodeLoaded _⟩)
    (hmkRegs_lr := fun _ _ _ _ => rfl)
    (hbase_pre := fun _ loc _ _ _ _ _ s _ hvl _ => by
      let rs := [(loc.outPtr, 16), (loc.inPtr, 16)]
      obtain ⟨h0, hh0, _, _, _, hm0⟩ := mkElfRwMem_sat_zeroBufSep rs rs (fun _ h => h)
        (by intro r hr; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact Nat.le_trans hvl.1 hlim
            · exact Nat.le_trans hvl.2.1 hlim)
        (by intro r hr; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact hvl.2.2.1
            · exact hvl.2.2.2.1)
        (by simp [rs, hvl.2.2.2.2])
      have hsat0 : mkElfRwMem rs ⊨
          (loc.outPtr ↦ₛ List.replicate 16 0#8) ∗
          (loc.inPtr ↦ₛ List.replicate 16 0#8) ∗ Specs.Dsl.emp := ⟨h0, hh0, hm0⟩
      have hpatched := sat_patchRwBytesOnly_2
        (c1 := s.out0.val) (c2 := pack4u32 s.a s.b s.c s.d)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.1 hlim)
        (by rw [List.length_replicate]; exact Nat.le_trans hvl.2.1 hlim)
        (by rw [List.length_replicate, s.out0.property])
        (by rw [List.length_replicate, pack4u32_len])
        hsat0
      refine ⟨Specs.Dsl.emp, ?_⟩
      dsimp only [allocQrEnc]
      rw [dsl_sep_pure_left ⟨rfl, rfl⟩, dsl_sep_assoc]
      exact hpatched)
    (hfiber := fun cenv loc _ s₁ R₁ s0₁ s₂ hvl _ hsat₁ => by
      dsimp only [allocQrEnc] at hsat₁ ⊢
      rw [dsl_sep_assoc] at hsat₁
      have ⟨_, hbufs₁⟩ := dsl_sat_pure_elim hsat₁
      rw [dsl_sep_assoc] at hbufs₁
      have hpatched := sat_patchRwBytesOnly_2
        (c1 := s₂.out0.val) (c2 := pack4u32 s₂.a s₂.b s₂.c s₂.d)
        (by rw [s₁.out0.property]; exact Nat.le_trans hvl.1 hlim)
        (by rw [pack4u32_len]; exact Nat.le_trans hvl.2.1 hlim)
        (by rw [s₁.out0.property, s₂.out0.property])
        (by rw [pack4u32_len, pack4u32_len])
        hbufs₁
      refine ⟨R₁, ?_⟩
      rw [dsl_sep_pure_left ⟨rfl, rfl⟩, dsl_sep_assoc]
      exact hpatched)
    (hsecNe := fun _ => ⟨⟨⟨List.replicate 16 0#8, List.length_replicate⟩,
      0#32, 0#32, 0#32, 0#32⟩⟩)

private theorem alloc_of_reachesEff_ctUnbounded
    {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr h_rest : GroundHeap}
    {pc nextPc : BitVec 64} {vm : AllocVmPub} {ct : List Effect}
    {P_pre : State → AtomSep.SepProp}
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → AtomSep.SepProp}
    {ctDelta : List Effect}
    [∀ pc' rb', SepNoStop (R_post pc' rb')]
    {P : State → GroundHeap → Prop}
    (hcode : CodeBytesLoaded arm64TextBase arm64TextBytes s0.mem)
    (hic0 : ∀ a, addrRangeDom arm64TextBase arm64TextBytes.length a = true → s0.icache a = .synced)
    (hpre_split : ∀ s h_own, P s h_own →
      ∃ h_use, h_use.Disjoint h_rest ∧ h_own = h_use.union h_rest ∧
        GroundHoldsExactBupd h_use (P_pre s))
    (hreaches : ∀ s h_own, P s h_own →
      ReachesEff (fun _ _ => False) pc
        (codeAt arm64TextBase arm64TextBytes ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre s ∗
          (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .discarded true))
        (fun pc' => ∃ₛ rb', ⌜pc' = nextPc ∧ P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb' ∗
          (ctTraceOwn ctDelta ∗ ditOwn .discarded true)))
    (hnoSvc : ∀ e ∈ ctDelta, match e with | .svcObs _ _ => False | .syscall _ => False | _ => True)
    (hnoStxr : ∀ p, Effect.pc p ∈ ctDelta →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) :
    AllocCtExec (.armFeatDit .callerEnabled) oracle s0 h_fr pc vm ct true P
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = nextPc ∧
        vm' = vm ∧
        P_reg pc' (MachineRegs.ofState sf) ∧
        dit' = true ∧
        ct' = ct ++ ctDelta ∧
        ∃ h_out, h_out.Disjoint h_rest ∧ h_post = h_out.union h_rest ∧
          GroundHoldsAt sf h_out (R_post pc' (MachineRegs.ofState sf))) := by
  have hraw := AllocCtExec.of_reachesEff (.armFeatDit .callerEnabled) horacle []
    (s0 := s0) (h_fr := h_fr) (h_rest := h_rest) (pc := pc) (vm := vm) (ct := ct) (dit := true)
    (frozenDom := addrRangeDom arm64TextBase arm64TextBytes.length)
    (ctx := codeAt arm64TextBase arm64TextBytes)
    (P_pre := P_pre) (P_reg := fun pc' rb' => pc' = nextPc ∧ P_reg pc' rb')
    (R_post := R_post) (ctDelta := fun _ _ => ctDelta)
    (dqDit := .discarded) (ditPost := fun _ _ => true) (P := P)
    (codeBytesLoaded_frozen hcode)
    (fun a ha _ => hic0 a ha)
    (fun s hkf => codeBytesLoaded_to_codeAt arm64TextBytes_len_le
      (codeBytesLoaded_of_atomKeepsFrozen hkf hcode))
    hpre_split
    (fun s h_own hP => by
      have hbupd' :
          (codeAt arm64TextBase arm64TextBytes ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre s ∗
            (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
              ditOwn .full true ∗ memCreditsUnbounded)) ⊢
          |==> (codeAt arm64TextBase arm64TextBytes ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre s ∗
            (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn .discarded true)) := by
        have hu := enter_ctUnboundedCtx_dit true .discarded (Or.inr rfl)
        have hf := sepConj_mono (Entails.refl (codeAt arm64TextBase arm64TextBytes ∗
          regsOwn (MachineRegs.ofState s) ∗ P_pre s)) hu
        have hstep1 :
            (codeAt arm64TextBase arm64TextBytes ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre s ∗
              (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
                ditOwn .full true ∗ memCreditsUnbounded)) ⊢
            ((codeAt arm64TextBase arm64TextBytes ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre s) ∗
              (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
                ditOwn .full true ∗ memCreditsUnbounded)) := by sep_perm
        refine Entails.trans hstep1 (Entails.trans hf (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)))
        sep_perm
      exact ReachesEff.bupd_left hbupd' (hreaches s h_own hP))
    (fun _ _ _ => hnoSvc)
    (fun _ _ _ => hnoStxr)
    (fun _ h => by cases h)
  exact AllocCtExec.conseq (fun _ _ _ _ h => h) hraw
    (fun _ _ _ _ _ _ _ _ ⟨hvm, ⟨hpc, hreg⟩, hdit, hct, hex⟩ => ⟨hpc, hvm, hreg, hdit, hct, hex⟩)

private theorem gh_empty_disjoint_left (h : GroundHeap) : GroundHeap.empty.Disjoint h :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   fun _ _ _ _ hc => by rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩

private theorem gh_empty_union_left (h : GroundHeap) : GroundHeap.empty.union h = h := by
  cases h; rfl

private theorem gh_union_assoc_local (a b c : GroundHeap) :
    (a.union b).union c = a.union (b.union c) := by
  cases a with | mk pa aa fa =>
  cases b with | mk pb ab fb =>
  cases c with | mk pc ac fc =>
  simp only [GroundHeap.union]
  congr 1
  · funext x; cases pa x <;> rfl
  · funext γ; cases aa γ <;> rfl
  · funext γ k; cases fa γ k <;> rfl

private theorem gh_union_comm_local {a b : GroundHeap} (hd : a.Disjoint b) :
    a.union b = b.union a := by
  cases a with | mk pa aa fa =>
  cases b with | mk pb ab fb =>
  simp only [GroundHeap.union]
  congr 1
  · funext x
    rcases hd.1 x with ha | hb | ⟨v, ha, hb⟩
    · change pa x = none at ha; rw [ha]; cases pb x <;> rfl
    · change pb x = none at hb; rw [hb]; cases pa x <;> rfl
    · change pa x = some (.ro v) at ha; change pb x = some (.ro v) at hb; rw [ha, hb]
  · funext γ
    rcases hd.2.1 γ with ha | hb
    · change aa γ = none at ha; rw [ha]; cases ab γ <;> rfl
    · change ab γ = none at hb; rw [hb]; cases aa γ <;> rfl
  · funext γ k
    rcases hd.2.2.1 γ k with ha | hb
    · change fa γ k = none at ha; rw [ha]; cases fb γ k <;> rfl
    · change fb γ k = none at hb; rw [hb]; cases fa γ k <;> rfl

private theorem gh_disjoint_union_left_local {a b c : GroundHeap}
    (hac : a.Disjoint c) (hbc : b.Disjoint c) : (a.union b).Disjoint c := by
  refine ⟨fun x => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
  · dsimp only [GroundHeap.union]
    cases ha : a.phys x with
    | none => exact hbc.1 x
    | some va =>
      rcases hac.1 x with h1 | h2 | ⟨v, h1, h2⟩
      · rw [ha] at h1; cases h1
      · exact Or.inr (Or.inl h2)
      · rw [ha] at h1; injection h1 with hv; subst hv; exact Or.inr (Or.inr ⟨v, rfl, h2⟩)
  · dsimp only [GroundHeap.union]
    cases ha : a.auth γ with
    | none => exact hbc.2.1 γ
    | some _ =>
      rcases hac.2.1 γ with h1 | h2
      · rw [ha] at h1; cases h1
      · exact Or.inr h2
  · dsimp only [GroundHeap.union]
    cases ha : a.frag γ k with
    | none => exact hbc.2.2.1 γ k
    | some _ =>
      rcases hac.2.2.1 γ k with h1 | h2
      · rw [ha] at h1; cases h1
      · exact Or.inr h2
  · dsimp only [GroundHeap.union] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases ha : a.auth γ with
      | none => rw [ha] at h1; exact hbc.2.2.2 γ m k v (Or.inl ⟨h1, h2⟩)
      | some val =>
        rw [ha] at h1; dsimp only at h1; injection h1 with hm; subst hm
        exact hac.2.2.2 γ val k v (Or.inl ⟨ha, h2⟩)
    · cases hf : a.frag γ k with
      | none => rw [hf] at h2; exact hbc.2.2.2 γ m k v (Or.inr ⟨h1, h2⟩)
      | some val =>
        rw [hf] at h2; dsimp only at h2; injection h2 with hv; subst hv
        exact hac.2.2.2 γ m k val (Or.inr ⟨h1, hf⟩)

private theorem gh_sub_union_right_local {a b : GroundHeap} (hd : a.Disjoint b) :
    b.Sub (a.union b) := by
  rw [gh_union_comm_local hd]
  exact gh_sub_union_left b a

private theorem bit63_false_of_lt_userVa {base : BitVec 64} (h : base.toNat + 4096 ≤ USER_VA_LIMIT) :
    base.getLsbD 63 = false := by
  have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hlt : base.toNat < 2 ^ 63 := by omega
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

private theorem replicate_4096_split :
    List.replicate 4096 (0#8 : BitVec 8) =
      List.replicate 16 (0#8 : BitVec 8) ++ List.replicate 4080 (0#8 : BitVec 8) := by
  have hrep : ∀ m n : Nat, List.replicate (m + n) (0#8 : BitVec 8) =
      List.replicate m 0#8 ++ List.replicate n 0#8 := by
    intro m; induction m with
    | zero => intro _; simp
    | succ k ih => intro n; rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
  exact hrep 16 4080

private theorem rwGroundHeap_munmap_cover_4k (base : BitVec 64) :
    ∀ a, (a - base).toNat < AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat →
      (rwGroundHeap base (List.replicate 4096 0#8)).phys a ≠ none ∧
      ∀ b, (rwGroundHeap base (List.replicate 4096 0#8)).phys a ≠ some (.ro b) := by
  have hpa : AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  rw [hpa]
  intro a ha
  have hlt : (a - base).toNat < (List.replicate 4096 (0#8 : BitVec 8)).length := by
    rw [List.length_replicate]; exact ha
  simp only [rwGroundHeap, hlt, ↓reduceDIte]
  exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩

private theorem afterMmapAnon_4k_notFrozen {vm : AllocVmPub} {base : BitVec 64}
    (hvalid : ValidMmapAddr vm.toMem base 4096)
    (has : vm.rlimitAsExceeded 4096 = false)
    (hdata : vm.rlimitDataExceeded 4096 = false)
    (hphys : 4096 ≤ vm.physMemAvail) :
    (vm.afterMmapAnon base 4096 MMAP_PROT_RW).toMem.allPerm (fun p => !p.frozen)
      base (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat) = true := by
  have hpa : AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  rw [hpa]
  have hexec : AsmCore.execMmapAt vm.toMem vm.toOs base 4096 MMAP_PROT_RW =
      .retVal (vm.toMem.mapZero base 4096)
        (((vm.toOs.setPhysMemAvail (vm.physMemAvail - 4096)).setVmAccounting
          (vm.totalVm + 4096) (vm.dataVm + 4096)).clearStackRange base 4096) base := by
    unfold AsmCore.execMmapAt
    have has' : vm.toOs.rlimitAsExceeded 4096 = false := has
    have hdata' : vm.toOs.rlimitDataExceeded 4096 = false := hdata
    have hphys' : 4096 ≤ vm.toOs.physMemAvail := hphys
    simp only [show (MMAP_PROT_RW == AsmCore.MMAP_PROT_NONE) = false by decide,
      show (MMAP_PROT_RW == AsmCore.MMAP_PROT_READ) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_zero, show (0 : Nat) < 4096 by decide,
      decide_true, Bool.true_and, has', hdata', Bool.or_self, hphys', Bool.not_true]
    rfl
  have hvm_eq : vm.afterMmapAnon base 4096 MMAP_PROT_RW =
      AllocVmPub.ofMemOs (vm.toMem.mapZero base 4096)
        (((vm.toOs.setPhysMemAvail (vm.physMemAvail - 4096)).setVmAccounting
          (vm.totalVm + 4096) (vm.dataVm + 4096)).clearStackRange base 4096) := by
    dsimp only [AllocVmPub.afterMmapAnon]; rw [hexec]; rfl
  have haux : ∀ (addr : BitVec 64) (n : Nat),
      (addr - base).toNat + n ≤ 4096 →
      (vm.afterMmapAnon base 4096 MMAP_PROT_RW).toMem.allPerm (fun p => !p.frozen) addr n = true := by
    intro addr n; induction n generalizing addr with
    | zero => intro _; rfl
    | succ k ih =>
      intro hle
      simp only [Mem.allPerm, Bool.and_eq_true]
      have hlt : (addr - base).toNat < 4096 := by omega
      have hcm := hvalid.2.2.2.2.2
      have hunmap : (vm.toMem.perm addr).mapped = false := by
        have hperm_none : ∀ (p0 : BitVec 64) (m : Nat),
            vm.toMem.allPerm (fun p => !p.mapped) p0 m = true →
            ∀ j, j < m → (vm.toMem.perm (p0 + BitVec.ofNat 64 j)).mapped = false := by
          intro p0 m; induction m generalizing p0 with
          | zero => intro _ _ hj; omega
          | succ m' ihm =>
            intro hall j hj
            simp only [Mem.allPerm, Bool.and_eq_true, Bool.not_eq_true'] at hall
            cases j with
            | zero => simpa using hall.1
            | succ j' =>
              have hshift : p0 + BitVec.ofNat 64 (j' + 1) = (p0 + 1#64) + BitVec.ofNat 64 j' := by
                rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 j') 1#64]
              rw [hshift]
              exact ihm (p0 + 1#64) hall.2 j' (by omega)
        have hstep := hperm_none base 4096 hcm (addr - base).toNat hlt
        have haEq : base + BitVec.ofNat 64 (addr - base).toNat = addr := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rwa [haEq] at hstep
      have hperm_rw : (vm.afterMmapAnon base 4096 MMAP_PROT_RW).toMem.perm addr = some Perm.rw := by
        rw [AllocVmPub.toMem_perm, hvm_eq]
        change (vm.toMem.mapZero base 4096).perm addr = some Perm.rw
        have hcell : (vm.toMem.mapZero base 4096).cells addr =
            some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
          simp only [Mem.mapZero, hlt, hunmap, Bool.not_false, Bool.and_self, decide_true, ↓reduceIte]
        simp only [Mem.perm, hcell]
      have hnext : ((addr + 1#64) - base).toNat = (addr - base).toNat + 1 := by
        have heq : (addr + 1#64) - base = (addr - base) + 1#64 := by bv_omega
        rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨by rw [hperm_rw]; rfl, ih (addr + 1#64) (by omega)⟩
  exact haux base 4096 (by simp)

/-- Public CT trace of Block 1 (`0x20124c..0x20126c`, 9 pure `mmap` argument setup insns). -/
private def allocQrBlock1Trace : List Effect :=
  [.pc 0x20124c#64, .pc 0x201250#64, .pc 0x201254#64, .pc 0x201258#64,
   .pc 0x20125c#64, .pc 0x201260#64, .pc 0x201264#64, .pc 0x201268#64, .pc 0x20126c#64]

/-- Public CT trace of Block 3 (`0x201274..0x2012d4`, 25 insns: `tbnz` + loads + scratch stores +
    ChaCha20 QR + `stp` out + `stp xzr, xzr, [x0]` zeroization). -/
private def allocQrBlock3Trace (outPtr inPtr base : BitVec 64) : List Effect :=
  [.pc 0x201274#64, .branch false,
   .pc 0x201278#64, .memRead inPtr 4,
   .pc 0x20127c#64,
   .pc 0x201280#64, .memWrite base 4,
   .pc 0x201284#64, .memRead (inPtr + 4#64) 4,
   .pc 0x201288#64, .memWrite (base + 4#64) 4,
   .pc 0x20128c#64,
   .pc 0x201290#64, .memRead (inPtr + 8#64) 4,
   .pc 0x201294#64, .memWrite (base + 8#64) 4,
   .pc 0x201298#64, .memRead (inPtr + 12#64) 4,
   .pc 0x20129c#64, .pc 0x2012a0#64, .pc 0x2012a4#64, .pc 0x2012a8#64,
   .pc 0x2012ac#64, .pc 0x2012b0#64, .pc 0x2012b4#64, .pc 0x2012b8#64,
   .pc 0x2012bc#64, .pc 0x2012c0#64,
   .pc 0x2012c4#64, .memWrite (outPtr + 8#64) 4, .memWrite (outPtr + 12#64) 4,
   .pc 0x2012c8#64,
   .pc 0x2012cc#64, .memWrite outPtr 4, .memWrite (outPtr + 4#64) 4,
   .pc 0x2012d0#64,
   .pc 0x2012d4#64, .memWrite base 8, .memWrite (base + 8#64) 8]

/-- Full oracle-coupled public CT trace of `chacha20_qr_alloc_scratch`. -/
private def allocQrFullTrace (oracle : AllocOracle) (vm0 : AllocVmPub) (loc : AllocQrLayout) :
    List Effect :=
  let base := allocMmapBase oracle vm0 allocQrBlock1Trace 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  allocQrBlock1Trace ++
    [.pc 0x201270#64, .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]] ++
    allocQrBlock3Trace loc.outPtr loc.inPtr base ++
    [.pc 0x2012d8#64, .svcObs SYS_MUNMAP [base, 4096#64, 0#64]] ++
    [.pc 0x2012dc#64, .pc 0x2012e0#64]

private theorem word32OfBytesLE_singleton4 (a : BitVec 32) :
    word32OfBytesLE (leBytes32 a) 0 = a := by
  have h := word32OfBytesLE_pair0 a 0#32
  simpa [word32OfBytesLE, leBytes32] using h

private theorem leBytes64_zero_concat :
    leBytes64 0#64 ++ leBytes64 0#64 = List.replicate 16 (0#8 : BitVec 8) := by decide

/-- Block 3 (`0x201274..0x2012d4`, 25 insns) verified as a single `ReachesEffAt` derivation. -/
private theorem allocQr_block3_reachesEffAt
    (rb : MachineRegs) (outPtr inPtr base : BitVec 64)
    (out0 : List (BitVec 8)) (hout0 : out0.length = 16)
    (a b c d : BitVec 32)
    (hx0 : rb.x0 = base) (hx9 : rb.x9 = outPtr) (hx10 : rb.x10 = inPtr)
    (hbit63 : base.getLsbD 63 = false) :
    let qr := chacha20QuarterRound a b c d
    ∃ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' ∧
      rb'.x0 = base ∧ rb'.x1 = 4096#64 ∧ rb'.x8 = SYS_MUNMAP ∧
      rb'.x18 = rb.x18 ∧ rb'.x30 = rb.x30 ∧
      ReachesEffAt (fun _ _ => False) 0x201274#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
          ditOwn .discarded true ∗ regsOwn rb ∗
          ptsTo base .full (List.replicate 16 0#8) ∗
          ptsTo outPtr .full out0 ∗
          ptsTo inPtr .full (pack4u32 a b c d))
        0x2012d8#64
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn (allocQrBlock3Trace outPtr inPtr base) ∗
          ditOwn .discarded true ∗ regsOwn rb' ∗
          ptsTo base .full (List.replicate 16 0#8) ∗
          ptsTo outPtr .full (pack4u32 qr.1 qr.2.1 qr.2.2.1 qr.2.2.2) ∗
          ptsTo inPtr .full (pack4u32 a b c d)) := by
  intro qr
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  let a1 : BitVec 32 := a + b
  let d1 : BitVec 32 := rotl32 (d ^^^ a1) 16
  let c1 : BitVec 32 := c + d1
  let b1 : BitVec 32 := rotl32 (b ^^^ c1) 12
  let a2 : BitVec 32 := a1 + b1
  let d2 : BitVec 32 := rotl32 (d1 ^^^ a2) 8
  let c2 : BitVec 32 := c1 + d2
  let b2 : BitVec 32 := rotl32 (b1 ^^^ c2) 7
  -- Register states along the 25-instruction straight-line trace:
  let r1  : MachineRegs := { rb  with x8  := a.zeroExtend 64 }
  let r2  : MachineRegs := { r1  with x1  := 4096#64 }
  let r3  : MachineRegs := { r2  with x11 := b.zeroExtend 64 }
  let r4  : MachineRegs := { r3  with x8  := a1.zeroExtend 64 }
  let r5  : MachineRegs := { r4  with x12 := c.zeroExtend 64 }
  let r6  : MachineRegs := { r5  with x10 := d.zeroExtend 64 }
  let r7  : MachineRegs := { r6  with x10 := (d ^^^ a1).zeroExtend 64 }
  let r8  : MachineRegs := { r7  with x10 := d1.zeroExtend 64 }
  let r9  : MachineRegs := { r8  with x12 := c1.zeroExtend 64 }
  let r10 : MachineRegs := { r9  with x11 := (b ^^^ c1).zeroExtend 64 }
  let r11 : MachineRegs := { r10 with x11 := b1.zeroExtend 64 }
  let r12 : MachineRegs := { r11 with x8  := a2.zeroExtend 64 }
  let r13 : MachineRegs := { r12 with x10 := (d1 ^^^ a2).zeroExtend 64 }
  let r14 : MachineRegs := { r13 with x10 := d2.zeroExtend 64 }
  let r15 : MachineRegs := { r14 with x12 := c2.zeroExtend 64 }
  let r16 : MachineRegs := { r15 with x11 := (b1 ^^^ c2).zeroExtend 64 }
  let r17 : MachineRegs := { r16 with x10 := b2.zeroExtend 64 }
  let r18 : MachineRegs := { r17 with x8  := SYS_MUNMAP }
  -- Helper: single pure ALU step at offset `off`.
  let mkPure := fun (off : Nat) (w : BitVec 32) (inst : Instr) (nextPc : BitVec 64)
      (ra rb' : MachineRegs) (ct : List Effect)
      (ho : off + 4 ≤ arm64TextLen) (ha : off % 4 = 0)
      (hw : (arm64TextBytes.drop off).take 4 = leBytes32 w)
      (hdec : Arm64.decode w = some inst)
      (hev : evalPureInstr? (arm64TextBase + BitVec.ofNat 64 off) inst ra = some (nextPc, rb'))
      (hct : isCtPureNoEff inst = true) (hbr : isPureAluBranch inst = true)
      (hcpu : instrSupportedBy .baseline inst = true) =>
    step_pure_ct_unbounded_ctx (onExit := fun _ _ => False) (off := off) (w := w)
      (nextPc := nextPc) (rb := ra) (rb' := rb') (dq := .discarded) (ct0 := ct)
      arm64TextBytes_len_le (by rw [hlenEq]; exact ho) rfl (align4_textOff off ha) hw hdec hev
      hct (execInstPure_dit_of_isPureAluBranch hbr) hcpu
  -- Split `ptsTo` buffers:
  -- 1. `base[0..16)` = `base[0..4) ∗ base[4..8) ∗ base[8..12) ∗ base[12..16)` (and also `base[0..16)` for final `stp`).
  have hbase_split : ptsTo base .full (List.replicate 16 (0#8 : BitVec 8)) =
      (ptsTo base .full (List.replicate 4 0#8) ∗
       ptsTo (base + 4#64) .full (List.replicate 4 0#8) ∗
       ptsTo (base + 8#64) .full (List.replicate 4 0#8) ∗
       ptsTo (base + 12#64) .full (List.replicate 4 0#8)) := by
    have h1 : List.replicate 16 (0#8 : BitVec 8) =
        List.replicate 4 0#8 ++ (List.replicate 4 0#8 ++ (List.replicate 4 0#8 ++ List.replicate 4 0#8)) := rfl
    rw [h1, ptsTo_append (by decide), ptsTo_append (by decide), ptsTo_append (by decide)]
    simp only [List.length_replicate, show (base + 4#64) + 4#64 = base + 8#64 by bv_omega,
      show (base + 8#64) + 4#64 = base + 12#64 by bv_omega]
  have hbase_join : ptsTo base .full (leBytes32 a ++ leBytes32 b ++ leBytes32 c ++ List.replicate 4 0#8) =
      (ptsTo base .full (leBytes32 a) ∗
       ptsTo (base + 4#64) .full (leBytes32 b) ∗
       ptsTo (base + 8#64) .full (leBytes32 c) ∗
       ptsTo (base + 12#64) .full (List.replicate 4 0#8)) := by
    have h4 : ∀ x : BitVec 32, (leBytes32 x).length = 4 := fun _ => rfl
    have h1 : leBytes32 a ++ leBytes32 b ++ leBytes32 c ++ List.replicate 4 0#8 =
        leBytes32 a ++ (leBytes32 b ++ (leBytes32 c ++ List.replicate 4 0#8)) := by
      simp only [List.append_assoc]
    rw [h1, ptsTo_append (by simp [h4]), ptsTo_append (by simp [h4]), ptsTo_append (by simp [h4])]
    simp only [h4, show (base + 4#64) + 4#64 = base + 8#64 by bv_omega,
      show (base + 8#64) + 4#64 = base + 12#64 by bv_omega]
  -- 2. `inPtr[0..16)` = 4 × 4 bytes.
  have hin_split : ptsTo inPtr .full (pack4u32 a b c d) =
      (ptsTo inPtr .full (leBytes32 a) ∗
       ptsTo (inPtr + 4#64) .full (leBytes32 b) ∗
       ptsTo (inPtr + 8#64) .full (leBytes32 c) ∗
       ptsTo (inPtr + 12#64) .full (leBytes32 d)) := by
    have h4 : ∀ x : BitVec 32, (leBytes32 x).length = 4 := fun _ => rfl
    have h1 : pack4u32 a b c d = leBytes32 a ++ (leBytes32 b ++ (leBytes32 c ++ leBytes32 d)) := by
      simp only [pack4u32, List.append_assoc]
    rw [h1, ptsTo_append (by simp [h4]), ptsTo_append (by simp [h4]), ptsTo_append (by simp [h4])]
    simp only [h4, show (inPtr + 4#64) + 4#64 = inPtr + 8#64 by bv_omega,
      show (inPtr + 8#64) + 4#64 = inPtr + 12#64 by bv_omega]
  -- 3. `outPtr[0..16)` = `out0.take 8` + `out0.drop 8`, and `pack4u32 a2 b2 c2 d2` = `lo8 ++ hi8`.
  have hout_split : ptsTo outPtr .full out0 =
      (ptsTo outPtr .full (out0.take 8) ∗ ptsTo (outPtr + 8#64) .full (out0.drop 8)) := by
    have h1 : out0 = out0.take 8 ++ out0.drop 8 := (List.take_append_drop 8 out0).symm
    have hl : (out0.take 8).length = 8 := List.length_take_of_le (by omega)
    have h2 := ptsTo_append (addr := outPtr) (dq := .full) (bs1 := out0.take 8) (bs2 := out0.drop 8)
      (by rw [hl, List.length_drop, hout0]; decide)
    rw [← h1, hl] at h2
    exact h2
  have hout_post : ptsTo outPtr .full (pack4u32 a2 b2 c2 d2) =
      (ptsTo outPtr .full (leBytes32 a2 ++ leBytes32 b2) ∗
       ptsTo (outPtr + 8#64) .full (leBytes32 c2 ++ leBytes32 d2)) := by
    have h1 : pack4u32 a2 b2 c2 d2 = (leBytes32 a2 ++ leBytes32 b2) ++ (leBytes32 c2 ++ leBytes32 d2) := by
      simp only [pack4u32, List.append_assoc]
    have h8 : (leBytes32 a2 ++ leBytes32 b2).length = 8 := by simp [leBytes32]
    rw [h1, ptsTo_append (by simp [leBytes32]), h8]
  -- Step 1 (`0x154`): `tbnz x0, #63, +0x6c` (not taken since `base.getLsbD 63 = false`).
  have hs01 := step_condBr_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x154) (w := 0xb7f80360#32) (nextPc := 0x201278#64)
    (rb := rb) (rb' := rb) (taken := false) (dq := .discarded) (ct0 := [])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x154 (by decide))
    arm64Text_alloc_154 dec_alloc_tbnz
    (by eff_eval_gpr
        change some (if (if true = true then rb.x0.getLsbD 63 else !rb.x0.getLsbD 63) = true
          then arm64TextBase + 340#64 + 108#64 else arm64TextBase + 340#64 + 4#64, rb) =
          some (0x201278#64, rb)
        rw [hx0, hbit63]; rfl)
    (by change some (rb.x0.getLsbD 63) = some false; rw [hx0, hbit63])
  -- Step 2 (`0x158`): `ldr w8, [x10]`
  have hs02 := step_mem_read_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x158) (w := 0xb9400148#32) (nextPc := 0x20127c#64)
    (ea := inPtr) (rb := rb) (rb' := r1) (dq := .full) (dqDit := .discarded) (width := 4)
    (bs := leBytes32 a) (ct0 := [.pc 0x201274#64, .branch false]) (effs := [.memRead inPtr 4])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x158 (by decide))
    arm64Text_alloc_158 dec_alloc_ldr_w8 rfl
    (by eff_eval_gpr; rw [hx10, BitVec.add_zero]) rfl
    (by eff_eval_gpr; simp only [word32OfBytesLE_singleton4, trunc32_zext64]; rfl)
    (by eff_eval_gpr; rw [hx10, BitVec.add_zero])
  -- Step 3 (`0x15c`): `mov w1, #0x1000`
  have hs03 := mkPure 0x15c _ _ 0x201280#64 r1 r2
    [.pc 0x201274#64, .branch false, .pc 0x201278#64, .memRead inPtr 4]
    (by decide) (by decide) arm64Text_alloc_15c dec_alloc_mov_w1_4k (by eff_eval_gpr; rfl) rfl rfl rfl
  -- Step 4 (`0x160`): `str w8, [x0]`
  have hs04 := step_mem_write_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x160) (w := 0xb9000008#32) (nextPc := 0x201284#64)
    (ea := base) (rb := r2) (rb' := r2) (oldBs := List.replicate 4 0#8) (newBs := leBytes32 a)
    (dqDit := .discarded)
    (ct0 := [.pc 0x201274#64, .branch false, .pc 0x201278#64, .memRead inPtr 4, .pc 0x20127c#64])
    (effs := [.memWrite base 4])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x160 (by decide))
    arm64Text_alloc_160 dec_alloc_str_w8 rfl
    (by eff_eval_gpr; dsimp only [r2, r1]; rw [hx0, BitVec.add_zero, trunc32_zext64]; rfl)
    rfl
    (by eff_eval_gpr; dsimp only [r2, r1]; rw [hx0, BitVec.add_zero])
  -- Step 5 (`0x164`): `ldr w11, [x10, #4]`
  have hs05 := step_mem_read_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x164) (w := 0xb940054b#32) (nextPc := 0x201288#64)
    (ea := inPtr + 4#64) (rb := r2) (rb' := r3) (dq := .full) (dqDit := .discarded) (width := 4)
    (bs := leBytes32 b)
    (ct0 := [.pc 0x201274#64, .branch false, .pc 0x201278#64, .memRead inPtr 4, .pc 0x20127c#64,
             .pc 0x201280#64, .memWrite base 4])
    (effs := [.memRead (inPtr + 4#64) 4])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x164 (by decide))
    arm64Text_alloc_164 dec_alloc_ldr_w11 rfl
    (by eff_eval_gpr; dsimp only [r2, r1]; rw [hx10]) rfl
    (by eff_eval_gpr; simp only [word32OfBytesLE_singleton4, trunc32_zext64]; rfl)
    (by eff_eval_gpr; dsimp only [r2, r1]; rw [hx10])
  -- Step 6 (`0x168`): `str w11, [x0, #4]`
  have hs06 := step_mem_write_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x168) (w := 0xb900040b#32) (nextPc := 0x20128c#64)
    (ea := base + 4#64) (rb := r3) (rb' := r3) (oldBs := List.replicate 4 0#8) (newBs := leBytes32 b)
    (dqDit := .discarded)
    (ct0 := [.pc 0x201274#64, .branch false, .pc 0x201278#64, .memRead inPtr 4, .pc 0x20127c#64,
             .pc 0x201280#64, .memWrite base 4, .pc 0x201284#64, .memRead (inPtr + 4#64) 4])
    (effs := [.memWrite (base + 4#64) 4])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x168 (by decide))
    arm64Text_alloc_168 dec_alloc_str_w11 rfl
    (by eff_eval_gpr; dsimp only [r3, r2, r1]; rw [hx0, trunc32_zext64]; rfl)
    rfl
    (by eff_eval_gpr; dsimp only [r3, r2, r1]; rw [hx0])
  -- Step 7 (`0x16c`): `add w8, w11, w8`
  have hs07 := mkPure 0x16c _ _ 0x201290#64 r3 r4
    [.pc 0x201274#64, .branch false, .pc 0x201278#64, .memRead inPtr 4, .pc 0x20127c#64,
     .pc 0x201280#64, .memWrite base 4, .pc 0x201284#64, .memRead (inPtr + 4#64) 4,
     .pc 0x201288#64, .memWrite (base + 4#64) 4]
    (by decide) (by decide) arm64Text_alloc_16c dec_alloc_add_w8
    (by eff_eval_gpr; dsimp only [r4, r3, r2, r1]; simp only [trunc32_zext64, a1, BitVec.add_comm]; rfl) rfl rfl rfl
  -- Step 8 (`0x170`): `ldr w12, [x10, #8]`
  have hs08 := step_mem_read_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x170) (w := 0xb940094c#32) (nextPc := 0x201294#64)
    (ea := inPtr + 8#64) (rb := r4) (rb' := r5) (dq := .full) (dqDit := .discarded) (width := 4)
    (bs := leBytes32 c)
    (ct0 := [.pc 0x201274#64, .branch false, .pc 0x201278#64, .memRead inPtr 4, .pc 0x20127c#64,
             .pc 0x201280#64, .memWrite base 4, .pc 0x201284#64, .memRead (inPtr + 4#64) 4,
             .pc 0x201288#64, .memWrite (base + 4#64) 4, .pc 0x20128c#64])
    (effs := [.memRead (inPtr + 8#64) 4])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x170 (by decide))
    arm64Text_alloc_170 dec_alloc_ldr_w12 rfl
    (by eff_eval_gpr; dsimp only [r4, r3, r2, r1]; rw [hx10]) rfl
    (by eff_eval_gpr; simp only [word32OfBytesLE_singleton4, trunc32_zext64]; rfl)
    (by eff_eval_gpr; dsimp only [r4, r3, r2, r1]; rw [hx10])
  -- Step 9 (`0x174`): `str w12, [x0, #8]`
  have hs09 := step_mem_write_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x174) (w := 0xb900080c#32) (nextPc := 0x201298#64)
    (ea := base + 8#64) (rb := r5) (rb' := r5) (oldBs := List.replicate 4 0#8) (newBs := leBytes32 c)
    (dqDit := .discarded)
    (ct0 := [.pc 0x201274#64, .branch false, .pc 0x201278#64, .memRead inPtr 4, .pc 0x20127c#64,
             .pc 0x201280#64, .memWrite base 4, .pc 0x201284#64, .memRead (inPtr + 4#64) 4,
             .pc 0x201288#64, .memWrite (base + 4#64) 4, .pc 0x20128c#64,
             .pc 0x201290#64, .memRead (inPtr + 8#64) 4])
    (effs := [.memWrite (base + 8#64) 4])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x174 (by decide))
    arm64Text_alloc_174 dec_alloc_str_w12 rfl
    (by eff_eval_gpr; dsimp only [r5, r4, r3, r2, r1]; rw [hx0, trunc32_zext64]; rfl)
    rfl
    (by eff_eval_gpr; dsimp only [r5, r4, r3, r2, r1]; rw [hx0])
  -- Step 10 (`0x178`): `ldr w10, [x10, #0xc]`
  have hs10 := step_mem_read_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x178) (w := 0xb9400d4a#32) (nextPc := 0x20129c#64)
    (ea := inPtr + 12#64) (rb := r5) (rb' := r6) (dq := .full) (dqDit := .discarded) (width := 4)
    (bs := leBytes32 d)
    (ct0 := [.pc 0x201274#64, .branch false, .pc 0x201278#64, .memRead inPtr 4, .pc 0x20127c#64,
             .pc 0x201280#64, .memWrite base 4, .pc 0x201284#64, .memRead (inPtr + 4#64) 4,
             .pc 0x201288#64, .memWrite (base + 4#64) 4, .pc 0x20128c#64,
             .pc 0x201290#64, .memRead (inPtr + 8#64) 4, .pc 0x201294#64, .memWrite (base + 8#64) 4])
    (effs := [.memRead (inPtr + 12#64) 4])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x178 (by decide))
    arm64Text_alloc_178 dec_alloc_ldr_w10 rfl
    (by eff_eval_gpr; dsimp only [r5, r4, r3, r2, r1]; rw [hx10]) rfl
    (by eff_eval_gpr; simp only [word32OfBytesLE_singleton4, trunc32_zext64]; rfl)
    (by eff_eval_gpr; dsimp only [r5, r4, r3, r2, r1]; rw [hx10])
  -- Steps 11–20 (`0x17c..0x1a0`): 10 pure ChaCha20 QR ALU instructions.
  let ct10 : List Effect :=
    [.pc 0x201274#64, .branch false, .pc 0x201278#64, .memRead inPtr 4, .pc 0x20127c#64,
     .pc 0x201280#64, .memWrite base 4, .pc 0x201284#64, .memRead (inPtr + 4#64) 4,
     .pc 0x201288#64, .memWrite (base + 4#64) 4, .pc 0x20128c#64,
     .pc 0x201290#64, .memRead (inPtr + 8#64) 4, .pc 0x201294#64, .memWrite (base + 8#64) 4,
     .pc 0x201298#64, .memRead (inPtr + 12#64) 4]
  have hs11 := mkPure 0x17c _ _ 0x2012a0#64 r6 r7 ct10
    (by decide) (by decide) arm64Text_alloc_17c dec_qr_0c
    (by eff_eval_gpr; dsimp only [r7, r6, r5, r4, r3, r2, r1]; simp only [trunc32_zext64, trunc32_xor_zext64]; rfl) rfl rfl rfl
  have hs12 := mkPure 0x180 _ _ 0x2012a4#64 r7 r8 (ct10 ++ [.pc 0x20129c#64])
    (by decide) (by decide) arm64Text_alloc_180 dec_qr_10
    (by eff_eval_gpr; dsimp only [r8, r7]; simp only [trunc32_zext64, extr32_shr_eq_rotl32 _ 16 (by decide), d1]; rfl) rfl rfl rfl
  have hs13 := mkPure 0x184 _ _ 0x2012a8#64 r8 r9 (ct10 ++ [.pc 0x20129c#64, .pc 0x2012a0#64])
    (by decide) (by decide) arm64Text_alloc_184 dec_alloc_add_w12
    (by eff_eval_gpr; dsimp only [r9, r8, r7, r6, r5]; simp only [trunc32_zext64, c1, BitVec.add_comm]; rfl) rfl rfl rfl
  have hs14 := mkPure 0x188 _ _ 0x2012ac#64 r9 r10 (ct10 ++ [.pc 0x20129c#64, .pc 0x2012a0#64, .pc 0x2012a4#64])
    (by decide) (by decide) arm64Text_alloc_188 dec_alloc_eor_w11
    (by eff_eval_gpr; dsimp only [r10, r9, r8, r7, r6, r5, r4, r3]; simp only [trunc32_zext64, trunc32_xor_zext64, BitVec.xor_comm]; rfl) rfl rfl rfl
  have hs15 := mkPure 0x18c _ _ 0x2012b0#64 r10 r11
    (ct10 ++ [.pc 0x20129c#64, .pc 0x2012a0#64, .pc 0x2012a4#64, .pc 0x2012a8#64])
    (by decide) (by decide) arm64Text_alloc_18c dec_alloc_ror_w11_20
    (by eff_eval_gpr; dsimp only [r11, r10]; simp only [trunc32_zext64, extr32_shr_eq_rotl32 _ 20 (by decide), b1]; rfl) rfl rfl rfl
  have hs16 := mkPure 0x190 _ _ 0x2012b4#64 r11 r12
    (ct10 ++ [.pc 0x20129c#64, .pc 0x2012a0#64, .pc 0x2012a4#64, .pc 0x2012a8#64, .pc 0x2012ac#64])
    (by decide) (by decide) arm64Text_alloc_190 dec_alloc_add_w8
    (by eff_eval_gpr; dsimp only [r12, r11, r10, r9, r8, r7, r6, r5, r4]; simp only [trunc32_zext64, a2, BitVec.add_comm]; rfl) rfl rfl rfl
  have hs17 := mkPure 0x194 _ _ 0x2012b8#64 r12 r13
    (ct10 ++ [.pc 0x20129c#64, .pc 0x2012a0#64, .pc 0x2012a4#64, .pc 0x2012a8#64, .pc 0x2012ac#64, .pc 0x2012b0#64])
    (by decide) (by decide) arm64Text_alloc_194 dec_qr_24
    (by eff_eval_gpr; dsimp only [r13, r12, r11, r10, r9, r8]; simp only [trunc32_zext64, trunc32_xor_zext64, BitVec.xor_comm]; rfl) rfl rfl rfl
  have hs18 := mkPure 0x198 _ _ 0x2012bc#64 r13 r14
    (ct10 ++ [.pc 0x20129c#64, .pc 0x2012a0#64, .pc 0x2012a4#64, .pc 0x2012a8#64, .pc 0x2012ac#64,
              .pc 0x2012b0#64, .pc 0x2012b4#64])
    (by decide) (by decide) arm64Text_alloc_198 dec_qr_28
    (by eff_eval_gpr; dsimp only [r14, r13]; simp only [trunc32_zext64, extr32_shr_eq_rotl32 _ 24 (by decide), d2]; rfl) rfl rfl rfl
  have hs19 := mkPure 0x19c _ _ 0x2012c0#64 r14 r15
    (ct10 ++ [.pc 0x20129c#64, .pc 0x2012a0#64, .pc 0x2012a4#64, .pc 0x2012a8#64, .pc 0x2012ac#64,
              .pc 0x2012b0#64, .pc 0x2012b4#64, .pc 0x2012b8#64])
    (by decide) (by decide) arm64Text_alloc_19c dec_alloc_add_w12
    (by eff_eval_gpr; dsimp only [r15, r14, r13, r12, r11, r10, r9]; simp only [trunc32_zext64, c2, BitVec.add_comm]; rfl) rfl rfl rfl
  have hs20 := mkPure 0x1a0 _ _ 0x2012c4#64 r15 r16
    (ct10 ++ [.pc 0x20129c#64, .pc 0x2012a0#64, .pc 0x2012a4#64, .pc 0x2012a8#64, .pc 0x2012ac#64,
              .pc 0x2012b0#64, .pc 0x2012b4#64, .pc 0x2012b8#64, .pc 0x2012bc#64])
    (by decide) (by decide) arm64Text_alloc_1a0 dec_alloc_eor_w11
    (by eff_eval_gpr; dsimp only [r16, r15, r14, r13, r12, r11]; simp only [trunc32_zext64, trunc32_xor_zext64, BitVec.xor_comm]; rfl) rfl rfl rfl
  let ct20 : List Effect := ct10 ++
    [.pc 0x20129c#64, .pc 0x2012a0#64, .pc 0x2012a4#64, .pc 0x2012a8#64, .pc 0x2012ac#64,
     .pc 0x2012b0#64, .pc 0x2012b4#64, .pc 0x2012b8#64, .pc 0x2012bc#64, .pc 0x2012c0#64]
  -- Step 21 (`0x1a4`): `stp w12, w10, [x9, #8]`
  have ho12 : (outPtr + 8#64) + 4#64 = outPtr + 12#64 := by bv_omega
  have hs21 := step_mem_write_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x1a4) (w := 0x2901292c#32) (nextPc := 0x2012c8#64)
    (ea := outPtr + 8#64) (rb := r16) (rb' := r16)
    (oldBs := out0.drop 8) (newBs := leBytes32 c2 ++ leBytes32 d2)
    (dqDit := .discarded) (ct0 := ct20)
    (effs := [.memWrite (outPtr + 8#64) 4, .memWrite (outPtr + 12#64) 4])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x1a4 (by decide))
    arm64Text_alloc_1a4 dec_alloc_stp_hi rfl
    (by eff_eval_gpr; dsimp only [r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
        rw [hx9, trunc32_zext64, trunc32_zext64]; rfl)
    (by simp [leBytes32, hout0])
    (by eff_eval_gpr; dsimp only [r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
        rw [hx9, ho12])
  -- Step 22 (`0x1a8`): `ror w10, w11, #25`
  have hs22 := mkPure 0x1a8 _ _ 0x2012cc#64 r16 r17
    (ct20 ++ [.pc 0x2012c4#64, .memWrite (outPtr + 8#64) 4, .memWrite (outPtr + 12#64) 4])
    (by decide) (by decide) arm64Text_alloc_1a8 dec_alloc_ror_w10_25
    (by eff_eval_gpr; dsimp only [r17, r16]; simp only [trunc32_zext64, extr32_shr_eq_rotl32 _ 25 (by decide), b2]; rfl) rfl rfl rfl
  -- Step 23 (`0x1ac`): `stp w8, w10, [x9]`
  have hs23 := step_mem_write_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x1ac) (w := 0x29002928#32) (nextPc := 0x2012d0#64)
    (ea := outPtr) (rb := r17) (rb' := r17)
    (oldBs := out0.take 8) (newBs := leBytes32 a2 ++ leBytes32 b2)
    (dqDit := .discarded)
    (ct0 := ct20 ++ [.pc 0x2012c4#64, .memWrite (outPtr + 8#64) 4, .memWrite (outPtr + 12#64) 4,
                     .pc 0x2012c8#64])
    (effs := [.memWrite outPtr 4, .memWrite (outPtr + 4#64) 4])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x1ac (by decide))
    arm64Text_alloc_1ac dec_alloc_stp_lo rfl
    (by eff_eval_gpr; dsimp only [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
        rw [hx9, BitVec.add_zero, trunc32_zext64, trunc32_zext64]; rfl)
    (by simp [leBytes32, List.length_take_of_le (by omega : 8 ≤ out0.length)])
    (by eff_eval_gpr; dsimp only [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
        rw [hx9, BitVec.add_zero])
  -- Step 24 (`0x1b0`): `mov w8, #0xd7` (`SYS_MUNMAP`)
  have hs24 := mkPure 0x1b0 _ _ 0x2012d4#64 r17 r18
    (ct20 ++ [.pc 0x2012c4#64, .memWrite (outPtr + 8#64) 4, .memWrite (outPtr + 12#64) 4,
              .pc 0x2012c8#64, .pc 0x2012cc#64, .memWrite outPtr 4, .memWrite (outPtr + 4#64) 4])
    (by decide) (by decide) arm64Text_alloc_1b0 dec_alloc_mov_w8_215 (by eff_eval_gpr; rfl) rfl rfl rfl
  -- Step 25 (`0x1b4`): `stp xzr, xzr, [x0]` (zeroize scratch[0..16))
  have hs25 := step_mem_write_ct_unbounded_ctx (onExit := fun _ _ => False)
    (off := 0x1b4) (w := 0xa9007c1f#32) (nextPc := 0x2012d8#64)
    (ea := base) (rb := r18) (rb' := r18)
    (oldBs := leBytes32 a ++ leBytes32 b ++ leBytes32 c ++ List.replicate 4 0#8)
    (newBs := List.replicate 16 0#8)
    (dqDit := .discarded)
    (ct0 := ct20 ++ [.pc 0x2012c4#64, .memWrite (outPtr + 8#64) 4, .memWrite (outPtr + 12#64) 4,
                     .pc 0x2012c8#64, .pc 0x2012cc#64, .memWrite outPtr 4, .memWrite (outPtr + 4#64) 4,
                     .pc 0x2012d0#64])
    (effs := [.memWrite base 8, .memWrite (base + 8#64) 8])
    arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x1b4 (by decide))
    arm64Text_alloc_1b4 dec_alloc_stp_zero rfl
    (by eff_eval_gpr; dsimp only [r18, r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
        rw [hx0, BitVec.add_zero, leBytes64_zero_concat]; rfl)
    (by simp [leBytes32])
    (by eff_eval_gpr; dsimp only [r18, r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
        rw [hx0, BitVec.add_zero])
  -- Chain all 25 steps cleanly:
  have hpc154 : arm64TextBase + BitVec.ofNat 64 0x154 = 0x201274#64 := rfl
  have hpc158 : arm64TextBase + BitVec.ofNat 64 0x158 = 0x201278#64 := rfl
  have hpc15c : arm64TextBase + BitVec.ofNat 64 0x15c = 0x20127c#64 := rfl
  have hpc160 : arm64TextBase + BitVec.ofNat 64 0x160 = 0x201280#64 := rfl
  have hpc164 : arm64TextBase + BitVec.ofNat 64 0x164 = 0x201284#64 := rfl
  have hpc168 : arm64TextBase + BitVec.ofNat 64 0x168 = 0x201288#64 := rfl
  have hpc16c : arm64TextBase + BitVec.ofNat 64 0x16c = 0x20128c#64 := rfl
  have hpc170 : arm64TextBase + BitVec.ofNat 64 0x170 = 0x201290#64 := rfl
  have hpc174 : arm64TextBase + BitVec.ofNat 64 0x174 = 0x201294#64 := rfl
  have hpc178 : arm64TextBase + BitVec.ofNat 64 0x178 = 0x201298#64 := rfl
  have hpc17c : arm64TextBase + BitVec.ofNat 64 0x17c = 0x20129c#64 := rfl
  have hpc180 : arm64TextBase + BitVec.ofNat 64 0x180 = 0x2012a0#64 := rfl
  have hpc184 : arm64TextBase + BitVec.ofNat 64 0x184 = 0x2012a4#64 := rfl
  have hpc188 : arm64TextBase + BitVec.ofNat 64 0x188 = 0x2012a8#64 := rfl
  have hpc18c : arm64TextBase + BitVec.ofNat 64 0x18c = 0x2012ac#64 := rfl
  have hpc190 : arm64TextBase + BitVec.ofNat 64 0x190 = 0x2012b0#64 := rfl
  have hpc194 : arm64TextBase + BitVec.ofNat 64 0x194 = 0x2012b4#64 := rfl
  have hpc198 : arm64TextBase + BitVec.ofNat 64 0x198 = 0x2012b8#64 := rfl
  have hpc19c : arm64TextBase + BitVec.ofNat 64 0x19c = 0x2012bc#64 := rfl
  have hpc1a0 : arm64TextBase + BitVec.ofNat 64 0x1a0 = 0x2012c0#64 := rfl
  have hpc1a4 : arm64TextBase + BitVec.ofNat 64 0x1a4 = 0x2012c4#64 := rfl
  have hpc1a8 : arm64TextBase + BitVec.ofNat 64 0x1a8 = 0x2012c8#64 := rfl
  have hpc1ac : arm64TextBase + BitVec.ofNat 64 0x1ac = 0x2012cc#64 := rfl
  have hpc1b0 : arm64TextBase + BitVec.ofNat 64 0x1b0 = 0x2012d0#64 := rfl
  have hpc1b4 : arm64TextBase + BitVec.ofNat 64 0x1b4 = 0x2012d4#64 := rfl
  rw [hpc154] at hs01; rw [hpc158] at hs02; rw [hpc15c] at hs03; rw [hpc160] at hs04
  rw [hpc164] at hs05; rw [hpc168] at hs06; rw [hpc16c] at hs07; rw [hpc170] at hs08
  rw [hpc174] at hs09; rw [hpc178] at hs10; rw [hpc17c] at hs11; rw [hpc180] at hs12
  rw [hpc184] at hs13; rw [hpc188] at hs14; rw [hpc18c] at hs15; rw [hpc190] at hs16
  rw [hpc194] at hs17; rw [hpc198] at hs18; rw [hpc19c] at hs19; rw [hpc1a0] at hs20
  rw [hpc1a4] at hs21; rw [hpc1a8] at hs22; rw [hpc1ac] at hs23; rw [hpc1b0] at hs24
  rw [hpc1b4] at hs25
  have hpure11_20 : ReachesEffAt (fun _ _ => False) 0x20129c#64
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct10 ∗
        ditOwn .discarded true ∗ regsOwn r6)
      0x2012c4#64
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn ct20 ∗
        ditOwn .discarded true ∗ regsOwn r16) := by
    have c12 := ReachesEffAt.bind hs11 (ReachesEffAt.conseq (by sep_perm) hs12 (Entails.refl _))
    have c13 := ReachesEffAt.bind c12 (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) hs13 (Entails.refl _))
    have c14 := ReachesEffAt.bind c13 (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) hs14 (Entails.refl _))
    have c15 := ReachesEffAt.bind c14 (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) hs15 (Entails.refl _))
    have c16 := ReachesEffAt.bind c15 (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) hs16 (Entails.refl _))
    have c17 := ReachesEffAt.bind c16 (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) hs17 (Entails.refl _))
    have c18 := ReachesEffAt.bind c17 (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) hs18 (Entails.refl _))
    have c19 := ReachesEffAt.bind c18 (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) hs19 (Entails.refl _))
    have c20 := ReachesEffAt.bind c19 (ReachesEffAt.conseq (by simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) hs20 (Entails.refl _))
    exact ReachesEffAt.conseq (by sep_perm) c20
      (by simp only [ct20, List.append_assoc, List.cons_append, List.nil_append]; sep_perm)
  refine ⟨r18, {}, hx0, rfl, rfl, rfl, rfl, ?_⟩
  have hqr_eq : pack4u32 qr.1 qr.2.1 qr.2.2.1 qr.2.2.2 = pack4u32 a2 b2 c2 d2 := rfl
  rw [hqr_eq, hbase_split, hin_split, hout_split, hout_post]
  let P_out := ptsTo outPtr .full (out0.take 8) ∗ ptsTo (outPtr + 8#64) .full (out0.drop 8)
  let P_in := ptsTo inPtr .full (leBytes32 a) ∗ ptsTo (inPtr + 4#64) .full (leBytes32 b) ∗
    ptsTo (inPtr + 8#64) .full (leBytes32 c) ∗ ptsTo (inPtr + 12#64) .full (leBytes32 d)
  let P_b0 := ptsTo base .full (List.replicate 4 0#8) ∗ ptsTo (base + 4#64) .full (List.replicate 4 0#8) ∗
    ptsTo (base + 8#64) .full (List.replicate 4 0#8) ∗ ptsTo (base + 12#64) .full (List.replicate 4 0#8)
  have f01 := ReachesEffAt.frame (P_b0 ∗ P_out ∗ P_in) hs01
  have f02 := ReachesEffAt.frame (P_b0 ∗ P_out ∗ ptsTo (inPtr + 4#64) .full (leBytes32 b) ∗
    ptsTo (inPtr + 8#64) .full (leBytes32 c) ∗ ptsTo (inPtr + 12#64) .full (leBytes32 d)) hs02
  have f03 := ReachesEffAt.frame (P_b0 ∗ P_out ∗ P_in) hs03
  have f04 := ReachesEffAt.frame (ptsTo (base + 4#64) .full (List.replicate 4 0#8) ∗
    ptsTo (base + 8#64) .full (List.replicate 4 0#8) ∗ ptsTo (base + 12#64) .full (List.replicate 4 0#8) ∗
    P_out ∗ P_in) hs04
  have f05 := ReachesEffAt.frame (ptsTo base .full (leBytes32 a) ∗
    ptsTo (base + 4#64) .full (List.replicate 4 0#8) ∗ ptsTo (base + 8#64) .full (List.replicate 4 0#8) ∗
    ptsTo (base + 12#64) .full (List.replicate 4 0#8) ∗ P_out ∗
    ptsTo inPtr .full (leBytes32 a) ∗ ptsTo (inPtr + 8#64) .full (leBytes32 c) ∗
    ptsTo (inPtr + 12#64) .full (leBytes32 d)) hs05
  have f06 := ReachesEffAt.frame (ptsTo base .full (leBytes32 a) ∗
    ptsTo (base + 8#64) .full (List.replicate 4 0#8) ∗ ptsTo (base + 12#64) .full (List.replicate 4 0#8) ∗
    P_out ∗ P_in) hs06
  have f07 := ReachesEffAt.frame (ptsTo base .full (leBytes32 a) ∗ ptsTo (base + 4#64) .full (leBytes32 b) ∗
    ptsTo (base + 8#64) .full (List.replicate 4 0#8) ∗ ptsTo (base + 12#64) .full (List.replicate 4 0#8) ∗
    P_out ∗ P_in) hs07
  have f08 := ReachesEffAt.frame (ptsTo base .full (leBytes32 a) ∗ ptsTo (base + 4#64) .full (leBytes32 b) ∗
    ptsTo (base + 8#64) .full (List.replicate 4 0#8) ∗ ptsTo (base + 12#64) .full (List.replicate 4 0#8) ∗
    P_out ∗ ptsTo inPtr .full (leBytes32 a) ∗ ptsTo (inPtr + 4#64) .full (leBytes32 b) ∗
    ptsTo (inPtr + 12#64) .full (leBytes32 d)) hs08
  have f09 := ReachesEffAt.frame (ptsTo base .full (leBytes32 a) ∗ ptsTo (base + 4#64) .full (leBytes32 b) ∗
    ptsTo (base + 12#64) .full (List.replicate 4 0#8) ∗ P_out ∗ P_in) hs09
  have f10 := ReachesEffAt.frame (ptsTo base .full (leBytes32 a) ∗ ptsTo (base + 4#64) .full (leBytes32 b) ∗
    ptsTo (base + 8#64) .full (leBytes32 c) ∗ ptsTo (base + 12#64) .full (List.replicate 4 0#8) ∗
    P_out ∗ ptsTo inPtr .full (leBytes32 a) ∗ ptsTo (inPtr + 4#64) .full (leBytes32 b) ∗
    ptsTo (inPtr + 8#64) .full (leBytes32 c)) hs10
  let P_b3 := ptsTo base .full (leBytes32 a) ∗ ptsTo (base + 4#64) .full (leBytes32 b) ∗
    ptsTo (base + 8#64) .full (leBytes32 c) ∗ ptsTo (base + 12#64) .full (List.replicate 4 0#8)
  have f11_20 := ReachesEffAt.frame (P_b3 ∗ P_out ∗ P_in) hpure11_20
  have f21 := ReachesEffAt.frame (P_b3 ∗ ptsTo outPtr .full (out0.take 8) ∗ P_in) hs21
  have f22 := ReachesEffAt.frame (P_b3 ∗ ptsTo outPtr .full (out0.take 8) ∗
    ptsTo (outPtr + 8#64) .full (leBytes32 c2 ++ leBytes32 d2) ∗ P_in) hs22
  have f23 := ReachesEffAt.frame (P_b3 ∗ ptsTo (outPtr + 8#64) .full (leBytes32 c2 ++ leBytes32 d2) ∗ P_in) hs23
  let P_outFin := ptsTo outPtr .full (leBytes32 a2 ++ leBytes32 b2) ∗
    ptsTo (outPtr + 8#64) .full (leBytes32 c2 ++ leBytes32 d2)
  have f24 := ReachesEffAt.frame (P_b3 ∗ P_outFin ∗ P_in) hs24
  have f25 := ReachesEffAt.frame (P_outFin ∗ P_in) hs25
  have c02 := ReachesEffAt.bind f01 (ReachesEffAt.conseq (by dsimp only [P_b0, P_out, P_in]; simp only [List.nil_append]; sep_perm) f02 (Entails.refl _))
  have c03 := ReachesEffAt.bind c02 (ReachesEffAt.conseq (by dsimp only [P_b0, P_out, P_in]; simp only [List.cons_append, List.nil_append]; sep_perm) f03 (Entails.refl _))
  have c04 := ReachesEffAt.bind c03 (ReachesEffAt.conseq (by dsimp only [P_b0, P_out, P_in]; simp only [List.cons_append, List.nil_append]; sep_perm) f04 (Entails.refl _))
  have c05 := ReachesEffAt.bind c04 (ReachesEffAt.conseq (by dsimp only [P_out, P_in]; simp only [List.cons_append, List.nil_append]; sep_perm) f05 (Entails.refl _))
  have c06 := ReachesEffAt.bind c05 (ReachesEffAt.conseq (by dsimp only [P_out, P_in]; simp only [List.cons_append, List.nil_append]; sep_perm) f06 (Entails.refl _))
  have c07 := ReachesEffAt.bind c06 (ReachesEffAt.conseq (by dsimp only [P_out, P_in]; simp only [List.cons_append, List.nil_append]; sep_perm) f07 (Entails.refl _))
  have c08 := ReachesEffAt.bind c07 (ReachesEffAt.conseq (by dsimp only [P_out, P_in]; simp only [List.cons_append, List.nil_append]; sep_perm) f08 (Entails.refl _))
  have c09 := ReachesEffAt.bind c08 (ReachesEffAt.conseq (by dsimp only [P_out, P_in]; simp only [List.cons_append, List.nil_append]; sep_perm) f09 (Entails.refl _))
  have c10 := ReachesEffAt.bind c09 (ReachesEffAt.conseq (by dsimp only [P_out, P_in]; simp only [List.cons_append, List.nil_append]; sep_perm) f10 (Entails.refl _))
  have c20 := ReachesEffAt.bind c10 (ReachesEffAt.conseq (by dsimp only [P_b3, P_out, P_in, ct10]; simp only [List.cons_append, List.nil_append]; sep_perm) f11_20 (Entails.refl _))
  have c21 := ReachesEffAt.bind c20 (ReachesEffAt.conseq (by dsimp only [P_b3, P_out, P_in]; sep_perm) f21 (Entails.refl _))
  have c22 := ReachesEffAt.bind c21 (ReachesEffAt.conseq (by dsimp only [P_b3, P_in]; sep_perm) f22 (Entails.refl _))
  have c23 := ReachesEffAt.bind c22 (ReachesEffAt.conseq (by dsimp only [P_b3, P_in]; simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) f23 (Entails.refl _))
  have c24 := ReachesEffAt.bind c23 (ReachesEffAt.conseq (by dsimp only [P_b3, P_outFin, P_in]; simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) f24 (Entails.refl _))
  have c25 := ReachesEffAt.bind c24 (ReachesEffAt.conseq (by dsimp only [P_b3, P_outFin, P_in]; rw [← hbase_join]; simp only [List.append_assoc, List.cons_append, List.nil_append]; sep_perm) f25 (Entails.refl _))
  exact ReachesEffAt.conseq (by dsimp only [P_b0, P_out, P_in]; sep_perm) c25
    (by dsimp only [P_outFin, P_in, allocQrBlock3Trace, ct20, ct10]
        rw [← hbase_split]
        simp only [List.cons_append, List.nil_append]; sep_perm)

/-- Block 1 (`0x20124c..0x20126c`, 9 pure `SYS_mmap` setup instructions). -/
private theorem allocQr_block1_reachesEffAt
    (rb0 : MachineRegs) (outPtr inPtr : BitVec 64)
    (hx0 : rb0.x0 = outPtr) (hx1 : rb0.x1 = inPtr) :
    let p9 : MachineRegs :=
      { rb0 with
        x10 := inPtr, x9 := outPtr, x0 := 0#64, x1 := 4096#64,
        x2 := MMAP_PROT_RW, x3 := MMAP_FLAGS_PRIVATE_ANON,
        x4 := 0xffffffffffffffff#64, x5 := 0#64, x8 := SYS_MMAP }
    ReachesEffAt (fun _ _ => False) 0x20124c#64
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
        ditOwn .discarded true ∗ regsOwn rb0)
      0x201270#64
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn allocQrBlock1Trace ∗
        ditOwn .discarded true ∗ regsOwn p9) := by
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  let p1 : MachineRegs := { rb0 with x10 := inPtr }
  let p2 : MachineRegs := { p1 with x9 := outPtr }
  let p3 : MachineRegs := { p2 with x0 := 0#64 }
  let p4 : MachineRegs := { p3 with x1 := 4096#64 }
  let p5 : MachineRegs := { p4 with x2 := MMAP_PROT_RW }
  let p6 : MachineRegs := { p5 with x3 := MMAP_FLAGS_PRIVATE_ANON }
  let p7 : MachineRegs := { p6 with x4 := 0xffffffffffffffff#64 }
  let p8 : MachineRegs := { p7 with x5 := 0#64 }
  let p9 : MachineRegs := { p8 with x8 := SYS_MMAP }
  let mkP := fun (off : Nat) (w : BitVec 32) (inst : Instr) (nextPc : BitVec 64)
      (ra rb' : MachineRegs) (ct : List Effect)
      (ho : off + 4 ≤ arm64TextLen) (ha : off % 4 = 0)
      (hw : (arm64TextBytes.drop off).take 4 = leBytes32 w)
      (hdec : Arm64.decode w = some inst)
      (hev : evalPureInstr? (arm64TextBase + BitVec.ofNat 64 off) inst ra = some (nextPc, rb'))
      (hct : isCtPureNoEff inst = true) (hbr : isPureAluBranch inst = true)
      (hcpu : instrSupportedBy .baseline inst = true) =>
    step_pure_ct_unbounded_ctx (onExit := fun _ _ => False) (off := off) (w := w)
      (nextPc := nextPc) (rb := ra) (rb' := rb') (dq := .discarded) (ct0 := ct)
      arm64TextBytes_len_le (by rw [hlenEq]; exact ho) rfl (align4_textOff off ha) hw hdec hev
      hct (execInstPure_dit_of_isPureAluBranch hbr) hcpu
  have h1 : 0#64 ||| rb0.x1 = inPtr := by rw [BitVec.zero_or, hx1]
  have s1 := mkP 0x12c _ _ 0x201250#64 rb0 p1 [] (by decide) (by decide)
    arm64Text_alloc_12c dec_alloc_mov_x10_x1 (by eff_eval_gpr; rw [h1]; rfl) rfl rfl rfl
  have h2 : 0#64 ||| rb0.x0 = outPtr := by rw [BitVec.zero_or, hx0]
  have s2 := mkP 0x130 _ _ 0x201254#64 p1 p2 [.pc 0x20124c#64] (by decide) (by decide)
    arm64Text_alloc_130 dec_alloc_mov_x9_x0 (by eff_eval_gpr; dsimp only [p2, p1]; rw [h2]; rfl) rfl rfl rfl
  have s3 := mkP 0x134 _ _ 0x201258#64 p2 p3 [.pc 0x20124c#64, .pc 0x201250#64] (by decide) (by decide)
    arm64Text_alloc_134 dec_aead_mov_x0_z (by eff_eval_gpr; rfl) rfl rfl rfl
  have s4 := mkP 0x138 _ _ 0x20125c#64 p3 p4 [.pc 0x20124c#64, .pc 0x201250#64, .pc 0x201254#64]
    (by decide) (by decide) arm64Text_alloc_138 dec_alloc_mov_w1_4k (by eff_eval_gpr; rfl) rfl rfl rfl
  have s5 := mkP 0x13c _ _ 0x201260#64 p4 p5
    [.pc 0x20124c#64, .pc 0x201250#64, .pc 0x201254#64, .pc 0x201258#64]
    (by decide) (by decide) arm64Text_alloc_13c dec_alloc_mov_w2_3 (by eff_eval_gpr; rfl) rfl rfl rfl
  have s6 := mkP 0x140 _ _ 0x201264#64 p5 p6
    [.pc 0x20124c#64, .pc 0x201250#64, .pc 0x201254#64, .pc 0x201258#64, .pc 0x20125c#64]
    (by decide) (by decide) arm64Text_alloc_140 dec_alloc_mov_w3_22 (by eff_eval_gpr; rfl) rfl rfl rfl
  have s7 := mkP 0x144 _ _ 0x201268#64 p6 p7
    [.pc 0x20124c#64, .pc 0x201250#64, .pc 0x201254#64, .pc 0x201258#64, .pc 0x20125c#64, .pc 0x201260#64]
    (by decide) (by decide) arm64Text_alloc_144 dec_alloc_mov_x4_m1 (by eff_eval_gpr; rfl) rfl rfl rfl
  have s8 := mkP 0x148 _ _ 0x20126c#64 p7 p8
    [.pc 0x20124c#64, .pc 0x201250#64, .pc 0x201254#64, .pc 0x201258#64, .pc 0x20125c#64,
     .pc 0x201260#64, .pc 0x201264#64]
    (by decide) (by decide) arm64Text_alloc_148 dec_alloc_mov_x5_0 (by eff_eval_gpr; rfl) rfl rfl rfl
  have s9 := mkP 0x14c _ _ 0x201270#64 p8 p9
    [.pc 0x20124c#64, .pc 0x201250#64, .pc 0x201254#64, .pc 0x201258#64, .pc 0x20125c#64,
     .pc 0x201260#64, .pc 0x201264#64, .pc 0x201268#64]
    (by decide) (by decide) arm64Text_alloc_14c dec_alloc_mov_w8_222 (by eff_eval_gpr; rfl) rfl rfl rfl
  have h12c : arm64TextBase + BitVec.ofNat 64 0x12c = 0x20124c#64 := rfl
  have h130 : arm64TextBase + BitVec.ofNat 64 0x130 = 0x201250#64 := rfl
  have h134 : arm64TextBase + BitVec.ofNat 64 0x134 = 0x201254#64 := rfl
  have h138 : arm64TextBase + BitVec.ofNat 64 0x138 = 0x201258#64 := rfl
  have h13c : arm64TextBase + BitVec.ofNat 64 0x13c = 0x20125c#64 := rfl
  have h140 : arm64TextBase + BitVec.ofNat 64 0x140 = 0x201260#64 := rfl
  have h144 : arm64TextBase + BitVec.ofNat 64 0x144 = 0x201264#64 := rfl
  have h148 : arm64TextBase + BitVec.ofNat 64 0x148 = 0x201268#64 := rfl
  have h14c : arm64TextBase + BitVec.ofNat 64 0x14c = 0x20126c#64 := rfl
  rw [h12c] at s1; rw [h130] at s2; rw [h134] at s3; rw [h138] at s4; rw [h13c] at s5
  rw [h140] at s6; rw [h144] at s7; rw [h148] at s8; rw [h14c] at s9
  have c2 := ReachesEffAt.bind s1 (ReachesEffAt.conseq (by simp only [List.nil_append]; sep_perm) s2 (Entails.refl _))
  have c3 := ReachesEffAt.bind c2 (ReachesEffAt.conseq (by simp only [List.cons_append, List.nil_append]; sep_perm) s3 (Entails.refl _))
  have c4 := ReachesEffAt.bind c3 (ReachesEffAt.conseq (by simp only [List.cons_append, List.nil_append]; sep_perm) s4 (Entails.refl _))
  have c5 := ReachesEffAt.bind c4 (ReachesEffAt.conseq (by simp only [List.cons_append, List.nil_append]; sep_perm) s5 (Entails.refl _))
  have c6 := ReachesEffAt.bind c5 (ReachesEffAt.conseq (by simp only [List.cons_append, List.nil_append]; sep_perm) s6 (Entails.refl _))
  have c7 := ReachesEffAt.bind c6 (ReachesEffAt.conseq (by simp only [List.cons_append, List.nil_append]; sep_perm) s7 (Entails.refl _))
  have c8 := ReachesEffAt.bind c7 (ReachesEffAt.conseq (by simp only [List.cons_append, List.nil_append]; sep_perm) s8 (Entails.refl _))
  have c9 := ReachesEffAt.bind c8 (ReachesEffAt.conseq (by simp only [List.cons_append, List.nil_append]; sep_perm) s9 (Entails.refl _))
  exact ReachesEffAt.conseq (by sep_perm) c9
    (by simp only [allocQrBlock1Trace, List.cons_append, List.nil_append]; sep_perm)

/-- End-to-end `Specs.Dsl.ComputesCT (.armFeatDit .callerEnabled) EnvModel.linuxAlloc` on real
    Clang `-O2` compiled `chacha20_qr_alloc_scratch` (`0x20124c`, non-fixed `SYS_mmap(4096)` +
    ChaCha20 QR via scratch + `stp xzr, xzr, [x0]` zeroize + `SYS_munmap(4096)`). -/
private theorem chacha20_qr_alloc_scratch_elf_computesCt {syms} :
    ComputesCT (.armFeatDit .callerEnabled) EnvModel.linuxAlloc
      (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms })
      0x20124c#64
      (fun _ s => chacha20QuarterRound s.a s.b s.c s.d)
      allocQrEnc .sysv allocQrEntryInv := by
  refine computesCt_linuxAlloc_of_allocCtExec
    (.armFeatDit .callerEnabled) _ 0x20124c#64 _ allocQrEnc .sysv
    (entryInv := allocQrEntryInv)
    (hEntryWf := fun _ h => h.1)
    (htotal := allocQrEnc_total (syms := syms))
    (traceOf := fun oracle _ envPub loc _ =>
      allocQrFullTrace oracle (AllocVmPub.ofLinuxVmPub envPub) loc)
    (exitDitOf := fun _ _ _ _ _ => true)
    (hExitDit := fun _ _ _ _ _ => rfl)
    ?_
  intro oracle horacle cenv envPub loc _ _ s R s0 h_pre h_fr hentry hpub hpre_dsl _ _ _
  have hdit0 : s0.dit = true := hentry.2.2.1.1
  have hcode := elfCodeLoaded_to_textLoaded hentry.2.2.2.2.1
  have hic0 : ∀ a, addrRangeDom arm64TextBase arm64TextBytes.length a = true → s0.icache a = .synced :=
    codeIcacheSynced_of_frozenDom
      (fun m hm => codeBytesLoaded_frozen (elfCodeLoaded_to_textLoaded hm))
      hentry.2.2.2.2.2
  have hlenEq : arm64TextBytes.length = arm64TextLen := arm64TextBytes_len
  have hvm0_eq : AllocVmPub.ofState s0 = AllocVmPub.ofLinuxVmPub envPub := by
    rw [← hpub]; rfl
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hcenv_dit : cenv.dit = true := (congrArg CallEnv.dit hentry.2.1).symm.trans hdit0
  have hcenv_lr : cenv.lr = (MachineRegs.ofState s0).x30 := by
    have := congrArg CallEnv.lr hentry.2.1; rw [← this]; rfl
  rw [hcenv_dit]
  rcases hpre_dsl with ⟨_, h_bufs, _, rfl, ⟨rfl, hx0, hx1⟩, ⟨h_out, h_in, hd_oi, rfl, hh_out, hh_in⟩⟩
  rw [dsl_heap_union_empty_left]
  let rb0 := MachineRegs.ofState s0
  let p9 : MachineRegs :=
    { rb0 with
      x10 := loc.inPtr, x9 := loc.outPtr, x0 := 0#64, x1 := 4096#64,
      x2 := MMAP_PROT_RW, x3 := MMAP_FLAGS_PRIVATE_ANON,
      x4 := 0xffffffffffffffff#64, x5 := 0#64, x8 := SYS_MMAP }
  have hblk1_reaches := allocQr_block1_reachesEffAt rb0 loc.outPtr loc.inPtr hx0 hx1
  have hblk1_stxr : ∀ p, Effect.pc p ∈ allocQrBlock1Trace →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false := by
    intro p hm
    simp only [allocQrBlock1Trace, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h <;> (injection h with h; subst h)
    · exact aead_check_word hcode 0x12c _ _ _ (by decide) (by decide) rfl arm64Text_alloc_12c dec_alloc_mov_x10_x1 rfl
    · exact aead_check_word hcode 0x130 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_130 dec_alloc_mov_x9_x0 rfl
    · exact aead_check_word hcode 0x134 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_134 dec_aead_mov_x0_z rfl
    · exact aead_check_word hcode 0x138 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_138 dec_alloc_mov_w1_4k rfl
    · exact aead_check_word hcode 0x13c _ _ _ (by decide) (by decide) rfl arm64Text_alloc_13c dec_alloc_mov_w2_3 rfl
    · exact aead_check_word hcode 0x140 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_140 dec_alloc_mov_w3_22 rfl
    · exact aead_check_word hcode 0x144 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_144 dec_alloc_mov_x4_m1 rfl
    · exact aead_check_word hcode 0x148 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_148 dec_alloc_mov_x5_0 rfl
    · exact aead_check_word hcode 0x14c _ _ _ (by decide) (by decide) rfl arm64Text_alloc_14c dec_alloc_mov_w8_222 rfl
  let h_pre_g := toGroundHeap (h_out.union h_in)
  have hExec1 : AllocCtExec (.armFeatDit .callerEnabled) oracle s0 (toGroundHeap h_fr)
      0x20124c#64 vm0 [] true
      (fun st h_own => st = s0 ∧ h_own = h_pre_g)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = 0x201270#64 ∧ vm' = vm0 ∧ ct' = allocQrBlock1Trace ∧ dit' = true ∧
        MachineRegs.ofState sf = p9 ∧ h_post = h_pre_g) :=
    AllocCtExec.conseq_shrink (fun _ _ _ _ h => h)
      (alloc_of_reachesEff_ctUnbounded horacle (s0 := s0) (h_fr := toGroundHeap h_fr)
        (h_rest := h_pre_g) (pc := 0x20124c#64) (nextPc := 0x201270#64) (vm := vm0) (ct := [])
        (P_pre := fun _ => AtomSep.emp) (P_reg := fun _ rb' => rb' = p9)
        (R_post := fun _ _ => AtomSep.emp) (ctDelta := allocQrBlock1Trace)
        (P := fun st h_own => st = s0 ∧ h_own = h_pre_g)
        hcode hic0
        (fun _ _ ⟨_, hown⟩ => ⟨GroundHeap.empty, gh_empty_disjoint_left h_pre_g,
          hown.trans (gh_empty_union_left h_pre_g).symm, GroundHoldsExactBupd.emp⟩)
        (fun st _ ⟨hst, _⟩ => by
          subst hst
          refine ReachesEff.conseq (by simp only [emp_sepConj]; sep_perm) hblk1_reaches fun pc' => ?_
          refine pure_sepConj_elim_left fun hpc' => ?_
          refine Entails.trans ?_ (sepExists_intro _ p9)
          refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
          simp only [emp_sepConj]
          refine Entails.trans (by sep_perm :
            (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn allocQrBlock1Trace ∗
              ditOwn .discarded true ∗ regsOwn p9) ⊢
            ((codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx) ∗
              (regsOwn p9 ∗ ctTraceOwn allocQrBlock1Trace ∗ ditOwn .discarded true)))
            (sepConj_elim_right _ _))
        (fun e he => by
          simp only [allocQrBlock1Trace, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
        hblk1_stxr)
      (fun pc' vm' ct' dit' sf _ _ _ ⟨hpc, hvm, hreg, hdit, hct, h_out1, hd1, hpost1, _⟩ =>
        ⟨h_pre_g, hpost1 ▸ gh_sub_union_right_local hd1,
         hpc, hvm, by simpa using hct, hdit, hreg, rfl⟩)
  -- Block 2 (`0x201270` `svc #0`, `SYS_mmap`)
  have hsvc150 : isRxWord s0.mem 0x201270#64 = true ∧
      fetchMemStatic s0.mem 0x201270#64 = some (.system false 0#16) := by
    have haddr : (0x201270#64 : BitVec 64) = arm64TextBase + BitVec.ofNat 64 0x150 := rfl
    rw [haddr]
    refine ⟨codeBytesLoaded_isRxWord (off := 0x150) hcode (by rw [hlenEq]; decide), ?_⟩
    have hf := codeBytesLoaded_fetchMemStatic (off := 0x150) hcode
      (by rw [hlenEq]; decide) (align4_textOff 0x150 (by decide)) arm64Text_alloc_150
    rw [dec_alloc_svc0] at hf; exact hf
  have hready : MmapAnonReady vm0 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON := by
    have hpa : AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
    have hinv := hentry.2.2.2.1
    refine ⟨by decide, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_⟩
    · rw [hpa, ← AllocVmPub.rlimitAsExceeded_of_state hvm0_eq]; exact hinv.2.1
    · intro _; rw [hpa, ← AllocVmPub.rlimitDataExceeded_of_state hvm0_eq]
      exact ⟨hinv.2.2.1, by have heq := congrArg AllocVmPub.physMemAvail hvm0_eq; rw [← heq]; exact hinv.2.2.2.1⟩
    · rw [hpa]
      obtain ⟨b, hvb⟩ := hinv.2.2.2.2
      exact ⟨b, (validMmapAddr_toMem_iff hvm0_eq).mpr hvb⟩
  have hic150 : ∀ i, i < 4 → s0.icache (0x201270#64 + BitVec.ofNat 64 i) = .synced :=
    codeIcacheSynced_word_of_isRxWord hentry.2.2.2.2.2 (fun m hm => by
      have haddr : (0x201270#64 : BitVec 64) = arm64TextBase + BitVec.ofNat 64 0x150 := rfl
      rw [haddr]
      exact codeBytesLoaded_isRxWord (off := 0x150) (elfCodeLoaded_to_textLoaded hm) (by rw [hlenEq]; decide))
  have hExec2 := AllocCtExec.step_mmap_anon_rw (.armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := 0x201270#64) (vm := vm0)
    (ct := allocQrBlock1Trace) (dit := true) (rb := p9) (h_prev := h_pre_g)
    hsvc150 hic150 rfl rfl rfl hready
  have hExec12 := AllocCtExec.bind_fixed hExec1 hExec2
  -- Continue via `bind_state` to capture `base` & `ValidMmapAddr`:
  refine AllocCtExec.bind_state hExec12 fun pc2 vm2 ct2 dit2 st2 h2 ⟨hpc2, hvm2, hct2, hdit2, hbase_v, hrb2, hd_scr_pre, hh2⟩ => ?_
  subst hpc2; subst hvm2; subst hct2; subst hdit2; subst hh2
  have hpa4k : AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  let base := allocMmapBase oracle vm0 allocQrBlock1Trace 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  have hbase_v4k : ValidMmapAddr vm0.toMem base 4096 := by rw [hpa4k] at hbase_v; exact hbase_v
  have hbit63 : base.getLsbD 63 = false := bit63_false_of_lt_userVa hbase_v4k.2.2.2.2.1
  -- Split `rwGroundHeap base (List.replicate 4096 0#8)` at 16 bytes:
  have hscr_split := rwGroundHeap_append base (List.replicate 16 0#8) (List.replicate 4080 0#8)
    (by simp only [List.length_replicate]; decide)
  rw [← replicate_4096_split] at hscr_split
  let h_scr16 := rwGroundHeap base (List.replicate 16 0#8)
  let h_scrTail := rwGroundHeap (base + 16#64) (List.replicate 4080 0#8)
  have hd_16_tail : h_scr16.Disjoint h_scrTail := hscr_split.1
  have hu_scr : h_scr16.union h_scrTail = rwGroundHeap base (List.replicate 4096 0#8) := hscr_split.2
  have hd_scr_pre4k : (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint h_pre_g := by
    rw [hpa4k] at hd_scr_pre; exact hd_scr_pre
  have hd_16_pre : h_scr16.Disjoint h_pre_g :=
    GroundHeap.sub_disjoint_left (hu_scr ▸ gh_sub_union_left h_scr16 h_scrTail) hd_scr_pre4k
  have hd_tail_pre : h_scrTail.Disjoint h_pre_g :=
    GroundHeap.sub_disjoint_left (hu_scr ▸ gh_sub_union_right_local hd_16_tail) hd_scr_pre4k
  have hd_use_tail : (h_scr16.union h_pre_g).Disjoint h_scrTail :=
    gh_disjoint_union_left_local hd_16_tail (GroundHeap.disjoint_symm hd_tail_pre)
  have hh2_reorg : (rwGroundHeap base (List.replicate 4096 0#8)).union h_pre_g =
      (h_scr16.union h_pre_g).union h_scrTail := by
    rw [← hu_scr, gh_union_assoc_local, gh_union_comm_local hd_tail_pre, ← gh_union_assoc_local]
  have hex_scr16 : GroundHoldsExactBupd h_scr16 (ptsTo base .full (List.replicate 16 0#8)) :=
    GroundHoldsExactBupd.ptsTo_full base (List.replicate 16 0#8) (by decide)
  have hex_pre : GroundHoldsExactBupd h_pre_g
      (ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.inPtr .full (pack4u32 s.a s.b s.c s.d)) := by
    dsimp only [h_pre_g]; rw [toGroundHeap_union]
    exact (dsl_pointsToBytes_to_exact (by rw [s.out0.property]; decide) hh_out).sep
      ((toGroundHeap_disjoint_iff _ _).mpr hd_oi)
      (dsl_pointsToBytes_to_exact (by rw [pack4u32_len]; decide) hh_in)
  -- Block 3 (`0x201274..0x2012d4`, 25 insns)
  let rb2 : MachineRegs := { p9 with x0 := base }
  obtain ⟨rb3, hcs23, hx0_3, hx1_3, hx8_3, hx18_3, hx30_3, hblk3_reaches⟩ :=
    allocQr_block3_reachesEffAt rb2 loc.outPtr loc.inPtr base s.out0.val s.out0.property
      s.a s.b s.c s.d rfl rfl rfl hbit63
  let qr := chacha20QuarterRound s.a s.b s.c s.d
  have hblk3_noSvc : ∀ e ∈ allocQrBlock3Trace loc.outPtr loc.inPtr base,
      match e with | .svcObs _ _ => False | .syscall _ => False | _ => True := by
    intro e he
    simp only [allocQrBlock3Trace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hblk3_stxr : ∀ p, Effect.pc p ∈ allocQrBlock3Trace loc.outPtr loc.inPtr base →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false := by
    intro p hm
    simp only [allocQrBlock3Trace, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h <;> (injection h with h; subst h)
    · exact aead_check_word hcode 0x154 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_154 dec_alloc_tbnz rfl
    · exact aead_check_word hcode 0x158 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_158 dec_alloc_ldr_w8 rfl
    · exact aead_check_word hcode 0x15c _ _ _ (by decide) (by decide) rfl arm64Text_alloc_15c dec_alloc_mov_w1_4k rfl
    · exact aead_check_word hcode 0x160 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_160 dec_alloc_str_w8 rfl
    · exact aead_check_word hcode 0x164 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_164 dec_alloc_ldr_w11 rfl
    · exact aead_check_word hcode 0x168 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_168 dec_alloc_str_w11 rfl
    · exact aead_check_word hcode 0x16c _ _ _ (by decide) (by decide) rfl arm64Text_alloc_16c dec_alloc_add_w8 rfl
    · exact aead_check_word hcode 0x170 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_170 dec_alloc_ldr_w12 rfl
    · exact aead_check_word hcode 0x174 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_174 dec_alloc_str_w12 rfl
    · exact aead_check_word hcode 0x178 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_178 dec_alloc_ldr_w10 rfl
    · exact aead_check_word hcode 0x17c _ _ _ (by decide) (by decide) rfl arm64Text_alloc_17c dec_qr_0c rfl
    · exact aead_check_word hcode 0x180 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_180 dec_qr_10 rfl
    · exact aead_check_word hcode 0x184 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_184 dec_alloc_add_w12 rfl
    · exact aead_check_word hcode 0x188 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_188 dec_alloc_eor_w11 rfl
    · exact aead_check_word hcode 0x18c _ _ _ (by decide) (by decide) rfl arm64Text_alloc_18c dec_alloc_ror_w11_20 rfl
    · exact aead_check_word hcode 0x190 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_190 dec_alloc_add_w8 rfl
    · exact aead_check_word hcode 0x194 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_194 dec_qr_24 rfl
    · exact aead_check_word hcode 0x198 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_198 dec_qr_28 rfl
    · exact aead_check_word hcode 0x19c _ _ _ (by decide) (by decide) rfl arm64Text_alloc_19c dec_alloc_add_w12 rfl
    · exact aead_check_word hcode 0x1a0 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_1a0 dec_alloc_eor_w11 rfl
    · exact aead_check_word hcode 0x1a4 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_1a4 dec_alloc_stp_hi rfl
    · exact aead_check_word hcode 0x1a8 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_1a8 dec_alloc_ror_w10_25 rfl
    · exact aead_check_word hcode 0x1ac _ _ _ (by decide) (by decide) rfl arm64Text_alloc_1ac dec_alloc_stp_lo rfl
    · exact aead_check_word hcode 0x1b0 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_1b0 dec_alloc_mov_w8_215 rfl
    · exact aead_check_word hcode 0x1b4 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_1b4 dec_alloc_stp_zero rfl
  let ctAfterMmap := allocQrBlock1Trace ++
    [.pc 0x201270#64, .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
  let vmAfterMmap := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
  have hpc2_val : (0x201270#64 : BitVec 64) + 4#64 = 0x201274#64 := rfl
  have hvm2_val : vm0.afterMmapAnon base (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat) MMAP_PROT_RW = vmAfterMmap := by
    simp only [vmAfterMmap, hpa4k]
  have hExec3 : AllocCtExec (.armFeatDit .callerEnabled) oracle s0 (toGroundHeap h_fr)
      0x201274#64 vmAfterMmap ctAfterMmap true
      (fun st h_own => st = st2 ∧ h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union h_pre_g)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = 0x2012d8#64 ∧ vm' = vmAfterMmap ∧
        ct' = ctAfterMmap ++ allocQrBlock3Trace loc.outPtr loc.inPtr base ∧
        dit' = true ∧ MachineRegs.ofState sf = rb3 ∧
        ∃ h_dsl_post : Heap,
          (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint (toGroundHeap h_dsl_post) ∧
          h_post = (rwGroundHeap base (List.replicate 4096 0#8)).union (toGroundHeap h_dsl_post) ∧
          ((loc.outPtr ↦ₛ pack4u32 qr.1 qr.2.1 qr.2.2.1 qr.2.2.2) ∗
            (loc.inPtr ↦ₛ pack4u32 s.a s.b s.c s.d) : Specs.Dsl.SepProp).holds h_dsl_post) :=
    AllocCtExec.conseq_shrink (fun _ _ _ _ h => h)
    (alloc_of_reachesEff_ctUnbounded horacle (s0 := s0) (h_fr := toGroundHeap h_fr)
      (h_rest := h_scrTail) (pc := 0x201274#64) (nextPc := 0x2012d8#64)
      (vm := vmAfterMmap) (ct := ctAfterMmap)
      (P_pre := fun _ => ptsTo base .full (List.replicate 16 0#8) ∗
        ptsTo loc.outPtr .full s.out0.val ∗ ptsTo loc.inPtr .full (pack4u32 s.a s.b s.c s.d))
      (P_reg := fun _ rb' => rb' = rb3)
      (R_post := fun _ _ => ptsTo base .full (List.replicate 16 0#8) ∗
        ptsTo loc.outPtr .full (pack4u32 qr.1 qr.2.1 qr.2.2.1 qr.2.2.2) ∗
        ptsTo loc.inPtr .full (pack4u32 s.a s.b s.c s.d))
      (ctDelta := allocQrBlock3Trace loc.outPtr loc.inPtr base)
      (P := fun st h_own => st = st2 ∧ h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union h_pre_g)
      hcode hic0
      (fun _ _ ⟨_, hown⟩ => ⟨h_scr16.union h_pre_g, hd_use_tail, hown.trans hh2_reorg,
        hex_scr16.sep hd_16_pre hex_pre⟩)
      (fun st _ ⟨hst, _⟩ => by
        subst hst
        rw [hrb2]
        refine ReachesEff.conseq (by sep_perm) hblk3_reaches fun pc' => ?_
        refine pure_sepConj_elim_left fun hpc' => ?_
        refine Entails.trans ?_ (sepExists_intro _ rb3)
        refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
        refine Entails.trans (by sep_perm :
          (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
            ctTraceOwn (allocQrBlock3Trace loc.outPtr loc.inPtr base) ∗
            ditOwn .discarded true ∗ regsOwn rb3 ∗
            ptsTo base .full (List.replicate 16 0#8) ∗
            ptsTo loc.outPtr .full (pack4u32 qr.1 qr.2.1 qr.2.2.1 qr.2.2.2) ∗
            ptsTo loc.inPtr .full (pack4u32 s.a s.b s.c s.d)) ⊢
          ((codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx) ∗
            (regsOwn rb3 ∗
              (ptsTo base .full (List.replicate 16 0#8) ∗
                ptsTo loc.outPtr .full (pack4u32 qr.1 qr.2.1 qr.2.2.1 qr.2.2.2) ∗
                ptsTo loc.inPtr .full (pack4u32 s.a s.b s.c s.d)) ∗
              ctTraceOwn (allocQrBlock3Trace loc.outPtr loc.inPtr base) ∗
              ditOwn .discarded true)))
          (sepConj_elim_right _ _))
      hblk3_noSvc hblk3_stxr)
    (fun pc' vm' ct' dit' sf _ _ _ ⟨hpc, hvm, hreg, hdit, hct, h_out3, hd3_tail, hpost3, hat3⟩ => by
      -- Peel `h_scr16` (`rwGroundHeap base (List.replicate 16 0#8)`) + `h_o` + `h_i` from `hat3`,
      -- then re-merge `h_scr16 ∪ h_scrTail = rwGroundHeap base (List.replicate 4096 0#8)`!
      obtain ⟨_, h_rem1, hd_s16_rem, hsub_s16_rem, hrem1_at⟩ := GroundHoldsAt.peel_ptsTo_full hat3
      obtain ⟨h_o, h_rem2, hd_o, hsub_o, hho, hrem2_at⟩ := peel_ptsTo_full_to_pointsToBytes hrem1_at
      have hi_emp : GroundHoldsAt sf h_rem2 (ptsTo loc.inPtr .full (pack4u32 s.a s.b s.c s.d) ∗ AtomSep.emp) :=
        hrem2_at.entails (by rw [sepConj_emp]; exact Entails.refl _)
      obtain ⟨h_i, h_rem3, _, hsub_i, hhi, _⟩ := peel_ptsTo_full_to_pointsToBytes hi_emp
      have hsub_i' : (toGroundHeap h_i).Sub h_rem2 :=
        GroundHeap.sub_trans (gh_sub_union_left (toGroundHeap h_i) h_rem3) hsub_i
      have hd_oi' : (toGroundHeap h_o).Disjoint (toGroundHeap h_i) :=
        GroundHeap.disjoint_symm (GroundHeap.sub_disjoint_left hsub_i' (GroundHeap.disjoint_symm hd_o))
      have hsub_oi : ((toGroundHeap h_o).union (toGroundHeap h_i)).Sub h_rem1 :=
        GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hsub_i' hd_o) hsub_o
      let h_dsl_post := h_o.union h_i
      have hd_s16_dsl : h_scr16.Disjoint (toGroundHeap h_dsl_post) := by
        rw [toGroundHeap_union]
        exact GroundHeap.disjoint_symm (GroundHeap.sub_disjoint_left hsub_oi (GroundHeap.disjoint_symm hd_s16_rem))
      have hsub_s16_dsl : (h_scr16.union (toGroundHeap h_dsl_post)).Sub h_out3 := by
        rw [toGroundHeap_union]
        exact GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hsub_oi hd_s16_rem) hsub_s16_rem
      have hd_dsl_tail : (toGroundHeap h_dsl_post).Disjoint h_scrTail :=
        GroundHeap.sub_disjoint_left
          (GroundHeap.sub_trans (gh_sub_union_right_local hd_s16_dsl) hsub_s16_dsl) hd3_tail
      have hd_4k_dsl : (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint (toGroundHeap h_dsl_post) := by
        rw [← hu_scr]
        exact gh_disjoint_union_left_local hd_s16_dsl (GroundHeap.disjoint_symm hd_dsl_tail)
      have hsub_final : ((rwGroundHeap base (List.replicate 4096 0#8)).union (toGroundHeap h_dsl_post)).Sub
          (h_out3.union h_scrTail) := by
        have h1 : (rwGroundHeap base (List.replicate 4096 0#8)).union (toGroundHeap h_dsl_post) =
            (h_scr16.union (toGroundHeap h_dsl_post)).union h_scrTail := by
          rw [← hu_scr, gh_union_assoc_local, gh_union_comm_local (GroundHeap.disjoint_symm hd_dsl_tail),
            ← gh_union_assoc_local]
        rw [h1]
        exact GroundHeap.sub_union hsub_s16_dsl (GroundHeap.sub_refl _) hd3_tail
      exact ⟨(rwGroundHeap base (List.replicate 4096 0#8)).union (toGroundHeap h_dsl_post),
        by rw [hpost3]; exact hsub_final,
        hpc, hvm, hct, hdit, hreg, h_dsl_post, hd_4k_dsl, rfl,
        ⟨h_o, h_i, (toGroundHeap_disjoint_iff _ _).mp hd_oi', rfl, hho, hhi⟩⟩)
  change AllocCtExec (.armFeatDit .callerEnabled) oracle s0 (toGroundHeap h_fr)
    (0x201270#64 + 4#64)
    (vm0.afterMmapAnon base (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat) MMAP_PROT_RW)
    ctAfterMmap true
    (fun st h => st = st2 ∧
      h = (rwGroundHeap base (List.replicate (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat) 0#8)).union h_pre_g) _
  rw [hpc2_val, hvm2_val, hpa4k]
  -- Block 4 (`0x2012d8` `svc #0`, `SYS_munmap`) + Block 5 (`0x2012dc..0x2012e0`, `mov x0, xzr; ret`)
  refine AllocCtExec.bind_state hExec3 fun pc3 vm3 ct3 dit3 st3 h3
      ⟨hpc3, hvm3, hct3, hdit3, hrb3, h_dsl_post, hd_4k_dsl, hh3, hdsl_post⟩ => ?_
  subst hpc3; subst hvm3; subst hct3; subst hdit3; subst hh3
  have hsvc1b8 : isRxWord s0.mem 0x2012d8#64 = true ∧
      fetchMemStatic s0.mem 0x2012d8#64 = some (.system false 0#16) := by
    have haddr : (0x2012d8#64 : BitVec 64) = arm64TextBase + BitVec.ofNat 64 0x1b8 := rfl
    rw [haddr]
    refine ⟨codeBytesLoaded_isRxWord (off := 0x1b8) hcode (by rw [hlenEq]; decide), ?_⟩
    have hf := codeBytesLoaded_fetchMemStatic (off := 0x1b8) hcode
      (by rw [hlenEq]; decide) (align4_textOff 0x1b8 (by decide)) arm64Text_alloc_1b8
    rw [dec_alloc_svc0] at hf; exact hf
  have hic1b8 : ∀ i, i < 4 → s0.icache (0x2012d8#64 + BitVec.ofNat 64 i) = .synced :=
    codeIcacheSynced_word_of_isRxWord hentry.2.2.2.2.2 (fun m hm => by
      have haddr : (0x2012d8#64 : BitVec 64) = arm64TextBase + BitVec.ofNat 64 0x1b8 := rfl
      rw [haddr]
      exact codeBytesLoaded_isRxWord (off := 0x1b8) (elfCodeLoaded_to_textLoaded hm) (by rw [hlenEq]; decide))
  have hExec4 := AllocCtExec.step_munmap (.armFeatDit .callerEnabled) oracle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := 0x2012d8#64) (vm := vmAfterMmap)
    (ct := ctAfterMmap ++ allocQrBlock3Trace loc.outPtr loc.inPtr base) (dit := true)
    (rb := rb3) (h_free := rwGroundHeap base (List.replicate 4096 0#8))
    (h_rest := toGroundHeap h_dsl_post)
    hsvc1b8 hic1b8 hx8_3 (by rw [hx0_3]; exact hbase_v4k.2.2.2.1) (by rw [hx1_3]; decide)
    (by rw [hx0_3, hx1_3, hpa4k]; exact hbase_v4k.2.2.2.2.1)
    (by rw [hx0_3, hx1_3]
        exact afterMmapAnon_4k_notFrozen hbase_v4k hready.2.2.2.1
          (hready.2.2.2.2.1 rfl).1 (hready.2.2.2.2.1 rfl).2)
    (by rw [hx0_3, hx1_3]; exact rwGroundHeap_munmap_cover_4k base)
  -- Block 5 (`0x2012dc..0x2012e0`: `mov x0, xzr; ret`)
  let rb4 : MachineRegs := { rb3 with x0 := 0#64 }
  have hblk5_reaches : ReachesEffAt (fun _ _ => False) 0x2012dc#64
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗ ctTraceOwn [] ∗
        ditOwn .discarded true ∗ regsOwn rb4)
      cenv.lr
      (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
        ctTraceOwn [.pc 0x2012dc#64, .pc 0x2012e0#64] ∗
        ditOwn .discarded true ∗ regsOwn rb4) := by
    have h1bc : arm64TextBase + BitVec.ofNat 64 0x1bc = 0x2012dc#64 := rfl
    have h1c0 : arm64TextBase + BitVec.ofNat 64 0x1c0 = 0x2012e0#64 := rfl
    have smov := step_pure_ct_unbounded_ctx (onExit := fun _ _ => False)
      (off := 0x1bc) (w := 0xaa1f03e0#32) (nextPc := 0x2012e0#64)
      (rb := rb4) (rb' := rb4) (dq := .discarded) (ct0 := [])
      arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x1bc (by decide))
      arm64Text_alloc_1bc dec_aead_mov_x0_z (by eff_eval_gpr; rfl)
      rfl (execInstPure_dit_of_isPureAluBranch rfl)
    have sret := step_pure_ct_unbounded_ctx (onExit := fun _ _ => False)
      (off := 0x1c0) (w := 0xd65f03c0#32) (nextPc := rb4.x30)
      (rb := rb4) (rb' := rb4) (dq := .discarded) (ct0 := [.pc 0x2012dc#64])
      arm64TextBytes_len_le (by rw [hlenEq]; decide) rfl (align4_textOff 0x1c0 (by decide))
      arm64Text_alloc_1c0 dec_qr_40 (by eff_eval_gpr)
      (by decide) (execInstPure_dit_of_isPureAluBranch (by decide))
    rw [h1bc] at smov; rw [h1c0] at sret
    have hlr4 : rb4.x30 = cenv.lr := hx30_3.trans hcenv_lr.symm
    rw [hlr4] at sret
    have c := ReachesEffAt.bind smov (ReachesEffAt.conseq (by simp only [List.nil_append]; sep_perm) sret (Entails.refl _))
    exact ReachesEffAt.conseq (by sep_perm) c (by simp only [List.cons_append, List.nil_append]; sep_perm)
  have hblk5_stxr : ∀ p, Effect.pc p ∈ [.pc 0x2012dc#64, .pc 0x2012e0#64] →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false := by
    intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> (injection h with h; subst h)
    · exact aead_check_word hcode 0x1bc _ _ _ (by decide) (by decide) rfl arm64Text_alloc_1bc dec_aead_mov_x0_z rfl
    · exact aead_check_word hcode 0x1c0 _ _ _ (by decide) (by decide) rfl arm64Text_alloc_1c0 dec_qr_40 rfl
  let ctAfterMunmap := ctAfterMmap ++ allocQrBlock3Trace loc.outPtr loc.inPtr base ++
    [.pc 0x2012d8#64, .svcObs SYS_MUNMAP [base, 4096#64, 0#64]]
  have hExec5 := alloc_of_reachesEff_ctUnbounded horacle (s0 := s0) (h_fr := toGroundHeap h_fr)
    (h_rest := toGroundHeap h_dsl_post) (pc := 0x2012dc#64) (nextPc := cenv.lr)
    (vm := vmAfterMmap.afterMunmap rb3.x0 (AsmCore.pageAlignUp rb3.x1.toNat))
    (ct := ctAfterMunmap)
    (P_pre := fun _ => AtomSep.emp) (P_reg := fun _ rb' => rb' = rb4)
    (R_post := fun _ _ => AtomSep.emp) (ctDelta := [.pc 0x2012dc#64, .pc 0x2012e0#64])
    (P := fun sf h_post => MachineRegs.ofState sf = rb4 ∧ h_post = toGroundHeap h_dsl_post)
    hcode hic0
    (fun _ _ ⟨_, hown⟩ => ⟨GroundHeap.empty, gh_empty_disjoint_left _,
      hown.trans (gh_empty_union_left _).symm, GroundHoldsExactBupd.emp⟩)
    (fun sf _ ⟨hrbf, _⟩ => by
      rw [hrbf]
      refine ReachesEff.conseq (by simp only [emp_sepConj]; sep_perm) hblk5_reaches fun pc' => ?_
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine Entails.trans ?_ (sepExists_intro _ rb4)
      refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
      simp only [emp_sepConj]
      refine Entails.trans (by sep_perm :
        (codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx ∗
          ctTraceOwn [.pc 0x2012dc#64, .pc 0x2012e0#64] ∗ ditOwn .discarded true ∗ regsOwn rb4) ⊢
        ((codeAt arm64TextBase arm64TextBytes ∗ ctUnboundedCtx) ∗
          (regsOwn rb4 ∗ ctTraceOwn [.pc 0x2012dc#64, .pc 0x2012e0#64] ∗ ditOwn .discarded true)))
        (sepConj_elim_right _ _))
    (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial)
    hblk5_stxr
  have hExec4_adapt : AllocCtExec (.armFeatDit .callerEnabled) oracle s0 (toGroundHeap h_fr)
      0x2012d8#64 vmAfterMmap (ctAfterMmap ++ allocQrBlock3Trace loc.outPtr loc.inPtr base) true
      (fun st h => st = st3 ∧ h = (rwGroundHeap base (List.replicate 4096 0#8)).union (toGroundHeap h_dsl_post))
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = 0x2012dc#64 ∧
        vm' = vmAfterMmap.afterMunmap rb3.x0 (AsmCore.pageAlignUp rb3.x1.toNat) ∧
        ct' = ctAfterMunmap ∧
        dit' = true ∧
        MachineRegs.ofState sf = rb4 ∧ h_post = toGroundHeap h_dsl_post) :=
    AllocCtExec.conseq
      (fun _ _ _ _ ⟨hst, hh⟩ => ⟨hst ▸ hrb3, hd_4k_dsl, hh⟩)
      hExec4
      (fun _ _ _ _ _ _ _ _ ⟨hpc, hvm, hct, hdit, hrb, hh⟩ =>
        ⟨hpc, hvm, by simpa [ctAfterMunmap, hx0_3, hx1_3] using hct, hdit, hrb, hh⟩)
  have hExec45 := AllocCtExec.bind_fixed hExec4_adapt hExec5
  refine AllocCtExec.conseq (fun _ _ _ _ h => h) hExec45
    (fun pc' _ ct' dit' sf _ h_post hinv' ⟨hpc, _, hreg, hdit, hct, h_o5, hd5, hpost5, _⟩ => ?_)
  have hcs04 : CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) := by
    rw [hreg]
    exact CalleeSavedPreserved.trans {} (CalleeSavedPreserved.trans hcs23 {})
  have hcc : Specs.Dsl.CallingConventionPreserved s0 sf := by
    refine ⟨hcs04.sp_eq, hcs04.x19_eq, hcs04.x20_eq, hcs04.x21_eq, hcs04.x22_eq, hcs04.x23_eq,
      hcs04.x24_eq, hcs04.x25_eq, hcs04.x26_eq, hcs04.x27_eq, hcs04.x28_eq, hcs04.x29_eq, ?_,
      hinv'.fpcr_eq.trans hentry.2.2.2.1.1.2.2.2.symm⟩
    dsimp only [Specs.Dsl.calleeSavedVRegs]
    exact Prod.ext hcs04.d8_eq (Prod.ext hcs04.d9_eq (Prod.ext hcs04.d10_eq (Prod.ext hcs04.d11_eq
      (Prod.ext hcs04.d12_eq (Prod.ext hcs04.d13_eq (Prod.ext hcs04.d14_eq hcs04.d15_eq))))))
  have hx0_f : sf.readReg64 .x0 = 0#64 := congrArg MachineRegs.x0 hreg
  refine ⟨hpc, by simpa [allocQrFullTrace, ctAfterMunmap, ctAfterMmap, base] using hct,
    hdit, hcc, trivial, h_dsl_post, by rw [hpost5]; exact gh_sub_union_right_local hd5, ?_⟩
  dsimp only [allocQrEnc]
  rw [dsl_sep_pure_left hx0_f]
  exact hdsl_post

/-- Whole-ELF `ComputesCT (.armFeatDit .callerEnabled) EnvModel.linuxAlloc` certificate for real
    Clang `-O2` compiled `chacha20_qr_alloc_scratch` (`0x20124c`), tying unique `.symtab` lookup,
    `EntryInRx`, and `EnvModel.linuxAlloc` constant-time functional correctness under `allocQrEntryInv`. -/
theorem chacha20_qr_alloc_scratch_elfLib_computesCt :
    ∃ img entry,
      ElfImage.parse cryptoAcidArm64Lib.bytes = .ok img ∧
      findUniqueSymAddr? cryptoAcidArm64Lib.bytes "chacha20_qr_alloc_scratch" = some entry ∧
      EntryInRx img entry ∧
      ComputesCT (.armFeatDit .callerEnabled) EnvModel.linuxAlloc
        (ElfCodeLoaded img) entry
        (fun _ s => chacha20QuarterRound s.a s.b s.c s.d)
        allocQrEnc .sysv allocQrEntryInv := by
  obtain ⟨syms, hparse⟩ := cryptoAcidArm64_parse_exists
  have hsym := findUniqueSymAddr_of_fastCheckUniqueSym hparse cryptoAcidArm64_sym_alloc
  have hsym' : findUniqueSymAddr? cryptoAcidArm64Lib.bytes "chacha20_qr_alloc_scratch" =
      some 0x20124c#64 := by
    simpa [asciiBytes, cryptoAcidArm64Lib] using hsym
  exact ⟨_, 0x20124c#64, hparse, hsym',
    entryInRx_of_fastHasRxSegment hparse cryptoAcidArm64_hasRx (by decide) (by decide) (by decide),
    chacha20_qr_alloc_scratch_elf_computesCt (syms := syms)⟩

end ProofLib.Testing.Effects.CryptoAcidTestCt
