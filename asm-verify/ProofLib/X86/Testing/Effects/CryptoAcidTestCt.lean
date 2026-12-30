/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import SpecsX86.Ct
import AsmCore.Surface.FileBytes
import ProofLib.X86.Effects.SubroutineCtDeclass
import ProofLib.X86.Effects.SubroutineCt
import ProofLib.X86.Process.FastElf
import ProofLib.X86.Core.Decode
import ProofLib.X86.Sep.Tactics

/-!
# Real Compiled x86-64 Cryptographic Constant-Time Acid Tests (`ProofLib.X86.Testing.Effects.CryptoAcidTestCt`)

End-to-end functional correctness and constant-time proofs directly over the SHA-256-pinned
GCC `-O2 -mno-sse3 -mno-avx -fno-tree-vectorize -fno-unroll-loops -mstringop-strategy=rep_byte`
compiled x86-64 ELF64 binary `Fixtures/crypto_acid_x86.elf` (built from portable C source
`ProofLib/Testing/Effects/Fixtures/crypto_acid.c` via `rebuild_crypto_acid.sh`):
1. **`ct_shl_public_count`** (`0x201250`, 4 insns): compiler-emitted `shl %cl, %rax` shifting a
   secret 64-bit value by a public count — exercises operand-level `.nonDit [clWord]` under
   `SpecsX86.ElfLib.computesCt .classicCt .noSyscalls`.
2. **`ct_zeroize`** (`0x201260`, 6 insns): arbitrary public-length buffer zeroization compiling to
   `rep stosb` (`F3 AA`) — exercises operand-level `.nonDit [rem, 0, 0]` string loops under
   `SpecsX86.ElfLib.computesCt .classicCt .noSyscalls`.
3. **`chacha20_quarter_round`** (`0x201160`, 21 insns): RFC 8439 §2.1 ChaCha20 quarter round —
   strict `SpecsX86.ElfLib.computesCt .classicCt .noSyscalls` plus RFC 8439 test vector.
4. **`chacha20_xor_stream`** (`0x2011a0`, 13 insns): arbitrary public-length stream XOR with
   GCC-emitted 11-byte alignment `nop`s — strict `SpecsX86.ElfLib.computesCt .classicCt .noSyscalls`.
5. **`aead_open`** (`0x2011e0`, 35 insns): constant-time 16-byte AEAD tag check + single-`.branch`
   declassification cut (`0x20120c`, `jne 0x201240`) branching to XOR decrypt + return `1` vs
   `rep stosb` zeroize + return `0` — `SpecsX86.ElfLib.computesCtDeclass .classicCt .noSyscalls`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Testing.Effects.CryptoAcidTestCt

open AsmCore _root_.X86 _root_.X86.Effects _root_.X86.Process SpecsX86
open scoped SpecsX86

/-! ## 1. SHA-256-Pinned ELF64 Binary & Kernel-Verified Symbol/Segment Checks -/

/-- Deterministically compiled GCC `-O2` x86-64 static `ET_EXEC` ELF64 binary for `crypto_acid.c`. -/
def cryptoAcidX86Bytes : List (BitVec 8) :=
  file_bytes% "Fixtures/crypto_acid_x86.elf"
    sha256 "54ff01ae0db18fe73219a4f9386f5a3e5d9b8182d6fb3de19a742f84042de2d1"

/-- `SpecsX86.ElfLib` wrapper over `crypto_acid_x86.elf`. -/
def cryptoAcidX86Lib : SpecsX86.ElfLib := ⟨cryptoAcidX86Bytes⟩

/-- Base virtual address of `.text` inside `crypto_acid_x86.elf`. -/
def x86TextBase : BitVec 64 := 0x201160#64

/-- Byte length of `.text` (`0x10d = 269` bytes). -/
def x86TextLen : Nat := 0x10d

/-- Exact compiled `.text` machine bytes extracted directly from `crypto_acid_x86.elf`. -/
def x86TextBytes : List (BitVec 8) :=
  (cryptoAcidX86Bytes.drop 0x160).take x86TextLen

private def x86RoSeg : FastSegDesc :=
  { start := 0x200000#64, perm := Perm.ro, regionSize := 0x1000,
    fileStart := 0, fileLen := 0x630, padLen := 0x9d0, nonAnonLen := 0x1000 }

private def x86RxSeg : FastSegDesc :=
  { start := 0x201000#64, perm := Perm.rx, regionSize := 0x1000,
    fileStart := 0, fileLen := 0x630, padLen := 0x9d0, nonAnonLen := 0x1000 }

private def cryptoAcidX86Desc : FastElfDesc :=
  { entry := 0x201160#64
    phdrVaddr := 0x200040#64
    phent := 56
    phnum := 4
    segments := [x86RoSeg, x86RxSeg]
    brkStart := 0x202000#64 }

section FastChecks
set_option maxRecDepth 200000

private theorem cryptoAcidX86_fastCheck_ok :
    FastElfCore.fastCheckElfDescFor x86ElfCfg cryptoAcidX86Bytes cryptoAcidX86Desc = true :=
  Eq.refl true

private theorem cryptoAcidX86_sym_qr :
    SpecsX86.findUniqueSymAddr? cryptoAcidX86Bytes "chacha20_quarter_round" = some 0x201160#64 :=
  Eq.refl (some 0x201160#64)

private theorem cryptoAcidX86_sym_xor :
    SpecsX86.findUniqueSymAddr? cryptoAcidX86Bytes "chacha20_xor_stream" = some 0x2011a0#64 :=
  Eq.refl (some 0x2011a0#64)

private theorem cryptoAcidX86_sym_aead :
    SpecsX86.findUniqueSymAddr? cryptoAcidX86Bytes "aead_open" = some 0x2011e0#64 :=
  Eq.refl (some 0x2011e0#64)

private theorem cryptoAcidX86_sym_shl :
    SpecsX86.findUniqueSymAddr? cryptoAcidX86Bytes "ct_shl_public_count" = some 0x201250#64 :=
  Eq.refl (some 0x201250#64)

private theorem cryptoAcidX86_sym_zeroize :
    SpecsX86.findUniqueSymAddr? cryptoAcidX86Bytes "ct_zeroize" = some 0x201260#64 :=
  Eq.refl (some 0x201260#64)

private theorem x86TextBytes_len : x86TextBytes.length = x86TextLen :=
  Eq.refl x86TextLen

private theorem cryptoAcidX86Bytes_len : cryptoAcidX86Bytes.length = 0x630 :=
  Eq.refl 0x630

private theorem x86RxSeg_text_slice :
    ((FastSegDesc.toBytes cryptoAcidX86Bytes x86RxSeg).drop 0x160).take x86TextLen =
      x86TextBytes :=
  Eq.refl x86TextBytes

end FastChecks

private theorem x86TextBytes_len_le : x86TextBytes.length ≤ 2 ^ 64 := by
  rw [x86TextBytes_len]; decide

private theorem cryptoAcidX86_parse_exists :
    ∃ syms, X86.Process.parseElf cryptoAcidX86Bytes =
      .ok { cryptoAcidX86Desc.toElfImage cryptoAcidX86Bytes with symbols := syms } :=
  exists_parse_of_fastCheckDesc cryptoAcidX86_fastCheck_ok

private theorem x86RoSeg_valid : x86RoSeg.ValidFor cryptoAcidX86Bytes.length :=
  FastSegDesc.validFor_of_fastCheckDesc cryptoAcidX86_fastCheck_ok (by simp [cryptoAcidX86Desc])

private theorem x86RxSeg_valid : x86RxSeg.ValidFor cryptoAcidX86Bytes.length :=
  FastSegDesc.validFor_of_fastCheckDesc cryptoAcidX86_fastCheck_ok (by simp [cryptoAcidX86Desc])

private theorem x86RoSeg_bytes_len : (x86RoSeg.toBytes cryptoAcidX86Bytes).length = 0x1000 :=
  FastSegDesc.toBytes_length x86RoSeg_valid

private theorem x86RxSeg_bytes_len : (x86RxSeg.toBytes cryptoAcidX86Bytes).length = 0x1000 :=
  FastSegDesc.toBytes_length x86RxSeg_valid

private theorem cryptoAcidX86Desc_rx_mem (bytes : List (BitVec 8)) (syms : List (String × BitVec 64)) :
    x86RxSeg.toRegion bytes ∈
      ({ cryptoAcidX86Desc.toElfImage bytes with symbols := syms } : AsmCore.Process.ElfImage).segments :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

private theorem toRegion_bytes_eq (bytes : List (BitVec 8)) (d : FastSegDesc) :
    (d.toRegion bytes).bytes = d.toBytes bytes := rfl

private theorem toRegion_start_eq (bytes : List (BitVec 8)) (d : FastSegDesc) :
    (d.toRegion bytes).start = d.start := rfl

private theorem cryptoAcidX86_entryInRx {syms} {entry : BitVec 64}
    (hlo : (0x201000#64 : BitVec 64).toNat ≤ entry.toNat)
    (hhi : entry.toNat + 1 ≤ (0x201000#64 : BitVec 64).toNat + 0x1000) :
    SpecsX86.EntryInRx { cryptoAcidX86Desc.toElfImage cryptoAcidX86Bytes with symbols := syms } entry := by
  refine ⟨x86RxSeg.toRegion cryptoAcidX86Bytes, cryptoAcidX86Desc_rx_mem cryptoAcidX86Bytes syms, rfl, hlo, ?_⟩
  rw [toRegion_start_eq, toRegion_bytes_eq, x86RxSeg_bytes_len]; exact hhi

/-- Extract `CodeBytesLoaded x86TextBase x86TextBytes m` from `ElfCodeLoaded`. -/
private theorem getElem_of_take_drop_eq {α : Type} {xs ys : List α} {off n i : Nat}
    (h : (xs.drop off).take n = ys) (hi : i < ys.length) (hxi : off + i < xs.length) :
    xs[off + i]'hxi = ys[i]'hi := by
  have hlen : i < ((xs.drop off).take n).length := h ▸ hi
  have h1 := congrArg (fun l => l[i]?) h
  rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi, Option.some.injEq] at h1
  simpa only [List.getElem_take, List.getElem_drop] using h1

private theorem elfCodeLoaded_to_textLoaded_gen {bytes text : List (BitVec 8)} {syms} {m : X86.Memory}
    (hlen : (x86RxSeg.toBytes bytes).length = 0x1000)
    (htextLen : text.length = x86TextLen)
    (hslice : ((x86RxSeg.toBytes bytes).drop 0x160).take x86TextLen = text)
    (h : SpecsX86.ElfCodeLoaded
      { cryptoAcidX86Desc.toElfImage bytes with symbols := syms } m) :
    SpecsX86.CodeBytesLoaded x86TextBase text m := by
  intro i hi
  have hiLen : i < x86TextLen := by rwa [htextLen] at hi
  have hmem := cryptoAcidX86Desc_rx_mem bytes syms
  have hiSeg : 0x160 + i < (x86RxSeg.toRegion bytes).bytes.length := by
    rw [toRegion_bytes_eq, hlen]; dsimp [x86TextLen] at hiLen; omega
  have hseg := h _ hmem (Or.inl rfl) (0x160 + i) hiSeg
  have haddr : (x86RxSeg.toRegion bytes).start + BitVec.ofNat 64 (0x160 + i) =
      x86TextBase + BitVec.ofNat 64 i := by
    rw [toRegion_start_eq]
    change 0x201000#64 + BitVec.ofNat 64 (0x160 + i) = 0x201160#64 + BitVec.ofNat 64 i
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  have hbyte : (x86RxSeg.toRegion bytes).bytes[0x160 + i]'hiSeg = text[i]'hi :=
    getElem_of_take_drop_eq hslice hi hiSeg
  rw [haddr, hbyte] at hseg
  exact hseg

private theorem elfCodeLoaded_to_textLoaded {syms} {m : X86.Memory}
    (h : SpecsX86.ElfCodeLoaded
      { cryptoAcidX86Desc.toElfImage cryptoAcidX86Bytes with symbols := syms } m) :
    SpecsX86.CodeBytesLoaded x86TextBase x86TextBytes m :=
  elfCodeLoaded_to_textLoaded_gen x86RxSeg_bytes_len x86TextBytes_len x86RxSeg_text_slice h

/-- `ElfCodeLoaded` depends only on `.rx`/`.ro` permissions, `isLazyFree`, and frozen bytes, so it
    is preserved by `MemMetaEq`. -/
private theorem elfCodeLoaded_memMetaEq {img : AsmCore.Process.ElfImage} {m1 m2 : X86.Memory}
    (h1 : SpecsX86.ElfCodeLoaded img m1) (hm : MemMetaEq m1 m2) :
    SpecsX86.ElfCodeLoaded img m2 := by
  intro reg hreg hperm i hi
  obtain ⟨hp, hlf, hr⟩ := h1 reg hreg hperm i hi
  have hfrz : (m1.perm (reg.start + BitVec.ofNat 64 i)).frozen = true := by
    rw [hp]
    rcases hperm with hrx | hro
    · rw [hrx]; decide
    · rw [hro]; decide
  have hcell : m2.cells (reg.start + BitVec.ofNat 64 i) = m1.cells (reg.start + BitVec.ofNat 64 i) :=
    hm.2 _ hfrz
  exact ⟨(hm.1 _).trans hp,
    by simp only [AsmCore.Mem.isLazyFree, hcell]; exact hlf,
    by simp only [AsmCore.Mem.read8, hcell]; exact hr⟩

/-- `patchRwBytesOnly` never modifies `.rx` or `.ro` segments, so `ElfCodeLoaded` is preserved by
    `patchRwBytesOnlyList`. -/
private theorem patchRwBytesOnlyList_elfCodeLoaded {img : AsmCore.Process.ElfImage}
    {m : X86.Memory} {patches : List (BitVec 64 × List (BitVec 8))}
    (h : SpecsX86.ElfCodeLoaded img m) :
    SpecsX86.ElfCodeLoaded img (patchRwBytesOnlyList m patches) := by
  induction patches generalizing m with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    intro reg hreg hperm i hi
    obtain ⟨hp, hlf, hr⟩ := h reg hreg hperm i hi
    have hnotRw : m.perm (reg.start + BitVec.ofNat 64 i) ≠ some Perm.rw := by
      rw [hp]
      rcases hperm with hrx | hro
      · rw [hrx]; decide
      · rw [hro]; decide
    refine ⟨(patchRwBytesOnly_perm m p.1 p.2 _).trans hp,
      (patchRwBytesOnly_isLazyFree m p.1 p.2 _).trans hlf, ?_⟩
    have hcell := patchRwBytesOnly_nonRw (addr := p.1) (bs := p.2) hnotRw
    simp only [AsmCore.Mem.read8, hcell]
    exact hr

/-! ### Reusable ELF Base Memory & RW Heap Helpers for `TotalOnSecrets` -/

/-- Two half-open byte ranges `[a, a + na)` and `[b, b + nb)` are disjoint mod `2^64`. -/
def rangesDisjoint (a : BitVec 64) (na : Nat) (b : BitVec 64) (nb : Nat) : Prop :=
  ∀ i, i < na → ¬ ((a + BitVec.ofNat 64 i) - b).toNat < nb

private theorem rangesDisjoint_symm {a b : BitVec 64} {na nb : Nat}
    (_ha : na ≤ 2 ^ 64) (hb : nb ≤ 2 ^ 64)
    (h : rangesDisjoint a na b nb) : rangesDisjoint b nb a na := by
  intro j hj hlt
  have haddr : b + BitVec.ofNat 64 j = a + BitVec.ofNat 64 ((b + BitVec.ofNat 64 j) - a).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel]
  have hsub : ((a + BitVec.ofNat 64 ((b + BitVec.ofNat 64 j) - a).toNat) - b).toNat = j := by
    rw [← haddr, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  exact h _ hlt (by rw [hsub]; exact hj)

private def inAnyRange (ranges : List (BitVec 64 × Nat)) (a : BitVec 64) : Bool :=
  ranges.any fun p => decide ((a - p.1).toNat < p.2)

/-- Base x86-64 memory with `crypto_acid_x86.elf`'s `.ro` (`0x200000..0x201000`) and `.rx`
    (`0x201000..0x202000`) pages loaded, plus zero-initialized `.rw` regions for `ranges` outside
    `[0x200000, 0x202000)`. -/
private def mkX86ElfRwMem (ranges : List (BitVec 64 × Nat)) : X86.Memory :=
  ⟨fun a =>
    if hro : (a - 0x200000#64).toNat < 0x1000 then
      some (some (Perm.ro, {}),
        (x86RoSeg.toBytes cryptoAcidX86Bytes)[(a - 0x200000#64).toNat]'(by rw [x86RoSeg_bytes_len]; exact hro))
    else if hrx : (a - 0x201000#64).toNat < 0x1000 then
      some (some (Perm.rx, {}),
        (x86RxSeg.toBytes cryptoAcidX86Bytes)[(a - 0x201000#64).toNat]'(by rw [x86RxSeg_bytes_len]; exact hrx))
    else if inAnyRange ranges a then
      some (some (Perm.rw, {}), 0#8)
    else none⟩

private theorem not_in_elf_to_not_ro_rx {a : BitVec 64}
    (hout : ¬ (0x200000 ≤ a.toNat ∧ a.toNat < 0x202000)) :
    ¬ (a - 0x200000#64).toNat < 0x1000 ∧ ¬ (a - 0x201000#64).toNat < 0x1000 := by
  have ha := a.isLt
  have h1 : (0x200000#64 : BitVec 64).toNat = 0x200000 := by decide
  have h2 : (0x201000#64 : BitVec 64).toNat = 0x201000 := by decide
  constructor
  · intro hlt
    rw [BitVec.toNat_sub, h1] at hlt
    by_cases hge : 0x200000 ≤ a.toNat
    · have : (2 ^ 64 - 0x200000 + a.toNat) % 2 ^ 64 = a.toNat - 0x200000 := by
        have hm : 2 ^ 64 - 0x200000 + a.toNat = (a.toNat - 0x200000) + 2 ^ 64 := by omega
        rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hlt; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hlt; omega
  · intro hlt
    rw [BitVec.toNat_sub, h2] at hlt
    by_cases hge : 0x201000 ≤ a.toNat
    · have : (2 ^ 64 - 0x201000 + a.toNat) % 2 ^ 64 = a.toNat - 0x201000 := by
        have hm : 2 ^ 64 - 0x201000 + a.toNat = (a.toNat - 0x201000) + 2 ^ 64 := by omega
        rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hlt; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hlt; omega

private theorem mkX86ElfRwMem_userVa {ranges : List (BitVec 64 × Nat)}
    (hr : ∀ p ∈ ranges, p.1.toNat + p.2 ≤ X86_USER_VA_LIMIT.toNat) :
    SpecsX86.UserVaMapped (mkX86ElfRwMem ranges) := by
  intro a ha
  simp only [mkX86ElfRwMem, AsmCore.Mem.perm] at ha
  have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
  have haLt := a.isLt
  by_cases hro : (a - 0x200000#64).toNat < 0x1000
  · have h1 : (0x200000#64 : BitVec 64).toNat = 0x200000 := by decide
    rw [BitVec.toNat_sub, h1] at hro
    by_cases hge : 0x200000 ≤ a.toNat
    · have : (2 ^ 64 - 0x200000 + a.toNat) % 2 ^ 64 = a.toNat - 0x200000 := by
        have hm : 2 ^ 64 - 0x200000 + a.toNat = (a.toNat - 0x200000) + 2 ^ 64 := by omega
        rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hro; exact BitVec.lt_def.mpr (by omega)
    · rw [Nat.mod_eq_of_lt (by omega)] at hro; omega
  · by_cases hrx : (a - 0x201000#64).toNat < 0x1000
    · have h2 : (0x201000#64 : BitVec 64).toNat = 0x201000 := by decide
      rw [BitVec.toNat_sub, h2] at hrx
      by_cases hge : 0x201000 ≤ a.toNat
      · have : (2 ^ 64 - 0x201000 + a.toNat) % 2 ^ 64 = a.toNat - 0x201000 := by
          have hm : 2 ^ 64 - 0x201000 + a.toNat = (a.toNat - 0x201000) + 2 ^ 64 := by omega
          rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hrx; exact BitVec.lt_def.mpr (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hrx; omega
    · simp only [hro, hrx, ↓reduceDIte] at ha
      cases hin : inAnyRange ranges a with
      | false => simp [hin] at ha
      | true =>
        simp only [inAnyRange, List.any_eq_true, decide_eq_true_eq] at hin
        obtain ⟨⟨b, n⟩, hmem, hlt⟩ := hin
        dsimp only at hlt
        have hbn : b.toNat + n ≤ X86_USER_VA_LIMIT.toNat := hr (b, n) hmem
        have hbLt := b.isLt
        rw [BitVec.toNat_sub] at hlt
        by_cases hge : b.toNat ≤ a.toNat
        · have : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
            have hm : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
            rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this] at hlt; exact BitVec.lt_def.mpr (by omega)
        · rw [Nat.mod_eq_of_lt (by omega)] at hlt; omega

private theorem mkX86ElfRwMem_elfCodeLoaded {syms} (ranges : List (BitVec 64 × Nat)) :
    SpecsX86.ElfCodeLoaded
      { cryptoAcidX86Desc.toElfImage cryptoAcidX86Bytes with symbols := syms }
      (mkX86ElfRwMem ranges) := by
  intro reg hreg _ i hi
  simp only [cryptoAcidX86Desc, FastElfDesc.toElfImage, List.map, List.mem_cons,
    List.not_mem_nil, or_false] at hreg
  rcases hreg with rfl | rfl
  · have hi4k : i < 0x1000 := by simpa [FastSegDesc.toRegion, x86RoSeg_bytes_len] using hi
    have hsub : ((0x200000#64 + BitVec.ofNat 64 i) - 0x200000#64).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hro : ((0x200000#64 + BitVec.ofNat 64 i) - 0x200000#64).toNat < 0x1000 := by rw [hsub]; exact hi4k
    simp only [FastSegDesc.toRegion, x86RoSeg, AsmCore.Mem.perm, AsmCore.Mem.isLazyFree,
      AsmCore.Mem.read8, mkX86ElfRwMem, hro, ↓reduceDIte]
    exact ⟨trivial, trivial, by congr 1⟩
  · have hi4k : i < 0x1000 := by simpa [FastSegDesc.toRegion, x86RxSeg_bytes_len] using hi
    have hsubRx : ((0x201000#64 + BitVec.ofNat 64 i) - 0x201000#64).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hrx : ((0x201000#64 + BitVec.ofNat 64 i) - 0x201000#64).toNat < 0x1000 := by rw [hsubRx]; exact hi4k
    have hnotRo : ¬ ((0x201000#64 + BitVec.ofNat 64 i) - 0x200000#64).toNat < 0x1000 := by
      have h1 : (0x201000#64 + BitVec.ofNat 64 i) - 0x200000#64 = 0x1000#64 + BitVec.ofNat 64 i := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_comm 0x201000#64, BitVec.add_assoc,
          ← BitVec.sub_eq_add_neg, BitVec.add_comm]; rfl
      have h2 : (0x1000#64 : BitVec 64).toNat = 0x1000 := by decide
      rw [h1, BitVec.toNat_add, h2, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [FastSegDesc.toRegion, x86RxSeg, AsmCore.Mem.perm, AsmCore.Mem.isLazyFree,
      AsmCore.Mem.read8, mkX86ElfRwMem, hnotRo, hrx, ↓reduceDIte]
    exact ⟨trivial, trivial, by congr 1⟩

private theorem mkX86ElfRwMem_rw_at {ranges : List (BitVec 64 × Nat)} {a : BitVec 64}
    (hout : ¬ (0x200000 ≤ a.toNat ∧ a.toNat < 0x202000))
    (hin : inAnyRange ranges a = true) :
    (mkX86ElfRwMem ranges).perm a = some Perm.rw ∧
    (mkX86ElfRwMem ranges).isLazyFree a = false := by
  obtain ⟨hn1, hn2⟩ := not_in_elf_to_not_ro_rx hout
  simp only [AsmCore.Mem.perm, AsmCore.Mem.isLazyFree, mkX86ElfRwMem, hn1, hn2, hin,
    ↓reduceDIte, ↓reduceIte]
  exact ⟨trivial, trivial⟩

/-- Canonical RW-only `SpecsX86.Heap` for `(addr ↦ₛ bs)`. -/
private def x86RwHeap (addr : BitVec 64) (bs : List (BitVec 8)) : SpecsX86.Heap :=
  ofGroundHeap
    { phys := fun a =>
        if hlt : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'hlt)) else none }

private theorem specsHeap_disjoint_empty_left (h : SpecsX86.Heap) :
    SpecsX86.Heap.empty.Disjoint h :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   fun _ _ _ _ hh => by rcases hh with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0⟩

private theorem specsHeap_disjoint_empty_right (h : SpecsX86.Heap) :
    h.Disjoint SpecsX86.Heap.empty :=
  ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
   fun _ _ _ _ hh => by rcases hh with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0⟩

private theorem specsHeap_union_empty_left (h : SpecsX86.Heap) :
    SpecsX86.Heap.empty.union h = h := by
  cases h; rfl

private theorem specsHeap_union_empty_right (h : SpecsX86.Heap) :
    h.union SpecsX86.Heap.empty = h := by
  cases h with
  | mk p a f =>
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
    congr 1
    · funext x; cases p x <;> rfl
    · funext γ; cases a γ <;> rfl
    · funext γ k; cases f γ k <;> rfl

private theorem specsHeap_disjoint_symm {h1 h2 : SpecsX86.Heap} (hd : h1.Disjoint h2) :
    h2.Disjoint h1 :=
  ⟨fun a => by
    rcases hd.1 a with h | h | ⟨v, h1a, h2a⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨v, h2a, h1a⟩),
   fun γ => (hd.2.1 γ).symm,
   fun γ k => (hd.2.2.1 γ k).symm,
   fun γ m k v h => hd.2.2.2 γ m k v h.symm⟩

private theorem specsHeap_disjoint_union_right {a b c : SpecsX86.Heap}
    (hab : a.Disjoint b) (hac : a.Disjoint c) : a.Disjoint (b.union c) := by
  refine ⟨fun x => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
  · rcases hab.1 x with h1 | h1 | ⟨v, ha, hb⟩
    · exact Or.inl h1
    · rcases hac.1 x with h2 | h2 | ⟨v, ha, hc⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl (by simp [SpecsX86.Heap.union, h1, h2]))
      · exact Or.inr (Or.inr ⟨v, ha, by simp [SpecsX86.Heap.union, h1, hc]⟩)
    · exact Or.inr (Or.inr ⟨v, ha, by simp [SpecsX86.Heap.union, hb]⟩)
  · rcases hab.2.1 γ with h1 | h1
    · exact Or.inl h1
    · rcases hac.2.1 γ with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by simp [SpecsX86.Heap.union, h1, h2])
  · rcases hab.2.2.1 γ k with h1 | h1
    · exact Or.inl h1
    · rcases hac.2.2.1 γ k with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by simp [SpecsX86.Heap.union, h1, h2])
  · rcases h with ⟨ha, hbc⟩ | ⟨hbc, ha⟩
    · simp only [SpecsX86.Heap.union] at hbc
      cases hbf : b.frag γ k with
      | some v1 => rw [hbf] at hbc; cases hbc; exact hab.2.2.2 γ m k v (Or.inl ⟨ha, hbf⟩)
      | none => rw [hbf] at hbc; exact hac.2.2.2 γ m k v (Or.inl ⟨ha, hbc⟩)
    · simp only [SpecsX86.Heap.union] at hbc
      cases hba : b.auth γ with
      | some m1 => rw [hba] at hbc; cases hbc; exact hab.2.2.2 γ m k v (Or.inr ⟨hba, ha⟩)
      | none => rw [hba] at hbc; exact hac.2.2.2 γ m k v (Or.inr ⟨hbc, ha⟩)

private theorem specsHeap_matches_union {h1 h2 : SpecsX86.Heap} {m : X86.Memory}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches m) (hm2 : h2.Matches m) :
    (h1.union h2).Matches m := by
  refine ⟨fun a c hc => ?_, ?_, ?_, ?_⟩
  · simp only [SpecsX86.Heap.union] at hc
    cases h1a : h1.phys a with
    | some c1 => rw [h1a] at hc; cases hc; exact hm1.1 a c h1a
    | none => rw [h1a] at hc; exact hm2.1 a c hc
  · obtain ⟨b1, hb1⟩ := hm1.2.1; obtain ⟨b2, hb2⟩ := hm2.2.1
    refine ⟨max b1 b2, fun γ hγ => ?_⟩
    have h1g := hb1 γ (Nat.le_trans (Nat.le_max_left _ _) hγ)
    have h2g := hb2 γ (Nat.le_trans (Nat.le_max_right _ _) hγ)
    exact ⟨by simp [SpecsX86.Heap.union, h1g.1, h2g.1],
      fun k => by simp [SpecsX86.Heap.union, h1g.2 k, h2g.2 k]⟩
  · intro γ; obtain ⟨k1, hk1⟩ := hm1.2.2.1 γ; obtain ⟨k2, hk2⟩ := hm2.2.2.1 γ
    refine ⟨max k1 k2, fun k hk => ?_⟩
    simp [SpecsX86.Heap.union, hk1 k (Nat.le_trans (Nat.le_max_left _ _) hk),
      hk2 k (Nat.le_trans (Nat.le_max_right _ _) hk)]
  · intro γ m0 k v ha hf
    simp only [SpecsX86.Heap.union] at ha hf
    cases h1a : h1.auth γ with
    | some m1 =>
      rw [h1a] at ha; cases ha
      cases h1f : h1.frag γ k with
      | some v1 => rw [h1f] at hf; cases hf; exact hm1.2.2.2 γ m0 k v h1a h1f
      | none => rw [h1f] at hf; exact hd.2.2.2 γ m0 k v (Or.inl ⟨h1a, hf⟩)
    | none =>
      rw [h1a] at ha
      cases h1f : h1.frag γ k with
      | some v1 => rw [h1f] at hf; cases hf; exact hd.2.2.2 γ m0 k v (Or.inr ⟨ha, h1f⟩)
      | none => rw [h1f] at hf; exact hm2.2.2.2 γ m0 k v ha hf

private theorem x86RwHeap_matches {m : X86.Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrw : ∀ a, (a - addr).toNat < bs.length →
      m.perm a = some Perm.rw ∧ m.isLazyFree a = false)
    (hread : ∀ a (hlt : (a - addr).toNat < bs.length), m.read8 a = bs[(a - addr).toNat]'hlt) :
    (x86RwHeap addr bs).Matches m := by
  refine ⟨fun a c hc => ?_,
    ⟨⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ => ⟨0, fun _ _ => rfl⟩,
     fun _ _ _ _ h _ => nomatch h⟩⟩
  simp only [x86RwHeap, ofGroundHeap] at hc
  split at hc
  · rename_i hlt
    simp only [Option.map_some, ofGroundCell, Option.some.injEq] at hc
    subst hc
    obtain ⟨hp, hlf⟩ := hrw a hlt
    have hmr : m.metaReadable a = true := by
      simp only [AsmCore.Mem.metaReadable]
      cases hcell : m.cells a with
      | none => simp [AsmCore.Mem.perm, hcell] at hp
      | some p =>
        cases p with
        | mk om b =>
          cases om with
          | none => simp [AsmCore.Mem.perm, hcell] at hp
          | some pv =>
            cases pv with
            | mk pm v =>
              simp only [AsmCore.Mem.isLazyFree, hcell] at hlf
              change !v.lazyFree = true; simp [hlf]
    exact ⟨hread a hlt, hp, hmr⟩
  · simp at hc

private theorem x86RwHeap_disjoint {a b : BitVec 64} {ba bb : List (BitVec 8)}
    (hd : rangesDisjoint a ba.length b bb.length) :
    (x86RwHeap a ba).Disjoint (x86RwHeap b bb) := by
  refine ⟨fun x => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩
  by_cases ha : (x - a).toNat < ba.length
  · right; left
    have hx : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hnb : ¬ (x - b).toNat < bb.length := by rw [← hx]; exact hd (x - a).toNat ha
    simp only [x86RwHeap, ofGroundHeap, hnb, ↓reduceDIte, Option.map_none]
  · left; simp only [x86RwHeap, ofGroundHeap, ha, ↓reduceDIte, Option.map_none]

private theorem x86RwHeap_holds_pointsTo64 (addr v : BitVec 64) :
    (addr ↦₆₄ v).holds (x86RwHeap addr (AsmCore.leBytes64 v)) := by
  have h0 := pointsToBytes_holds_of_rw_map addr (AsmCore.leBytes64 v) (by simp [AsmCore.leBytes64])
  have heq : (addr ↦₆₄ v) = (addr ↦ₛ AsmCore.leBytes64 v) := by
    have ha0 : addr + 0#64 = addr := BitVec.add_zero addr
    have ha2 : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : addr + 3#64 + 1#64 = addr + 4#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : addr + 4#64 + 1#64 = addr + 5#64 := by rw [BitVec.add_assoc]; rfl
    have ha6 : addr + 5#64 + 1#64 = addr + 6#64 := by rw [BitVec.add_assoc]; rfl
    have ha7 : addr + 6#64 + 1#64 = addr + 7#64 := by rw [BitVec.add_assoc]; rfl
    have hemp : ∀ P : SpecsX86.SepProp, (P ∗ SpecsX86.emp) = P := by
      intro P; apply SpecsX86.SepProp.ext; funext hx; apply propext
      constructor
      · rintro ⟨h1, h2, _, rfl, hp, rfl⟩; rwa [specsHeap_union_empty_right]
      · intro hp; exact ⟨hx, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right hx,
          (specsHeap_union_empty_right hx).symm, hp, rfl⟩
    simp only [SpecsX86.pointsTo64, SpecsX86.pointsToBytes, AsmCore.leBytes64,
      ha0, ha2, ha3, ha4, ha5, ha6, ha7, hemp]
  rw [heq]; exact h0

private theorem pointsToBytes_holds_iff_x86RwHeap {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64) {h : SpecsX86.Heap} (hh : (addr ↦ₛ bs).holds h) :
    h = x86RwHeap addr bs := by
  induction bs generalizing addr h with
  | nil =>
    subst hh
    simp only [x86RwHeap, ofGroundHeap, SpecsX86.Heap.empty, List.length_nil,
      Nat.not_lt_zero, ↓reduceDIte, Option.map_none]
  | cons b rest ih =>
    rcases hh with ⟨h1, h2, _, rfl, h1s, h2s⟩
    subst h1s
    have hlen' : rest.length ≤ 2 ^ 64 := by simp at hlen; omega
    have h2eq := ih hlen' h2s
    subst h2eq
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.singleton, x86RwHeap, ofGroundHeap]
    congr 1; funext a
    by_cases ha : a = addr
    · subst ha
      have hlt0 : (a - a).toNat < (b :: rest).length := by simp
      simp only [beq_self_eq_true, ↓reduceIte, hlt0, ↓reduceDIte, Option.map_some, ofGroundCell]
      congr 2; simp
    · have hne : (a == addr) = false := beq_false_of_ne ha
      have hpos : 0 < (a - addr).toNat := by
        by_cases h0 : (a - addr).toNat = 0
        · have hsub0 : a - addr = 0#64 := BitVec.eq_of_toNat_eq h0
          have heq : a = addr := by rw [← BitVec.sub_add_cancel a addr, hsub0, BitVec.zero_add]
          exact absurd heq ha
        · omega
      have hsub : (a - (addr + 1#64)).toNat = (a - addr).toNat - 1 := by
        have h1 : a - (addr + 1#64) = (a - addr) - 1#64 := by
          rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
            BitVec.neg_add, BitVec.sub_eq_add_neg (-addr), ← BitVec.add_assoc]
        have hle1 : (1#64 : BitVec 64) ≤ a - addr :=
          BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ (a - addr).toNat by
            have h1n : (1#64 : BitVec 64).toNat = 1 := rfl; omega)
        rw [h1, BitVec.toNat_sub_of_le hle1]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : (a - (addr + 1#64)).toNat < rest.length
      · have hlt' : (a - addr).toNat < (b :: rest).length := by
          rw [hsub] at hlt; simp only [List.length_cons]; omega
        simp only [hlt, hlt', ↓reduceDIte, Option.map_some, ofGroundCell]
        congr 2
        have hidx : (a - addr).toNat = (a - (addr + 1#64)).toNat + 1 := by omega
        simp [hidx]
      · have hlt' : ¬ (a - addr).toNat < (b :: rest).length := by
          rw [hsub] at hlt; simp only [List.length_cons]; omega
        simp only [hlt, hlt', ↓reduceDIte, Option.map_none]

private theorem x86RwHeap_disjoint_same_len {a : BitVec 64} {b1 b2 : List (BitVec 8)}
    {hR : SpecsX86.Heap} (hlen : b2.length = b1.length)
    (hd : (x86RwHeap a b1).Disjoint hR) :
    (x86RwHeap a b2).Disjoint hR := by
  refine ⟨fun x => ?_, hd.2.1, hd.2.2.1, hd.2.2.2⟩
  rcases hd.1 x with h | h | ⟨_, h1, _⟩
  · left; simp only [x86RwHeap, ofGroundHeap, hlen] at h ⊢; split at h <;> simp_all
  · exact Or.inr (Or.inl h)
  · simp only [x86RwHeap, ofGroundHeap] at h1; split at h1 <;> simp [ofGroundCell] at h1

private theorem x86RwHeap_matches_rw_at {m : X86.Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hm : (x86RwHeap addr bs).Matches m) {a : BitVec 64} (hlt : (a - addr).toNat < bs.length) :
    m.perm a = some Perm.rw ∧ m.isLazyFree a = false := by
  have hc := hm.1 a (.rw (bs[(a - addr).toNat]'hlt))
    (by simp only [x86RwHeap, ofGroundHeap, hlt, ↓reduceDIte, Option.map_some, ofGroundCell])
  have hlf : m.isLazyFree a = false := by
    have hmr := hc.2.2
    simp only [AsmCore.Mem.metaReadable] at hmr
    simp only [AsmCore.Mem.isLazyFree]
    cases hcell : m.cells a with
    | none => rfl
    | some q =>
      cases q with
      | mk om _ =>
        cases om with
        | none => rfl
        | some pv =>
          cases pv with
          | mk pm v =>
            simp only [hcell] at hmr
            cases hv : v.lazyFree with
            | false => exact hv
            | true => change (!v.lazyFree) = true at hmr; simp [hv] at hmr
  exact ⟨hc.2.1, hlf⟩

private theorem patchRwBytesOnly_x86RwHeap_self {m : X86.Memory} {addr : BitVec 64}
    {bs : List (BitVec 8)}
    (hrw : ∀ a, (a - addr).toNat < bs.length →
      m.perm a = some Perm.rw ∧ m.isLazyFree a = false) :
    (x86RwHeap addr bs).Matches (patchRwBytesOnly m addr bs) :=
  x86RwHeap_matches
    (fun a hlt => by rw [patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]; exact hrw a hlt)
    (fun a hlt => patchRwBytesOnly_read8_self hlt (hrw a hlt).1 (hrw a hlt).2)

private theorem patchRwBytesOnly_x86RwHeap_other {m : X86.Memory} {a b : BitVec 64}
    {ba bb : List (BitVec 8)} (hm : (x86RwHeap a ba).Matches m)
    (hd : rangesDisjoint b bb.length a ba.length) :
    (x86RwHeap a ba).Matches (patchRwBytesOnly m b bb) := by
  refine patchRwBytesOnly_matches_of_disjoint hm fun x hlt => ?_
  have hx : b + BitVec.ofNat 64 (x - b).toNat = x := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hna : ¬ (x - a).toNat < ba.length := by rw [← hx]; exact hd (x - b).toNat hlt
  simp only [x86RwHeap, ofGroundHeap, hna, ↓reduceDIte, Option.map_none]

private theorem sep_pure_left_x86 {P : Prop} {Q : SpecsX86.SepProp} {h : SpecsX86.Heap} (hp : P) :
    ((⌜P⌝ : SpecsX86.SepProp) ∗ Q).holds h ↔ Q.holds h := by
  constructor
  · rintro ⟨_, h2, _, rfl, ⟨rfl, _⟩, hq⟩; rwa [specsHeap_union_empty_left]
  · intro hq
    exact ⟨SpecsX86.Heap.empty, h, specsHeap_disjoint_empty_left h,
      (specsHeap_union_empty_left h).symm, ⟨rfl, hp⟩, hq⟩

private theorem matches_union_left_x86 {h1 h2 : SpecsX86.Heap} {m : X86.Memory}
    (hd : h1.Disjoint h2) (hm : (h1.union h2).Matches m) : h1.Matches m := by
  have h := AtomSep.GroundHeap.matches_union_left (toGroundHeap_disjoint hd)
    (by rw [← toGroundHeap_union]; exact toGroundHeap_matches hm)
  simpa [ofGroundHeap_toGroundHeap] using ofGroundHeap_matches h

private theorem matches_union_right_x86 {h1 h2 : SpecsX86.Heap} {m : X86.Memory}
    (hd : h1.Disjoint h2) (hm : (h1.union h2).Matches m) : h2.Matches m := by
  have h := AtomSep.GroundHeap.matches_union_right (toGroundHeap_disjoint hd)
    (by rw [← toGroundHeap_union]; exact toGroundHeap_matches hm)
  simpa [ofGroundHeap_toGroundHeap] using ofGroundHeap_matches h

private theorem specsHeap_disjoint_rw_union_fst {a : BitVec 64} {bs : List (BitVec 8)}
    {h1 h3 : SpecsX86.Heap} (hd : h1.Disjoint ((x86RwHeap a bs).union h3)) :
    h1.Disjoint (x86RwHeap a bs) :=
  specsHeap_disjoint_symm (by
    refine ⟨fun x => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ hc => ?_⟩
    · rcases hd.1 x with h | h | ⟨v, hr, hu⟩
      · exact Or.inr (Or.inl h)
      · simp only [SpecsX86.Heap.union] at h
        cases hb : (x86RwHeap a bs).phys x with
        | none => exact Or.inl rfl
        | some _ => rw [hb] at h; cases h
      · simp only [SpecsX86.Heap.union] at hu
        cases hb : (x86RwHeap a bs).phys x with
        | none => exact Or.inl rfl
        | some _ => rw [hb] at hu; cases hu; exact Or.inr (Or.inr ⟨v, rfl, hr⟩)
    · rcases hc with ⟨h0, _⟩ | ⟨_, h0⟩ <;> simp [x86RwHeap, ofGroundHeap] at h0)

private theorem specsHeap_disjoint_rw_union_snd {a : BitVec 64} {bs : List (BitVec 8)}
    {h1 h3 : SpecsX86.Heap} (hd : h1.Disjoint ((x86RwHeap a bs).union h3)) :
    h1.Disjoint h3 := by
  refine ⟨fun x => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hc => ?_⟩
  · rcases hd.1 x with h | h | ⟨v, hr, hu⟩
    · exact Or.inl h
    · simp only [SpecsX86.Heap.union] at h
      cases hb : (x86RwHeap a bs).phys x with
      | none => rw [hb] at h; exact Or.inr (Or.inl h)
      | some _ => rw [hb] at h; cases h
    · simp only [SpecsX86.Heap.union] at hu
      cases hb : (x86RwHeap a bs).phys x with
      | none => rw [hb] at hu; exact Or.inr (Or.inr ⟨v, hr, hu⟩)
      | some _ =>
        rw [hb] at hu; cases hu
        simp only [x86RwHeap, ofGroundHeap] at hb; split at hb <;> simp [ofGroundCell] at hb
  · rcases hd.2.1 γ with h | h
    · exact Or.inl h
    · right; simpa [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap] using h
  · rcases hd.2.2.1 γ k with h | h
    · exact Or.inl h
    · right; simpa [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap] using h
  · rcases hc with ⟨ha, hf⟩ | ⟨ha, hf⟩
    · exact hd.2.2.2 γ m k v (Or.inl ⟨ha, by simp [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap, hf]⟩)
    · exact hd.2.2.2 γ m k v (Or.inr ⟨by simp [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap, ha], hf⟩)

private theorem patchRwBytesOnly_matches_of_rwDisjoint {m : X86.Memory} {h : SpecsX86.Heap}
    {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hm : h.Matches m) (hd : (x86RwHeap addr bs1).Disjoint h) (hlen : bs2.length = bs1.length) :
    h.Matches (patchRwBytesOnly m addr bs2) := by
  refine patchRwBytesOnly_matches_of_disjoint hm fun a hlt => ?_
  have hlt1 : (a - addr).toNat < bs1.length := hlen ▸ hlt
  rcases hd.1 a with h0 | h0 | ⟨_, hb, _⟩
  · simp only [x86RwHeap, ofGroundHeap, hlt1, ↓reduceDIte, Option.map_some] at h0; cases h0
  · exact h0
  · simp only [x86RwHeap, ofGroundHeap, hlt1, ↓reduceDIte, Option.map_some, ofGroundCell] at hb; cases hb

/-! ## 2. Shared Pure Cryptographic Specifications -/

/-- 32-bit left rotation by `n` bits (`0 < n < 32`). -/
def rotl32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- RFC 8439 §2.1 ChaCha20 quarter round on four 32-bit words `(a, b, c, d)`. -/
def chacha20QuarterRound (a b c d : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b; let d1 := rotl32 (d ^^^ a1) 16
  let c1 := c + d1; let b1 := rotl32 (b ^^^ c1) 12
  let a2 := a1 + b1; let d2 := rotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2; let b2 := rotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- RFC 8439 §2.1.1 official ChaCha20 quarter-round test vector. -/
theorem chacha20QuarterRound_rfc8439_vector :
    chacha20QuarterRound 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 =
      (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  decide

/-- Pack four 32-bit words into 16 little-endian bytes. -/
def pack4u32 (a b c d : BitVec 32) : List (BitVec 8) :=
  leBytes32 a ++ leBytes32 b ++ leBytes32 c ++ leBytes32 d

private theorem pack4u32_len (a b c d : BitVec 32) : (pack4u32 a b c d).length = 16 := by
  simp [pack4u32, leBytes32]

/-- Bytewise XOR of two equal-length byte lists. -/
def xorBytes : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x ^^^ y) :: xorBytes xs ys

/-- `xorBytes` preserves length when both inputs have equal length. -/
theorem xorBytes_length (xs ys : List (BitVec 8)) (h : xs.length = ys.length) :
    (xorBytes xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [xorBytes]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp [xorBytes, ih ys (by simpa using h)]

/-! ## 3. Generic x86-64 Traced Step Combinators -/

section X86Steps
open scoped _root_.X86.SepNotation

private theorem agreeExcept_readReg64 {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (r : Reg64) :
    rb2.readReg64 r = rb1.readReg64 r :=
  (h.1 r (by cases r <;> rfl)).symm

private theorem agreeExcept_readReg8 {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (r : Reg8) :
    rb2.readReg8 r = rb1.readReg8 r := by
  simp only [X86Regs.readReg8, show rb2.regs.get r.toReg64 = rb1.regs.get r.toReg64 from
    agreeExcept_readReg64 h r.toReg64]

private theorem agreeExcept_df {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) :
    rb2.rflags.df = rb1.rflags.df :=
  h.2.2.1.2.2.2.2.2.2.symm

private theorem agreeExcept_zf {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (hzf : uf.zf = false) :
    rb2.rflags.zf = rb1.rflags.zf :=
  (h.2.2.1.2.2.2.1 hzf).symm

private theorem agreeExcept_mxcsr {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) :
    rb2.mxcsr = rb1.mxcsr :=
  h.2.2.2.1

private theorem reg64_write_eq (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by
  cases r <;> rfl

private theorem reg64_write_ne (rb : X86Regs) {r dst : Reg64} (v : BitVec 64) (h : r ≠ dst) :
    (rb.writeReg64 dst v).readReg64 r = rb.readReg64 r := by
  cases r <;> cases dst <;> first | exact absurd rfl h | rfl

private theorem reg64_of_state {s : X86.State} {rb : X86Regs}
    (hRb : X86Regs.ofState s = rb) (r : Reg64) :
    s.readReg64 r = rb.readReg64 r := by
  have := congrArg (fun x => x.readReg64 r) hRb
  simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using this

private theorem rflags_of_state {s : X86.State} {rb : X86Regs}
    (hRb : X86Regs.ofState s = rb) : s.rflags = rb.rflags := by
  have := congrArg X86Regs.rflags hRb
  simpa [X86Regs.ofState] using this

/-- Traced `mov dst64, src64` step inside `codeAt x86TextBase x86TextBytes`. -/
private theorem step_mov64_reg_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst src : Reg64} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.mov .Q64 (.reg dst) (.reg src), len))
    (hcont : X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
      (X86.codeAt x86TextBase x86TextBytes ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 src)) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb.writeReg64 dst (rb.readReg64 src))
    (uf := RFlagsMask.none) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hsrc := reg64_of_state hRb src
      have hexec : X86.execInstPure (.mov .Q64 (.reg dst) (.reg src)) len s =
          EvalResult.pure ((s.writeReg64 dst (rb.readReg64 src)).setRip
            (x86TextBase + BitVec.ofNat 64 (off + len))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp [X86.readOperand, X86.writeRmOperand,
          CpuState.readRegSize, CpuState.writeRegSize, hsrc, hRip, hpc]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      · rw [hexec]; exact hRun
      · rw [hexec]; rfl
      · rw [hexec]; subst hRb; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [X86.rmWriteEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont

/-- Traced `mov dst32, src32` (zero-extending low 32 bits) inside `codeAt x86TextBase x86TextBytes`. -/
private theorem step_mov32_reg_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst src : Reg64} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.mov .D32 (.reg dst) (.reg src), len))
    (hcont : X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
      (X86.codeAt x86TextBase x86TextBytes ∗
        X86.regsOwn (rb.writeReg64 dst ((rb.readReg64 src).truncate 32 |>.zeroExtend 64)) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb.writeReg64 dst ((rb.readReg64 src).truncate 32 |>.zeroExtend 64))
    (uf := RFlagsMask.none) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hsrc : s.regs.get src = rb.readReg64 src := reg64_of_state hRb src
      have htrunc : ((rb.readReg64 src).truncate 32 |>.zeroExtend 64).truncate 32 =
          (rb.readReg64 src).truncate 32 := by ext i hi; simp
      have hexec : X86.execInstPure (.mov .D32 (.reg dst) (.reg src)) len s =
          EvalResult.pure ((s.writeReg64 dst ((rb.readReg64 src).truncate 32 |>.zeroExtend 64)).setRip
            (x86TextBase + BitVec.ofNat 64 (off + len))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.readOperand, X86.writeRmOperand,
          CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg32, CpuState.writeReg32,
          CpuState.writeReg64, hsrc, htrunc, hRip, hpc, EvalResult.pure]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      · rw [hexec]; exact hRun
      · rw [hexec]; rfl
      · rw [hexec]; subst hRb; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [X86.rmWriteEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont

/-- Traced `xor r32, r32` (self-zeroing 32-bit register, zero-extended to 64 bits). -/
private theorem step_xor32_self_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {r : Reg64} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.alu .xor .D32 (.reg r) (.reg r), len))
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = (rb.writeReg64 r 0#64).readReg64 r') →
      rbFinal.rflags.df = rb.rflags.df →
      rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let f' : RFlags := RFlags.mk false true false true false false rb.rflags.df
  let r0 := rb.writeReg64 r 0#64
  let rb' : X86Regs := { r0 with rflags := f' }
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := { af := true }) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hfl := rflags_of_state hRb
      have hexec : X86.execInstPure (.alu .xor .D32 (.reg r) (.reg r)) len s =
          { state := (((s.writeReg64 r 0#64).setRFlags f').setRip
              (x86TextBase + BitVec.ofNat 64 (off + len))),
            undefFlags := { af := true } } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize,
          CpuState.readReg32, CpuState.writeReg32, X86.opSizeMask,
          hfl, hRip, hpc, BitVec.xor_self, BitVec.zero_and,
          f', CpuState.setRFlags, CpuState.setRip, CpuState.writeReg64]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      · rw [hexec]; exact hRun
      · rw [hexec]; rfl
      · rw [hexec]; subst hRb; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]
      · rw [hexec]
      · dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', r0, X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by simpa [rb', f'] using agreeExcept_df hag)
        (by simpa [rb', r0, X86Regs.writeReg64] using agreeExcept_mxcsr hag)

/-- Traced `test r64, r64` setting `zf = (rb.readReg64 r == 0#64)`. -/
private theorem step_test64_self_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {r : Reg64} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.test .Q64 (.reg r) (.reg r), len))
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = rb.readReg64 r') →
      rbFinal.rflags.zf = (rb.readReg64 r == 0#64) →
      rbFinal.rflags.df = rb.rflags.df →
      rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let v := rb.readReg64 r
  let f' : RFlags := RFlags.mk false (parity8 (v.truncate 8)) false (v == 0#64) (v.getLsbD 63) false rb.rflags.df
  let rb' : X86Regs := { rb with rflags := f' }
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := { af := true }) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hr := reg64_of_state hRb r
      have hfl := rflags_of_state hRb
      have hexec : X86.execInstPure (.test .Q64 (.reg r) (.reg r)) len s =
          { state := (s.setRFlags f').setRip (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := { af := true } } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalTest, X86.readRmOperand,
          X86.readOperand, CpuState.readRegSize, X86.opSizeMask, X86.computeLogicFlags,
          hr, hfl, hRip, hpc, BitVec.and_self, f', v]
        have hm : ∀ x : BitVec 64, x &&& 0xffffffffffffffff#64 = x := fun x => BitVec.and_allOnes
        simp only [hm]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      · rw [hexec]; exact hRun
      · rw [hexec]; rfl
      · rw [hexec]; subst hRb; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]
      · rw [hexec]
      · dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [X86.opReadEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by simpa [rb', f', v] using agreeExcept_zf hag rfl)
        (by simpa [rb', f'] using agreeExcept_df hag)
        (by simpa [rb'] using agreeExcept_mxcsr hag)

/-- Traced `jccRel cc disp` step inside `codeAt x86TextBase x86TextBytes`, emitting
    `[.pc pc, .branch (evalCond cc rb.rflags)]`. -/
private theorem step_jcc_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {cc : _root_.X86.CondCode} {disp nextPc : BitVec 64}
    {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) = some (.jccRel cc disp, len))
    (hnext : (if evalCond cc rb.rflags then
        (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len + disp
      else (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len) = nextPc)
    (hcont : X86.ReachesEff Program.noSyscalls onExit nextPc
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off),
          .branch (evalCond cc rb.rflags)]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := nextPc) (rb' := rb) (uf := RFlagsMask.none)
    (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off), .branch (evalCond cc rb.rflags)])
    (fun s hRun hRip hRb => by
      have hfl := rflags_of_state hRb
      have hexec : X86.execInstPure (.jccRel cc disp) len s = EvalResult.pure (s.setRip nextPc) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [hfl, hRip, hnext]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      · rw [hexec]; exact hRun
      · rw [hexec]; rfl
      · rw [hexec]; subst hRb; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [hfl, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont

end X86Steps

/-! ## 4. Real Compiled `ct_shl_public_count` (`0x201250`, 4 insns, `.nonDit [clWord]`) -/

private theorem dec_x86_shl_0 :
    X86.decode ((x86TextBytes.drop 0xf0).take 3) = some (.mov .Q64 (.reg .rax) (.reg .rdi), 3) := by
  decide +kernel

private theorem dec_x86_shl_3 :
    X86.decode ((x86TextBytes.drop 0xf3).take 2) = some (.mov .D32 (.reg .rcx) (.reg .rsi), 2) := by
  decide +kernel

private theorem dec_x86_shl_5 :
    X86.decode ((x86TextBytes.drop 0xf5).take 3) = some (.shift .shl .Q64 (.reg .rax) .cl, 3) := by
  decide +kernel

private theorem slice_x86_shl_8 :
    (x86TextBytes.drop 0xf8).take 1 = [0xC3#8] := by
  decide +kernel

/-- SysV AMD64 `FnEncoding` for `ct_shl_public_count(uint64_t secret_val, uint32_t pub_shift)`:
    public shift count in `rsi` (zero-extended 32-bit), secret limb in `rdi`, result in `rax`. -/
def x86ShlEnc :
    FnEncoding Unit (BitVec 32) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout rsp _ _ :=
    rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat ∧
    (∀ i, i < 8 → ¬ (0x200000 ≤ (rsp + BitVec.ofNat 64 i).toNat ∧
      (rsp + BitVec.ofNat 64 i).toNat < 0x202000))
  pre _ p s s0 :=
    ⌜s0.readReg64 .rdi = s ∧ s0.readReg64 .rsi = p.zeroExtend 64⌝
  post _ _ _ out _ sf :=
    ⌜sf.readReg64 .rax = out⌝

private theorem x86ShlEnc_total {syms} :
    x86ShlEnc.TotalOnSecrets .classicCt .noSyscalls
      (SpecsX86.ElfCodeLoaded { cryptoAcidX86Desc.toElfImage cryptoAcidX86Bytes with symbols := syms })
      0x201250#64 := by
  refine totalOnSecrets_of_patchRw
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
    (mkLayout := fun _ => (0x300008#64, ()))
    (hlayout_ok := fun _ => by
      refine ⟨by decide, by decide, fun i hi => ?_⟩
      have h0 : (0x300008#64 : BitVec 64).toNat = 0x300008 := by decide
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega)
    (baseMem := fun rsp _ _ => mkX86ElfRwMem [(rsp, 8)])
    (baseOs := fun _ _ _ => {})
    (baseFs := fun _ _ _ => 0#64)
    (baseGs := fun _ _ _ => 0#64)
    (mkRegs := fun cenv _ p s =>
      ((RegFile.empty.set .rsp cenv.rsp).set .rdi s).set .rsi (p.zeroExtend 64))
    (mkXmms := fun _ _ _ _ => XmmRegFile.empty)
    (mkPatches := fun _ _ _ => [])
    (hbase_wf := fun rsp _ _ _ hvl =>
      ⟨mkX86ElfRwMem_userVa (fun q hq => by simp at hq; subst hq; exact hvl.1),
       by decide, by decide, rfl, rfl, rfl,
       mkX86ElfRwMem_elfCodeLoaded _,
       fun i hi => mkX86ElfRwMem_rw_at (hvl.2 i hi) (by
         simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
         rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by omega)]
         exact hi)⟩)
    (hmkRegs_rsp := fun _ _ _ _ => rfl)
    (hpatches_disj_ret := fun _ _ _ _ _ _ _ hm => by cases hm)
    (hbase_pre := fun rsp _ p retAddr _ s _ hvl _ => by
      let hRet := x86RwHeap rsp (AsmCore.leBytes64 retAddr)
      refine ⟨SpecsX86.emp, hRet, ?_, ?_⟩
      · refine ⟨hRet, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right hRet,
          (specsHeap_union_empty_right hRet).symm, x86RwHeap_holds_pointsTo64 rsp retAddr,
          ⟨SpecsX86.Heap.empty, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right _, rfl,
            ⟨rfl, by simp [CpuState.readReg64, RegFile.get, RegFile.set],
                  by simp [CpuState.readReg64, RegFile.get, RegFile.set]⟩, rfl⟩⟩
      · simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
        refine patchRwBytesOnly_x86RwHeap_self fun a hlt => ?_
        have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
        have ha : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        exact mkX86ElfRwMem_rw_at (by rw [← ha]; exact hvl.2 (a - rsp).toNat hlt8) (by
          simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
          exact hlt8))
    (hfiber := fun cenv _ p _ R₁ s0₁ s₂ _ _ hsat₁ => by
      rcases hsat₁ with ⟨_, ⟨h_ret, _, hd1, rfl, hretH, ⟨_, h_R, _, rfl, ⟨rfl, _⟩, hRH⟩⟩, hm₁⟩
      rw [specsHeap_union_empty_left] at hd1 hm₁
      refine ⟨R₁, h_ret.union h_R, ?_, hm₁⟩
      exact ⟨h_ret, h_R, hd1, rfl, hretH,
        ⟨SpecsX86.Heap.empty, h_R, specsHeap_disjoint_empty_left h_R,
          (specsHeap_union_empty_left h_R).symm,
          ⟨rfl, by simp [CpuState.readReg64, RegFile.get, RegFile.set],
                by simp [CpuState.readReg64, RegFile.get, RegFile.set]⟩, hRH⟩⟩)

section ShlReach
open scoped _root_.X86.SepNotation

private theorem ct_shl_public_count_reachesEff (rsp retAddr : BitVec 64) (p : BitVec 32)
    (s : BitVec 64) (rb0 : X86Regs)
    (hrsp0 : rb0.readReg64 .rsp = rsp)
    (hrdi0 : rb0.readReg64 .rdi = s)
    (hrsi0 : rb0.readReg64 .rsi = p.zeroExtend 64) :
    let clWord : BitVec 64 := (p.truncate 8).zeroExtend 64
    let count : Nat := (p.truncate 8).toNat &&& 63
    let outVal : BitVec 64 := s <<< count
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) 0x201250#64
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp retAddr ∗ X86.emp ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (fun pc' => ∃ₛ rb',
        ⌜pc' = retAddr ∧
          rb'.readReg64 .rax = outVal ∧
          rb'.readReg64 .rsp = rsp + 8#64 ∧
          rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
          rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
          rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
          rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
          rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
          rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
          rb'.rflags.df = rb0.rflags.df ∧
          rb'.mxcsr = rb0.mxcsr⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.emp ∗
        X86.ctTraceOwn [.pc 0x201250#64, .pc 0x201253#64, .pc 0x201255#64, .nonDit [clWord],
          .pc 0x201258#64, .memRead rsp 8]) := by
  intro clWord count outVal
  have hf0 : x86TextBase + BitVec.ofNat 64 0xf0 = 0x201250#64 := rfl
  have hf3 : x86TextBase + BitVec.ofNat 64 0xf3 = 0x201253#64 := rfl
  have hf5 : x86TextBase + BitVec.ofNat 64 0xf5 = 0x201255#64 := rfl
  have hf8 : x86TextBase + BitVec.ofNat 64 0xf8 = 0x201258#64 := rfl
  rw [← hf0]
  refine X86.ReachesEff.mono_pre (by sep_perm :
    X86.Entails
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp retAddr ∗ X86.emp ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb0 ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [] ∗ (X86.retSlot rsp retAddr ∗ X86.emp))) ?_
  refine step_mov64_reg_ctx (off := 0xf0) (len := 3) (by decide) (by decide) (by decide) dec_x86_shl_0 ?_
  refine step_mov32_reg_ctx (off := 0xf3) (len := 2) (by decide) (by decide) (by decide) dec_x86_shl_3 ?_
  let rb1 := rb0.writeReg64 .rax (rb0.readReg64 .rdi)
  let rb2 := rb1.writeReg64 .rcx ((rb1.readReg64 .rsi).truncate 32 |>.zeroExtend 64)
  have hcl2 : (rb2.readReg64 .rcx).truncate 8 = p.truncate 8 := by
    have hrsi1 : rb1.readReg64 .rsi = p.zeroExtend 64 := by
      rw [reg64_write_ne rb0 _ (by decide)]; exact hrsi0
    rw [reg64_write_eq rb1 .rcx, hrsi1]
    ext i hi; simp [show i < 32 by omega]
  have hrax2 : rb2.readReg64 .rax = s := by
    rw [reg64_write_ne rb1 _ (by decide), reg64_write_eq rb0 .rax]; exact hrdi0
  have hcntLt : count < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  let rb2w := rb2.writeReg64 .rax outVal
  let rb3 : X86Regs :=
    if count == 0 then rb2
    else
      let cf := s.getLsbD (64 - count)
      let of := if count == 1 then (outVal.getLsbD 63 != cf) else false
      let f : RFlags := RFlags.mk cf (parity8 (outVal.truncate 8)) false (outVal == 0#64)
        (outVal.getLsbD 63) of rb2.rflags.df
      { rb2w with rflags := f }
  let uf3 : RFlagsMask :=
    if count == 0 then RFlagsMask.none else { cf := false, af := true, of := count != 1 }
  refine step_pure_ct_ctx (off := 0xf5) (len := 3) x86TextBytes_len_le
    (by rw [x86TextBytes_len]; decide) (by decide) (by decide) dec_x86_shl_5
    (nextPc := x86TextBase + BitVec.ofNat 64 0xf8)
    (rb' := rb3) (uf := uf3)
    (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 0xf5), .nonDit [clWord]])
    (fun st hRun hRip hRb => by
      have hstRax : st.readReg64 .rax = s := (reg64_of_state hRb .rax).trans hrax2
      have hstCl : st.readReg8 .cl = p.truncate 8 := by
        have hrcx := reg64_of_state hRb .rcx
        have h1 : st.readReg8 .cl = (st.readReg64 .rcx).truncate 8 := by
          simp [CpuState.readReg8, CpuState.readReg64, Reg8.toReg64, Reg8.isHigh,
            BitVec.truncate, BitVec.extractLsb']
        rw [h1, hrcx, hcl2]
      have hstRfl := rflags_of_state hRb
      have hpc : (x86TextBase + BitVec.ofNat 64 0xf5) + BitVec.ofNat 64 3 =
          x86TextBase + BitVec.ofNat 64 0xf8 := by rw [BitVec.add_assoc]; rfl
      have hrawCnt : X86.readShiftCount st .cl = (p.truncate 8).toNat := by
        simp [X86.readShiftCount, hstCl]
      have hmaskAll : ∀ x : BitVec 64, x &&& 0xffffffffffffffff#64 = x := fun _ => BitVec.and_allOnes
      have hle64 : count ≤ 64 := Nat.le_of_lt hcntLt
      have hnotGe : ¬ (64 ≤ count) := Nat.not_le_of_lt hcntLt
      have hct : ∀ s', (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).Agrees s' →
          AsmCore.ctTrace? (.pc (x86TextBase + BitVec.ofNat 64 0xf5) ::
            X86.instEffects st s' (.shift .shl .Q64 (.reg .rax) .cl) 3) =
          some [.pc (x86TextBase + BitVec.ofNat 64 0xf5), .nonDit [clWord]] := by
        intro _ _
        dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [X86.shiftCntVals, X86.rmRmwEff, hstCl, clWord, AsmCore.ctTrace?, AsmCore.ctEffect?,
          show (ShiftOp.shl == ShiftOp.rcl) = false from rfl,
          show (ShiftOp.shl == ShiftOp.rcr) = false from rfl]
      by_cases hc0 : count == 0
      · have hstW : st.writeReg64 .rax s = st := by
          cases st with
          | mk regs xmms rip rflags mxcsr fsBase gsBase mem status os =>
            cases regs
            simp only [CpuState.writeReg64, CpuState.readReg64, RegFile.get, RegFile.set] at hstRax ⊢
            simp [hstRax]
        have hexec : X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st =
            EvalResult.pure (st.setRip (x86TextBase + BitVec.ofNat 64 0xf8)) := by
          dsimp only [X86.execInstPure, X86.execInstWithSvc]
          simp only [X86.evalShift, X86.readRmOperand,
            X86.writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize,
            hrawCnt, hstRax, hRip, hpc, hstW]
          change (if (count == 0) = true then _ else _) = _
          simp [hc0]
        refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl,
          by rw [hexec]; simp only [rb3, hc0, ↓reduceIte]; exact hRb,
          by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
          by rw [hexec]; rfl, by rw [hexec]; simp [uf3, hc0, EvalResult.pure], hct⟩
      · have hexec : X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st =
            { state := ((st.writeReg64 .rax outVal).setRFlags
                (RFlags.mk (s.getLsbD (64 - count)) (parity8 (outVal.truncate 8)) false
                  (outVal == 0#64) (outVal.getLsbD 63)
                  (if count == 1 then (outVal.getLsbD 63 != s.getLsbD (64 - count)) else false)
                  rb2.rflags.df)).setRip (x86TextBase + BitVec.ofNat 64 0xf8),
              undefFlags := { cf := false, af := true, of := count != 1 } } := by
          have hnotGe' : ¬ ((p.truncate 8).toNat &&& 63 ≥ 64) := hnotGe
          have hle64' : (p.truncate 8).toNat &&& 63 ≤ 64 := hle64
          dsimp only [X86.execInstPure, X86.execInstWithSvc]
          simp only [X86.evalShift, X86.readRmOperand,
            X86.writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, X86.OpSize.bits,
            X86.opSizeMask, hrawCnt, hstRax, hstRfl, hRip, hpc, hmaskAll,
            show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte]
          change (if (count == 0) = true then _ else _) = _
          simp only [hc0, Bool.false_eq_true, ↓reduceIte, hnotGe', hle64', decide_false, outVal]
          rfl
        have hrbEq : X86Regs.ofState (((st.writeReg64 .rax outVal).setRFlags
            (RFlags.mk (s.getLsbD (64 - count)) (parity8 (outVal.truncate 8)) false
              (outVal == 0#64) (outVal.getLsbD 63)
              (if count == 1 then (outVal.getLsbD 63 != s.getLsbD (64 - count)) else false)
              rb2.rflags.df)).setRip (x86TextBase + BitVec.ofNat 64 0xf8)) = rb3 := by
          have h1 : (X86Regs.ofState st).regs = rb2.regs := congrArg X86Regs.regs hRb
          have h2 : (X86Regs.ofState st).xmms = rb2.xmms := congrArg X86Regs.xmms hRb
          have h3 : (X86Regs.ofState st).mxcsr = rb2.mxcsr := congrArg X86Regs.mxcsr hRb
          have h4 : (X86Regs.ofState st).vecHi = rb2.vecHi := congrArg X86Regs.vecHi hRb
          simp only [rb3, hc0, Bool.false_eq_true, ↓reduceIte, rb2w, X86Regs.ofState,
            X86Regs.writeReg64, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64] at h1 h2 h3 h4 ⊢
          rw [h1, h2, h3, h4]
        refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl,
          by rw [hexec]; exact hrbEq,
          by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
          by rw [hexec], by rw [hexec]; simp [uf3, hc0], hct⟩)
    fun rbFinal hag => by
      have hrax3 : rb3.readReg64 .rax = outVal := by
        by_cases hc0 : count == 0
        · have hc0' : count = 0 := beq_iff_eq.mp hc0
          simp [rb3, outVal, hc0', hrax2]
        · simp [rb3, rb2w, hc0, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
      have hreg_eq : ∀ r, r ≠ .rax → r ≠ .rcx → rbFinal.readReg64 r = rb0.readReg64 r := by
        intro r hra hrc
        rw [agreeExcept_readReg64 hag r]
        by_cases hc0 : count == 0
        · simp only [rb3, hc0, ↓reduceIte]
          rw [reg64_write_ne rb1 _ hrc, reg64_write_ne rb0 _ hra]
        · simp only [rb3, hc0, Bool.false_eq_true, ↓reduceIte]
          change rb2w.readReg64 r = rb0.readReg64 r
          rw [reg64_write_ne rb2 _ hra, reg64_write_ne rb1 _ hrc, reg64_write_ne rb0 _ hra]
      have hrspF : rbFinal.readReg64 .rsp = rsp :=
        (hreg_eq .rsp (by decide) (by decide)).trans hrsp0
      have hraxF : rbFinal.readReg64 .rax = outVal := (agreeExcept_readReg64 hag .rax).trans hrax3
      have hdfF : rbFinal.rflags.df = rb0.rflags.df := by
        have h1 := agreeExcept_df hag
        rw [h1]; by_cases hc0 : count == 0 <;> simp [rb3, rb2w, hc0, rb2, rb1, X86Regs.writeReg64]
      have hmxF : rbFinal.mxcsr = rb0.mxcsr := by
        have h1 := agreeExcept_mxcsr hag
        rw [h1]; by_cases hc0 : count == 0 <;> simp [rb3, rb2w, hc0, rb2, rb1, X86Regs.writeReg64]
      have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
        (code := x86TextBytes) (off := 0xf8) (rsp := rsp) (retAddr := retAddr)
        (rb := rbFinal)
        (ct := (([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0xf0)]) ++
          [.pc (x86TextBase + BitVec.ofNat 64 0xf3)]) ++
          [.pc (x86TextBase + BitVec.ofNat 64 0xf5), .nonDit [clWord]])
        (F := X86.emp) x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_shl_8 hrspF
      refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
      refine X86.pure_sepConj_elim_left fun hpc' => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rbFinal.writeReg64 .rsp (rsp + 8#64)))
      refine X86.pure_sepConj_intro_left ?_ ?_
      · refine ⟨hpc',
          by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hraxF,
          by simp [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set],
          by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg_eq .rbx (by decide) (by decide),
          by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg_eq .rbp (by decide) (by decide),
          by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg_eq .r12 (by decide) (by decide),
          by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg_eq .r13 (by decide) (by decide),
          by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg_eq .r14 (by decide) (by decide),
          by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg_eq .r15 (by decide) (by decide),
          by simpa [X86Regs.writeReg64] using hdfF,
          by simpa [X86Regs.writeReg64] using hmxF⟩
      · rw [hf0, hf3, hf5, hf8]
        simp only [List.nil_append, List.cons_append]
        refine X86.Entails.trans (by sep_perm :
          X86.Entails
            (X86.codeAt x86TextBase x86TextBytes ∗
              X86.regsOwn (rbFinal.writeReg64 .rsp (rsp + 8#64)) ∗
              X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
              X86.ctTraceOwn [.pc 0x201250#64, .pc 0x201253#64, .pc 0x201255#64, .nonDit [clWord],
                .pc 0x201258#64, .memRead rsp 8] ∗ X86.emp)
            ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
              (X86.regsOwn (rbFinal.writeReg64 .rsp (rsp + 8#64)) ∗
                X86.retSlot rsp retAddr ∗ X86.emp ∗
                X86.ctTraceOwn [.pc 0x201250#64, .pc 0x201253#64, .pc 0x201255#64, .nonDit [clWord],
                  .pc 0x201258#64, .memRead rsp 8])))
          (X86.sepConj_elim_right _ _)

end ShlReach

/-- End-to-end strict `SpecsX86.ElfLib.computesCt .classicCt .noSyscalls` for real GCC `-O2`
    compiled `ct_shl_public_count` (`0x201250`), exercising operand-precise `.nonDit [clWord]`. -/
theorem ct_shl_public_count_elfLib_computesCt :
    cryptoAcidX86Lib.computesCt .classicCt .noSyscalls "ct_shl_public_count"
      (fun (p : BitVec 32) (s : BitVec 64) => s <<< ((p.truncate 8).toNat &&& 63))
      x86ShlEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidX86_parse_exists
  refine ⟨_, 0x201250#64, hparse, cryptoAcidX86_sym_shl,
    cryptoAcidX86_entryInRx (by decide) (by decide), ?_⟩
  refine computesCt_noSyscalls_of_reachesEff_classicCt
    _ 0x201250#64 _ x86ShlEnc
    (frozenDom := fun a => decide ((a - x86TextBase).toNat < x86TextBytes.length))
    (ctx := X86.codeAt x86TextBase x86TextBytes)
    (x86ShlEnc_total (syms := syms)) (fun _ h => h)
    (fun _ hcode => codeBytesLoaded_frozenDom (elfCodeLoaded_to_textLoaded hcode))
    (fun _ hcode => codeBytesLoaded_memPool_to_codeAt x86TextBytes_len_le
      (elfCodeLoaded_to_textLoaded hcode))
    (fun cenv _ p _ => ?_)
  let clWord : BitVec 64 := (p.truncate 8).zeroExtend 64
  refine ⟨[.pc 0x201250#64, .pc 0x201253#64, .pc 0x201255#64, .nonDit [clWord],
      .pc 0x201258#64, .memRead cenv.rsp 8], fun s s0 h_pre hentry hpre => ?_⟩
  rcases hpre with ⟨rfl, hrdi, hrsi⟩
  have hrsp0 : (X86Regs.ofState s0).readReg64 .rsp = cenv.rsp := congrArg CallEnv.rsp hentry.2.1
  have hreach := ct_shl_public_count_reachesEff cenv.rsp cenv.retAddr p s (X86Regs.ofState s0)
    hrsp0 hrdi hrsi
  refine ⟨X86.emp, _, fun _ _ => X86.emp, fun _ _ => inferInstance,
    groundHoldsExact_emp rfl, hreach, fun sf _ _ hPreg _ _ _ => ?_⟩
  rcases hPreg with ⟨hrip, hrax, hrsp', hrbx, hrbp, hr12, hr13, hr14, hr15, hdf, hmx⟩
  have hsysv := hentry.1
  refine ⟨hrip, ⟨by rw [hrsp']; exact congrArg (· + 8#64) hrsp0.symm, hrbx, hrbp, hr12, hr13, hr14, hr15,
    by rw [hdf]; exact hsysv.2.2.2.1,
    by rw [hmx]; rfl,
    by rw [hmx]; exact hsysv.2.2.2.2⟩,
    AtomSep.GroundHeap.empty, AtomSep.GroundHeap.empty_sub _, ⟨rfl, hrax⟩⟩

/-! ## 5. Real Compiled `ct_zeroize` (`0x201260`, 6 insns, compiler-emitted `rep stosb`) -/

private theorem dec_x86_zero_0 :
    X86.decode ((x86TextBytes.drop 0x100).take 3) = some (.mov .Q64 (.reg .rcx) (.reg .rsi), 3) := by
  decide +kernel

private theorem dec_x86_zero_3 :
    X86.decode ((x86TextBytes.drop 0x103).take 3) = some (.test .Q64 (.reg .rsi) (.reg .rsi), 3) := by
  decide +kernel

private theorem dec_x86_zero_6 :
    X86.decode ((x86TextBytes.drop 0x106).take 2) = some (.jccRel .e 0x04#64, 2) := by
  decide +kernel

private theorem dec_x86_zero_8 :
    X86.decode ((x86TextBytes.drop 0x108).take 2) = some (.alu .xor .D32 (.reg .rax) (.reg .rax), 2) := by
  decide +kernel

private theorem slice_x86_zero_a :
    (x86TextBytes.drop 0x10a).take 2 = [0xF3#8, 0xAA#8] := by
  decide +kernel

private theorem slice_x86_zero_c :
    (x86TextBytes.drop 0x10c).take 1 = [0xC3#8] := by
  decide +kernel

/-- SysV AMD64 `FnEncoding` for `ct_zeroize(uint8_t *buf, size_t len)` with arbitrary public
    length `p : BitVec 32`. -/
def x86ZeroizeEnc :
    FnEncoding (BitVec 64) (BitVec 32)
      (fun p => { bs : List (BitVec 8) // bs.length = p.toNat })
      (fun p => { bs : List (BitVec 8) // bs.length = p.toNat }) where
  validLayout rsp buf p :=
    rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat ∧
    buf.toNat + p.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
    (∀ i, i < 8 → ¬ (0x200000 ≤ (rsp + BitVec.ofNat 64 i).toNat ∧
      (rsp + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.toNat → ¬ (0x200000 ≤ (buf + BitVec.ofNat 64 i).toNat ∧
      (buf + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    rangesDisjoint rsp 8 buf p.toNat
  pre buf p s s0 :=
    ⌜s0.readReg64 .rdi = buf ∧ s0.readReg64 .rsi = p.zeroExtend 64⌝ ∗ (buf ↦ₛ s.val)
  post buf _ _ out _ _ :=
    (buf ↦ₛ out.val)

/-- Exact public `.classicCt` effect trace of `ct_zeroize` for arbitrary public length `n`. -/
def x86ZeroizeTrace (rsp buf : BitVec 64) (n : Nat) : List X86.Effect :=
  if n = 0 then
    [.pc 0x201260#64, .pc 0x201263#64, .pc 0x201266#64, .branch true, .pc 0x20126c#64, .memRead rsp 8]
  else
    [.pc 0x201260#64, .pc 0x201263#64, .pc 0x201266#64, .branch false, .pc 0x201268#64] ++
      repStosbZeroTrace 0x20126a#64 buf n ++ [.pc 0x20126c#64, .memRead rsp 8]

private theorem x86ZeroizeEnc_total {syms} :
    x86ZeroizeEnc.TotalOnSecrets .classicCt .noSyscalls
      (SpecsX86.ElfCodeLoaded { cryptoAcidX86Desc.toElfImage cryptoAcidX86Bytes with symbols := syms })
      0x201260#64 := by
  have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
  refine totalOnSecrets_of_patchRw
    (hsecNe := fun p => ⟨⟨List.replicate p.toNat 0#8, List.length_replicate⟩⟩)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
    (mkLayout := fun _ => (0x300008#64, 0x100000000#64))
    (hlayout_ok := fun p => by
      have hp := p.isLt
      have hr0 : (0x300008#64 : BitVec 64).toNat = 0x300008 := by decide
      have hb0 : (0x100000000#64 : BitVec 64).toNat = 0x100000000 := by decide
      refine ⟨by decide, by decide, by rw [hb0]; omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [BitVec.toNat_add, hr0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_sub, BitVec.toNat_add, hr0, hb0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    (baseMem := fun rsp buf p => mkX86ElfRwMem [(rsp, 8), (buf, p.toNat)])
    (baseOs := fun _ _ _ => {})
    (baseFs := fun _ _ _ => 0#64)
    (baseGs := fun _ _ _ => 0#64)
    (mkRegs := fun cenv buf p _ =>
      ((RegFile.empty.set .rsp cenv.rsp).set .rdi buf).set .rsi (p.zeroExtend 64))
    (mkXmms := fun _ _ _ _ => XmmRegFile.empty)
    (mkPatches := fun buf _ s => [(buf, s.val)])
    (hbase_wf := fun rsp buf p _ hvl =>
      ⟨mkX86ElfRwMem_userVa (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hvl.1
          · exact hvl.2.1),
       by decide, by decide, rfl, rfl, rfl,
       mkX86ElfRwMem_elfCodeLoaded _,
       fun i hi => mkX86ElfRwMem_rw_at (hvl.2.2.1 i hi) (by
         simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
           decide_eq_true_eq]
         left; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by omega)]; exact hi)⟩)
    (hmkRegs_rsp := fun _ _ _ _ => rfl)
    (hpatches_disj_ret := fun rsp buf p s a bs hvl hmem i hi => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩; rw [s.property]; exact hvl.2.2.2.2 i hi)
    (hbase_pre := fun rsp buf p retAddr _ s _ hvl _ => by
      obtain ⟨_, _, hrspOut, hbufOut, hdisj⟩ := hvl
      have hlen : s.val.length ≤ 2 ^ 64 := by rw [s.property]; have := p.isLt; omega
      let hRet := x86RwHeap rsp (AsmCore.leBytes64 retAddr)
      let hBuf := x86RwHeap buf s.val
      have hdRB : hRet.Disjoint hBuf := x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, s.property] using hdisj)
      refine ⟨SpecsX86.emp, hRet.union hBuf, ?_, ?_⟩
      · refine ⟨hRet, hBuf, hdRB, rfl, x86RwHeap_holds_pointsTo64 rsp retAddr,
          ⟨hBuf, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right hBuf,
            (specsHeap_union_empty_right hBuf).symm,
            (sep_pure_left_x86 ⟨by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set]⟩).mpr
              (pointsToBytes_holds_of_rw_map buf s.val hlen), rfl⟩⟩
      · simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
        have hm1_ret : hRet.Matches (patchRwBytesOnly (mkX86ElfRwMem [(rsp, 8), (buf, p.toNat)]) rsp (AsmCore.leBytes64 retAddr)) := by
          refine patchRwBytesOnly_x86RwHeap_self fun a hlt => ?_
          have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
          have ha : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          exact mkX86ElfRwMem_rw_at (by rw [← ha]; exact hrspOut _ hlt8) (by
            simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl hlt8)
        have hm2_ret : hRet.Matches _ :=
          patchRwBytesOnly_x86RwHeap_other hm1_ret
            (rangesDisjoint_symm (by simp [AsmCore.leBytes64]) hlen (by simpa [AsmCore.leBytes64, s.property] using hdisj))
        have hm2_buf : hBuf.Matches
            (patchRwBytesOnly
              (patchRwBytesOnly (mkX86ElfRwMem [(rsp, 8), (buf, p.toNat)]) rsp (AsmCore.leBytes64 retAddr))
              buf s.val) := by
          refine patchRwBytesOnly_x86RwHeap_self fun a hlt => ?_
          rw [patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]
          have hltp : (a - buf).toNat < p.toNat := by rwa [s.property] at hlt
          have ha : buf + BitVec.ofNat 64 (a - buf).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          exact mkX86ElfRwMem_rw_at (by rw [← ha]; exact hbufOut _ hltp) (by
            simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inr hltp)
        exact specsHeap_matches_union hdRB hm2_ret hm2_buf)
    (hfiber := fun cenv buf p s₁ R₁ s0₁ s₂ _ _ hsat₁ => by
      rcases hsat₁ with ⟨_, ⟨h_ret, _, hd1, rfl, hretH,
        ⟨_, h_R, hd2, rfl, ⟨_, h_b1, _, rfl, ⟨rfl, _⟩, hb1H⟩, hRH⟩⟩, hm₁⟩
      rw [specsHeap_union_empty_left] at hd1 hd2 hm₁
      have hlen1 : s₁.val.length ≤ 2 ^ 64 := by rw [s₁.property]; have := p.isLt; omega
      have hlen2 : s₂.val.length ≤ 2 ^ 64 := by rw [s₂.property]; have := p.isLt; omega
      have hb1Eq := pointsToBytes_holds_iff_x86RwHeap hlen1 hb1H; subst hb1Eq
      have hlenEq : s₂.val.length = s₁.val.length := s₂.property.trans s₁.property.symm
      let h_b2 := x86RwHeap buf s₂.val
      have hd_b2_R : h_b2.Disjoint h_R := x86RwHeap_disjoint_same_len hlenEq hd2
      have hd_ret_b1 : h_ret.Disjoint (x86RwHeap buf s₁.val) :=
        specsHeap_disjoint_symm (by
          refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun γ m k v hc => ?_⟩
          · rcases hd1.1 a with h | h | ⟨v, hr, hu⟩
            · exact Or.inr (Or.inl h)
            · simp only [SpecsX86.Heap.union] at h
              cases hb : (x86RwHeap buf s₁.val).phys a with
              | none => exact Or.inl rfl
              | some _ => rw [hb] at h; cases h
            · simp only [SpecsX86.Heap.union] at hu
              cases hb : (x86RwHeap buf s₁.val).phys a with
              | none => exact Or.inl rfl
              | some c => rw [hb] at hu; cases hu; exact Or.inr (Or.inr ⟨v, rfl, hr⟩)
          · rcases hc with ⟨h0, _⟩ | ⟨_, h0⟩ <;> simp [x86RwHeap, ofGroundHeap] at h0)
      have hd_ret_b2 : h_ret.Disjoint h_b2 :=
        specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenEq (specsHeap_disjoint_symm hd_ret_b1))
      have hd_ret_R : h_ret.Disjoint h_R := by
        refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hc => ?_⟩
        · rcases hd1.1 a with h | h | ⟨v, hr, hu⟩
          · exact Or.inl h
          · simp only [SpecsX86.Heap.union] at h
            cases hb : (x86RwHeap buf s₁.val).phys a with
            | none => rw [hb] at h; exact Or.inr (Or.inl h)
            | some _ => rw [hb] at h; cases h
          · simp only [SpecsX86.Heap.union] at hu
            cases hb : (x86RwHeap buf s₁.val).phys a with
            | none => rw [hb] at hu; exact Or.inr (Or.inr ⟨v, hr, hu⟩)
            | some c =>
              rw [hb] at hu; cases hu
              simp only [x86RwHeap, ofGroundHeap] at hb; split at hb <;> simp [ofGroundCell] at hb
        · rcases hd1.2.1 γ with h | h
          · exact Or.inl h
          · right; simpa [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap] using h
        · rcases hd1.2.2.1 γ k with h | h
          · exact Or.inl h
          · right; simpa [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap] using h
        · rcases hc with ⟨ha, hf⟩ | ⟨ha, hf⟩
          · exact hd1.2.2.2 γ m k v (Or.inl ⟨ha, by simp [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap, hf]⟩)
          · exact hd1.2.2.2 γ m k v (Or.inr ⟨by simp [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap, ha], hf⟩)
      have hd_ret_b2R : h_ret.Disjoint (h_b2.union h_R) := specsHeap_disjoint_union_right hd_ret_b2 hd_ret_R
      have hm_ret : h_ret.Matches s0₁.mem := matches_union_left_x86 hd1 hm₁
      have hm_rest := matches_union_right_x86 hd1 hm₁
      have hm_b1 : (x86RwHeap buf s₁.val).Matches s0₁.mem := matches_union_left_x86 hd2 hm_rest
      have hm_R : h_R.Matches s0₁.mem := matches_union_right_x86 hd2 hm_rest
      have hm2_ret : h_ret.Matches (patchRwBytesOnly s0₁.mem buf s₂.val) := by
        refine patchRwBytesOnly_matches_of_disjoint hm_ret fun a hlt => ?_
        have hlt1 : (a - buf).toNat < s₁.val.length := hlenEq ▸ hlt
        rcases hd_ret_b1.1 a with h | h | ⟨_, _, hb⟩
        · exact h
        · simp only [x86RwHeap, ofGroundHeap, hlt1, ↓reduceDIte, Option.map_some] at h; cases h
        · simp only [x86RwHeap, ofGroundHeap, hlt1, ↓reduceDIte, Option.map_some, ofGroundCell] at hb; cases hb
      have hm2_R : h_R.Matches (patchRwBytesOnly s0₁.mem buf s₂.val) := by
        refine patchRwBytesOnly_matches_of_disjoint hm_R fun a hlt => ?_
        have hlt1 : (a - buf).toNat < s₁.val.length := hlenEq ▸ hlt
        rcases hd2.1 a with h | h | ⟨_, hb, _⟩
        · simp only [x86RwHeap, ofGroundHeap, hlt1, ↓reduceDIte, Option.map_some] at h; cases h
        · exact h
        · simp only [x86RwHeap, ofGroundHeap, hlt1, ↓reduceDIte, Option.map_some, ofGroundCell] at hb; cases hb
      have hm2_b2 : h_b2.Matches (patchRwBytesOnly s0₁.mem buf s₂.val) :=
        patchRwBytesOnly_x86RwHeap_self fun a hlt => x86RwHeap_matches_rw_at hm_b1 (hlenEq ▸ hlt)
      refine ⟨R₁, h_ret.union (h_b2.union h_R), ?_, ?_⟩
      · exact ⟨h_ret, h_b2.union h_R, hd_ret_b2R, rfl, hretH,
          ⟨h_b2, h_R, hd_b2_R, rfl,
            (sep_pure_left_x86 ⟨by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set]⟩).mpr
              (pointsToBytes_holds_of_rw_map buf s₂.val hlen2), hRH⟩⟩
      · simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
        exact specsHeap_matches_union hd_ret_b2R hm2_ret (specsHeap_matches_union hd_b2_R hm2_b2 hm2_R))

section ZeroizeReach
open scoped _root_.X86.SepNotation

private theorem ct_zeroize_reachesEff (rsp retAddr buf : BitVec 64) (p : BitVec 32)
    (bs : List (BitVec 8)) (hbs : bs.length = p.toNat) (rb0 : X86Regs)
    (hrsp0 : rb0.readReg64 .rsp = rsp)
    (hdf0 : rb0.rflags.df = false)
    (hrdi0 : rb0.readReg64 .rdi = buf)
    (hrsi0 : rb0.readReg64 .rsi = BitVec.ofNat 64 p.toNat) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) 0x201260#64
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp retAddr ∗ X86.ptsTo buf .full bs ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (fun pc' => ∃ₛ rb',
        ⌜pc' = retAddr ∧
          rb'.readReg64 .rsp = rsp + 8#64 ∧
          rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
          rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
          rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
          rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
          rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
          rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
          rb'.rflags.df = rb0.rflags.df ∧
          rb'.mxcsr = rb0.mxcsr⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗
        X86.ptsTo buf .full (List.replicate p.toNat 0#8) ∗
        X86.ctTraceOwn (x86ZeroizeTrace rsp buf p.toNat)) := by
  have hlenLt : bs.length < 2 ^ 64 := by rw [hbs]; have := p.isLt; omega
  have h100 : x86TextBase + BitVec.ofNat 64 0x100 = 0x201260#64 := rfl
  have h103 : x86TextBase + BitVec.ofNat 64 0x103 = 0x201263#64 := rfl
  have h106 : x86TextBase + BitVec.ofNat 64 0x106 = 0x201266#64 := rfl
  have h108 : x86TextBase + BitVec.ofNat 64 0x108 = 0x201268#64 := rfl
  have h10a : x86TextBase + BitVec.ofNat 64 0x10a = 0x20126a#64 := rfl
  have h10c : x86TextBase + BitVec.ofNat 64 0x10c = 0x20126c#64 := rfl
  rw [← h100]
  refine X86.ReachesEff.mono_pre (by sep_perm :
    X86.Entails
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp retAddr ∗ X86.ptsTo buf .full bs ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb0 ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [] ∗
        (X86.retSlot rsp retAddr ∗ X86.ptsTo buf .full bs))) ?_
  refine step_mov64_reg_ctx (off := 0x100) (len := 3) (by decide) (by decide) (by decide) dec_x86_zero_0 ?_
  refine step_test64_self_ctx (off := 0x103) (len := 3) (by decide) (by decide) (by decide) dec_x86_zero_3
    fun rb2 hreg2 hzf2 hdf2 hmx2 => ?_
  have hreg2' : ∀ r, r ≠ .rcx → rb2.readReg64 r = rb0.readReg64 r := fun r hrc => by
    rw [hreg2 r, reg64_write_ne rb0 _ hrc]
  have hrcx2 : rb2.readReg64 .rcx = BitVec.ofNat 64 p.toNat := by
    rw [hreg2 .rcx, reg64_write_eq rb0 .rcx]; exact hrsi0
  have hzf2' : rb2.rflags.zf = (BitVec.ofNat 64 p.toNat == 0#64) := by
    rw [hzf2, reg64_write_ne rb0 _ (by decide), hrsi0]
  by_cases hp0 : p.toNat = 0
  · have hzfT : rb2.rflags.zf = true := by rw [hzf2', hp0]; rfl
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (hbs.trans hp0)
    refine step_jcc_ctx (off := 0x106) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0x10c)
      (by decide) (by decide) (by decide) dec_x86_zero_6
      (by simp [X86.evalCond, hzfT]; rw [BitVec.add_assoc]; rfl) ?_
    have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
      (code := x86TextBytes) (off := 0x10c) (rsp := rsp) (retAddr := retAddr)
      (rb := rb2)
      (ct := (([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x100)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x103)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x106), .branch (evalCond .e rb2.rflags)])
      (F := X86.ptsTo buf .full bs)
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_zero_c
      ((hreg2' .rsp (by decide)).trans hrsp0)
    refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
    refine X86.pure_sepConj_elim_left fun hpc' => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb2.writeReg64 .rsp (rsp + 8#64)))
    refine X86.pure_sepConj_intro_left ?_ ?_
    · refine ⟨hpc',
        by simp [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set],
        by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg2' .rbx (by decide),
        by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg2' .rbp (by decide),
        by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg2' .r12 (by decide),
        by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg2' .r13 (by decide),
        by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg2' .r14 (by decide),
        by simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg2' .r15 (by decide),
        by simpa [X86Regs.writeReg64] using hdf2,
        by simpa [X86Regs.writeReg64] using hmx2⟩
    · have hevalT : evalCond .e rb2.rflags = true := by simp [X86.evalCond, hzfT]
      rw [hevalT, hnil, hp0, List.replicate_zero, h100, h103, h106, h10c]
      simp only [x86ZeroizeTrace, ↓reduceIte, List.nil_append, List.cons_append]
      refine X86.Entails.trans (by sep_perm :
        X86.Entails
          (X86.codeAt x86TextBase x86TextBytes ∗
            X86.regsOwn (rb2.writeReg64 .rsp (rsp + 8#64)) ∗
            X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
            X86.ctTraceOwn [.pc 0x201260#64, .pc 0x201263#64, .pc 0x201266#64, .branch true,
              .pc 0x20126c#64, .memRead rsp 8] ∗ X86.ptsTo buf .full [])
          ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
            (X86.regsOwn (rb2.writeReg64 .rsp (rsp + 8#64)) ∗
              X86.retSlot rsp retAddr ∗ X86.ptsTo buf .full [] ∗
              X86.ctTraceOwn [.pc 0x201260#64, .pc 0x201263#64, .pc 0x201266#64, .branch true,
                .pc 0x20126c#64, .memRead rsp 8])))
        (X86.sepConj_elim_right _ _)
  · have hpPos : 0 < p.toNat := Nat.pos_of_ne_zero hp0
    have hne0 : BitVec.ofNat 64 p.toNat ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)] at this; exact hp0 this
    have hzfF : rb2.rflags.zf = false := by rw [hzf2']; exact beq_false_of_ne hne0
    have hevalF : evalCond .e rb2.rflags = false := by simp [X86.evalCond, hzfF]
    refine step_jcc_ctx (off := 0x106) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0x108)
      (by decide) (by decide) (by decide) dec_x86_zero_6
      (by simp [X86.evalCond, hzfF]; rw [BitVec.add_assoc]; rfl) ?_
    refine step_xor32_self_ctx (off := 0x108) (len := 2) (by decide) (by decide) (by decide) dec_x86_zero_8
      fun rb3 hreg3 hdf3 hmx3 => ?_
    have hreg3' : ∀ r, r ≠ .rax → r ≠ .rcx → rb3.readReg64 r = rb0.readReg64 r := fun r hra hrc => by
      rw [hreg3 r, reg64_write_ne rb2 _ hra]; exact hreg2' r hrc
    have hal3 : rb3.readReg8 .al = 0#8 := by
      have h1 : rb3.readReg64 .rax = 0#64 := by
        rw [hreg3 .rax]; simp [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
      simpa [X86Regs.readReg8, X86Regs.readReg64, Reg8.toReg64, Reg8.isHigh] using congrArg (BitVec.extractLsb' 0 8) h1
    have hrcx3 : rb3.readReg64 .rcx = BitVec.ofNat 64 bs.length := by
      rw [hreg3 .rcx, hbs]
      simpa [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hrcx2
    have hrep := step_rep_stosb_zero_loop_ct_ctx (onExit := fun _ _ => False)
      (base := x86TextBase) (code := x86TextBytes) (off := 0x10a)
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_zero_a
      buf bs (by rw [hbs]; exact hpPos) hlenLt rb3
      (((([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x100)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x103)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x106), .branch (evalCond .e rb2.rflags)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x108)])
      (X86.retSlot rsp retAddr)
      hal3 ((hreg3' .rdi (by decide) (by decide)).trans hrdi0) hrcx3
      (hdf3.trans (hdf2.trans hdf0))
    refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre (by sep_perm) hrep) fun pc1 => ?_
    refine X86.ReachesEff.pure_left fun hpc1 => ?_; subst hpc1
    let rb4 := (rb3.writeReg64 .rdi (buf + BitVec.ofNat 64 bs.length)).writeReg64 .rcx 0#64
    have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
      (code := x86TextBytes) (off := 0x10c) (rsp := rsp) (retAddr := retAddr)
      (rb := rb4)
      (ct := (((([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x100)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x103)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x106), .branch (evalCond .e rb2.rflags)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x108)]) ++
        repStosbZeroTrace (x86TextBase + BitVec.ofNat 64 0x10a) buf bs.length)
      (F := X86.ptsTo buf .full (List.replicate bs.length 0#8))
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_zero_c
      (by simpa [rb4, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using
        (hreg3' .rsp (by decide) (by decide)).trans hrsp0)
    refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
    refine X86.pure_sepConj_elim_left fun hpc' => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb4.writeReg64 .rsp (rsp + 8#64)))
    refine X86.pure_sepConj_intro_left ?_ ?_
    · refine ⟨hpc',
        by simp [X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set],
        by simpa [rb4, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg3' .rbx (by decide) (by decide),
        by simpa [rb4, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg3' .rbp (by decide) (by decide),
        by simpa [rb4, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg3' .r12 (by decide) (by decide),
        by simpa [rb4, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg3' .r13 (by decide) (by decide),
        by simpa [rb4, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg3' .r14 (by decide) (by decide),
        by simpa [rb4, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set] using hreg3' .r15 (by decide) (by decide),
        by simpa [rb4, X86Regs.writeReg64] using hdf3.trans hdf2,
        by simpa [rb4, X86Regs.writeReg64] using hmx3.trans hmx2⟩
    · rw [hevalF, hbs, h100, h103, h106, h108, h10a, h10c]
      simp only [x86ZeroizeTrace, hp0, ↓reduceIte, List.nil_append, List.cons_append]
      refine X86.Entails.trans (by sep_perm :
        X86.Entails
          (X86.codeAt x86TextBase x86TextBytes ∗
            X86.regsOwn (rb4.writeReg64 .rsp (rsp + 8#64)) ∗
            X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
            X86.ctTraceOwn ([.pc 0x201260#64, .pc 0x201263#64, .pc 0x201266#64, .branch false, .pc 0x201268#64] ++
              repStosbZeroTrace 0x20126a#64 buf p.toNat ++ [.pc 0x20126c#64, .memRead rsp 8]) ∗
            X86.ptsTo buf .full (List.replicate p.toNat 0#8))
          ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
            (X86.regsOwn (rb4.writeReg64 .rsp (rsp + 8#64)) ∗
              X86.retSlot rsp retAddr ∗
              X86.ptsTo buf .full (List.replicate p.toNat 0#8) ∗
              X86.ctTraceOwn ([.pc 0x201260#64, .pc 0x201263#64, .pc 0x201266#64, .branch false, .pc 0x201268#64] ++
                repStosbZeroTrace 0x20126a#64 buf p.toNat ++ [.pc 0x20126c#64, .memRead rsp 8]))))
        (X86.sepConj_elim_right _ _)

end ZeroizeReach

/-- End-to-end strict `SpecsX86.ElfLib.computesCt .classicCt .noSyscalls` for real GCC `-O2`
    compiled `ct_zeroize` (`0x201260`), exercising compiler-emitted `rep stosb` on arbitrary public
    length `p : BitVec 32`. -/
theorem ct_zeroize_elfLib_computesCt :
    cryptoAcidX86Lib.computesCt .classicCt .noSyscalls "ct_zeroize"
      (fun p _ => ⟨List.replicate p.toNat 0#8, List.length_replicate⟩)
      x86ZeroizeEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidX86_parse_exists
  refine ⟨_, 0x201260#64, hparse, cryptoAcidX86_sym_zeroize,
    cryptoAcidX86_entryInRx (by decide) (by decide), ?_⟩
  refine computesCt_noSyscalls_of_reachesEff_classicCt
    _ 0x201260#64 _ x86ZeroizeEnc
    (frozenDom := fun a => decide ((a - x86TextBase).toNat < x86TextBytes.length))
    (ctx := X86.codeAt x86TextBase x86TextBytes)
    (x86ZeroizeEnc_total (syms := syms)) (fun _ h => h)
    (fun _ hcode => codeBytesLoaded_frozenDom (elfCodeLoaded_to_textLoaded hcode))
    (fun _ hcode => codeBytesLoaded_memPool_to_codeAt x86TextBytes_len_le
      (elfCodeLoaded_to_textLoaded hcode))
    (fun cenv buf p _ => ?_)
  refine ⟨x86ZeroizeTrace cenv.rsp buf p.toNat, fun s s0 h_pre hentry hpre => ?_⟩
  rcases hpre with ⟨_, h_b, _, rfl, ⟨rfl, hrdi, hrsi⟩, hbH⟩
  rw [specsHeap_union_empty_left]
  have hlenLe : s.val.length ≤ 2 ^ 64 := by rw [s.property]; have := p.isLt; omega
  have hrsp0 : (X86Regs.ofState s0).readReg64 .rsp = cenv.rsp := congrArg CallEnv.rsp hentry.2.1
  have hrsi0 : (X86Regs.ofState s0).readReg64 .rsi = BitVec.ofNat 64 p.toNat := by
    have h1 : s0.readReg64 .rsi = p.zeroExtend 64 := hrsi
    simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64, BitVec.zeroExtend] using h1
  have hreach := ct_zeroize_reachesEff cenv.rsp cenv.retAddr buf p s.val s.property
    (X86Regs.ofState s0) hrsp0 hentry.1.2.2.2.1 hrdi hrsi0
  refine ⟨X86.ptsTo buf .full s.val, _, fun _ _ => X86.ptsTo buf .full (List.replicate p.toNat 0#8),
    fun _ _ => inferInstance, groundHoldsExact_pointsToBytes hlenLe hbH, hreach,
    fun sf _ _ hPreg _ _ hAt => ?_⟩
  rcases hPreg with ⟨hrip, hrsp', hrbx, hrbp, hr12, hr13, hr14, hr15, hdf, hmx⟩
  obtain ⟨hspec, hsub, hholds⟩ :=
    groundHoldsAt_to_pointsToBytes (by rw [List.length_replicate]; have := p.isLt; omega) hAt
  have hsysv := hentry.1
  refine ⟨hrip, ⟨by rw [hrsp']; exact congrArg (· + 8#64) hrsp0.symm, hrbx, hrbp, hr12, hr13, hr14, hr15,
    by rw [hdf]; exact hsysv.2.2.2.1,
    by rw [hmx]; rfl,
    by rw [hmx]; exact hsysv.2.2.2.2⟩,
    hspec, hsub, hholds⟩

/-! ## 6. Additional Generic x86-64 Step Combinators (32-bit ALU/ROL/Mem & 8-bit Indexed Loops) -/

private theorem mask32_getLsbD (i : Nat) (hi : i < 64) :
    (0xffffffff#64 : BitVec 64).getLsbD i = decide (i < 32) := by
  have h : ∀ j < 64, (0xffffffff#64 : BitVec 64).getLsbD j = decide (j < 32) := by decide
  exact h i hi

private theorem zeroExtend32_and_mask (v : BitVec 32) :
    v.zeroExtend 64 &&& 0xffffffff#64 = v.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have h0 : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
  rw [h0, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have := v.isLt; omega),
    Nat.mod_eq_of_lt (by have := v.isLt; omega)]

private theorem zeroExtend8_and_mask8 (v : BitVec 8) :
    v.zeroExtend 64 &&& 0xff#64 = v.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have h0 : (0xff#64 : BitVec 64).toNat = 2 ^ 8 - 1 := by decide
  rw [h0, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have := v.isLt; omega),
    Nat.mod_eq_of_lt (by have := v.isLt; omega)]

private theorem getLsbD_ge_false {n : Nat} (v : BitVec n) {i : Nat} (h : n ≤ i) :
    v.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) h))

private theorem zeroExtend8_and_hi_or (v w : BitVec 8) :
    (v.zeroExtend 64 &&& 0xffffffffffffff00#64) ||| w.zeroExtend 64 = w.zeroExtend 64 := by
  have hz : v.zeroExtend 64 &&& 0xffffffffffffff00#64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · have hm : ∀ j < 8, (0xffffffffffffff00#64 : BitVec 64).getLsbD j = false := by decide
      rw [hm i h8, Bool.and_false]
    · rw [getLsbD_ge_false v (by omega), Bool.and_false, Bool.false_and]
  rw [hz, BitVec.zero_or]

private theorem truncate32_zeroExtend32 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  ext i hi; simp

private theorem truncate8_zeroExtend8 (v : BitVec 8) : (v.zeroExtend 64).truncate 8 = v := by
  ext i hi; simp

private theorem zeroExtend32_add_eq (a b : BitVec 32) :
    (BitVec.ofNat 64 ((a.zeroExtend 64 &&& 0xffffffff#64).toNat +
      (b.zeroExtend 64 &&& 0xffffffff#64).toNat + 0) &&& 0xffffffff#64) =
      (a + b).zeroExtend 64 := by
  rw [zeroExtend32_and_mask, zeroExtend32_and_mask, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt
  have h0 : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
  rw [h0, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem zeroExtend32_xor_eq (a b : BitVec 32) :
    ((a.zeroExtend 64 ^^^ b.zeroExtend 64) &&& 0xffffffff#64) = (a ^^^ b).zeroExtend 64 := by
  have hx : a.zeroExtend 64 ^^^ b.zeroExtend 64 = (a ^^^ b).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [hx, zeroExtend32_and_mask]

private theorem zeroExtend32_or_eq (a b : BitVec 32) :
    ((a.zeroExtend 64 ||| b.zeroExtend 64) &&& 0xffffffff#64) = (a ||| b).zeroExtend 64 := by
  have ho : a.zeroExtend 64 ||| b.zeroExtend 64 = (a ||| b).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [ho, zeroExtend32_and_mask]

private theorem zeroExtend8_xor_eq (a b : BitVec 8) :
    ((a.zeroExtend 64 ^^^ b.zeroExtend 64) &&& 0xff#64) = (a ^^^ b).zeroExtend 64 := by
  have hx : a.zeroExtend 64 ^^^ b.zeroExtend 64 = (a ^^^ b).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [hx, zeroExtend8_and_mask8]

private theorem zeroExtend32_rol_eq (v : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    (((v.zeroExtend 64 <<< k) ||| (v.zeroExtend 64 >>> (32 - k))) &&& 0xffffffff#64) =
      (rotl32 v k).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, mask32_getLsbD i hi, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [rotl32, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.and_true, Bool.true_and]
    by_cases hlt : i < k
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
        show 32 - k + i < 64 by omega, Bool.true_and]
    · simp only [hlt, decide_false, Bool.not_false, show i - k < 64 by omega,
        show 32 - k + i < 64 by omega, decide_true, Bool.true_and]
  · simp only [h32, decide_false, Bool.and_false, Bool.false_and, Bool.false_or,
      getLsbD_ge_false v (i := 32 - k + i) (by omega)]

private theorem read32_of_leBytes32 {m : X86.Memory} {addr : BitVec 64} {w : BitVec 32}
    (hb : ∀ i (hi : i < (leBytes32 w).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (leBytes32 w)[i]'hi) :
    m.read32 addr = w := by
  have h0 := hb 0 (by simp [leBytes32]); have h1 := hb 1 (by simp [leBytes32])
  have h2 := hb 2 (by simp [leBytes32]); have h3 := hb 3 (by simp [leBytes32])
  simp only [AsmCore.Mem.read32]
  change m.read8 (addr + BitVec.ofNat 64 3) ++ m.read8 (addr + BitVec.ofNat 64 2) ++
    m.read8 (addr + BitVec.ofNat 64 1) ++ m.read8 (addr + BitVec.ofNat 64 0) = w
  rw [h0, h1, h2, h3]
  simp only [leBytes32, List.getElem_cons_zero, List.getElem_cons_succ]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  rw [← BitVec.getLsbD_eq_getElem]
  repeat (first | (congr 1; omega) | split)

private theorem write32_eq_writeBytes_leBytes32 (m : X86.Memory) (addr : BitVec 64) (w : BitVec 32) :
    m.write32 addr w = m.writeBytes addr (leBytes32 w) := by
  simp only [AsmCore.Mem.write32, AsmCore.Mem.writeBytes, leBytes32]
  have h0 : addr + 0#64 = addr := BitVec.add_zero addr
  have h2 : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
  simp only [h0, h2, h3]

section X86MoreSteps
open scoped _root_.X86.SepNotation

/-- Traced `mov dst32, [baseR + disp]` reading 4 bytes `leBytes32 w` into `dst := w.zeroExtend 64`. -/
private theorem step_mov32_load_disp_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst baseR : Reg64} {disp baseAddr : BitVec 64} {w : BitVec 32}
    {q : AtomSep.Dfrac} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.mov .D32 (.reg dst) (.mem (X86.MemAddr.mk .none (some baseR) none disp false false)), len))
    (hbase : rb.readReg64 baseR = baseAddr)
    (hcont : X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
      (X86.codeAt x86TextBase x86TextBytes ∗
        X86.regsOwn (rb.writeReg64 dst (w.zeroExtend 64)) ∗
        X86.ptsTo (baseAddr + disp) q (leBytes32 w) ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off),
          .memRead (baseAddr + disp) 4]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (baseAddr + disp) q (leBytes32 w) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_mem_read_ct_ctx (base := x86TextBase) (addr := baseAddr + disp) (memBs := leBytes32 w)
    x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb.writeReg64 dst (w.zeroExtend 64))
    (uf := RFlagsMask.none)
    (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off), .memRead (baseAddr + disp) 4])
    (fun s hRun hRip hRb hCan hBytes => by
      have hsBase : s.readReg64 baseR = baseAddr := (reg64_of_state hRb baseR).trans hbase
      have hcan4 : s.mem.canRead (baseAddr + disp) 4 = true := by simpa [leBytes32] using hCan
      have hr32 : s.mem.read32 (baseAddr + disp) = w := read32_of_leBytes32 hBytes
      have hva : X86.evalAddr s (X86.MemAddr.mk .none (some baseR) none disp false false) len = baseAddr + disp := by
        simp [X86.evalAddr, X86.evalEffectiveOffset, hsBase]
      have hrop : X86.readOpSize s.mem .D32 (baseAddr + disp) = some (w.zeroExtend 64) := by
        simp [X86.readOpSize, hcan4, hr32]
      have hexec : X86.execInstPure
          (.mov .D32 (.reg dst) (.mem (X86.MemAddr.mk .none (some baseR) none disp false false))) len s =
          EvalResult.pure ((s.writeReg64 dst (w.zeroExtend 64)).setRip
            (x86TextBase + BitVec.ofNat 64 (off + len))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.readOperand, X86.writeRmOperand,
          CpuState.writeRegSize, CpuState.writeReg32, CpuState.writeReg64,
          hva, hrop, truncate32_zeroExtend32, hRip, hpc, EvalResult.pure]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.rmWriteEff, hva, hcan4, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont

/-- Traced `mov [baseR + disp], src32` writing 4 bytes `leBytes32 w` onto `ptsTo (baseAddr + disp) .full oldBs`. -/
private theorem step_mov32_store_disp_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {baseR src : Reg64} {disp baseAddr : BitVec 64} {w : BitVec 32}
    {oldBs : List (BitVec 8)} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.mov .D32 (.mem (X86.MemAddr.mk .none (some baseR) none disp false false)) (.reg src), len))
    (holdLen : oldBs.length = 4)
    (hbase : rb.readReg64 baseR = baseAddr)
    (hsrc : rb.readReg64 src = w.zeroExtend 64)
    (hcont : X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (baseAddr + disp) .full (leBytes32 w) ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off),
          .memWrite (baseAddr + disp) 4]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (baseAddr + disp) .full oldBs ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_mem_write_ptsTo_ct_ctx (base := x86TextBase) (addr := baseAddr + disp)
    (oldBs := oldBs) (newBs := leBytes32 w)
    x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff)
    hpos hle15 hdec (by simp [leBytes32, holdLen]) (by simp [leBytes32])
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb) (uf := RFlagsMask.none)
    (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off), .memWrite (baseAddr + disp) 4])
    (fun s hRun hRip hRb hCw _ _ => by
      have hsBase : s.readReg64 baseR = baseAddr := (reg64_of_state hRb baseR).trans hbase
      have hsSrc : s.regs.get src = w.zeroExtend 64 := (reg64_of_state hRb src).trans hsrc
      have hcw4 : s.mem.canWrite (baseAddr + disp) 4 = true := by simpa [leBytes32] using hCw
      have hva : X86.evalAddr s (X86.MemAddr.mk .none (some baseR) none disp false false) len = baseAddr + disp := by
        simp [X86.evalAddr, X86.evalEffectiveOffset, hsBase]
      have hwop : X86.writeOpSize s.mem .D32 (baseAddr + disp) (w.zeroExtend 64) =
          some (s.mem.writeBytes (baseAddr + disp) (leBytes32 w)) := by
        simp [X86.writeOpSize, hcw4, write32_eq_writeBytes_leBytes32]
      have hexec : X86.execInstPure
          (.mov .D32 (.mem (X86.MemAddr.mk .none (some baseR) none disp false false)) (.reg src)) len s =
          EvalResult.pure ((s.setMem (s.mem.writeBytes (baseAddr + disp) (leBytes32 w))).setRip
            (x86TextBase + BitVec.ofNat 64 (off + len))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.readOperand, X86.writeRmOperand,
          CpuState.readRegSize, CpuState.readReg32, hsSrc, truncate32_zeroExtend32,
          hva, hwop, hRip, hpc, EvalResult.pure]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.memWriteEff, X86.rmWriteEff, hva, hcw4, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont

/-- Traced `add dst32, src32` on zero-extended 32-bit values `(va, vb)`. -/
private theorem step_add32_reg_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst src : Reg64} {va vb : BitVec 32} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.alu .add .D32 (.reg dst) (.reg src), len))
    (hdst : rb.readReg64 dst = va.zeroExtend 64) (hsrc : rb.readReg64 src = vb.zeroExtend 64)
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = (rb.writeReg64 dst ((va + vb).zeroExtend 64)).readReg64 r') →
      rbFinal.rflags.df = rb.rflags.df → rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let f' := (X86.computeAdd .D32 (va.zeroExtend 64) (vb.zeroExtend 64) false rb.rflags.df).2
  let r0 := rb.writeReg64 dst ((va + vb).zeroExtend 64)
  let rb' : X86Regs := { r0 with rflags := f' }
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := RFlagsMask.none) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hsd : s.regs.get dst = va.zeroExtend 64 := (reg64_of_state hRb dst).trans hdst
      have hss : s.regs.get src = vb.zeroExtend 64 := (reg64_of_state hRb src).trans hsrc
      have hfl := rflags_of_state hRb
      have hres : (X86.computeAdd .D32 (va.zeroExtend 64) (vb.zeroExtend 64) false rb.rflags.df).1 =
          (va + vb).zeroExtend 64 := by
        simpa [X86.computeAdd, X86.opSizeMask] using zeroExtend32_add_eq va vb
      have hexec : X86.execInstPure (.alu .add .D32 (.reg dst) (.reg src)) len s =
          { state := ((s.writeReg64 dst ((va + vb).zeroExtend 64)).setRFlags f').setRip
              (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := RFlagsMask.none } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize,
          CpuState.readReg32, CpuState.writeReg32, CpuState.writeReg64,
          hsd, hss, hfl, truncate32_zeroExtend32, hres, hRip, hpc, f', ↓reduceIte]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec], by rw [hexec], fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', r0, X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by simpa [rb', f', X86.computeAdd] using agreeExcept_df hag)
        (by simpa [rb', r0, X86Regs.writeReg64] using agreeExcept_mxcsr hag)

/-- Traced `xor dst32, src32` on zero-extended 32-bit values `(va, vb)`. -/
private theorem step_xor32_reg_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst src : Reg64} {va vb : BitVec 32} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.alu .xor .D32 (.reg dst) (.reg src), len))
    (hdst : rb.readReg64 dst = va.zeroExtend 64) (hsrc : rb.readReg64 src = vb.zeroExtend 64)
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = (rb.writeReg64 dst ((va ^^^ vb).zeroExtend 64)).readReg64 r') →
      rbFinal.rflags.df = rb.rflags.df → rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let f' := (X86.computeLogicFlags .D32 ((va ^^^ vb).zeroExtend 64) rb.rflags.df).1
  let r0 := rb.writeReg64 dst ((va ^^^ vb).zeroExtend 64)
  let rb' : X86Regs := { r0 with rflags := f' }
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := { af := true }) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hsd : s.regs.get dst = va.zeroExtend 64 := (reg64_of_state hRb dst).trans hdst
      have hss : s.regs.get src = vb.zeroExtend 64 := (reg64_of_state hRb src).trans hsrc
      have hfl := rflags_of_state hRb
      have hexec : X86.execInstPure (.alu .xor .D32 (.reg dst) (.reg src)) len s =
          { state := ((s.writeReg64 dst ((va ^^^ vb).zeroExtend 64)).setRFlags f').setRip
              (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := { af := true } } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize,
          CpuState.readReg32, CpuState.writeReg32, CpuState.writeReg64, X86.opSizeMask,
          hsd, hss, hfl, truncate32_zeroExtend32, zeroExtend32_xor_eq, hRip, hpc, f']
        rfl
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec], by rw [hexec], fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', r0, X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by simpa [rb', f', X86.computeLogicFlags] using agreeExcept_df hag)
        (by simpa [rb', r0, X86Regs.writeReg64] using agreeExcept_mxcsr hag)

/-- Traced `or dst32, src32` on zero-extended 32-bit values `(va, vb)`. -/
private theorem step_or32_reg_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst src : Reg64} {va vb : BitVec 32} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.alu .or .D32 (.reg dst) (.reg src), len))
    (hdst : rb.readReg64 dst = va.zeroExtend 64) (hsrc : rb.readReg64 src = vb.zeroExtend 64)
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = (rb.writeReg64 dst ((va ||| vb).zeroExtend 64)).readReg64 r') →
      rbFinal.rflags.df = rb.rflags.df → rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let f' := (X86.computeLogicFlags .D32 ((va ||| vb).zeroExtend 64) rb.rflags.df).1
  let r0 := rb.writeReg64 dst ((va ||| vb).zeroExtend 64)
  let rb' : X86Regs := { r0 with rflags := f' }
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := { af := true }) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hsd : s.regs.get dst = va.zeroExtend 64 := (reg64_of_state hRb dst).trans hdst
      have hss : s.regs.get src = vb.zeroExtend 64 := (reg64_of_state hRb src).trans hsrc
      have hfl := rflags_of_state hRb
      have hexec : X86.execInstPure (.alu .or .D32 (.reg dst) (.reg src)) len s =
          { state := ((s.writeReg64 dst ((va ||| vb).zeroExtend 64)).setRFlags f').setRip
              (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := { af := true } } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize,
          CpuState.readReg32, CpuState.writeReg32, CpuState.writeReg64, X86.opSizeMask,
          hsd, hss, hfl, truncate32_zeroExtend32, zeroExtend32_or_eq, hRip, hpc, f']
        rfl
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec], by rw [hexec], fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', r0, X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by simpa [rb', f', X86.computeLogicFlags] using agreeExcept_df hag)
        (by simpa [rb', r0, X86Regs.writeReg64] using agreeExcept_mxcsr hag)

/-- Traced `rol dst32, imm` (`0 < imm.toNat < 32`, `imm ≠ 1`) on `v.zeroExtend 64`. -/
private theorem step_rol32_imm_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst : Reg64} {imm : BitVec 8} {v : BitVec 32} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.shift .rol .D32 (.reg dst) (.imm imm), len))
    (hk0 : 0 < imm.toNat) (hk1 : imm.toNat ≠ 1) (hk32 : imm.toNat < 32)
    (hdst : rb.readReg64 dst = v.zeroExtend 64)
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = (rb.writeReg64 dst ((rotl32 v imm.toNat).zeroExtend 64)).readReg64 r') →
      rbFinal.rflags.df = rb.rflags.df → rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcnt : imm.toNat &&& 31 = imm.toNat := by
    have h1 : (31 : Nat) = 2 ^ 5 - 1 := by decide
    rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hcnt0 : (imm.toNat == 0) = false := beq_false_of_ne (by omega)
  have hcnt1 : (imm.toNat == 1) = false := beq_false_of_ne hk1
  have hne1 : (imm.toNat != 1) = true := by simp [bne, hcnt1]
  have hmod : imm.toNat % 32 = imm.toNat := Nat.mod_eq_of_lt hk32
  let rv := (rotl32 v imm.toNat).zeroExtend 64
  let f' : RFlags := { rb.rflags with cf := rv.getLsbD 0 }
  let r0 := rb.writeReg64 dst rv
  let rb' : X86Regs := { r0 with rflags := f' }
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := { of := true }) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hsd : s.regs.get dst = v.zeroExtend 64 := (reg64_of_state hRb dst).trans hdst
      have hfl := rflags_of_state hRb
      have hrol := zeroExtend32_rol_eq v imm.toNat hk0 hk32
      have hexec : X86.execInstPure (.shift .rol .D32 (.reg dst) (.imm imm)) len s =
          { state := ((s.writeReg64 dst rv).setRFlags f').setRip
              (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := { of := true } } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalShift, X86.readRmOperand,
          X86.writeRmOperand, X86.readShiftCount, CpuState.readRegSize, CpuState.writeRegSize,
          CpuState.readReg32, CpuState.writeReg32, CpuState.writeReg64, X86.OpSize.bits,
          X86.opSizeMask, hsd, hfl, truncate32_zeroExtend32,
          show (OpSize.D32 == OpSize.Q64) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          hcnt, hcnt0, hmod, hrol, hcnt1, hne1, hRip, hpc, rv, f']
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec], by rw [hexec], fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.shiftCntVals, X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?,
        show (ShiftOp.rol == ShiftOp.rcl) = false from rfl,
        show (ShiftOp.rol == ShiftOp.rcr) = false from rfl])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', r0, X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by simpa [rb', f'] using agreeExcept_df hag)
        (by simpa [rb', r0, X86Regs.writeReg64] using agreeExcept_mxcsr hag)

/-- Traced `movzx dst32, byte [baseR + idxR]` reading `[b]` at `baseAddr + idxVal`. -/
private theorem step_movzx_d32_b8_idx_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst baseR idxR : Reg64} {baseAddr idxVal : BitVec 64} {b : BitVec 8}
    {q : AtomSep.Dfrac} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.movzx .D32 .B8 dst (.mem (X86.MemAddr.mk .none (some baseR) (some (idxR, .s1)) 0#64 false false)), len))
    (hbase : rb.readReg64 baseR = baseAddr) (hidx : rb.readReg64 idxR = idxVal)
    (hcont : X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
      (X86.codeAt x86TextBase x86TextBytes ∗
        X86.regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗
        X86.ptsTo (baseAddr + idxVal) q [b] ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off),
          .memRead (baseAddr + idxVal) 1]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (baseAddr + idxVal) q [b] ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_mem_read_ct_ctx (base := x86TextBase) (addr := baseAddr + idxVal) (memBs := [b])
    x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb.writeReg64 dst (b.zeroExtend 64))
    (uf := RFlagsMask.none)
    (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off), .memRead (baseAddr + idxVal) 1])
    (fun s hRun hRip hRb hCan hBytes => by
      have hsB := (reg64_of_state hRb baseR).trans hbase
      have hsI := (reg64_of_state hRb idxR).trans hidx
      have hcan1 : s.mem.canRead (baseAddr + idxVal) 1 = true := hCan
      have hr8 : s.mem.read8 (baseAddr + idxVal) = b := by
        simpa [BitVec.add_zero] using hBytes 0 (by simp)
      have hva : X86.evalAddr s (X86.MemAddr.mk .none (some baseR) (some (idxR, .s1)) 0#64 false false) len =
          baseAddr + idxVal := by
        simp [X86.evalAddr, X86.evalEffectiveOffset, hsB, hsI, X86.Scale.shift]
      have hrop : X86.readOpSize s.mem .B8 (baseAddr + idxVal) = some (b.zeroExtend 64) := by
        simp [X86.readOpSize, hcan1, hr8]
      have htr : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
        ext i hi; by_cases h8 : i < 8 <;> simp [h8]
      have hexec : X86.execInstPure
          (.movzx .D32 .B8 dst (.mem (X86.MemAddr.mk .none (some baseR) (some (idxR, .s1)) 0#64 false false))) len s =
          EvalResult.pure ((s.writeReg64 dst (b.zeroExtend 64)).setRip
            (x86TextBase + BitVec.ofNat 64 (off + len))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.readRmOperand,
          CpuState.writeRegSize, CpuState.writeReg32, CpuState.writeReg64,
          hva, hrop, htr, hRip, hpc, EvalResult.pure]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.memReadEff, X86.rmReadEff, hva, hcan1, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont

/-- Traced `xor dst8, byte [baseR + idxR]` (for low-byte `dst8`, `dst8.isHigh = false`, whose
    enclosing 64-bit reg currently holds `va.zeroExtend 64`). -/
private theorem step_xor_b8_idx_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst8 : Reg8} {baseR idxR : Reg64} {baseAddr idxVal : BitVec 64}
    {va vb : BitVec 8} {q : AtomSep.Dfrac} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.alu .xor .B8 (.reg8 dst8) (.mem (X86.MemAddr.mk .none (some baseR) (some (idxR, .s1)) 0#64 false false)), len))
    (hlow : dst8.isHigh = false)
    (hdst : rb.readReg64 dst8.toReg64 = va.zeroExtend 64)
    (hbase : rb.readReg64 baseR = baseAddr) (hidx : rb.readReg64 idxR = idxVal)
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = (rb.writeReg64 dst8.toReg64 ((va ^^^ vb).zeroExtend 64)).readReg64 r') →
      rbFinal.rflags.df = rb.rflags.df → rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ptsTo (baseAddr + idxVal) q [vb] ∗
          X86.ctUnboundedCtx ∗
          X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off),
            .memRead (baseAddr + idxVal) 1]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (baseAddr + idxVal) q [vb] ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let f' := (X86.computeLogicFlags .B8 ((va ^^^ vb).zeroExtend 64) rb.rflags.df).1
  let r0 := rb.writeReg64 dst8.toReg64 ((va ^^^ vb).zeroExtend 64)
  let rb' : X86Regs := { r0 with rflags := f' }
  refine step_mem_read_ct_ctx (base := x86TextBase) (addr := baseAddr + idxVal) (memBs := [vb])
    x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := { af := true })
    (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off), .memRead (baseAddr + idxVal) 1])
    (fun s hRun hRip hRb hCan hBytes => by
      have hsD : s.regs.get dst8.toReg64 = va.zeroExtend 64 := (reg64_of_state hRb dst8.toReg64).trans hdst
      have hsB := (reg64_of_state hRb baseR).trans hbase
      have hsI := (reg64_of_state hRb idxR).trans hidx
      have hfl := rflags_of_state hRb
      have hcan1 : s.mem.canRead (baseAddr + idxVal) 1 = true := hCan
      have hr8 : s.mem.read8 (baseAddr + idxVal) = vb := by
        simpa [BitVec.add_zero] using hBytes 0 (by simp)
      have hva : X86.evalAddr s (X86.MemAddr.mk .none (some baseR) (some (idxR, .s1)) 0#64 false false) len =
          baseAddr + idxVal := by
        simp [X86.evalAddr, X86.evalEffectiveOffset, hsB, hsI, X86.Scale.shift]
      have hrop : X86.readOpSize s.mem .B8 (baseAddr + idxVal) = some (vb.zeroExtend 64) := by
        simp [X86.readOpSize, hcan1, hr8]
      have hsDst8 : s.readReg8 dst8 = va := by
        simp only [CpuState.readReg8, hlow, Bool.false_eq_true, ↓reduceIte, hsD]
        exact truncate8_zeroExtend8 va
      have hexec : X86.execInstPure
          (.alu .xor .B8 (.reg8 dst8) (.mem (X86.MemAddr.mk .none (some baseR) (some (idxR, .s1)) 0#64 false false))) len s =
          { state := ((s.writeReg64 dst8.toReg64 ((va ^^^ vb).zeroExtend 64)).setRFlags f').setRip
              (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := { af := true } } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, CpuState.writeReg8, CpuState.writeReg64,
          X86.opSizeMask, hlow, Bool.false_eq_true, ↓reduceIte,
          hsDst8, hsD, hva, hrop, hfl, zeroExtend8_xor_eq, truncate8_zeroExtend8,
          zeroExtend8_and_hi_or, hRip, hpc, f']
        rfl
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec], by rw [hexec], fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.rmRmwEff, hva, hcan1, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', r0, X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by simpa [rb', f', X86.computeLogicFlags] using agreeExcept_df hag)
        (by simpa [rb', r0, X86Regs.writeReg64] using agreeExcept_mxcsr hag)

/-- Traced `mov byte [baseR + idxR], src8` writing `[b]` onto `ptsTo (baseAddr + idxVal) .full [oldB]`. -/
private theorem step_mov_b8_store_idx_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {baseR idxR : Reg64} {src8 : Reg8} {baseAddr idxVal : BitVec 64}
    {oldB b : BitVec 8} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.mov .B8 (.mem (X86.MemAddr.mk .none (some baseR) (some (idxR, .s1)) 0#64 false false)) (.reg8 src8), len))
    (hlow : src8.isHigh = false)
    (hbase : rb.readReg64 baseR = baseAddr) (hidx : rb.readReg64 idxR = idxVal)
    (hsrc : rb.readReg64 src8.toReg64 = b.zeroExtend 64)
    (hcont : X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (baseAddr + idxVal) .full [b] ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off),
          .memWrite (baseAddr + idxVal) 1]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (baseAddr + idxVal) .full [oldB] ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_mem_write_ptsTo_ct_ctx (base := x86TextBase) (addr := baseAddr + idxVal)
    (oldBs := [oldB]) (newBs := [b])
    x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff)
    hpos hle15 hdec rfl (by simp)
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb) (uf := RFlagsMask.none)
    (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off), .memWrite (baseAddr + idxVal) 1])
    (fun s hRun hRip hRb hCw _ _ => by
      have hsB := (reg64_of_state hRb baseR).trans hbase
      have hsI := (reg64_of_state hRb idxR).trans hidx
      have hsS : s.regs.get src8.toReg64 = b.zeroExtend 64 := (reg64_of_state hRb src8.toReg64).trans hsrc
      have hcw1 : s.mem.canWrite (baseAddr + idxVal) 1 = true := hCw
      have hva : X86.evalAddr s (X86.MemAddr.mk .none (some baseR) (some (idxR, .s1)) 0#64 false false) len =
          baseAddr + idxVal := by
        simp [X86.evalAddr, X86.evalEffectiveOffset, hsB, hsI, X86.Scale.shift]
      have hsSrc8 : s.readReg8 src8 = b := by
        simp only [CpuState.readReg8, hlow, Bool.false_eq_true, ↓reduceIte, hsS]
        exact truncate8_zeroExtend8 b
      have hwop : X86.writeOpSize s.mem .B8 (baseAddr + idxVal) (b.zeroExtend 64) =
          some (s.mem.writeBytes (baseAddr + idxVal) [b]) := by
        simp [X86.writeOpSize, hcw1, AsmCore.Mem.writeBytes]
      have hexec : X86.execInstPure
          (.mov .B8 (.mem (X86.MemAddr.mk .none (some baseR) (some (idxR, .s1)) 0#64 false false)) (.reg8 src8)) len s =
          EvalResult.pure ((s.setMem (s.mem.writeBytes (baseAddr + idxVal) [b])).setRip
            (x86TextBase + BitVec.ofNat 64 (off + len))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.readOperand, X86.writeRmOperand,
          hsSrc8, hva, hwop, hRip, hpc, EvalResult.pure]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.memWriteEff, X86.rmWriteEff, hva, hcw1, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont

/-- Traced `add r64, 1` incrementing `r` by `1#64`. -/
private theorem step_add64_imm1_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {r : Reg64} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.alu .add .Q64 (.reg r) (.imm 1#64), len))
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = (rb.writeReg64 r (rb.readReg64 r + 1#64)).readReg64 r') →
      rbFinal.rflags.df = rb.rflags.df → rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let f' := (X86.computeAdd .Q64 (rb.readReg64 r) 1#64 false rb.rflags.df).2
  let r0 := rb.writeReg64 r (rb.readReg64 r + 1#64)
  let rb' : X86Regs := { r0 with rflags := f' }
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := RFlagsMask.none) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hr := reg64_of_state hRb r
      have hfl := rflags_of_state hRb
      have hm : ∀ x : BitVec 64, x &&& 0xffffffffffffffff#64 = x := fun _ => BitVec.and_allOnes
      have hres : (X86.computeAdd .Q64 (rb.readReg64 r) 1#64 false rb.rflags.df).1 =
          rb.readReg64 r + 1#64 := by
        simp only [X86.computeAdd, X86.opSizeMask, hm]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hexec : X86.execInstPure (.alu .add .Q64 (.reg r) (.imm 1#64)) len s =
          { state := ((s.writeReg64 r (rb.readReg64 r + 1#64)).setRFlags f').setRip
              (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := RFlagsMask.none } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize,
          X86.opSizeMask, hm, hr, hfl, hres, hRip, hpc, f', ↓reduceIte]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec], by rw [hexec], fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', r0, X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by simpa [rb', f', X86.computeAdd] using agreeExcept_df hag)
        (by simpa [rb', r0, X86Regs.writeReg64] using agreeExcept_mxcsr hag)

/-- Traced `cmp lhs64, rhs64` setting `zf = (rb.readReg64 lhs == rb.readReg64 rhs)`. -/
private theorem step_cmp64_reg_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {lhs rhs : Reg64} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.alu .cmp .Q64 (.reg lhs) (.reg rhs), len))
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = rb.readReg64 r') →
      rbFinal.rflags.zf = (rb.readReg64 lhs == rb.readReg64 rhs) →
      rbFinal.rflags.df = rb.rflags.df → rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let f' := (X86.computeSub .Q64 (rb.readReg64 lhs) (rb.readReg64 rhs) false rb.rflags.df).2
  let rb' : X86Regs := { rb with rflags := f' }
  have hzfEq : f'.zf = (rb.readReg64 lhs == rb.readReg64 rhs) := by
    have hm : ∀ x : BitVec 64, x &&& 0xffffffffffffffff#64 = x := fun _ => BitVec.and_allOnes
    simp only [f', X86.computeSub, X86.opSizeMask, hm, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    by_cases h : rb.readReg64 lhs = rb.readReg64 rhs
    · simp [h]
    · have hne : rb.readReg64 lhs - rb.readReg64 rhs ≠ 0#64 := fun heq =>
        h (by rw [← BitVec.sub_add_cancel (rb.readReg64 lhs) (rb.readReg64 rhs), heq, BitVec.zero_add])
      rw [beq_false_of_ne hne, beq_false_of_ne h]
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := RFlagsMask.none) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hl := reg64_of_state hRb lhs
      have hr := reg64_of_state hRb rhs
      have hfl := rflags_of_state hRb
      have hexec : X86.execInstPure (.alu .cmp .Q64 (.reg lhs) (.reg rhs)) len s =
          { state := (s.setRFlags f').setRip (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := RFlagsMask.none } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, CpuState.readRegSize, hl, hr, hfl, hRip, hpc, f',
          Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec], by rw [hexec], fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.opReadEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by rw [agreeExcept_zf hag rfl]; exact hzfEq)
        (by simpa [rb', f', X86.computeSub] using agreeExcept_df hag)
        (by simpa [rb'] using agreeExcept_mxcsr hag)

/-- Traced `cmp lhs64, imm64` setting `zf = (rb.readReg64 lhs == imm)`. -/
private theorem step_cmp64_imm_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {lhs : Reg64} {imm : BitVec 64} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) =
      some (.alu .cmp .Q64 (.reg lhs) (.imm imm), len))
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = rb.readReg64 r') →
      rbFinal.rflags.zf = (rb.readReg64 lhs == imm) →
      rbFinal.rflags.df = rb.rflags.df → rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let f' := (X86.computeSub .Q64 (rb.readReg64 lhs) imm false rb.rflags.df).2
  let rb' : X86Regs := { rb with rflags := f' }
  have hzfEq : f'.zf = (rb.readReg64 lhs == imm) := by
    have hm : ∀ x : BitVec 64, x &&& 0xffffffffffffffff#64 = x := fun _ => BitVec.and_allOnes
    simp only [f', X86.computeSub, X86.opSizeMask, hm, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    by_cases h : rb.readReg64 lhs = imm
    · simp [h]
    · have hne : rb.readReg64 lhs - imm ≠ 0#64 := fun heq =>
        h (by rw [← BitVec.sub_add_cancel (rb.readReg64 lhs) imm, heq, BitVec.zero_add])
      rw [beq_false_of_ne hne, beq_false_of_ne h]
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := RFlagsMask.none) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hl := reg64_of_state hRb lhs
      have hfl := rflags_of_state hRb
      have hm : ∀ x : BitVec 64, x &&& 0xffffffffffffffff#64 = x := fun _ => BitVec.and_allOnes
      have hexec : X86.execInstPure (.alu .cmp .Q64 (.reg lhs) (.imm imm)) len s =
          { state := (s.setRFlags f').setRip (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := RFlagsMask.none } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, CpuState.readRegSize, X86.opSizeMask, hm, hl, hfl, hRip, hpc, f',
          Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec], by rw [hexec], fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.opReadEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by rw [agreeExcept_zf hag rfl]; exact hzfEq)
        (by simpa [rb', f', X86.computeSub] using agreeExcept_df hag)
        (by simpa [rb'] using agreeExcept_mxcsr hag)

end X86MoreSteps

/-! ## 7. Real Compiled `chacha20_quarter_round` (`0x201160`, 21 insns) -/

private theorem dec_x86_qr_00 :
    X86.decode ((x86TextBytes.drop 0x00).take 3) =
      some (.mov .D32 (.reg .rax) (.mem { seg := .none, base := some .rdi, index := none, disp := 4#64, ripRel := false, addr32 := false }), 3) := by decide +kernel
private theorem dec_x86_qr_03 :
    X86.decode ((x86TextBytes.drop 0x03).take 2) =
      some (.mov .D32 (.reg .rsi) (.mem { seg := .none, base := some .rdi, index := none, disp := 0#64, ripRel := false, addr32 := false }), 2) := by decide +kernel
private theorem dec_x86_qr_05 :
    X86.decode ((x86TextBytes.drop 0x05).take 3) =
      some (.mov .D32 (.reg .rdx) (.mem { seg := .none, base := some .rdi, index := none, disp := 12#64, ripRel := false, addr32 := false }), 3) := by decide +kernel
private theorem dec_x86_qr_08 :
    X86.decode ((x86TextBytes.drop 0x08).take 3) =
      some (.mov .D32 (.reg .rcx) (.mem { seg := .none, base := some .rdi, index := none, disp := 8#64, ripRel := false, addr32 := false }), 3) := by decide +kernel
private theorem dec_x86_qr_0b :
    X86.decode ((x86TextBytes.drop 0x0b).take 2) = some (.alu .add .D32 (.reg .rsi) (.reg .rax), 2) := by decide +kernel
private theorem dec_x86_qr_0d :
    X86.decode ((x86TextBytes.drop 0x0d).take 2) = some (.alu .xor .D32 (.reg .rdx) (.reg .rsi), 2) := by decide +kernel
private theorem dec_x86_qr_0f :
    X86.decode ((x86TextBytes.drop 0x0f).take 3) = some (.shift .rol .D32 (.reg .rdx) (.imm 0x10#8), 3) := by decide +kernel
private theorem dec_x86_qr_12 :
    X86.decode ((x86TextBytes.drop 0x12).take 2) = some (.alu .add .D32 (.reg .rcx) (.reg .rdx), 2) := by decide +kernel
private theorem dec_x86_qr_14 :
    X86.decode ((x86TextBytes.drop 0x14).take 2) = some (.alu .xor .D32 (.reg .rax) (.reg .rcx), 2) := by decide +kernel
private theorem dec_x86_qr_16 :
    X86.decode ((x86TextBytes.drop 0x16).take 3) = some (.shift .rol .D32 (.reg .rax) (.imm 0x0c#8), 3) := by decide +kernel
private theorem dec_x86_qr_19 :
    X86.decode ((x86TextBytes.drop 0x19).take 2) = some (.alu .add .D32 (.reg .rsi) (.reg .rax), 2) := by decide +kernel
private theorem dec_x86_qr_1b :
    X86.decode ((x86TextBytes.drop 0x1b).take 2) = some (.alu .xor .D32 (.reg .rdx) (.reg .rsi), 2) := by decide +kernel
private theorem dec_x86_qr_1d :
    X86.decode ((x86TextBytes.drop 0x1d).take 2) =
      some (.mov .D32 (.mem { seg := .none, base := some .rdi, index := none, disp := 0#64, ripRel := false, addr32 := false }) (.reg .rsi), 2) := by decide +kernel
private theorem dec_x86_qr_1f :
    X86.decode ((x86TextBytes.drop 0x1f).take 3) = some (.shift .rol .D32 (.reg .rdx) (.imm 0x08#8), 3) := by decide +kernel
private theorem dec_x86_qr_22 :
    X86.decode ((x86TextBytes.drop 0x22).take 2) = some (.alu .add .D32 (.reg .rcx) (.reg .rdx), 2) := by decide +kernel
private theorem dec_x86_qr_24 :
    X86.decode ((x86TextBytes.drop 0x24).take 3) =
      some (.mov .D32 (.mem { seg := .none, base := some .rdi, index := none, disp := 12#64, ripRel := false, addr32 := false }) (.reg .rdx), 3) := by decide +kernel
private theorem dec_x86_qr_27 :
    X86.decode ((x86TextBytes.drop 0x27).take 2) = some (.alu .xor .D32 (.reg .rax) (.reg .rcx), 2) := by decide +kernel
private theorem dec_x86_qr_29 :
    X86.decode ((x86TextBytes.drop 0x29).take 3) =
      some (.mov .D32 (.mem { seg := .none, base := some .rdi, index := none, disp := 8#64, ripRel := false, addr32 := false }) (.reg .rcx), 3) := by decide +kernel
private theorem dec_x86_qr_2c :
    X86.decode ((x86TextBytes.drop 0x2c).take 3) = some (.shift .rol .D32 (.reg .rax) (.imm 0x07#8), 3) := by decide +kernel
private theorem dec_x86_qr_2f :
    X86.decode ((x86TextBytes.drop 0x2f).take 3) =
      some (.mov .D32 (.mem { seg := .none, base := some .rdi, index := none, disp := 4#64, ripRel := false, addr32 := false }) (.reg .rax), 3) := by decide +kernel
private theorem slice_x86_qr_32 :
    (x86TextBytes.drop 0x32).take 1 = [0xC3#8] := by decide +kernel

/-- Exact public `.classicCt` effect trace of `chacha20_quarter_round` (`0x201160..0x201192`). -/
def x86QrTrace (rsp stPtr : BitVec 64) : List X86.Effect :=
  [ .pc 0x201160#64, .memRead (stPtr + 4#64) 4,
    .pc 0x201163#64, .memRead (stPtr + 0#64) 4,
    .pc 0x201165#64, .memRead (stPtr + 12#64) 4,
    .pc 0x201168#64, .memRead (stPtr + 8#64) 4,
    .pc 0x20116b#64, .pc 0x20116d#64, .pc 0x20116f#64,
    .pc 0x201172#64, .pc 0x201174#64, .pc 0x201176#64,
    .pc 0x201179#64, .pc 0x20117b#64,
    .pc 0x20117d#64, .memWrite (stPtr + 0#64) 4,
    .pc 0x20117f#64, .pc 0x201182#64,
    .pc 0x201184#64, .memWrite (stPtr + 12#64) 4,
    .pc 0x201187#64,
    .pc 0x201189#64, .memWrite (stPtr + 8#64) 4,
    .pc 0x20118c#64,
    .pc 0x20118f#64, .memWrite (stPtr + 4#64) 4,
    .pc 0x201192#64, .memRead rsp 8 ]

/-- SysV AMD64 `FnEncoding` for `chacha20_quarter_round(uint32_t s[4])`. -/
def x86QrEnc :
    FnEncoding (BitVec 64) Unit
      (fun _ => BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
      (fun _ => BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) where
  validLayout rsp stPtr _ :=
    rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat ∧
    stPtr.toNat + 16 ≤ X86_USER_VA_LIMIT.toNat ∧
    (∀ i, i < 8 → ¬ (0x200000 ≤ (rsp + BitVec.ofNat 64 i).toNat ∧
      (rsp + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < 16 → ¬ (0x200000 ≤ (stPtr + BitVec.ofNat 64 i).toNat ∧
      (stPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    rangesDisjoint rsp 8 stPtr 16
  pre stPtr _ s s0 :=
    ⌜s0.readReg64 .rdi = stPtr⌝ ∗ (stPtr ↦ₛ pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2)
  post stPtr _ _ out _ _ :=
    (stPtr ↦ₛ pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2)

private theorem x86QrEnc_total {syms} :
    x86QrEnc.TotalOnSecrets .classicCt .noSyscalls
      (SpecsX86.ElfCodeLoaded { cryptoAcidX86Desc.toElfImage cryptoAcidX86Bytes with symbols := syms })
      0x201160#64 := by
  refine totalOnSecrets_of_patchRw
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
    (mkLayout := fun _ => (0x300008#64, 0x400000#64))
    (hlayout_ok := fun _ => by
      have hr0 : (0x300008#64 : BitVec 64).toNat = 0x300008 := by decide
      have hs0 : (0x400000#64 : BitVec 64).toNat = 0x400000 := by decide
      refine ⟨by decide, by decide, by decide, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [BitVec.toNat_add, hr0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, hs0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_sub, BitVec.toNat_add, hr0, hs0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    (baseMem := fun rsp stPtr _ => mkX86ElfRwMem [(rsp, 8), (stPtr, 16)])
    (baseOs := fun _ _ _ => {})
    (baseFs := fun _ _ _ => 0#64)
    (baseGs := fun _ _ _ => 0#64)
    (mkRegs := fun cenv stPtr _ _ => (RegFile.empty.set .rsp cenv.rsp).set .rdi stPtr)
    (mkXmms := fun _ _ _ _ => XmmRegFile.empty)
    (mkPatches := fun stPtr _ s => [(stPtr, pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2)])
    (hbase_wf := fun rsp stPtr _ _ hvl =>
      ⟨mkX86ElfRwMem_userVa (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hvl.1
          · exact hvl.2.1),
       by decide, by decide, rfl, rfl, rfl,
       mkX86ElfRwMem_elfCodeLoaded _,
       fun i hi => mkX86ElfRwMem_rw_at (hvl.2.2.1 i hi) (by
         simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
         left; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by omega)]; exact hi)⟩)
    (hmkRegs_rsp := fun _ _ _ _ => rfl)
    (hpatches_disj_ret := fun rsp stPtr _ s a bs hvl hmem i hi => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩; rw [pack4u32_len]; exact hvl.2.2.2.2 i hi)
    (hbase_pre := fun rsp stPtr _ retAddr _ s _ hvl _ => by
      obtain ⟨_, _, hrspOut, hstOut, hdisj⟩ := hvl
      let bs := pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2
      have hlen : bs.length ≤ 2 ^ 64 := by rw [pack4u32_len]; decide
      let hRet := x86RwHeap rsp (AsmCore.leBytes64 retAddr)
      let hBuf := x86RwHeap stPtr bs
      have hdRB : hRet.Disjoint hBuf :=
        x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, bs, pack4u32_len] using hdisj)
      refine ⟨SpecsX86.emp, hRet.union hBuf, ?_, ?_⟩
      · refine ⟨hRet, hBuf, hdRB, rfl, x86RwHeap_holds_pointsTo64 rsp retAddr,
          ⟨hBuf, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right hBuf,
            (specsHeap_union_empty_right hBuf).symm,
            (sep_pure_left_x86 (by simp [CpuState.readReg64, RegFile.get, RegFile.set])).mpr
              (pointsToBytes_holds_of_rw_map stPtr bs hlen), rfl⟩⟩
      · simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
        have hm1_ret : hRet.Matches (patchRwBytesOnly (mkX86ElfRwMem [(rsp, 8), (stPtr, 16)]) rsp (AsmCore.leBytes64 retAddr)) := by
          refine patchRwBytesOnly_x86RwHeap_self fun a hlt => ?_
          have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
          have ha : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          exact mkX86ElfRwMem_rw_at (by rw [← ha]; exact hrspOut _ hlt8) (by
            simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl hlt8)
        have hm2_ret : hRet.Matches _ :=
          patchRwBytesOnly_x86RwHeap_other hm1_ret
            (rangesDisjoint_symm (by simp [AsmCore.leBytes64]) hlen
              (by simpa [AsmCore.leBytes64, bs, pack4u32_len] using hdisj))
        have hm2_buf : hBuf.Matches
            (patchRwBytesOnly
              (patchRwBytesOnly (mkX86ElfRwMem [(rsp, 8), (stPtr, 16)]) rsp (AsmCore.leBytes64 retAddr))
              stPtr bs) := by
          refine patchRwBytesOnly_x86RwHeap_self fun a hlt => ?_
          rw [patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]
          have hlt16 : (a - stPtr).toNat < 16 := by rwa [pack4u32_len] at hlt
          have ha : stPtr + BitVec.ofNat 64 (a - stPtr).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          exact mkX86ElfRwMem_rw_at (by rw [← ha]; exact hstOut _ hlt16) (by
            simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inr hlt16)
        exact specsHeap_matches_union hdRB hm2_ret hm2_buf)
    (hfiber := fun cenv stPtr _ s₁ R₁ s0₁ s₂ _ _ hsat₁ => by
      rcases hsat₁ with ⟨_, ⟨h_ret, _, hd1, rfl, hretH,
        ⟨_, h_R, hd2, rfl, ⟨_, h_b1, _, rfl, ⟨rfl, _⟩, hb1H⟩, hRH⟩⟩, hm₁⟩
      rw [specsHeap_union_empty_left] at hd1 hd2 hm₁
      let bs1 := pack4u32 s₁.1 s₁.2.1 s₁.2.2.1 s₁.2.2.2
      let bs2 := pack4u32 s₂.1 s₂.2.1 s₂.2.2.1 s₂.2.2.2
      have hlen1 : bs1.length ≤ 2 ^ 64 := by rw [pack4u32_len]; decide
      have hlen2 : bs2.length ≤ 2 ^ 64 := by rw [pack4u32_len]; decide
      have hlenEq : bs2.length = bs1.length := by rw [pack4u32_len, pack4u32_len]
      have hb1Eq := pointsToBytes_holds_iff_x86RwHeap hlen1 hb1H; subst hb1Eq
      let h_b2 := x86RwHeap stPtr bs2
      have hd_b2_R : h_b2.Disjoint h_R := x86RwHeap_disjoint_same_len hlenEq hd2
      have hd_ret_b1 : h_ret.Disjoint (x86RwHeap stPtr bs1) := specsHeap_disjoint_rw_union_fst hd1
      have hd_ret_R : h_ret.Disjoint h_R := specsHeap_disjoint_rw_union_snd hd1
      have hd_ret_b2 : h_ret.Disjoint h_b2 :=
        specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenEq (specsHeap_disjoint_symm hd_ret_b1))
      have hd_ret_b2R := specsHeap_disjoint_union_right hd_ret_b2 hd_ret_R
      have hm_ret := matches_union_left_x86 hd1 hm₁
      have hm_rest := matches_union_right_x86 hd1 hm₁
      have hm_b1 := matches_union_left_x86 hd2 hm_rest
      have hm_R := matches_union_right_x86 hd2 hm_rest
      have hm2_ret := patchRwBytesOnly_matches_of_rwDisjoint hm_ret (specsHeap_disjoint_symm hd_ret_b1) hlenEq
      have hm2_R := patchRwBytesOnly_matches_of_rwDisjoint hm_R hd2 hlenEq
      have hm2_b2 : h_b2.Matches (patchRwBytesOnly s0₁.mem stPtr bs2) :=
        patchRwBytesOnly_x86RwHeap_self fun a hlt => x86RwHeap_matches_rw_at hm_b1 (hlenEq ▸ hlt)
      refine ⟨R₁, h_ret.union (h_b2.union h_R), ?_, ?_⟩
      · exact ⟨h_ret, h_b2.union h_R, hd_ret_b2R, rfl, hretH,
          ⟨h_b2, h_R, hd_b2_R, rfl,
            (sep_pure_left_x86 (by simp [CpuState.readReg64, RegFile.get, RegFile.set])).mpr
              (pointsToBytes_holds_of_rw_map stPtr bs2 hlen2), hRH⟩⟩
      · simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
        exact specsHeap_matches_union hd_ret_b2R hm2_ret (specsHeap_matches_union hd_b2_R hm2_b2 hm2_R))

section QrReach
open scoped _root_.X86.SepNotation

private theorem ptsTo_pack4u32_split (p : BitVec 64) (a b c d : BitVec 32) :
    X86.ptsTo p .full (pack4u32 a b c d) =
      (X86.ptsTo (p + 0#64) .full (leBytes32 a) ∗
        X86.ptsTo (p + 4#64) .full (leBytes32 b) ∗
        X86.ptsTo (p + 8#64) .full (leBytes32 c) ∗
        X86.ptsTo (p + 12#64) .full (leBytes32 d)) := by
  have h1 : pack4u32 a b c d = leBytes32 a ++ (leBytes32 b ++ (leBytes32 c ++ leBytes32 d)) := by
    simp [pack4u32, List.append_assoc]
  rw [h1, X86.ptsTo_append (by simp [leBytes32]), X86.ptsTo_append (by simp [leBytes32]),
    X86.ptsTo_append (by simp [leBytes32])]
  have ha0 : p + 0#64 = p := BitVec.add_zero p
  have ha4 : ∀ w : BitVec 32, BitVec.ofNat 64 (leBytes32 w).length = 4#64 := fun _ => rfl
  have ha8 : p + 4#64 + 4#64 = p + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha12 : p + 8#64 + 4#64 = p + 12#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha4 a, ha4 b, ha4 c, ha0, ha8, ha12]

private theorem chacha20_qr_x86_reachesEff (rsp retAddr stPtr : BitVec 64)
    (a b c d : BitVec 32) (rb0 : X86Regs)
    (hrsp0 : rb0.readReg64 .rsp = rsp) (hrdi0 : rb0.readReg64 .rdi = stPtr) :
    let qr := chacha20QuarterRound a b c d
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) 0x201160#64
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp retAddr ∗ X86.ptsTo stPtr .full (pack4u32 a b c d) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (fun pc' => ∃ₛ rb',
        ⌜pc' = retAddr ∧
          rb'.readReg64 .rsp = rsp + 8#64 ∧
          rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
          rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
          rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
          rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
          rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
          rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
          rb'.rflags.df = rb0.rflags.df ∧
          rb'.mxcsr = rb0.mxcsr⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗
        X86.ptsTo stPtr .full (pack4u32 qr.1 qr.2.1 qr.2.2.1 qr.2.2.2) ∗
        X86.ctTraceOwn (x86QrTrace rsp stPtr)) := by
  intro qr
  rw [ptsTo_pack4u32_split stPtr a b c d]
  have h00 : x86TextBase + BitVec.ofNat 64 0x00 = 0x201160#64 := rfl
  rw [← h00]
  -- 4 loads: eax=b, esi=a, edx=d, ecx=c
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov32_load_disp_ctx (off := 0x00) (len := 3) (dst := .rax) (baseR := .rdi) (disp := 4#64)
      (baseAddr := stPtr) (w := b) (q := .full) (rb := rb0) (ct := [])
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a) ∗
        X86.ptsTo (stPtr + 8#64) .full (leBytes32 c) ∗ X86.ptsTo (stPtr + 12#64) .full (leBytes32 d))
      (by decide) (by decide) (by decide) dec_x86_qr_00 hrdi0 ?_)
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov32_load_disp_ctx (off := 0x03) (len := 2) (dst := .rsi) (baseR := .rdi) (disp := 0#64)
      (baseAddr := stPtr) (w := a) (q := .full) (rb := rb0.writeReg64 .rax (b.zeroExtend 64))
      (ct := [] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x00), .memRead (stPtr + 4#64) 4])
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗
        X86.ptsTo (stPtr + 8#64) .full (leBytes32 c) ∗ X86.ptsTo (stPtr + 12#64) .full (leBytes32 d))
      (by decide) (by decide) (by decide) dec_x86_qr_03
      (by rw [reg64_write_ne rb0 _ (by decide)]; exact hrdi0) ?_)
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov32_load_disp_ctx (off := 0x05) (len := 3) (dst := .rdx) (baseR := .rdi) (disp := 12#64)
      (baseAddr := stPtr) (w := d) (q := .full)
      (rb := (rb0.writeReg64 .rax (b.zeroExtend 64)).writeReg64 .rsi (a.zeroExtend 64))
      (ct := ([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x00), .memRead (stPtr + 4#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x03), .memRead (stPtr + 0#64) 4])
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a) ∗
        X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗ X86.ptsTo (stPtr + 8#64) .full (leBytes32 c))
      (by decide) (by decide) (by decide) dec_x86_qr_05
      (by rw [reg64_write_ne _ _ (by decide), reg64_write_ne rb0 _ (by decide)]; exact hrdi0) ?_)
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov32_load_disp_ctx (off := 0x08) (len := 3) (dst := .rcx) (baseR := .rdi) (disp := 8#64)
      (baseAddr := stPtr) (w := c) (q := .full)
      (rb := ((rb0.writeReg64 .rax (b.zeroExtend 64)).writeReg64 .rsi (a.zeroExtend 64)).writeReg64 .rdx (d.zeroExtend 64))
      (ct := (([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x00), .memRead (stPtr + 4#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x03), .memRead (stPtr + 0#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x05), .memRead (stPtr + 12#64) 4])
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a) ∗
        X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗ X86.ptsTo (stPtr + 12#64) .full (leBytes32 d))
      (by decide) (by decide) (by decide) dec_x86_qr_08
      (by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide),
        reg64_write_ne rb0 _ (by decide)]; exact hrdi0) ?_)
  -- After 4 loads: esi=a, eax=b, ecx=c, edx=d; rdi=stPtr; all other regs = rb0
  let a1 := a + b; let d1 := rotl32 (d ^^^ a1) 16
  let c1 := c + d1; let b1 := rotl32 (b ^^^ c1) 12
  let a2 := a1 + b1; let d2 := rotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2; let b2 := rotl32 (b1 ^^^ c2) 7
  -- Pack the 4 loaded-register invariants
  let rbL := (((rb0.writeReg64 .rax (b.zeroExtend 64)).writeReg64 .rsi (a.zeroExtend 64)).writeReg64
    .rdx (d.zeroExtend 64)).writeReg64 .rcx (c.zeroExtend 64)
  have hL_keep : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → rbL.readReg64 r = rb0.readReg64 r :=
    fun r ha hs hd hc => by
      dsimp only [rbL]
      rw [reg64_write_ne _ _ hc, reg64_write_ne _ _ hd, reg64_write_ne _ _ hs, reg64_write_ne _ _ ha]
  have hL_a : rbL.readReg64 .rsi = a.zeroExtend 64 := by
    dsimp only [rbL]; rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide), reg64_write_eq]
  have hL_b : rbL.readReg64 .rax = b.zeroExtend 64 := by
    dsimp only [rbL]; rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide),
      reg64_write_ne _ _ (by decide), reg64_write_eq]
  have hL_c : rbL.readReg64 .rcx = c.zeroExtend 64 := by dsimp only [rbL]; rw [reg64_write_eq]
  have hL_d : rbL.readReg64 .rdx = d.zeroExtend 64 := by
    dsimp only [rbL]; rw [reg64_write_ne _ _ (by decide), reg64_write_eq]
  have hL_df : rbL.rflags.df = rb0.rflags.df := rfl
  have hL_mx : rbL.mxcsr = rb0.mxcsr := rfl
  -- Helper: track untouched regs across ALU/ROL steps
  -- 0x0b: add esi, eax -> esi = a1
  let ctL : List X86.Effect :=
    ((([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x00), .memRead (stPtr + 4#64) 4]) ++
      [.pc (x86TextBase + BitVec.ofNat 64 0x03), .memRead (stPtr + 0#64) 4]) ++
      [.pc (x86TextBase + BitVec.ofNat 64 0x05), .memRead (stPtr + 12#64) 4]) ++
      [.pc (x86TextBase + BitVec.ofNat 64 0x08), .memRead (stPtr + 8#64) 4]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_add32_reg_ctx (off := 0x0b) (len := 2) (rb := rbL) (ct := ctL)
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a) ∗
        X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗
        X86.ptsTo (stPtr + 8#64) .full (leBytes32 c) ∗
        X86.ptsTo (stPtr + 12#64) .full (leBytes32 d))
      (by decide) (by decide) (by decide)
      dec_x86_qr_0b hL_a hL_b fun r1 hr1 hdf1 hmx1 => ?_)
  have hr1_keep : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r1.readReg64 r = rb0.readReg64 r :=
    fun r ha hs hd hc => by rw [hr1 r, reg64_write_ne _ _ hs]; exact hL_keep r ha hs hd hc
  -- 0x0d: xor edx, esi -> edx = d ^^^ a1
  refine step_xor32_reg_ctx (off := 0x0d) (len := 2) (by decide) (by decide) (by decide) dec_x86_qr_0d
    (by rw [hr1 .rdx, reg64_write_ne _ _ (by decide)]; exact hL_d)
    (by rw [hr1 .rsi, reg64_write_eq]) fun r2 hr2 hdf2 hmx2 => ?_
  have hr2_keep : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r2.readReg64 r = rb0.readReg64 r :=
    fun r ha hs hd hc => by rw [hr2 r, reg64_write_ne _ _ hd]; exact hr1_keep r ha hs hd hc
  -- 0x0f: rol edx, 16 -> edx = d1
  refine step_rol32_imm_ctx (off := 0x0f) (len := 3) (by decide) (by decide) (by decide) dec_x86_qr_0f
    (by decide) (by decide) (by decide) (by rw [hr2 .rdx, reg64_write_eq]) fun r3 hr3 hdf3 hmx3 => ?_
  have hr3_keep : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r3.readReg64 r = rb0.readReg64 r :=
    fun r ha hs hd hc => by rw [hr3 r, reg64_write_ne _ _ hd]; exact hr2_keep r ha hs hd hc
  have hr3_a : r3.readReg64 .rsi = a1.zeroExtend 64 := by
    rw [hr3 .rsi, reg64_write_ne _ _ (by decide), hr2 .rsi, reg64_write_ne _ _ (by decide), hr1 .rsi, reg64_write_eq]
  have hr3_b : r3.readReg64 .rax = b.zeroExtend 64 := by
    rw [hr3 .rax, reg64_write_ne _ _ (by decide), hr2 .rax, reg64_write_ne _ _ (by decide),
      hr1 .rax, reg64_write_ne _ _ (by decide)]; exact hL_b
  have hr3_c : r3.readReg64 .rcx = c.zeroExtend 64 := by
    rw [hr3 .rcx, reg64_write_ne _ _ (by decide), hr2 .rcx, reg64_write_ne _ _ (by decide),
      hr1 .rcx, reg64_write_ne _ _ (by decide)]; exact hL_c
  have hr3_d : r3.readReg64 .rdx = d1.zeroExtend 64 := by rw [hr3 .rdx, reg64_write_eq]; rfl
  -- 0x12: add ecx, edx -> ecx = c1
  refine step_add32_reg_ctx (off := 0x12) (len := 2) (by decide) (by decide) (by decide) dec_x86_qr_12
    hr3_c hr3_d fun r4 hr4 hdf4 hmx4 => ?_
  -- 0x14: xor eax, ecx -> eax = b ^^^ c1
  refine step_xor32_reg_ctx (off := 0x14) (len := 2) (by decide) (by decide) (by decide) dec_x86_qr_14
    (by rw [hr4 .rax, reg64_write_ne _ _ (by decide)]; exact hr3_b)
    (by rw [hr4 .rcx, reg64_write_eq]) fun r5 hr5 hdf5 hmx5 => ?_
  -- 0x16: rol eax, 12 -> eax = b1
  refine step_rol32_imm_ctx (off := 0x16) (len := 3) (by decide) (by decide) (by decide) dec_x86_qr_16
    (by decide) (by decide) (by decide) (by rw [hr5 .rax, reg64_write_eq]) fun r6 hr6 hdf6 hmx6 => ?_
  have hr6_keep : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r6.readReg64 r = rb0.readReg64 r :=
    fun r ha hs hd hc => by
      rw [hr6 r, reg64_write_ne _ _ ha, hr5 r, reg64_write_ne _ _ ha, hr4 r, reg64_write_ne _ _ hc]
      exact hr3_keep r ha hs hd hc
  have hr6_a : r6.readReg64 .rsi = a1.zeroExtend 64 := by
    rw [hr6 .rsi, reg64_write_ne _ _ (by decide), hr5 .rsi, reg64_write_ne _ _ (by decide),
      hr4 .rsi, reg64_write_ne _ _ (by decide)]; exact hr3_a
  have hr6_b : r6.readReg64 .rax = b1.zeroExtend 64 := by rw [hr6 .rax, reg64_write_eq]; rfl
  have hr6_c : r6.readReg64 .rcx = c1.zeroExtend 64 := by
    rw [hr6 .rcx, reg64_write_ne _ _ (by decide), hr5 .rcx, reg64_write_ne _ _ (by decide), hr4 .rcx, reg64_write_eq]
  have hr6_d : r6.readReg64 .rdx = d1.zeroExtend 64 := by
    rw [hr6 .rdx, reg64_write_ne _ _ (by decide), hr5 .rdx, reg64_write_ne _ _ (by decide),
      hr4 .rdx, reg64_write_ne _ _ (by decide)]; exact hr3_d
  -- 0x19: add esi, eax -> esi = a2
  refine step_add32_reg_ctx (off := 0x19) (len := 2) (by decide) (by decide) (by decide) dec_x86_qr_19
    hr6_a hr6_b fun r7 hr7 hdf7 hmx7 => ?_
  -- 0x1b: xor edx, esi -> edx = d1 ^^^ a2
  refine step_xor32_reg_ctx (off := 0x1b) (len := 2) (by decide) (by decide) (by decide) dec_x86_qr_1b
    (by rw [hr7 .rdx, reg64_write_ne _ _ (by decide)]; exact hr6_d)
    (by rw [hr7 .rsi, reg64_write_eq]) fun r8 hr8 hdf8 hmx8 => ?_
  have hr8_keep : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r8.readReg64 r = rb0.readReg64 r :=
    fun r ha hs hd hc => by
      rw [hr8 r, reg64_write_ne _ _ hd, hr7 r, reg64_write_ne _ _ hs]; exact hr6_keep r ha hs hd hc
  -- 0x1d: mov [rdi+0], esi (store a2)
  let ct8 : List X86.Effect := (((((((ctL ++ [.pc (x86TextBase + BitVec.ofNat 64 0x0b)]) ++
    [.pc (x86TextBase + BitVec.ofNat 64 0x0d)]) ++
    [.pc (x86TextBase + BitVec.ofNat 64 0x0f)]) ++
    [.pc (x86TextBase + BitVec.ofNat 64 0x12)]) ++
    [.pc (x86TextBase + BitVec.ofNat 64 0x14)]) ++
    [.pc (x86TextBase + BitVec.ofNat 64 0x16)]) ++
    [.pc (x86TextBase + BitVec.ofNat 64 0x19)]) ++
    [.pc (x86TextBase + BitVec.ofNat 64 0x1b)]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov32_store_disp_ctx (off := 0x1d) (len := 2) (baseR := .rdi) (src := .rsi) (disp := 0#64)
      (baseAddr := stPtr) (oldBs := leBytes32 a) (rb := r8) (ct := ct8)
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗
        X86.ptsTo (stPtr + 8#64) .full (leBytes32 c) ∗ X86.ptsTo (stPtr + 12#64) .full (leBytes32 d))
      (by decide) (by decide) (by decide) dec_x86_qr_1d (by simp [leBytes32])
      ((hr8_keep .rdi (by decide) (by decide) (by decide) (by decide)).trans hrdi0)
      (by rw [hr8 .rsi, reg64_write_ne _ _ (by decide), hr7 .rsi, reg64_write_eq]) ?_)
  -- 0x1f: rol edx, 8 -> edx = d2
  let ct8s : List X86.Effect := ct8 ++ [.pc (x86TextBase + BitVec.ofNat 64 0x1d), .memWrite (stPtr + 0#64) 4]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_rol32_imm_ctx (off := 0x1f) (len := 3) (rb := r8) (ct := ct8s)
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2) ∗
        X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗
        X86.ptsTo (stPtr + 8#64) .full (leBytes32 c) ∗
        X86.ptsTo (stPtr + 12#64) .full (leBytes32 d))
      (by decide) (by decide) (by decide) dec_x86_qr_1f
      (by decide) (by decide) (by decide) (by rw [hr8 .rdx, reg64_write_eq]) fun r9 hr9 hdf9 hmx9 => ?_)
  -- 0x22: add ecx, edx -> ecx = c2
  refine step_add32_reg_ctx (off := 0x22) (len := 2) (by decide) (by decide) (by decide) dec_x86_qr_22
    (by rw [hr9 .rcx, reg64_write_ne _ _ (by decide), hr8 .rcx, reg64_write_ne _ _ (by decide),
      hr7 .rcx, reg64_write_ne _ _ (by decide)]; exact hr6_c)
    (by rw [hr9 .rdx, reg64_write_eq]) fun r10 hr10 hdf10 hmx10 => ?_
  have hr10_keep : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r10.readReg64 r = rb0.readReg64 r :=
    fun r ha hs hd hc => by
      rw [hr10 r, reg64_write_ne _ _ hc, hr9 r, reg64_write_ne _ _ hd]; exact hr8_keep r ha hs hd hc
  -- 0x24: mov [rdi+12], edx (store d2)
  let ct10 : List X86.Effect := (ct8s ++ [.pc (x86TextBase + BitVec.ofNat 64 0x1f)]) ++
    [.pc (x86TextBase + BitVec.ofNat 64 0x22)]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov32_store_disp_ctx (off := 0x24) (len := 3) (baseR := .rdi) (src := .rdx) (disp := 12#64)
      (baseAddr := stPtr) (oldBs := leBytes32 d) (rb := r10) (ct := ct10)
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2) ∗
        X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗ X86.ptsTo (stPtr + 8#64) .full (leBytes32 c))
      (by decide) (by decide) (by decide) dec_x86_qr_24 (by simp [leBytes32])
      ((hr10_keep .rdi (by decide) (by decide) (by decide) (by decide)).trans hrdi0)
      (by rw [hr10 .rdx, reg64_write_ne _ _ (by decide), hr9 .rdx, reg64_write_eq]) ?_)
  -- 0x27: xor eax, ecx -> eax = b1 ^^^ c2
  let ct10s : List X86.Effect := ct10 ++ [.pc (x86TextBase + BitVec.ofNat 64 0x24), .memWrite (stPtr + 12#64) 4]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_xor32_reg_ctx (off := 0x27) (len := 2) (rb := r10) (ct := ct10s)
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2) ∗
        X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗
        X86.ptsTo (stPtr + 8#64) .full (leBytes32 c) ∗
        X86.ptsTo (stPtr + 12#64) .full (leBytes32 d2))
      (by decide) (by decide) (by decide) dec_x86_qr_27
      (by rw [hr10 .rax, reg64_write_ne _ _ (by decide), hr9 .rax, reg64_write_ne _ _ (by decide),
        hr8 .rax, reg64_write_ne _ _ (by decide), hr7 .rax, reg64_write_ne _ _ (by decide)]; exact hr6_b)
      (by rw [hr10 .rcx, reg64_write_eq]) fun r11 hr11 hdf11 hmx11 => ?_)
  have hr11_keep : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r11.readReg64 r = rb0.readReg64 r :=
    fun r ha hs hd hc => by rw [hr11 r, reg64_write_ne _ _ ha]; exact hr10_keep r ha hs hd hc
  -- 0x29: mov [rdi+8], ecx (store c2)
  let ct11 : List X86.Effect := ct10s ++ [.pc (x86TextBase + BitVec.ofNat 64 0x27)]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov32_store_disp_ctx (off := 0x29) (len := 3) (baseR := .rdi) (src := .rcx) (disp := 8#64)
      (baseAddr := stPtr) (oldBs := leBytes32 c) (rb := r11) (ct := ct11)
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2) ∗
        X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗ X86.ptsTo (stPtr + 12#64) .full (leBytes32 d2))
      (by decide) (by decide) (by decide) dec_x86_qr_29 (by simp [leBytes32])
      ((hr11_keep .rdi (by decide) (by decide) (by decide) (by decide)).trans hrdi0)
      (by rw [hr11 .rcx, reg64_write_ne _ _ (by decide), hr10 .rcx, reg64_write_eq]) ?_)
  -- 0x2c: rol eax, 7 -> eax = b2
  let ct11s : List X86.Effect := ct11 ++ [.pc (x86TextBase + BitVec.ofNat 64 0x29), .memWrite (stPtr + 8#64) 4]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_rol32_imm_ctx (off := 0x2c) (len := 3) (rb := r11) (ct := ct11s)
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2) ∗
        X86.ptsTo (stPtr + 4#64) .full (leBytes32 b) ∗
        X86.ptsTo (stPtr + 8#64) .full (leBytes32 c2) ∗
        X86.ptsTo (stPtr + 12#64) .full (leBytes32 d2))
      (by decide) (by decide) (by decide) dec_x86_qr_2c
      (by decide) (by decide) (by decide) (by rw [hr11 .rax, reg64_write_eq]) fun r12 hr12 hdf12 hmx12 => ?_)
  have hr12_keep : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r12.readReg64 r = rb0.readReg64 r :=
    fun r ha hs hd hc => by rw [hr12 r, reg64_write_ne _ _ ha]; exact hr11_keep r ha hs hd hc
  -- 0x2f: mov [rdi+4], eax (store b2)
  let ct12 : List X86.Effect := ct11s ++ [.pc (x86TextBase + BitVec.ofNat 64 0x2c)]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov32_store_disp_ctx (off := 0x2f) (len := 3) (baseR := .rdi) (src := .rax) (disp := 4#64)
      (baseAddr := stPtr) (oldBs := leBytes32 b) (rb := r12) (ct := ct12)
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2) ∗
        X86.ptsTo (stPtr + 8#64) .full (leBytes32 c2) ∗ X86.ptsTo (stPtr + 12#64) .full (leBytes32 d2))
      (by decide) (by decide) (by decide) dec_x86_qr_2f (by simp [leBytes32])
      ((hr12_keep .rdi (by decide) (by decide) (by decide) (by decide)).trans hrdi0)
      (by rw [hr12 .rax, reg64_write_eq]) ?_)
  -- 0x32: ret
  have hrsp12 : r12.readReg64 .rsp = rsp :=
    (hr12_keep .rsp (by decide) (by decide) (by decide) (by decide)).trans hrsp0
  have hdf12_0 : r12.rflags.df = rb0.rflags.df :=
    hdf12.trans (hdf11.trans (hdf10.trans (hdf9.trans (hdf8.trans (hdf7.trans
      (hdf6.trans (hdf5.trans (hdf4.trans (hdf3.trans (hdf2.trans (hdf1.trans hL_df)))))))))))
  have hmx12_0 : r12.mxcsr = rb0.mxcsr :=
    hmx12.trans (hmx11.trans (hmx10.trans (hmx9.trans (hmx8.trans (hmx7.trans
      (hmx6.trans (hmx5.trans (hmx4.trans (hmx3.trans (hmx2.trans (hmx1.trans hL_mx)))))))))))
  let ct12s : List X86.Effect := ct12 ++ [.pc (x86TextBase + BitVec.ofNat 64 0x2f), .memWrite (stPtr + 4#64) 4]
  have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
    (code := x86TextBytes) (off := 0x32) (rsp := rsp) (retAddr := retAddr) (rb := r12) (ct := ct12s)
    (F := X86.ptsTo (stPtr + 4#64) .full (leBytes32 b2) ∗
      X86.ptsTo (stPtr + 8#64) .full (leBytes32 c2) ∗
      X86.ptsTo (stPtr + 12#64) .full (leBytes32 d2) ∗
      X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2))
    x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_qr_32 hrsp12
  refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
  refine X86.pure_sepConj_elim_left fun hpc' => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (r12.writeReg64 .rsp (rsp + 8#64)))
  refine X86.pure_sepConj_intro_left ?_ ?_
  · refine ⟨hpc',
      by rw [reg64_write_eq],
      by rw [reg64_write_ne _ _ (by decide)]; exact hr12_keep .rbx (by decide) (by decide) (by decide) (by decide),
      by rw [reg64_write_ne _ _ (by decide)]; exact hr12_keep .rbp (by decide) (by decide) (by decide) (by decide),
      by rw [reg64_write_ne _ _ (by decide)]; exact hr12_keep .r12 (by decide) (by decide) (by decide) (by decide),
      by rw [reg64_write_ne _ _ (by decide)]; exact hr12_keep .r13 (by decide) (by decide) (by decide) (by decide),
      by rw [reg64_write_ne _ _ (by decide)]; exact hr12_keep .r14 (by decide) (by decide) (by decide) (by decide),
      by rw [reg64_write_ne _ _ (by decide)]; exact hr12_keep .r15 (by decide) (by decide) (by decide) (by decide),
      hdf12_0, hmx12_0⟩
  · rw [ptsTo_pack4u32_split stPtr qr.1 qr.2.1 qr.2.2.1 qr.2.2.2]
    dsimp only [ct12s, ct12, ct11s, ct11, ct10s, ct10, ct8s, ct8, ctL]
    have htr : ((((((((((((((((((((([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x00), .memRead (stPtr + 4#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x03), .memRead (stPtr + 0#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x05), .memRead (stPtr + 12#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x08), .memRead (stPtr + 8#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x0b)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x0d)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x0f)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x12)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x14)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x16)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x19)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x1b)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x1d), .memWrite (stPtr + 0#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x1f)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x22)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x24), .memWrite (stPtr + 12#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x27)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x29), .memWrite (stPtr + 8#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x2c)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x2f), .memWrite (stPtr + 4#64) 4]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x32), .memRead rsp 8]) =
        x86QrTrace rsp stPtr := by
      simp only [x86QrTrace, x86TextBase, List.nil_append, List.cons_append]; rfl
    rw [htr]
    change X86.Entails
      (X86.codeAt x86TextBase x86TextBytes ∗
        X86.regsOwn (r12.writeReg64 .rsp (rsp + 8#64)) ∗
        X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (x86QrTrace rsp stPtr) ∗
        (X86.ptsTo (stPtr + 4#64) .full (leBytes32 b2) ∗
          X86.ptsTo (stPtr + 8#64) .full (leBytes32 c2) ∗
          X86.ptsTo (stPtr + 12#64) .full (leBytes32 d2) ∗
          X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2)))
      (X86.regsOwn (r12.writeReg64 .rsp (rsp + 8#64)) ∗
        X86.retSlot rsp retAddr ∗
        (X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2) ∗
          X86.ptsTo (stPtr + 4#64) .full (leBytes32 b2) ∗
          X86.ptsTo (stPtr + 8#64) .full (leBytes32 c2) ∗
          X86.ptsTo (stPtr + 12#64) .full (leBytes32 d2)) ∗
        X86.ctTraceOwn (x86QrTrace rsp stPtr))
    refine X86.Entails.trans (by sep_perm :
      X86.Entails
        (X86.codeAt x86TextBase x86TextBytes ∗
          X86.regsOwn (r12.writeReg64 .rsp (rsp + 8#64)) ∗
          X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
          X86.ctTraceOwn (x86QrTrace rsp stPtr) ∗
          (X86.ptsTo (stPtr + 4#64) .full (leBytes32 b2) ∗
            X86.ptsTo (stPtr + 8#64) .full (leBytes32 c2) ∗
            X86.ptsTo (stPtr + 12#64) .full (leBytes32 d2) ∗
            X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2)))
        ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
          (X86.regsOwn (r12.writeReg64 .rsp (rsp + 8#64)) ∗
            X86.retSlot rsp retAddr ∗
            (X86.ptsTo (stPtr + 0#64) .full (leBytes32 a2) ∗
              X86.ptsTo (stPtr + 4#64) .full (leBytes32 b2) ∗
              X86.ptsTo (stPtr + 8#64) .full (leBytes32 c2) ∗
              X86.ptsTo (stPtr + 12#64) .full (leBytes32 d2)) ∗
            X86.ctTraceOwn (x86QrTrace rsp stPtr))))
      (X86.sepConj_elim_right _ _)

end QrReach

/-- End-to-end strict `SpecsX86.ElfLib.computesCt .classicCt .noSyscalls` for real GCC `-O2`
    compiled `chacha20_quarter_round` (`0x201160`, 21 instructions). -/
theorem chacha20_quarter_round_elfLib_computesCt :
    cryptoAcidX86Lib.computesCt .classicCt .noSyscalls "chacha20_quarter_round"
      (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2)
      x86QrEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidX86_parse_exists
  refine ⟨_, 0x201160#64, hparse, cryptoAcidX86_sym_qr,
    cryptoAcidX86_entryInRx (by decide) (by decide), ?_⟩
  refine computesCt_noSyscalls_of_reachesEff_classicCt
    _ 0x201160#64 _ x86QrEnc
    (frozenDom := fun a => decide ((a - x86TextBase).toNat < x86TextBytes.length))
    (ctx := X86.codeAt x86TextBase x86TextBytes)
    (x86QrEnc_total (syms := syms)) (fun _ h => h)
    (fun _ hcode => codeBytesLoaded_frozenDom (elfCodeLoaded_to_textLoaded hcode))
    (fun _ hcode => codeBytesLoaded_memPool_to_codeAt x86TextBytes_len_le
      (elfCodeLoaded_to_textLoaded hcode))
    (fun cenv stPtr _ _ => ?_)
  refine ⟨x86QrTrace cenv.rsp stPtr, fun s s0 h_pre hentry hpre => ?_⟩
  rcases hpre with ⟨_, h_b, _, rfl, ⟨rfl, hrdi⟩, hbH⟩
  rw [specsHeap_union_empty_left]
  have hrsp0 : (X86Regs.ofState s0).readReg64 .rsp = cenv.rsp := congrArg CallEnv.rsp hentry.2.1
  let qr := chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2
  have hreach := chacha20_qr_x86_reachesEff cenv.rsp cenv.retAddr stPtr s.1 s.2.1 s.2.2.1 s.2.2.2
    (X86Regs.ofState s0) hrsp0 hrdi
  refine ⟨X86.ptsTo stPtr .full (pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2), _,
    fun _ _ => X86.ptsTo stPtr .full (pack4u32 qr.1 qr.2.1 qr.2.2.1 qr.2.2.2),
    fun _ _ => inferInstance,
    groundHoldsExact_pointsToBytes (by rw [pack4u32_len]; decide) hbH, hreach,
    fun sf _ _ hPreg _ _ hAt => ?_⟩
  rcases hPreg with ⟨hrip, hrsp', hrbx, hrbp, hr12, hr13, hr14, hr15, hdf, hmx⟩
  obtain ⟨hspec, hsub, hholds⟩ :=
    groundHoldsAt_to_pointsToBytes (by rw [pack4u32_len]; decide) hAt
  have hsysv := hentry.1
  refine ⟨hrip, ⟨by rw [hrsp']; exact congrArg (· + 8#64) hrsp0.symm, hrbx, hrbp, hr12, hr13, hr14, hr15,
    by rw [hdf]; exact hsysv.2.2.2.1,
    by rw [hmx]; rfl,
    by rw [hmx]; exact hsysv.2.2.2.2⟩,
    hspec, hsub, hholds⟩

/-! ## 8. Real Compiled `chacha20_xor_stream` (`0x2011a0`, 13 insns, 11-byte alignment `nop`s) -/

private theorem dec_x86_xor_40 :
    X86.decode ((x86TextBytes.drop 0x40).take 3) = some (.mov .Q64 (.reg .r8) (.reg .rdx), 3) := by decide +kernel
private theorem dec_x86_xor_43 :
    X86.decode ((x86TextBytes.drop 0x43).take 3) = some (.test .Q64 (.reg .rcx) (.reg .rcx), 3) := by decide +kernel
private theorem dec_x86_xor_46 :
    X86.decode ((x86TextBytes.drop 0x46).take 2) = some (.jccRel .e 0x2c#64, 2) := by decide +kernel
private theorem dec_x86_xor_48 :
    X86.decode ((x86TextBytes.drop 0x48).take 2) = some (.alu .xor .D32 (.reg .rax) (.reg .rax), 2) := by decide +kernel
private theorem dec_x86_xor_4a :
    X86.decode ((x86TextBytes.drop 0x4a).take 11) = some (.nop, 11) := by decide +kernel
private theorem dec_x86_xor_55 :
    X86.decode ((x86TextBytes.drop 0x55).take 11) = some (.nop, 11) := by decide +kernel
private theorem dec_x86_xor_60 :
    X86.decode ((x86TextBytes.drop 0x60).take 4) =
      some (.movzx .D32 .B8 .rdx (.mem { seg := .none, base := some .rsi, index := some (.rax, .s1), disp := 0#64, ripRel := false, addr32 := false }), 4) := by decide +kernel
private theorem dec_x86_xor_64 :
    X86.decode ((x86TextBytes.drop 0x64).take 4) =
      some (.alu .xor .B8 (.reg8 .dl) (.mem { seg := .none, base := some .r8, index := some (.rax, .s1), disp := 0#64, ripRel := false, addr32 := false }), 4) := by decide +kernel
private theorem dec_x86_xor_68 :
    X86.decode ((x86TextBytes.drop 0x68).take 3) =
      some (.mov .B8 (.mem { seg := .none, base := some .rdi, index := some (.rax, .s1), disp := 0#64, ripRel := false, addr32 := false }) (.reg8 .dl), 3) := by decide +kernel
private theorem dec_x86_xor_6b :
    X86.decode ((x86TextBytes.drop 0x6b).take 4) = some (.alu .add .Q64 (.reg .rax) (.imm 1#64), 4) := by decide +kernel
private theorem dec_x86_xor_6f :
    X86.decode ((x86TextBytes.drop 0x6f).take 3) = some (.alu .cmp .Q64 (.reg .rcx) (.reg .rax), 3) := by decide +kernel
private theorem dec_x86_xor_72 :
    X86.decode ((x86TextBytes.drop 0x72).take 2) = some (.jccRel .ne 0xffffffffffffffec#64, 2) := by decide +kernel
private theorem slice_x86_xor_74 :
    (x86TextBytes.drop 0x74).take 1 = [0xC3#8] := by decide +kernel

/-- Layout for `chacha20_xor_stream(out, in, ks, len)`. -/
structure X86XorLayout where
  outPtr : BitVec 64
  inPtr  : BitVec 64
  ksPtr  : BitVec 64

/-- Secret inputs for `chacha20_xor_stream` of public length `p : BitVec 32`. -/
structure X86XorSec (p : BitVec 32) where
  out0 : { bs : List (BitVec 8) // bs.length = p.toNat }
  pt   : { bs : List (BitVec 8) // bs.length = p.toNat }
  ks   : { bs : List (BitVec 8) // bs.length = p.toNat }

/-- SysV AMD64 `FnEncoding` for `chacha20_xor_stream(out, in, ks, len)` at arbitrary public
    length `p : BitVec 32`. -/
def x86XorEnc :
    FnEncoding X86XorLayout (BitVec 32) X86XorSec
      (fun p => { bs : List (BitVec 8) // bs.length = p.toNat }) where
  validLayout rsp loc p :=
    rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat ∧
    loc.outPtr.toNat + p.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
    loc.inPtr.toNat + p.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
    loc.ksPtr.toNat + p.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
    (∀ i, i < 8 → ¬ (0x200000 ≤ (rsp + BitVec.ofNat 64 i).toNat ∧
      (rsp + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.toNat → ¬ (0x200000 ≤ (loc.outPtr + BitVec.ofNat 64 i).toNat ∧
      (loc.outPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.toNat → ¬ (0x200000 ≤ (loc.inPtr + BitVec.ofNat 64 i).toNat ∧
      (loc.inPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.toNat → ¬ (0x200000 ≤ (loc.ksPtr + BitVec.ofNat 64 i).toNat ∧
      (loc.ksPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    rangesDisjoint rsp 8 loc.outPtr p.toNat ∧
    rangesDisjoint rsp 8 loc.inPtr p.toNat ∧
    rangesDisjoint rsp 8 loc.ksPtr p.toNat ∧
    rangesDisjoint loc.outPtr p.toNat loc.inPtr p.toNat ∧
    rangesDisjoint loc.outPtr p.toNat loc.ksPtr p.toNat ∧
    rangesDisjoint loc.inPtr p.toNat loc.ksPtr p.toNat
  pre loc p s s0 :=
    ⌜s0.readReg64 .rdi = loc.outPtr ∧ s0.readReg64 .rsi = loc.inPtr ∧
      s0.readReg64 .rdx = loc.ksPtr ∧ s0.readReg64 .rcx = p.zeroExtend 64⌝ ∗
    (loc.outPtr ↦ₛ s.out0.val) ∗ (loc.inPtr ↦ₛ s.pt.val) ∗ (loc.ksPtr ↦ₛ s.ks.val)
  post loc _ s out _ _ :=
    (loc.outPtr ↦ₛ out.val) ∗ (loc.inPtr ↦ₛ s.pt.val) ∗ (loc.ksPtr ↦ₛ s.ks.val)

/-- Exact loop effect trace of `chacha20_xor_stream` from index `idx` for `rem` iterations (`rem ≥ 1`). -/
def x86XorLoopTrace (outPtr inPtr ksPtr : BitVec 64) (idx : Nat) : Nat → List X86.Effect
  | 0 => []
  | 1 =>
    let off := BitVec.ofNat 64 idx
    [.pc 0x2011c0#64, .memRead (inPtr + off) 1,
     .pc 0x2011c4#64, .memRead (ksPtr + off) 1,
     .pc 0x2011c8#64, .memWrite (outPtr + off) 1,
     .pc 0x2011cb#64, .pc 0x2011cf#64, .pc 0x2011d2#64, .branch false]
  | rem + 2 =>
    let off := BitVec.ofNat 64 idx
    [.pc 0x2011c0#64, .memRead (inPtr + off) 1,
     .pc 0x2011c4#64, .memRead (ksPtr + off) 1,
     .pc 0x2011c8#64, .memWrite (outPtr + off) 1,
     .pc 0x2011cb#64, .pc 0x2011cf#64, .pc 0x2011d2#64, .branch true] ++
      x86XorLoopTrace outPtr inPtr ksPtr (idx + 1) (rem + 1)

/-- Exact full public `.classicCt` trace of `chacha20_xor_stream` for arbitrary public length `n`. -/
def x86XorTrace (rsp : BitVec 64) (loc : X86XorLayout) (n : Nat) : List X86.Effect :=
  if n = 0 then
    [.pc 0x2011a0#64, .pc 0x2011a3#64, .pc 0x2011a6#64, .branch true,
     .pc 0x2011d4#64, .memRead rsp 8]
  else
    [.pc 0x2011a0#64, .pc 0x2011a3#64, .pc 0x2011a6#64, .branch false,
     .pc 0x2011a8#64, .pc 0x2011aa#64, .pc 0x2011b5#64] ++
      x86XorLoopTrace loc.outPtr loc.inPtr loc.ksPtr 0 n ++
      [.pc 0x2011d4#64, .memRead rsp 8]

private theorem x86XorEnc_total {syms} :
    x86XorEnc.TotalOnSecrets .classicCt .noSyscalls
      (SpecsX86.ElfCodeLoaded { cryptoAcidX86Desc.toElfImage cryptoAcidX86Bytes with symbols := syms })
      0x2011a0#64 := by
  have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
  have hdisj_sep : ∀ (a b : BitVec 64) (na nb : Nat),
      a.toNat + na ≤ b.toNat → b.toNat + nb ≤ 2 ^ 64 → rangesDisjoint a na b nb := by
    intro a b na nb hle hlt i hi hsub
    have ha := a.isLt; have hb := b.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub
    omega
  refine totalOnSecrets_of_patchRw
    (hsecNe := fun p => ⟨⟨⟨List.replicate p.toNat 0#8, List.length_replicate⟩,
      ⟨List.replicate p.toNat 0#8, List.length_replicate⟩,
      ⟨List.replicate p.toNat 0#8, List.length_replicate⟩⟩⟩)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
    (mkLayout := fun _ => (0x300008#64, ⟨0x100000000#64, 0x300000000#64, 0x500000000#64⟩))
    (hlayout_ok := fun p => by
      have hp := p.isLt
      have hr : (0x300008#64 : BitVec 64).toNat = 0x300008 := by decide
      have h1 : (0x100000000#64 : BitVec 64).toNat = 0x100000000 := by decide
      have h2 : (0x300000000#64 : BitVec 64).toNat = 0x300000000 := by decide
      have h3 : (0x500000000#64 : BitVec 64).toNat = 0x500000000 := by decide
      refine ⟨by decide, by decide, by rw [h1]; omega, by rw [h2]; omega, by rw [h3]; omega,
        fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
        hdisj_sep _ _ _ _ (by rw [hr, h1]; omega) (by rw [h1]; omega),
        hdisj_sep _ _ _ _ (by rw [hr, h2]; omega) (by rw [h2]; omega),
        hdisj_sep _ _ _ _ (by rw [hr, h3]; omega) (by rw [h3]; omega),
        hdisj_sep _ _ _ _ (by rw [h1, h2]; omega) (by rw [h2]; omega),
        hdisj_sep _ _ _ _ (by rw [h1, h3]; omega) (by rw [h3]; omega),
        hdisj_sep _ _ _ _ (by rw [h2, h3]; omega) (by rw [h3]; omega)⟩
      · rw [BitVec.toNat_add, hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    (baseMem := fun rsp loc p =>
      mkX86ElfRwMem [(rsp, 8), (loc.outPtr, p.toNat), (loc.inPtr, p.toNat), (loc.ksPtr, p.toNat)])
    (baseOs := fun _ _ _ => {})
    (baseFs := fun _ _ _ => 0#64)
    (baseGs := fun _ _ _ => 0#64)
    (mkRegs := fun cenv loc p _ =>
      ((((RegFile.empty.set .rsp cenv.rsp).set .rdi loc.outPtr).set .rsi loc.inPtr).set
        .rdx loc.ksPtr).set .rcx (p.zeroExtend 64))
    (mkXmms := fun _ _ _ _ => XmmRegFile.empty)
    (mkPatches := fun loc _ s =>
      [(loc.outPtr, s.out0.val), (loc.inPtr, s.pt.val), (loc.ksPtr, s.ks.val)])
    (hbase_wf := fun rsp loc p _ hvl =>
      ⟨mkX86ElfRwMem_userVa (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact hvl.1
          · exact hvl.2.1
          · exact hvl.2.2.1
          · exact hvl.2.2.2.1),
       by decide, by decide, rfl, rfl, rfl,
       mkX86ElfRwMem_elfCodeLoaded _,
       fun i hi => mkX86ElfRwMem_rw_at (hvl.2.2.2.2.1 i hi) (by
         simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
         left
         rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi)⟩)
    (hmkRegs_rsp := fun _ _ _ _ => rfl)
    (hpatches_disj_ret := fun rsp loc p s a bs hvl hmem i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [s.out0.property]; exact hvl.2.2.2.2.2.2.2.2.1 i hi
      · rw [s.pt.property]; exact hvl.2.2.2.2.2.2.2.2.2.1 i hi
      · rw [s.ks.property]; exact hvl.2.2.2.2.2.2.2.2.2.2.1 i hi)
    (hbase_pre := fun rsp loc p retAddr _ s _ hvl _ => by
      obtain ⟨_, _, _, _, hrOut, hoOut, hiOut, hkOut, hdRO, hdRI, hdRK, hdOI, hdOK, hdIK⟩ := hvl
      have hlen : p.toNat ≤ 2 ^ 64 := by have := p.isLt; omega
      have hlenR : (AsmCore.leBytes64 retAddr).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
      have hlo : s.out0.val.length ≤ 2 ^ 64 := by rw [s.out0.property]; exact hlen
      have hli : s.pt.val.length ≤ 2 ^ 64 := by rw [s.pt.property]; exact hlen
      have hlk : s.ks.val.length ≤ 2 ^ 64 := by rw [s.ks.property]; exact hlen
      let hRet := x86RwHeap rsp (AsmCore.leBytes64 retAddr)
      let hO := x86RwHeap loc.outPtr s.out0.val
      let hI := x86RwHeap loc.inPtr s.pt.val
      let hK := x86RwHeap loc.ksPtr s.ks.val
      have hd_IK : hI.Disjoint hK := x86RwHeap_disjoint (by simpa [s.pt.property, s.ks.property] using hdIK)
      have hd_OI : hO.Disjoint hI := x86RwHeap_disjoint (by simpa [s.out0.property, s.pt.property] using hdOI)
      have hd_OK : hO.Disjoint hK := x86RwHeap_disjoint (by simpa [s.out0.property, s.ks.property] using hdOK)
      have hd_O_IK := specsHeap_disjoint_union_right hd_OI hd_OK
      have hd_RO : hRet.Disjoint hO := x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, s.out0.property] using hdRO)
      have hd_RI : hRet.Disjoint hI := x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, s.pt.property] using hdRI)
      have hd_RK : hRet.Disjoint hK := x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, s.ks.property] using hdRK)
      have hd_R_OIK := specsHeap_disjoint_union_right hd_RO (specsHeap_disjoint_union_right hd_RI hd_RK)
      refine ⟨SpecsX86.emp, hRet.union (hO.union (hI.union hK)), ?_, ?_⟩
      · refine ⟨hRet, hO.union (hI.union hK), hd_R_OIK, rfl, x86RwHeap_holds_pointsTo64 rsp retAddr,
          ⟨hO.union (hI.union hK), SpecsX86.Heap.empty, specsHeap_disjoint_empty_right _,
            (specsHeap_union_empty_right _).symm,
            (sep_pure_left_x86 ⟨by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set]⟩).mpr
              ⟨hO, hI.union hK, hd_O_IK, rfl, pointsToBytes_holds_of_rw_map _ _ hlo,
                ⟨hI, hK, hd_IK, rfl, pointsToBytes_holds_of_rw_map _ _ hli,
                  pointsToBytes_holds_of_rw_map _ _ hlk⟩⟩, rfl⟩⟩
      · let m0 := mkX86ElfRwMem [(rsp, 8), (loc.outPtr, p.toNat), (loc.inPtr, p.toNat), (loc.ksPtr, p.toNat)]
        let m1 := patchRwBytesOnly m0 rsp (AsmCore.leBytes64 retAddr)
        let m2 := patchRwBytesOnly m1 loc.outPtr s.out0.val
        let m3 := patchRwBytesOnly m2 loc.inPtr s.pt.val
        let m4 := patchRwBytesOnly m3 loc.ksPtr s.ks.val
        have hperm_eq : ∀ a, m0.perm a = some Perm.rw ∧ m0.isLazyFree a = false →
            (m1.perm a = some Perm.rw ∧ m1.isLazyFree a = false) ∧
            (m2.perm a = some Perm.rw ∧ m2.isLazyFree a = false) ∧
            (m3.perm a = some Perm.rw ∧ m3.isLazyFree a = false) := fun a h => by
          refine ⟨⟨by rw [patchRwBytesOnly_perm]; exact h.1, by rw [patchRwBytesOnly_isLazyFree]; exact h.2⟩,
            ⟨by rw [patchRwBytesOnly_perm, patchRwBytesOnly_perm]; exact h.1,
             by rw [patchRwBytesOnly_isLazyFree, patchRwBytesOnly_isLazyFree]; exact h.2⟩,
            ⟨by rw [patchRwBytesOnly_perm, patchRwBytesOnly_perm, patchRwBytesOnly_perm]; exact h.1,
             by rw [patchRwBytesOnly_isLazyFree, patchRwBytesOnly_isLazyFree, patchRwBytesOnly_isLazyFree]; exact h.2⟩⟩
        have hm1_R : hRet.Matches m1 := patchRwBytesOnly_x86RwHeap_self fun a hlt => by
          have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
          have ha : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          exact mkX86ElfRwMem_rw_at (by rw [← ha]; exact hrOut _ hlt8) (by
            simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl hlt8)
        have hm4_R : hRet.Matches m4 :=
          patchRwBytesOnly_x86RwHeap_other
            (patchRwBytesOnly_x86RwHeap_other
              (patchRwBytesOnly_x86RwHeap_other hm1_R
                (rangesDisjoint_symm hlenR hlo (by simpa [AsmCore.leBytes64, s.out0.property] using hdRO)))
              (rangesDisjoint_symm hlenR hli (by simpa [AsmCore.leBytes64, s.pt.property] using hdRI)))
            (rangesDisjoint_symm hlenR hlk (by simpa [AsmCore.leBytes64, s.ks.property] using hdRK))
        have hm2_O : hO.Matches m2 := patchRwBytesOnly_x86RwHeap_self fun a hlt =>
          (hperm_eq a (by
            have hltp : (a - loc.outPtr).toNat < p.toNat := by rwa [s.out0.property] at hlt
            have ha : loc.outPtr + BitVec.ofNat 64 (a - loc.outPtr).toNat = a := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
            exact mkX86ElfRwMem_rw_at (by rw [← ha]; exact hoOut _ hltp) (by
              simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
              exact Or.inr (Or.inl hltp)))).1
        have hm4_O : hO.Matches m4 :=
          patchRwBytesOnly_x86RwHeap_other
            (patchRwBytesOnly_x86RwHeap_other hm2_O
              (rangesDisjoint_symm hlo hli (by simpa [s.out0.property, s.pt.property] using hdOI)))
            (rangesDisjoint_symm hlo hlk (by simpa [s.out0.property, s.ks.property] using hdOK))
        have hm3_I : hI.Matches m3 := patchRwBytesOnly_x86RwHeap_self fun a hlt =>
          (hperm_eq a (by
            have hltp : (a - loc.inPtr).toNat < p.toNat := by rwa [s.pt.property] at hlt
            have ha : loc.inPtr + BitVec.ofNat 64 (a - loc.inPtr).toNat = a := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
            exact mkX86ElfRwMem_rw_at (by rw [← ha]; exact hiOut _ hltp) (by
              simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
              exact Or.inr (Or.inr (Or.inl hltp))))).2.1
        have hm4_I : hI.Matches m4 :=
          patchRwBytesOnly_x86RwHeap_other hm3_I
            (rangesDisjoint_symm hli hlk (by simpa [s.pt.property, s.ks.property] using hdIK))
        have hm4_K : hK.Matches m4 := patchRwBytesOnly_x86RwHeap_self fun a hlt =>
          (hperm_eq a (by
            have hltp : (a - loc.ksPtr).toNat < p.toNat := by rwa [s.ks.property] at hlt
            have ha : loc.ksPtr + BitVec.ofNat 64 (a - loc.ksPtr).toNat = a := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
            exact mkX86ElfRwMem_rw_at (by rw [← ha]; exact hkOut _ hltp) (by
              simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
              exact Or.inr (Or.inr (Or.inr hltp))))).2.2
        simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
        exact specsHeap_matches_union hd_R_OIK hm4_R
          (specsHeap_matches_union hd_O_IK hm4_O (specsHeap_matches_union hd_IK hm4_I hm4_K)))
    (hfiber := fun cenv loc p s₁ R₁ s0₁ s₂ _ _ hsat₁ => by
      rcases hsat₁ with ⟨_, ⟨h_ret, _, hd_ret_rest, rfl, hretH,
        ⟨_, h_R, hd_pre_R, rfl, ⟨_, _, _, rfl, ⟨rfl, _⟩,
          ⟨h_o1, _, hd_o1_ik1, rfl, ho1H, ⟨h_i1, h_k1, hd_i1_k1, rfl, hi1H, hk1H⟩⟩⟩, hRH⟩⟩, hm₁⟩
      rw [specsHeap_union_empty_left] at hd_pre_R hd_ret_rest hm₁
      have hlp : p.toNat ≤ 2 ^ 64 := by have := p.isLt; omega
      have ho1Eq := pointsToBytes_holds_iff_x86RwHeap (by rw [s₁.out0.property]; exact hlp) ho1H; subst ho1Eq
      have hi1Eq := pointsToBytes_holds_iff_x86RwHeap (by rw [s₁.pt.property]; exact hlp) hi1H; subst hi1Eq
      have hk1Eq := pointsToBytes_holds_iff_x86RwHeap (by rw [s₁.ks.property]; exact hlp) hk1H; subst hk1Eq
      have hlenO : s₂.out0.val.length = s₁.out0.val.length := s₂.out0.property.trans s₁.out0.property.symm
      have hlenI : s₂.pt.val.length = s₁.pt.val.length := s₂.pt.property.trans s₁.pt.property.symm
      have hlenK : s₂.ks.val.length = s₁.ks.val.length := s₂.ks.property.trans s₁.ks.property.symm
      -- Pairwise disjointness among `h_ret`, `O1`, `I1`, `K1`, `h_R`
      have hd_o1_i1 := specsHeap_disjoint_rw_union_fst hd_o1_ik1
      have hd_o1_k1 := specsHeap_disjoint_rw_union_snd hd_o1_ik1
      have hd_o1_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_fst (specsHeap_disjoint_symm hd_pre_R))
      have hd_ik1_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_snd (specsHeap_disjoint_symm hd_pre_R))
      have hd_i1_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_fst (specsHeap_disjoint_symm hd_ik1_R))
      have hd_k1_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_snd (specsHeap_disjoint_symm hd_ik1_R))
      -- Clean extraction of `h_ret` disjointness from `O1`, `I1`, `K1`, `h_R`
      have hret_disj_all : h_ret.Disjoint (x86RwHeap loc.outPtr s₁.out0.val) ∧
          h_ret.Disjoint (x86RwHeap loc.inPtr s₁.pt.val) ∧
          h_ret.Disjoint (x86RwHeap loc.ksPtr s₁.ks.val) ∧
          h_ret.Disjoint h_R := by
        have hre : h_ret.Disjoint ((x86RwHeap loc.outPtr s₁.out0.val).union
            ((x86RwHeap loc.inPtr s₁.pt.val).union ((x86RwHeap loc.ksPtr s₁.ks.val).union h_R))) := by
          refine ⟨fun x => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hc => ?_⟩
          · rcases hd_ret_rest.1 x with h | h | ⟨v, hr, hu⟩
            · exact Or.inl h
            · right; left; simp only [SpecsX86.Heap.union] at h ⊢
              cases ho : (x86RwHeap loc.outPtr s₁.out0.val).phys x <;>
                cases hi : (x86RwHeap loc.inPtr s₁.pt.val).phys x <;>
                cases hk : (x86RwHeap loc.ksPtr s₁.ks.val).phys x <;>
                simp_all
            · right; right; refine ⟨v, hr, ?_⟩; simp only [SpecsX86.Heap.union] at hu ⊢
              cases ho : (x86RwHeap loc.outPtr s₁.out0.val).phys x <;>
                cases hi : (x86RwHeap loc.inPtr s₁.pt.val).phys x <;>
                cases hk : (x86RwHeap loc.ksPtr s₁.ks.val).phys x <;>
                simp_all
          · rcases hd_ret_rest.2.1 γ with h | h
            · exact Or.inl h
            · right; simpa [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap] using h
          · rcases hd_ret_rest.2.2.1 γ k with h | h
            · exact Or.inl h
            · right; simpa [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap] using h
          · rcases hc with ⟨ha, hf⟩ | ⟨ha, hf⟩
            · exact hd_ret_rest.2.2.2 γ m k v (Or.inl ⟨ha, by simpa [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap] using hf⟩)
            · exact hd_ret_rest.2.2.2 γ m k v (Or.inr ⟨by simpa [SpecsX86.Heap.union, x86RwHeap, ofGroundHeap] using ha, hf⟩)
        have h1 := specsHeap_disjoint_rw_union_snd hre
        have h2 := specsHeap_disjoint_rw_union_snd h1
        exact ⟨specsHeap_disjoint_rw_union_fst hre, specsHeap_disjoint_rw_union_fst h1,
          specsHeap_disjoint_rw_union_fst h2, specsHeap_disjoint_rw_union_snd h2⟩
      obtain ⟨hdRO1, hdRI1, hdRK1, hdRR⟩ := hret_disj_all
      let hO2 := x86RwHeap loc.outPtr s₂.out0.val
      let hI2 := x86RwHeap loc.inPtr s₂.pt.val
      let hK2 := x86RwHeap loc.ksPtr s₂.ks.val
      have hd_O2_I2 : hO2.Disjoint hI2 :=
        x86RwHeap_disjoint_same_len hlenO (specsHeap_disjoint_symm
          (x86RwHeap_disjoint_same_len hlenI (specsHeap_disjoint_symm hd_o1_i1)))
      have hd_O2_K2 : hO2.Disjoint hK2 :=
        x86RwHeap_disjoint_same_len hlenO (specsHeap_disjoint_symm
          (x86RwHeap_disjoint_same_len hlenK (specsHeap_disjoint_symm hd_o1_k1)))
      have hd_I2_K2 : hI2.Disjoint hK2 :=
        x86RwHeap_disjoint_same_len hlenI (specsHeap_disjoint_symm
          (x86RwHeap_disjoint_same_len hlenK (specsHeap_disjoint_symm hd_i1_k1)))
      have hd_O2_R : hO2.Disjoint h_R := x86RwHeap_disjoint_same_len hlenO hd_o1_R
      have hd_I2_R : hI2.Disjoint h_R := x86RwHeap_disjoint_same_len hlenI hd_i1_R
      have hd_K2_R : hK2.Disjoint h_R := x86RwHeap_disjoint_same_len hlenK hd_k1_R
      have hd_RO2 : h_ret.Disjoint hO2 :=
        specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenO (specsHeap_disjoint_symm hdRO1))
      have hd_RI2 : h_ret.Disjoint hI2 :=
        specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenI (specsHeap_disjoint_symm hdRI1))
      have hd_RK2 : h_ret.Disjoint hK2 :=
        specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenK (specsHeap_disjoint_symm hdRK1))
      have hd_O2_IK2 := specsHeap_disjoint_union_right hd_O2_I2 hd_O2_K2
      have hd_pre2_R : (hO2.union (hI2.union hK2)).Disjoint h_R :=
        specsHeap_disjoint_symm (specsHeap_disjoint_union_right (specsHeap_disjoint_symm hd_O2_R)
          (specsHeap_disjoint_union_right (specsHeap_disjoint_symm hd_I2_R) (specsHeap_disjoint_symm hd_K2_R)))
      have hd_ret_all2 : h_ret.Disjoint ((hO2.union (hI2.union hK2)).union h_R) :=
        specsHeap_disjoint_union_right (specsHeap_disjoint_union_right hd_RO2
          (specsHeap_disjoint_union_right hd_RI2 hd_RK2)) hdRR
      -- Matches extraction on `s0₁.mem`
      have hm_ret := matches_union_left_x86 hd_ret_rest hm₁
      have hm_preR := matches_union_right_x86 hd_ret_rest hm₁
      have hm_pre := matches_union_left_x86 hd_pre_R hm_preR
      have hm_R := matches_union_right_x86 hd_pre_R hm_preR
      have hm_o1 := matches_union_left_x86 hd_o1_ik1 hm_pre
      have hm_ik1 := matches_union_right_x86 hd_o1_ik1 hm_pre
      have hm_i1 := matches_union_left_x86 hd_i1_k1 hm_ik1
      have hm_k1 := matches_union_right_x86 hd_i1_k1 hm_ik1
      let m1 := patchRwBytesOnly s0₁.mem loc.outPtr s₂.out0.val
      let m2 := patchRwBytesOnly m1 loc.inPtr s₂.pt.val
      let m3 := patchRwBytesOnly m2 loc.ksPtr s₂.ks.val
      have hm3_ret : h_ret.Matches m3 :=
        patchRwBytesOnly_matches_of_rwDisjoint
          (patchRwBytesOnly_matches_of_rwDisjoint
            (patchRwBytesOnly_matches_of_rwDisjoint hm_ret (specsHeap_disjoint_symm hdRO1) hlenO)
            (specsHeap_disjoint_symm hdRI1) hlenI)
          (specsHeap_disjoint_symm hdRK1) hlenK
      have hm3_R : h_R.Matches m3 :=
        patchRwBytesOnly_matches_of_rwDisjoint
          (patchRwBytesOnly_matches_of_rwDisjoint
            (patchRwBytesOnly_matches_of_rwDisjoint hm_R hd_o1_R hlenO) hd_i1_R hlenI) hd_k1_R hlenK
      have hm1_O2 : hO2.Matches m1 :=
        patchRwBytesOnly_x86RwHeap_self fun a hlt => x86RwHeap_matches_rw_at hm_o1 (hlenO ▸ hlt)
      have hm3_O2 : hO2.Matches m3 :=
        patchRwBytesOnly_matches_of_rwDisjoint
          (patchRwBytesOnly_matches_of_rwDisjoint hm1_O2
            (specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenO hd_o1_i1)) hlenI)
          (specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenO hd_o1_k1)) hlenK
      have hm2_I2 : hI2.Matches m2 := patchRwBytesOnly_x86RwHeap_self fun a hlt => by
        rw [patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]
        exact x86RwHeap_matches_rw_at hm_i1 (hlenI ▸ hlt)
      have hm3_I2 : hI2.Matches m3 :=
        patchRwBytesOnly_matches_of_rwDisjoint hm2_I2
          (specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenI hd_i1_k1)) hlenK
      have hm3_K2 : hK2.Matches m3 := patchRwBytesOnly_x86RwHeap_self fun a hlt => by
        rw [patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree, patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]
        exact x86RwHeap_matches_rw_at hm_k1 (hlenK ▸ hlt)
      refine ⟨R₁, h_ret.union ((hO2.union (hI2.union hK2)).union h_R), ?_, ?_⟩
      · exact ⟨h_ret, (hO2.union (hI2.union hK2)).union h_R, hd_ret_all2, rfl, hretH,
          ⟨hO2.union (hI2.union hK2), h_R, hd_pre2_R, rfl,
            (sep_pure_left_x86 ⟨by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set]⟩).mpr
              ⟨hO2, hI2.union hK2, hd_O2_IK2, rfl,
                pointsToBytes_holds_of_rw_map _ _ (by rw [s₂.out0.property]; exact hlp),
                ⟨hI2, hK2, hd_I2_K2, rfl,
                  pointsToBytes_holds_of_rw_map _ _ (by rw [s₂.pt.property]; exact hlp),
                  pointsToBytes_holds_of_rw_map _ _ (by rw [s₂.ks.property]; exact hlp)⟩⟩, hRH⟩⟩
      · simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
        exact specsHeap_matches_union hd_ret_all2 hm3_ret
          (specsHeap_matches_union hd_pre2_R
            (specsHeap_matches_union hd_O2_IK2 hm3_O2 (specsHeap_matches_union hd_I2_K2 hm3_I2 hm3_K2)) hm3_R))

section XorReach
open scoped _root_.X86.SepNotation

private theorem x86_xor_loop_reachesEff
    (outPtr inPtr ksPtr : BitVec 64) (idx totalLen : Nat)
    (hfit : totalLen < 2 ^ 64)
    (outRem ptRem ksRem : List (BitVec 8))
    (hoLen : outRem.length = totalLen - idx)
    (hiLen : ptRem.length = totalLen - idx)
    (hkLen : ksRem.length = totalLen - idx)
    (hpos : idx < totalLen)
    (rb : X86Regs) (ct : List X86.Effect) (F : X86.SepProp)
    (hrdi : rb.readReg64 .rdi = outPtr) (hrsi : rb.readReg64 .rsi = inPtr)
    (hr8 : rb.readReg64 .r8 = ksPtr) (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 totalLen)
    (hrax : rb.readReg64 .rax = BitVec.ofNat 64 idx) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) (x86TextBase + BitVec.ofNat 64 0x60)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full outRem ∗
        X86.ptsTo (inPtr + BitVec.ofNat 64 idx) .full ptRem ∗
        X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full ksRem ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      (fun pc' => ∃ₛ rb',
        ⌜pc' = x86TextBase + BitVec.ofNat 64 0x74 ∧
          (∀ r, r ≠ .rax → r ≠ .rdx → rb'.readReg64 r = rb.readReg64 r) ∧
          rb'.rflags.df = rb.rflags.df ∧ rb'.mxcsr = rb.mxcsr⌝ ∗
        X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb' ∗
        X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full (xorBytes ptRem ksRem) ∗
        X86.ptsTo (inPtr + BitVec.ofNat 64 idx) .full ptRem ∗
        X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full ksRem ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ x86XorLoopTrace outPtr inPtr ksPtr idx (totalLen - idx)) ∗ F) := by
  induction outRem generalizing idx ptRem ksRem rb ct F with
  | nil => simp at hoLen; omega
  | cons ob otail ih =>
    cases ptRem with
    | nil => simp at hiLen; omega
    | cons pb ptail =>
      cases ksRem with
      | nil => simp at hkLen; omega
      | cons kb ktail =>
        have hlen_o : otail.length + 1 = totalLen - idx := by simpa using hoLen
        have hlen_p : ptail.length + 1 = totalLen - idx := by simpa using hiLen
        have hlen_k : ktail.length + 1 = totalLen - idx := by simpa using hkLen
        have hsplit : ∀ (base : BitVec 64) (b : BitVec 8) (t : List (BitVec 8)),
            t.length + 1 ≤ 2 ^ 64 →
            X86.ptsTo (base + BitVec.ofNat 64 idx) .full (b :: t) =
              (X86.ptsTo (base + BitVec.ofNat 64 idx) .full [b] ∗
                X86.ptsTo (base + BitVec.ofNat 64 (idx + 1)) .full t) := by
          intro base b t hle
          have h1 : b :: t = [b] ++ t := rfl
          rw [h1, X86.ptsTo_append (by simp only [List.length_singleton]; omega)]
          have haddr : base + BitVec.ofNat 64 idx + BitVec.ofNat 64 [b].length =
              base + BitVec.ofNat 64 (idx + 1) := by
            simp only [List.length_singleton, BitVec.ofNat_add, BitVec.add_assoc]
          rw [haddr]
        rw [hsplit outPtr ob otail (by omega), hsplit inPtr pb ptail (by omega),
          hsplit ksPtr kb ktail (by omega)]
        -- 0x60: movzx edx, byte[rsi+rax]
        refine X86.ReachesEff.mono_pre (by sep_perm)
          (step_movzx_d32_b8_idx_ctx (off := 0x60) (len := 4) (dst := .rdx) (baseR := .rsi) (idxR := .rax)
            (baseAddr := inPtr) (idxVal := BitVec.ofNat 64 idx)
            (b := pb) (q := .full) (rb := rb) (ct := ct)
            (F := X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [ob] ∗
              X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full otail ∗
              X86.ptsTo (inPtr + BitVec.ofNat 64 (idx + 1)) .full ptail ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full [kb] ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 (idx + 1)) .full ktail ∗ F)
            (by decide) (by decide) (by decide) dec_x86_xor_60 hrsi hrax ?_)
        -- 0x64: xor dl, byte[r8+rax]
        let ct1 : List X86.Effect :=
          ct ++ [.pc (x86TextBase + BitVec.ofNat 64 0x60), .memRead (inPtr + BitVec.ofNat 64 idx) 1]
        refine X86.ReachesEff.mono_pre (by sep_perm)
          (step_xor_b8_idx_ctx (off := 0x64) (len := 4) (dst8 := .dl) (baseR := .r8) (idxR := .rax)
            (baseAddr := ksPtr) (idxVal := BitVec.ofNat 64 idx)
            (va := pb) (vb := kb) (q := .full)
            (rb := rb.writeReg64 .rdx (pb.zeroExtend 64)) (ct := ct1)
            (F := X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [ob] ∗
              X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full otail ∗
              X86.ptsTo (inPtr + BitVec.ofNat 64 idx) .full [pb] ∗
              X86.ptsTo (inPtr + BitVec.ofNat 64 (idx + 1)) .full ptail ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 (idx + 1)) .full ktail ∗ F)
            (by decide) (by decide) (by decide) dec_x86_xor_64 rfl
            (by dsimp only [Reg8.toReg64]; rw [reg64_write_eq])
            (by rw [reg64_write_ne _ _ (by decide)]; exact hr8)
            (by rw [reg64_write_ne _ _ (by decide)]; exact hrax)
            fun r2 hr2 hdf2 hmx2 => ?_)
        -- 0x68: mov [rdi+rax], dl
        have hr2_keep : ∀ r, r ≠ .rdx → r2.readReg64 r = rb.readReg64 r := fun r hrd => by
          rw [hr2 r]; dsimp only [Reg8.toReg64]; rw [reg64_write_ne _ _ hrd, reg64_write_ne _ _ hrd]
        let ct2 : List X86.Effect :=
          ct1 ++ [.pc (x86TextBase + BitVec.ofNat 64 0x64), .memRead (ksPtr + BitVec.ofNat 64 idx) 1]
        refine X86.ReachesEff.mono_pre (by sep_perm)
          (step_mov_b8_store_idx_ctx (off := 0x68) (len := 3) (baseR := .rdi) (idxR := .rax) (src8 := .dl)
            (baseAddr := outPtr) (idxVal := BitVec.ofNat 64 idx)
            (oldB := ob) (b := pb ^^^ kb) (rb := r2) (ct := ct2)
            (F := X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full otail ∗
              X86.ptsTo (inPtr + BitVec.ofNat 64 idx) .full [pb] ∗
              X86.ptsTo (inPtr + BitVec.ofNat 64 (idx + 1)) .full ptail ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full [kb] ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 (idx + 1)) .full ktail ∗ F)
            (by decide) (by decide) (by decide) dec_x86_xor_68 rfl
            ((hr2_keep .rdi (by decide)).trans hrdi) ((hr2_keep .rax (by decide)).trans hrax)
            (by dsimp only [Reg8.toReg64]; rw [hr2 .rdx]; dsimp only [Reg8.toReg64]; rw [reg64_write_eq]) ?_)
        -- 0x6b: add rax, 1
        let ct3 : List X86.Effect :=
          ct2 ++ [.pc (x86TextBase + BitVec.ofNat 64 0x68), .memWrite (outPtr + BitVec.ofNat 64 idx) 1]
        refine X86.ReachesEff.mono_pre (by sep_perm)
          (step_add64_imm1_ctx (off := 0x6b) (len := 4) (r := .rax) (rb := r2) (ct := ct3)
            (F := X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [pb ^^^ kb] ∗
              X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full otail ∗
              X86.ptsTo (inPtr + BitVec.ofNat 64 idx) .full [pb] ∗
              X86.ptsTo (inPtr + BitVec.ofNat 64 (idx + 1)) .full ptail ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full [kb] ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 (idx + 1)) .full ktail ∗ F)
            (by decide) (by decide) (by decide) dec_x86_xor_6b fun r3 hr3 hdf3 hmx3 => ?_)
        -- 0x6f: cmp rcx, rax
        refine step_cmp64_reg_ctx (off := 0x6f) (len := 3) (lhs := .rcx) (rhs := .rax)
          (by decide) (by decide) (by decide) dec_x86_xor_6f fun r4 hr4 hzf4 hdf4 hmx4 => ?_
        have hr4_keep : ∀ r, r ≠ .rax → r ≠ .rdx → r4.readReg64 r = rb.readReg64 r := fun r hra hrd => by
          rw [hr4 r, hr3 r, reg64_write_ne _ _ hra]; exact hr2_keep r hrd
        have hrax4 : r4.readReg64 .rax = BitVec.ofNat 64 (idx + 1) := by
          rw [hr4 .rax, hr3 .rax, reg64_write_eq, hr2_keep .rax (by decide), hrax, BitVec.ofNat_add]
        have hzf4' : r4.rflags.zf = (BitVec.ofNat 64 totalLen == BitVec.ofNat 64 (idx + 1)) := by
          rw [hzf4, hr3 .rcx, reg64_write_ne _ _ (by decide), hr2_keep .rcx (by decide), hrcx,
            hr3 .rax, reg64_write_eq, hr2_keep .rax (by decide), hrax, BitVec.ofNat_add]
        have hdf4_0 : r4.rflags.df = rb.rflags.df := hdf4.trans (hdf3.trans hdf2)
        have hmx4_0 : r4.mxcsr = rb.mxcsr := hmx4.trans (hmx3.trans hmx2)
        have h60 : x86TextBase + BitVec.ofNat 64 0x60 = 0x2011c0#64 := rfl
        have h64 : x86TextBase + BitVec.ofNat 64 0x64 = 0x2011c4#64 := rfl
        have h68 : x86TextBase + BitVec.ofNat 64 0x68 = 0x2011c8#64 := rfl
        have h6b : x86TextBase + BitVec.ofNat 64 0x6b = 0x2011cb#64 := rfl
        have h6f : x86TextBase + BitVec.ofNat 64 0x6f = 0x2011cf#64 := rfl
        have h72 : x86TextBase + BitVec.ofNat 64 0x72 = 0x2011d2#64 := rfl
        by_cases hlast : idx + 1 = totalLen
        · have hzfT : r4.rflags.zf = true := by rw [hzf4', hlast]; simp
          have hneF : evalCond .ne r4.rflags = false := by simp [X86.evalCond, hzfT]
          have hoNil : otail = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hpNil : ptail = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hkNil : ktail = [] := List.eq_nil_of_length_eq_zero (by omega)
          refine step_jcc_ctx (off := 0x72) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0x74)
            (by decide) (by decide) (by decide) dec_x86_xor_72
            (by simp [hneF]; rw [BitVec.add_assoc]; rfl) ?_
          refine X86.ReachesEff.conseq X86.Entails.rfl (X86.ReachesEff.refl _ _ _ _) fun pc' => ?_
          refine X86.pure_sepConj_elim_left fun hpc' => ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ r4)
          refine X86.pure_sepConj_intro_left ⟨hpc', hr4_keep, hdf4_0, hmx4_0⟩ ?_
          have hrem1 : totalLen - idx = 1 := by omega
          dsimp only [ct3, ct2, ct1]
          rw [hoNil, hpNil, hkNil, hrem1, hneF, h60, h64, h68, h6b, h6f, h72]
          simp only [xorBytes, x86XorLoopTrace, List.append_assoc, List.cons_append, List.nil_append]
          rw [X86.ptsTo_nil, X86.ptsTo_nil, X86.ptsTo_nil]
          simp only [X86.sepConj_emp, X86.emp_sepConj]
          sep_perm
        · have hltNext : idx + 1 < totalLen := by omega
          have hneBV : BitVec.ofNat 64 totalLen ≠ BitVec.ofNat 64 (idx + 1) := fun heq => by
            have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at this
            omega
          have hzfF : r4.rflags.zf = false := by rw [hzf4']; exact beq_false_of_ne hneBV
          have hneT : evalCond .ne r4.rflags = true := by simp [X86.evalCond, hzfF]
          refine step_jcc_ctx (off := 0x72) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0x60)
            (by decide) (by decide) (by decide) dec_x86_xor_72
            (by simp [hneT, x86TextBase]) ?_
          let ctNext : List X86.Effect :=
            ((ct3 ++ [.pc (x86TextBase + BitVec.ofNat 64 0x6b)]) ++
            [.pc (x86TextBase + BitVec.ofNat 64 0x6f)]) ++
            [.pc (x86TextBase + BitVec.ofNat 64 0x72), .branch (evalCond .ne r4.rflags)]
          have hih := ih (idx + 1) ptail ktail (by omega) (by omega) (by omega) hltNext
            r4 ctNext
            (X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [pb ^^^ kb] ∗
              X86.ptsTo (inPtr + BitVec.ofNat 64 idx) .full [pb] ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full [kb] ∗ F)
            ((hr4_keep .rdi (by decide) (by decide)).trans hrdi)
            ((hr4_keep .rsi (by decide) (by decide)).trans hrsi)
            ((hr4_keep .r8 (by decide) (by decide)).trans hr8)
            ((hr4_keep .rcx (by decide) (by decide)).trans hrcx)
            hrax4
          refine X86.ReachesEff.conseq (by sep_perm) hih fun pc' => ?_
          refine X86.sepExists_elim fun rbF => X86.pure_sepConj_elim_left fun ⟨hpc', hregF, hdfF, hmxF⟩ => ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbF)
          refine X86.pure_sepConj_intro_left
            ⟨hpc', fun r hra hrd => (hregF r hra hrd).trans (hr4_keep r hra hrd),
             hdfF.trans hdf4_0, hmxF.trans hmx4_0⟩ ?_
          have hrem2 : ∃ m, totalLen - idx = m + 2 ∧ totalLen - (idx + 1) = m + 1 :=
            ⟨totalLen - idx - 2, by omega, by omega⟩
          obtain ⟨m, hm1, hm2⟩ := hrem2
          have htr : ctNext ++ x86XorLoopTrace outPtr inPtr ksPtr (idx + 1) (totalLen - (idx + 1)) =
              ct ++ x86XorLoopTrace outPtr inPtr ksPtr idx (totalLen - idx) := by
            rw [hm1, hm2]
            simp only [ctNext, ct3, ct2, ct1, hneT, h60, h64, h68, h6b, h6f, h72, x86XorLoopTrace,
              List.append_assoc, List.cons_append, List.nil_append]
          rw [htr]
          have hxorSplit : X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full (xorBytes (pb :: ptail) (kb :: ktail)) =
              (X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [pb ^^^ kb] ∗
                X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full (xorBytes ptail ktail)) := by
            simp only [xorBytes]
            exact hsplit outPtr (pb ^^^ kb) (xorBytes ptail ktail)
              (by rw [xorBytes_length ptail ktail (by omega)]; omega)
          rw [hxorSplit]
          sep_perm

private theorem chacha20_xor_stream_x86_reachesEff (rsp retAddr : BitVec 64)
    (loc : X86XorLayout) (p : BitVec 32) (s : X86XorSec p) (rb0 : X86Regs)
    (hrsp0 : rb0.readReg64 .rsp = rsp)
    (hrdi0 : rb0.readReg64 .rdi = loc.outPtr) (hrsi0 : rb0.readReg64 .rsi = loc.inPtr)
    (hrdx0 : rb0.readReg64 .rdx = loc.ksPtr) (hrcx0 : rb0.readReg64 .rcx = BitVec.ofNat 64 p.toNat) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) 0x2011a0#64
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.inPtr .full s.pt.val ∗
          X86.ptsTo loc.ksPtr .full s.ks.val) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (fun pc' => ∃ₛ rb',
        ⌜pc' = retAddr ∧
          rb'.readReg64 .rsp = rsp + 8#64 ∧
          rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
          rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
          rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
          rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
          rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
          rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
          rb'.rflags.df = rb0.rflags.df ∧
          rb'.mxcsr = rb0.mxcsr⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full (xorBytes s.pt.val s.ks.val) ∗
          X86.ptsTo loc.inPtr .full s.pt.val ∗ X86.ptsTo loc.ksPtr .full s.ks.val) ∗
        X86.ctTraceOwn (x86XorTrace rsp loc p.toNat)) := by
  have h40 : x86TextBase + BitVec.ofNat 64 0x40 = 0x2011a0#64 := rfl
  have h43 : x86TextBase + BitVec.ofNat 64 0x43 = 0x2011a3#64 := rfl
  have h46 : x86TextBase + BitVec.ofNat 64 0x46 = 0x2011a6#64 := rfl
  have h48 : x86TextBase + BitVec.ofNat 64 0x48 = 0x2011a8#64 := rfl
  have h4a : x86TextBase + BitVec.ofNat 64 0x4a = 0x2011aa#64 := rfl
  have h55 : x86TextBase + BitVec.ofNat 64 0x55 = 0x2011b5#64 := rfl
  have h74 : x86TextBase + BitVec.ofNat 64 0x74 = 0x2011d4#64 := rfl
  rw [← h40]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov64_reg_ctx (off := 0x40) (len := 3) (rb := rb0) (ct := [])
      (F := X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.inPtr .full s.pt.val ∗
          X86.ptsTo loc.ksPtr .full s.ks.val))
      (by decide) (by decide) (by decide) dec_x86_xor_40 ?_)
  refine step_test64_self_ctx (off := 0x43) (len := 3) (by decide) (by decide) (by decide) dec_x86_xor_43
    fun rb2 hreg2 hzf2 hdf2 hmx2 => ?_
  have hreg2' : ∀ r, r ≠ .r8 → rb2.readReg64 r = rb0.readReg64 r := fun r hr8 => by
    rw [hreg2 r, reg64_write_ne rb0 _ hr8]
  have hr8_2 : rb2.readReg64 .r8 = loc.ksPtr := by rw [hreg2 .r8, reg64_write_eq]; exact hrdx0
  have hzf2' : rb2.rflags.zf = (BitVec.ofNat 64 p.toNat == 0#64) := by
    rw [hzf2, reg64_write_ne rb0 _ (by decide), hrcx0]
  by_cases hp0 : p.toNat = 0
  · have hzfT : rb2.rflags.zf = true := by rw [hzf2', hp0]; rfl
    have hevT : evalCond .e rb2.rflags = true := by simp [X86.evalCond, hzfT]
    have hoNil : s.out0.val = [] := List.eq_nil_of_length_eq_zero (s.out0.property.trans hp0)
    have hpNil : s.pt.val = [] := List.eq_nil_of_length_eq_zero (s.pt.property.trans hp0)
    have hkNil : s.ks.val = [] := List.eq_nil_of_length_eq_zero (s.ks.property.trans hp0)
    refine step_jcc_ctx (off := 0x46) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0x74)
      (by decide) (by decide) (by decide) dec_x86_xor_46
      (by simp [hevT]; rw [BitVec.add_assoc]; rfl) ?_
    have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
      (code := x86TextBytes) (off := 0x74) (rsp := rsp) (retAddr := retAddr) (rb := rb2)
      (ct := (([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x40)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x43)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x46), .branch (evalCond .e rb2.rflags)])
      (F := X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.inPtr .full s.pt.val ∗
        X86.ptsTo loc.ksPtr .full s.ks.val)
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_xor_74
      ((hreg2' .rsp (by decide)).trans hrsp0)
    refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
    refine X86.pure_sepConj_elim_left fun hpc' => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb2.writeReg64 .rsp (rsp + 8#64)))
    refine X86.pure_sepConj_intro_left ?_ ?_
    · refine ⟨hpc',
        by rw [reg64_write_eq],
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .rbx (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .rbp (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .r12 (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .r13 (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .r14 (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .r15 (by decide),
        hdf2, hmx2⟩
    · rw [hoNil, hpNil, hkNil, hp0, hevT, h40, h43, h46, h74]
      simp only [xorBytes, x86XorTrace, ↓reduceIte, List.nil_append, List.cons_append]
      refine X86.Entails.trans (by sep_perm :
        X86.Entails
          (X86.codeAt x86TextBase x86TextBytes ∗
            X86.regsOwn (rb2.writeReg64 .rsp (rsp + 8#64)) ∗
            X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
            X86.ctTraceOwn [.pc 0x2011a0#64, .pc 0x2011a3#64, .pc 0x2011a6#64, .branch true,
              .pc 0x2011d4#64, .memRead rsp 8] ∗
            (X86.ptsTo loc.outPtr .full [] ∗ X86.ptsTo loc.inPtr .full [] ∗ X86.ptsTo loc.ksPtr .full []))
          ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
            (X86.regsOwn (rb2.writeReg64 .rsp (rsp + 8#64)) ∗
              X86.retSlot rsp retAddr ∗
              (X86.ptsTo loc.outPtr .full [] ∗ X86.ptsTo loc.inPtr .full [] ∗ X86.ptsTo loc.ksPtr .full []) ∗
              X86.ctTraceOwn [.pc 0x2011a0#64, .pc 0x2011a3#64, .pc 0x2011a6#64, .branch true,
                .pc 0x2011d4#64, .memRead rsp 8])))
        (X86.sepConj_elim_right _ _)
  · have hpPos : 0 < p.toNat := Nat.pos_of_ne_zero hp0
    have hne0 : BitVec.ofNat 64 p.toNat ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)] at this; exact hp0 this
    have hzfF : rb2.rflags.zf = false := by rw [hzf2']; exact beq_false_of_ne hne0
    have hevF : evalCond .e rb2.rflags = false := by simp [X86.evalCond, hzfF]
    refine step_jcc_ctx (off := 0x46) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0x48)
      (by decide) (by decide) (by decide) dec_x86_xor_46
      (by simp [hevF]; rw [BitVec.add_assoc]; rfl) ?_
    refine step_xor32_self_ctx (off := 0x48) (len := 2) (by decide) (by decide) (by decide) dec_x86_xor_48
      fun rb3 hreg3 hdf3 hmx3 => ?_
    -- Two 11-byte alignment `nop`s at 0x4a and 0x55
    refine step_nop_ct_ctx (off := 0x4a) (len := 11) x86TextBytes_len_le
      (by rw [x86TextBytes_len]; decide) (by decide) (by decide) dec_x86_xor_4a ?_
    refine step_nop_ct_ctx (off := 0x55) (len := 11) x86TextBytes_len_le
      (by rw [x86TextBytes_len]; decide) (by decide) (by decide) dec_x86_xor_55 ?_
    have hreg3' : ∀ r, r ≠ .rax → r ≠ .r8 → rb3.readReg64 r = rb0.readReg64 r := fun r hra hr8 => by
      rw [hreg3 r, reg64_write_ne _ _ hra]; exact hreg2' r hr8
    let ctPreLoop : List X86.Effect :=
      ((((([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x40)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x43)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x46), .branch (evalCond .e rb2.rflags)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x48)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x4a)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0x55)]
    have hloop := x86_xor_loop_reachesEff loc.outPtr loc.inPtr loc.ksPtr 0 p.toNat
      (by have := p.isLt; omega) s.out0.val s.pt.val s.ks.val
      (by simpa using s.out0.property) (by simpa using s.pt.property) (by simpa using s.ks.property)
      hpPos rb3 ctPreLoop (X86.retSlot rsp retAddr)
      ((hreg3' .rdi (by decide) (by decide)).trans hrdi0)
      ((hreg3' .rsi (by decide) (by decide)).trans hrsi0)
      (by rw [hreg3 .r8, reg64_write_ne _ _ (by decide)]; exact hr8_2)
      ((hreg3' .rcx (by decide) (by decide)).trans hrcx0)
      (by rw [hreg3 .rax, reg64_write_eq])
    simp only [BitVec.add_zero, Nat.sub_zero] at hloop
    refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre (by sep_perm) hloop) fun pc1 => ?_
    refine X86.ReachesEff.exists_left fun rb4 => ?_
    refine X86.ReachesEff.pure_left fun ⟨hpc1, hreg4, hdf4, hmx4⟩ => ?_
    subst hpc1
    have hreg4' : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r8 → rb4.readReg64 r = rb0.readReg64 r :=
      fun r hra hrd hr8 => (hreg4 r hra hrd).trans (hreg3' r hra hr8)
    have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
      (code := x86TextBytes) (off := 0x74) (rsp := rsp) (retAddr := retAddr) (rb := rb4)
      (ct := ctPreLoop ++ x86XorLoopTrace loc.outPtr loc.inPtr loc.ksPtr 0 p.toNat)
      (F := X86.ptsTo loc.outPtr .full (xorBytes s.pt.val s.ks.val) ∗
        X86.ptsTo loc.inPtr .full s.pt.val ∗ X86.ptsTo loc.ksPtr .full s.ks.val)
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_xor_74
      ((hreg4' .rsp (by decide) (by decide) (by decide)).trans hrsp0)
    refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
    refine X86.pure_sepConj_elim_left fun hpc' => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb4.writeReg64 .rsp (rsp + 8#64)))
    refine X86.pure_sepConj_intro_left ?_ ?_
    · refine ⟨hpc',
        by rw [reg64_write_eq],
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg4' .rbx (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg4' .rbp (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg4' .r12 (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg4' .r13 (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg4' .r14 (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg4' .r15 (by decide) (by decide) (by decide),
        hdf4.trans (hdf3.trans hdf2), hmx4.trans (hmx3.trans hmx2)⟩
    · dsimp only [ctPreLoop]
      rw [hevF, h40, h43, h46, h48, h4a, h55, h74]
      simp only [x86XorTrace, hp0, ↓reduceIte, List.nil_append, List.cons_append]
      refine X86.Entails.trans (by sep_perm :
        X86.Entails
          (X86.codeAt x86TextBase x86TextBytes ∗
            X86.regsOwn (rb4.writeReg64 .rsp (rsp + 8#64)) ∗
            X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
            X86.ctTraceOwn (([.pc 0x2011a0#64, .pc 0x2011a3#64, .pc 0x2011a6#64, .branch false,
              .pc 0x2011a8#64, .pc 0x2011aa#64, .pc 0x2011b5#64] ++
              x86XorLoopTrace loc.outPtr loc.inPtr loc.ksPtr 0 p.toNat) ++
              [.pc 0x2011d4#64, .memRead rsp 8]) ∗
            (X86.ptsTo loc.outPtr .full (xorBytes s.pt.val s.ks.val) ∗
              X86.ptsTo loc.inPtr .full s.pt.val ∗ X86.ptsTo loc.ksPtr .full s.ks.val))
          ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
            (X86.regsOwn (rb4.writeReg64 .rsp (rsp + 8#64)) ∗
              X86.retSlot rsp retAddr ∗
              (X86.ptsTo loc.outPtr .full (xorBytes s.pt.val s.ks.val) ∗
                X86.ptsTo loc.inPtr .full s.pt.val ∗ X86.ptsTo loc.ksPtr .full s.ks.val) ∗
              X86.ctTraceOwn (([.pc 0x2011a0#64, .pc 0x2011a3#64, .pc 0x2011a6#64, .branch false,
                .pc 0x2011a8#64, .pc 0x2011aa#64, .pc 0x2011b5#64] ++
                x86XorLoopTrace loc.outPtr loc.inPtr loc.ksPtr 0 p.toNat) ++
                [.pc 0x2011d4#64, .memRead rsp 8]))))
        (X86.sepConj_elim_right _ _)

end XorReach

/-- End-to-end strict `SpecsX86.ElfLib.computesCt .classicCt .noSyscalls` for real GCC `-O2`
    compiled `chacha20_xor_stream` (`0x2011a0`), at arbitrary public length `p : BitVec 32`. -/
theorem chacha20_xor_stream_elfLib_computesCt :
    cryptoAcidX86Lib.computesCt .classicCt .noSyscalls "chacha20_xor_stream"
      (fun _p s => ⟨xorBytes s.pt.val s.ks.val,
        (xorBytes_length _ _ (s.pt.property.trans s.ks.property.symm)).trans s.pt.property⟩)
      x86XorEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidX86_parse_exists
  refine ⟨_, 0x2011a0#64, hparse, cryptoAcidX86_sym_xor,
    cryptoAcidX86_entryInRx (by decide) (by decide), ?_⟩
  refine computesCt_noSyscalls_of_reachesEff_classicCt
    _ 0x2011a0#64 _ x86XorEnc
    (frozenDom := fun a => decide ((a - x86TextBase).toNat < x86TextBytes.length))
    (ctx := X86.codeAt x86TextBase x86TextBytes)
    (x86XorEnc_total (syms := syms)) (fun _ h => h)
    (fun _ hcode => codeBytesLoaded_frozenDom (elfCodeLoaded_to_textLoaded hcode))
    (fun _ hcode => codeBytesLoaded_memPool_to_codeAt x86TextBytes_len_le
      (elfCodeLoaded_to_textLoaded hcode))
    (fun cenv loc p _ => ?_)
  refine ⟨x86XorTrace cenv.rsp loc p.toNat, fun s s0 h_pre hentry hpre => ?_⟩
  rcases hpre with ⟨_, h_bufs, _, rfl, ⟨rfl, hrdi, hrsi, hrdx, hrcx⟩, hbufsH⟩
  rw [specsHeap_union_empty_left]
  have hlp : p.toNat ≤ 2 ^ 64 := by have := p.isLt; omega
  have hrsp0 : (X86Regs.ofState s0).readReg64 .rsp = cenv.rsp := congrArg CallEnv.rsp hentry.2.1
  have hrcx0 : (X86Regs.ofState s0).readReg64 .rcx = BitVec.ofNat 64 p.toNat := by
    have h1 : s0.readReg64 .rcx = p.zeroExtend 64 := hrcx
    simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64, BitVec.zeroExtend] using h1
  have hreach := chacha20_xor_stream_x86_reachesEff cenv.rsp cenv.retAddr loc p s
    (X86Regs.ofState s0) hrsp0 hrdi hrsi hrdx hrcx0
  have hex_pre : X86.GroundHoldsExact (toGroundHeap h_bufs)
      (X86.sepConj (X86.ptsTo loc.outPtr .full s.out0.val)
        (X86.sepConj (X86.ptsTo loc.inPtr .full s.pt.val) (X86.ptsTo loc.ksPtr .full s.ks.val))) :=
    groundHoldsExact_sepConj
      (fun _ hh => groundHoldsExact_pointsToBytes (by rw [s.out0.property]; exact hlp) hh)
      (fun _ hh => groundHoldsExact_sepConj
        (fun _ h1 => groundHoldsExact_pointsToBytes (by rw [s.pt.property]; exact hlp) h1)
        (fun _ h2 => groundHoldsExact_pointsToBytes (by rw [s.ks.property]; exact hlp) h2) hh)
      hbufsH
  refine ⟨_, _, fun _ _ =>
      X86.sepConj (X86.ptsTo loc.outPtr .full (xorBytes s.pt.val s.ks.val))
        (X86.sepConj (X86.ptsTo loc.inPtr .full s.pt.val) (X86.ptsTo loc.ksPtr .full s.ks.val)),
    fun _ _ => inferInstance, hex_pre, hreach, fun sf _ _ hPreg _ _ hAt => ?_⟩
  rcases hPreg with ⟨hrip, hrsp', hrbx, hrbp, hr12, hr13, hr14, hr15, hdf, hmx⟩
  have hxorLen : (xorBytes s.pt.val s.ks.val).length ≤ 2 ^ 64 := by
    rw [xorBytes_length _ _ (s.pt.property.trans s.ks.property.symm), s.pt.property]; exact hlp
  obtain ⟨h_o, h_r1, hd_or1, hsub_or1, hho, hr1At⟩ := groundHoldsAt_peel_ptsToBytes hxorLen hAt
  obtain ⟨h_i, h_r2, hd_ir2, hsub_ir2, hhi, hr2At⟩ :=
    groundHoldsAt_peel_ptsToBytes (by rw [s.pt.property]; exact hlp) hr1At
  obtain ⟨h_k, hsub_k, hhk⟩ :=
    groundHoldsAt_to_pointsToBytes (by rw [s.ks.property]; exact hlp) hr2At
  have hd_ik : h_i.Disjoint h_k :=
    AtomSep.GroundHeap.disjoint_symm
      (AtomSep.GroundHeap.sub_disjoint_left hsub_k (AtomSep.GroundHeap.disjoint_symm hd_ir2))
  have hsub_ik : (h_i.union h_k).Sub h_r1 :=
    AtomSep.GroundHeap.sub_trans
      (AtomSep.GroundHeap.sub_union (AtomSep.GroundHeap.sub_refl h_i) hsub_k hd_ir2) hsub_ir2
  have hd_o_ik : h_o.Disjoint (h_i.union h_k) :=
    AtomSep.GroundHeap.disjoint_symm
      (AtomSep.GroundHeap.sub_disjoint_left hsub_ik (AtomSep.GroundHeap.disjoint_symm hd_or1))
  have hsub_all : (h_o.union (h_i.union h_k)).Sub _ :=
    AtomSep.GroundHeap.sub_trans
      (AtomSep.GroundHeap.sub_union (AtomSep.GroundHeap.sub_refl h_o) hsub_ik hd_or1) hsub_or1
  have hsysv := hentry.1
  refine ⟨hrip, ⟨by rw [hrsp']; exact congrArg (· + 8#64) hrsp0.symm, hrbx, hrbp, hr12, hr13, hr14, hr15,
    by rw [hdf]; exact hsysv.2.2.2.1,
    by rw [hmx]; rfl,
    by rw [hmx]; exact hsysv.2.2.2.2⟩,
    h_o.union (h_i.union h_k), hsub_all, ?_⟩
  rw [ofGroundHeap_union, ofGroundHeap_union]
  exact ⟨ofGroundHeap h_o, (ofGroundHeap h_i).union (ofGroundHeap h_k),
    by rw [← ofGroundHeap_union]; exact ofGroundHeap_disjoint hd_o_ik, rfl, hho,
    ⟨ofGroundHeap h_i, ofGroundHeap h_k, ofGroundHeap_disjoint hd_ik, rfl, hhi, hhk⟩⟩

/-! ## 9. Real Compiled `aead_open` (`0x2011e0`, 35 insns, `ComputesCTDeclass` + `rep stosb` reject) -/

/-- SysV AMD64 pointer layout `(outPtr, ctPtr, ksPtr, tagPtr, expPtr)` for `aead_open`. -/
structure X86AeadLayout where
  outPtr : BitVec 64
  ctPtr  : BitVec 64
  ksPtr  : BitVec 64
  tagPtr : BitVec 64
  expPtr : BitVec 64

/-- Secret inputs to x86-64 `aead_open`: three `p.toNat`-byte buffers plus two 16-byte tags. -/
structure X86AeadSec (p : BitVec 32) where
  out0   : { bs : List (BitVec 8) // bs.length = p.toNat }
  ctBs   : { bs : List (BitVec 8) // bs.length = p.toNat }
  ksBs   : { bs : List (BitVec 8) // bs.length = p.toNat }
  tag    : { bs : List (BitVec 8) // bs.length = 16 }
  expTag : { bs : List (BitVec 8) // bs.length = 16 }

/-- Pure functional specification of `aead_open`: returns `(true, xorBytes ct ks)` when
    `tag = expTag`, otherwise `(false, List.replicate p.toNat 0#8)`. -/
def x86AeadOpenSpec (p : BitVec 32) (s : X86AeadSec p) : Bool × List (BitVec 8) :=
  if s.tag.val = s.expTag.val then
    (true, xorBytes s.ctBs.val s.ksBs.val)
  else
    (false, List.replicate p.toNat 0#8)

/-- SysV AMD64 `FnEncoding` for `aead_open(out, ct, ks, len, tag, exp)` (`rdi..r9`). -/
def x86AeadEnc :
    SpecsX86.FnEncoding X86AeadLayout (BitVec 32) X86AeadSec (fun _ => Bool × List (BitVec 8)) where
  validLayout rsp loc p :=
    rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat ∧
    loc.outPtr.toNat + p.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
    loc.ctPtr.toNat + p.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
    loc.ksPtr.toNat + p.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
    loc.tagPtr.toNat + 16 ≤ X86_USER_VA_LIMIT.toNat ∧
    loc.expPtr.toNat + 16 ≤ X86_USER_VA_LIMIT.toNat ∧
    (∀ i, i < 8 → ¬ ((0x200000#64).toNat ≤ (rsp + BitVec.ofNat 64 i).toNat ∧
        (rsp + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.toNat → ¬ ((0x200000#64).toNat ≤ (loc.outPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.outPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.toNat → ¬ ((0x200000#64).toNat ≤ (loc.ctPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.ctPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.toNat → ¬ ((0x200000#64).toNat ≤ (loc.ksPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.ksPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < 16 → ¬ ((0x200000#64).toNat ≤ (loc.tagPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.tagPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < 16 → ¬ ((0x200000#64).toNat ≤ (loc.expPtr + BitVec.ofNat 64 i).toNat ∧
        (loc.expPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    [(rsp, 8), (loc.outPtr, p.toNat), (loc.ctPtr, p.toNat), (loc.ksPtr, p.toNat),
     (loc.tagPtr, 16), (loc.expPtr, 16)].Pairwise fun r1 r2 => rangesDisjoint r1.1 r1.2 r2.1 r2.2
  pre loc p s s0 :=
    ⌜s0.readReg64 .rdi = loc.outPtr ∧ s0.readReg64 .rsi = loc.ctPtr ∧
     s0.readReg64 .rdx = loc.ksPtr ∧ s0.readReg64 .rcx = p.zeroExtend 64 ∧
     s0.readReg64 .r8 = loc.tagPtr ∧ s0.readReg64 .r9 = loc.expPtr⌝ ∗
    (loc.outPtr ↦ₛ s.out0.val) ∗ (loc.ctPtr ↦ₛ s.ctBs.val) ∗ (loc.ksPtr ↦ₛ s.ksBs.val) ∗
    (loc.tagPtr ↦ₛ s.tag.val) ∗ (loc.expPtr ↦ₛ s.expTag.val)
  post loc _ s out _ sf :=
    ⌜sf.readReg64 .rax = (if out.1 then 1#64 else 0#64)⌝ ∗
    (loc.outPtr ↦ₛ out.2) ∗ (loc.ctPtr ↦ₛ s.ctBs.val) ∗ (loc.ksPtr ↦ₛ s.ksBs.val) ∗
    (loc.tagPtr ↦ₛ s.tag.val) ∗ (loc.expPtr ↦ₛ s.expTag.val)

private theorem specsHeap_disjoint_union_rw_left {h a b : SpecsX86.Heap}
    (ha_rw : ∀ x v, a.phys x ≠ some (.ro v))
    (ha_af : (∀ γ, a.auth γ = none) ∧ (∀ γ k, a.frag γ k = none))
    (hd : h.Disjoint (a.union b)) :
    h.Disjoint a ∧ h.Disjoint b := by
  refine ⟨⟨fun x => ?_, fun γ => Or.inr (ha_af.1 γ), fun γ k => Or.inr (ha_af.2 γ k),
      fun γ _ k _ hc => by
        rcases hc with ⟨_, hf⟩ | ⟨ha, _⟩
        · rw [ha_af.2 γ k] at hf; cases hf
        · rw [ha_af.1 γ] at ha; cases ha⟩,
    ⟨fun x => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hc => ?_⟩⟩
  · rcases hd.1 x with h1 | h1 | ⟨v, h1, h2⟩
    · exact Or.inl h1
    · simp only [SpecsX86.Heap.union] at h1
      cases ha : a.phys x with
      | none => exact Or.inr (Or.inl rfl)
      | some _ => rw [ha] at h1; cases h1
    · simp only [SpecsX86.Heap.union] at h2
      cases ha : a.phys x with
      | none => exact Or.inr (Or.inl rfl)
      | some _ => rw [ha] at h2; injection h2 with h2'; exact absurd (ha.trans (congrArg some h2')) (ha_rw x v)
  · rcases hd.1 x with h1 | h1 | ⟨v, h1, h2⟩
    · exact Or.inl h1
    · simp only [SpecsX86.Heap.union] at h1
      cases ha : a.phys x with
      | none => rw [ha] at h1; exact Or.inr (Or.inl h1)
      | some _ => rw [ha] at h1; cases h1
    · simp only [SpecsX86.Heap.union] at h2
      cases ha : a.phys x with
      | none => rw [ha] at h2; exact Or.inr (Or.inr ⟨v, h1, h2⟩)
      | some _ => rw [ha] at h2; injection h2 with h2'; exact absurd (ha.trans (congrArg some h2')) (ha_rw x v)
  · rcases hd.2.1 γ with h1 | h1
    · exact Or.inl h1
    · simp only [SpecsX86.Heap.union, ha_af.1 γ] at h1; exact Or.inr h1
  · rcases hd.2.2.1 γ k with h1 | h1
    · exact Or.inl h1
    · simp only [SpecsX86.Heap.union, ha_af.2 γ k] at h1; exact Or.inr h1
  · rcases hc with ⟨ha, hf⟩ | ⟨ha, hf⟩
    · exact hd.2.2.2 γ m k v (Or.inl ⟨ha, by simp [SpecsX86.Heap.union, ha_af.2 γ k, hf]⟩)
    · exact hd.2.2.2 γ m k v (Or.inr ⟨by simp [SpecsX86.Heap.union, ha_af.1 γ, ha], hf⟩)

private theorem x86RwHeap_no_ro (base : BitVec 64) (bs : List (BitVec 8)) (x : BitVec 64) (v : BitVec 8) :
    (x86RwHeap base bs).phys x ≠ some (.ro v) := by
  simp only [x86RwHeap, ofGroundHeap]
  split <;> simp [ofGroundCell]

private theorem x86RwHeap_no_af (base : BitVec 64) (bs : List (BitVec 8)) :
    (∀ γ, (x86RwHeap base bs).auth γ = none) ∧ (∀ γ k, (x86RwHeap base bs).frag γ k = none) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private theorem specsHeap_union_no_ro {a b : SpecsX86.Heap}
    (ha : ∀ x v, a.phys x ≠ some (.ro v)) (hb : ∀ x v, b.phys x ≠ some (.ro v)) :
    ∀ x v, (a.union b).phys x ≠ some (.ro v) := by
  intro x v
  simp only [SpecsX86.Heap.union]
  cases h : a.phys x with
  | none => exact hb x v
  | some c => intro heq; simp only at heq; exact ha x v (h.trans heq)

private theorem specsHeap_union_no_af {a b : SpecsX86.Heap}
    (ha : (∀ γ, a.auth γ = none) ∧ (∀ γ k, a.frag γ k = none))
    (hb : (∀ γ, b.auth γ = none) ∧ (∀ γ k, b.frag γ k = none)) :
    (∀ γ, (a.union b).auth γ = none) ∧ (∀ γ k, (a.union b).frag γ k = none) :=
  ⟨fun γ => by simp [SpecsX86.Heap.union, ha.1 γ, hb.1 γ],
   fun γ k => by simp [SpecsX86.Heap.union, ha.2 γ k, hb.2 γ k]⟩

private theorem x86AeadEnc_total {syms} :
    x86AeadEnc.TotalOnSecrets .classicCt .noSyscalls
      (SpecsX86.ElfCodeLoaded { cryptoAcidX86Desc.toElfImage cryptoAcidX86Bytes with symbols := syms })
      0x2011e0#64 := by
  have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
  have hdisj_sep : ∀ (a b : BitVec 64) (na nb : Nat),
      a.toNat + na ≤ b.toNat → b.toNat + nb ≤ 2 ^ 64 → rangesDisjoint a na b nb := by
    intro a b na nb hle hlt i hi hsub
    have ha := a.isLt; have hb := b.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub
    omega
  refine totalOnSecrets_of_patchRw
    (hsecNe := fun p => ⟨⟨⟨List.replicate p.toNat 0#8, List.length_replicate⟩,
      ⟨List.replicate p.toNat 0#8, List.length_replicate⟩,
      ⟨List.replicate p.toNat 0#8, List.length_replicate⟩,
      ⟨List.replicate 16 0#8, List.length_replicate⟩,
      ⟨List.replicate 16 0#8, List.length_replicate⟩⟩⟩)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
    (mkLayout := fun _ =>
      (0x700000008#64,
       ⟨0x100000000#64, 0x200000000#64, 0x300000000#64, 0x400000000#64, 0x500000000#64⟩))
    (hlayout_ok := fun p => by
      dsimp only [x86AeadEnc]
      have hp := p.isLt
      have h0 : (0x700000008#64 : BitVec 64).toNat = 0x700000008 := by decide
      have h1 : (0x100000000#64 : BitVec 64).toNat = 0x100000000 := by decide
      have h2 : (0x200000000#64 : BitVec 64).toNat = 0x200000000 := by decide
      have h3 : (0x300000000#64 : BitVec 64).toNat = 0x300000000 := by decide
      have h4 : (0x400000000#64 : BitVec 64).toNat = 0x400000000 := by decide
      have h5 : (0x500000000#64 : BitVec 64).toNat = 0x500000000 := by decide
      have hlo : (0x200000#64 : BitVec 64).toNat = 0x200000 := by decide
      have hout : ∀ (b : BitVec 64) (n : Nat), 0x100000000 ≤ b.toNat → b.toNat + n < 2 ^ 47 →
          ∀ i, i < n → ¬ ((0x200000#64).toNat ≤ (b + BitVec.ofNat 64 i).toNat ∧
            (b + BitVec.ofNat 64 i).toNat < 0x202000) := by
        intro b n hge hlt i hi ⟨_, h2lt⟩
        have hadd : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨by decide, by omega, by omega, by omega, by omega, by omega, by omega,
        hout _ 8 (by omega) (by omega), hout _ p.toNat (by omega) (by omega),
        hout _ p.toNat (by omega) (by omega), hout _ p.toNat (by omega) (by omega),
        hout _ 16 (by omega) (by omega), hout _ 16 (by omega) (by omega), ?_⟩
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
      refine ⟨⟨rangesDisjoint_symm (by omega) (by omega) (hdisj_sep _ _ _ _ (by omega) (by omega)),
               rangesDisjoint_symm (by omega) (by omega) (hdisj_sep _ _ _ _ (by omega) (by omega)),
               rangesDisjoint_symm (by omega) (by omega) (hdisj_sep _ _ _ _ (by omega) (by omega)),
               rangesDisjoint_symm (by omega) (by omega) (hdisj_sep _ _ _ _ (by omega) (by omega)),
               rangesDisjoint_symm (by omega) (by omega) (hdisj_sep _ _ _ _ (by omega) (by omega))⟩,
        ⟨hdisj_sep _ _ _ _ (by omega) (by omega), hdisj_sep _ _ _ _ (by omega) (by omega),
         hdisj_sep _ _ _ _ (by omega) (by omega), hdisj_sep _ _ _ _ (by omega) (by omega)⟩,
        ⟨hdisj_sep _ _ _ _ (by omega) (by omega), hdisj_sep _ _ _ _ (by omega) (by omega),
         hdisj_sep _ _ _ _ (by omega) (by omega)⟩,
        ⟨hdisj_sep _ _ _ _ (by omega) (by omega), hdisj_sep _ _ _ _ (by omega) (by omega)⟩,
        hdisj_sep _ _ _ _ (by omega) (by omega)⟩)
    (baseMem := fun rsp loc p =>
      mkX86ElfRwMem [(rsp, 8), (loc.outPtr, p.toNat), (loc.ctPtr, p.toNat),
        (loc.ksPtr, p.toNat), (loc.tagPtr, 16), (loc.expPtr, 16)])
    (baseOs := fun _ _ _ => {})
    (baseFs := fun _ _ _ => 0#64)
    (baseGs := fun _ _ _ => 0#64)
    (mkRegs := fun cenv loc p _ =>
      ((((((RegFile.empty.set .rsp cenv.rsp).set .rdi loc.outPtr).set .rsi loc.ctPtr).set .rdx loc.ksPtr).set
        .rcx (p.zeroExtend 64)).set .r8 loc.tagPtr).set .r9 loc.expPtr)
    (mkXmms := fun _ _ _ _ => XmmRegFile.empty)
    (mkPatches := fun loc _ s =>
      [(loc.outPtr, s.out0.val), (loc.ctPtr, s.ctBs.val), (loc.ksPtr, s.ksBs.val),
       (loc.tagPtr, s.tag.val), (loc.expPtr, s.expTag.val)])
    (hbase_wf := fun rsp loc p _ hvl =>
      ⟨mkX86ElfRwMem_userVa (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hvl.1
          · exact hvl.2.1
          · exact hvl.2.2.1
          · exact hvl.2.2.2.1
          · exact hvl.2.2.2.2.1
          · exact hvl.2.2.2.2.2.1),
       by decide, by decide, rfl, rfl, rfl,
       mkX86ElfRwMem_elfCodeLoaded _,
       fun i hi => mkX86ElfRwMem_rw_at (hvl.2.2.2.2.2.2.1 i hi) (by
         simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
         left
         rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi)⟩)
    (hmkRegs_rsp := fun _ _ _ _ => rfl)
    (hpatches_disj_ret := fun rsp loc p s a bs hvl hmem i hi => by
      have hpw := hvl.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hpw
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [s.out0.property]; exact hpw.1.1 i hi
      · rw [s.ctBs.property]; exact hpw.1.2.1 i hi
      · rw [s.ksBs.property]; exact hpw.1.2.2.1 i hi
      · rw [s.tag.property]; exact hpw.1.2.2.2.1 i hi
      · rw [s.expTag.property]; exact hpw.1.2.2.2.2 i hi)
    (hbase_pre := fun rsp loc p retAddr _ s _ hvl _ => by
      obtain ⟨_, _, _, _, _, _, hrOut, hoOut, hcOut, hkOut, htOut, heOut, hpw⟩ := hvl
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true] at hpw
      obtain ⟨⟨hdRO, hdRC, hdRK, hdRT, hdRE⟩, ⟨hdOC, hdOK, hdOT, hdOE⟩,
        ⟨hdCK, hdCT, hdCE⟩, ⟨hdKT, hdKE⟩, hdTE⟩ := hpw
      have hlen : p.toNat ≤ 2 ^ 64 := by have := p.isLt; omega
      have hlenR : (AsmCore.leBytes64 retAddr).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
      have hlo : s.out0.val.length ≤ 2 ^ 64 := by rw [s.out0.property]; exact hlen
      have hlc : s.ctBs.val.length ≤ 2 ^ 64 := by rw [s.ctBs.property]; exact hlen
      have hlk : s.ksBs.val.length ≤ 2 ^ 64 := by rw [s.ksBs.property]; exact hlen
      have hlt : s.tag.val.length ≤ 2 ^ 64 := by rw [s.tag.property]; decide
      have hle : s.expTag.val.length ≤ 2 ^ 64 := by rw [s.expTag.property]; decide
      let hRet := x86RwHeap rsp (AsmCore.leBytes64 retAddr)
      let hO := x86RwHeap loc.outPtr s.out0.val
      let hC := x86RwHeap loc.ctPtr s.ctBs.val
      let hK := x86RwHeap loc.ksPtr s.ksBs.val
      let hT := x86RwHeap loc.tagPtr s.tag.val
      let hE := x86RwHeap loc.expPtr s.expTag.val
      have hd_TE : hT.Disjoint hE := x86RwHeap_disjoint (by simpa [s.tag.property, s.expTag.property] using hdTE)
      have hd_KT : hK.Disjoint hT := x86RwHeap_disjoint (by simpa [s.ksBs.property, s.tag.property] using hdKT)
      have hd_KE : hK.Disjoint hE := x86RwHeap_disjoint (by simpa [s.ksBs.property, s.expTag.property] using hdKE)
      have hd_K_TE := specsHeap_disjoint_union_right hd_KT hd_KE
      have hd_CK : hC.Disjoint hK := x86RwHeap_disjoint (by simpa [s.ctBs.property, s.ksBs.property] using hdCK)
      have hd_CT : hC.Disjoint hT := x86RwHeap_disjoint (by simpa [s.ctBs.property, s.tag.property] using hdCT)
      have hd_CE : hC.Disjoint hE := x86RwHeap_disjoint (by simpa [s.ctBs.property, s.expTag.property] using hdCE)
      have hd_C_KTE := specsHeap_disjoint_union_right hd_CK (specsHeap_disjoint_union_right hd_CT hd_CE)
      have hd_OC : hO.Disjoint hC := x86RwHeap_disjoint (by simpa [s.out0.property, s.ctBs.property] using hdOC)
      have hd_OK : hO.Disjoint hK := x86RwHeap_disjoint (by simpa [s.out0.property, s.ksBs.property] using hdOK)
      have hd_OT : hO.Disjoint hT := x86RwHeap_disjoint (by simpa [s.out0.property, s.tag.property] using hdOT)
      have hd_OE : hO.Disjoint hE := x86RwHeap_disjoint (by simpa [s.out0.property, s.expTag.property] using hdOE)
      have hd_O_CKTE := specsHeap_disjoint_union_right hd_OC
        (specsHeap_disjoint_union_right hd_OK (specsHeap_disjoint_union_right hd_OT hd_OE))
      have hd_RO : hRet.Disjoint hO := x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, s.out0.property] using hdRO)
      have hd_RC : hRet.Disjoint hC := x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, s.ctBs.property] using hdRC)
      have hd_RK : hRet.Disjoint hK := x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, s.ksBs.property] using hdRK)
      have hd_RT : hRet.Disjoint hT := x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, s.tag.property] using hdRT)
      have hd_RE : hRet.Disjoint hE := x86RwHeap_disjoint (by simpa [AsmCore.leBytes64, s.expTag.property] using hdRE)
      have hd_R_ALL := specsHeap_disjoint_union_right hd_RO
        (specsHeap_disjoint_union_right hd_RC
          (specsHeap_disjoint_union_right hd_RK (specsHeap_disjoint_union_right hd_RT hd_RE)))
      let hBufs := hO.union (hC.union (hK.union (hT.union hE)))
      refine ⟨SpecsX86.emp, hRet.union hBufs, ?_, ?_⟩
      · refine ⟨hRet, hBufs, hd_R_ALL, rfl, x86RwHeap_holds_pointsTo64 rsp retAddr,
          ⟨hBufs, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right _,
            (specsHeap_union_empty_right _).symm,
            (sep_pure_left_x86 ⟨by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set]⟩).mpr
              ⟨hO, hC.union (hK.union (hT.union hE)), hd_O_CKTE, rfl,
                pointsToBytes_holds_of_rw_map _ _ hlo,
                ⟨hC, hK.union (hT.union hE), hd_C_KTE, rfl,
                  pointsToBytes_holds_of_rw_map _ _ hlc,
                  ⟨hK, hT.union hE, hd_K_TE, rfl,
                    pointsToBytes_holds_of_rw_map _ _ hlk,
                    ⟨hT, hE, hd_TE, rfl,
                      pointsToBytes_holds_of_rw_map _ _ hlt,
                      pointsToBytes_holds_of_rw_map _ _ hle⟩⟩⟩⟩, rfl⟩⟩
      · let m0 := mkX86ElfRwMem [(rsp, 8), (loc.outPtr, p.toNat), (loc.ctPtr, p.toNat),
            (loc.ksPtr, p.toNat), (loc.tagPtr, 16), (loc.expPtr, 16)]
        let m1 := patchRwBytesOnly m0 rsp (AsmCore.leBytes64 retAddr)
        let m2 := patchRwBytesOnly m1 loc.outPtr s.out0.val
        let m3 := patchRwBytesOnly m2 loc.ctPtr s.ctBs.val
        let m4 := patchRwBytesOnly m3 loc.ksPtr s.ksBs.val
        let m5 := patchRwBytesOnly m4 loc.tagPtr s.tag.val
        let m6 := patchRwBytesOnly m5 loc.expPtr s.expTag.val
        have hperm1 : ∀ a, m0.perm a = some Perm.rw ∧ m0.isLazyFree a = false →
            m1.perm a = some Perm.rw ∧ m1.isLazyFree a = false := fun a h =>
          ⟨by rw [patchRwBytesOnly_perm]; exact h.1, by rw [patchRwBytesOnly_isLazyFree]; exact h.2⟩
        have hperm2 : ∀ a, m0.perm a = some Perm.rw ∧ m0.isLazyFree a = false →
            m2.perm a = some Perm.rw ∧ m2.isLazyFree a = false := fun a h =>
          ⟨by rw [patchRwBytesOnly_perm]; exact (hperm1 a h).1,
           by rw [patchRwBytesOnly_isLazyFree]; exact (hperm1 a h).2⟩
        have hperm3 : ∀ a, m0.perm a = some Perm.rw ∧ m0.isLazyFree a = false →
            m3.perm a = some Perm.rw ∧ m3.isLazyFree a = false := fun a h =>
          ⟨by rw [patchRwBytesOnly_perm]; exact (hperm2 a h).1,
           by rw [patchRwBytesOnly_isLazyFree]; exact (hperm2 a h).2⟩
        have hperm4 : ∀ a, m0.perm a = some Perm.rw ∧ m0.isLazyFree a = false →
            m4.perm a = some Perm.rw ∧ m4.isLazyFree a = false := fun a h =>
          ⟨by rw [patchRwBytesOnly_perm]; exact (hperm3 a h).1,
           by rw [patchRwBytesOnly_isLazyFree]; exact (hperm3 a h).2⟩
        have hperm5 : ∀ a, m0.perm a = some Perm.rw ∧ m0.isLazyFree a = false →
            m5.perm a = some Perm.rw ∧ m5.isLazyFree a = false := fun a h =>
          ⟨by rw [patchRwBytesOnly_perm]; exact (hperm4 a h).1,
           by rw [patchRwBytesOnly_isLazyFree]; exact (hperm4 a h).2⟩
        have ha_eq : ∀ (base a : BitVec 64), base + BitVec.ofNat 64 (a - base).toNat = a := fun base a => by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        have hm1_R : hRet.Matches m1 := patchRwBytesOnly_x86RwHeap_self fun a hlt => by
          have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
          exact mkX86ElfRwMem_rw_at (by rw [← ha_eq rsp a]; exact hrOut _ hlt8) (by
            simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl hlt8)
        have hm6_R : hRet.Matches m6 :=
          patchRwBytesOnly_x86RwHeap_other
            (patchRwBytesOnly_x86RwHeap_other
              (patchRwBytesOnly_x86RwHeap_other
                (patchRwBytesOnly_x86RwHeap_other
                  (patchRwBytesOnly_x86RwHeap_other hm1_R
                    (rangesDisjoint_symm hlenR hlo (by simpa [AsmCore.leBytes64, s.out0.property] using hdRO)))
                  (rangesDisjoint_symm hlenR hlc (by simpa [AsmCore.leBytes64, s.ctBs.property] using hdRC)))
                (rangesDisjoint_symm hlenR hlk (by simpa [AsmCore.leBytes64, s.ksBs.property] using hdRK)))
              (rangesDisjoint_symm hlenR hlt (by simpa [AsmCore.leBytes64, s.tag.property] using hdRT)))
            (rangesDisjoint_symm hlenR hle (by simpa [AsmCore.leBytes64, s.expTag.property] using hdRE))
        have hm2_O : hO.Matches m2 := patchRwBytesOnly_x86RwHeap_self fun a hlt =>
          hperm1 a (by
            have hltp : (a - loc.outPtr).toNat < p.toNat := by rwa [s.out0.property] at hlt
            exact mkX86ElfRwMem_rw_at (by rw [← ha_eq loc.outPtr a]; exact hoOut _ hltp) (by
              simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
              exact Or.inr (Or.inl hltp)))
        have hm6_O : hO.Matches m6 :=
          patchRwBytesOnly_x86RwHeap_other
            (patchRwBytesOnly_x86RwHeap_other
              (patchRwBytesOnly_x86RwHeap_other
                (patchRwBytesOnly_x86RwHeap_other hm2_O
                  (rangesDisjoint_symm hlo hlc (by simpa [s.out0.property, s.ctBs.property] using hdOC)))
                (rangesDisjoint_symm hlo hlk (by simpa [s.out0.property, s.ksBs.property] using hdOK)))
              (rangesDisjoint_symm hlo hlt (by simpa [s.out0.property, s.tag.property] using hdOT)))
            (rangesDisjoint_symm hlo hle (by simpa [s.out0.property, s.expTag.property] using hdOE))
        have hm3_C : hC.Matches m3 := patchRwBytesOnly_x86RwHeap_self fun a hlt =>
          hperm2 a (by
            have hltp : (a - loc.ctPtr).toNat < p.toNat := by rwa [s.ctBs.property] at hlt
            exact mkX86ElfRwMem_rw_at (by rw [← ha_eq loc.ctPtr a]; exact hcOut _ hltp) (by
              simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
              exact Or.inr (Or.inr (Or.inl hltp))))
        have hm6_C : hC.Matches m6 :=
          patchRwBytesOnly_x86RwHeap_other
            (patchRwBytesOnly_x86RwHeap_other
              (patchRwBytesOnly_x86RwHeap_other hm3_C
                (rangesDisjoint_symm hlc hlk (by simpa [s.ctBs.property, s.ksBs.property] using hdCK)))
              (rangesDisjoint_symm hlc hlt (by simpa [s.ctBs.property, s.tag.property] using hdCT)))
            (rangesDisjoint_symm hlc hle (by simpa [s.ctBs.property, s.expTag.property] using hdCE))
        have hm4_K : hK.Matches m4 := patchRwBytesOnly_x86RwHeap_self fun a hlt =>
          hperm3 a (by
            have hltp : (a - loc.ksPtr).toNat < p.toNat := by rwa [s.ksBs.property] at hlt
            exact mkX86ElfRwMem_rw_at (by rw [← ha_eq loc.ksPtr a]; exact hkOut _ hltp) (by
              simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
              exact Or.inr (Or.inr (Or.inr (Or.inl hltp)))))
        have hm6_K : hK.Matches m6 :=
          patchRwBytesOnly_x86RwHeap_other
            (patchRwBytesOnly_x86RwHeap_other hm4_K
              (rangesDisjoint_symm hlk hlt (by simpa [s.ksBs.property, s.tag.property] using hdKT)))
            (rangesDisjoint_symm hlk hle (by simpa [s.ksBs.property, s.expTag.property] using hdKE))
        have hm5_T : hT.Matches m5 := patchRwBytesOnly_x86RwHeap_self fun a hlt =>
          hperm4 a (by
            have hlt16 : (a - loc.tagPtr).toNat < 16 := by rwa [s.tag.property] at hlt
            exact mkX86ElfRwMem_rw_at (by rw [← ha_eq loc.tagPtr a]; exact htOut _ hlt16) (by
              simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hlt16))))))
        have hm6_T : hT.Matches m6 :=
          patchRwBytesOnly_x86RwHeap_other hm5_T
            (rangesDisjoint_symm hlt hle (by simpa [s.tag.property, s.expTag.property] using hdTE))
        have hm6_E : hE.Matches m6 := patchRwBytesOnly_x86RwHeap_self fun a hlt =>
          hperm5 a (by
            have hlt16 : (a - loc.expPtr).toNat < 16 := by rwa [s.expTag.property] at hlt
            exact mkX86ElfRwMem_rw_at (by rw [← ha_eq loc.expPtr a]; exact heOut _ hlt16) (by
              simp only [inAnyRange, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hlt16))))))
        simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
        exact specsHeap_matches_union hd_R_ALL hm6_R
          (specsHeap_matches_union hd_O_CKTE hm6_O
            (specsHeap_matches_union hd_C_KTE hm6_C
              (specsHeap_matches_union hd_K_TE hm6_K (specsHeap_matches_union hd_TE hm6_T hm6_E)))))
    (hfiber := fun cenv loc p s₁ R₁ s0₁ s₂ _ _ hsat₁ => by
      rcases hsat₁ with ⟨_, ⟨h_ret, _, hd_ret_rest, rfl, hretH,
        ⟨_, h_R, hd_pre_R, rfl, ⟨_, _, _, rfl, ⟨rfl, hregs⟩,
          ⟨h_o1, _, hd_o1_r, rfl, ho1H,
            ⟨h_c1, _, hd_c1_r, rfl, hc1H,
              ⟨h_k1, _, hd_k1_r, rfl, hk1H,
                ⟨h_t1, h_e1, hd_t1_e1, rfl, ht1H, he1H⟩⟩⟩⟩⟩, hRH⟩⟩, hm₁⟩
      rw [specsHeap_union_empty_left] at hd_pre_R hd_ret_rest hm₁
      have hlp : p.toNat ≤ 2 ^ 64 := by have := p.isLt; omega
      have h16 : 16 ≤ 2 ^ 64 := by decide
      have ho1Eq := pointsToBytes_holds_iff_x86RwHeap (by rw [s₁.out0.property]; exact hlp) ho1H; subst ho1Eq
      have hc1Eq := pointsToBytes_holds_iff_x86RwHeap (by rw [s₁.ctBs.property]; exact hlp) hc1H; subst hc1Eq
      have hk1Eq := pointsToBytes_holds_iff_x86RwHeap (by rw [s₁.ksBs.property]; exact hlp) hk1H; subst hk1Eq
      have ht1Eq := pointsToBytes_holds_iff_x86RwHeap (by rw [s₁.tag.property]; exact h16) ht1H; subst ht1Eq
      have he1Eq := pointsToBytes_holds_iff_x86RwHeap (by rw [s₁.expTag.property]; exact h16) he1H; subst he1Eq
      have hlenO : s₂.out0.val.length = s₁.out0.val.length := s₂.out0.property.trans s₁.out0.property.symm
      have hlenC : s₂.ctBs.val.length = s₁.ctBs.val.length := s₂.ctBs.property.trans s₁.ctBs.property.symm
      have hlenK : s₂.ksBs.val.length = s₁.ksBs.val.length := s₂.ksBs.property.trans s₁.ksBs.property.symm
      have hlenT : s₂.tag.val.length = s₁.tag.val.length := s₂.tag.property.trans s₁.tag.property.symm
      have hlenE : s₂.expTag.val.length = s₁.expTag.val.length := s₂.expTag.property.trans s₁.expTag.property.symm
      -- Extract all pairwise disjointness facts cleanly
      have hd_o1_c1 := specsHeap_disjoint_rw_union_fst hd_o1_r
      have hd_o1_kte := specsHeap_disjoint_rw_union_snd hd_o1_r
      have hd_o1_k1 := specsHeap_disjoint_rw_union_fst hd_o1_kte
      have hd_o1_te := specsHeap_disjoint_rw_union_snd hd_o1_kte
      have hd_o1_t1 := specsHeap_disjoint_rw_union_fst hd_o1_te
      have hd_o1_e1 := specsHeap_disjoint_rw_union_snd hd_o1_te
      have hd_c1_k1 := specsHeap_disjoint_rw_union_fst hd_c1_r
      have hd_c1_te := specsHeap_disjoint_rw_union_snd hd_c1_r
      have hd_c1_t1 := specsHeap_disjoint_rw_union_fst hd_c1_te
      have hd_c1_e1 := specsHeap_disjoint_rw_union_snd hd_c1_te
      have hd_k1_t1 := specsHeap_disjoint_rw_union_fst hd_k1_r
      have hd_k1_e1 := specsHeap_disjoint_rw_union_snd hd_k1_r
      have hpre1_noro := specsHeap_union_no_ro (x86RwHeap_no_ro loc.outPtr s₁.out0.val)
        (specsHeap_union_no_ro (x86RwHeap_no_ro loc.ctPtr s₁.ctBs.val)
          (specsHeap_union_no_ro (x86RwHeap_no_ro loc.ksPtr s₁.ksBs.val)
            (specsHeap_union_no_ro (x86RwHeap_no_ro loc.tagPtr s₁.tag.val)
              (x86RwHeap_no_ro loc.expPtr s₁.expTag.val))))
      have hpre1_noaf := specsHeap_union_no_af (x86RwHeap_no_af loc.outPtr s₁.out0.val)
        (specsHeap_union_no_af (x86RwHeap_no_af loc.ctPtr s₁.ctBs.val)
          (specsHeap_union_no_af (x86RwHeap_no_af loc.ksPtr s₁.ksBs.val)
            (specsHeap_union_no_af (x86RwHeap_no_af loc.tagPtr s₁.tag.val)
              (x86RwHeap_no_af loc.expPtr s₁.expTag.val))))
      obtain ⟨hd_ret_pre1, hd_ret_R⟩ := specsHeap_disjoint_union_rw_left hpre1_noro hpre1_noaf hd_ret_rest
      have hd_ret_o1 := specsHeap_disjoint_rw_union_fst hd_ret_pre1
      have hd_ret_ck := specsHeap_disjoint_rw_union_snd hd_ret_pre1
      have hd_ret_c1 := specsHeap_disjoint_rw_union_fst hd_ret_ck
      have hd_ret_kt := specsHeap_disjoint_rw_union_snd hd_ret_ck
      have hd_ret_k1 := specsHeap_disjoint_rw_union_fst hd_ret_kt
      have hd_ret_te := specsHeap_disjoint_rw_union_snd hd_ret_kt
      have hd_ret_t1 := specsHeap_disjoint_rw_union_fst hd_ret_te
      have hd_ret_e1 := specsHeap_disjoint_rw_union_snd hd_ret_te
      have hd_o1_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_fst (specsHeap_disjoint_symm hd_pre_R))
      have hd_ck_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_snd (specsHeap_disjoint_symm hd_pre_R))
      have hd_c1_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_fst (specsHeap_disjoint_symm hd_ck_R))
      have hd_kt_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_snd (specsHeap_disjoint_symm hd_ck_R))
      have hd_k1_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_fst (specsHeap_disjoint_symm hd_kt_R))
      have hd_te_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_snd (specsHeap_disjoint_symm hd_kt_R))
      have hd_t1_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_fst (specsHeap_disjoint_symm hd_te_R))
      have hd_e1_R := specsHeap_disjoint_symm (specsHeap_disjoint_rw_union_snd (specsHeap_disjoint_symm hd_te_R))
      -- Transport all disjointness to `s₂`
      have hdisj2 : ∀ {a b : BitVec 64} {l1 l1' l2 l2' : List (BitVec 8)},
          l1'.length = l1.length → l2'.length = l2.length →
          (x86RwHeap a l1).Disjoint (x86RwHeap b l2) →
          (x86RwHeap a l1').Disjoint (x86RwHeap b l2') :=
        fun h1 h2 hd =>
          x86RwHeap_disjoint_same_len h1
            (specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len h2 (specsHeap_disjoint_symm hd)))
      have hd_t2_e2 := hdisj2 hlenT hlenE hd_t1_e1
      have hd_k2_t2 := hdisj2 hlenK hlenT hd_k1_t1
      have hd_k2_e2 := hdisj2 hlenK hlenE hd_k1_e1
      have hd_k2_te2 := specsHeap_disjoint_union_right hd_k2_t2 hd_k2_e2
      have hd_c2_k2 := hdisj2 hlenC hlenK hd_c1_k1
      have hd_c2_t2 := hdisj2 hlenC hlenT hd_c1_t1
      have hd_c2_e2 := hdisj2 hlenC hlenE hd_c1_e1
      have hd_c2_kte2 := specsHeap_disjoint_union_right hd_c2_k2 (specsHeap_disjoint_union_right hd_c2_t2 hd_c2_e2)
      have hd_o2_c2 := hdisj2 hlenO hlenC hd_o1_c1
      have hd_o2_k2 := hdisj2 hlenO hlenK hd_o1_k1
      have hd_o2_t2 := hdisj2 hlenO hlenT hd_o1_t1
      have hd_o2_e2 := hdisj2 hlenO hlenE hd_o1_e1
      have hd_o2_ckte2 := specsHeap_disjoint_union_right hd_o2_c2
        (specsHeap_disjoint_union_right hd_o2_k2 (specsHeap_disjoint_union_right hd_o2_t2 hd_o2_e2))
      have hd_ret_o2 := specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenO (specsHeap_disjoint_symm hd_ret_o1))
      have hd_ret_c2 := specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenC (specsHeap_disjoint_symm hd_ret_c1))
      have hd_ret_k2 := specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenK (specsHeap_disjoint_symm hd_ret_k1))
      have hd_ret_t2 := specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenT (specsHeap_disjoint_symm hd_ret_t1))
      have hd_ret_e2 := specsHeap_disjoint_symm (x86RwHeap_disjoint_same_len hlenE (specsHeap_disjoint_symm hd_ret_e1))
      have hd_o2_R := x86RwHeap_disjoint_same_len hlenO hd_o1_R
      have hd_c2_R := x86RwHeap_disjoint_same_len hlenC hd_c1_R
      have hd_k2_R := x86RwHeap_disjoint_same_len hlenK hd_k1_R
      have hd_t2_R := x86RwHeap_disjoint_same_len hlenT hd_t1_R
      have hd_e2_R := x86RwHeap_disjoint_same_len hlenE hd_e1_R
      have hd_pre2_R := specsHeap_disjoint_symm (specsHeap_disjoint_union_right (specsHeap_disjoint_symm hd_o2_R)
        (specsHeap_disjoint_union_right (specsHeap_disjoint_symm hd_c2_R)
          (specsHeap_disjoint_union_right (specsHeap_disjoint_symm hd_k2_R)
            (specsHeap_disjoint_union_right (specsHeap_disjoint_symm hd_t2_R) (specsHeap_disjoint_symm hd_e2_R)))))
      have hd_ret_pre2 := specsHeap_disjoint_union_right hd_ret_o2
        (specsHeap_disjoint_union_right hd_ret_c2
          (specsHeap_disjoint_union_right hd_ret_k2 (specsHeap_disjoint_union_right hd_ret_t2 hd_ret_e2)))
      have hd_ret_rest2 := specsHeap_disjoint_union_right hd_ret_pre2 hd_ret_R
      -- Matches extraction from `hm₁`
      have hm_ret := matches_union_left_x86 hd_ret_rest hm₁
      have hm_rest := matches_union_right_x86 hd_ret_rest hm₁
      have hm_pre1 := matches_union_left_x86 hd_pre_R hm_rest
      have hm_R := matches_union_right_x86 hd_pre_R hm_rest
      have hm_o1 := matches_union_left_x86 hd_o1_r hm_pre1
      have hm_c1_r := matches_union_right_x86 hd_o1_r hm_pre1
      have hm_c1 := matches_union_left_x86 hd_c1_r hm_c1_r
      have hm_k1_r := matches_union_right_x86 hd_c1_r hm_c1_r
      have hm_k1 := matches_union_left_x86 hd_k1_r hm_k1_r
      have hm_te1 := matches_union_right_x86 hd_k1_r hm_k1_r
      have hm_t1 := matches_union_left_x86 hd_t1_e1 hm_te1
      have hm_e1 := matches_union_right_x86 hd_t1_e1 hm_te1
      -- Sequential memory patching on `s0₁.mem`
      let m1 := patchRwBytesOnly s0₁.mem loc.outPtr s₂.out0.val
      let m2 := patchRwBytesOnly m1 loc.ctPtr s₂.ctBs.val
      let m3 := patchRwBytesOnly m2 loc.ksPtr s₂.ksBs.val
      let m4 := patchRwBytesOnly m3 loc.tagPtr s₂.tag.val
      let m5 := patchRwBytesOnly m4 loc.expPtr s₂.expTag.val
      have hpm : ∀ (m : X86.Memory) (base : BitVec 64) (bs : List (BitVec 8)) (h : SpecsX86.Heap),
          h.Matches m → h.Disjoint (x86RwHeap base bs) → h.Matches (patchRwBytesOnly m base bs) :=
        fun _ _ _ _ hm hd => patchRwBytesOnly_matches_of_rwDisjoint hm (specsHeap_disjoint_symm hd) rfl
      have hmw : ∀ (m : X86.Memory) (base : BitVec 64) (bs1 bs2 : List (BitVec 8)),
          bs2.length = bs1.length → (x86RwHeap base bs1).Matches m →
          (x86RwHeap base bs2).Matches (patchRwBytesOnly m base bs2) :=
        fun _ _ _ _ hlenEq hm =>
          patchRwBytesOnly_x86RwHeap_self fun _ hlt =>
            x86RwHeap_matches_rw_at hm (hlenEq ▸ hlt)
      have hdisj_self : ∀ {a b : SpecsX86.Heap}, b.Disjoint a → a.Disjoint b := specsHeap_disjoint_symm
      have hm_o2_5 : (x86RwHeap loc.outPtr s₂.out0.val).Matches m5 :=
        hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ (hmw _ _ _ _ hlenO hm_o1)
          hd_o2_c2) hd_o2_k2) hd_o2_t2) hd_o2_e2
      have hm_c1_1 : (x86RwHeap loc.ctPtr s₁.ctBs.val).Matches m1 :=
        hpm _ _ _ _ hm_c1 (hdisj_self (x86RwHeap_disjoint_same_len hlenO hd_o1_c1))
      have hm_c2_5 : (x86RwHeap loc.ctPtr s₂.ctBs.val).Matches m5 :=
        hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ (hmw _ _ _ _ hlenC hm_c1_1)
          hd_c2_k2) hd_c2_t2) hd_c2_e2
      have hm_k1_2 : (x86RwHeap loc.ksPtr s₁.ksBs.val).Matches m2 :=
        hpm _ _ _ _ (hpm _ _ _ _ hm_k1 (hdisj_self (x86RwHeap_disjoint_same_len hlenO hd_o1_k1)))
          (hdisj_self (x86RwHeap_disjoint_same_len hlenC hd_c1_k1))
      have hm_k2_5 : (x86RwHeap loc.ksPtr s₂.ksBs.val).Matches m5 :=
        hpm _ _ _ _ (hpm _ _ _ _ (hmw _ _ _ _ hlenK hm_k1_2) hd_k2_t2) hd_k2_e2
      have hm_t1_3 : (x86RwHeap loc.tagPtr s₁.tag.val).Matches m3 :=
        hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ hm_t1
          (hdisj_self (x86RwHeap_disjoint_same_len hlenO hd_o1_t1)))
          (hdisj_self (x86RwHeap_disjoint_same_len hlenC hd_c1_t1)))
          (hdisj_self (x86RwHeap_disjoint_same_len hlenK hd_k1_t1))
      have hm_t2_5 : (x86RwHeap loc.tagPtr s₂.tag.val).Matches m5 :=
        hpm _ _ _ _ (hmw _ _ _ _ hlenT hm_t1_3) hd_t2_e2
      have hm_e1_4 : (x86RwHeap loc.expPtr s₁.expTag.val).Matches m4 :=
        hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ hm_e1
          (hdisj_self (x86RwHeap_disjoint_same_len hlenO hd_o1_e1)))
          (hdisj_self (x86RwHeap_disjoint_same_len hlenC hd_c1_e1)))
          (hdisj_self (x86RwHeap_disjoint_same_len hlenK hd_k1_e1)))
          (hdisj_self (x86RwHeap_disjoint_same_len hlenT hd_t1_e1))
      have hm_e2_5 : (x86RwHeap loc.expPtr s₂.expTag.val).Matches m5 := hmw _ _ _ _ hlenE hm_e1_4
      have hm_ret_5 : h_ret.Matches m5 :=
        hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ hm_ret
          hd_ret_o2) hd_ret_c2) hd_ret_k2) hd_ret_t2) hd_ret_e2
      have hm_R_5 : h_R.Matches m5 :=
        hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ (hpm _ _ _ _ hm_R
          (hdisj_self hd_o2_R)) (hdisj_self hd_c2_R)) (hdisj_self hd_k2_R))
          (hdisj_self hd_t2_R)) (hdisj_self hd_e2_R)
      let hPre2 := (x86RwHeap loc.outPtr s₂.out0.val).union
        ((x86RwHeap loc.ctPtr s₂.ctBs.val).union
          ((x86RwHeap loc.ksPtr s₂.ksBs.val).union
            ((x86RwHeap loc.tagPtr s₂.tag.val).union (x86RwHeap loc.expPtr s₂.expTag.val))))
      refine ⟨R₁, h_ret.union (hPre2.union h_R),
        ⟨h_ret, hPre2.union h_R, hd_ret_rest2, rfl, hretH,
          ⟨hPre2, h_R, hd_pre2_R, rfl,
            (sep_pure_left_x86 ⟨by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set],
              by simp [CpuState.readReg64, RegFile.get, RegFile.set]⟩).mpr
              ⟨x86RwHeap loc.outPtr s₂.out0.val, _, hd_o2_ckte2, rfl,
                pointsToBytes_holds_of_rw_map _ _ (by rw [s₂.out0.property]; exact hlp),
                ⟨x86RwHeap loc.ctPtr s₂.ctBs.val, _, hd_c2_kte2, rfl,
                  pointsToBytes_holds_of_rw_map _ _ (by rw [s₂.ctBs.property]; exact hlp),
                  ⟨x86RwHeap loc.ksPtr s₂.ksBs.val, _, hd_k2_te2, rfl,
                    pointsToBytes_holds_of_rw_map _ _ (by rw [s₂.ksBs.property]; exact hlp),
                    ⟨x86RwHeap loc.tagPtr s₂.tag.val, x86RwHeap loc.expPtr s₂.expTag.val, hd_t2_e2, rfl,
                      pointsToBytes_holds_of_rw_map _ _ (by rw [s₂.tag.property]; exact h16),
                      pointsToBytes_holds_of_rw_map _ _ (by rw [s₂.expTag.property]; exact h16)⟩⟩⟩⟩,
            hRH⟩⟩, ?_⟩
      simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
      exact specsHeap_matches_union hd_ret_rest2 hm_ret_5
        (specsHeap_matches_union hd_pre2_R
          (specsHeap_matches_union hd_o2_ckte2 hm_o2_5
            (specsHeap_matches_union hd_c2_kte2 hm_c2_5
              (specsHeap_matches_union hd_k2_te2 hm_k2_5
                (specsHeap_matches_union hd_t2_e2 hm_t2_5 hm_e2_5)))) hm_R_5))

/-! ### 9a. `aead_open` Instruction Decodes (`0x80..0xee`) & Extra Step Combinators -/

private theorem dec_x86_aead_80 :
    X86.decode ((x86TextBytes.drop 0x80).take 3) = some (.mov .Q64 (.reg .r10) (.reg .rdi), 3) := by decide +kernel
private theorem dec_x86_aead_83 :
    X86.decode ((x86TextBytes.drop 0x83).take 3) = some (.mov .Q64 (.reg .r11) (.reg .rdx), 3) := by decide +kernel
private theorem dec_x86_aead_86 :
    X86.decode ((x86TextBytes.drop 0x86).take 3) = some (.mov .Q64 (.reg .rdi) (.reg .rsi), 3) := by decide +kernel
private theorem dec_x86_aead_89 :
    X86.decode ((x86TextBytes.drop 0x89).take 2) = some (.alu .xor .D32 (.reg .rdx) (.reg .rdx), 2) := by decide +kernel
private theorem dec_x86_aead_8b :
    X86.decode ((x86TextBytes.drop 0x8b).take 2) = some (.alu .xor .D32 (.reg .rsi) (.reg .rsi), 2) := by decide +kernel
private theorem dec_x86_aead_8d :
    X86.decode ((x86TextBytes.drop 0x8d).take 3) = some (.nop, 3) := by decide +kernel
private theorem dec_x86_aead_90 :
    X86.decode ((x86TextBytes.drop 0x90).take 5) =
      some (.movzx .D32 .B8 .rax (.mem (X86.MemAddr.mk .none (some .r8) (some (.rdx, .s1)) 0#64 false false)), 5) := by
  decide +kernel
private theorem dec_x86_aead_95 :
    X86.decode ((x86TextBytes.drop 0x95).take 4) =
      some (.alu .xor .B8 (.reg8 .al) (.mem (X86.MemAddr.mk .none (some .r9) (some (.rdx, .s1)) 0#64 false false)), 4) := by
  decide +kernel
private theorem dec_x86_aead_99 :
    X86.decode ((x86TextBytes.drop 0x99).take 3) = some (.movzx .D32 .B8 .rax (.reg8 .al), 3) := by decide +kernel
private theorem dec_x86_aead_9c :
    X86.decode ((x86TextBytes.drop 0x9c).take 2) = some (.alu .or .D32 (.reg .rax) (.reg .rsi), 2) := by decide +kernel
private theorem dec_x86_aead_9e :
    X86.decode ((x86TextBytes.drop 0x9e).take 4) = some (.alu .add .Q64 (.reg .rdx) (.imm 1#64), 4) := by decide +kernel
private theorem dec_x86_aead_a2 :
    X86.decode ((x86TextBytes.drop 0xa2).take 2) = some (.mov .D32 (.reg .rsi) (.reg .rax), 2) := by decide +kernel
private theorem dec_x86_aead_a4 :
    X86.decode ((x86TextBytes.drop 0xa4).take 4) = some (.alu .cmp .Q64 (.reg .rdx) (.imm 16#64), 4) := by decide +kernel
private theorem dec_x86_aead_a8 :
    X86.decode ((x86TextBytes.drop 0xa8).take 2) = some (.jccRel .ne 0xffffffffffffffe6#64, 2) := by decide +kernel
private theorem dec_x86_aead_aa :
    X86.decode ((x86TextBytes.drop 0xaa).take 2) = some (.test .D32 (.reg .rax) (.reg .rax), 2) := by decide +kernel
private theorem dec_x86_aead_ac :
    X86.decode ((x86TextBytes.drop 0xac).take 2) = some (.jccRel .ne 0x32#64, 2) := by decide +kernel
private theorem dec_x86_aead_ae :
    X86.decode ((x86TextBytes.drop 0xae).take 2) = some (.alu .xor .D32 (.reg .rax) (.reg .rax), 2) := by decide +kernel
private theorem dec_x86_aead_b0 :
    X86.decode ((x86TextBytes.drop 0xb0).take 3) = some (.test .Q64 (.reg .rcx) (.reg .rcx), 3) := by decide +kernel
private theorem dec_x86_aead_b3 :
    X86.decode ((x86TextBytes.drop 0xb3).take 2) = some (.jccRel .e 0x20#64, 2) := by decide +kernel
private theorem dec_x86_aead_b5 :
    X86.decode ((x86TextBytes.drop 0xb5).take 11) = some (.nop, 11) := by decide +kernel
private theorem dec_x86_aead_c0 :
    X86.decode ((x86TextBytes.drop 0xc0).take 4) =
      some (.movzx .D32 .B8 .rdx (.mem (X86.MemAddr.mk .none (some .rdi) (some (.rax, .s1)) 0#64 false false)), 4) := by
  decide +kernel
private theorem dec_x86_aead_c4 :
    X86.decode ((x86TextBytes.drop 0xc4).take 4) =
      some (.alu .xor .B8 (.reg8 .dl) (.mem (X86.MemAddr.mk .none (some .r11) (some (.rax, .s1)) 0#64 false false)), 4) := by
  decide +kernel
private theorem dec_x86_aead_c8 :
    X86.decode ((x86TextBytes.drop 0xc8).take 4) =
      some (.mov .B8 (.mem (X86.MemAddr.mk .none (some .r10) (some (.rax, .s1)) 0#64 false false)) (.reg8 .dl), 4) := by
  decide +kernel
private theorem dec_x86_aead_cc :
    X86.decode ((x86TextBytes.drop 0xcc).take 4) = some (.alu .add .Q64 (.reg .rax) (.imm 1#64), 4) := by decide +kernel
private theorem dec_x86_aead_d0 :
    X86.decode ((x86TextBytes.drop 0xd0).take 3) = some (.alu .cmp .Q64 (.reg .rcx) (.reg .rax), 3) := by decide +kernel
private theorem dec_x86_aead_d3 :
    X86.decode ((x86TextBytes.drop 0xd3).take 2) = some (.jccRel .ne 0xffffffffffffffeb#64, 2) := by decide +kernel
private theorem dec_x86_aead_d5 :
    X86.decode ((x86TextBytes.drop 0xd5).take 5) = some (.mov .D32 (.reg .rax) (.imm 1#64), 5) := by decide +kernel
private theorem slice_x86_aead_da :
    (x86TextBytes.drop 0xda).take 1 = [0xC3#8] := by decide +kernel
private theorem dec_x86_aead_e0 :
    X86.decode ((x86TextBytes.drop 0xe0).take 3) = some (.test .Q64 (.reg .rcx) (.reg .rcx), 3) := by decide +kernel
private theorem dec_x86_aead_e3 :
    X86.decode ((x86TextBytes.drop 0xe3).take 2) = some (.jccRel .e 0x07#64, 2) := by decide +kernel
private theorem dec_x86_aead_e5 :
    X86.decode ((x86TextBytes.drop 0xe5).take 2) = some (.alu .xor .D32 (.reg .rax) (.reg .rax), 2) := by decide +kernel
private theorem dec_x86_aead_e7 :
    X86.decode ((x86TextBytes.drop 0xe7).take 3) = some (.mov .Q64 (.reg .rdi) (.reg .r10), 3) := by decide +kernel
private theorem slice_x86_aead_ea :
    (x86TextBytes.drop 0xea).take 2 = [0xF3#8, 0xAA#8] := by decide +kernel
private theorem dec_x86_aead_ec :
    X86.decode ((x86TextBytes.drop 0xec).take 2) = some (.alu .xor .D32 (.reg .rax) (.reg .rax), 2) := by decide +kernel
private theorem slice_x86_aead_ee :
    (x86TextBytes.drop 0xee).take 1 = [0xC3#8] := by decide +kernel

/-- Running 32-bit OR-accumulator of XORed tag bytes (mirrors `aead_open`'s 16-byte loop). -/
private def tagDiffAcc : List (BitVec 8) → List (BitVec 8) → BitVec 32 → BitVec 32
  | b1 :: t1, b2 :: t2, acc => tagDiffAcc t1 t2 ((b1 ^^^ b2).zeroExtend 32 ||| acc)
  | _, _, acc => acc

private theorem zeroExtend32_of_byte_eq_zero_iff (b : BitVec 8) :
    (b.zeroExtend 32 == 0#32) = (b == 0#8) := by
  by_cases h : b = 0#8
  · subst h; rfl
  · have hne : b.zeroExtend 32 ≠ 0#32 := fun heq => by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega), BitVec.toNat_zero] at this
      exact h (BitVec.eq_of_toNat_eq this)
    rw [beq_false_of_ne hne, beq_false_of_ne h]

private theorem xor8_eq_zero_iff (a b : BitVec 8) :
    (a ^^^ b == 0#8) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a ^^^ b ≠ 0#8 := fun heq => by
      have h1 : (a ^^^ b) ^^^ b = 0#8 ^^^ b := congrArg (· ^^^ b) heq
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h1
      exact h h1
    rw [beq_false_of_ne hne, decide_eq_false h]

private theorem or32_eq_zero_iff (x y : BitVec 32) :
    (x ||| y == 0#32) = (x == 0#32 && y == 0#32) := by
  by_cases hx : x = 0#32
  · subst hx; simp
  · have hne : x ||| y ≠ 0#32 := fun heq => by
      apply hx
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := congrArg (fun v => v.getLsbD i) heq
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at h1
      cases hx' : x.getLsbD i
      · rw [BitVec.getLsbD_zero]
      · rw [hx', Bool.true_or] at h1; cases h1
    rw [beq_false_of_ne hne, beq_false_of_ne hx, Bool.false_and]

private theorem tagDiffAcc_eq_zero_iff (xs ys : List (BitVec 8)) (h : xs.length = ys.length) (acc : BitVec 32) :
    (tagDiffAcc xs ys acc == 0#32) = (acc == 0#32 && decide (xs = ys)) := by
  induction xs generalizing ys acc with
  | nil =>
    cases ys with
    | nil => simp [tagDiffAcc]
    | cons _ _ => simp at h
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt =>
      simp only [tagDiffAcc]
      rw [ih yt (by simpa using h) ((x ^^^ y).zeroExtend 32 ||| acc),
        or32_eq_zero_iff, zeroExtend32_of_byte_eq_zero_iff, xor8_eq_zero_iff]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]

private theorem zeroExtend32_eq_zero_iff (v : BitVec 32) :
    (v.zeroExtend 64 == 0#64) = (v == 0#32) := by
  by_cases h : v = 0#32
  · subst h; rfl
  · have hne : v.zeroExtend 64 ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega), BitVec.toNat_zero] at this
      exact h (BitVec.eq_of_toNat_eq this)
    rw [beq_false_of_ne hne, beq_false_of_ne h]

private theorem zeroExtend8_to_32_to_64 (b : BitVec 8) :
    (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Public Phase-1 tag-loop trace (`16` iterations at `0x2011f0..0x201208`). -/
private def x86AeadTagLoopTrace (tagPtr expPtr : BitVec 64) (idx : Nat) : Nat → List X86.Effect
  | 0 => []
  | 1 =>
    [.pc 0x2011f0#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x2011f5#64, .memRead (expPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x2011f9#64, .pc 0x2011fc#64, .pc 0x2011fe#64, .pc 0x201202#64, .pc 0x201204#64,
     .pc 0x201208#64, .branch false]
  | n + 2 =>
    [.pc 0x2011f0#64, .memRead (tagPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x2011f5#64, .memRead (expPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x2011f9#64, .pc 0x2011fc#64, .pc 0x2011fe#64, .pc 0x201202#64, .pc 0x201204#64,
     .pc 0x201208#64, .branch true] ++
      x86AeadTagLoopTrace tagPtr expPtr (idx + 1) (n + 1)

/-- Public Phase-1 trace for `aead_open` from `0x2011e0` up to the verdict cut at `0x20120c`. -/
private def x86AeadPhase1Trace (loc : X86AeadLayout) : List X86.Effect :=
  [.pc 0x2011e0#64, .pc 0x2011e3#64, .pc 0x2011e6#64, .pc 0x2011e9#64, .pc 0x2011eb#64,
   .pc 0x2011ed#64] ++
  x86AeadTagLoopTrace loc.tagPtr loc.expPtr 0 16 ++
  [.pc 0x20120a#64]

/-- Public Phase-2 accept XOR-loop trace (`0x201220..0x201233`). -/
private def x86AeadAcceptLoopTrace (outPtr ctPtr ksPtr : BitVec 64) (idx : Nat) :
    Nat → List X86.Effect
  | 0 => []
  | 1 =>
    [.pc 0x201220#64, .memRead (ctPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x201224#64, .memRead (ksPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x201228#64, .memWrite (outPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x20122c#64, .pc 0x201230#64, .pc 0x201233#64, .branch false]
  | n + 2 =>
    [.pc 0x201220#64, .memRead (ctPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x201224#64, .memRead (ksPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x201228#64, .memWrite (outPtr + BitVec.ofNat 64 idx) 1,
     .pc 0x20122c#64, .pc 0x201230#64, .pc 0x201233#64, .branch true] ++
      x86AeadAcceptLoopTrace outPtr ctPtr ksPtr (idx + 1) (n + 1)

/-- Public Phase-2 trace for `aead_open` parameterized by the single declassified verdict `b`. -/
private def x86AeadPhase2Trace (rsp : BitVec 64) (loc : X86AeadLayout) (n : Nat) (b : Bool) :
    List X86.Effect :=
  if b then
    if n = 0 then
      [.pc 0x20120e#64, .pc 0x201210#64, .pc 0x201213#64, .branch true,
       .pc 0x201235#64, .pc 0x20123a#64, .memRead rsp 8]
    else
      [.pc 0x20120e#64, .pc 0x201210#64, .pc 0x201213#64, .branch false, .pc 0x201215#64] ++
      x86AeadAcceptLoopTrace loc.outPtr loc.ctPtr loc.ksPtr 0 n ++
      [.pc 0x201235#64, .pc 0x20123a#64, .memRead rsp 8]
  else
    if n = 0 then
      [.pc 0x201240#64, .pc 0x201243#64, .branch true,
       .pc 0x20124c#64, .pc 0x20124e#64, .memRead rsp 8]
    else
      [.pc 0x201240#64, .pc 0x201243#64, .branch false, .pc 0x201245#64, .pc 0x201247#64] ++
      repStosbZeroTrace 0x20124a#64 loc.outPtr n ++
      [.pc 0x20124c#64, .pc 0x20124e#64, .memRead rsp 8]

private theorem traceAvoidsSites_aead_phase1 (loc : X86AeadLayout) :
    traceAvoidsSites [(0x20120c#64, .branch true)] (x86AeadPhase1Trace loc) := by
  have hloop : ∀ (idx k : Nat) (rip : BitVec 64),
      X86.Effect.pc rip ∈ x86AeadTagLoopTrace loc.tagPtr loc.expPtr idx k → rip ≠ 0x20120c#64 := by
    intro idx k
    induction k generalizing idx with
    | zero => intro _ h; cases h
    | succ k' ih =>
      cases k' with
      | zero =>
        intro rip h
        simp only [x86AeadTagLoopTrace, List.mem_cons, List.not_mem_nil, or_false, false_or,
          AsmCore.Effect.pc.injEq, reduceCtorEq] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      | succ k'' =>
        intro rip h
        simp only [x86AeadTagLoopTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h
        rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrec
        all_goals first | decide | exact ih (idx + 1) rip hrec
  intro rip hmem
  simp only [x86AeadPhase1Trace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    AsmCore.Effect.pc.injEq] at hmem
  have hne : rip ≠ 0x20120c#64 := by
    rcases hmem with ((rfl | rfl | rfl | rfl | rfl | rfl) | h1) | rfl
    all_goals first | decide | exact hloop 0 16 rip h1
  simp [SpecsX86.CutMap.lookup, beq_false_of_ne hne.symm]

private theorem traceAvoidsSites_aead_phase2 (rsp : BitVec 64) (loc : X86AeadLayout) (n : Nat) (b : Bool) :
    traceAvoidsSites [(0x20120c#64, .branch true)] (x86AeadPhase2Trace rsp loc n b) := by
  have hacc : ∀ (idx k : Nat) (rip : BitVec 64),
      X86.Effect.pc rip ∈ x86AeadAcceptLoopTrace loc.outPtr loc.ctPtr loc.ksPtr idx k →
        rip ≠ 0x20120c#64 := by
    intro idx k
    induction k generalizing idx with
    | zero => intro _ h; cases h
    | succ k' ih =>
      cases k' with
      | zero =>
        intro rip h
        simp only [x86AeadAcceptLoopTrace, List.mem_cons, List.not_mem_nil, or_false, false_or,
          AsmCore.Effect.pc.injEq, reduceCtorEq] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      | succ k'' =>
        intro rip h
        simp only [x86AeadAcceptLoopTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h
        rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | hrec
        all_goals first | decide | exact ih (idx + 1) rip hrec
  have hstos : ∀ (dst : BitVec 64) (k : Nat) (rip : BitVec 64),
      X86.Effect.pc rip ∈ repStosbZeroTrace 0x20124a#64 dst k → rip ≠ 0x20120c#64 := by
    intro dst k
    induction k generalizing dst with
    | zero => intro _ h; cases h
    | succ k' ih =>
      intro rip h
      simp only [repStosbZeroTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, AsmCore.Effect.pc.injEq, reduceCtorEq] at h
      rcases h with rfl | hrec
      · decide
      · exact ih (dst + 1#64) rip hrec
  intro rip hmem
  have hne : rip ≠ 0x20120c#64 := by
    cases b with
    | true =>
      by_cases hn : n = 0
      · simp only [x86AeadPhase2Trace, hn, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
      · simp only [x86AeadPhase2Trace, hn, ↓reduceIte, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hmem
        rcases hmem with ((rfl | rfl | rfl | rfl) | h1) | (rfl | rfl)
        all_goals first | decide | exact hacc 0 n rip h1
    | false =>
      by_cases hn : n = 0
      · simp only [x86AeadPhase2Trace, hn, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> decide
      · simp only [x86AeadPhase2Trace, hn, ↓reduceIte, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hmem
        rcases hmem with ((rfl | rfl | rfl | rfl) | h1) | (rfl | rfl)
        all_goals first | decide | exact hstos loc.outPtr n rip h1
  simp [SpecsX86.CutMap.lookup, beq_false_of_ne hne.symm]

section AeadReach
open scoped _root_.X86.SepNotation

/-- Traced `movzx eax, al` preserving `eax = b.zeroExtend 64`. -/
private theorem step_movzx_d32_b8_al_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {b : BitVec 8} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) = some (.movzx .D32 .B8 .rax (.reg8 .al), len))
    (hrax : rb.readReg64 .rax = b.zeroExtend 64)
    (hcont : X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn (rb.writeReg64 .rax (b.zeroExtend 64)) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb.writeReg64 .rax (b.zeroExtend 64)) (uf := RFlagsMask.none)
    (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hsA : s.regs.get .rax = b.zeroExtend 64 := (reg64_of_state hRb .rax).trans hrax
      have hsAl : s.readReg8 .al = b := by
        simp only [CpuState.readReg8, Reg8.isHigh, Reg8.toReg64, Bool.false_eq_true, ↓reduceIte, hsA]
        exact truncate8_zeroExtend8 b
      have htr : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
        ext i hi; by_cases h8 : i < 8 <;> simp [h8]
      have hexec : X86.execInstPure (.movzx .D32 .B8 .rax (.reg8 .al)) len s =
          EvalResult.pure ((s.writeReg64 .rax (b.zeroExtend 64)).setRip
            (x86TextBase + BitVec.ofNat 64 (off + len))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.readRmOperand,
          CpuState.writeRegSize, CpuState.writeReg32, CpuState.writeReg64,
          hsAl, htr, hRip, hpc, EvalResult.pure]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.rmReadEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont

/-- Traced `test r32, r32` on `v.zeroExtend 64`, setting `zf = (v == 0#32)`. -/
private theorem step_test32_self_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {r : Reg64} {v : BitVec 32} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) = some (.test .D32 (.reg r) (.reg r), len))
    (hr : rb.readReg64 r = v.zeroExtend 64)
    (hcont : ∀ rbFinal : X86Regs,
      (∀ r', rbFinal.readReg64 r' = rb.readReg64 r') →
      rbFinal.rflags.zf = (v == 0#32) →
      rbFinal.rflags.df = rb.rflags.df → rbFinal.mxcsr = rb.mxcsr →
      X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
        post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let f' := (X86.computeLogicFlags .D32 (v.zeroExtend 64) rb.rflags.df).1
  let rb' : X86Regs := { rb with rflags := f' }
  have hzf : f'.zf = (v == 0#32) := by
    simpa [f', X86.computeLogicFlags, X86.opSizeMask, zeroExtend32_and_mask] using
      zeroExtend32_eq_zero_iff v
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb') (uf := { af := true }) (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hsr : s.regs.get r = v.zeroExtend 64 := (reg64_of_state hRb r).trans hr
      have hfl := rflags_of_state hRb
      have hexec : X86.execInstPure (.test .D32 (.reg r) (.reg r)) len s =
          { state := (s.setRFlags f').setRip (x86TextBase + BitVec.ofNat 64 (off + len)),
            undefFlags := { af := true } } := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalTest, X86.readRmOperand,
          X86.readOperand, CpuState.readRegSize, CpuState.readReg32, X86.opSizeMask,
          hsr, hfl, truncate32_zeroExtend32, BitVec.and_self, zeroExtend32_and_mask,
          hRip, hpc, f']
        rfl
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec], by rw [hexec], fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.opReadEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag =>
      hcont rbFinal
        (fun r' => by simpa [rb', X86Regs.readReg64] using agreeExcept_readReg64 hag r')
        (by rw [agreeExcept_zf hag rfl]; exact hzf)
        (by simpa [rb', f', X86.computeLogicFlags] using agreeExcept_df hag)
        (by simpa [rb'] using agreeExcept_mxcsr hag)

private theorem truncate32_and_mask32 (x : BitVec 64) :
    (x &&& X86.opSizeMask .D32).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, X86.opSizeMask, mask32_getLsbD i (by omega)]
  simp [hi]

/-- Traced `mov dst32, imm` zero-extending the low 32 bits of `imm` into `dst`. -/
private theorem step_mov32_imm_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {off len : Nat} {dst : Reg64} {imm : BitVec 64} {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hoff : off + len ≤ x86TextLen) (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((x86TextBytes.drop off).take len) = some (.mov .D32 (.reg dst) (.imm imm), len))
    (hcont : X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 (off + len))
      (X86.codeAt x86TextBase x86TextBytes ∗
        X86.regsOwn (rb.writeReg64 dst ((imm.truncate 32).zeroExtend 64)) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (x86TextBase + BitVec.ofNat 64 off)]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (x86TextBase + BitVec.ofNat 64 off)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (x86TextBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      x86TextBase + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_pure_ct_ctx x86TextBytes_len_le (by rw [x86TextBytes_len]; exact hoff) hpos hle15 hdec
    (nextPc := x86TextBase + BitVec.ofNat 64 (off + len))
    (rb' := rb.writeReg64 dst ((imm.truncate 32).zeroExtend 64)) (uf := RFlagsMask.none)
    (ctDelta := [.pc (x86TextBase + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      have hexec : X86.execInstPure (.mov .D32 (.reg dst) (.imm imm)) len s =
          EvalResult.pure ((s.writeReg64 dst ((imm.truncate 32).zeroExtend 64)).setRip
            (x86TextBase + BitVec.ofNat 64 (off + len))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.readOperand, X86.writeRmOperand,
          CpuState.writeRegSize, CpuState.writeReg32, CpuState.writeReg64, truncate32_and_mask32,
          hRip, hpc, EvalResult.pure]
      refine ⟨by rw [hexec]; exact hRun, by rw [hexec]; rfl, by rw [hexec]; subst hRb; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl, by rw [hexec]; rfl,
        by rw [hexec]; rfl, by rw [hexec]; rfl, fun _ _ => ?_⟩
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      simp [X86.rmWriteEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont

/-! ### 9b. `aead_open` Phase 1 (16-byte CT Tag Accumulation to `0x20120c`) -/

private theorem x86_aead_tag_loop_reachesEff (tagPtr expPtr : BitVec 64)
    (idx : Nat) (tRem eRem : List (BitVec 8)) (acc : BitVec 32)
    (htLen : tRem.length = 16 - idx) (heLen : eRem.length = 16 - idx) (hlt : idx < 16)
    (rb : X86Regs) (ct : List X86.Effect) (F : X86.SepProp)
    (hr8 : rb.readReg64 .r8 = tagPtr) (hr9 : rb.readReg64 .r9 = expPtr)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 idx)
    (hrsi : rb.readReg64 .rsi = acc.zeroExtend 64) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) (x86TextBase + BitVec.ofNat 64 0x90)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (tagPtr + BitVec.ofNat 64 idx) .full tRem ∗
        X86.ptsTo (expPtr + BitVec.ofNat 64 idx) .full eRem ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      (fun pc' => ∃ₛ rb',
        ⌜pc' = x86TextBase + BitVec.ofNat 64 0xaa ∧
          (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → rb'.readReg64 r = rb.readReg64 r) ∧
          rb'.readReg64 .rax = (tagDiffAcc tRem eRem acc).zeroExtend 64 ∧
          rb'.rflags.df = rb.rflags.df ∧ rb'.mxcsr = rb.mxcsr⌝ ∗
        X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb' ∗
        X86.ptsTo (tagPtr + BitVec.ofNat 64 idx) .full tRem ∗
        X86.ptsTo (expPtr + BitVec.ofNat 64 idx) .full eRem ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ x86AeadTagLoopTrace tagPtr expPtr idx (16 - idx)) ∗ F) := by
  induction tRem generalizing idx eRem acc rb ct F with
  | nil => simp at htLen; omega
  | cons tb ttail ih =>
    cases eRem with
    | nil => simp at heLen; omega
    | cons eb etail =>
      have hlen_t : ttail.length + 1 = 16 - idx := by simpa using htLen
      have hlen_e : etail.length + 1 = 16 - idx := by simpa using heLen
      have hsplit : ∀ (base : BitVec 64) (b : BitVec 8) (t : List (BitVec 8)),
          t.length + 1 ≤ 2 ^ 64 →
          X86.ptsTo (base + BitVec.ofNat 64 idx) .full (b :: t) =
            (X86.ptsTo (base + BitVec.ofNat 64 idx) .full [b] ∗
              X86.ptsTo (base + BitVec.ofNat 64 (idx + 1)) .full t) := by
        intro base b t hle
        have h1 : b :: t = [b] ++ t := rfl
        rw [h1, X86.ptsTo_append (by simp only [List.length_singleton]; omega)]
        have haddr : base + BitVec.ofNat 64 idx + BitVec.ofNat 64 [b].length =
            base + BitVec.ofNat 64 (idx + 1) := by
          simp only [List.length_singleton, BitVec.ofNat_add, BitVec.add_assoc]
        rw [haddr]
      rw [hsplit tagPtr tb ttail (by omega), hsplit expPtr eb etail (by omega)]
      -- 0x90: movzx eax, byte[r8+rdx]
      refine X86.ReachesEff.mono_pre (by sep_perm)
        (step_movzx_d32_b8_idx_ctx (off := 0x90) (len := 5) (dst := .rax) (baseR := .r8) (idxR := .rdx)
          (baseAddr := tagPtr) (idxVal := BitVec.ofNat 64 idx)
          (b := tb) (q := .full) (rb := rb) (ct := ct)
          (F := X86.ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full ttail ∗
            X86.ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗
            X86.ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full etail ∗ F)
          (by decide) (by decide) (by decide) dec_x86_aead_90 hr8 hrdx ?_)
      -- 0x95: xor al, byte[r9+rdx]
      let ct1 : List X86.Effect :=
        ct ++ [.pc (x86TextBase + BitVec.ofNat 64 0x90), .memRead (tagPtr + BitVec.ofNat 64 idx) 1]
      refine X86.ReachesEff.mono_pre (by sep_perm)
        (step_xor_b8_idx_ctx (off := 0x95) (len := 4) (dst8 := .al) (baseR := .r9) (idxR := .rdx)
          (baseAddr := expPtr) (idxVal := BitVec.ofNat 64 idx)
          (va := tb) (vb := eb) (q := .full)
          (rb := rb.writeReg64 .rax (tb.zeroExtend 64)) (ct := ct1)
          (F := X86.ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
            X86.ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full ttail ∗
            X86.ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full etail ∗ F)
          (by decide) (by decide) (by decide) dec_x86_aead_95 rfl
          (by dsimp only [Reg8.toReg64]; rw [reg64_write_eq])
          (by rw [reg64_write_ne _ _ (by decide)]; exact hr9)
          (by rw [reg64_write_ne _ _ (by decide)]; exact hrdx)
          fun r2 hr2 hdf2 hmx2 => ?_)
      have hr2_keep : ∀ r, r ≠ .rax → r2.readReg64 r = rb.readReg64 r := fun r hra => by
        rw [hr2 r]; dsimp only [Reg8.toReg64]; rw [reg64_write_ne _ _ hra, reg64_write_ne _ _ hra]
      have hr2_rax : r2.readReg64 .rax = (tb ^^^ eb).zeroExtend 64 := by
        rw [hr2 .rax]; dsimp only [Reg8.toReg64]; rw [reg64_write_eq]
      -- 0x99: movzx eax, al
      let ct2 : List X86.Effect :=
        ct1 ++ [.pc (x86TextBase + BitVec.ofNat 64 0x95), .memRead (expPtr + BitVec.ofNat 64 idx) 1]
      refine X86.ReachesEff.mono_pre (by sep_perm)
        (step_movzx_d32_b8_al_ctx (off := 0x99) (len := 3) (b := tb ^^^ eb) (rb := r2) (ct := ct2)
          (F := X86.ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
            X86.ptsTo (tagPtr + BitVec.ofNat 64 (idx + 1)) .full ttail ∗
            X86.ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗
            X86.ptsTo (expPtr + BitVec.ofNat 64 (idx + 1)) .full etail ∗ F)
          (by decide) (by decide) (by decide) dec_x86_aead_99 hr2_rax ?_)
      -- 0x9c: or eax, esi
      let acc' : BitVec 32 := (tb ^^^ eb).zeroExtend 32 ||| acc
      refine step_or32_reg_ctx (off := 0x9c) (len := 2) (va := (tb ^^^ eb).zeroExtend 32) (vb := acc)
        (by decide) (by decide) (by decide) dec_x86_aead_9c
        (by rw [reg64_write_eq, zeroExtend8_to_32_to_64])
        (by rw [reg64_write_ne _ _ (by decide)]; exact (hr2_keep .rsi (by decide)).trans hrsi)
        fun r3 hr3 hdf3 hmx3 => ?_
      -- 0x9e: add rdx, 1
      refine step_add64_imm1_ctx (off := 0x9e) (len := 4) (r := .rdx)
        (by decide) (by decide) (by decide) dec_x86_aead_9e fun r4 hr4 hdf4 hmx4 => ?_
      -- 0xa2: mov esi, eax
      refine step_mov32_reg_ctx (off := 0xa2) (len := 2)
        (by decide) (by decide) (by decide) dec_x86_aead_a2 ?_
      -- 0xa4: cmp rdx, 16
      refine step_cmp64_imm_ctx (off := 0xa4) (len := 4) (lhs := .rdx) (imm := 16#64)
        (by decide) (by decide) (by decide) dec_x86_aead_a4 fun r5 hr5 hzf5 hdf5 hmx5 => ?_
      have hr5_keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → r5.readReg64 r = rb.readReg64 r :=
        fun r hra hrd hrs => by
          rw [hr5 r, reg64_write_ne _ _ hrs, hr4 r, reg64_write_ne _ _ hrd,
            hr3 r, reg64_write_ne _ _ hra, reg64_write_ne _ _ hra]
          exact hr2_keep r hra
      have hr5_rax : r5.readReg64 .rax = acc'.zeroExtend 64 := by
        rw [hr5 .rax, reg64_write_ne _ _ (by decide), hr4 .rax, reg64_write_ne _ _ (by decide),
          hr3 .rax, reg64_write_eq]
      have hr5_rsi : r5.readReg64 .rsi = acc'.zeroExtend 64 := by
        rw [hr5 .rsi, reg64_write_eq, hr4 .rax, reg64_write_ne _ _ (by decide),
          hr3 .rax, reg64_write_eq, truncate32_zeroExtend32]
      have hr5_rdx : r5.readReg64 .rdx = BitVec.ofNat 64 (idx + 1) := by
        rw [hr5 .rdx, reg64_write_ne _ _ (by decide), hr4 .rdx, reg64_write_eq,
          hr3 .rdx, reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide),
          hr2_keep .rdx (by decide), hrdx, BitVec.ofNat_add]
      have hzf5' : r5.rflags.zf = (BitVec.ofNat 64 (idx + 1) == 16#64) := by
        rw [hzf5, reg64_write_ne _ _ (by decide), hr4 .rdx, reg64_write_eq,
          hr3 .rdx, reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide),
          hr2_keep .rdx (by decide), hrdx, BitVec.ofNat_add]
      have hdf5_0 : r5.rflags.df = rb.rflags.df := hdf5.trans (hdf4.trans (hdf3.trans hdf2))
      have hmx5_0 : r5.mxcsr = rb.mxcsr := hmx5.trans (hmx4.trans (hmx3.trans hmx2))
      have h90 : x86TextBase + BitVec.ofNat 64 0x90 = 0x2011f0#64 := rfl
      have h95 : x86TextBase + BitVec.ofNat 64 0x95 = 0x2011f5#64 := rfl
      have h99 : x86TextBase + BitVec.ofNat 64 0x99 = 0x2011f9#64 := rfl
      have h9c : x86TextBase + BitVec.ofNat 64 0x9c = 0x2011fc#64 := rfl
      have h9e : x86TextBase + BitVec.ofNat 64 0x9e = 0x2011fe#64 := rfl
      have ha2 : x86TextBase + BitVec.ofNat 64 0xa2 = 0x201202#64 := rfl
      have ha4 : x86TextBase + BitVec.ofNat 64 0xa4 = 0x201204#64 := rfl
      have ha8 : x86TextBase + BitVec.ofNat 64 0xa8 = 0x201208#64 := rfl
      by_cases hlast : idx + 1 = 16
      · have hzfT : r5.rflags.zf = true := by rw [hzf5', hlast]; decide
        have hneF : evalCond .ne r5.rflags = false := by simp [X86.evalCond, hzfT]
        have htNil : ttail = [] := List.eq_nil_of_length_eq_zero (by omega)
        have heNil : etail = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine step_jcc_ctx (off := 0xa8) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0xaa)
          (by decide) (by decide) (by decide) dec_x86_aead_a8
          (by simp [hneF]; rw [BitVec.add_assoc]; rfl) ?_
        refine X86.ReachesEff.conseq X86.Entails.rfl (X86.ReachesEff.refl _ _ _ _) fun pc' => ?_
        refine X86.pure_sepConj_elim_left fun hpc' => ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ r5)
        have hrem1 : 16 - idx = 1 := by omega
        refine X86.pure_sepConj_intro_left ⟨hpc', hr5_keep,
          by rw [htNil, heNil]; simpa [tagDiffAcc, acc'] using hr5_rax, hdf5_0, hmx5_0⟩ ?_
        dsimp only [ct2, ct1]
        rw [htNil, heNil, hrem1, hneF, h90, h95, h99, h9c, h9e, ha2, ha4, ha8]
        simp only [x86AeadTagLoopTrace, List.append_assoc, List.cons_append, List.nil_append]
        sep_perm
      · have hltNext : idx + 1 < 16 := by omega
        have hneBV : BitVec.ofNat 64 (idx + 1) ≠ 16#64 := fun heq => by
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          have h16 : (16#64 : BitVec 64).toNat = 16 := by decide
          omega
        have hzfF : r5.rflags.zf = false := by rw [hzf5']; exact beq_false_of_ne hneBV
        have hneT : evalCond .ne r5.rflags = true := by simp [X86.evalCond, hzfF]
        refine step_jcc_ctx (off := 0xa8) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0x90)
          (by decide) (by decide) (by decide) dec_x86_aead_a8
          (by simp [hneT, x86TextBase]) ?_
        let ctNext : List X86.Effect :=
          ((((((ct2 ++ [.pc (x86TextBase + BitVec.ofNat 64 0x99)]) ++
            [.pc (x86TextBase + BitVec.ofNat 64 0x9c)]) ++
            [.pc (x86TextBase + BitVec.ofNat 64 0x9e)]) ++
            [.pc (x86TextBase + BitVec.ofNat 64 0xa2)]) ++
            [.pc (x86TextBase + BitVec.ofNat 64 0xa4)]) ++
            [.pc (x86TextBase + BitVec.ofNat 64 0xa8), .branch (evalCond .ne r5.rflags)])
        have hih := ih (idx + 1) etail acc' (by omega) (by omega) hltNext r5 ctNext
          (X86.ptsTo (tagPtr + BitVec.ofNat 64 idx) .full [tb] ∗
            X86.ptsTo (expPtr + BitVec.ofNat 64 idx) .full [eb] ∗ F)
          ((hr5_keep .r8 (by decide) (by decide) (by decide)).trans hr8)
          ((hr5_keep .r9 (by decide) (by decide) (by decide)).trans hr9)
          hr5_rdx hr5_rsi
        refine X86.ReachesEff.conseq (by sep_perm) hih fun pc' => ?_
        refine X86.sepExists_elim fun rbF =>
          X86.pure_sepConj_elim_left fun ⟨hpc', hregF, hraxF, hdfF, hmxF⟩ => ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbF)
        refine X86.pure_sepConj_intro_left
          ⟨hpc', fun r hra hrd hrs => (hregF r hra hrd hrs).trans (hr5_keep r hra hrd hrs),
           by simpa [tagDiffAcc, acc'] using hraxF, hdfF.trans hdf5_0, hmxF.trans hmx5_0⟩ ?_
        have hrem2 : ∃ m, 16 - idx = m + 2 ∧ 16 - (idx + 1) = m + 1 :=
          ⟨16 - idx - 2, by omega, by omega⟩
        obtain ⟨m, hm1, hm2⟩ := hrem2
        have htr : ctNext ++ x86AeadTagLoopTrace tagPtr expPtr (idx + 1) (16 - (idx + 1)) =
            ct ++ x86AeadTagLoopTrace tagPtr expPtr idx (16 - idx) := by
          rw [hm1, hm2]
          simp only [ctNext, ct2, ct1, hneT, h90, h95, h99, h9c, h9e, ha2, ha4, ha8,
            x86AeadTagLoopTrace, List.append_assoc, List.cons_append, List.nil_append]
        rw [htr]
        sep_perm

private theorem aead_open_x86_phase1_reachesEff (rsp retAddr : BitVec 64)
    (loc : X86AeadLayout) (p : BitVec 32) (s : X86AeadSec p) (rb0 : X86Regs)
    (hrdi0 : rb0.readReg64 .rdi = loc.outPtr) (hrsi0 : rb0.readReg64 .rsi = loc.ctPtr)
    (hrdx0 : rb0.readReg64 .rdx = loc.ksPtr) (hrcx0 : rb0.readReg64 .rcx = BitVec.ofNat 64 p.toNat)
    (hr80 : rb0.readReg64 .r8 = loc.tagPtr) (hr90 : rb0.readReg64 .r9 = loc.expPtr) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) 0x2011e0#64
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
          X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
          X86.ptsTo loc.expPtr .full s.expTag.val) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (fun pc' => ∃ₛ rb',
        ⌜pc' = 0x20120c#64 ∧
          rb'.readReg64 .rsp = rb0.readReg64 .rsp ∧
          rb'.readReg64 .r10 = loc.outPtr ∧
          rb'.readReg64 .rdi = loc.ctPtr ∧
          rb'.readReg64 .r11 = loc.ksPtr ∧
          rb'.readReg64 .rcx = BitVec.ofNat 64 p.toNat ∧
          rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
          rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
          rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
          rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
          rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
          rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
          rb'.rflags.zf = decide (s.tag.val = s.expTag.val) ∧
          rb'.rflags.df = rb0.rflags.df ∧
          rb'.mxcsr = rb0.mxcsr⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
          X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
          X86.ptsTo loc.expPtr .full s.expTag.val) ∗
        X86.ctTraceOwn (x86AeadPhase1Trace loc)) := by
  have h80 : x86TextBase + BitVec.ofNat 64 0x80 = 0x2011e0#64 := rfl
  have h83 : x86TextBase + BitVec.ofNat 64 0x83 = 0x2011e3#64 := rfl
  have h86 : x86TextBase + BitVec.ofNat 64 0x86 = 0x2011e6#64 := rfl
  have h89 : x86TextBase + BitVec.ofNat 64 0x89 = 0x2011e9#64 := rfl
  have h8b : x86TextBase + BitVec.ofNat 64 0x8b = 0x2011eb#64 := rfl
  have h8d : x86TextBase + BitVec.ofNat 64 0x8d = 0x2011ed#64 := rfl
  have haa : x86TextBase + BitVec.ofNat 64 0xaa = 0x20120a#64 := rfl
  have hac : x86TextBase + BitVec.ofNat 64 0xac = 0x20120c#64 := rfl
  rw [← h80]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_mov64_reg_ctx (off := 0x80) (len := 3) (rb := rb0) (ct := [])
      (F := X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
          X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
          X86.ptsTo loc.expPtr .full s.expTag.val))
      (by decide) (by decide) (by decide) dec_x86_aead_80 ?_)
  refine step_mov64_reg_ctx (off := 0x83) (len := 3) (by decide) (by decide) (by decide) dec_x86_aead_83 ?_
  refine step_mov64_reg_ctx (off := 0x86) (len := 3) (by decide) (by decide) (by decide) dec_x86_aead_86 ?_
  refine step_xor32_self_ctx (off := 0x89) (len := 2) (by decide) (by decide) (by decide) dec_x86_aead_89
    fun rb1 hreg1 hdf1 hmx1 => ?_
  refine step_xor32_self_ctx (off := 0x8b) (len := 2) (by decide) (by decide) (by decide) dec_x86_aead_8b
    fun rb2 hreg2 hdf2 hmx2 => ?_
  refine step_nop_ct_ctx (off := 0x8d) (len := 3) x86TextBytes_len_le
    (by rw [x86TextBytes_len]; decide) (by decide) (by decide) dec_x86_aead_8d ?_
  have hreg2_keep : ∀ r, r ≠ .r10 → r ≠ .r11 → r ≠ .rdi → r ≠ .rdx → r ≠ .rsi →
      rb2.readReg64 r = rb0.readReg64 r := fun r h10 h11 hdi hd hs => by
    rw [hreg2 r, reg64_write_ne _ _ hs, hreg1 r, reg64_write_ne _ _ hd,
      reg64_write_ne _ _ hdi, reg64_write_ne _ _ h11, reg64_write_ne _ _ h10]
  have hrb2_r10 : rb2.readReg64 .r10 = loc.outPtr := by
    rw [hreg2 .r10, reg64_write_ne _ _ (by decide), hreg1 .r10, reg64_write_ne _ _ (by decide),
      reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide), reg64_write_eq]; exact hrdi0
  have hrb2_r11 : rb2.readReg64 .r11 = loc.ksPtr := by
    rw [hreg2 .r11, reg64_write_ne _ _ (by decide), hreg1 .r11, reg64_write_ne _ _ (by decide),
      reg64_write_ne _ _ (by decide), reg64_write_eq, reg64_write_ne _ _ (by decide)]; exact hrdx0
  have hrb2_rdi : rb2.readReg64 .rdi = loc.ctPtr := by
    rw [hreg2 .rdi, reg64_write_ne _ _ (by decide), hreg1 .rdi, reg64_write_ne _ _ (by decide),
      reg64_write_eq, reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hrsi0
  have hrb2_rdx : rb2.readReg64 .rdx = BitVec.ofNat 64 0 := by
    rw [hreg2 .rdx, reg64_write_ne _ _ (by decide), hreg1 .rdx, reg64_write_eq]
  have hrb2_rsi : rb2.readReg64 .rsi = (0#32 : BitVec 32).zeroExtend 64 := by
    rw [hreg2 .rsi, reg64_write_eq]; rfl
  let ctPre : List X86.Effect :=
    ((((([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0x80)]) ++
      [.pc (x86TextBase + BitVec.ofNat 64 0x83)]) ++
      [.pc (x86TextBase + BitVec.ofNat 64 0x86)]) ++
      [.pc (x86TextBase + BitVec.ofNat 64 0x89)]) ++
      [.pc (x86TextBase + BitVec.ofNat 64 0x8b)]) ++
      [.pc (x86TextBase + BitVec.ofNat 64 0x8d)]
  have hloop := x86_aead_tag_loop_reachesEff loc.tagPtr loc.expPtr 0 s.tag.val s.expTag.val 0#32
    (by simpa using s.tag.property) (by simpa using s.expTag.property) (by decide) rb2 ctPre
    (X86.retSlot rsp retAddr ∗ X86.ptsTo loc.outPtr .full s.out0.val ∗
      X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val)
    ((hreg2_keep .r8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr80)
    ((hreg2_keep .r9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr90)
    hrb2_rdx hrb2_rsi
  simp only [BitVec.add_zero, Nat.sub_zero] at hloop
  refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre (by sep_perm) hloop) fun pc1 => ?_
  refine X86.ReachesEff.exists_left fun rb3 => ?_
  refine X86.ReachesEff.pure_left fun ⟨hpc1, hreg3, hrax3, hdf3, hmx3⟩ => ?_
  subst hpc1
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_test32_self_ctx (off := 0xaa) (len := 2) (r := .rax)
      (v := tagDiffAcc s.tag.val s.expTag.val 0#32) (rb := rb3)
      (ct := ctPre ++ x86AeadTagLoopTrace loc.tagPtr loc.expPtr 0 16)
      (F := X86.retSlot rsp retAddr ∗ X86.ptsTo loc.outPtr .full s.out0.val ∗
        X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
        X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val)
      (by decide) (by decide) (by decide) dec_x86_aead_aa hrax3 fun rb4 hreg4 hzf4 hdf4 hmx4 => ?_)
  refine X86.ReachesEff.conseq X86.Entails.rfl (X86.ReachesEff.refl _ _ _ _) fun pc' => ?_
  refine X86.pure_sepConj_elim_left fun hpc' => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb4)
  have hreg4_3 : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → rb4.readReg64 r = rb2.readReg64 r :=
    fun r hra hrd hrs => (hreg4 r).trans (hreg3 r hra hrd hrs)
  have hreg4_0 : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → r ≠ .r10 → r ≠ .r11 → r ≠ .rdi →
      rb4.readReg64 r = rb0.readReg64 r := fun r hra hrd hrs h10 h11 hdi =>
    (hreg4_3 r hra hrd hrs).trans (hreg2_keep r h10 h11 hdi hrd hrs)
  have hzf4' : rb4.rflags.zf = decide (s.tag.val = s.expTag.val) := by
    rw [hzf4, tagDiffAcc_eq_zero_iff _ _ (s.tag.property.trans s.expTag.property.symm)]
    simp
  refine X86.pure_sepConj_intro_left ?_ ?_
  · refine ⟨hpc'.trans hac,
      hreg4_0 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      (hreg4_3 .r10 (by decide) (by decide) (by decide)).trans hrb2_r10,
      (hreg4_3 .rdi (by decide) (by decide) (by decide)).trans hrb2_rdi,
      (hreg4_3 .r11 (by decide) (by decide) (by decide)).trans hrb2_r11,
      (hreg4_0 .rcx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrcx0,
      hreg4_0 .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg4_0 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg4_0 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg4_0 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg4_0 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg4_0 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hzf4', hdf4.trans (hdf3.trans (hdf2.trans hdf1)),
      hmx4.trans (hmx3.trans (hmx2.trans hmx1))⟩
  · have htr : (ctPre ++ x86AeadTagLoopTrace loc.tagPtr loc.expPtr 0 16) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xaa)] = x86AeadPhase1Trace loc := by
      dsimp only [ctPre]
      rw [h80, h83, h86, h89, h8b, h8d, haa]
      simp only [x86AeadPhase1Trace, List.nil_append, List.cons_append]
    rw [htr]
    refine X86.Entails.trans (by sep_perm :
      X86.Entails
        (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb4 ∗ X86.ctUnboundedCtx ∗
          X86.ctTraceOwn (x86AeadPhase1Trace loc) ∗
          (X86.retSlot rsp retAddr ∗ X86.ptsTo loc.outPtr .full s.out0.val ∗
            X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
            X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val))
        ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
          (X86.regsOwn rb4 ∗ X86.retSlot rsp retAddr ∗
            (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
              X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
              X86.ptsTo loc.expPtr .full s.expTag.val) ∗
            X86.ctTraceOwn (x86AeadPhase1Trace loc))))
      (X86.sepConj_elim_right _ _)

/-! ### 9c. `aead_open` Phase 2 Accept (`0x20120e..0x20123a`, XOR decrypt + `eax := 1`) -/

private theorem x86_aead_accept_loop_reachesEff (outPtr ctPtr ksPtr : BitVec 64)
    (idx totalLen : Nat) (hfit : totalLen < 2 ^ 64)
    (outRem ctRem ksRem : List (BitVec 8))
    (hoLen : outRem.length = totalLen - idx) (hcLen : ctRem.length = totalLen - idx)
    (hkLen : ksRem.length = totalLen - idx) (hpos : idx < totalLen)
    (rb : X86Regs) (ct : List X86.Effect) (F : X86.SepProp)
    (hr10 : rb.readReg64 .r10 = outPtr) (hrdi : rb.readReg64 .rdi = ctPtr)
    (hr11 : rb.readReg64 .r11 = ksPtr) (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 totalLen)
    (hrax : rb.readReg64 .rax = BitVec.ofNat 64 idx) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) (x86TextBase + BitVec.ofNat 64 0xc0)
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full outRem ∗
        X86.ptsTo (ctPtr + BitVec.ofNat 64 idx) .full ctRem ∗
        X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full ksRem ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      (fun pc' => ∃ₛ rb',
        ⌜pc' = x86TextBase + BitVec.ofNat 64 0xd5 ∧
          (∀ r, r ≠ .rax → r ≠ .rdx → rb'.readReg64 r = rb.readReg64 r) ∧
          rb'.rflags.df = rb.rflags.df ∧ rb'.mxcsr = rb.mxcsr⌝ ∗
        X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rb' ∗
        X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full (xorBytes ctRem ksRem) ∗
        X86.ptsTo (ctPtr + BitVec.ofNat 64 idx) .full ctRem ∗
        X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full ksRem ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ x86AeadAcceptLoopTrace outPtr ctPtr ksPtr idx (totalLen - idx)) ∗ F) := by
  induction outRem generalizing idx ctRem ksRem rb ct F with
  | nil => simp at hoLen; omega
  | cons ob otail ih =>
    cases ctRem with
    | nil => simp at hcLen; omega
    | cons cb ctail =>
      cases ksRem with
      | nil => simp at hkLen; omega
      | cons kb ktail =>
        have hlen_o : otail.length + 1 = totalLen - idx := by simpa using hoLen
        have hlen_c : ctail.length + 1 = totalLen - idx := by simpa using hcLen
        have hlen_k : ktail.length + 1 = totalLen - idx := by simpa using hkLen
        have hsplit : ∀ (base : BitVec 64) (b : BitVec 8) (t : List (BitVec 8)),
            t.length + 1 ≤ 2 ^ 64 →
            X86.ptsTo (base + BitVec.ofNat 64 idx) .full (b :: t) =
              (X86.ptsTo (base + BitVec.ofNat 64 idx) .full [b] ∗
                X86.ptsTo (base + BitVec.ofNat 64 (idx + 1)) .full t) := by
          intro base b t hle
          have h1 : b :: t = [b] ++ t := rfl
          rw [h1, X86.ptsTo_append (by simp only [List.length_singleton]; omega)]
          have haddr : base + BitVec.ofNat 64 idx + BitVec.ofNat 64 [b].length =
              base + BitVec.ofNat 64 (idx + 1) := by
            simp only [List.length_singleton, BitVec.ofNat_add, BitVec.add_assoc]
          rw [haddr]
        rw [hsplit outPtr ob otail (by omega), hsplit ctPtr cb ctail (by omega),
          hsplit ksPtr kb ktail (by omega)]
        -- 0xc0: movzx edx, byte[rdi+rax]
        refine X86.ReachesEff.mono_pre (by sep_perm)
          (step_movzx_d32_b8_idx_ctx (off := 0xc0) (len := 4) (dst := .rdx) (baseR := .rdi) (idxR := .rax)
            (baseAddr := ctPtr) (idxVal := BitVec.ofNat 64 idx)
            (b := cb) (q := .full) (rb := rb) (ct := ct)
            (F := X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [ob] ∗
              X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full otail ∗
              X86.ptsTo (ctPtr + BitVec.ofNat 64 (idx + 1)) .full ctail ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full [kb] ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 (idx + 1)) .full ktail ∗ F)
            (by decide) (by decide) (by decide) dec_x86_aead_c0 hrdi hrax ?_)
        -- 0xc4: xor dl, byte[r11+rax]
        let ct1 : List X86.Effect :=
          ct ++ [.pc (x86TextBase + BitVec.ofNat 64 0xc0), .memRead (ctPtr + BitVec.ofNat 64 idx) 1]
        refine X86.ReachesEff.mono_pre (by sep_perm)
          (step_xor_b8_idx_ctx (off := 0xc4) (len := 4) (dst8 := .dl) (baseR := .r11) (idxR := .rax)
            (baseAddr := ksPtr) (idxVal := BitVec.ofNat 64 idx)
            (va := cb) (vb := kb) (q := .full)
            (rb := rb.writeReg64 .rdx (cb.zeroExtend 64)) (ct := ct1)
            (F := X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [ob] ∗
              X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full otail ∗
              X86.ptsTo (ctPtr + BitVec.ofNat 64 idx) .full [cb] ∗
              X86.ptsTo (ctPtr + BitVec.ofNat 64 (idx + 1)) .full ctail ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 (idx + 1)) .full ktail ∗ F)
            (by decide) (by decide) (by decide) dec_x86_aead_c4 rfl
            (by dsimp only [Reg8.toReg64]; rw [reg64_write_eq])
            (by rw [reg64_write_ne _ _ (by decide)]; exact hr11)
            (by rw [reg64_write_ne _ _ (by decide)]; exact hrax)
            fun r2 hr2 hdf2 hmx2 => ?_)
        -- 0xc8: mov [r10+rax], dl
        have hr2_keep : ∀ r, r ≠ .rdx → r2.readReg64 r = rb.readReg64 r := fun r hrd => by
          rw [hr2 r]; dsimp only [Reg8.toReg64]; rw [reg64_write_ne _ _ hrd, reg64_write_ne _ _ hrd]
        let ct2 : List X86.Effect :=
          ct1 ++ [.pc (x86TextBase + BitVec.ofNat 64 0xc4), .memRead (ksPtr + BitVec.ofNat 64 idx) 1]
        refine X86.ReachesEff.mono_pre (by sep_perm)
          (step_mov_b8_store_idx_ctx (off := 0xc8) (len := 4) (baseR := .r10) (idxR := .rax) (src8 := .dl)
            (baseAddr := outPtr) (idxVal := BitVec.ofNat 64 idx)
            (oldB := ob) (b := cb ^^^ kb) (rb := r2) (ct := ct2)
            (F := X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full otail ∗
              X86.ptsTo (ctPtr + BitVec.ofNat 64 idx) .full [cb] ∗
              X86.ptsTo (ctPtr + BitVec.ofNat 64 (idx + 1)) .full ctail ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full [kb] ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 (idx + 1)) .full ktail ∗ F)
            (by decide) (by decide) (by decide) dec_x86_aead_c8 rfl
            ((hr2_keep .r10 (by decide)).trans hr10) ((hr2_keep .rax (by decide)).trans hrax)
            (by dsimp only [Reg8.toReg64]; rw [hr2 .rdx]; dsimp only [Reg8.toReg64]; rw [reg64_write_eq]) ?_)
        -- 0xcc: add rax, 1
        let ct3 : List X86.Effect :=
          ct2 ++ [.pc (x86TextBase + BitVec.ofNat 64 0xc8), .memWrite (outPtr + BitVec.ofNat 64 idx) 1]
        refine X86.ReachesEff.mono_pre (by sep_perm)
          (step_add64_imm1_ctx (off := 0xcc) (len := 4) (r := .rax) (rb := r2) (ct := ct3)
            (F := X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [cb ^^^ kb] ∗
              X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full otail ∗
              X86.ptsTo (ctPtr + BitVec.ofNat 64 idx) .full [cb] ∗
              X86.ptsTo (ctPtr + BitVec.ofNat 64 (idx + 1)) .full ctail ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full [kb] ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 (idx + 1)) .full ktail ∗ F)
            (by decide) (by decide) (by decide) dec_x86_aead_cc fun r3 hr3 hdf3 hmx3 => ?_)
        -- 0xd0: cmp rcx, rax
        refine step_cmp64_reg_ctx (off := 0xd0) (len := 3) (lhs := .rcx) (rhs := .rax)
          (by decide) (by decide) (by decide) dec_x86_aead_d0 fun r4 hr4 hzf4 hdf4 hmx4 => ?_
        have hr4_keep : ∀ r, r ≠ .rax → r ≠ .rdx → r4.readReg64 r = rb.readReg64 r := fun r hra hrd => by
          rw [hr4 r, hr3 r, reg64_write_ne _ _ hra]; exact hr2_keep r hrd
        have hrax4 : r4.readReg64 .rax = BitVec.ofNat 64 (idx + 1) := by
          rw [hr4 .rax, hr3 .rax, reg64_write_eq, hr2_keep .rax (by decide), hrax, BitVec.ofNat_add]
        have hzf4' : r4.rflags.zf = (BitVec.ofNat 64 totalLen == BitVec.ofNat 64 (idx + 1)) := by
          rw [hzf4, hr3 .rcx, reg64_write_ne _ _ (by decide), hr2_keep .rcx (by decide), hrcx,
            hr3 .rax, reg64_write_eq, hr2_keep .rax (by decide), hrax, BitVec.ofNat_add]
        have hdf4_0 : r4.rflags.df = rb.rflags.df := hdf4.trans (hdf3.trans hdf2)
        have hmx4_0 : r4.mxcsr = rb.mxcsr := hmx4.trans (hmx3.trans hmx2)
        have hc0 : x86TextBase + BitVec.ofNat 64 0xc0 = 0x201220#64 := rfl
        have hc4 : x86TextBase + BitVec.ofNat 64 0xc4 = 0x201224#64 := rfl
        have hc8 : x86TextBase + BitVec.ofNat 64 0xc8 = 0x201228#64 := rfl
        have hcc : x86TextBase + BitVec.ofNat 64 0xcc = 0x20122c#64 := rfl
        have hd0 : x86TextBase + BitVec.ofNat 64 0xd0 = 0x201230#64 := rfl
        have hd3 : x86TextBase + BitVec.ofNat 64 0xd3 = 0x201233#64 := rfl
        by_cases hlast : idx + 1 = totalLen
        · have hzfT : r4.rflags.zf = true := by rw [hzf4', hlast]; simp
          have hneF : evalCond .ne r4.rflags = false := by simp [X86.evalCond, hzfT]
          have hoNil : otail = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hcNil : ctail = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hkNil : ktail = [] := List.eq_nil_of_length_eq_zero (by omega)
          refine step_jcc_ctx (off := 0xd3) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0xd5)
            (by decide) (by decide) (by decide) dec_x86_aead_d3
            (by simp [hneF]; rw [BitVec.add_assoc]; rfl) ?_
          refine X86.ReachesEff.conseq X86.Entails.rfl (X86.ReachesEff.refl _ _ _ _) fun pc' => ?_
          refine X86.pure_sepConj_elim_left fun hpc' => ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ r4)
          refine X86.pure_sepConj_intro_left ⟨hpc', hr4_keep, hdf4_0, hmx4_0⟩ ?_
          have hrem1 : totalLen - idx = 1 := by omega
          dsimp only [ct3, ct2, ct1]
          rw [hoNil, hcNil, hkNil, hrem1, hneF, hc0, hc4, hc8, hcc, hd0, hd3]
          simp only [xorBytes, x86AeadAcceptLoopTrace, List.append_assoc, List.cons_append, List.nil_append]
          rw [X86.ptsTo_nil, X86.ptsTo_nil, X86.ptsTo_nil]
          simp only [X86.sepConj_emp, X86.emp_sepConj]
          sep_perm
        · have hltNext : idx + 1 < totalLen := by omega
          have hneBV : BitVec.ofNat 64 totalLen ≠ BitVec.ofNat 64 (idx + 1) := fun heq => by
            have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at this
            omega
          have hzfF : r4.rflags.zf = false := by rw [hzf4']; exact beq_false_of_ne hneBV
          have hneT : evalCond .ne r4.rflags = true := by simp [X86.evalCond, hzfF]
          refine step_jcc_ctx (off := 0xd3) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0xc0)
            (by decide) (by decide) (by decide) dec_x86_aead_d3
            (by simp [hneT, x86TextBase]) ?_
          let ctNext : List X86.Effect :=
            ((ct3 ++ [.pc (x86TextBase + BitVec.ofNat 64 0xcc)]) ++
            [.pc (x86TextBase + BitVec.ofNat 64 0xd0)]) ++
            [.pc (x86TextBase + BitVec.ofNat 64 0xd3), .branch (evalCond .ne r4.rflags)]
          have hih := ih (idx + 1) ctail ktail (by omega) (by omega) (by omega) hltNext r4 ctNext
            (X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [cb ^^^ kb] ∗
              X86.ptsTo (ctPtr + BitVec.ofNat 64 idx) .full [cb] ∗
              X86.ptsTo (ksPtr + BitVec.ofNat 64 idx) .full [kb] ∗ F)
            ((hr4_keep .r10 (by decide) (by decide)).trans hr10)
            ((hr4_keep .rdi (by decide) (by decide)).trans hrdi)
            ((hr4_keep .r11 (by decide) (by decide)).trans hr11)
            ((hr4_keep .rcx (by decide) (by decide)).trans hrcx)
            hrax4
          refine X86.ReachesEff.conseq (by sep_perm) hih fun pc' => ?_
          refine X86.sepExists_elim fun rbF =>
            X86.pure_sepConj_elim_left fun ⟨hpc', hregF, hdfF, hmxF⟩ => ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbF)
          refine X86.pure_sepConj_intro_left
            ⟨hpc', fun r hra hrd => (hregF r hra hrd).trans (hr4_keep r hra hrd),
             hdfF.trans hdf4_0, hmxF.trans hmx4_0⟩ ?_
          have hrem2 : ∃ m, totalLen - idx = m + 2 ∧ totalLen - (idx + 1) = m + 1 :=
            ⟨totalLen - idx - 2, by omega, by omega⟩
          obtain ⟨m, hm1, hm2⟩ := hrem2
          have htr : ctNext ++ x86AeadAcceptLoopTrace outPtr ctPtr ksPtr (idx + 1) (totalLen - (idx + 1)) =
              ct ++ x86AeadAcceptLoopTrace outPtr ctPtr ksPtr idx (totalLen - idx) := by
            rw [hm1, hm2]
            simp only [ctNext, ct3, ct2, ct1, hneT, hc0, hc4, hc8, hcc, hd0, hd3,
              x86AeadAcceptLoopTrace, List.append_assoc, List.cons_append, List.nil_append]
          rw [htr]
          have hxorSplit : X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full (xorBytes (cb :: ctail) (kb :: ktail)) =
              (X86.ptsTo (outPtr + BitVec.ofNat 64 idx) .full [cb ^^^ kb] ∗
                X86.ptsTo (outPtr + BitVec.ofNat 64 (idx + 1)) .full (xorBytes ctail ktail)) := by
            simp only [xorBytes]
            exact hsplit outPtr (cb ^^^ kb) (xorBytes ctail ktail)
              (by rw [xorBytes_length ctail ktail (by omega)]; omega)
          rw [hxorSplit]
          sep_perm

private theorem aead_open_x86_phase2_accept_reachesEff (rsp retAddr : BitVec 64)
    (loc : X86AeadLayout) (p : BitVec 32) (s : X86AeadSec p) (rbCut : X86Regs)
    (hrspC : rbCut.readReg64 .rsp = rsp)
    (hr10C : rbCut.readReg64 .r10 = loc.outPtr) (hrdiC : rbCut.readReg64 .rdi = loc.ctPtr)
    (hr11C : rbCut.readReg64 .r11 = loc.ksPtr) (hrcxC : rbCut.readReg64 .rcx = BitVec.ofNat 64 p.toNat) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) 0x20120e#64
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbCut ∗
        X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
          X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
          X86.ptsTo loc.expPtr .full s.expTag.val) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (fun pc' => ∃ₛ rb',
        ⌜pc' = retAddr ∧
          rb'.readReg64 .rax = 1#64 ∧
          rb'.readReg64 .rsp = rsp + 8#64 ∧
          rb'.readReg64 .rbx = rbCut.readReg64 .rbx ∧
          rb'.readReg64 .rbp = rbCut.readReg64 .rbp ∧
          rb'.readReg64 .r12 = rbCut.readReg64 .r12 ∧
          rb'.readReg64 .r13 = rbCut.readReg64 .r13 ∧
          rb'.readReg64 .r14 = rbCut.readReg64 .r14 ∧
          rb'.readReg64 .r15 = rbCut.readReg64 .r15 ∧
          rb'.rflags.df = rbCut.rflags.df ∧
          rb'.mxcsr = rbCut.mxcsr⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full (xorBytes s.ctBs.val s.ksBs.val) ∗
          X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
          X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val) ∗
        X86.ctTraceOwn (x86AeadPhase2Trace rsp loc p.toNat true)) := by
  have hae : x86TextBase + BitVec.ofNat 64 0xae = 0x20120e#64 := rfl
  have hb0 : x86TextBase + BitVec.ofNat 64 0xb0 = 0x201210#64 := rfl
  have hb3 : x86TextBase + BitVec.ofNat 64 0xb3 = 0x201213#64 := rfl
  have hb5 : x86TextBase + BitVec.ofNat 64 0xb5 = 0x201215#64 := rfl
  have hd5 : x86TextBase + BitVec.ofNat 64 0xd5 = 0x201235#64 := rfl
  have hda : x86TextBase + BitVec.ofNat 64 0xda = 0x20123a#64 := rfl
  rw [← hae]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_xor32_self_ctx (off := 0xae) (len := 2) (rb := rbCut) (ct := [])
      (F := X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
          X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
          X86.ptsTo loc.expPtr .full s.expTag.val))
      (by decide) (by decide) (by decide) dec_x86_aead_ae fun rb1 hreg1 hdf1 hmx1 => ?_)
  refine step_test64_self_ctx (off := 0xb0) (len := 3) (by decide) (by decide) (by decide) dec_x86_aead_b0
    fun rb2 hreg2 hzf2 hdf2 hmx2 => ?_
  have hreg2' : ∀ r, r ≠ .rax → rb2.readReg64 r = rbCut.readReg64 r := fun r hra => by
    rw [hreg2 r, hreg1 r, reg64_write_ne _ _ hra]
  have hrax2 : rb2.readReg64 .rax = BitVec.ofNat 64 0 := by
    rw [hreg2 .rax, hreg1 .rax, reg64_write_eq]
  have hzf2' : rb2.rflags.zf = (BitVec.ofNat 64 p.toNat == 0#64) := by
    rw [hzf2, hreg1 .rcx, reg64_write_ne _ _ (by decide), hrcxC]
  by_cases hp0 : p.toNat = 0
  · have hzfT : rb2.rflags.zf = true := by rw [hzf2', hp0]; rfl
    have hevT : evalCond .e rb2.rflags = true := by simp [X86.evalCond, hzfT]
    have hoNil : s.out0.val = [] := List.eq_nil_of_length_eq_zero (s.out0.property.trans hp0)
    have hcNil : s.ctBs.val = [] := List.eq_nil_of_length_eq_zero (s.ctBs.property.trans hp0)
    have hkNil : s.ksBs.val = [] := List.eq_nil_of_length_eq_zero (s.ksBs.property.trans hp0)
    refine step_jcc_ctx (off := 0xb3) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0xd5)
      (by decide) (by decide) (by decide) dec_x86_aead_b3
      (by simp [hevT]; rw [BitVec.add_assoc]; rfl) ?_
    refine step_mov32_imm_ctx (off := 0xd5) (len := 5) (by decide) (by decide) (by decide) dec_x86_aead_d5 ?_
    let ctRet : List X86.Effect :=
      ((([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0xae)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xb0)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xb3), .branch (evalCond .e rb2.rflags)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xd5)]
    have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
      (code := x86TextBytes) (off := 0xda) (rsp := rsp) (retAddr := retAddr)
      (rb := rb2.writeReg64 .rax ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)) (ct := ctRet)
      (F := X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
        X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
        X86.ptsTo loc.expPtr .full s.expTag.val)
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_aead_da
      (by rw [reg64_write_ne _ _ (by decide)]; exact (hreg2' .rsp (by decide)).trans hrspC)
    refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
    refine X86.pure_sepConj_elim_left fun hpc' => ?_
    refine X86.Entails.trans ?_
      (X86.sepExists_intro _ ((rb2.writeReg64 .rax ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rsp (rsp + 8#64)))
    refine X86.pure_sepConj_intro_left ?_ ?_
    · refine ⟨hpc',
        by rw [reg64_write_ne _ _ (by decide), reg64_write_eq]; rfl,
        by rw [reg64_write_eq],
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg2' .rbx (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg2' .rbp (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg2' .r12 (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg2' .r13 (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg2' .r14 (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg2' .r15 (by decide),
        hdf2.trans hdf1, hmx2.trans hmx1⟩
    · dsimp only [ctRet]
      rw [hoNil, hcNil, hkNil, hp0, hevT, hae, hb0, hb3, hd5, hda]
      simp only [xorBytes, x86AeadPhase2Trace, ↓reduceIte, List.nil_append, List.cons_append]
      refine X86.Entails.trans (by sep_perm :
        X86.Entails
          (X86.codeAt x86TextBase x86TextBytes ∗
            X86.regsOwn ((rb2.writeReg64 .rax ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rsp (rsp + 8#64)) ∗
            X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
            X86.ctTraceOwn [.pc 0x20120e#64, .pc 0x201210#64, .pc 0x201213#64, .branch true,
              .pc 0x201235#64, .pc 0x20123a#64, .memRead rsp 8] ∗
            (X86.ptsTo loc.outPtr .full [] ∗ X86.ptsTo loc.ctPtr .full [] ∗
              X86.ptsTo loc.ksPtr .full [] ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
              X86.ptsTo loc.expPtr .full s.expTag.val))
          ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
            (X86.regsOwn ((rb2.writeReg64 .rax ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rsp (rsp + 8#64)) ∗
              X86.retSlot rsp retAddr ∗
              (X86.ptsTo loc.outPtr .full [] ∗ X86.ptsTo loc.ctPtr .full [] ∗
                X86.ptsTo loc.ksPtr .full [] ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
                X86.ptsTo loc.expPtr .full s.expTag.val) ∗
              X86.ctTraceOwn [.pc 0x20120e#64, .pc 0x201210#64, .pc 0x201213#64, .branch true,
                .pc 0x201235#64, .pc 0x20123a#64, .memRead rsp 8])))
        (X86.sepConj_elim_right _ _)
  · have hpPos : 0 < p.toNat := Nat.pos_of_ne_zero hp0
    have hne0 : BitVec.ofNat 64 p.toNat ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)] at this; exact hp0 this
    have hzfF : rb2.rflags.zf = false := by rw [hzf2']; exact beq_false_of_ne hne0
    have hevF : evalCond .e rb2.rflags = false := by simp [X86.evalCond, hzfF]
    refine step_jcc_ctx (off := 0xb3) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0xb5)
      (by decide) (by decide) (by decide) dec_x86_aead_b3
      (by simp [hevF]; rw [BitVec.add_assoc]; rfl) ?_
    refine step_nop_ct_ctx (off := 0xb5) (len := 11) x86TextBytes_len_le
      (by rw [x86TextBytes_len]; decide) (by decide) (by decide) dec_x86_aead_b5 ?_
    let ctPre : List X86.Effect :=
      ((([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0xae)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xb0)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xb3), .branch (evalCond .e rb2.rflags)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xb5)]
    have hloop := x86_aead_accept_loop_reachesEff loc.outPtr loc.ctPtr loc.ksPtr 0 p.toNat
      (by have := p.isLt; omega) s.out0.val s.ctBs.val s.ksBs.val
      (by simpa using s.out0.property) (by simpa using s.ctBs.property) (by simpa using s.ksBs.property)
      hpPos rb2 ctPre
      (X86.retSlot rsp retAddr ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val)
      ((hreg2' .r10 (by decide)).trans hr10C)
      ((hreg2' .rdi (by decide)).trans hrdiC)
      ((hreg2' .r11 (by decide)).trans hr11C)
      ((hreg2' .rcx (by decide)).trans hrcxC)
      hrax2
    simp only [BitVec.add_zero, Nat.sub_zero] at hloop
    refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre (by sep_perm) hloop) fun pc1 => ?_
    refine X86.ReachesEff.exists_left fun rb3 => ?_
    refine X86.ReachesEff.pure_left fun ⟨hpc1, hreg3, hdf3, hmx3⟩ => ?_
    subst hpc1
    refine X86.ReachesEff.mono_pre (by sep_perm)
      (step_mov32_imm_ctx (off := 0xd5) (len := 5) (rb := rb3)
        (ct := ctPre ++ x86AeadAcceptLoopTrace loc.outPtr loc.ctPtr loc.ksPtr 0 p.toNat)
        (F := X86.retSlot rsp retAddr ∗ X86.ptsTo loc.outPtr .full (xorBytes s.ctBs.val s.ksBs.val) ∗
          X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
          X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val)
        (by decide) (by decide) (by decide) dec_x86_aead_d5 ?_)
    have hreg3' : ∀ r, r ≠ .rax → r ≠ .rdx → rb3.readReg64 r = rbCut.readReg64 r :=
      fun r hra hrd => (hreg3 r hra hrd).trans (hreg2' r hra)
    have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
      (code := x86TextBytes) (off := 0xda) (rsp := rsp) (retAddr := retAddr)
      (rb := rb3.writeReg64 .rax ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64))
      (ct := (ctPre ++ x86AeadAcceptLoopTrace loc.outPtr loc.ctPtr loc.ksPtr 0 p.toNat) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xd5)])
      (F := X86.ptsTo loc.outPtr .full (xorBytes s.ctBs.val s.ksBs.val) ∗
        X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
        X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val)
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_aead_da
      (by rw [reg64_write_ne _ _ (by decide)]; exact (hreg3' .rsp (by decide) (by decide)).trans hrspC)
    refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
    refine X86.pure_sepConj_elim_left fun hpc' => ?_
    refine X86.Entails.trans ?_
      (X86.sepExists_intro _ ((rb3.writeReg64 .rax ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rsp (rsp + 8#64)))
    refine X86.pure_sepConj_intro_left ?_ ?_
    · refine ⟨hpc',
        by rw [reg64_write_ne _ _ (by decide), reg64_write_eq]; rfl,
        by rw [reg64_write_eq],
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg3' .rbx (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg3' .rbp (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg3' .r12 (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg3' .r13 (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg3' .r14 (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide), reg64_write_ne _ _ (by decide)]; exact hreg3' .r15 (by decide) (by decide),
        hdf3.trans (hdf2.trans hdf1), hmx3.trans (hmx2.trans hmx1)⟩
    · have htr : ((ctPre ++ x86AeadAcceptLoopTrace loc.outPtr loc.ctPtr loc.ksPtr 0 p.toNat) ++
          [.pc (x86TextBase + BitVec.ofNat 64 0xd5)]) ++
          [.pc (x86TextBase + BitVec.ofNat 64 0xda), .memRead rsp 8] =
          x86AeadPhase2Trace rsp loc p.toNat true := by
        dsimp only [ctPre]
        rw [hevF, hae, hb0, hb3, hb5, hd5, hda]
        simp only [x86AeadPhase2Trace, hp0, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      rw [htr]
      refine X86.Entails.trans (by sep_perm :
        X86.Entails
          (X86.codeAt x86TextBase x86TextBytes ∗
            X86.regsOwn ((rb3.writeReg64 .rax ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rsp (rsp + 8#64)) ∗
            X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
            X86.ctTraceOwn (x86AeadPhase2Trace rsp loc p.toNat true) ∗
            (X86.ptsTo loc.outPtr .full (xorBytes s.ctBs.val s.ksBs.val) ∗
              X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
              X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val))
          ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
            (X86.regsOwn ((rb3.writeReg64 .rax ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rsp (rsp + 8#64)) ∗
              X86.retSlot rsp retAddr ∗
              (X86.ptsTo loc.outPtr .full (xorBytes s.ctBs.val s.ksBs.val) ∗
                X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
                X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val) ∗
              X86.ctTraceOwn (x86AeadPhase2Trace rsp loc p.toNat true))))
        (X86.sepConj_elim_right _ _)

/-! ### 9d. `aead_open` Phase 2 Reject (`0x201240..0x20124e`, `rep stosb` zeroize + `eax := 0`) -/

private theorem aead_open_x86_phase2_reject_reachesEff (rsp retAddr : BitVec 64)
    (loc : X86AeadLayout) (p : BitVec 32) (s : X86AeadSec p) (rbCut : X86Regs)
    (hrspC : rbCut.readReg64 .rsp = rsp) (hr10C : rbCut.readReg64 .r10 = loc.outPtr)
    (hrcxC : rbCut.readReg64 .rcx = BitVec.ofNat 64 p.toNat) (hdfC : rbCut.rflags.df = false) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) 0x201240#64
      (X86.codeAt x86TextBase x86TextBytes ∗ X86.regsOwn rbCut ∗
        X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
          X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
          X86.ptsTo loc.expPtr .full s.expTag.val) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (fun pc' => ∃ₛ rb',
        ⌜pc' = retAddr ∧
          rb'.readReg64 .rax = 0#64 ∧
          rb'.readReg64 .rsp = rsp + 8#64 ∧
          rb'.readReg64 .rbx = rbCut.readReg64 .rbx ∧
          rb'.readReg64 .rbp = rbCut.readReg64 .rbp ∧
          rb'.readReg64 .r12 = rbCut.readReg64 .r12 ∧
          rb'.readReg64 .r13 = rbCut.readReg64 .r13 ∧
          rb'.readReg64 .r14 = rbCut.readReg64 .r14 ∧
          rb'.readReg64 .r15 = rbCut.readReg64 .r15 ∧
          rb'.rflags.df = rbCut.rflags.df ∧
          rb'.mxcsr = rbCut.mxcsr⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full (List.replicate p.toNat 0#8) ∗
          X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
          X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val) ∗
        X86.ctTraceOwn (x86AeadPhase2Trace rsp loc p.toNat false)) := by
  have he0 : x86TextBase + BitVec.ofNat 64 0xe0 = 0x201240#64 := rfl
  have he3 : x86TextBase + BitVec.ofNat 64 0xe3 = 0x201243#64 := rfl
  have he5 : x86TextBase + BitVec.ofNat 64 0xe5 = 0x201245#64 := rfl
  have he7 : x86TextBase + BitVec.ofNat 64 0xe7 = 0x201247#64 := rfl
  have hea : x86TextBase + BitVec.ofNat 64 0xea = 0x20124a#64 := rfl
  have hec : x86TextBase + BitVec.ofNat 64 0xec = 0x20124c#64 := rfl
  have hee : x86TextBase + BitVec.ofNat 64 0xee = 0x20124e#64 := rfl
  rw [← he0]
  refine X86.ReachesEff.mono_pre (by sep_perm)
    (step_test64_self_ctx (off := 0xe0) (len := 3) (rb := rbCut) (ct := [])
      (F := X86.retSlot rsp retAddr ∗
        (X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
          X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
          X86.ptsTo loc.expPtr .full s.expTag.val))
      (by decide) (by decide) (by decide) dec_x86_aead_e0 fun rb1 hreg1 hzf1 hdf1 hmx1 => ?_)
  have hzf1' : rb1.rflags.zf = (BitVec.ofNat 64 p.toNat == 0#64) := by rw [hzf1, hrcxC]
  by_cases hp0 : p.toNat = 0
  · have hzfT : rb1.rflags.zf = true := by rw [hzf1', hp0]; rfl
    have hevT : evalCond .e rb1.rflags = true := by simp [X86.evalCond, hzfT]
    have hoNil : s.out0.val = [] := List.eq_nil_of_length_eq_zero (s.out0.property.trans hp0)
    refine step_jcc_ctx (off := 0xe3) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0xec)
      (by decide) (by decide) (by decide) dec_x86_aead_e3
      (by simp [hevT]; rw [BitVec.add_assoc]; rfl) ?_
    refine step_xor32_self_ctx (off := 0xec) (len := 2) (by decide) (by decide) (by decide) dec_x86_aead_ec
      fun rb2 hreg2 hdf2 hmx2 => ?_
    have hreg2' : ∀ r, r ≠ .rax → rb2.readReg64 r = rbCut.readReg64 r := fun r hra => by
      rw [hreg2 r, reg64_write_ne _ _ hra, hreg1 r]
    let ctRet : List X86.Effect :=
      (([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0xe0)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xe3), .branch (evalCond .e rb1.rflags)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xec)]
    have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
      (code := x86TextBytes) (off := 0xee) (rsp := rsp) (retAddr := retAddr) (rb := rb2) (ct := ctRet)
      (F := X86.ptsTo loc.outPtr .full s.out0.val ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
        X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
        X86.ptsTo loc.expPtr .full s.expTag.val)
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_aead_ee
      ((hreg2' .rsp (by decide)).trans hrspC)
    refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
    refine X86.pure_sepConj_elim_left fun hpc' => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb2.writeReg64 .rsp (rsp + 8#64)))
    refine X86.pure_sepConj_intro_left ?_ ?_
    · refine ⟨hpc',
        by rw [reg64_write_ne _ _ (by decide), hreg2 .rax, reg64_write_eq],
        by rw [reg64_write_eq],
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .rbx (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .rbp (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .r12 (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .r13 (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .r14 (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg2' .r15 (by decide),
        hdf2.trans hdf1, hmx2.trans hmx1⟩
    · dsimp only [ctRet]
      have hrep0 : List.replicate p.toNat 0#8 = [] := by rw [hp0]; rfl
      have htr0 : x86AeadPhase2Trace rsp loc p.toNat false =
          [.pc 0x201240#64, .pc 0x201243#64, .branch true,
           .pc 0x20124c#64, .pc 0x20124e#64, .memRead rsp 8] := by
        simp [x86AeadPhase2Trace, hp0]
      rw [hoNil, hrep0, htr0, hevT, he0, he3, hec, hee]
      simp only [List.nil_append, List.cons_append]
      refine X86.Entails.trans (by sep_perm :
        X86.Entails
          (X86.codeAt x86TextBase x86TextBytes ∗
            X86.regsOwn (rb2.writeReg64 .rsp (rsp + 8#64)) ∗
            X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
            X86.ctTraceOwn [.pc 0x201240#64, .pc 0x201243#64, .branch true,
              .pc 0x20124c#64, .pc 0x20124e#64, .memRead rsp 8] ∗
            (X86.ptsTo loc.outPtr .full [] ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
              X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
              X86.ptsTo loc.expPtr .full s.expTag.val))
          ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
            (X86.regsOwn (rb2.writeReg64 .rsp (rsp + 8#64)) ∗
              X86.retSlot rsp retAddr ∗
              (X86.ptsTo loc.outPtr .full [] ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
                X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
                X86.ptsTo loc.expPtr .full s.expTag.val) ∗
              X86.ctTraceOwn [.pc 0x201240#64, .pc 0x201243#64, .branch true,
                .pc 0x20124c#64, .pc 0x20124e#64, .memRead rsp 8])))
        (X86.sepConj_elim_right _ _)
  · have hpPos : 0 < p.toNat := Nat.pos_of_ne_zero hp0
    have hne0 : BitVec.ofNat 64 p.toNat ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)] at this; exact hp0 this
    have hzfF : rb1.rflags.zf = false := by rw [hzf1']; exact beq_false_of_ne hne0
    have hevF : evalCond .e rb1.rflags = false := by simp [X86.evalCond, hzfF]
    refine step_jcc_ctx (off := 0xe3) (len := 2) (nextPc := x86TextBase + BitVec.ofNat 64 0xe5)
      (by decide) (by decide) (by decide) dec_x86_aead_e3
      (by simp [hevF]; rw [BitVec.add_assoc]; rfl) ?_
    refine step_xor32_self_ctx (off := 0xe5) (len := 2) (by decide) (by decide) (by decide) dec_x86_aead_e5
      fun rb2 hreg2 hdf2 hmx2 => ?_
    refine step_mov64_reg_ctx (off := 0xe7) (len := 3) (by decide) (by decide) (by decide) dec_x86_aead_e7 ?_
    let rb3 := rb2.writeReg64 .rdi (rb2.readReg64 .r10)
    have hrb3_al : rb3.readReg8 .al = 0#8 := by
      have hrax3 : rb3.readReg64 .rax = 0#64 := by
        dsimp only [rb3]; rw [reg64_write_ne _ _ (by decide), hreg2 .rax, reg64_write_eq]
      have h1 : rb3.regs.get .rax = 0#64 := hrax3
      simp [X86Regs.readReg8, Reg8.toReg64, Reg8.isHigh, h1]
    have hrb3_rdi : rb3.readReg64 .rdi = loc.outPtr := by
      dsimp only [rb3]; rw [reg64_write_eq, hreg2 .r10, reg64_write_ne _ _ (by decide), hreg1 .r10, hr10C]
    have hrb3_rcx : rb3.readReg64 .rcx = BitVec.ofNat 64 s.out0.val.length := by
      dsimp only [rb3]
      rw [reg64_write_ne _ _ (by decide), hreg2 .rcx, reg64_write_ne _ _ (by decide), hreg1 .rcx,
        hrcxC, s.out0.property]
    let ctPreStos : List X86.Effect :=
      ((([] ++ [.pc (x86TextBase + BitVec.ofNat 64 0xe0)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xe3), .branch (evalCond .e rb1.rflags)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xe5)]) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xe7)]
    have hstos := step_rep_stosb_zero_loop_ct_ctx (onExit := fun _ _ => False)
      (base := x86TextBase) (code := x86TextBytes) (off := 0xea)
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_aead_ea
      loc.outPtr s.out0.val (by rw [s.out0.property]; exact hpPos)
      (by rw [s.out0.property]; have := p.isLt; omega)
      rb3 ctPreStos
      (X86.retSlot rsp retAddr ∗ X86.ptsTo loc.ctPtr .full s.ctBs.val ∗
        X86.ptsTo loc.ksPtr .full s.ksBs.val ∗ X86.ptsTo loc.tagPtr .full s.tag.val ∗
        X86.ptsTo loc.expPtr .full s.expTag.val)
      hrb3_al hrb3_rdi hrb3_rcx (by dsimp only [rb3, X86Regs.writeReg64]; rw [hdf2, hdf1, hdfC])
    refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre (by sep_perm) hstos) fun pc1 => ?_
    refine X86.ReachesEff.pure_left fun hpc1 => ?_
    subst hpc1
    let rb4 := (rb3.writeReg64 .rdi (loc.outPtr + BitVec.ofNat 64 s.out0.val.length)).writeReg64 .rcx 0#64
    refine X86.ReachesEff.mono_pre (by sep_perm)
      (step_xor32_self_ctx (off := 0xec) (len := 2) (rb := rb4)
        (ct := ctPreStos ++ repStosbZeroTrace (x86TextBase + BitVec.ofNat 64 0xea) loc.outPtr s.out0.val.length)
        (F := X86.retSlot rsp retAddr ∗ X86.ptsTo loc.outPtr .full (List.replicate s.out0.val.length 0#8) ∗
          X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
          X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val)
        (by decide) (by decide) (by decide) dec_x86_aead_ec fun rb5 hreg5 hdf5 hmx5 => ?_)
    have hreg5_keep : ∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rcx → rb5.readReg64 r = rbCut.readReg64 r :=
      fun r hra hdi hrc => by
        rw [hreg5 r, reg64_write_ne _ _ hra]
        dsimp only [rb4, rb3]
        rw [reg64_write_ne _ _ hrc, reg64_write_ne _ _ hdi, reg64_write_ne _ _ hdi,
          hreg2 r, reg64_write_ne _ _ hra, hreg1 r]
    have hret := step_ret_ct_ctx (onExit := fun _ _ => False) (base := x86TextBase)
      (code := x86TextBytes) (off := 0xee) (rsp := rsp) (retAddr := retAddr) (rb := rb5)
      (ct := (ctPreStos ++ repStosbZeroTrace (x86TextBase + BitVec.ofNat 64 0xea) loc.outPtr s.out0.val.length) ++
        [.pc (x86TextBase + BitVec.ofNat 64 0xec)])
      (F := X86.ptsTo loc.outPtr .full (List.replicate s.out0.val.length 0#8) ∗
        X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
        X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val)
      x86TextBytes_len_le (by rw [x86TextBytes_len]; decide) slice_x86_aead_ee
      ((hreg5_keep .rsp (by decide) (by decide) (by decide)).trans hrspC)
    refine X86.ReachesEff.conseq (by sep_perm) hret fun pc' => ?_
    refine X86.pure_sepConj_elim_left fun hpc' => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb5.writeReg64 .rsp (rsp + 8#64)))
    refine X86.pure_sepConj_intro_left ?_ ?_
    · refine ⟨hpc',
        by rw [reg64_write_ne _ _ (by decide), hreg5 .rax, reg64_write_eq],
        by rw [reg64_write_eq],
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg5_keep .rbx (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg5_keep .rbp (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg5_keep .r12 (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg5_keep .r13 (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg5_keep .r14 (by decide) (by decide) (by decide),
        by rw [reg64_write_ne _ _ (by decide)]; exact hreg5_keep .r15 (by decide) (by decide) (by decide),
        hdf5.trans (hdf2.trans hdf1), hmx5.trans (hmx2.trans hmx1)⟩
    · have htr : ((ctPreStos ++ repStosbZeroTrace (x86TextBase + BitVec.ofNat 64 0xea) loc.outPtr s.out0.val.length) ++
          [.pc (x86TextBase + BitVec.ofNat 64 0xec)]) ++
          [.pc (x86TextBase + BitVec.ofNat 64 0xee), .memRead rsp 8] =
          x86AeadPhase2Trace rsp loc p.toNat false := by
        dsimp only [ctPreStos]
        rw [hevF, he0, he3, he5, he7, hea, hec, hee, s.out0.property]
        simp only [x86AeadPhase2Trace, hp0, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [htr, s.out0.property]
      refine X86.Entails.trans (by sep_perm :
        X86.Entails
          (X86.codeAt x86TextBase x86TextBytes ∗
            X86.regsOwn (rb5.writeReg64 .rsp (rsp + 8#64)) ∗
            X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
            X86.ctTraceOwn (x86AeadPhase2Trace rsp loc p.toNat false) ∗
            (X86.ptsTo loc.outPtr .full (List.replicate p.toNat 0#8) ∗
              X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
              X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val))
          ((X86.codeAt x86TextBase x86TextBytes ∗ X86.ctUnboundedCtx) ∗
            (X86.regsOwn (rb5.writeReg64 .rsp (rsp + 8#64)) ∗
              X86.retSlot rsp retAddr ∗
              (X86.ptsTo loc.outPtr .full (List.replicate p.toNat 0#8) ∗
                X86.ptsTo loc.ctPtr .full s.ctBs.val ∗ X86.ptsTo loc.ksPtr .full s.ksBs.val ∗
                X86.ptsTo loc.tagPtr .full s.tag.val ∗ X86.ptsTo loc.expPtr .full s.expTag.val) ∗
              X86.ctTraceOwn (x86AeadPhase2Trace rsp loc p.toNat false))))
        (X86.sepConj_elim_right _ _)

end AeadReach

/-! ### 9e. End-to-End `aead_open` `ComputesCTDeclass` Theorem -/

private theorem x86_aead_fetch_cut {m : X86.Memory}
    (hcode : SpecsX86.CodeBytesLoaded x86TextBase x86TextBytes m) :
    Program.noSyscalls.fetchMem m 0x20120c#64 = some (.jccRel .ne 0x32#64, 2) := by
  have hgetGen : ∀ (bs : List (BitVec 8)) (off n i : Nat)
      (hi : i < ((bs.drop off).take n).length) (hbi : off + i < bs.length),
      ((bs.drop off).take n)[i]'hi = bs[off + i]'hbi := by
    intro bs off n i hi hbi
    simp only [List.getElem_take, List.getElem_drop]
  have hlen : ((x86TextBytes.drop 0xac).take 2).length = 2 := by
    simp only [List.length_take, List.length_drop, x86TextBytes_len]; decide
  have hfetch : X86.fetchInst m 0x20120c#64 = some (.jccRel .ne 0x32#64, 2) := by
    have h := X86.fetchInst_of_rx_bytes (mem := m) (rip := 0x20120c#64)
      (bs := (x86TextBytes.drop 0xac).take 2) (inst := .jccRel .ne 0x32#64)
      (by rw [hlen]; decide) (by rw [hlen]; decide) (by rw [hlen]; exact dec_x86_aead_ac)
      (fun i hi => by
        have hi2 : i < 2 := by rwa [hlen] at hi
        have hiText : 0xac + i < x86TextBytes.length := by rw [x86TextBytes_len]; dsimp [x86TextLen]; omega
        have haddr : (0x20120c#64 : BitVec 64) + BitVec.ofNat 64 i =
            x86TextBase + BitVec.ofNat 64 (0xac + i) := by
          have h1 : (0x20120c#64 : BitVec 64) = x86TextBase + BitVec.ofNat 64 0xac := rfl
          rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [haddr, hgetGen x86TextBytes 0xac 2 i hi hiText]
        exact hcode (0xac + i) hiText)
    rwa [hlen] at h
  have hext : Program.noSyscalls.externAt? 0x20120c#64 = none := rfl
  change (match Program.noSyscalls.externAt? 0x20120c#64 with
    | some _ => none
    | none => X86.fetchInst m 0x20120c#64) = some (.jccRel .ne 0x32#64, 2)
  rw [hext]
  exact hfetch

/-- Helper peeling 5 `ptsTo` buffers from a `GroundHoldsAt` into a single exact sub-heap. -/
private theorem groundHoldsAt_peel_5_ptsToBytes {st : X86.State} {h : AtomSep.GroundHeap}
    {a1 a2 a3 a4 a5 : BitVec 64} {b1 b2 b3 b4 b5 : List (BitVec 8)}
    (hl1 : b1.length ≤ 2 ^ 64) (hl2 : b2.length ≤ 2 ^ 64) (hl3 : b3.length ≤ 2 ^ 64)
    (hl4 : b4.length ≤ 2 ^ 64) (hl5 : b5.length ≤ 2 ^ 64)
    (hAt : X86.GroundHoldsAt st h
      (X86.sepConj (X86.ptsTo a1 .full b1)
        (X86.sepConj (X86.ptsTo a2 .full b2)
          (X86.sepConj (X86.ptsTo a3 .full b3)
            (X86.sepConj (X86.ptsTo a4 .full b4) (X86.ptsTo a5 .full b5)))))) :
    ∃ h_use : AtomSep.GroundHeap,
      h_use.Sub h ∧
      X86.GroundHoldsExact h_use
        (X86.sepConj (X86.ptsTo a1 .full b1)
          (X86.sepConj (X86.ptsTo a2 .full b2)
            (X86.sepConj (X86.ptsTo a3 .full b3)
              (X86.sepConj (X86.ptsTo a4 .full b4) (X86.ptsTo a5 .full b5))))) ∧
      ((a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗ (a3 ↦ₛ b3) ∗ (a4 ↦ₛ b4) ∗ (a5 ↦ₛ b5)).holds (ofGroundHeap h_use) := by
  obtain ⟨h1, r1, hd1, hs1, hh1, hAt1⟩ := groundHoldsAt_peel_ptsToBytes hl1 hAt
  obtain ⟨h2, r2, hd2, hs2, hh2, hAt2⟩ := groundHoldsAt_peel_ptsToBytes hl2 hAt1
  obtain ⟨h3, r3, hd3, hs3, hh3, hAt3⟩ := groundHoldsAt_peel_ptsToBytes hl3 hAt2
  obtain ⟨h4, r4, hd4, hs4, hh4, hAt4⟩ := groundHoldsAt_peel_ptsToBytes hl4 hAt3
  obtain ⟨h5, hs5, hh5⟩ := groundHoldsAt_to_pointsToBytes hl5 hAt4
  have hd45 : h4.Disjoint h5 :=
    AtomSep.GroundHeap.disjoint_symm
      (AtomSep.GroundHeap.sub_disjoint_left hs5 (AtomSep.GroundHeap.disjoint_symm hd4))
  have hs45 : (h4.union h5).Sub r3 :=
    AtomSep.GroundHeap.sub_trans (AtomSep.GroundHeap.sub_union (AtomSep.GroundHeap.sub_refl h4) hs5 hd4) hs4
  have hd345 : h3.Disjoint (h4.union h5) :=
    AtomSep.GroundHeap.disjoint_symm
      (AtomSep.GroundHeap.sub_disjoint_left hs45 (AtomSep.GroundHeap.disjoint_symm hd3))
  have hs345 : (h3.union (h4.union h5)).Sub r2 :=
    AtomSep.GroundHeap.sub_trans (AtomSep.GroundHeap.sub_union (AtomSep.GroundHeap.sub_refl h3) hs45 hd3) hs3
  have hd2345 : h2.Disjoint (h3.union (h4.union h5)) :=
    AtomSep.GroundHeap.disjoint_symm
      (AtomSep.GroundHeap.sub_disjoint_left hs345 (AtomSep.GroundHeap.disjoint_symm hd2))
  have hs2345 : (h2.union (h3.union (h4.union h5))).Sub r1 :=
    AtomSep.GroundHeap.sub_trans (AtomSep.GroundHeap.sub_union (AtomSep.GroundHeap.sub_refl h2) hs345 hd2) hs2
  have hd12345 : h1.Disjoint (h2.union (h3.union (h4.union h5))) :=
    AtomSep.GroundHeap.disjoint_symm
      (AtomSep.GroundHeap.sub_disjoint_left hs2345 (AtomSep.GroundHeap.disjoint_symm hd1))
  have hsAll : (h1.union (h2.union (h3.union (h4.union h5)))).Sub h :=
    AtomSep.GroundHeap.sub_trans (AtomSep.GroundHeap.sub_union (AtomSep.GroundHeap.sub_refl h1) hs2345 hd1) hs1
  have hholds : ((a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗ (a3 ↦ₛ b3) ∗ (a4 ↦ₛ b4) ∗ (a5 ↦ₛ b5)).holds
      (ofGroundHeap (h1.union (h2.union (h3.union (h4.union h5))))) := by
    rw [ofGroundHeap_union, ofGroundHeap_union, ofGroundHeap_union, ofGroundHeap_union]
    exact ⟨ofGroundHeap h1, _, by rw [← ofGroundHeap_union, ← ofGroundHeap_union, ← ofGroundHeap_union]; exact ofGroundHeap_disjoint hd12345, rfl, hh1,
      ⟨ofGroundHeap h2, _, by rw [← ofGroundHeap_union, ← ofGroundHeap_union]; exact ofGroundHeap_disjoint hd2345, rfl, hh2,
        ⟨ofGroundHeap h3, _, by rw [← ofGroundHeap_union]; exact ofGroundHeap_disjoint hd345, rfl, hh3,
          ⟨ofGroundHeap h4, ofGroundHeap h5, ofGroundHeap_disjoint hd45, rfl, hh4, hh5⟩⟩⟩⟩
  have hex : X86.GroundHoldsExact (h1.union (h2.union (h3.union (h4.union h5))))
      (X86.sepConj (X86.ptsTo a1 .full b1)
        (X86.sepConj (X86.ptsTo a2 .full b2)
          (X86.sepConj (X86.ptsTo a3 .full b3)
            (X86.sepConj (X86.ptsTo a4 .full b4) (X86.ptsTo a5 .full b5))))) := by
    have h0 := groundHoldsExact_sepConj
      (fun _ h' => groundHoldsExact_pointsToBytes hl1 h')
      (fun _ h' => groundHoldsExact_sepConj
        (fun _ h' => groundHoldsExact_pointsToBytes hl2 h')
        (fun _ h' => groundHoldsExact_sepConj
          (fun _ h' => groundHoldsExact_pointsToBytes hl3 h')
          (fun _ h' => groundHoldsExact_sepConj
            (fun _ h' => groundHoldsExact_pointsToBytes hl4 h')
            (fun _ h' => groundHoldsExact_pointsToBytes hl5 h') h') h') h')
      hholds
    rwa [toGroundHeap_ofGroundHeap] at h0
  exact ⟨h1.union (h2.union (h3.union (h4.union h5))), hsAll, hex, hholds⟩

/-- End-to-end `SpecsX86.ElfLib.computesCtDeclass .classicCt .noSyscalls` for real GCC `-O2`
    compiled `aead_open` (`0x2011e0`), declassifying ONLY the single boolean tag-authentication
    verdict `[.bit (decide (s.tag.val = s.expTag.val))]` at the `jne 0x201240` cut (`0x20120c`),
    with stream-XOR decrypt on accept and compiler-emitted `rep stosb` buffer zeroization on
    reject for arbitrary public buffer length `p : BitVec 32`. -/
theorem aead_open_elfLib_computesCtDeclass :
    cryptoAcidX86Lib.computesCtDeclass .classicCt .noSyscalls "aead_open"
      x86AeadOpenSpec
      (fun _p s => [.bit (decide (s.tag.val = s.expTag.val))])
      x86AeadEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidX86_parse_exists
  refine ⟨_, 0x2011e0#64, hparse, cryptoAcidX86_sym_aead,
    cryptoAcidX86_entryInRx (by decide) (by decide), ?_⟩
  let P_bufs (loc : X86AeadLayout) (p : BitVec 32) (s : X86AeadSec p) : X86.SepProp :=
    X86.sepConj (X86.ptsTo loc.outPtr .full s.out0.val)
      (X86.sepConj (X86.ptsTo loc.ctPtr .full s.ctBs.val)
        (X86.sepConj (X86.ptsTo loc.ksPtr .full s.ksBs.val)
          (X86.sepConj (X86.ptsTo loc.tagPtr .full s.tag.val)
            (X86.ptsTo loc.expPtr .full s.expTag.val))))
  let Mid (cenv : SpecsX86.CallEnv) (loc : X86AeadLayout) (p : BitVec 32) (s : X86AeadSec p)
      (s0 st_cut : X86.State) (h_mid : AtomSep.GroundHeap) : Prop :=
    (X86Regs.ofState st_cut).readReg64 .rsp = cenv.rsp ∧
    (X86Regs.ofState st_cut).readReg64 .r10 = loc.outPtr ∧
    (X86Regs.ofState st_cut).readReg64 .rdi = loc.ctPtr ∧
    (X86Regs.ofState st_cut).readReg64 .r11 = loc.ksPtr ∧
    (X86Regs.ofState st_cut).readReg64 .rcx = BitVec.ofNat 64 p.toNat ∧
    (X86Regs.ofState st_cut).readReg64 .rbx = (X86Regs.ofState s0).readReg64 .rbx ∧
    (X86Regs.ofState st_cut).readReg64 .rbp = (X86Regs.ofState s0).readReg64 .rbp ∧
    (X86Regs.ofState st_cut).readReg64 .r12 = (X86Regs.ofState s0).readReg64 .r12 ∧
    (X86Regs.ofState st_cut).readReg64 .r13 = (X86Regs.ofState s0).readReg64 .r13 ∧
    (X86Regs.ofState st_cut).readReg64 .r14 = (X86Regs.ofState s0).readReg64 .r14 ∧
    (X86Regs.ofState st_cut).readReg64 .r15 = (X86Regs.ofState s0).readReg64 .r15 ∧
    (X86Regs.ofState st_cut).rflags.df = (X86Regs.ofState s0).rflags.df ∧
    (X86Regs.ofState st_cut).mxcsr = (X86Regs.ofState s0).mxcsr ∧
    SpecsX86.CodeBytesLoaded x86TextBase x86TextBytes st_cut.mem ∧
    ∃ h_mid_use : AtomSep.GroundHeap, h_mid_use.Sub h_mid ∧ X86.GroundHoldsExact h_mid_use (P_bufs loc p s)
  refine computesCTDeclass_of_single_branch_reachesEff_classicCt
    _ 0x2011e0#64 x86AeadOpenSpec (fun _p s => decide (s.tag.val = s.expTag.val))
    x86AeadEnc 0x20120c#64 true
    (frozenDom := fun a => decide ((a - x86TextBase).toNat < x86TextBytes.length))
    (ctx := X86.codeAt x86TextBase x86TextBytes)
    (x86AeadEnc_total (syms := syms)) (fun _ h => h)
    (fun _ _ hc hm => elfCodeLoaded_memMetaEq hc hm)
    (fun _ hcode => codeBytesLoaded_frozenDom (elfCodeLoaded_to_textLoaded hcode))
    (fun _ hcode => codeBytesLoaded_memPool_to_codeAt x86TextBytes_len_le
      (elfCodeLoaded_to_textLoaded hcode))
    (t1Of := fun _ loc _ => x86AeadPhase1Trace loc)
    (t2Of := fun cenv loc p b => x86AeadPhase2Trace cenv.rsp loc p.toNat b)
    (Mid := Mid)
    (fun _ loc _ => traceAvoidsSites_aead_phase1 loc)
    (fun cenv loc p b => traceAvoidsSites_aead_phase2 cenv.rsp loc p.toNat b)
    ?_ ?_
  · -- Phase 1: `0x2011e0` → `0x20120c` (`jne 0x201240`)
    intro cenv loc p _ s s0 h_pre hentry hpre
    rcases hpre with ⟨_, h_bufs, _, rfl, ⟨rfl, hrdi, hrsi, hrdx, hrcx, hr8, hr9⟩, hbufsH⟩
    rw [specsHeap_union_empty_left]
    have hlp : p.toNat ≤ 2 ^ 64 := by have := p.isLt; omega
    have h16 : 16 ≤ 2 ^ 64 := by decide
    have hrsp0 : (X86Regs.ofState s0).readReg64 .rsp = cenv.rsp := congrArg CallEnv.rsp hentry.2.1
    have hrcx0 : (X86Regs.ofState s0).readReg64 .rcx = BitVec.ofNat 64 p.toNat := by
      have h1 : s0.readReg64 .rcx = p.zeroExtend 64 := hrcx
      simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64, BitVec.zeroExtend] using h1
    have hex_pre : X86.GroundHoldsExact (toGroundHeap h_bufs) (P_bufs loc p s) :=
      groundHoldsExact_sepConj
        (fun _ h' => groundHoldsExact_pointsToBytes (by rw [s.out0.property]; exact hlp) h')
        (fun _ h' => groundHoldsExact_sepConj
          (fun _ h' => groundHoldsExact_pointsToBytes (by rw [s.ctBs.property]; exact hlp) h')
          (fun _ h' => groundHoldsExact_sepConj
            (fun _ h' => groundHoldsExact_pointsToBytes (by rw [s.ksBs.property]; exact hlp) h')
            (fun _ h' => groundHoldsExact_sepConj
              (fun _ h' => groundHoldsExact_pointsToBytes (by rw [s.tag.property]; exact h16) h')
              (fun _ h' => groundHoldsExact_pointsToBytes (by rw [s.expTag.property]; exact h16) h') h') h') h')
        hbufsH
    have hreach1 := aead_open_x86_phase1_reachesEff cenv.rsp cenv.retAddr loc p s
      (X86Regs.ofState s0) hrdi hrsi hrdx hrcx0 hr8 hr9
    refine ⟨P_bufs loc p s,
      (fun _ rb' =>
        rb'.readReg64 .rsp = (X86Regs.ofState s0).readReg64 .rsp ∧
        rb'.readReg64 .r10 = loc.outPtr ∧
        rb'.readReg64 .rdi = loc.ctPtr ∧
        rb'.readReg64 .r11 = loc.ksPtr ∧
        rb'.readReg64 .rcx = BitVec.ofNat 64 p.toNat ∧
        rb'.readReg64 .rbx = (X86Regs.ofState s0).readReg64 .rbx ∧
        rb'.readReg64 .rbp = (X86Regs.ofState s0).readReg64 .rbp ∧
        rb'.readReg64 .r12 = (X86Regs.ofState s0).readReg64 .r12 ∧
        rb'.readReg64 .r13 = (X86Regs.ofState s0).readReg64 .r13 ∧
        rb'.readReg64 .r14 = (X86Regs.ofState s0).readReg64 .r14 ∧
        rb'.readReg64 .r15 = (X86Regs.ofState s0).readReg64 .r15 ∧
        rb'.rflags.zf = decide (s.tag.val = s.expTag.val) ∧
        rb'.rflags.df = (X86Regs.ofState s0).rflags.df ∧
        rb'.mxcsr = (X86Regs.ofState s0).mxcsr),
      fun _ _ => P_bufs loc p s, fun _ _ => inferInstance, hex_pre,
      ?_, fun st_cut h_mid _ hrip1 hPreg1 _ _ hcode1 hAt1 => ?_⟩
    · exact X86.ReachesEff.conseq X86.Entails.rfl hreach1 fun pc' =>
        X86.sepExists_elim fun rb' => X86.Entails.trans (by
          refine X86.pure_sepConj_elim_left fun h =>
            X86.pure_sepConj_intro_left ⟨h.1, h.2⟩ X86.Entails.rfl) (X86.sepExists_intro _ rb')
    · rcases hPreg1 with ⟨hrsp1, hr10_1, hrdi_1, hr11_1, hrcx_1, hrbx1, hrbp1, hr12_1, hr13_1,
        hr14_1, hr15_1, hzf1, hdf1, hmx1⟩
      have htext1 := elfCodeLoaded_to_textLoaded hcode1
      have hfetch := x86_aead_fetch_cut htext1
      have hbr : SpecsX86.condBranchInfo? st_cut (.jccRel .ne 0x32#64) 2 =
          some (evalCond .ne st_cut.rflags, 0x20120e#64, 0x201240#64) := by
        simp [SpecsX86.condBranchInfo?, hrip1]
      have hact : evalCond .ne st_cut.rflags = (decide (s.tag.val = s.expTag.val) != true) := by
        have hzf' : st_cut.rflags.zf = decide (s.tag.val = s.expTag.val) := hzf1
        simp [X86.evalCond, hzf']
      obtain ⟨h_mid_use, hsub_mid, hex_mid, _⟩ := groundHoldsAt_peel_5_ptsToBytes
        (by rw [s.out0.property]; exact hlp) (by rw [s.ctBs.property]; exact hlp)
        (by rw [s.ksBs.property]; exact hlp) (by rw [s.tag.property]; exact h16)
        (by rw [s.expTag.property]; exact h16) hAt1
      exact ⟨⟨.jccRel .ne 0x32#64, 2, evalCond .ne st_cut.rflags, 0x20120e#64, 0x201240#64,
        hfetch, hbr, hact⟩,
        ⟨hrsp1.trans hrsp0, hr10_1, hrdi_1, hr11_1, hrcx_1, hrbx1, hrbp1, hr12_1, hr13_1, hr14_1,
         hr15_1, hdf1, hmx1, htext1, h_mid_use, hsub_mid, hex_mid⟩⟩
  · -- Phase 2: `b = true` (`0x20120e..0x20123a`, decrypt) and `b = false` (`0x201240..0x20124e`, `rep stosb` zeroize)
    intro cenv loc p _ b _ s s0 st_cut h_mid inst insnLen actual nextRip takenTarget
      hentry hMid _ hrip1 _ _ hfetch1 hbr1 _
    obtain ⟨hrspC, hr10C, hrdiC, hr11C, hrcxC, hrbxC, hrbpC, hr12C, hr13C, hr14C, hr15C,
      hdfC, hmxC, htext1, h_mid_use, hsub_mid, hex_mid⟩ := hMid
    have hsysv := hentry.1
    have hrsp0 : (X86Regs.ofState s0).readReg64 .rsp = cenv.rsp := congrArg CallEnv.rsp hentry.2.1
    have hlp : p.toNat ≤ 2 ^ 64 := by have := p.isLt; omega
    have h16 : 16 ≤ 2 ^ 64 := by decide
    have hfetch' := x86_aead_fetch_cut htext1
    rw [hfetch'] at hfetch1
    injection hfetch1 with hpair
    injection hpair with hinst hlen
    subst hinst hlen
    simp only [SpecsX86.condBranchInfo?, hrip1, Option.some.injEq, Prod.mk.injEq] at hbr1
    obtain ⟨_, hnext, htaken⟩ := hbr1
    cases b with
    | true =>
      have hstart : (if (true != true) then takenTarget else nextRip) = 0x20120e#64 := by
        simpa using hnext.symm
      dsimp only
      rw [hstart]
      have hreach2 := aead_open_x86_phase2_accept_reachesEff cenv.rsp cenv.retAddr loc p s
        (X86Regs.ofState st_cut) hrspC hr10C hrdiC hr11C hrcxC
      refine ⟨h_mid_use, P_bufs loc p s, _,
        fun _ _ =>
          X86.sepConj (X86.ptsTo loc.outPtr .full (xorBytes s.ctBs.val s.ksBs.val))
            (X86.sepConj (X86.ptsTo loc.ctPtr .full s.ctBs.val)
              (X86.sepConj (X86.ptsTo loc.ksPtr .full s.ksBs.val)
                (X86.sepConj (X86.ptsTo loc.tagPtr .full s.tag.val)
                  (X86.ptsTo loc.expPtr .full s.expTag.val)))),
        fun _ _ => inferInstance, hsub_mid, hex_mid, hreach2, fun sf h_post _ hPreg2 _ _ hAt2 => ?_⟩
      rcases hPreg2 with ⟨hrip, hrax, hrsp', hrbx, hrbp, hr12, hr13, hr14, hr15, hdf, hmx⟩
      refine ⟨hrip, ⟨by rw [hrsp']; exact congrArg (· + 8#64) hrsp0.symm,
        hrbx.trans hrbxC, hrbp.trans hrbpC, hr12.trans hr12C, hr13.trans hr13C,
        hr14.trans hr14C, hr15.trans hr15C,
        by rw [hdf, hdfC]; exact hsysv.2.2.2.1,
        by rw [hmx, hmxC]; rfl,
        by rw [hmx, hmxC]; exact hsysv.2.2.2.2⟩, fun hbeq => ?_⟩
      have htagEq : s.tag.val = s.expTag.val := of_decide_eq_true hbeq
      have hxorLen : (xorBytes s.ctBs.val s.ksBs.val).length ≤ 2 ^ 64 := by
        rw [xorBytes_length _ _ (s.ctBs.property.trans s.ksBs.property.symm), s.ctBs.property]; exact hlp
      obtain ⟨h_spec, hsub_spec, _, hholds⟩ := groundHoldsAt_peel_5_ptsToBytes hxorLen
        (by rw [s.ctBs.property]; exact hlp) (by rw [s.ksBs.property]; exact hlp)
        (by rw [s.tag.property]; exact h16) (by rw [s.expTag.property]; exact h16) hAt2
      refine ⟨h_spec, hsub_spec, ?_⟩
      have hspec : x86AeadOpenSpec p s = (true, xorBytes s.ctBs.val s.ksBs.val) := by
        simp [x86AeadOpenSpec, htagEq]
      simp only [x86AeadEnc, hspec, ↓reduceIte]
      exact (sep_pure_left_x86 hrax).mpr hholds
    | false =>
      have hstart : (if (false != true) then takenTarget else nextRip) = 0x201240#64 := by
        simpa using htaken.symm
      dsimp only
      rw [hstart]
      have hdfFalse : (X86Regs.ofState st_cut).rflags.df = false := hdfC.trans hsysv.2.2.2.1
      have hreach2 := aead_open_x86_phase2_reject_reachesEff cenv.rsp cenv.retAddr loc p s
        (X86Regs.ofState st_cut) hrspC hr10C hrcxC hdfFalse
      refine ⟨h_mid_use, P_bufs loc p s, _,
        fun _ _ =>
          X86.sepConj (X86.ptsTo loc.outPtr .full (List.replicate p.toNat 0#8))
            (X86.sepConj (X86.ptsTo loc.ctPtr .full s.ctBs.val)
              (X86.sepConj (X86.ptsTo loc.ksPtr .full s.ksBs.val)
                (X86.sepConj (X86.ptsTo loc.tagPtr .full s.tag.val)
                  (X86.ptsTo loc.expPtr .full s.expTag.val)))),
        fun _ _ => inferInstance, hsub_mid, hex_mid, hreach2, fun sf h_post _ hPreg2 _ _ hAt2 => ?_⟩
      rcases hPreg2 with ⟨hrip, hrax, hrsp', hrbx, hrbp, hr12, hr13, hr14, hr15, hdf, hmx⟩
      refine ⟨hrip, ⟨by rw [hrsp']; exact congrArg (· + 8#64) hrsp0.symm,
        hrbx.trans hrbxC, hrbp.trans hrbpC, hr12.trans hr12C, hr13.trans hr13C,
        hr14.trans hr14C, hr15.trans hr15C,
        by rw [hdf, hdfC]; exact hsysv.2.2.2.1,
        by rw [hmx, hmxC]; rfl,
        by rw [hmx, hmxC]; exact hsysv.2.2.2.2⟩, fun hbeq => ?_⟩
      have htagNe : s.tag.val ≠ s.expTag.val := of_decide_eq_false hbeq
      obtain ⟨h_spec, hsub_spec, _, hholds⟩ := groundHoldsAt_peel_5_ptsToBytes
        (by rw [List.length_replicate]; exact hlp)
        (by rw [s.ctBs.property]; exact hlp) (by rw [s.ksBs.property]; exact hlp)
        (by rw [s.tag.property]; exact h16) (by rw [s.expTag.property]; exact h16) hAt2
      refine ⟨h_spec, hsub_spec, ?_⟩
      simp only [x86AeadEnc, x86AeadOpenSpec, htagNe, ↓reduceIte]
      exact (sep_pure_left_x86 hrax).mpr hholds

end ProofLib.X86.Testing.Effects.CryptoAcidTestCt
