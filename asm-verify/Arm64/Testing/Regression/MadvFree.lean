/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

/-!
# `MADV_FREE`, `MADV_WIPEONFORK`, `MADV_KEEPONFORK`, & Invalid-Advice `madvise` Regression Tests

Symbolic theorems and kernel-checked conformance proofs for Linux `7.3`
`execMadvise` (`Arm64/Trusted/Syscalls/Mm/Madvise.lean`, `mm/madvise.c`):
1. Upfront `madvise_behavior_valid` validation (`-EINVAL` before alignment, `len == 0`, or VMA checks,
   over sign-extended 32-bit `W2`),
2. `MADV_FREE` (`8`) lazy-reclaim marking (`isLazyFree = true`, `canRead = false`) and `MADV_DONTNEED`
   (`4`) synchronous zeroing on anonymous VMAs,
3. `MADV_WIPEONFORK` (`18`, `0` on anonymous VMAs, `-EINVAL` on non-anonymous / mixed file-backed VMAs)
   and `MADV_KEEPONFORK` (`19`, `0` on both anonymous and file-backed VMAs), and
4. `ElfImage.loadState` `nonAnonLen` provenance (`isAnon = false` on file-backed `.data` prefix vs
   `isAnon = true` on `.bss` tail, stack, `brk`, and `mmap`).
-/

public section

set_option autoImplicit false

namespace Testing.MadvFree

open Arm64

/-- Upfront `!madvise_behavior_valid` check: any `advice` whose sign-extended 32-bit `W2` value lies
    outside `0..4`, `8..25`, `100..103` returns `-EINVAL` immediately without checking alignment,
    `len`, or mapping permissions. -/
theorem execMadvise_invalid_behavior_einval (s : State)
    (hinv :
      let adv := (s.readReg32 .x2).signExtend 64
      (BitVec.ult adv 5#64 ||
       (!BitVec.ult adv 8#64 && BitVec.ult adv 26#64) ||
       (!BitVec.ult adv 100#64 && BitVec.ult adv 104#64)) = false) :
    execMadvise s = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  change applySyscallResult s (AsmCore.execMadvise arm64Abi (arm64Args s) s.mem s.os) =
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
  apply congrArg (applySyscallResult s)
  unfold AsmCore.execMadvise
  dsimp only [arm64Abi, arm64Args]
  dsimp only [CpuState.readReg32] at hinv
  rw [hinv]
  rfl

/-- `MADV_WIPEONFORK` (`18`) returns `0` on mapped, non-frozen anonymous memory and `-EINVAL` when
    any byte in `[addr, addr + pageAlignUp len)` is non-anonymous (`allAnon = false`), while
    `MADV_KEEPONFORK` (`19`) returns `0` on any mapped, non-frozen range regardless of `isAnon`. -/
theorem execMadvise_wipeonfork_and_keeponfork (s : State)
    (hal : (s.readReg64 .x0).toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < (s.readReg64 .x1).toNat)
    (hfit : (s.readReg64 .x0).toNat + pageAlignUp (s.readReg64 .x1).toNat ≤ 2 ^ 48)
    (hfrz : s.mem.allPerm (fun p => !p.frozen) (s.readReg64 .x0)
      (pageAlignUp (s.readReg64 .x1).toNat) = true)
    (hmap : s.mem.allPerm (·.mapped) (s.readReg64 .x0)
      (pageAlignUp (s.readReg64 .x1).toNat) = true)
    (hNoStack : s.os.touchesUnfaultedStack s.mem (s.readReg64 .x0)
      (pageAlignUp (s.readReg64 .x1).toNat) = false) :
    let size := pageAlignUp (s.readReg64 .x1).toNat
    (s.readReg64 .x2 = MADV_WIPEONFORK →
      s.mem.allAnon (s.readReg64 .x0) size = true →
      execMadvise s = (s.writeReg64 .x0 0#64).advancePC) ∧
    (s.readReg64 .x2 = MADV_WIPEONFORK →
      s.mem.allAnon (s.readReg64 .x0) size = false →
      execMadvise s = (s.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (s.readReg64 .x2 = MADV_KEEPONFORK →
      execMadvise s = (s.writeReg64 .x0 0#64).advancePC) := by
  intro size
  have h1 : (s.readReg64 .x0).toNat < 2 ^ 55 := by omega
  have hunt : untaggedAddr (s.readReg64 .x0) = s.readReg64 .x0 := by
    have hlt56 : (s.readReg64 .x0).toNat < 2 ^ 56 := by omega
    have hbit55 : (s.readReg64 .x0).getLsbD 55 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide)]
      simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow h1]
    unfold untaggedAddr
    simp only [hbit55, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (s.readReg64 .x0).toNat &&& (2 ^ 56 - 1) = (s.readReg64 .x0).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt56]
  have hle_pg : (s.readReg64 .x1).toNat ≤ size := by
    dsimp only [size, pageAlignUp, PAGE_SIZE]; omega
  have hps : PAGE_SIZE = 4096 := rfl
  have hlen_bound : (s.readReg64 .x1).toNat ≤ 2 ^ 64 - PAGE_SIZE := by omega
  have hsum_lt64 : (s.readReg64 .x0).toNat + size < 2 ^ 64 := by omega
  have heinval_f :
      ((s.readReg64 .x0).toNat % PAGE_SIZE != 0 ||
        !decide ((s.readReg64 .x1).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide ((s.readReg64 .x0).toNat + size < 2 ^ 64)) = false := by
    rw [decide_eq_true hlen_bound, decide_eq_true hsum_lt64]
    simp [hal]
  have hlen_beq : ((s.readReg64 .x1).toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hlim48_f : (!decide ((s.readReg64 .x0).toNat + size ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by
    have hva : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = 2 ^ 48 := by decide
    rw [hva, decide_eq_true hfit]; rfl
  refine ⟨fun hw han => ?_, fun hw hna => ?_, fun hk => ?_⟩
  · change applySyscallResult s (AsmCore.execMadvise arm64Abi (arm64Args s) s.mem s.os) =
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os 0#64)
    apply congrArg (applySyscallResult s)
    unfold AsmCore.execMadvise
    have hr32 : ((s.readReg64 .x2).truncate 32).signExtend 64 = MADV_WIPEONFORK := by
      rw [hw]; decide
    dsimp only [arm64Abi, arm64Args, size] at heinval_f hlim48_f han ⊢
    rw [hunt, hr32]
    have hv : (BitVec.ult MADV_WIPEONFORK 5#64 ||
      (!BitVec.ult MADV_WIPEONFORK 8#64 && BitVec.ult MADV_WIPEONFORK 26#64) ||
      (!BitVec.ult MADV_WIPEONFORK 100#64 && BitVec.ult MADV_WIPEONFORK 104#64)) = true := by decide
    have hdn : (MADV_WIPEONFORK == MADV_DONTNEED || MADV_WIPEONFORK == MADV_DONTNEED_LOCKED) = false := by decide
    have hm : (!(MADV_WIPEONFORK == MADV_DONTNEED || MADV_WIPEONFORK == MADV_DONTNEED_LOCKED) &&
      MADV_WIPEONFORK != MADV_FREE &&
      MADV_WIPEONFORK != MADV_WIPEONFORK &&
      !(MADV_WIPEONFORK == MADV_NORMAL || MADV_WIPEONFORK == MADV_RANDOM ||
        MADV_WIPEONFORK == MADV_SEQUENTIAL || MADV_WIPEONFORK == MADV_WILLNEED ||
        MADV_WIPEONFORK == MADV_DONTFORK || MADV_WIPEONFORK == MADV_DOFORK ||
        MADV_WIPEONFORK == MADV_HUGEPAGE || MADV_WIPEONFORK == MADV_NOHUGEPAGE ||
        MADV_WIPEONFORK == MADV_DONTDUMP || MADV_WIPEONFORK == MADV_DODUMP ||
        MADV_WIPEONFORK == MADV_KEEPONFORK || MADV_WIPEONFORK == MADV_COLD ||
        MADV_WIPEONFORK == MADV_PAGEOUT)) = false := by decide
    have hfr : (MADV_WIPEONFORK == MADV_FREE) = false := by decide
    have hwf : (MADV_WIPEONFORK == MADV_WIPEONFORK) = true := by decide
    rw [hv, hm]
    simp only [heinval_f, hlen_beq, hlim48_f, hNoStack, hfrz, hmap, han, hdn, hfr, hwf,
      Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  · change applySyscallResult s (AsmCore.execMadvise arm64Abi (arm64Args s) s.mem s.os) =
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
    apply congrArg (applySyscallResult s)
    unfold AsmCore.execMadvise
    have hr32 : ((s.readReg64 .x2).truncate 32).signExtend 64 = MADV_WIPEONFORK := by
      rw [hw]; decide
    dsimp only [arm64Abi, arm64Args, size] at heinval_f hlim48_f hna ⊢
    rw [hunt, hr32]
    have hv : (BitVec.ult MADV_WIPEONFORK 5#64 ||
      (!BitVec.ult MADV_WIPEONFORK 8#64 && BitVec.ult MADV_WIPEONFORK 26#64) ||
      (!BitVec.ult MADV_WIPEONFORK 100#64 && BitVec.ult MADV_WIPEONFORK 104#64)) = true := by decide
    have hdn : (MADV_WIPEONFORK == MADV_DONTNEED || MADV_WIPEONFORK == MADV_DONTNEED_LOCKED) = false := by decide
    have hm : (!(MADV_WIPEONFORK == MADV_DONTNEED || MADV_WIPEONFORK == MADV_DONTNEED_LOCKED) &&
      MADV_WIPEONFORK != MADV_FREE &&
      MADV_WIPEONFORK != MADV_WIPEONFORK &&
      !(MADV_WIPEONFORK == MADV_NORMAL || MADV_WIPEONFORK == MADV_RANDOM ||
        MADV_WIPEONFORK == MADV_SEQUENTIAL || MADV_WIPEONFORK == MADV_WILLNEED ||
        MADV_WIPEONFORK == MADV_DONTFORK || MADV_WIPEONFORK == MADV_DOFORK ||
        MADV_WIPEONFORK == MADV_HUGEPAGE || MADV_WIPEONFORK == MADV_NOHUGEPAGE ||
        MADV_WIPEONFORK == MADV_DONTDUMP || MADV_WIPEONFORK == MADV_DODUMP ||
        MADV_WIPEONFORK == MADV_KEEPONFORK || MADV_WIPEONFORK == MADV_COLD ||
        MADV_WIPEONFORK == MADV_PAGEOUT)) = false := by decide
    have hfr : (MADV_WIPEONFORK == MADV_FREE) = false := by decide
    have hwf : (MADV_WIPEONFORK == MADV_WIPEONFORK) = true := by decide
    rw [hv, hm]
    simp only [heinval_f, hlen_beq, hlim48_f, hNoStack, hfrz, hmap, hna, hdn, hfr, hwf,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
  · change applySyscallResult s (AsmCore.execMadvise arm64Abi (arm64Args s) s.mem s.os) =
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os 0#64)
    apply congrArg (applySyscallResult s)
    unfold AsmCore.execMadvise
    have hr32 : ((s.readReg64 .x2).truncate 32).signExtend 64 = MADV_KEEPONFORK := by
      rw [hk]; decide
    dsimp only [arm64Abi, arm64Args, size] at heinval_f hlim48_f ⊢
    rw [hunt, hr32]
    have hv : (BitVec.ult MADV_KEEPONFORK 5#64 ||
      (!BitVec.ult MADV_KEEPONFORK 8#64 && BitVec.ult MADV_KEEPONFORK 26#64) ||
      (!BitVec.ult MADV_KEEPONFORK 100#64 && BitVec.ult MADV_KEEPONFORK 104#64)) = true := by decide
    have hdn : (MADV_KEEPONFORK == MADV_DONTNEED || MADV_KEEPONFORK == MADV_DONTNEED_LOCKED) = false := by decide
    have hm : (!(MADV_KEEPONFORK == MADV_DONTNEED || MADV_KEEPONFORK == MADV_DONTNEED_LOCKED) &&
      MADV_KEEPONFORK != MADV_FREE &&
      MADV_KEEPONFORK != MADV_WIPEONFORK &&
      !(MADV_KEEPONFORK == MADV_NORMAL || MADV_KEEPONFORK == MADV_RANDOM ||
        MADV_KEEPONFORK == MADV_SEQUENTIAL || MADV_KEEPONFORK == MADV_WILLNEED ||
        MADV_KEEPONFORK == MADV_DONTFORK || MADV_KEEPONFORK == MADV_DOFORK ||
        MADV_KEEPONFORK == MADV_HUGEPAGE || MADV_KEEPONFORK == MADV_NOHUGEPAGE ||
        MADV_KEEPONFORK == MADV_DONTDUMP || MADV_KEEPONFORK == MADV_DODUMP ||
        MADV_KEEPONFORK == MADV_KEEPONFORK || MADV_KEEPONFORK == MADV_COLD ||
        MADV_KEEPONFORK == MADV_PAGEOUT)) = false := by decide
    have hfr : (MADV_KEEPONFORK == MADV_FREE) = false := by decide
    have hwf : (MADV_KEEPONFORK == MADV_WIPEONFORK) = false := by decide
    rw [hv, hm]
    simp only [heinval_f, hlen_beq, hlim48_f, hNoStack, hfrz, hmap, hdn, hfr, hwf,
      Bool.not_true, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Executable check of `execMadvise`, `execBrk`, and `execMmapAt` across file-backed `.data`
    (`nonAnonLen = 4096`), `.bss` tail, stack, `brk`, and anonymous `mmap` pages, including upfront
    invalid-advice `-EINVAL` ordering, `MADV_FREE`, `MADV_DONTNEED`, `MADV_WIPEONFORK`, and
    `MADV_KEEPONFORK`. -/
def checkMadvAnonVsFileBacked : Bool :=
  let dataSeg : Snapshot.Region :=
    { start := 0x20000#64
      perm := Perm.rw
      bytes := 0x42#8 :: List.replicate 4095 0#8 ++ (0x55#8 :: List.replicate 4095 0#8)
      nonAnonLen := 4096 }
  let textSeg : Snapshot.Region :=
    { start := 0x10000#64, perm := Perm.rx, bytes := List.replicate 4096 0#8, nonAnonLen := 4096 }
  let img : Process.ElfImage :=
    { entry := 0x10000#64
      phdrVaddr := 0x10040#64
      phent := 56
      phnum := 2
      segments := [textSeg, dataSeg]
      brkStart := 0x22000#64 }
  let inputs : Process.ProcessInputs :=
    { argv := [[0x74#8]]
      init := { stackTop := 0x400000#64, stackSize := 4 * 4096, physMemAvail := 2 ^ 30 } }
  match img.loadState inputs with
  | .error _ => false
  | .ok sInit =>
    let callMadv (s : State) (addr len adv : BitVec 64) : State :=
      execMadvise (((s.writeReg64 .x0 addr).writeReg64 .x1 len).writeReg64 .x2 adv)
    let dataVa  := 0x20000#64
    let bssVa   := 0x21000#64
    let stackVa := 0x3ff000#64
    let brkVa   := 0x22000#64
    let sDataFree  := callMadv sInit dataVa 4096#64 MADV_FREE
    let sDataDont  := callMadv sInit dataVa 4096#64 MADV_DONTNEED
    let sDataNorm  := callMadv sInit dataVa 4096#64 MADV_NORMAL
    let sDataWipe  := callMadv sInit dataVa 4096#64 MADV_WIPEONFORK
    let sMixedWipe := callMadv sInit dataVa 8192#64 MADV_WIPEONFORK
    let sDataKeep  := callMadv sInit dataVa 4096#64 MADV_KEEPONFORK
    let sBssFree   := callMadv sInit bssVa 4096#64 MADV_FREE
    let sBssDont   := callMadv sBssFree bssVa 4096#64 MADV_DONTNEED
    let sBssWipe   := callMadv sInit bssVa 4096#64 MADV_WIPEONFORK
    let sStkWipe   := callMadv sInit stackVa 4096#64 MADV_WIPEONFORK
    let sBrk       := execBrk (sInit.writeReg64 .x0 0x23000#64)
    let sBrkWipe   := callMadv sBrk brkVa 4096#64 MADV_WIPEONFORK
    let sMm        := execMmapAt sInit 0x600000000000#64 4096 MMAP_PROT_RW
    let mmVa       := sMm.readReg64 .x0
    let sMmSeed    := { sMm with mem := sMm.mem.write8 mmVa 0x77#8 }
    let sMmBad1         := callMadv sMmSeed mmVa 4096#64 (-1#64)
    let sMmBadUnaligned := callMadv sMmSeed (mmVa + 1#64) 4096#64 (-1#64)
    let sMmBadLen0      := callMadv sMmSeed mmVa 0#64 (-1#64)
    let sMmBadUnmap     := callMadv sMmSeed 0x90000#64 4096#64 (-1#64)
    let sMmBadFrozen    := callMadv sMmSeed 0x10000#64 4096#64 (-1#64)
    let sMmWipe         := callMadv sMmSeed mmVa 4096#64 MADV_WIPEONFORK
    let sMmKeep         := callMadv sMmWipe mmVa 4096#64 MADV_KEEPONFORK
    sInit.mem.isAnon dataVa == false &&
    sDataFree.status == .Exception "madvise on non-anonymous memory" &&
    sDataDont.status == .Exception "madvise on non-anonymous memory" &&
    sDataNorm.status == .Running && sDataNorm.readReg64 .x0 == 0#64 &&
    sDataWipe.status == .Running && sDataWipe.readReg64 .x0 == -22#64 &&
    sMixedWipe.status == .Running && sMixedWipe.readReg64 .x0 == -22#64 &&
    sDataKeep.status == .Running && sDataKeep.readReg64 .x0 == 0#64 &&
    sDataKeep.mem.read8 dataVa == 0x42#8 &&
    sInit.mem.isAnon bssVa == true &&
    sBssFree.status == .Running && sBssFree.mem.isLazyFree bssVa == true &&
    sBssDont.status == .Running && sBssDont.mem.isLazyFree bssVa == false &&
    sBssWipe.status == .Running && sBssWipe.readReg64 .x0 == 0#64 &&
    sStkWipe.status == .Running && sStkWipe.readReg64 .x0 == 0#64 &&
    sBrkWipe.status == .Running && sBrkWipe.readReg64 .x0 == 0#64 &&
    sMmBad1.status == .Running && sMmBad1.readReg64 .x0 == -22#64 &&
    sMmBadUnaligned.status == .Running && sMmBadUnaligned.readReg64 .x0 == -22#64 &&
    sMmBadLen0.status == .Running && sMmBadLen0.readReg64 .x0 == -22#64 &&
    sMmBadUnmap.status == .Running && sMmBadUnmap.readReg64 .x0 == -22#64 &&
    sMmBadFrozen.status == .Running && sMmBadFrozen.readReg64 .x0 == -22#64 &&
    sMmWipe.status == .Running && sMmWipe.readReg64 .x0 == 0#64 &&
    sMmWipe.mem.read8 mmVa == 0x77#8 &&
    sMmKeep.status == .Running && sMmKeep.readReg64 .x0 == 0#64 &&
    sMmKeep.mem.read8 mmVa == 0x77#8

private theorem sub_toNat_lt_iff (a base : BitVec 64) (len : Nat)
    (hfit : base.toNat + len ≤ 2 ^ 64) :
    (a - base).toNat < len ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  have ha := a.isLt
  have hb := base.isLt
  rw [BitVec.toNat_sub]
  by_cases hle : base.toNat ≤ a.toNat
  · have hsub : 2 ^ 64 - base.toNat + a.toNat = 2 ^ 64 + (a.toNat - base.toNat) := by
      rw [← Nat.sub_add_comm (Nat.le_of_lt hb), Nat.add_sub_assoc hle]
    rw [hsub, Nat.add_mod_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)]
    exact ⟨fun h => ⟨hle, by have h1 := Nat.add_lt_add_left h base.toNat; rwa [Nat.add_sub_of_le hle] at h1⟩,
      fun ⟨_, h⟩ => Nat.lt_of_add_lt_add_left (by
        show base.toNat + (a.toNat - base.toNat) < base.toNat + len
        rw [Nat.add_sub_of_le hle]; exact h)⟩
  · have hlt : a.toNat < base.toNat := Nat.lt_of_not_ge hle
    have hsmall : 2 ^ 64 - base.toNat + a.toNat < 2 ^ 64 := by
      have h1 := Nat.add_lt_add_left hlt (2 ^ 64 - base.toNat)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hb)] at h1
    rw [Nat.mod_eq_of_lt hsmall]
    have hge1 : len ≤ 2 ^ 64 - base.toNat :=
      Nat.le_of_add_le_add_left (by
        show base.toNat + len ≤ base.toNat + (2 ^ 64 - base.toNat)
        rw [Nat.add_sub_of_le (Nat.le_of_lt hb)]; exact hfit)
    have hge : len ≤ 2 ^ 64 - base.toNat + a.toNat := Nat.le_trans hge1 (Nat.le_add_right _ _)
    exact ⟨fun h => False.elim (Nat.not_lt_of_ge hge h), fun ⟨h, _⟩ => False.elim (hle h)⟩

private theorem sub_ofNat_toNat_lt_iff (a : BitVec 64) (base len : Nat)
    (hfit : base + len < 2 ^ 64) :
    (a - BitVec.ofNat 64 base).toNat < len ↔ base ≤ a.toNat ∧ a.toNat < base + len := by
  have hb : (BitVec.ofNat 64 base).toNat = base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit)]
  have h := sub_toNat_lt_iff a (BitVec.ofNat 64 base) len (by rw [hb]; exact Nat.le_of_lt hfit)
  rw [hb] at h; exact h

private theorem sub_ofNat_toNat_not_lt (a : BitVec 64) (base len : Nat) (hfit : base + len < 2 ^ 64)
    (h : a.toNat < base ∨ base + len ≤ a.toNat) : ¬ ((a - BitVec.ofNat 64 base).toNat < len) := by
  rw [sub_ofNat_toNat_lt_iff a base len hfit]
  intro ⟨h1, h2⟩
  rcases h with hlt | hge
  · exact Nat.not_lt_of_ge h1 hlt
  · exact Nat.not_lt_of_ge hge h2

private theorem add_ofNat_toNat (base k : Nat) (h : base + k < 2 ^ 64) :
    (BitVec.ofNat 64 base + BitVec.ofNat 64 k).toNat = base + k := by
  have hb : base < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

private theorem allPerm_eq_true_of_forall {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (addr : BitVec 64) (n : Nat)
    (h : ∀ k < n, p (m.perm (addr + BitVec.ofNat 64 k)) = true) :
    m.allPerm p addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    change (p (m.perm addr) && m.allPerm p (addr + 1#64) n) = true
    have h0 := h 0 (Nat.zero_lt_succ n)
    rw [BitVec.add_zero] at h0
    rw [h0, Bool.true_and]
    apply ih
    intro k hk
    have h1 := h (k + 1) (Nat.succ_lt_succ hk)
    have hadd : addr + 1#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 1 + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 1)
      rw [← BitVec.ofNat_add, Nat.add_comm]
    rw [hadd]; exact h1

private theorem allPerm_of_range {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (addr : BitVec 64) (base len : Nat) (haddr : addr = BitVec.ofNat 64 base)
    (hfit : base + len < 2 ^ 64)
    (h : ∀ a : BitVec 64, base ≤ a.toNat → a.toNat < base + len → p (m.perm a) = true) :
    m.allPerm p addr len = true := by
  subst haddr
  exact allPerm_eq_true_of_forall m p (BitVec.ofNat 64 base) len fun k hk => by
    have hlt := Nat.add_lt_add_left hk base
    have hto := add_ofNat_toNat base k (Nat.lt_trans hlt hfit)
    exact h _ (hto ▸ Nat.le_add_right base k) (hto ▸ hlt)

private theorem allPerm_rw_of_range (m : Memory) (addr : BitVec 64) (base len : Nat)
    (haddr : addr = BitVec.ofNat 64 base) (hfit : base + len < 2 ^ 64)
    (h : ∀ a : BitVec 64, base ≤ a.toNat → a.toNat < base + len → m.perm a = some Perm.rw) :
    m.allPerm (fun p => !p.frozen) addr len = true ∧
    m.allPerm (·.mapped) addr len = true :=
  ⟨allPerm_of_range m _ addr base len haddr hfit fun a hlo hhi => by rw [h a hlo hhi]; rfl,
   allPerm_of_range m _ addr base len haddr hfit fun a hlo hhi => by rw [h a hlo hhi]; rfl⟩

private theorem allAnon_eq_true_of_forall (m : Memory) (addr : BitVec 64) (n : Nat)
    (h : ∀ k < n, m.isAnon (addr + BitVec.ofNat 64 k) = true) :
    m.allAnon addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    change (m.isAnon addr && m.allAnon (addr + 1#64) n) = true
    have h0 := h 0 (Nat.zero_lt_succ n)
    rw [BitVec.add_zero] at h0
    rw [h0, Bool.true_and]
    apply ih
    intro k hk
    have h1 := h (k + 1) (Nat.succ_lt_succ hk)
    have hadd : addr + 1#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 1 + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 1)
      rw [← BitVec.ofNat_add, Nat.add_comm]
    rw [hadd]; exact h1

private theorem allAnon_of_range (m : Memory) (addr : BitVec 64) (base len : Nat)
    (haddr : addr = BitVec.ofNat 64 base) (hfit : base + len < 2 ^ 64)
    (h : ∀ a : BitVec 64, base ≤ a.toNat → a.toNat < base + len → m.isAnon a = true) :
    m.allAnon addr len = true := by
  subst haddr
  exact allAnon_eq_true_of_forall m (BitVec.ofNat 64 base) len fun k hk => by
    have hlt := Nat.add_lt_add_left hk base
    have hto := add_ofNat_toNat base k (Nat.lt_trans hlt hfit)
    exact h _ (hto ▸ Nat.le_add_right base k) (hto ▸ hlt)

private theorem allAnon_eq_false_of_head (m : Memory) (addr : BitVec 64) (n : Nat)
    (hn : 0 < n) (h0 : m.isAnon addr = false) :
    m.allAnon addr n = false := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n =>
    unfold Mem.allAnon
    rw [h0, Bool.false_and]

private theorem canMap_of_range {V : Type} (m : Mem V) (addr : BitVec 64) (base len : Nat)
    (haddr : addr = BitVec.ofNat 64 base) (hfit : base + len < 2 ^ 64)
    (h : ∀ a : BitVec 64, base ≤ a.toNat → a.toNat < base + len → m.perm a = none) :
    m.canMap addr len = true := by
  unfold Mem.canMap
  exact allPerm_of_range m (fun p => !p.mapped) addr base len haddr hfit fun a hlo hhi => by
    rw [h a hlo hhi]; rfl

private theorem touchesUnfaultedStack_eq_false_of_ge (os : LinuxOsState) (m : Memory)
    (base : BitVec 64) (len : Nat) (h : os.initStackFloor ≤ base.toNat) :
    os.touchesUnfaultedStack m base len = false := by
  unfold AsmCore.LinuxOsState.touchesUnfaultedStack
  simp only [decide_eq_true h, Bool.true_or, ↓reduceIte]

private theorem initStackFloor_mmapOs (os : LinuxOsState) (n t d : Nat) (base : BitVec 64) (len : Nat) :
    (((os.setPhysMemAvail n).setVmAccounting t d).clearStackRange base len).initStackFloor =
      os.initStackFloor := rfl

private theorem touchesUnfaultedStack_clearStackRange_page (os : LinuxOsState) (m : Memory)
    (addr : BitVec 64) (base : Nat) (haddr : addr = BitVec.ofNat 64 base)
    (hfit : base + 4096 < 2 ^ 64) (hfloor : base + 4096 ≤ os.initStackFloor) :
    (os.clearStackRange (BitVec.ofNat 64 base) 4096).touchesUnfaultedStack m addr 4096 = false := by
  subst haddr
  unfold AsmCore.LinuxOsState.touchesUnfaultedStack
  split
  · rfl
  · rw [List.any_eq_false]
    intro k hk
    rw [List.mem_range] at hk
    have hb : (BitVec.ofNat 64 base).toNat = base := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit)]
    have hfl : (os.clearStackRange (BitVec.ofNat 64 base) 4096).initStackFloor = os.initStackFloor := rfl
    rw [hb, hfl, Nat.min_eq_left hfloor, Nat.add_sub_cancel_left] at hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    have hzero : (BitVec.ofNat 64 base).toNat ≤ (BitVec.ofNat 64 base + BitVec.ofNat 64 (0 * 4096)).toNat ∧
        (BitVec.ofNat 64 base + BitVec.ofNat 64 (0 * 4096)).toNat < (BitVec.ofNat 64 base).toNat + 4096 := by
      rw [Nat.zero_mul, BitVec.add_zero, hb]
      exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩
    have his : (os.clearStackRange (BitVec.ofNat 64 base) 4096).isStackByte
        (BitVec.ofNat 64 base + BitVec.ofNat 64 (0 * 4096)) = false := by
      dsimp only [AsmCore.LinuxOsState.clearStackRange]
      simp only [decide_eq_true hzero, ↓reduceIte]
    simp only [his, Bool.false_and, Bool.false_eq_true, not_false_eq_true]

private theorem madvFreeNonFrozen_rw_spec (m : Memory) (addr : BitVec 64) (base len : Nat) (a : BitVec 64)
    (haddr : addr = BitVec.ofNat 64 base)
    (hfit : base + len < 2 ^ 64) (hlo : base ≤ a.toNat) (hhi : a.toNat < base + len)
    (hp : m.perm a = some Perm.rw) (ha : m.isAnon a = true) :
    (m.madvFreeNonFrozen addr len).perm a = some Perm.rw ∧
    (m.madvFreeNonFrozen addr len).isAnon a = true ∧
    (m.madvFreeNonFrozen addr len).isLazyFree a = true := by
  subst haddr
  have hin : (a - BitVec.ofNat 64 base).toNat < len :=
    (sub_ofNat_toNat_lt_iff a base len hfit).mpr ⟨hlo, hhi⟩
  have hcell : (m.madvFreeNonFrozen (BitVec.ofNat 64 base) len).cells a =
      some (some (Perm.rw, { lazyFree := true, anon := true }), m.read8 a) := by
    dsimp only [Mem.madvFreeNonFrozen]
    simp only [decide_eq_true hin, hp, ha, Option.mapped, Option.frozen, Perm.frozen,
      Option.isSome_some, Perm.rw, Bool.true_or, Bool.not_true, Bool.and_false,
      Bool.not_false, Bool.and_true, ↓reduceIte, Option.map_some]
  exact ⟨by unfold Mem.perm; rw [hcell], by unfold Mem.isAnon; rw [hcell], by unfold Mem.isLazyFree; rw [hcell]⟩

private theorem zeroNonFrozen_rw_not_lazyFree (m : Memory) (addr : BitVec 64) (base len : Nat) (a : BitVec 64)
    (haddr : addr = BitVec.ofNat 64 base)
    (hfit : base + len < 2 ^ 64) (hlo : base ≤ a.toNat) (hhi : a.toNat < base + len)
    (hp : m.perm a = some Perm.rw) :
    (m.zeroNonFrozen addr len).isLazyFree a = false := by
  subst haddr
  have hin : (a - BitVec.ofNat 64 base).toNat < len :=
    (sub_ofNat_toNat_lt_iff a base len hfit).mpr ⟨hlo, hhi⟩
  dsimp only [Mem.isLazyFree, Mem.zeroNonFrozen]
  simp only [decide_eq_true hin, hp, Option.mapped, Option.frozen, Perm.frozen,
    Option.isSome_some, Perm.rw, Bool.true_or, Bool.not_true, Bool.and_false,
    Bool.not_false, Bool.and_true, ↓reduceIte, Option.map_some]

private theorem mapZero_fresh_spec (m : Memory) (addr : BitVec 64) (base len : Nat) (a : BitVec 64)
    (haddr : addr = BitVec.ofNat 64 base)
    (hfit : base + len < 2 ^ 64) (hlo : base ≤ a.toNat) (hhi : a.toNat < base + len)
    (hu : m.perm a = none) :
    (m.mapZero addr len).perm a = some Perm.rw ∧
    (m.mapZero addr len).isAnon a = true := by
  subst haddr
  have hin : (a - BitVec.ofNat 64 base).toNat < len :=
    (sub_ofNat_toNat_lt_iff a base len hfit).mpr ⟨hlo, hhi⟩
  have hcell : (m.mapZero (BitVec.ofNat 64 base) len).cells a =
      some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
    dsimp only [Mem.mapZero]
    simp only [decide_eq_true hin, hu, Option.mapped, Option.isSome_none,
      Bool.not_false, Bool.and_true, ↓reduceIte]
  exact ⟨by unfold Mem.perm; rw [hcell], by unfold Mem.isAnon; rw [hcell]; rfl⟩

private theorem write8_perm_anon (m : Memory) (waddr a : BitVec 64) (v : BitVec 8) :
    (m.write8 waddr v).perm a = m.perm a ∧ (m.write8 waddr v).isAnon a = m.isAnon a := by
  by_cases h : a = waddr
  · subst h
    cases hc : m.cells a with
    | none =>
      have hcell : (m.write8 a v).cells a = some (none, v) := by
        dsimp only [Mem.write8]; simp only [↓reduceIte, hc]
      unfold Mem.perm Mem.isAnon; rw [hcell, hc]; exact ⟨rfl, rfl⟩
    | some c =>
      rcases c with ⟨pv, b⟩
      cases pv with
      | none =>
        have hcell : (m.write8 a v).cells a = some (none, v) := by
          dsimp only [Mem.write8]; simp only [↓reduceIte, hc]
        unfold Mem.perm Mem.isAnon; rw [hcell, hc]; exact ⟨rfl, rfl⟩
      | some pvm =>
        rcases pvm with ⟨p, vm⟩
        have hcell : (m.write8 a v).cells a = some (some (p, VmMeta.onWrite vm), v) := by
          dsimp only [Mem.write8]; simp only [↓reduceIte, hc]
        unfold Mem.perm Mem.isAnon; rw [hcell, hc]; exact ⟨rfl, rfl⟩
  · have hcell : (m.write8 waddr v).cells a = m.cells a := by
      dsimp only [Mem.write8]; simp only [h, ↓reduceIte]
    unfold Mem.perm Mem.isAnon; rw [hcell]; exact ⟨rfl, rfl⟩

private theorem ite_self_eq {α β : Type} [DecidableEq α] (a : α) (t e : β) :
    (if a = a then t else e) = t := by
  simp only [↓reduceIte]

private theorem write8_read8_self (m : Memory) (addr : BitVec 64) (v : BitVec 8) :
    (m.write8 addr v).read8 addr = v := by
  unfold Mem.read8 Mem.write8
  dsimp only
  rw [ite_self_eq]

private theorem applySyscallResult_retVal_fields (s' : State) (m : Memory) (os : LinuxOsState) (v : BitVec 64) :
    (applySyscallResult s' (AsmCore.SyscallResult.retVal m os v)).status = s'.status ∧
    (applySyscallResult s' (AsmCore.SyscallResult.retVal m os v)).readReg64 .x0 = v ∧
    (applySyscallResult s' (AsmCore.SyscallResult.retVal m os v)).mem = m ∧
    (applySyscallResult s' (AsmCore.SyscallResult.retVal m os v)).os = os :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem execMadvise_retVal_fields (s' : State) (m0 m : Memory) (os0 os : LinuxOsState) (v : BitVec 64)
    (hm : s'.mem = m0) (hos : s'.os = os0)
    (h : AsmCore.execMadvise arm64Abi (arm64Args s') m0 os0 = AsmCore.SyscallResult.retVal m os v) :
    (execMadvise s').status = s'.status ∧
    (execMadvise s').readReg64 .x0 = v ∧
    (execMadvise s').mem = m ∧
    (execMadvise s').os = os := by
  have heq : execMadvise s' = applySyscallResult s' (AsmCore.SyscallResult.retVal m os v) := by
    unfold execMadvise liftHandler; rw [hm, hos, h]
  rw [heq]; exact applySyscallResult_retVal_fields s' m os v

private theorem execMadvise_trap_status (s' : State) (m0 m : Memory) (os0 os : LinuxOsState) (msg : String)
    (hm : s'.mem = m0) (hos : s'.os = os0)
    (h : AsmCore.execMadvise arm64Abi (arm64Args s') m0 os0 = AsmCore.SyscallResult.trap m os msg) :
    (execMadvise s').status = .Exception msg := by
  have heq : execMadvise s' = applySyscallResult s' (AsmCore.SyscallResult.trap m os msg) := by
    unfold execMadvise liftHandler; rw [hm, hos, h]
  rw [heq]; rfl

private theorem execMadvise_core (args : AsmCore.SyscallArgs) (m : Memory) (os : LinuxOsState)
    (addr len adv : BitVec 64) (isDn : Bool)
    (ha0 : args.a0 = addr) (ha1 : args.a1 = len) (ha2 : args.a2 = adv)
    (hal : addr.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < len.toNat)
    (hfit : addr.toNat + pageAlignUp len.toNat ≤ 2 ^ 48)
    (hfrz : m.allPerm (fun p => !p.frozen) addr (pageAlignUp len.toNat) = true)
    (hmap : m.allPerm (·.mapped) addr (pageAlignUp len.toNat) = true)
    (hNoStack : os.touchesUnfaultedStack m addr (pageAlignUp len.toNat) = false)
    (htr : (adv.truncate 32).signExtend 64 = adv)
    (hv : (BitVec.ult adv 5#64 ||
      (!BitVec.ult adv 8#64 && BitVec.ult adv 26#64) ||
      (!BitVec.ult adv 100#64 && BitVec.ult adv 104#64)) = true)
    (hdn : (adv == MADV_DONTNEED || adv == MADV_DONTNEED_LOCKED) = isDn)
    (hm : (!isDn && adv != MADV_FREE && adv != MADV_WIPEONFORK &&
      !(adv == MADV_NORMAL || adv == MADV_RANDOM || adv == MADV_SEQUENTIAL ||
        adv == MADV_WILLNEED || adv == MADV_DONTFORK || adv == MADV_DOFORK ||
        adv == MADV_HUGEPAGE || adv == MADV_NOHUGEPAGE ||
        adv == MADV_DONTDUMP || adv == MADV_DODUMP || adv == MADV_KEEPONFORK ||
        adv == MADV_COLD || adv == MADV_PAGEOUT)) = false) :
    AsmCore.execMadvise arm64Abi args m os =
      if (isDn || adv == MADV_FREE) && !m.allAnon addr (pageAlignUp len.toNat) then
        AsmCore.SyscallResult.trap m os "madvise on non-anonymous memory"
      else if adv == MADV_WIPEONFORK && !m.allAnon addr (pageAlignUp len.toNat) then
        AsmCore.SyscallResult.retVal m os (-EINVAL)
      else if isDn then
        AsmCore.SyscallResult.retVal (m.zeroNonFrozen addr (pageAlignUp len.toNat)) os 0#64
      else if adv == MADV_FREE then
        AsmCore.SyscallResult.retVal (m.madvFreeNonFrozen addr (pageAlignUp len.toNat)) os 0#64
      else
        AsmCore.SyscallResult.retVal m os 0#64 := by
  have h1 : addr.toNat < 2 ^ 55 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hfit) (by decide)
  have hunt : untaggedAddr addr = addr := by
    have hlt56 : addr.toNat < 2 ^ 56 := Nat.lt_trans h1 (by decide)
    have hbit55 : addr.getLsbD 55 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_lt_two_pow h1]
    unfold untaggedAddr
    simp only [hbit55, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2 ^ 56 - 1) = addr.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt56]
  have hle_pg : len.toNat ≤ pageAlignUp len.toNat := by
    unfold pageAlignUp PAGE_SIZE
    have hq := Nat.div_add_mod (len.toNat + 4095) 4096
    have hm : (len.toNat + 4095) % 4096 ≤ 4095 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
    rw [Nat.mul_comm] at hq
    have hle : len.toNat + 4095 ≤ (len.toNat + 4095) / 4096 * 4096 + 4095 :=
      Nat.le_trans (Nat.le_of_eq hq.symm) (Nat.add_le_add_left hm _)
    exact Nat.le_of_add_le_add_right hle
  have hlen_bound : len.toNat ≤ 2 ^ 64 - PAGE_SIZE :=
    Nat.le_trans (Nat.le_trans hle_pg (Nat.le_trans (Nat.le_add_left _ _) hfit)) (by decide)
  have hsum_lt64 : addr.toNat + pageAlignUp len.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hfit (by decide)
  have heinval_f :
      (addr.toNat % PAGE_SIZE != 0 ||
        !decide (len.toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide (addr.toNat + pageAlignUp len.toNat < 2 ^ 64)) = false := by
    rw [decide_eq_true hlen_bound, decide_eq_true hsum_lt64, hal]; rfl
  have hlen_beq : (len.toNat == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hlen_pos)
  have hlim48_f :
      (!decide (addr.toNat + pageAlignUp len.toNat ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by
    have hva : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = 2 ^ 48 := by decide
    rw [hva, decide_eq_true hfit]; rfl
  unfold AsmCore.execMadvise
  dsimp only [arm64Abi]
  rw [ha0, ha1, ha2, hunt, htr, hv, hdn, hm]
  simp only [heinval_f, hlen_beq, hlim48_f, hNoStack, hfrz, hmap,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private abbrev madvInput (s : State) (addr len adv : BitVec 64) : State :=
  ((s.writeReg64 .x0 addr).writeReg64 .x1 len).writeReg64 .x2 adv

private theorem callMadv_normal (s : State) (addr len : BitVec 64) (size : Nat)
    (hsize : pageAlignUp len.toNat = size)
    (hal : addr.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < len.toNat) (hfit : addr.toNat + size ≤ 2 ^ 48)
    (hfrz : s.mem.allPerm (fun p => !p.frozen) addr size = true)
    (hmap : s.mem.allPerm (·.mapped) addr size = true)
    (hNoStack : s.os.touchesUnfaultedStack s.mem addr size = false) :
    let t := execMadvise (madvInput s addr len MADV_NORMAL)
    t.status = s.status ∧ t.readReg64 .x0 = 0#64 := by
  subst hsize
  let s' := madvInput s addr len MADV_NORMAL
  have hN := execMadvise_core (arm64Args s') s.mem s.os addr len MADV_NORMAL false rfl rfl rfl
    hal hlen_pos hfit hfrz hmap hNoStack rfl rfl rfl rfl
  have hf := execMadvise_retVal_fields s' s.mem s.mem s.os s.os 0#64 rfl rfl (by rw [hN]; rfl)
  exact ⟨hf.1, hf.2.1⟩

private theorem callMadv_free (s : State) (addr len : BitVec 64) (size : Nat)
    (hsize : pageAlignUp len.toNat = size)
    (hal : addr.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < len.toNat) (hfit : addr.toNat + size ≤ 2 ^ 48)
    (hfrz : s.mem.allPerm (fun p => !p.frozen) addr size = true)
    (hmap : s.mem.allPerm (·.mapped) addr size = true)
    (hNoStack : s.os.touchesUnfaultedStack s.mem addr size = false) :
    let t := execMadvise (madvInput s addr len MADV_FREE)
    (s.mem.allAnon addr size = false → t.status = .Exception "madvise on non-anonymous memory") ∧
    (s.mem.allAnon addr size = true →
      t.status = s.status ∧ t.mem = s.mem.madvFreeNonFrozen addr size ∧ t.os = s.os) := by
  subst hsize
  let s' := madvInput s addr len MADV_FREE
  have hF := execMadvise_core (arm64Args s') s.mem s.os addr len MADV_FREE false rfl rfl rfl
    hal hlen_pos hfit hfrz hmap hNoStack rfl rfl rfl rfl
  refine ⟨fun hna => execMadvise_trap_status s' s.mem s.mem s.os s.os _ rfl rfl (by rw [hF, hna]; rfl),
    fun han => ?_⟩
  have hf := execMadvise_retVal_fields s' s.mem (s.mem.madvFreeNonFrozen addr (pageAlignUp len.toNat)) s.os s.os 0#64
    rfl rfl (by rw [hF, han]; rfl)
  exact ⟨hf.1, hf.2.2.1, hf.2.2.2⟩

private theorem callMadv_dontneed (s : State) (addr len : BitVec 64) (size : Nat)
    (hsize : pageAlignUp len.toNat = size)
    (hal : addr.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < len.toNat) (hfit : addr.toNat + size ≤ 2 ^ 48)
    (hfrz : s.mem.allPerm (fun p => !p.frozen) addr size = true)
    (hmap : s.mem.allPerm (·.mapped) addr size = true)
    (hNoStack : s.os.touchesUnfaultedStack s.mem addr size = false) :
    let t := execMadvise (madvInput s addr len MADV_DONTNEED)
    (s.mem.allAnon addr size = false → t.status = .Exception "madvise on non-anonymous memory") ∧
    (s.mem.allAnon addr size = true → t.status = s.status ∧ t.mem = s.mem.zeroNonFrozen addr size) := by
  subst hsize
  let s' := madvInput s addr len MADV_DONTNEED
  have hD := execMadvise_core (arm64Args s') s.mem s.os addr len MADV_DONTNEED true rfl rfl rfl
    hal hlen_pos hfit hfrz hmap hNoStack rfl rfl rfl rfl
  refine ⟨fun hna => execMadvise_trap_status s' s.mem s.mem s.os s.os _ rfl rfl (by rw [hD, hna]; rfl),
    fun han => ?_⟩
  have hf := execMadvise_retVal_fields s' s.mem (s.mem.zeroNonFrozen addr (pageAlignUp len.toNat)) s.os s.os 0#64
    rfl rfl (by rw [hD, han]; rfl)
  exact ⟨hf.1, hf.2.2.1⟩

private theorem write_advance_fields (s' : State) (v : BitVec 64) :
    ((s'.writeReg64 .x0 v).advancePC).status = s'.status ∧
    ((s'.writeReg64 .x0 v).advancePC).readReg64 .x0 = v ∧
    ((s'.writeReg64 .x0 v).advancePC).mem = s'.mem ∧
    ((s'.writeReg64 .x0 v).advancePC).os = s'.os :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem callMadv_wipeonfork (s : State) (addr len : BitVec 64) (size : Nat)
    (hsize : pageAlignUp len.toNat = size)
    (hal : addr.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < len.toNat) (hfit : addr.toNat + size ≤ 2 ^ 48)
    (hfrz : s.mem.allPerm (fun p => !p.frozen) addr size = true)
    (hmap : s.mem.allPerm (·.mapped) addr size = true)
    (hNoStack : s.os.touchesUnfaultedStack s.mem addr size = false) :
    let t := execMadvise (madvInput s addr len MADV_WIPEONFORK)
    (s.mem.allAnon addr size = true →
      t.status = s.status ∧ t.readReg64 .x0 = 0#64 ∧ t.mem = s.mem ∧ t.os = s.os) ∧
    (s.mem.allAnon addr size = false → t.status = s.status ∧ t.readReg64 .x0 = -22#64) := by
  subst hsize
  let s' := madvInput s addr len MADV_WIPEONFORK
  have hW := execMadvise_core (arm64Args s') s.mem s.os addr len MADV_WIPEONFORK false rfl rfl rfl
    hal hlen_pos hfit hfrz hmap hNoStack rfl rfl rfl rfl
  refine ⟨fun han => execMadvise_retVal_fields s' s.mem s.mem s.os s.os 0#64 rfl rfl (by rw [hW, han]; rfl),
    fun hna => ?_⟩
  have hf := execMadvise_retVal_fields s' s.mem s.mem s.os s.os (-22#64) rfl rfl (by rw [hW, hna]; rfl)
  exact ⟨hf.1, hf.2.1⟩

private theorem callMadv_keeponfork (s : State) (addr len : BitVec 64) (size : Nat)
    (hsize : pageAlignUp len.toNat = size)
    (hal : addr.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < len.toNat) (hfit : addr.toNat + size ≤ 2 ^ 48)
    (hfrz : s.mem.allPerm (fun p => !p.frozen) addr size = true)
    (hmap : s.mem.allPerm (·.mapped) addr size = true)
    (hNoStack : s.os.touchesUnfaultedStack s.mem addr size = false) :
    let t := execMadvise (madvInput s addr len MADV_KEEPONFORK)
    t.status = s.status ∧ t.readReg64 .x0 = 0#64 ∧ t.mem = s.mem := by
  subst hsize
  let s' := madvInput s addr len MADV_KEEPONFORK
  have hK := execMadvise_core (arm64Args s') s.mem s.os addr len MADV_KEEPONFORK false rfl rfl rfl
    hal hlen_pos hfit hfrz hmap hNoStack rfl rfl rfl rfl
  have hf := execMadvise_retVal_fields s' s.mem s.mem s.os s.os 0#64 rfl rfl (by rw [hK]; rfl)
  exact ⟨hf.1, hf.2.1, hf.2.2.1⟩

private theorem callMadv_invalid_neg1 (s : State) (addr len : BitVec 64) :
    let t := execMadvise (madvInput s addr len (-1#64))
    t.status = s.status ∧ t.readReg64 .x0 = -22#64 := by
  let s' := madvInput s addr len (-1#64)
  have heq : execMadvise s' = (s'.writeReg64 .x0 (-EINVAL)).advancePC := by
    apply execMadvise_invalid_behavior_einval
    have hr : s'.readReg32 .x2 = (-1#64).truncate 32 := rfl
    rw [hr]; decide
  have hf := write_advance_fields s' (-EINVAL)
  rw [heq]; exact ⟨hf.1, hf.2.1⟩

private theorem execBrk_grow (s : State) (addr : BitVec 64) (oldPage newPage growBytes : Nat)
    (hZero : (addr == 0#64 || addr.ult s.os.brkStart) = false)
    (hChk : s.os.checkBrkDataRlimit addr = false)
    (hOld : pageAlignUp s.os.brk.toNat = oldPage)
    (hNew : pageAlignUp addr.toNat = newPage)
    (hNeq : (newPage == oldPage) = false)
    (hNlt : ¬ (newPage < oldPage))
    (hGrow : newPage - oldPage = growBytes)
    (hVa : decide (newPage + AsmCore.BRK_GUARD_GAP ≤ arm64Abi.userVaLimit.toNat) = true)
    (hCanMap : s.mem.canMap (BitVec.ofNat 64 oldPage) (growBytes + AsmCore.BRK_GUARD_GAP) = true)
    (hAs : s.os.rlimitAsExceeded growBytes = false)
    (hDa : s.os.rlimitDataExceeded growBytes = false)
    (hPhys : decide (growBytes ≤ s.os.physMemAvail) = true) :
    (execBrk (s.writeReg64 .x0 addr)).status = s.status ∧
    (execBrk (s.writeReg64 .x0 addr)).mem = s.mem.mapZero (BitVec.ofNat 64 oldPage) growBytes ∧
    (execBrk (s.writeReg64 .x0 addr)).os = ((((s.os.setBrk addr).setPhysMemAvail (s.os.physMemAvail - growBytes)).setVmAccounting
      (s.os.totalVm + growBytes) (s.os.dataVm + growBytes)).clearStackRange (BitVec.ofNat 64 oldPage) growBytes) := by
  have heq : execBrk (s.writeReg64 .x0 addr) =
      applySyscallResult (s.writeReg64 .x0 addr)
        (AsmCore.SyscallResult.retVal (s.mem.mapZero (BitVec.ofNat 64 oldPage) growBytes)
          ((((s.os.setBrk addr).setPhysMemAvail (s.os.physMemAvail - growBytes)).setVmAccounting
            (s.os.totalVm + growBytes) (s.os.dataVm + growBytes)).clearStackRange (BitVec.ofNat 64 oldPage) growBytes)
          addr) := by
    change applySyscallResult _ (AsmCore.execBrk arm64Abi (arm64Args _) s.mem s.os) = _
    apply congrArg (applySyscallResult _)
    unfold AsmCore.execBrk
    have ha0 : (arm64Args (s.writeReg64 .x0 addr)).a0 = addr := rfl
    rw [ha0]
    simp only [hZero, hChk, hOld, hNew, hNeq, hNlt, hGrow, hVa, hCanMap, hAs, hDa, hPhys,
      Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hf := applySyscallResult_retVal_fields (s.writeReg64 .x0 addr)
    (s.mem.mapZero (BitVec.ofNat 64 oldPage) growBytes)
    ((((s.os.setBrk addr).setPhysMemAvail (s.os.physMemAvail - growBytes)).setVmAccounting
      (s.os.totalVm + growBytes) (s.os.dataVm + growBytes)).clearStackRange (BitVec.ofNat 64 oldPage) growBytes)
    addr
  rw [heq]; exact ⟨hf.1, hf.2.2.1, hf.2.2.2⟩

private theorem execMmapAt_rw (s : State) (base : BitVec 64) (size : Nat)
    (hAs : s.os.rlimitAsExceeded (size - 0) = false)
    (hDa : s.os.rlimitDataExceeded (size - 0) = false)
    (hPhys : decide (size ≤ s.os.physMemAvail + 0) = true) :
    (execMmapAt s base size MMAP_PROT_RW).status = s.status ∧
    (execMmapAt s base size MMAP_PROT_RW).readReg64 .x0 = base ∧
    (execMmapAt s base size MMAP_PROT_RW).mem = s.mem.mapZero base size ∧
    (execMmapAt s base size MMAP_PROT_RW).os = (((s.os.setPhysMemAvail (s.os.physMemAvail + 0 - size)).setVmAccounting
      (s.os.totalVm + size - 0) (s.os.dataVm + size - 0)).clearStackRange base size) := by
  have heq : execMmapAt s base size MMAP_PROT_RW =
      applySyscallResult s
        (AsmCore.SyscallResult.retVal (s.mem.mapZero base size)
          (((s.os.setPhysMemAvail (s.os.physMemAvail + 0 - size)).setVmAccounting
            (s.os.totalVm + size - 0) (s.os.dataVm + size - 0)).clearStackRange base size)
          base) := by
    unfold execMmapAt
    apply congrArg (applySyscallResult s)
    unfold AsmCore.execMmapAt
    have h1 : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := rfl
    have h2 : (MMAP_PROT_RW == MMAP_PROT_READ) = false := rfl
    simp only [h1, h2, hAs, hDa, hPhys, Bool.not_true, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
  rw [heq]; exact applySyscallResult_retVal_fields s _ _ _

private theorem length_flatMap_pair {α : Type} (xs : List (α × α)) :
    (xs.flatMap fun (a, b) => [a, b]).length = xs.length * 2 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    rw [Nat.add_comm, Nat.succ_mul]

private theorem length_flatMap_bytesLE8 (ws : List (BitVec 64)) :
    (ws.flatMap (Obj.bytesLE 8)).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have h8 : (Obj.bytesLE 8 w).length = 8 := by
      unfold Obj.bytesLE; rw [List.length_map, List.length_range]
    rw [h8, Nat.add_comm, Nat.succ_mul]

private theorem madvFixtureStack_spec :
    let img0 : Process.ElfImage :=
      { entry := 0x10000#64, phdrVaddr := 0x10040#64, phent := 56, phnum := 2,
        segments := [], brkStart := 0x22000#64 }
    let inputs : Process.ProcessInputs :=
      { argv := [[0x74#8]],
        init := { stackTop := 0x400000#64, stackSize := 4 * 4096, physMemAvail := 2 ^ 30 } }
    ∃ sp stackRegion, Process.buildInitialStack img0 inputs = .ok (sp, stackRegion) ∧
      0x3ff000 ≤ sp.toNat ∧ sp.toNat < 0x400000 ∧
      stackRegion.start = sp ∧ stackRegion.perm = Perm.rw ∧ stackRegion.nonAnonLen = 0 ∧
      sp.toNat + stackRegion.bytes.length = 0x400000 := by
  extract_lets img0 inputs
  unfold Process.buildInitialStack Process.buildInitialStackFor
  dsimp only [img0, inputs, Process.arm64ElfCfg, Process.stackInfoPadding,
    Process.packCStringList, Obj.pageSize]
  simp only [length_flatMap_bytesLE8, length_flatMap_pair,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil,
    List.contains_eq_mem, List.mem_cons, List.not_mem_nil,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceLT, Nat.reduceLeDiff,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, decide_false,
    bne_iff_ne, ne_eq, not_true_eq_false, gt_iff_lt, ge_iff_le]
  refine ⟨_, _, rfl, by decide, by decide, rfl, rfl, rfl, ?_⟩
  simp only [length_flatMap_bytesLE8, length_flatMap_pair,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  decide

private theorem regionsDisjointAndAlignedFor_two (cfg : Process.ElfArchConfig) (a b : Snapshot.Region) :
    Process.regionsDisjointAndAlignedFor cfg [a, b] =
      (Process.regionAlignedValidFor cfg a && decide (a.start.toNat + a.bytes.length ≤ b.start.toNat) &&
       Process.regionAlignedValidFor cfg b) := by
  unfold Process.regionsDisjointAndAlignedFor
  unfold Process.regionsDisjointAndAlignedFor
  rfl

private theorem touchesUnfaultedStack_of_floor (os : LinuxOsState) (m : Memory)
    (base : BitVec 64) (len : Nat) (hFl : os.initStackFloor = 0x3fc000)
    (hIs : os.isStackByte = fun a => decide (0x400000 - 4 * 4096 ≤ a.toNat ∧ a.toNat < 0x400000)) :
    os.touchesUnfaultedStack m base len = false := by
  unfold AsmCore.LinuxOsState.touchesUnfaultedStack
  rw [hFl]
  split
  · rfl
  · rw [List.any_eq_false]
    intro k hk
    rw [List.mem_range] at hk
    rename_i hneg
    have hlt : base.toNat < 0x3fc000 :=
      Nat.lt_of_not_le fun hge => hneg (by rw [decide_eq_true hge, Bool.true_or])
    have hk' : k < (0x3fc000 - base.toNat + 4095) / 4096 :=
      Nat.lt_of_lt_of_le hk (Nat.div_le_div_right (Nat.add_le_add_right (Nat.sub_le_sub_right (Nat.min_le_right _ _) _) _))
    have hmul : (k + 1) * 4096 ≤ 0x3fc000 - base.toNat + 4095 :=
      Nat.le_trans (Nat.mul_le_mul_right 4096 hk') (Nat.div_mul_le_self _ _)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hklt : k * 4096 < 0x3fc000 - base.toNat := by
      have h1 : k * 4096 + 1 + 4095 ≤ (0x3fc000 - base.toNat) + 4095 := by
        rw [Nat.add_assoc]; exact hmul
      exact Nat.le_of_add_le_add_right h1
    have hkn : base.toNat + k * 4096 < 0x3fc000 := by
      have h := Nat.add_lt_add_left hklt base.toNat
      rwa [Nat.add_sub_of_le (Nat.le_of_lt hlt)] at h
    have hadd : (base + BitVec.ofNat 64 (k * 4096)).toNat = base.toNat + k * 4096 := by
      have hk64 : k * 4096 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_trans hkn (by decide))
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
        Nat.mod_eq_of_lt (Nat.lt_trans hkn (by decide))]
    have hsb : os.isStackByte (base + BitVec.ofNat 64 (k * 4096)) = false := by
      rw [hIs, decide_eq_false_iff_not, hadd]
      exact fun ⟨h1, _⟩ => Nat.not_lt_of_ge h1 hkn
    simp only [hsb, Bool.false_and, Bool.false_eq_true, not_false_eq_true]

private theorem sub_20000_anon (a : BitVec 64) (hlo : 0x20000 ≤ a.toNat) :
    (if (a - 0x20000#64).toNat < 4096 then false else true) = decide (0x21000 ≤ a.toNat) := by
  by_cases h : 0x21000 ≤ a.toNat
  · have hn : ¬ ((a - 0x20000#64).toNat < 4096) :=
      sub_ofNat_toNat_not_lt a 0x20000 4096 (by decide) (Or.inr h)
    simp only [hn, ↓reduceIte, decide_eq_true h]
  · have hy : (a - 0x20000#64).toNat < 4096 :=
      (sub_ofNat_toNat_lt_iff a 0x20000 4096 (by decide)).mpr ⟨hlo, Nat.lt_of_not_le h⟩
    simp only [hy, ↓reduceIte, decide_eq_false h]

private theorem mapZero_cell_outside (m : Memory) (base a : BitVec 64) (len : Nat)
    (h : ¬ ((a - base).toNat < len)) :
    (m.mapZero base len).cells a = m.cells a := by
  dsimp only [Mem.mapZero]
  rw [decide_eq_false h, Bool.false_and]
  rfl

private theorem loadCellAt_cons_skip (r : Snapshot.Region) (rs : List Snapshot.Region) (a : BitVec 64)
    (h : ¬ ((a - r.start).toNat < r.bytes.length)) :
    Snapshot.loadCellAt (r :: rs) a = Snapshot.loadCellAt rs a := by
  unfold Snapshot.loadCellAt
  dsimp only [List.findSome?]
  simp only [h, ↓reduceDIte]

private theorem loadCellAt_cons_hit (r : Snapshot.Region) (rs : List Snapshot.Region) (a : BitVec 64)
    (h : (a - r.start).toNat < r.bytes.length) :
    Snapshot.loadCellAt (r :: rs) a =
      some (some (r.perm, { lazyFree := false, anon := if (a - r.start).toNat < r.nonAnonLen then false else true }),
        r.bytes[(a - r.start).toNat]'h) := by
  unfold Snapshot.loadCellAt
  dsimp only [List.findSome?]
  simp only [h, ↓reduceDIte]

private theorem madvFixtureLoad_spec
    (textBytes dataBytes : List (BitVec 8))
    (hTextLen : textBytes.length = 4096)
    (hDataLen : dataBytes.length = 8192)
    (hData0 : dataBytes[0]? = some 0x42#8) :
    let dataSeg : Snapshot.Region :=
      { start := 0x20000#64, perm := Perm.rw, bytes := dataBytes, nonAnonLen := 4096 }
    let textSeg : Snapshot.Region :=
      { start := 0x10000#64, perm := Perm.rx, bytes := textBytes, nonAnonLen := 4096 }
    let img : Process.ElfImage :=
      { entry := 0x10000#64, phdrVaddr := 0x10040#64, phent := 56, phnum := 2,
        segments := [textSeg, dataSeg], brkStart := 0x22000#64 }
    let inputs : Process.ProcessInputs :=
      { argv := [[0x74#8]],
        init := { stackTop := 0x400000#64, stackSize := 4 * 4096, physMemAvail := 2 ^ 30 } }
    ∃ sInit : State,
      img.loadState inputs = .ok sInit ∧
      sInit.status = .Running ∧
      sInit.os.brkStart = 0x22000#64 ∧
      sInit.os.brk = 0x22000#64 ∧
      sInit.os.physMemAvail = 2 ^ 30 ∧
      sInit.os.rlimits = {} ∧
      sInit.os.initStackFloor = 0x3fc000 ∧
      (∀ m base len, sInit.os.touchesUnfaultedStack m base len = false) ∧
      (∀ a : BitVec 64, 0x20000 ≤ a.toNat → a.toNat < 0x22000 →
        sInit.mem.perm a = some Perm.rw ∧ sInit.mem.isAnon a = decide (0x21000 ≤ a.toNat)) ∧
      sInit.mem.read8 0x20000#64 = 0x42#8 ∧
      (∀ a : BitVec 64, 0x3fc000 ≤ a.toNat → a.toNat < 0x400000 →
        sInit.mem.perm a = some Perm.rw ∧ sInit.mem.isAnon a = true) ∧
      (∀ a : BitVec 64, 0x22000 ≤ a.toNat → (a.toNat < 0x3fc000 ∨ 0x400000 ≤ a.toNat) →
        sInit.mem.perm a = none) := by
  extract_lets dataSeg textSeg img inputs
  have hWf : img.WellFormed = true := by
    dsimp only [img, textSeg, dataSeg]
    unfold Process.ElfImage.WellFormed Process.ElfImage.WellFormedFor
      Process.entryInExecRegionFor
    dsimp only
    rw [regionsDisjointAndAlignedFor_two]
    unfold Process.regionAlignedValidFor
    simp only [List.isEmpty_cons, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      hTextLen, hDataLen, Process.arm64ElfCfg, Obj.pageSize, Perm.rx, Perm.rw,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff,
      decide_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.or_false, Bool.true_or,
      Bool.false_and, Bool.and_false, beq_self_eq_true]
    rfl
  have hStkEq : Process.buildInitialStack img inputs =
      Process.buildInitialStack
        { entry := 0x10000#64, phdrVaddr := 0x10040#64, phent := 56, phnum := 2,
          segments := [], brkStart := 0x22000#64 } inputs := by
    unfold Process.buildInitialStack Process.buildInitialStackFor
    dsimp only [img]
  rcases madvFixtureStack_spec with ⟨sp, stackRegion, hStk, hSpLo, hSpHi, hStkStart, hStkPerm, hStkNonAnon, hStkEnd⟩
  have hInitStackMapped : Process.initialMappedStackBytes inputs sp.toNat = 4 * 4096 := by
    unfold Process.initialMappedStackBytes Process.INITIAL_STACK_EXPAND
    dsimp only [inputs]
    exact Nat.min_eq_left
      (Nat.le_trans (by decide : 4 * 4096 ≤ 131072)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _)))
  have hLoadOk : ∃ sInit : State,
      img.loadState inputs = .ok sInit ∧
      sInit.status = .Running ∧
      sInit.os.brkStart = 0x22000#64 ∧
      sInit.os.brk = 0x22000#64 ∧
      sInit.os.physMemAvail = 2 ^ 30 ∧
      sInit.os.rlimits = {} ∧
      sInit.os.initStackFloor = 0x3fc000 ∧
      sInit.os.isStackByte = (fun a => decide (0x400000 - 4 * 4096 ≤ a.toNat ∧ a.toNat < 0x400000)) ∧
      sInit.mem = ({ cells := Snapshot.loadCellAt [textSeg, dataSeg, stackRegion] } : Memory).mapZero
                    (BitVec.ofNat 64 (0x400000 - 4 * 4096)) (4 * 4096) := by
    unfold Process.ElfImage.loadState
    rw [hWf, hStkEq, hStk]
    simp only [inputs, img, hInitStackMapped,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_nil, bind, Except.bind, pure,
      Except.pure, List.cons_append, List.nil_append, Option.isSome_none]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hLoadOk with ⟨sInit, hLoad, hSt, hBs, hBrk, hPhys, hRlim, hFl, hIsStk, hMem⟩
  have hFit10 : 0x10000 + 4096 < 2 ^ 64 := by decide
  have hFit20 : 0x20000 + 8192 < 2 ^ 64 := by decide
  have hFitStk : (0x400000 - 4 * 4096) + 4 * 4096 < 2 ^ 64 := by decide
  have h10_le_20 : 0x10000 + 4096 ≤ 0x20000 := by decide
  have h20_le_22 : 0x20000 ≤ 0x22000 := by decide
  have h20_le_3fc : 0x20000 ≤ 0x3fc000 := by decide
  have h22_le_3fc : 0x22000 ≤ 0x3fc000 := by decide
  have hNotText : ∀ a : BitVec 64, 0x20000 ≤ a.toNat → ¬ ((a - 0x10000#64).toNat < 4096) := fun a h =>
    sub_ofNat_toNat_not_lt a 0x10000 4096 hFit10 (Or.inr (Nat.le_trans h10_le_20 h))
  have hNotData : ∀ a : BitVec 64, 0x22000 ≤ a.toNat → ¬ ((a - 0x20000#64).toNat < 8192) := fun a h =>
    sub_ofNat_toNat_not_lt a 0x20000 8192 hFit20 (Or.inr h)
  have hBaseData : ∀ (a : BitVec 64) (hlo : 0x20000 ≤ a.toNat) (hhi : a.toNat < 0x22000),
      Snapshot.loadCellAt [textSeg, dataSeg, stackRegion] a =
        some (some (Perm.rw, { lazyFree := false, anon := decide (0x21000 ≤ a.toNat) }),
          dataBytes[(a - 0x20000#64).toNat]'(by
            rw [hDataLen]; exact (sub_ofNat_toNat_lt_iff a 0x20000 8192 hFit20).mpr ⟨hlo, hhi⟩)) := by
    intro a hlo hhi
    have hnt : ¬ ((a - textSeg.start).toNat < textSeg.bytes.length) := by
      dsimp only [textSeg]; rw [hTextLen]; exact hNotText a hlo
    have hdt : (a - dataSeg.start).toNat < dataSeg.bytes.length := by
      dsimp only [dataSeg]; rw [hDataLen]; exact (sub_ofNat_toNat_lt_iff a 0x20000 8192 hFit20).mpr ⟨hlo, hhi⟩
    rw [loadCellAt_cons_skip _ _ _ hnt, loadCellAt_cons_hit _ _ _ hdt]
    dsimp only [dataSeg]
    rw [sub_20000_anon a hlo]
  refine ⟨sInit, hLoad, hSt, hBs, hBrk, hPhys, hRlim, hFl,
    fun m base len => touchesUnfaultedStack_of_floor sInit.os m base len hFl hIsStk, ?_, ?_, ?_, ?_⟩
  · intro a hlo hhi
    have hns : ¬ ((a - BitVec.ofNat 64 (0x400000 - 4 * 4096)).toNat < 4 * 4096) :=
      sub_ofNat_toNat_not_lt a (0x400000 - 4 * 4096) (4 * 4096) hFitStk (Or.inl (Nat.lt_of_lt_of_le hhi h22_le_3fc))
    have hcell : sInit.mem.cells a = Snapshot.loadCellAt [textSeg, dataSeg, stackRegion] a := by
      rw [hMem]; exact mapZero_cell_outside _ _ _ _ hns
    exact ⟨by unfold Mem.perm; rw [hcell, hBaseData a hlo hhi],
      by unfold Mem.isAnon; rw [hcell, hBaseData a hlo hhi]⟩
  · have hns : ¬ ((0x20000#64 - BitVec.ofNat 64 (0x400000 - 4 * 4096)).toNat < 4 * 4096) := by decide
    have hcell : sInit.mem.cells 0x20000#64 = Snapshot.loadCellAt [textSeg, dataSeg, stackRegion] 0x20000#64 := by
      rw [hMem]; exact mapZero_cell_outside _ _ _ _ hns
    unfold Mem.read8
    rw [hcell, hBaseData 0x20000#64 (by decide) (by decide)]
    have hidx : (0x20000#64 - 0x20000#64).toNat = 0 := rfl
    have hlt : 0 < dataBytes.length := by rw [hDataLen]; decide
    have heq := List.getElem?_eq_getElem hlt
    rw [hData0] at heq
    have hv : dataBytes[0]'hlt = 0x42#8 := Option.some.inj heq.symm
    dsimp only
    simp only [hidx]
    exact hv
  · intro a hlo hhi
    have hnt : ¬ ((a - textSeg.start).toNat < textSeg.bytes.length) := by
      dsimp only [textSeg]; rw [hTextLen]; exact hNotText a (Nat.le_trans h20_le_3fc hlo)
    have hnd : ¬ ((a - dataSeg.start).toNat < dataSeg.bytes.length) := by
      dsimp only [dataSeg]; rw [hDataLen]; exact hNotData a (Nat.le_trans h22_le_3fc hlo)
    have hsr : (a - BitVec.ofNat 64 (0x400000 - 4 * 4096)).toNat < 4 * 4096 :=
      (sub_ofNat_toNat_lt_iff a (0x400000 - 4 * 4096) (4 * 4096) hFitStk).mpr ⟨hlo, hhi⟩
    by_cases hsp : (a - stackRegion.start).toNat < stackRegion.bytes.length
    · have hbase : Snapshot.loadCellAt [textSeg, dataSeg, stackRegion] a =
          some (some (Perm.rw, { lazyFree := false, anon := true }), stackRegion.bytes[(a - stackRegion.start).toNat]'hsp) := by
        rw [loadCellAt_cons_skip _ _ _ hnt, loadCellAt_cons_skip _ _ _ hnd, loadCellAt_cons_hit _ _ _ hsp,
          hStkPerm, hStkNonAnon]
        simp only [Nat.not_lt_zero, ↓reduceIte]
      have hcell : sInit.mem.cells a = Snapshot.loadCellAt [textSeg, dataSeg, stackRegion] a := by
        rw [hMem]; dsimp only [Mem.mapZero]
        have hp : (Mem.perm ⟨Snapshot.loadCellAt [textSeg, dataSeg, stackRegion]⟩ a).mapped = true := by
          dsimp only [Mem.perm]; rw [hbase]; rfl
        rw [decide_eq_true hsr, hp]; rfl
      exact ⟨by unfold Mem.perm; rw [hcell, hbase], by unfold Mem.isAnon; rw [hcell, hbase]⟩
    · have hbase : Snapshot.loadCellAt [textSeg, dataSeg, stackRegion] a = none := by
        rw [loadCellAt_cons_skip _ _ _ hnt, loadCellAt_cons_skip _ _ _ hnd, loadCellAt_cons_skip _ _ _ hsp]; rfl
      have hcell : sInit.mem.cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
        rw [hMem]; dsimp only [Mem.mapZero]
        have hp : (Mem.perm ⟨Snapshot.loadCellAt [textSeg, dataSeg, stackRegion]⟩ a).mapped = false := by
          dsimp only [Mem.perm]; rw [hbase]; rfl
        rw [decide_eq_true hsr, hp]; rfl
      exact ⟨by unfold Mem.perm; rw [hcell], by unfold Mem.isAnon; rw [hcell]; rfl⟩
  · intro a hlo hdisj
    have hnt : ¬ ((a - textSeg.start).toNat < textSeg.bytes.length) := by
      dsimp only [textSeg]; rw [hTextLen]; exact hNotText a (Nat.le_trans h20_le_22 hlo)
    have hnd : ¬ ((a - dataSeg.start).toNat < dataSeg.bytes.length) := by
      dsimp only [dataSeg]; rw [hDataLen]; exact hNotData a hlo
    have hnk : ¬ ((a - stackRegion.start).toNat < stackRegion.bytes.length) := by
      rw [sub_toNat_lt_iff a stackRegion.start stackRegion.bytes.length (by rw [hStkStart, hStkEnd]; decide)]
      rw [hStkStart, hStkEnd]
      intro ⟨h1, h2⟩
      rcases hdisj with hlt | hge
      · exact Nat.not_lt_of_ge h1 (Nat.lt_of_lt_of_le hlt (Nat.le_trans (by decide) hSpLo))
      · exact Nat.not_lt_of_ge hge h2
    have hns : ¬ ((a - BitVec.ofNat 64 (0x400000 - 4 * 4096)).toNat < 4 * 4096) :=
      sub_ofNat_toNat_not_lt a (0x400000 - 4 * 4096) (4 * 4096) hFitStk hdisj
    have hbase : Snapshot.loadCellAt [textSeg, dataSeg, stackRegion] a = none := by
      rw [loadCellAt_cons_skip _ _ _ hnt, loadCellAt_cons_skip _ _ _ hnd, loadCellAt_cons_skip _ _ _ hnk]; rfl
    have hcell : sInit.mem.cells a = none := by
      rw [hMem, mapZero_cell_outside _ _ _ _ hns]; exact hbase
    unfold Mem.perm; rw [hcell]

private theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem bool_and4 {a b c d : Bool}
    (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true) :
    (((a && b) && c) && d) = true := by
  rw [ha, hb, hc, hd]; rfl

private theorem beq_true_of_eq {α : Type} [BEq α] {x y : α} (h : x = y) (hy : (y == y) = true) :
    (x == y) = true := h ▸ hy

/-- Kernel-checked proof that all 23 assertions in `checkMadvAnonVsFileBacked` hold. -/
theorem checkMadvAnonVsFileBacked_eq_true : checkMadvAnonVsFileBacked = true := by
  delta checkMadvAnonVsFileBacked
  extract_lets dataSeg textSeg img inputs callMadv dataVa bssVa stackVa brkVa
  rcases madvFixtureLoad_spec
      (List.replicate 4096 0#8)
      (0x42#8 :: List.replicate 4095 0#8 ++ (0x55#8 :: List.replicate 4095 0#8))
      List.length_replicate
      (by simp only [List.length_cons, List.length_append, List.length_replicate])
      (by simp only [List.cons_append, List.getElem?_cons_zero]) with
    ⟨sInit, hLoad, hInitStatus, hBrkStart, hBrkCur, hPhysAvail, hRlimits, hFloor,
     hNoStkAll, hInitData, hInitRead0, hInitStack, hInitUnmapped⟩
  have hLoad' : img.loadState inputs = .ok sInit := hLoad
  rw [hLoad']
  dsimp -zeta only
  extract_lets sDataFree sDataDont sDataNorm sDataWipe sMixedWipe sDataKeep
    sBssFree sBssDont sBssWipe sStkWipe sBrk sBrkWipe
    sMm mmVa sMmSeed sMmBad1 sMmBadUnaligned sMmBadLen0 sMmBadUnmap sMmBadFrozen
    sMmWipe sMmKeep
  have hpa4k : pageAlignUp (4096#64).toNat = 4096 := rfl
  have hpa8k : pageAlignUp (8192#64).toNat = 8192 := rfl
  have hLen4k : 0 < (4096#64).toNat := by decide
  have hAl20 : (0x20000#64).toNat % PAGE_SIZE = 0 := rfl
  have hFit20 : (0x20000#64).toNat + 4096 ≤ 2 ^ 48 := by decide
  have hAl21 : (0x21000#64).toNat % PAGE_SIZE = 0 := rfl
  have hFit21 : (0x21000#64).toNat + 4096 ≤ 2 ^ 48 := by decide
  have hFit64_21 : 0x21000 + 4096 < 2 ^ 64 := by decide
  have hFit64_22 : 0x22000 + 4096 < 2 ^ 64 := by decide
  have hFit64_mm : 0x600000000000 + 4096 < 2 ^ 64 := by decide
  have h20_le_21 : 0x20000 ≤ 0x21000 := by decide
  -- Initial range properties on `sInit.mem`
  have ⟨hData4kFrz, hData4kMap⟩ := allPerm_rw_of_range sInit.mem 0x20000#64 0x20000 4096 rfl (by decide)
    fun a hlo hhi => (hInitData a hlo (Nat.lt_trans hhi (by decide))).1
  have hDataAnonF : sInit.mem.isAnon dataVa = false := by
    rw [(hInitData 0x20000#64 (by decide) (by decide)).2]; rfl
  have hData4kNotAnon : sInit.mem.allAnon 0x20000#64 4096 = false :=
    allAnon_eq_false_of_head _ _ _ (by decide) hDataAnonF
  have ⟨hData8kFrz, hData8kMap⟩ := allPerm_rw_of_range sInit.mem 0x20000#64 0x20000 8192 rfl (by decide)
    fun a hlo hhi => (hInitData a hlo hhi).1
  have hData8kNotAnon : sInit.mem.allAnon 0x20000#64 8192 = false :=
    allAnon_eq_false_of_head _ _ _ (by decide) hDataAnonF
  have ⟨hBss4kFrz, hBss4kMap⟩ := allPerm_rw_of_range sInit.mem 0x21000#64 0x21000 4096 rfl hFit64_21
    fun a hlo hhi => (hInitData a (Nat.le_trans h20_le_21 hlo) hhi).1
  have hBss4kAnon : sInit.mem.allAnon 0x21000#64 4096 = true :=
    allAnon_of_range sInit.mem 0x21000#64 0x21000 4096 rfl hFit64_21 fun a hlo hhi => by
      rw [(hInitData a (Nat.le_trans h20_le_21 hlo) hhi).2, decide_eq_true hlo]
  have hBssAnonT : sInit.mem.isAnon bssVa = true := by
    rw [(hInitData 0x21000#64 (by decide) (by decide)).2]; rfl
  have hFit64_stk : 0x3ff000 + 4096 < 2 ^ 64 := by decide
  have h3fc_le_3ff : 0x3fc000 ≤ 0x3ff000 := by decide
  have ⟨hStk4kFrz, hStk4kMap⟩ := allPerm_rw_of_range sInit.mem 0x3ff000#64 0x3ff000 4096 rfl hFit64_stk
    fun a hlo hhi => (hInitStack a (Nat.le_trans h3fc_le_3ff hlo) hhi).1
  have hStk4kAnon : sInit.mem.allAnon 0x3ff000#64 4096 = true :=
    allAnon_of_range sInit.mem 0x3ff000#64 0x3ff000 4096 rfl hFit64_stk fun a hlo hhi =>
      (hInitStack a (Nat.le_trans h3fc_le_3ff hlo) hhi).2
  -- File-backed `.data` and mixed `.data` + `.bss`
  have hDataFreeSt : sDataFree.status = .Exception "madvise on non-anonymous memory" :=
    (callMadv_free sInit 0x20000#64 4096#64 4096 hpa4k hAl20 hLen4k hFit20
      hData4kFrz hData4kMap (hNoStkAll _ _ _)).1 hData4kNotAnon
  have hDataDontSt : sDataDont.status = .Exception "madvise on non-anonymous memory" :=
    (callMadv_dontneed sInit 0x20000#64 4096#64 4096 hpa4k hAl20 hLen4k hFit20
      hData4kFrz hData4kMap (hNoStkAll _ _ _)).1 hData4kNotAnon
  have hDataNormAll := callMadv_normal sInit 0x20000#64 4096#64 4096 hpa4k
    hAl20 hLen4k hFit20 hData4kFrz hData4kMap (hNoStkAll _ _ _)
  have hDataWipeAll := (callMadv_wipeonfork sInit 0x20000#64 4096#64 4096 hpa4k
    hAl20 hLen4k hFit20 hData4kFrz hData4kMap (hNoStkAll _ _ _)).2 hData4kNotAnon
  have hMixedWipeAll := (callMadv_wipeonfork sInit 0x20000#64 8192#64 8192 hpa8k
    hAl20 (by decide) (by decide) hData8kFrz hData8kMap (hNoStkAll _ _ _)).2 hData8kNotAnon
  have hDataKeepAll := callMadv_keeponfork sInit 0x20000#64 4096#64 4096 hpa4k
    hAl20 hLen4k hFit20 hData4kFrz hData4kMap (hNoStkAll _ _ _)
  -- Anonymous `.bss` and stack
  have hBssFreeAll := (callMadv_free sInit 0x21000#64 4096#64 4096 hpa4k
    hAl21 hLen4k hFit21 hBss4kFrz hBss4kMap (hNoStkAll _ _ _)).2 hBss4kAnon
  have hBssFreeSt : sBssFree.status = .Running := hBssFreeAll.1.trans hInitStatus
  have hBssFreeMemEq : sBssFree.mem = sInit.mem.madvFreeNonFrozen 0x21000#64 4096 := hBssFreeAll.2.1
  have hBssFreeOsEq : sBssFree.os = sInit.os := hBssFreeAll.2.2
  have hBssFreeMem : ∀ a : BitVec 64, 0x21000 ≤ a.toNat → a.toNat < 0x22000 →
      sBssFree.mem.perm a = some Perm.rw ∧
      sBssFree.mem.isAnon a = true ∧
      sBssFree.mem.isLazyFree a = true := fun a hlo hhi => by
    rw [hBssFreeMemEq]
    exact madvFreeNonFrozen_rw_spec sInit.mem 0x21000#64 0x21000 4096 a rfl hFit64_21 hlo hhi
      (hInitData a (Nat.le_trans h20_le_21 hlo) hhi).1
      (by rw [(hInitData a (Nat.le_trans h20_le_21 hlo) hhi).2, decide_eq_true hlo])
  have ⟨hBssFreeFrz, hBssFreeMap⟩ := allPerm_rw_of_range sBssFree.mem 0x21000#64 0x21000 4096 rfl hFit64_21
    fun a hlo hhi => (hBssFreeMem a hlo hhi).1
  have hBssFreeAnon : sBssFree.mem.allAnon 0x21000#64 4096 = true :=
    allAnon_of_range sBssFree.mem 0x21000#64 0x21000 4096 rfl hFit64_21
      fun a hlo hhi => (hBssFreeMem a hlo hhi).2.1
  have hBssDontAll := (callMadv_dontneed sBssFree 0x21000#64 4096#64 4096 hpa4k
    hAl21 hLen4k hFit21 hBssFreeFrz hBssFreeMap
    (by rw [hBssFreeOsEq]; exact hNoStkAll _ _ _)).2 hBssFreeAnon
  have hBssLo : 0x21000 ≤ (0x21000#64).toNat := by decide
  have hBssHi : (0x21000#64).toNat < 0x22000 := by decide
  have hBssFreeLazy : sBssFree.mem.isLazyFree bssVa = true :=
    (hBssFreeMem 0x21000#64 hBssLo hBssHi).2.2
  have hBssDontLazy : sBssDont.mem.isLazyFree bssVa = false := by
    change sBssDont.mem.isLazyFree 0x21000#64 = false
    rw [hBssDontAll.2]
    exact zeroNonFrozen_rw_not_lazyFree sBssFree.mem 0x21000#64 0x21000 4096 0x21000#64 rfl
      hFit64_21 hBssLo hBssHi (hBssFreeMem 0x21000#64 hBssLo hBssHi).1
  have hBssWipeAll := (callMadv_wipeonfork sInit 0x21000#64 4096#64 4096 hpa4k
    hAl21 hLen4k hFit21 hBss4kFrz hBss4kMap (hNoStkAll _ _ _)).1 hBss4kAnon
  have hStkWipeAll := (callMadv_wipeonfork sInit 0x3ff000#64 4096#64 4096 hpa4k
    rfl hLen4k (by decide) hStk4kFrz hStk4kMap (hNoStkAll _ _ _)).1 hStk4kAnon
  -- `brk` page
  have hBrkCanMap : sInit.mem.canMap (BitVec.ofNat 64 0x22000) (4096 + AsmCore.BRK_GUARD_GAP) = true :=
    canMap_of_range sInit.mem (BitVec.ofNat 64 0x22000) 0x22000 (4096 + AsmCore.BRK_GUARD_GAP) rfl (by decide)
      fun a hlo hhi => hInitUnmapped a hlo (Or.inl (Nat.lt_trans hhi (by decide)))
  have hChkRlim : sInit.os.checkBrkDataRlimit 0x23000#64 = false := by
    unfold AsmCore.LinuxOsState.checkBrkDataRlimit; rw [hRlimits]
  have hAsRlim : ∀ n, sInit.os.rlimitAsExceeded n = false := fun n => by
    unfold AsmCore.LinuxOsState.rlimitAsExceeded; rw [hRlimits]
  have hDaRlim : ∀ n, sInit.os.rlimitDataExceeded n = false := fun n => by
    unfold AsmCore.LinuxOsState.rlimitDataExceeded; rw [hRlimits]
  have hBrkAll := execBrk_grow sInit 0x23000#64 0x22000 0x23000 4096
    (by rw [hBrkStart]; rfl) hChkRlim (by rw [hBrkCur]; rfl)
    rfl rfl (by decide) rfl (by decide) hBrkCanMap (hAsRlim _) (hDaRlim _)
    (by rw [hPhysAvail]; decide)
  have hBrkSt : sBrk.status = .Running := hBrkAll.1.trans hInitStatus
  have hBrkMemEq : sBrk.mem = sInit.mem.mapZero (BitVec.ofNat 64 0x22000) 4096 := hBrkAll.2.1
  have hBrkOsEq := hBrkAll.2.2
  have hBrkMem : ∀ a : BitVec 64, 0x22000 ≤ a.toNat → a.toNat < 0x23000 →
      sBrk.mem.perm a = some Perm.rw ∧ sBrk.mem.isAnon a = true := fun a hlo hhi => by
    rw [hBrkMemEq]
    exact mapZero_fresh_spec sInit.mem (BitVec.ofNat 64 0x22000) 0x22000 4096 a rfl hFit64_22 hlo hhi
      (hInitUnmapped a hlo (Or.inl (Nat.lt_trans hhi (by decide))))
  have ⟨hBrkFrz, hBrkMap⟩ := allPerm_rw_of_range sBrk.mem 0x22000#64 0x22000 4096 rfl hFit64_22
    fun a hlo hhi => (hBrkMem a hlo hhi).1
  have hBrkAnon : sBrk.mem.allAnon 0x22000#64 4096 = true :=
    allAnon_of_range sBrk.mem 0x22000#64 0x22000 4096 rfl hFit64_22 fun a hlo hhi => (hBrkMem a hlo hhi).2
  have hBrkNoStk : sBrk.os.touchesUnfaultedStack sBrk.mem 0x22000#64 4096 = false := by
    rw [hBrkOsEq]
    exact touchesUnfaultedStack_clearStackRange_page _ sBrk.mem 0x22000#64 0x22000 rfl hFit64_22 (by
      change 0x22000 + 4096 ≤ sInit.os.initStackFloor; rw [hFloor]; decide)
  have hBrkWipeAll := (callMadv_wipeonfork sBrk 0x22000#64 4096#64 4096 hpa4k
    rfl hLen4k (by decide) hBrkFrz hBrkMap hBrkNoStk).1 hBrkAnon
  -- Anonymous `mmap` page, invalid-advice checks, `MADV_WIPEONFORK`, `MADV_KEEPONFORK`
  have hMmAll := execMmapAt_rw sInit 0x600000000000#64 4096 (hAsRlim _) (hDaRlim _)
    (by rw [hPhysAvail]; decide)
  have hMmSeedSt : sMmSeed.status = .Running := hMmAll.1.trans hInitStatus
  have hMmVa : mmVa = 0x600000000000#64 := hMmAll.2.1
  have hMmSeedMemEq : sMmSeed.mem = (sInit.mem.mapZero 0x600000000000#64 4096).write8 0x600000000000#64 0x77#8 := by
    change sMm.mem.write8 mmVa 0x77#8 = _
    rw [hMmAll.2.2.1, hMmVa]
  have hMmSeedOsEq : sMmSeed.os =
      (((sInit.os.setPhysMemAvail (sInit.os.physMemAvail + 0 - 4096)).setVmAccounting
        (sInit.os.totalVm + 4096 - 0) (sInit.os.dataVm + 4096 - 0)).clearStackRange 0x600000000000#64 4096) :=
    hMmAll.2.2.2
  have hMmSeedMem : ∀ a : BitVec 64, 0x600000000000 ≤ a.toNat → a.toNat < 0x600000001000 →
      sMmSeed.mem.perm a = some Perm.rw ∧ sMmSeed.mem.isAnon a = true := fun a hlo hhi => by
    rw [hMmSeedMemEq]
    have hm := mapZero_fresh_spec sInit.mem 0x600000000000#64 0x600000000000 4096 a rfl hFit64_mm hlo hhi
      (hInitUnmapped a (Nat.le_trans (by decide) hlo) (Or.inr (Nat.le_trans (by decide) hlo)))
    have hw := write8_perm_anon (sInit.mem.mapZero 0x600000000000#64 4096) 0x600000000000#64 a 0x77#8
    exact ⟨hw.1.trans hm.1, hw.2.trans hm.2⟩
  have ⟨hMmSeedFrz, hMmSeedMap⟩ := allPerm_rw_of_range sMmSeed.mem mmVa 0x600000000000 4096 hMmVa hFit64_mm
    fun a hlo hhi => (hMmSeedMem a hlo hhi).1
  have hMmSeedAnon : sMmSeed.mem.allAnon mmVa 4096 = true :=
    allAnon_of_range sMmSeed.mem mmVa 0x600000000000 4096 hMmVa hFit64_mm
      fun a hlo hhi => (hMmSeedMem a hlo hhi).2
  have hMmSeedNoStk : sMmSeed.os.touchesUnfaultedStack sMmSeed.mem mmVa 4096 = false :=
    touchesUnfaultedStack_eq_false_of_ge sMmSeed.os sMmSeed.mem mmVa 4096 (by
      rw [hMmSeedOsEq, initStackFloor_mmapOs, hFloor, hMmVa]; decide)
  have hMmAl : mmVa.toNat % PAGE_SIZE = 0 := by rw [hMmVa]; rfl
  have hMmFit : mmVa.toNat + 4096 ≤ 2 ^ 48 := by rw [hMmVa]; decide
  have hMmWipeAll := (callMadv_wipeonfork sMmSeed mmVa 4096#64 4096 hpa4k
    hMmAl hLen4k hMmFit hMmSeedFrz hMmSeedMap hMmSeedNoStk).1 hMmSeedAnon
  have hMmWipeSt : sMmWipe.status = .Running := hMmWipeAll.1.trans hMmSeedSt
  have hMmWipeMem : sMmWipe.mem = sMmSeed.mem := hMmWipeAll.2.2.1
  have hMmWipeOs : sMmWipe.os = sMmSeed.os := hMmWipeAll.2.2.2
  have hMmKeepAll := callMadv_keeponfork sMmWipe mmVa 4096#64 4096 hpa4k
    hMmAl hLen4k hMmFit
    (by rw [hMmWipeMem]; exact hMmSeedFrz)
    (by rw [hMmWipeMem]; exact hMmSeedMap)
    (by rw [hMmWipeOs, hMmWipeMem]; exact hMmSeedNoStk)
  have hMmSeedRead : sMmSeed.mem.read8 mmVa = 0x77#8 := by
    rw [hMmSeedMemEq, hMmVa]; exact write8_read8_self _ _ _
  have hBad1 := callMadv_invalid_neg1 sMmSeed mmVa 4096#64
  have hBadUnal := callMadv_invalid_neg1 sMmSeed (mmVa + 1#64) 4096#64
  have hBadLen0 := callMadv_invalid_neg1 sMmSeed mmVa 0#64
  have hBadUnmap := callMadv_invalid_neg1 sMmSeed 0x90000#64 4096#64
  have hBadFrz := callMadv_invalid_neg1 sMmSeed 0x10000#64 4096#64
  -- Discharge all 23 boolean assertions without unfolding `State` or quadratic `rw` chains
  refine bool_and4 (bool_and4 (bool_and4 (bool_and4 (bool_and4
    (bool_and4 (bool_and4 (bool_and4 (bool_and4 (bool_and4 (bool_and4 (bool_and4
    (bool_and_intro (bool_and_intro
      (beq_true_of_eq hDataAnonF rfl)
      (beq_true_of_eq hDataFreeSt rfl))
      (beq_true_of_eq hDataDontSt rfl))
    (beq_true_of_eq (hDataNormAll.1.trans hInitStatus) rfl)
    (beq_true_of_eq hDataNormAll.2 rfl)
    (beq_true_of_eq (hDataWipeAll.1.trans hInitStatus) rfl))
    (beq_true_of_eq hDataWipeAll.2 rfl)
    (beq_true_of_eq (hMixedWipeAll.1.trans hInitStatus) rfl)
    (beq_true_of_eq hMixedWipeAll.2 rfl))
    (beq_true_of_eq (hDataKeepAll.1.trans hInitStatus) rfl)
    (beq_true_of_eq hDataKeepAll.2.1 rfl)
    (beq_true_of_eq ((congrArg (fun m => m.read8 dataVa) hDataKeepAll.2.2).trans hInitRead0) rfl))
    (beq_true_of_eq hBssAnonT rfl)
    (beq_true_of_eq hBssFreeSt rfl)
    (beq_true_of_eq hBssFreeLazy rfl))
    (beq_true_of_eq (hBssDontAll.1.trans hBssFreeSt) rfl)
    (beq_true_of_eq hBssDontLazy rfl)
    (beq_true_of_eq (hBssWipeAll.1.trans hInitStatus) rfl))
    (beq_true_of_eq hBssWipeAll.2.1 rfl)
    (beq_true_of_eq (hStkWipeAll.1.trans hInitStatus) rfl)
    (beq_true_of_eq hStkWipeAll.2.1 rfl))
    (beq_true_of_eq (hBrkWipeAll.1.trans hBrkSt) rfl)
    (beq_true_of_eq hBrkWipeAll.2.1 rfl)
    (beq_true_of_eq (hBad1.1.trans hMmSeedSt) rfl))
    (beq_true_of_eq hBad1.2 rfl)
    (beq_true_of_eq (hBadUnal.1.trans hMmSeedSt) rfl)
    (beq_true_of_eq hBadUnal.2 rfl))
    (beq_true_of_eq (hBadLen0.1.trans hMmSeedSt) rfl)
    (beq_true_of_eq hBadLen0.2 rfl)
    (beq_true_of_eq (hBadUnmap.1.trans hMmSeedSt) rfl))
    (beq_true_of_eq hBadUnmap.2 rfl)
    (beq_true_of_eq (hBadFrz.1.trans hMmSeedSt) rfl)
    (beq_true_of_eq hBadFrz.2 rfl))
    (beq_true_of_eq hMmWipeSt rfl)
    (beq_true_of_eq hMmWipeAll.2.1 rfl)
    (beq_true_of_eq ((congrArg (fun m => m.read8 mmVa) hMmWipeMem).trans hMmSeedRead) rfl))
    (beq_true_of_eq (hMmKeepAll.1.trans hMmWipeSt) rfl)
    (beq_true_of_eq hMmKeepAll.2.1 rfl)
    (beq_true_of_eq ((congrArg (fun m => m.read8 mmVa) (hMmKeepAll.2.2.trans hMmWipeMem)).trans hMmSeedRead) rfl)

end Testing.MadvFree
