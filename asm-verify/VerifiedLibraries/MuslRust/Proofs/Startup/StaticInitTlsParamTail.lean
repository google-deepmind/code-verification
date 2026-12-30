/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitTp
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsTail
public import VerifiedLibraries.MuslRust.Proofs.V4.StaticInitTlsV4
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers

/-!
# Parameterized MuslRust `static_init_tls` Specs & Block 13–19 Setup (`StaticInitTlsParamTail`)

Defines the parameterized `__libc` TLS byte transformers (`staticInitTlsLibcSetupParam`,
`staticInitTlsLibcOutParam`), the three parameterized `AbiSpec`s (`staticInitTlsSmallParamSpec`,
`staticInitTlsMmapBoundedSpec`, `staticInitTlsMmapOomSpec`), and the V4 Block `13 → 14 → 15 → (19 | 16)`
setup proof `static_init_tls_setup_param_at_blk13` over `init_tls_setup_split_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4
open StaticInitTlsInternal

public section

/-- `struct __libc` byte image after parameterized `static_init_tls` writes
    `tls_head = mainTlsAddr` (`+0x10`), `tls_cnt = 1` (`+0x28`), and
    `(tls_size = totSize, tls_align = align)` (`+0x18..+0x28`). -/
def staticInitTlsLibcSetupParam (mainTlsAddr : BitVec 64) (totSize align : Nat)
    (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr))
      0x28 (leBytes64 1#64))
    0x18 (leBytes64 (BitVec.ofNat 64 totSize) ++ leBytes64 (BitVec.ofNat 64 align))

/-- `struct __libc` byte image after parameterized `static_init_tls` + `__init_tp`
    (`can_do_threads = 1` at `+0x0`). -/
def staticInitTlsLibcOutParam (mainTlsAddr : BitVec 64) (totSize align : Nat)
    (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0 [1#8]

theorem staticInitTlsLibcOutParam_def (mainTlsAddr : BitVec 64) (totSize align : Nat)
    (libcBs : List (BitVec 8)) :
    staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs =
      AtomSep.Pure.writeSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0 [1#8] := by
  unfold staticInitTlsLibcOutParam
  rfl

theorem staticInitTlsLibcSetupParam_length (mainTlsAddr : BitVec 64) (totSize align : Nat)
    {libcBs : List (BitVec 8)} (hlen : libcBs.length = libcAtom.size) :
    (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs).length = libcAtom.size := by
  unfold staticInitTlsLibcSetupParam
  have hcsz : libcAtom.size = 104 := rfl
  have h1 : (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [hlen, hcsz, AtomSep.Pure.leBytes64_length]; decide), hlen, hcsz]
  have h2 :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)) 0x28 (leBytes64 1#64)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, AtomSep.Pure.leBytes64_length]; decide), h1]
  rw [AtomSep.Pure.writeSlice_length
    (by rw [h2, List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide), h2, hcsz]

theorem staticInitTlsLibcOutParam_length (mainTlsAddr : BitVec 64) (totSize align : Nat)
    {libcBs : List (BitVec 8)} (hlen : libcBs.length = libcAtom.size) :
    (staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs).length = libcAtom.size := by
  unfold staticInitTlsLibcOutParam
  have hs := staticInitTlsLibcSetupParam_length mainTlsAddr totSize align hlen
  have hcsz : libcAtom.size = 104 := rfl
  rw [AtomSep.Pure.writeSlice_length (by rw [hs, hcsz]; decide), hs]

/-- Fields `+0x02..+0x04` (`secure`, `need_locks`), `+0x08..+0x10` (`auxv`), and `+0x30..+0x38`
    (`page_size`) of `__libc` are preserved untouched across parameterized `static_init_tls`. -/
theorem staticInitTlsLibcOutParam_disjoint_slices (mainTlsAddr : BitVec 64) (totSize align : Nat)
    {libcBs : List (BitVec 8)} (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs) 2 2 =
      AtomSep.Pure.readSlice libcBs 2 2 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs) 8 8 =
      AtomSep.Pure.readSlice libcBs 8 8 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs) 0x30 8 =
      AtomSep.Pure.readSlice libcBs 0x30 8 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 (BitVec.ofNat 64 totSize) ++ leBytes64 (BitVec.ofNat 64 align))
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hs3 : s3.length = 104 := staticInitTlsLibcSetupParam_length mainTlsAddr totSize align hlen
  have hp16 : (leBytes64 (BitVec.ofNat 64 totSize) ++ leBytes64 (BitVec.ofNat 64 align)).length = 16 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  unfold staticInitTlsLibcOutParam staticInitTlsLibcSetupParam
  change AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 2 2 = _ ∧
    AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 8 8 = _ ∧
    AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 0x30 8 = _
  refine ⟨?_, ?_, ?_⟩
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]

theorem staticInitTlsLibcSetupParam_slices (mainTlsAddr : BitVec 64) (totSize align : Nat)
    {libcBs : List (BitVec 8)} (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0x10 16 =
      leBytes64 mainTlsAddr ++ leBytes64 (BitVec.ofNat 64 totSize) ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0x20 8 =
      leBytes64 (BitVec.ofNat 64 align) ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0x28 8 =
      leBytes64 1#64 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let p16 := leBytes64 (BitVec.ofNat 64 totSize) ++ leBytes64 (BitVec.ofNat 64 align)
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hp16 : p16.length = 16 := by
    dsimp only [p16]; rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  have h_r18_16 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 16 = p16 := by
    simpa only [hp16] using AtomSep.Pure.readSlice_writeSlice_same (bs := s2) (off := 0x18) (patch := p16)
      (by rw [hs2, hp16]; decide)
  have h_r18_8 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 8 =
      leBytes64 (BitVec.ofNat 64 totSize) := by
    have ht : (AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 16).take 8 =
        AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 8 := by
      unfold AtomSep.Pure.readSlice; rw [List.take_take]; rfl
    rw [← ht, h_r18_16]; dsimp only [p16]
    exact List.take_left' (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 totSize))
  have h_r20_8 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x20 8 =
      leBytes64 (BitVec.ofNat 64 align) := by
    have hd : (AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 16).drop 8 =
        AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x20 8 := by
      unfold AtomSep.Pure.readSlice; rw [List.drop_take, List.drop_drop]
    rw [← hd, h_r18_16]; dsimp only [p16]
    exact List.drop_left' (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 totSize))
  have h_r10_8 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x10 8 =
      leBytes64 mainTlsAddr := by
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide)
        (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]
    simpa only [AtomSep.Pure.leBytes64_length] using
      AtomSep.Pure.readSlice_writeSlice_same (bs := libcBs) (off := 0x10) (patch := leBytes64 mainTlsAddr)
        (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide)
  have h_r28_8 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x28 8 = leBytes64 1#64 := by
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]
    simpa only [AtomSep.Pure.leBytes64_length] using
      AtomSep.Pure.readSlice_writeSlice_same (bs := s1) (off := 0x28) (patch := leBytes64 1#64)
        (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide)
  have h_r10_16 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x10 16 =
      leBytes64 mainTlsAddr ++ leBytes64 (BitVec.ofNat 64 totSize) := by
    have hsp : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x10 16 =
        AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x10 8 ++
        AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 8 := by
      unfold AtomSep.Pure.readSlice
      rw [← List.take_append_drop 8 ((AtomSep.Pure.writeSlice s2 0x18 p16).drop 0x10 |>.take 16),
          List.take_take, List.drop_take, List.drop_drop]
      rfl
    rw [hsp, h_r10_8, h_r18_8]
  exact ⟨h_r10_16, h_r20_8, h_r28_8⟩

/-- AAPCS64 contract for parameterized `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`)
    on any small `PT_TLS` segment (`totSize ≤ 0x150 = 336`, using `builtin_tls`). -/
@[expose] def staticInitTlsSmallParamSpec (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    ⌜48 ≤ auxBytes.length ∧
      rb.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
      word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum.toNat ∧
      phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      tlsIdx < phnum.toNat ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ memsz ∧
      memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      totSize ≤ Pure.builtinTlsBytes ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    BssDataAtomInit main_tlsAtom pl ∗
    BssDataAtomInit builtin_tlsAtom pl ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  post := fun rb _ =>
    let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
    let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let tp := Pure.copyTlsTp align (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % align = 0 ∧
      tp.toNat % 8 = 0 ∧
      tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full
      (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames staticInitTlsSmallParamSpec

/-- AAPCS64 contract for large-`PT_TLS` `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`)
    on any `PT_TLS` segment with `totSize > 0x150 = 336`, taking musl's inline `SYS_mmap` slow path
    in bounded VA/RAM mode (consuming `physMem (Arm64.pageAlignUp totSize) ∗ vaSlotsAt vg 2`). -/
@[expose] def staticInitTlsMmapBoundedSpec (vg : VaGranularity) (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
    ⌜48 ≤ auxBytes.length ∧
      rb.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
      word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum.toNat ∧
      phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      tlsIdx < phnum.toNat ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ memsz ∧
      memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      Pure.builtinTlsBytes < totSize ∧
      pgLen ≤ vg.slotBytes ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    BssDataAtomInit main_tlsAtom pl ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp ∗
    physMem pgLen ∗
    vaSlotsAt vg 2
  post := fun rb _ =>
    let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
    let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
    ∃ₛ mem : BitVec 64,
      let tp := Pure.copyTlsTp align mem
      ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧
        mem.toNat % PAGE_SIZE = 0 ∧
        mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
        tp.toNat % align = 0 ∧
        tp.toNat % 8 = 0 ∧
        tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
      tpidrOwn .discarded tp ∗
      ErrnoOwn ∗
      ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
      anonRange mem pgLen ∗
      ptsTo rb.x0 auxDq auxBytes ∗
      ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo tdataVaddr tdataDq tdataBytes ∗
      (∃ₛ stackSzOut,
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__libc") .full
        (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
      ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames staticInitTlsMmapBoundedSpec

/-- AAPCS64 contract for large-`PT_TLS` `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`)
    in `.oomAllowed` mode: mints the needed `physMem` and `vaSlots 2` on the fly and preserves
    `oomAllowed ∗ vaSlots 1` untouched. -/
@[expose] def staticInitTlsMmapOomSpec (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
    ⌜48 ≤ auxBytes.length ∧
      rb.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
      word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum.toNat ∧
      phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      tlsIdx < phnum.toNat ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ memsz ∧
      memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      Pure.builtinTlsBytes < totSize ∧
      pgLen ≤ 2 ^ 36 ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    BssDataAtomInit main_tlsAtom pl ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp ∗
    oomAllowed ∗
    vaSlots 1
  post := fun rb _ =>
    let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
    let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
    oomAllowed ∗
    vaSlots 1 ∗
    ∃ₛ mem : BitVec 64,
      let tp := Pure.copyTlsTp align mem
      ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧
        mem.toNat % PAGE_SIZE = 0 ∧
        mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
        tp.toNat % align = 0 ∧
        tp.toNat % 8 = 0 ∧
        tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
      tpidrOwn .discarded tp ∗
      ErrnoOwn ∗
      ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
      anonRange mem pgLen ∗
      ptsTo rb.x0 auxDq auxBytes ∗
      ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo tdataVaddr tdataDq tdataBytes ∗
      (∃ₛ stackSzOut,
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__libc") .full
        (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
      ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames staticInitTlsMmapOomSpec

end -- public section

private theorem bv_page_lo12_add (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  have h := AtomSep.Pure.pageOf_add_lo12Of x
  simpa [Arm64.Obj.pageOf, Arm64.Obj.lo12Of] using h

private theorem writeSlice_adj {bs b1 b2 : List (BitVec 8)} {off : Nat}
    (hbnd : off + b1.length + b2.length ≤ bs.length) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs off b1) (off + b1.length) b2 =
      AtomSep.Pure.writeSlice bs off (b1 ++ b2) := by
  unfold AtomSep.Pure.writeSlice
  have hEq : (bs.take off ++ b1).length = off + b1.length := by
    simp only [List.length_append, List.length_take]; omega
  have htake : (bs.take off ++ b1 ++ bs.drop (off + b1.length)).take (off + b1.length) =
      bs.take off ++ b1 :=
    List.take_left' hEq
  have hdrop : (bs.take off ++ b1 ++ bs.drop (off + b1.length)).drop (off + b1.length + b2.length) =
      bs.drop (off + (b1 ++ b2).length) := by
    rw [List.drop_append, hEq, List.drop_eq_nil_of_le (by rw [hEq]; omega), List.nil_append,
        List.drop_drop, List.length_append]
    congr 1; omega
  rw [htake, hdrop]
  simp only [List.append_assoc]

private theorem writeSlices_mainTlsParam_eq (tdataVaddr : BitVec 64)
    (filesz modSize align modOff : Nat) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 (leBytes64 tdataVaddr))
            16 (leBytes64 (BitVec.ofNat 64 filesz)))
          32 (leBytes64 (BitVec.ofNat 64 align)))
        24 (leBytes64 (BitVec.ofNat 64 modSize)))
      40 (leBytes64 (BitVec.ofNat 64 modOff)) =
    mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff := by
  have hlen : ∀ (v : BitVec 64), (leBytes64 v).length = 8 := AtomSep.Pure.leBytes64_length
  let b0 := leBytes64 0#64
  let b1 := leBytes64 tdataVaddr
  let b2 := leBytes64 (BitVec.ofNat 64 filesz)
  let b3 := leBytes64 (BitVec.ofNat 64 modSize)
  let b4 := leBytes64 (BitVec.ofNat 64 align)
  let b5 := leBytes64 (BitVec.ofNat 64 modOff)
  have h1 : AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 b1 =
      b0 ++ b1 ++ List.replicate 32 0#8 := by
    unfold AtomSep.Pure.writeSlice; rw [hlen tdataVaddr]; rfl
  have h2 : AtomSep.Pure.writeSlice (b0 ++ b1 ++ List.replicate 32 0#8) 16 b2 =
      b0 ++ b1 ++ b2 ++ List.replicate 24 0#8 := by
    unfold AtomSep.Pure.writeSlice
    have hL : (b0 ++ b1).length = 16 := by simp [b0, b1, hlen]
    rw [List.take_left' hL, List.drop_append, hL, hlen (BitVec.ofNat 64 filesz),
        List.drop_eq_nil_of_le (by rw [hL]; decide), List.nil_append]
    rfl
  have h3 : AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ List.replicate 24 0#8) 32 b4 =
      b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8 := by
    unfold AtomSep.Pure.writeSlice
    have hR : (List.replicate 24 (0#8 : BitVec 8)) = List.replicate 8 0#8 ++ List.replicate 16 0#8 := rfl
    have h32 : (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8).length = 32 := by simp [b0, b1, b2, hlen]
    rw [hR, ← List.append_assoc (b0 ++ b1 ++ b2), List.take_left' h32,
        List.drop_append, h32, hlen (BitVec.ofNat 64 align),
        List.drop_eq_nil_of_le (by rw [h32]; decide), List.nil_append]
    rfl
  have h4 : AtomSep.Pure.writeSlice
      (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8) 24 b3 =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ List.replicate 8 0#8 := by
    unfold AtomSep.Pure.writeSlice
    have hL : (b0 ++ b1 ++ b2).length = 24 := by simp [b0, b1, b2, hlen]
    have h32 : (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8).length = 32 := by simp [b0, b1, b2, hlen]
    have hT : (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8).take 24 =
        b0 ++ b1 ++ b2 := by
      have hAssoc : b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8 =
          (b0 ++ b1 ++ b2) ++ (List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8) := by
        simp only [List.append_assoc]
      rw [hAssoc, List.take_left' hL]
    have hD : (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8).drop (24 + b3.length) =
        b4 ++ List.replicate 8 0#8 := by
      rw [hlen (BitVec.ofNat 64 modSize)]
      have hAssoc : b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8 =
          (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8) ++ (b4 ++ List.replicate 8 0#8) := by
        simp only [List.append_assoc]
      rw [hAssoc, List.drop_left' h32]
    rw [hT, hD]
    simp only [List.append_assoc]
  have h5 : AtomSep.Pure.writeSlice
      (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ List.replicate 8 0#8) 40 b5 =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
    unfold AtomSep.Pure.writeSlice
    have h40 : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = 40 := by simp [b0, b1, b2, b3, b4, hlen]
    rw [List.take_left' h40, List.drop_append, h40, hlen (BitVec.ofNat 64 modOff),
        List.drop_eq_nil_of_le (by rw [h40]; decide), List.nil_append]
    simp
  rw [h1, h2, h3, h4, h5, mainTlsModuleBytesParam_def]

private theorem step_load_u64_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    (hPull : P ⊢ ptsTo base dq bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + 8 ≤ bs.length)
    (hVal : word64OfBytesLE bs off = v)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans hPull ?_
  refine ProofLib.Core.V5.wpOps_load_slice_u64_pulled_erased (A := arm64V4Arch) rfl hAddr hBnd ?_
  rwa [hVal]

private theorem step_store_u64_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    (hPull : P ⊢ ptsTo base .full bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = .int .w64 v)
    (hBnd : off + 8 ≤ bs.length)
    (hCont : (ptsTo base .full (AtomSep.Pure.writeSlice bs off (Arm64.leBytes64 v)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine Entails.trans hPull ?_
  refine ProofLib.Core.V5.wpOps_store_slice_erased (A := arm64V4Arch)
    hAddr (by rw [hVal]; rfl) (AtomSep.Pure.leBytes64_length v) hBnd rfl ?_
  unfold AtomSep.Pure.writeSlice at hCont
  rw [AtomSep.Pure.leBytes64_length] at hCont
  exact hCont

private theorem step_condBr_split {envCtx : Arm64EnvCtx} {blkId tBlk eBlk : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cond : VarId} {tArgs eArgs : List VarId} {env : List Val} {P : SepProp}
    (hT : (envGet env cond).asBool = true → P ⊢ jump tBlk (envGetList env tArgs))
    (hF : (envGet env cond).asBool = false → P ⊢ jump eBlk (envGetList env eArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env := by
  rw [show wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env =
      if (envGet env cond).asBool then jump tBlk (envGetList env tArgs) else jump eBlk (envGetList env eArgs) from
    ProofLib.V4.wpTerm_condBr_erased_eq arm64V4Arch envCtx blkId jump post tailPost cond tBlk tArgs eBlk eArgs env]
  cases h : (envGet env cond).asBool with
  | true => simpa using hT h
  | false => simpa using hF h

private theorem step_ret_erased {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {vals : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ post (envGetList env vals)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret vals) env := by
  simpa only [wpTerm, arm64V4Arch_emitLeak_erased, emp_sepConj] using h

private theorem writeSlice_len_u64 {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    (hb : off + 8 ≤ bs.length) :
    (AtomSep.Pure.writeSlice bs off (Arm64.leBytes64 v)).length = bs.length := by
  rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length]; exact hb)]

public section

/-- Parameterized V5 WP proof of Blocks `13 → 14 → 15 → (19 | 16)` of `init_tls_setup_split_l2`
    for arbitrary `(filesz, memsz, align)` with `Pure.IsTlsAlign align`.
    - When `totSize ≤ 0x150`: enters Block `19` (`+0x188`) and discharges `post []`.
    - When `0x150 < totSize`: enters Block `16` (`+0x140`) and discharges `post [.int .w64 totSizeBV]`. -/
theorem static_init_tls_setup_param_at_blk13
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (libcBs : List (BitVec 8)) (R : SepProp)
    (post : List Val → SepProp)
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align)
    (halign : Pure.IsTlsAlign align)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hPost :
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSizeBV := Pure.tlsTotalSize tdataVaddr memsz align
      let totSize := totSizeBV.toNat
      let retVals : List Val := if totSize ≤ Pure.builtinTlsBytes then [] else [.int .w64 totSizeBV]
      (ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo (pl.atomAddr main_tlsAtomId) .full
          (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
        ptsTo (pl.symAddr "__libc") .full
          (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
        R) ⊢ post retVals) :
    (ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab post (fun _ => ⌜False⌝) onExit 13
        [.int .w64 0#64, .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * tlsIdx))] := by
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hA3 : arm64V4Arch.symAddr envCtx 3 = pl.atomAddr main_tlsAtomId := hMainTls
  have hA4 : arm64V4Arch.symAddr envCtx 4 = pl.symAddr "__libc" := hLibc
  have hTlsNe : phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) ≠ 0#64 := by
    intro h0
    have hto := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hto
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  prog_enter
  repeat prog_pure
  dsimp only [wpOps]
  refine step_condBr_split (fun hZero => ?_) (fun _ => ?_)
  · exact False.elim (hTlsNe (beq_iff_eq.mp (by simpa [envGet] using hZero)))
  simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  prog_enter
  repeat prog_pure
  refine step_load_u64_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
    (off := 56 * tlsIdx + 0x10) (v := tdataVaddr) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      BitVec.add_assoc, ofNat64_add])
    (by omega) htls_vaddr ?_
  repeat prog_pure
  refine step_load_u64_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
    (off := 56 * tlsIdx + 0x20) (v := BitVec.ofNat 64 filesz) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      BitVec.add_assoc, ofNat64_add])
    (by omega) htls_filesz ?_
  repeat prog_pure
  let main0 : List (BitVec 8) := List.replicate 48 0#8
  have hm0 : main0.length = 48 := List.length_replicate
  refine step_store_u64_slice (base := pl.atomAddr main_tlsAtomId) (bs := main0) (off := 8)
    (v := tdataVaddr) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA3])
    rfl (by omega) ?_
  let main1 := AtomSep.Pure.writeSlice main0 8 (Arm64.leBytes64 tdataVaddr)
  have hm1 : main1.length = 48 := by rw [writeSlice_len_u64 (by omega), hm0]
  repeat prog_pure
  refine step_store_u64_slice (base := pl.atomAddr main_tlsAtomId) (bs := main1) (off := 16)
    (v := BitVec.ofNat 64 filesz) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA3])
    rfl (by omega) ?_
  let main2 := AtomSep.Pure.writeSlice main1 16 (Arm64.leBytes64 (BitVec.ofNat 64 filesz))
  have hm2 : main2.length = 48 := by rw [writeSlice_len_u64 (by omega), hm1]
  repeat prog_pure
  refine step_load_u64_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
    (off := 56 * tlsIdx + 0x30) (v := BitVec.ofNat 64 align) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      BitVec.add_assoc, ofNat64_add])
    (by omega) htls_align ?_
  repeat prog_pure
  refine step_store_u64_slice (base := pl.symAddr "__libc") (bs := libcBs) (off := 0x10)
    (v := pl.atomAddr main_tlsAtomId) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA4])
    (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, hA3])
    (by omega) ?_
  let libc1 := AtomSep.Pure.writeSlice libcBs 0x10 (Arm64.leBytes64 (pl.atomAddr main_tlsAtomId))
  have hl1 : libc1.length = 104 := by rw [writeSlice_len_u64 (by omega), hlibc_len']
  repeat prog_pure
  refine step_store_u64_slice (base := pl.atomAddr main_tlsAtomId) (bs := main2) (off := 32)
    (v := BitVec.ofNat 64 align) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA3])
    rfl (by omega) ?_
  let main3 := AtomSep.Pure.writeSlice main2 32 (Arm64.leBytes64 (BitVec.ofNat 64 align))
  have hm3 : main3.length = 48 := by rw [writeSlice_len_u64 (by omega), hm2]
  repeat prog_pure
  refine step_load_u64_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
    (off := 56 * tlsIdx + 0x28) (v := BitVec.ofNat 64 memsz) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      BitVec.add_assoc, ofNat64_add])
    (by omega) htls_memsz ?_
  repeat prog_pure
  refine step_store_u64_slice (base := pl.symAddr "__libc") (bs := libc1) (off := 0x28)
    (v := 1#64) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA4])
    rfl (by omega) ?_
  let libc2 := AtomSep.Pure.writeSlice libc1 0x28 (Arm64.leBytes64 1#64)
  have hl2 : libc2.length = 104 := by rw [writeSlice_len_u64 (by omega), hl1]
  repeat prog_pure
  let modSizeBV : BitVec 64 := Pure.tlsModuleSize tdataVaddr memsz align
  let modOffBV : BitVec 64 := Pure.tlsModuleOffset tdataVaddr align
  have hModSizeEq :
      ((0#64 - (BitVec.ofNat 64 memsz + tdataVaddr)) &&& (BitVec.ofNat 64 align - 1#64)) +
        BitVec.ofNat 64 memsz = modSizeBV := rfl
  have hModOffEq :
      ((tdataVaddr - 0x10#64) &&& (BitVec.ofNat 64 align - 1#64)) + 0x10#64 = modOffBV := rfl
  rw [hModSizeEq, hModOffEq]
  refine step_store_u64_slice (base := pl.atomAddr main_tlsAtomId) (bs := main3) (off := 24)
    (v := modSizeBV) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA3])
    rfl (by omega) ?_
  let main4 := AtomSep.Pure.writeSlice main3 24 (Arm64.leBytes64 modSizeBV)
  have hm4 : main4.length = 48 := by rw [writeSlice_len_u64 (by omega), hm3]
  repeat prog_pure
  refine step_store_u64_slice (base := pl.atomAddr main_tlsAtomId) (bs := main4) (off := 40)
    (v := modOffBV) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA3])
    rfl (by omega) ?_
  let main5 := AtomSep.Pure.writeSlice main4 40 (Arm64.leBytes64 modOffBV)
  repeat prog_pure
  dsimp only [wpOps]
  refine step_condBr_split (fun hUle => ?_) (fun _ => ?_)
  · exfalso
    have h8 : 8 ≤ align := halign.1
    have hlt : align < 2 ^ 64 := halign.2.1
    have hUle' : (BitVec.ofNat 64 align).ule 7#64 = true := by
      simpa [envGet] using hUle
    have hUleNat : (BitVec.ofNat 64 align).toNat ≤ (7#64 : BitVec 64).toNat :=
      BitVec.ule_iff_le.mp hUle'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hUleNat
    have h7 : (7#64 : BitVec 64).toNat = 7 := rfl
    omega
  simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  prog_enter
  repeat prog_pure
  let totSizeBV : BitVec 64 := Pure.tlsTotalSize tdataVaddr memsz align
  have hTotEq :
      ((modSizeBV + modOffBV) + (BitVec.ofNat 64 align + 0xdf#64)) &&& 0xfffffffffffffff8#64 =
        totSizeBV := rfl
  rw [hTotEq]
  refine step_store_u64_slice (base := pl.symAddr "__libc") (bs := libc2) (off := 0x18)
    (v := totSizeBV) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA4])
    rfl (by omega) ?_
  let libc3 := AtomSep.Pure.writeSlice libc2 0x18 (Arm64.leBytes64 totSizeBV)
  have hl3 : libc3.length = 104 := by rw [writeSlice_len_u64 (by omega), hl2]
  repeat prog_pure
  refine step_store_u64_slice (base := pl.symAddr "__libc") (bs := libc3) (off := 0x20)
    (v := BitVec.ofNat 64 align) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA4])
    rfl (by omega) ?_
  let libc4 := AtomSep.Pure.writeSlice libc3 0x20 (Arm64.leBytes64 (BitVec.ofNat 64 align))
  repeat prog_pure
  dsimp only [wpOps]
  have hModSizeBV : BitVec.ofNat 64 modSizeBV.toNat = modSizeBV := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hModOffBV : BitVec.ofNat 64 modOffBV.toNat = modOffBV := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hTotSizeBV : BitVec.ofNat 64 totSizeBV.toNat = totSizeBV := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMainEq : main5 = mainTlsModuleBytesParam tdataVaddr filesz modSizeBV.toNat align modOffBV.toNat := by
    dsimp only [main5, main4, main3, main2, main1, main0]
    conv => lhs; rw [← hModSizeBV, ← hModOffBV]
    exact writeSlices_mainTlsParam_eq tdataVaddr filesz modSizeBV.toNat align modOffBV.toNat
  have hLibcEq : libc4 = staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSizeBV.toNat align libcBs := by
    dsimp only [libc4, libc3]
    conv => lhs; rw [← hTotSizeBV]
    have hAdj := writeSlice_adj (bs := libc2) (off := 0x18)
      (b1 := leBytes64 (BitVec.ofNat 64 totSizeBV.toNat))
      (b2 := leBytes64 (BitVec.ofNat 64 align))
      (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length, hl2]; decide)
    rw [AtomSep.Pure.leBytes64_length] at hAdj
    exact hAdj
  have hFinalEnt :
      (ptsTo (pl.symAddr "__libc") .full libc4 ∗
        ptsTo (pl.atomAddr main_tlsAtomId) .full main5 ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗ R) ⊢
      (ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo (pl.atomAddr main_tlsAtomId) .full
          (mainTlsModuleBytesParam tdataVaddr filesz modSizeBV.toNat align modOffBV.toNat) ∗
        ptsTo (pl.symAddr "__libc") .full
          (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSizeBV.toNat align libcBs) ∗
        R) := by
    rw [hMainEq, hLibcEq]; sep_perm
  have hUleIff : totSizeBV.ule 0x150#64 = true ↔ totSizeBV.toNat ≤ Pure.builtinTlsBytes := by
    have h336 : (0x150#64 : BitVec 64).toNat = Pure.builtinTlsBytes := rfl
    rw [BitVec.ule_iff_le, BitVec.le_def, h336]
  refine step_condBr_split (fun hFast => ?_) (fun hFast => ?_)
  · have hLe : totSizeBV.toNat ≤ Pure.builtinTlsBytes := hUleIff.mp (by simpa [envGet] using hFast)
    simp only [envGetList, List.map_nil]
    prog_enter
    dsimp only [wpOps]
    refine step_ret_erased ?_
    refine Entails.trans (by sep_perm) (Entails.trans hFinalEnt ?_)
    simp only [envGetList, List.map_nil]
    dsimp only [totSizeBV] at hLe
    simpa only [hLe, ↓reduceIte] using hPost
  · have hGt : ¬ (totSizeBV.toNat ≤ Pure.builtinTlsBytes) := by
      intro hLe
      have ht := hUleIff.mpr hLe
      have hFast' : totSizeBV.ule 0x150#64 = false := by simpa [envGet] using hFast
      rw [ht] at hFast'; cases hFast'
    simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    prog_enter
    dsimp only [wpOps]
    refine step_ret_erased ?_
    refine Entails.trans (by sep_perm) (Entails.trans hFinalEnt ?_)
    simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
      List.getElem?_cons_zero, Option.getD_some]
    dsimp only [totSizeBV] at hGt
    simpa only [hGt, ↓reduceIte] using hPost

end -- public section

end VerifiedLibraries.MuslRust
