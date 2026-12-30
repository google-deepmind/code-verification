/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Interactive
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Generated.FstatatDecomp
import VerifiedLibraries.MuslRust.Generated.FstatNonnegDecomp
import VerifiedLibraries.MuslRust.Generated.FstatNegDecomp

/-!
# Interactive Musl `fstat` / `__fstatat` Proofs (`VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Fstat`)

Placement-generic ProofLib V5 (`MidProg`) proofs for musl `fstat` and `__fstatat`:
- Zero-padding lemmas (`kstatZeroPadded_encodeLinuxStat`, `kstatZeroPadded_encodeGenericStatOfEntry`,
  `kstatZeroPadded_encodeGenericStdioStat`) for Linux AArch64 128-byte `struct stat` encodings
- Unified placement-generic contexts and predicates (`fstatatCtx`, `FstatatPlacement`, `fstatCtx`,
  `FstatPlacement`) over `VerifiedLibraries.MuslRust.{fstatAtom, fstat_str1_8Atom, fstatatAtom}`
- Generic non-negative `fstat` combinator (`fstat_generic_sym_ok`, `stackNeed := 240`) over
  `FstatatDecomp` (`v4_mode = "musl"`) and `FstatNonnegDecomp`
- Concrete `fstat` specifications for `stdinInteractive` (`fstat_stdio_0_sym_ok`), `.stdio` fds
  (`fstat_stdio_fd_sym_ok`), `.localFile`/`.localDir` fds (`fstat_file_sym_ok`), and negative
  fds returning `-1` with `ErrnoOwn` (`fstat_neg_ebadf_sym_ok`, `stackNeed := 48`, over
  `FstatNegDecomp`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Interactive

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.FstatNonnegDecomp
open VerifiedLibraries.MuslRust.Generated.FstatNegDecomp

/-! ## 1. Pure `KstatZeroPadded` Lemmas -/

private theorem leBytes64_zero : leBytes64 0#64 = List.replicate 8 0#8 := by decide
private theorem leBytes32_zero : leBytes32 0#32 = List.replicate 4 0#8 := by decide

private theorem drop_append_ge {α : Type} (xs ys : List α) (n : Nat)
    (h : xs.length ≤ n) :
    (xs ++ ys).drop n = ys.drop (n - xs.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem slice_mid_eq {α : Type} (pre mid post : List α) (n m : Nat)
    (hpre : pre.length = n) (hmid : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, drop_append_ge pre _ n (by omega), hpre, Nat.sub_self, List.drop_zero,
      List.take_append_of_le_length (by omega), ← hmid, List.take_length]

private theorem kstatZeroPadded_of_layout
    (b0 b8 : BitVec 64) (b16 b20 b24 b28 : BitVec 32) (b32 b48 : BitVec 64)
    (b56 : BitVec 32) (b64 : BitVec 64) :
    KstatZeroPadded
      (leBytes64 b0 ++ leBytes64 b8 ++ leBytes32 b16 ++ leBytes32 b20 ++
       leBytes32 b24 ++ leBytes32 b28 ++ leBytes64 b32 ++ leBytes64 0#64 ++
       leBytes64 b48 ++ leBytes32 b56 ++ leBytes32 0#32 ++ leBytes64 b64 ++
       List.replicate 56 0#8) := by
  have h8 : ∀ w, (leBytes64 w).length = 8 := leBytes64_len
  have h4 : ∀ w, (leBytes32 w).length = 4 := leBytes32_len
  refine ⟨by simp [h8, h4], ?_, ?_, ?_⟩
  · let p40 := leBytes64 b0 ++ leBytes64 b8 ++ leBytes32 b16 ++ leBytes32 b20 ++
      leBytes32 b24 ++ leBytes32 b28 ++ leBytes64 b32
    let tail := leBytes64 b48 ++ leBytes32 b56 ++ leBytes32 0#32 ++ leBytes64 b64 ++
      List.replicate 56 0#8
    have hp : p40.length = 40 := by simp [p40, h8, h4]
    have heq :
        (leBytes64 b0 ++ leBytes64 b8 ++ leBytes32 b16 ++ leBytes32 b20 ++
         leBytes32 b24 ++ leBytes32 b28 ++ leBytes64 b32 ++ leBytes64 0#64 ++
         leBytes64 b48 ++ leBytes32 b56 ++ leBytes32 0#32 ++ leBytes64 b64 ++
         List.replicate 56 0#8) = p40 ++ leBytes64 0#64 ++ tail := by
      simp only [p40, tail, List.append_assoc]
    rw [heq, slice_mid_eq p40 (leBytes64 0#64) tail 40 8 hp (h8 _), leBytes64_zero]
  · let p60 := leBytes64 b0 ++ leBytes64 b8 ++ leBytes32 b16 ++ leBytes32 b20 ++
      leBytes32 b24 ++ leBytes32 b28 ++ leBytes64 b32 ++ leBytes64 0#64 ++
      leBytes64 b48 ++ leBytes32 b56
    let tail := leBytes64 b64 ++ List.replicate 56 0#8
    have hp : p60.length = 60 := by simp [p60, h8, h4]
    have heq :
        (leBytes64 b0 ++ leBytes64 b8 ++ leBytes32 b16 ++ leBytes32 b20 ++
         leBytes32 b24 ++ leBytes32 b28 ++ leBytes64 b32 ++ leBytes64 0#64 ++
         leBytes64 b48 ++ leBytes32 b56 ++ leBytes32 0#32 ++ leBytes64 b64 ++
         List.replicate 56 0#8) = p60 ++ leBytes32 0#32 ++ tail := by
      simp only [p60, tail, List.append_assoc]
    rw [heq, slice_mid_eq p60 (leBytes32 0#32) tail 60 4 hp (h4 _), leBytes32_zero]
  · let p72 := leBytes64 b0 ++ leBytes64 b8 ++ leBytes32 b16 ++ leBytes32 b20 ++
      leBytes32 b24 ++ leBytes32 b28 ++ leBytes64 b32 ++ leBytes64 0#64 ++
      leBytes64 b48 ++ leBytes32 b56 ++ leBytes32 0#32 ++ leBytes64 b64
    have hp : p72.length = 72 := by simp [p72, h8, h4]
    rw [drop_append_ge p72 _ 120 (by omega), hp]
    decide

public section

/-- Every `encodeLinuxStat ino inode nlink` satisfies `KstatZeroPadded`. -/
theorem kstatZeroPadded_encodeLinuxStat (ino : InodeId) (inode : FsInode) (nlink : Nat) :
    KstatZeroPadded (encodeLinuxStat ino inode nlink) :=
  kstatZeroPadded_of_layout 0#64 (BitVec.ofNat 64 ino) (inode.stMode.zeroExtend 32)
    (BitVec.ofNat 32 nlink) 0#32 0#32 0#64 (BitVec.ofNat 64 inode.content.size) 4096#32
    (match inode.content.kind with
      | .regFile => BitVec.ofNat 64 ((inode.content.size + 511) / 512)
      | _ => 0#64)

/-- Every `encodeGenericStatOfEntry e` satisfies `KstatZeroPadded`. -/
theorem kstatZeroPadded_encodeGenericStatOfEntry (e : FsEntry) :
    KstatZeroPadded (encodeGenericStatOfEntry e) :=
  kstatZeroPadded_encodeLinuxStat rootInodeId (FsInode.ofFsEntry e)
    (match e.kind with | .dir => 2 | _ => 1)

/-- Every `AtomSep.encodeGenericStdioStat k` satisfies `KstatZeroPadded`. -/
theorem kstatZeroPadded_encodeGenericStdioStat (k : StdioKind) :
    KstatZeroPadded (AtomSep.encodeGenericStdioStat k) :=
  kstatZeroPadded_of_layout 0#64 1#64
    (match k with | .pipe => 0x1180#32 | .tty => 0x2190#32 | .regFile => 0x81a4#32)
    1#32 0#32 0#32 0#64 0#64 4096#32 0#64

/-! ## 2. Unified Contexts & Placements -/

/-- Loaded code atoms for musl `__fstatat` + `__syscall_ret`. -/
@[expose] def fstatatCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded fstatatAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentFstatatCtx (pl : LinkPlacement) :
    SepPersistent (fstatatCtx pl) := by
  unfold fstatatCtx; infer_instance

/-- Placement hypotheses for musl `__fstatat` + `__syscall_ret`. -/
@[expose] def FstatatPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__fstatat" = pl.atomAddr fstatatAtom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.veneerAt fstatatAtom.id 0x14c = none

/-- Loaded code and `.rodata` atoms for musl `fstat` (`fstat` + `""` + `__fstatat` +
    `__syscall_ret` + `___errno_location`). -/
@[expose] def fstatCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded fstatAtom pl ∗
  RODataAtomLoaded fstat_str1_8Atom pl ∗
  fstatatCtx pl ∗
  CodeAtomLoaded errno_locationAtom pl

instance instSepPersistentFstatCtx (pl : LinkPlacement) :
    SepPersistent (fstatCtx pl) := by
  unfold fstatCtx; infer_instance

/-- Placement hypotheses for musl `fstat` (both non-negative `__fstatat` fast path and negative
    `-EBADF` error path). -/
@[expose] def FstatPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "fstat" = pl.atomAddr fstatAtom.id ∧
  FstatatPlacement pl ∧
  pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id ∧
  pl.veneerAt fstatAtom.id 0x14 = none ∧
  pl.veneerAt fstatAtom.id 0x24 = none ∧
  pl.veneerAt syscall_retAtom.id 0x24 = none

end -- public section

/-! ## 3. Dead-Block Veneer Masking for `fstatatAtom` (`__procfdname` at `+0x8c`) -/

private def fstatatMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == fstatatAtom.id && off == 0x8c then none else pl.veneerAt id off
    symAddr := fun s =>
      if s == "__procfdname" then (pl.veneerAt fstatatAtom.id 0x8c).getD (pl.symAddr s)
      else pl.symAddr s }

private theorem fstatatAtom_relocs_props :
    ∀ r ∈ fstatatAtom.relocs,
      r.kind = .call26 ∧ r.addend = 0 ∧
      ((r.offset = 0x8c ∧ r.target = .sym "__procfdname" false) ∨
       (r.offset = 0x14c ∧ r.target = .sym "__syscall_ret" false)) := by
  decide

private theorem fstatatAtom_noPair (off : Nat) :
    relaxableAdrpAddAt fstatatAtom off = none ∧
    relaxableGotPairAt fstatatAtom off = none ∧
    relaxableTlsIePairAt fstatatAtom off = none := by
  have hk : ∀ r, relocSiteAt fstatatAtom.relocs off = some r → r.kind = .call26 := fun r h =>
    (fstatatAtom_relocs_props r (relocSiteAt_some h).1).1
  refine ⟨?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt
    cases h : relocSiteAt fstatatAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableGotPairAt
    cases h : relocSiteAt fstatatAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableTlsIePairAt
    cases h : relocSiteAt fstatatAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl

private theorem fstatatAtom_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite} (hr : relocSiteAt fstatatAtom.relocs off = some r) :
    singleRelocRealizesWord fstatatAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord fstatatAtom.id (fstatatMaskPl pl) pc off w0 wElf0 r := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  have ⟨hkind, hadd, hcases⟩ := fstatatAtom_relocs_props r hmem
  subst hoff
  rcases hcases with ⟨h8c, htgt⟩ | ⟨h14c, htgt⟩
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h8c, fstatatMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h14c, fstatatMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem fstatatAtom_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords fstatatAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords fstatatAtom (fstatatMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases h : relocSiteAt fstatatAtom.relocs off with
    | none => rfl
    | some r => exact fstatatAtom_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
    have ⟨h1, h2, h3⟩ := fstatatAtom_noPair off
    simp only [codeAtomRealizesWords, h1, h2, h3]
    rw [fstatatAtom_realizesWords_mask pl base (k' + 1) (off + 4) _ _]
    cases h : relocSiteAt fstatatAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [fstatatAtom_singleReloc_mask pl _ off _ _ h]

private theorem fstatat_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded fstatatAtom pl ⊢ CodeAtomLoaded fstatatAtom (fstatatMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold codeAtomRealizesSlice at hreal ⊢
  simpa [fstatatMaskPl, fstatatAtom_realizesWords_mask pl (pl.atomAddr fstatatAtom.id)] using hreal

private theorem fstatat_veneers_mask (pl : LinkPlacement)
    (hven_ret : pl.veneerAt fstatatAtom.id 0x14c = none) :
    emp ⊢ AtomVeneersLoaded fstatatAtom (fstatatMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have ⟨_, _, hcases⟩ := fstatatAtom_relocs_props r hr
  rcases hcases with ⟨h8c, _⟩ | ⟨h14c, _⟩
  · simp [fstatatMaskPl, h8c]
  · simp [fstatatMaskPl, h14c, hven_ret]

/-! ## 4. Spatial 128-Byte `struct kstat` Split/Join Helpers -/

private theorem ptsTo_append_le128 {addr : BitVec 64} {xs ys : List (BitVec 8)}
    {m : Nat} (hxs : xs.length = m) (hsum : xs.length + ys.length ≤ 128) :
    ptsTo addr .full (xs ++ ys) =
      ptsTo addr .full xs ∗ ptsTo (addr + BitVec.ofNat 64 m) .full ys := by
  have hlt : xs.length + ys.length ≤ 2 ^ 64 := by omega
  have h := ptsTo_append (addr := addr) (dq := .full) (bs1 := xs) (bs2 := ys) hlt
  rw [hxs] at h
  exact h

private theorem ptsTo_kstat128_eq (base : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 128) :
    ptsTo base .full bs =
      ptsToU64 base .full (word64OfBytesLE bs 0) ∗
      ptsToU64 (base + 8#64) .full (word64OfBytesLE bs 8) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE bs 16) ∗
      ptsToU64 (base + 24#64) .full (word64OfBytesLE bs 24) ∗
      ptsToU64 (base + 32#64) .full (word64OfBytesLE bs 32) ∗
      ptsTo (base + 40#64) .full ((bs.drop 40).take 8) ∗
      ptsToU64 (base + 48#64) .full (word64OfBytesLE bs 48) ∗
      ptsToU32 (base + 56#64) .full (word32OfBytesLE bs 56) ∗
      ptsTo (base + 60#64) .full ((bs.drop 60).take 4) ∗
      ptsToU64 (base + 64#64) .full (word64OfBytesLE bs 64) ∗
      ptsToU64 (base + 72#64) .full (word64OfBytesLE bs 72) ∗
      ptsToU64 (base + 80#64) .full (word64OfBytesLE bs 80) ∗
      ptsToU64 (base + 88#64) .full (word64OfBytesLE bs 88) ∗
      ptsToU64 (base + 96#64) .full (word64OfBytesLE bs 96) ∗
      ptsToU64 (base + 104#64) .full (word64OfBytesLE bs 104) ∗
      ptsToU64 (base + 112#64) .full (word64OfBytesLE bs 112) ∗
      ptsTo (base + 120#64) .full ((bs.drop 120).take 8) := by
  have h8 : ∀ w : BitVec 64, (leBytes64 w).length = 8 := leBytes64_len
  have h4 : ∀ w : BitVec 32, (leBytes32 w).length = 4 := leBytes32_len
  have hd40 : ((bs.drop 40).take 8).length = 8 := by simp [hlen]
  have hd60 : ((bs.drop 60).take 4).length = 4 := by simp [hlen]
  have hd120 : ((bs.drop 120).take 8).length = 8 := by simp [hlen]
  unfold ptsToU64 ptsToU32
  conv => lhs; rw [kstat128_decomp hlen]
  simp only [List.append_assoc]
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, h4, hd40, hd60, hd120])]
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, h4, hd40, hd60, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ ptsTo (base + 16#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, h4, hd40, hd60, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ ptsTo (base + 24#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, h4, hd40, hd60, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 32#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, h4, hd40, hd60, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 40#64) .full _ = _
  rw [ptsTo_append_le128 hd40 (by simp [h8, h4, hd60, hd120, hlen]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 48#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, h4, hd60, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 56#64) .full _ = _
  rw [ptsTo_append_le128 (h4 _) (by simp [h8, hd60, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 60#64) .full _ = _
  rw [ptsTo_append_le128 hd60 (by simp [h8, hd120, hlen]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 64#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 72#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 80#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 88#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 96#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 104#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [h8, hd120]), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo (base + 112#64) .full _ = _
  rw [ptsTo_append_le128 (h8 _) (by simp [hd120]), BitVec.add_assoc]
  rfl

private theorem slice0_w64_leBytes128_zero (w : BitVec 64) :
    List.take 0 (leBytes128 0#128) ++ leBytes64 w ++ List.drop (0 + 8) (leBytes128 0#128) =
      leBytes64 w ++ List.replicate 8 0#8 := by
  have hd : List.drop (0 + 8) (leBytes128 0#128) = List.replicate 8 0#8 := by decide
  rw [List.take_zero, List.nil_append, hd]

private theorem ptsTo_w64_zero8_split_48 (addr : BitVec 64) (w : BitVec 64) :
    ptsTo addr .full (leBytes64 w ++ List.replicate 8 0#8) =
      ptsToU64 addr .full w ∗ ptsToU32 (addr + 8#64) .full 0#32 ∗
        ptsTo (addr + 12#64) .full (List.replicate 4 0#8) := by
  have h8 : (leBytes64 w).length = 8 := leBytes64_len w
  have hz : List.replicate 8 (0#8 : BitVec 8) = leBytes32 0#32 ++ List.replicate 4 0#8 := by decide
  unfold ptsToU64 ptsToU32
  rw [ptsTo_append (addr := addr) (dq := .full) (by simp [h8]), h8, hz,
      ptsTo_append (addr := addr + 8#64) (dq := .full) (by decide),
      leBytes32_len, BitVec.add_assoc]
  rfl

private theorem ptsTo_w64_zero8_split_64 (addr : BitVec 64) (w : BitVec 64) :
    ptsTo addr .full (leBytes64 w ++ List.replicate 8 0#8) =
      ptsToU64 addr .full w ∗ ptsTo (addr + 8#64) .full (List.replicate 8 0#8) := by
  have h8 : (leBytes64 w).length = 8 := leBytes64_len w
  unfold ptsToU64
  rw [ptsTo_append (addr := addr) (dq := .full) (by simp [h8]), h8]

private theorem ptsToUninit_split_stat128 (base : BitVec 64) :
    ptsToUninit base 128 =
      ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
      ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
      ptsToUninit (base + 64#64) 8 ∗ ptsToUninit (base + 72#64) 8 ∗
      ptsToUninit (base + 80#64) 8 ∗ ptsToUninit (base + 88#64) 8 ∗
      ptsToUninit (base + 96#64) 8 ∗ ptsToUninit (base + 104#64) 8 ∗
      ptsToUninit (base + 112#64) 16 := by
  rw [ptsToUninit_split base 8 120 (by decide),
      ptsToUninit_split (base + 8#64) 8 112 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ ptsToUninit (base + 16#64) 112 = _
  rw [ptsToUninit_split (base + 16#64) 8 104 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ ptsToUninit (base + 24#64) 104 = _
  rw [ptsToUninit_split (base + 24#64) 8 96 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (base + 32#64) 96 = _
  rw [ptsToUninit_split (base + 32#64) 16 80 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (base + 48#64) 80 = _
  rw [ptsToUninit_split (base + 48#64) 16 64 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (base + 64#64) 64 = _
  rw [ptsToUninit_split (base + 64#64) 8 56 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (base + 72#64) 56 = _
  rw [ptsToUninit_split (base + 72#64) 8 48 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (base + 80#64) 48 = _
  rw [ptsToUninit_split (base + 80#64) 8 40 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (base + 88#64) 40 = _
  rw [ptsToUninit_split (base + 88#64) 8 32 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (base + 96#64) 32 = _
  rw [ptsToUninit_split (base + 96#64) 8 24 (by decide), BitVec.add_assoc]
  change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (base + 104#64) 24 = _
  rw [ptsToUninit_split (base + 104#64) 8 16 (by decide), BitVec.add_assoc]
  rfl

private theorem and_bit31_ne_zero_of_getLsbD_31 {x : BitVec 64}
    (h : (x.truncate 32).getLsbD 31 = true) :
    (x &&& 2147483648#64 != 0#64) = true := by
  have hx31 : x.getLsbD 31 = true := by
    simpa [BitVec.getLsbD_setWidth] using h
  have hne : x &&& 2147483648#64 ≠ 0#64 := by
    intro h0
    have hbit := congrArg (fun v : BitVec 64 => v.getLsbD 31) h0
    have hmask : (2147483648#64 : BitVec 64).getLsbD 31 = true := by decide
    simp only [BitVec.getLsbD_and, hx31, hmask, Bool.and_self, BitVec.getLsbD_zero] at hbit
    exact Bool.noConfusion hbit
  simp [bne_iff_ne, hne]

private theorem and_bit31_eq_zero_of_getLsbD_31 {x : BitVec 64}
    (h : (x.truncate 32).getLsbD 31 = false) :
    (x &&& 2147483648#64 != 0#64) = false := by
  have hx31 : x.getLsbD 31 = false := by
    simpa [BitVec.getLsbD_setWidth] using h
  have hmask : ∀ i : Fin 64, i.val ≠ 31 → (2147483648#64 : BitVec 64).getLsbD i.val = false := by
    decide
  have heq : x &&& 2147483648#64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h31 : i = 31
    · subst h31
      rw [BitVec.getLsbD_and, hx31]
      rfl
    · simp [BitVec.getLsbD_and, hmask ⟨i, hi⟩ h31]
  simp [heq]

private theorem shl32_ashr32_eq (x : BitVec 64) :
    (x <<< 32).sshiftRight 32 = (x.truncate 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  have hnot64 : ¬(64 ≤ i) := by omega
  simp only [hi, hnot64, decide_true, decide_false, Bool.not_false, Bool.true_and]
  by_cases hlt : i < 32
  · have hlt' : 32 + i < 64 := by omega
    have hge : ¬(32 + i < 32) := by omega
    simp only [hlt', hlt, ↓reduceIte, BitVec.getLsbD_shiftLeft]
    simp [hlt, hge, show 32 + i - 32 = i by omega]
  · have hlt' : ¬(32 + i < 64) := by omega
    simp only [hlt', hlt, ↓reduceIte, BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp

private theorem slt_zero_false_of_getLsbD_31_false {w : BitVec 32}
    (h : w.getLsbD 31 = false) : w.slt 0#32 = false := by
  have hmsb : w.msb = false := by simpa [BitVec.msb_eq_getLsbD_last] using h
  simp [BitVec.slt, BitVec.toInt_eq_msb_cond, hmsb]

private theorem evalOvfPred_subS_zero_w32 (w : BitVec 32) :
    evalOvfPred OvfPred.subS W.w32 w 0#32 = false := by
  unfold evalOvfPred
  have h1 := BitVec.le_toInt w
  have h2 := @BitVec.toInt_lt 32 w
  simp only [W.bits, BitVec.toInt_zero, Int.sub_zero, decide_eq_false_iff_not, not_or]
  omega

private theorem getLsbD_31_false_of_zext_lt {x fd : BitVec 64}
    (hfd : (x.truncate 32).zeroExtend 64 = fd) (hlt : fd.toNat < 2 ^ 31) :
    (x.truncate 32).getLsbD 31 = false := by
  have hto : (x.truncate 32).toNat < 2 ^ 31 := by
    have h := congrArg BitVec.toNat hfd
    simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth] at h ⊢
    omega
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
  exact Nat.testBit_lt_two_pow hto

/-! ## 5. ProofLib V5 (`MidProg`) Proofs of `__fstatat` and `fstat` -/

private theorem matchGprList_elim : ∀ (n : Nat) (args : List Val)
    (k : List (BitVec 64) → SepProp) (F Q : SepProp),
    (∀ xs : List (BitVec 64), xs.length = n → args = xs.map (Val.int .w64) → (k xs ∗ F) ⊢ Q) →
    (matchGprList n args k ∗ F) ⊢ Q
  | 0, [], _, _, _, h => h [] rfl rfl
  | n + 1, .int .w64 v :: rest, k, F, Q, h =>
      matchGprList_elim n rest (fun vs => k (v :: vs)) F Q fun vs hlen hEq => by
        subst hEq; exact h (v :: vs) (by simp [hlen]) rfl
  | 0, _ :: _, _, _, _, _ | _ + 1, [], _, _, _, _ | _ + 1, .int .w8 _ :: _, _, _, _, _
  | _ + 1, .int .w16 _ :: _, _, _, _, _ | _ + 1, .int .w32 _ :: _, _, _, _, _
  | _ + 1, .v128 _ :: _, _, _, _, _ | _ + 1, .bool _ :: _, _, _, _, _ =>
      pure_sepConj_elim_left False.elim

private def syscallRetOkPreFn : List (BitVec 64) → SepProp
  | [r0] => ⌜r0 < syscallErrThreshold⌝
  | _ => ⌜False⌝

private def syscallRetOkPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [r0], [ret] => ⌜ret = r0⌝
  | _, _ => ⌜False⌝

private def syscallRetFullPreFn : List (BitVec 64) → SepProp
  | [_] => ErrnoOwn
  | _ => ⌜False⌝

private def syscallRetFullPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [r0], [ret] => ErrnoOwn ∗ ⌜ret = if r0 < syscallErrThreshold then r0 else -1#64⌝
  | _, _ => ⌜False⌝

private def sysFstatPreFn (fdExt : BitVec 64) (preP : SepProp) : List (BitVec 64) → SepProp
  | [nr, fd, kstatBuf] => ⌜nr = SYS_FSTAT ∧ fd = fdExt⌝ ∗ preP ∗ ptsToUninit kstatBuf 128
  | _ => ⌜False⌝

private def sysFstatPostFn (postQ : SepProp) (kstat : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _, kstatBuf], [r0] => ⌜r0 = 0#64⌝ ∗ postQ ∗ ptsTo kstatBuf .full kstat
  | _, _ => ⌜False⌝

private def fstatatFixedPreFn (fd0 emptyStrPtr statbuf : BitVec 64) (preP : SepProp) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2, x3] =>
      ⌜x0 = fd0 ∧ (x0.truncate 32).getLsbD 31 = false ∧ x1 = emptyStrPtr ∧
        x2 = statbuf ∧ x3.truncate 32 = 0x1000#32⌝ ∗
      ptsTo emptyStrPtr .discarded [0#8] ∗ ptsToUninit statbuf 128 ∗ preP
  | _ => ⌜False⌝

private def fstatatFixedPostFn (statbuf : BitVec 64) (kstat : List (BitVec 8)) (postQ : SepProp) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = 0#64⌝ ∗ ptsTo statbuf .full kstat ∗ postQ
  | _, _ => ⌜False⌝

private theorem fstatat_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (fd0 emptyStrPtr statbuf : BitVec 64) (preP postQ : SepProp) (kstat : List (BitVec 8))
    [SepNoTpidr preP] [SepNoTpidr postQ]
    (hpl : FstatatPlacement pl)
    (hpad : KstatZeroPadded kstat)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs),
      pc.toNat % 4 = 0 →
      rSvc.x8 = SYS_FSTAT →
      rSvc.x0 = (fd0.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP ∗ ptsToUninit rSvc.x1 128))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          (regsOwn { rSvc with x0 := 0#64 } ∗ postQ ∗ ptsTo rSvc.x1 .full kstat))) :
    AbiCallOk onExit (pl.symAddr "__fstatat") (fstatatCtx pl)
      { stackNeed := 240
        pre := fun rb =>
          ⌜rb.x0 = fd0 ∧ (rb.x0.truncate 32).getLsbD 31 = false ∧ rb.x1 = emptyStrPtr ∧
            rb.x2 = statbuf ∧ rb.x3.truncate 32 = 0x1000#32⌝ ∗
          ptsTo emptyStrPtr .discarded [0#8] ∗ ptsToUninit statbuf 128 ∗ preP
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ ptsTo statbuf .full kstat ∗ postQ } := by
  rcases hpl with ⟨hsym_fstatat, hsym_ret, hven14c⟩
  rw [hsym_fstatat]
  let ctx := fstatatCtx pl
  let plM := fstatatMaskPl pl
  have hCodeM : ctx ⊢ CodeAtomLoaded fstatatAtom plM :=
    Entails.trans (sepConj_elim_left _ _) (fstatat_codeAtom_mask pl)
  have hVenM : ctx ⊢ AtomVeneersLoaded fstatatAtom plM :=
    Entails.trans (affine_elim ctx) (fstatat_veneers_mask pl hven14c)
  have hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) (syscall_ret_sym_fast_ok hsym_ret)
  let retV4 : V4CallSpec SepProp := mkV4GprSpec 3 1 1 syscallRetOkPreFn syscallRetOkPostFn
  let svcV4 : V4CallSpec SepProp :=
    mkV4GprSpec 7 3 1 (sysFstatPreFn ((fd0.truncate 32).signExtend 64) preP)
      (sysFstatPostFn postQ kstat)
  let mainV4 : V4CallSpec SepProp :=
    mkV4GprSpec 9 4 1 (fstatatFixedPreFn fd0 emptyStrPtr statbuf preP)
      (fstatatFixedPostFn statbuf kstat postQ)
  haveI : ∀ xs, SepNoTpidr (fstatatFixedPreFn fd0 emptyStrPtr statbuf preP xs) := by
    intro xs; rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
    all_goals dsimp [fstatatFixedPreFn]; infer_instance
  haveI : ∀ xs rs, SepNoTpidr (fstatatFixedPostFn statbuf kstat postQ xs rs) := by
    intro xs rs; rcases rs with _ | ⟨_, _ | _⟩
    all_goals dsimp [fstatatFixedPostFn]; infer_instance
  let envCtx : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 3 retV4).withCall 1 7 svcV4
  have hL1 := muslAtomBridge_abiLowerSoundTermTpidrWith onExit fstatatAtom plM ctx muslCcTable cc4_1
    fstatat_hints fstatat_l1 envCtx 32 (fun _ => 32) rfl (fun _ h => h) hCodeM hVenM fstatat_cert1
    (by intro d hd; simp only [fstatat_hints, List.mem_singleton] at hd; subst hd; exact Nat.le_refl 32)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [fstatat_hints, List.mem_singleton] at hMem; subst hMem
      have hCcEq : calleeCc = cc1_1 := by
        have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl
        rw [hLk] at hCc; exact Option.some.inj hCc.symm
      subst hCcEq
      rcases hCall with ⟨hEq, _, _⟩ | ⟨_, _, rfl⟩ | hEmpty
      · cases hEq
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hTgt : plM.resolveTarget (.sym "__syscall_ret" false) 0 = pl.symAddr "__syscall_ret" := by
          simp [plM, fstatatMaskPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [hTgt]
        exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 32)
          (fun _ => by dsimp only [retV4, mkV4GprSpec, matchGprList, syscallRetOkPreFn, syscallRetOkSpec,
            readCallConvArgs, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.refl _)
          (fun _ _ => by dsimp only [retV4, mkV4GprSpec, matchGprList, syscallRetOkPostFn, syscallRetOkSpec,
            readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.refl _)
          hSyscallRet
      · cases hEmpty)
    (hStackBound := by decide)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rSvc tp0 hAlign
      simp only [fstatat_hints, List.mem_singleton] at hMem; subst hMem
      rcases hCall with ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩ | hEmpty
      · dsimp only [svcV4, mkV4GprSpec, matchGprList, sysFstatPreFn, sysFstatPostFn,
          List.map, Arm64Loc.readMachineRegs]
        refine Reaches.mono_pre (Entails.trans (sepConj_elim_right ctx _)
          (by sep_perm :
            (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗ tpidrOwn .discarded tp0 ∗
              (⌜rSvc.x8 = SYS_FSTAT ∧ rSvc.x0 = (fd0.truncate 32).signExtend 64⌝ ∗ preP ∗
                ptsToUninit rSvc.x1 128)) ⊢
            (⌜rSvc.x8 = SYS_FSTAT ∧ rSvc.x0 = (fd0.truncate 32).signExtend 64⌝ ∗
              ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP ∗ ptsToUninit rSvc.x1 128)) ∗
                tpidrOwn .discarded tp0)))) ?_
        refine Reaches.pure_left fun ⟨hx8, hx0⟩ => ?_
        refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
          (Reaches.frame (R := tpidrOwn .discarded tp0) (hsvc pc0 rSvc hAlign hx8 hx0))
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        refine Entails.trans (by sep_perm) (sepConj_mono_right (tpidrOwn .discarded tp0) ?_)
        refine Entails.trans ?_ (sepExists_intro _ 0#64)
        exact Entails.trans (by sep_perm) (sepConj_mono_right _ (pure_sepConj_intro_left rfl (by sep_perm)))
      · cases hEq
      · cases hEmpty)
    (hSvcExiting := by
      intro desc _ hMem hEx; simp only [fstatat_hints, List.mem_singleton] at hMem; subst hMem; simp at hEx)
  have hPersCtx : arm64V4Arch.logic.Persistent ctx :=
    ⟨(instSepPersistentFstatatCtx pl).persistent⟩
  have hLower := Arm64AbiLowerSoundTermTpidrWith.of_refines (hAlloc := by decide) (hCtx := Entails.refl _)
    (hRef := L2.checkRaise_sound_term arm64V4Arch .erased ctx hPersCtx fstatat_l1 fstatat_l2
      L2.L2Hints.default (by intro _ _ h; cases h) (by intro _ _ h; cases h) fstatat_cert2)
    (hLower := hL1)
  have hAbi := abiCallOk_of_abiLowerSoundTermTpidrWith (spec := mainV4) hLower ?_
  · refine AbiCallOk.conseq (Nat.le_refl 240) ?_ ?_ hAbi
    · intro rb
      dsimp only [V4CallSpec.toAbiSpec, mainV4, mkV4GprSpec, matchGprList, fstatatFixedPreFn,
        readCallConvArgs, cc4_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
      exact Entails.refl _
    · intro _ _
      dsimp only [V4CallSpec.toAbiSpec, mainV4, mkV4GprSpec, matchGprList, fstatatFixedPostFn,
        readCallConvArgs, readCallConvRets, cc4_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
      exact Entails.refl _
  · intro tp args ab _
    dsimp only [mainV4, mkV4GprSpec]
    refine matchGprList_elim 4 args _ _ _ fun xs hLen hArgs => ?_
    subst hArgs
    rcases xs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hLen
    dsimp only [fstatatFixedPreFn, allocaRes, allocaResAux, fstatat_l2]
    refine Entails.trans (by sep_perm :
      ((⌜v0 = fd0 ∧ (v0.truncate 32).getLsbD 31 = false ∧ v1 = emptyStrPtr ∧
          v2 = statbuf ∧ v3.truncate 32 = 0x1000#32⌝ ∗
        ptsTo emptyStrPtr .discarded [0#8] ∗ ptsToUninit statbuf 128 ∗ preP) ∗
        (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp)) ⊢
      (⌜v0 = fd0 ∧ (v0.truncate 32).getLsbD 31 = false ∧ v1 = emptyStrPtr ∧
          v2 = statbuf ∧ v3.truncate 32 = 0x1000#32⌝ ∗
        ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗
        (ptsTo emptyStrPtr .discarded [0#8] ∗ ptsToUninit statbuf 128 ∗ preP ∗
          ptsToUninit (ab 0) 128))) ?_
    refine pure_sepConj_elim_left fun ⟨hv0, hmsb, hv1, hv2, hv3⟩ => ?_
    refine pure_sepConj_elim_left fun hab0 => ?_
    subst hv0; subst hv1; subst hv2
    prog_enter; prog_steps
    have hbr1 :
        ((if (BitVec.truncate 32 v3 == 4096#32) = true then
            (BitVec.truncate 32 ((v0 <<< 32).sshiftRight 32)).slt 0#32
          else false) !=
          if (BitVec.truncate 32 v3 == 4096#32) = true then
            evalOvfPred OvfPred.subS W.w32 (BitVec.truncate 32 ((v0 <<< 32).sshiftRight 32)) 0#32
          else true) = false := by
      rw [hv3, shl32_ashr32_eq, sxtw_truncate32_eq, slt_zero_false_of_getLsbD_31_false hmsb,
          evalOvfPred_subS_zero_w32]
      rfl
    simp only [hbr1, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    have hbr2 : (BitVec.zeroExtend 32 [0#8][0] != 0#32) = false := by decide
    simp only [hbr2, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (argBvs := [SYS_FSTAT, (v0.truncate 32).signExtend 64, ab 0])
      (hArgs := by simp [envGetList, envGet, shl32_ashr32_eq, SYS_FSTAT]) (hLen := rfl)
      (F := ptsTo v1 .discarded [0#8] ∗ ptsToUninit v2 128) ?_ ?_
    · refine Entails.trans (by sep_perm :
        (ptsTo v1 .discarded [0#8] ∗ ptsToUninit v2 128 ∗ preP ∗ ptsToUninit (ab 0) 128) ⊢
        ((preP ∗ ptsToUninit (ab 0) 128) ∗ (ptsTo v1 .discarded [0#8] ∗ ptsToUninit v2 128))) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
    · intro r0
      refine Entails.trans (by sep_perm :
        ((⌜r0 = 0#64⌝ ∗ postQ ∗ ptsTo (ab 0) .full kstat) ∗
          (ptsTo v1 .discarded [0#8] ∗ ptsToUninit v2 128)) ⊢
        (⌜r0 = 0#64⌝ ∗ (postQ ∗ ptsTo (ab 0) .full kstat ∗
          ptsTo v1 .discarded [0#8] ∗ ptsToUninit v2 128)))
        (pure_sepConj_elim_left fun hr0 => ?_)
      subst hr0
      rw [ptsTo_kstat128_eq (ab 0) hpad.1, ptsToUninit_split_stat128 v2]
      prog_steps
      rw [slice0_w64_leBytes128_zero (word64OfBytesLE kstat 48),
          ptsTo_w64_zero8_split_48 (v2 + 48#64) (word64OfBytesLE kstat 48)]
      simp only [BitVec.add_assoc]
      change (ptsToU64 (v2 + 48#64) .full _ ∗ ptsToU32 (v2 + 56#64) .full _ ∗
        ptsTo (v2 + 60#64) .full _) ∗ _ ⊢ _
      prog_steps
      rw [slice0_w64_leBytes128_zero (word64OfBytesLE kstat 32),
          ptsTo_w64_zero8_split_64 (v2 + 32#64) (word64OfBytesLE kstat 32),
          slice0_w64_leBytes128_zero (word64OfBytesLE kstat 112),
          ptsTo_w64_zero8_split_64 (v2 + 112#64) (word64OfBytesLE kstat 112)]
      simp only [BitVec.add_assoc]
      have h32_8 : (32#64 + 8#64 : BitVec 64) = 40#64 := by decide
      have h112_8 : (112#64 + 8#64 : BitVec 64) = 120#64 := by decide
      rw [h32_8, h112_8]
      refine wpOps_call_mkV4GprSpec_ret64_erased
        (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
          (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
        (argBvs := [0#64]) (hArgs := by simp [envGetList, envGet]) (hLen := rfl)
        (F := ptsTo v2 .full kstat ∗ ptsTo (ab 0) .full kstat ∗ postQ) ?_ ?_
      · have h0lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
        have hOut :
            ptsTo v2 .full kstat =
              ptsToU64 v2 .full (word64OfBytesLE kstat 0) ∗
              ptsToU64 (v2 + 8#64) .full (word64OfBytesLE kstat 8) ∗
              ptsToU64 (v2 + 16#64) .full (word64OfBytesLE kstat 16) ∗
              ptsToU64 (v2 + 24#64) .full (word64OfBytesLE kstat 24) ∗
              ptsToU64 (v2 + 32#64) .full (word64OfBytesLE kstat 32) ∗
              ptsTo (v2 + 40#64) .full (List.replicate 8 0#8) ∗
              ptsToU64 (v2 + 48#64) .full (word64OfBytesLE kstat 48) ∗
              ptsToU32 (v2 + 56#64) .full (word32OfBytesLE kstat 56) ∗
              ptsTo (v2 + 60#64) .full (List.replicate 4 0#8) ∗
              ptsToU64 (v2 + 64#64) .full (word64OfBytesLE kstat 64) ∗
              ptsToU64 (v2 + 72#64) .full (word64OfBytesLE kstat 72) ∗
              ptsToU64 (v2 + 80#64) .full (word64OfBytesLE kstat 80) ∗
              ptsToU64 (v2 + 88#64) .full (word64OfBytesLE kstat 88) ∗
              ptsToU64 (v2 + 96#64) .full (word64OfBytesLE kstat 96) ∗
              ptsToU64 (v2 + 104#64) .full (word64OfBytesLE kstat 104) ∗
              ptsToU64 (v2 + 112#64) .full (word64OfBytesLE kstat 112) ∗
              ptsTo (v2 + 120#64) .full (List.replicate 8 0#8) := by
          rw [ptsTo_kstat128_eq v2 hpad.1, hpad.2.1, hpad.2.2.1, hpad.2.2.2]
        rw [hOut, ptsTo_kstat128_eq (ab 0) hpad.1]
        dsimp only [syscallRetOkPreFn]
        refine pure_sepConj_intro_left h0lt ?_
        unfold ptsToU64 ptsToU32
        refine Entails.trans (by sep_perm : _ ⊢ (_ ∗ ptsTo v1 .discarded [0#8])) (sepConj_elim_left _ _)
      · intro r1
        dsimp only [syscallRetOkPostFn]
        refine pure_sepConj_elim_left fun hr1 => ?_
        subst hr1
        prog_steps
        have hUninit : ptsTo (ab 0) .full kstat ⊢ |==> ptsToUninit (ab 0) 128 :=
          stackFrame_ptsTo_to_uninit_len hpad.1
        refine Entails.trans (by sep_perm :
          (ptsTo v2 .full kstat ∗ ptsTo (ab 0) .full kstat ∗ postQ) ⊢
          (ptsTo (ab 0) .full kstat ∗ (ptsTo v2 .full kstat ∗ postQ))) ?_
        refine Entails.trans (sepConj_mono_left _ hUninit) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine bupd_mono ?_
        dsimp only [List.map, matchGprList, fstatatFixedPostFn]
        refine Entails.trans ?_ (sepConj_mono
          (pure_sepConj_intro_left hab0 (Entails.of_eq (sepConj_emp _).symm))
          (pure_sepConj_intro_left rfl (Entails.refl _)))
        sep_perm

private theorem fstat_neg_ebadf_atom_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (hpl : FstatPlacement pl) :
    AbiCallOk onExit (pl.atomAddr fstatAtom.id) (fstatCtx pl)
      { stackNeed := 48
        pre := fun rb => ⌜(rb.x0.truncate 32).getLsbD 31 = true⌝ ∗ ErrnoOwn
        post := fun _ rb' => ⌜rb'.x0 = -1#64⌝ ∗ ErrnoOwn } := by
  rcases hpl with ⟨_, ⟨_, hsym_ret, _⟩, hsym_errno, hven14, hven24, hven_ret24⟩
  let ctx := fstatCtx pl
  have hCode : ctx ⊢ CodeAtomLoaded fstatAtom pl := sepConj_elim_left _ _
  have hVen : ctx ⊢ AtomVeneersLoaded fstatAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr hkind
    simp only [fstatAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · cases hkind <;> simp_all
    · cases hkind <;> simp_all
    · exact hven14
    · exact hven24
  have hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec := by
    refine AbiCallOk.mono_ctx ?_ (syscall_ret_sym_full_ok hsym_ret hsym_errno hven_ret24)
    unfold ctx fstatCtx fstatatCtx
    exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__syscall_ret"
    | _ => pl.atomAddr fstatAtom.id
  let stackOf : SymId → Nat
    | 0 => 32
    | _ => 48
  let retV4 := mkV4GprSpec 1 1 1 syscallRetFullPreFn syscallRetFullPostFn
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr fstatNeg_ccTable).withCall 0 1 retV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr fstatNeg_ccTable stackOf)
      rfl (Nat.le_refl 32)
      (fun _ => by dsimp only [aapcs64GprVals, syscallRetFullPreFn, syscallRetSpec]; exact Entails.refl _)
      (fun _ _ => by dsimp only [aapcs64GprVals, syscallRetFullPostFn, syscallRetSpec]; exact Entails.refl _)
      hSyscallRet
  let P : MidProg := MidProg.add MidProg.empty 1 { fn := fstatNeg_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    refine (fstatNeg_lowerSoundWith onExit pl ctx envCtx 32 (fun _ => 32) hCode hVen ?_ ?_).forget
    · intro d hd; simp only [fstatNeg_hints, List.mem_singleton] at hd; subst hd; exact Nat.le_refl 32
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [fstatNeg_hints, List.mem_singleton] at hMem; subst hMem
      have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret") (V4CallSpec.toCallSpec sig spec) at hFn
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked rfl (Nat.le_refl 48)
    (fun xs => match xs with | [x0, _] => ⌜(x0.truncate 32).getLsbD 31 = true⌝ ∗ ErrnoOwn | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => ⌜r0 = -1#64⌝ ∗ ErrnoOwn | _ => ⌜False⌝)
    (fun _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun hneg => ?_)
  prog_inline; intro ab _; prog_steps
  rw [and_bit31_ne_zero_of_getLsbD_31 hneg]
  simp only [↓reduceIte]
  prog_steps
  refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext)
    (preFn := syscallRetFullPreFn) (postFn := syscallRetFullPostFn)
    (xs := [-9#64]) (F := emp) (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
    (by simp [envGetList, envGet]) rfl (Entails.of_eq (sepConj_emp _).symm) ?_
  intro r0
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  dsimp only [syscallRetFullPostFn]
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (pure_sepConj_elim_left fun hr0 => ?_)
  have hlt : ¬((-9#64 : BitVec 64) < syscallErrThreshold) := by decide
  simp only [hlt, ↓reduceIte] at hr0
  prog_steps
  dsimp only [matchGprList]
  exact pure_sepConj_intro_left hr0 (Entails.refl _)

private theorem fstat_nonneg_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (fd0 statbuf : BitVec 64) (preP postQ : SepProp) (kstat : List (BitVec 8))
    (hpl : FstatPlacement pl)
    (hfstatat : AbiCallOk onExit (pl.symAddr "__fstatat") (fstatCtx pl)
      { stackNeed := 240
        pre := fun rb =>
          ⌜rb.x0 = fd0 ∧ (rb.x0.truncate 32).getLsbD 31 = false ∧
            rb.x1 = pl.atomAddr fstat_str1_8Atom.id ∧
            rb.x2 = statbuf ∧ rb.x3.truncate 32 = 0x1000#32⌝ ∗
          ptsTo (pl.atomAddr fstat_str1_8Atom.id) .discarded [0#8] ∗ ptsToUninit statbuf 128 ∗ preP
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ ptsTo statbuf .full kstat ∗ postQ }) :
    AbiCallOk onExit (pl.atomAddr fstatAtom.id) (fstatCtx pl)
      { stackNeed := 240
        pre := fun rb =>
          ⌜rb.x0 = fd0 ∧ (rb.x0.truncate 32).getLsbD 31 = false ∧ rb.x1 = statbuf⌝ ∗
          ptsToUninit statbuf 128 ∗ preP
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ ptsTo statbuf .full kstat ∗ postQ } := by
  rcases hpl with ⟨_, _, _, hven14, hven24, _⟩
  let ctx := fstatCtx pl
  have hCode : ctx ⊢ CodeAtomLoaded fstatAtom pl := sepConj_elim_left _ _
  have hVen : ctx ⊢ AtomVeneersLoaded fstatAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr hkind
    simp only [fstatAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · cases hkind <;> simp_all
    · cases hkind <;> simp_all
    · exact hven14
    · exact hven24
  have hStrRo : ctx ⊢ ptsTo (pl.atomAddr fstat_str1_8Atom.id) .discarded [0#8] := by
    have hRo : ctx ⊢ RODataAtomLoaded fstat_str1_8Atom pl :=
      Entails.trans (by unfold ctx fstatCtx; sep_perm) (sepConj_elim_left _ _)
    have hSl := RODataAtomLoaded.to_ptsTo_slice (atom := fstat_str1_8Atom) (pl := pl)
      (off := 0) (len := 1) (by decide) (by decide) (by decide)
    have hBytes : (fstat_str1_8Atom.bytes.drop 0).take 1 = [0#8] := by decide
    rw [BitVec.add_zero, hBytes] at hSl
    exact Entails.trans hRo hSl
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr fstat_str1_8Atom.id
    | 1 => pl.symAddr "__fstatat"
    | _ => pl.atomAddr fstatAtom.id
  let stackOf : SymId → Nat
    | 1 => 240
    | _ => 240
  let fstatatV4 := mkV4GprSpec 1 4 1
    (fstatatFixedPreFn fd0 (pl.atomAddr fstat_str1_8Atom.id) statbuf preP)
    (fstatatFixedPostFn statbuf kstat postQ)
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr fstatNonneg_ccTable).withCall 1 1 fstatatV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr fstatNonneg_ccTable stackOf)
      rfl (Nat.le_refl 240)
      (fun _ => by dsimp only [aapcs64GprVals, fstatatFixedPreFn]; exact Entails.refl _)
      (fun _ _ => by dsimp only [aapcs64GprVals, fstatatFixedPostFn]; exact Entails.refl _)
      hfstatat
  let P : MidProg := MidProg.add MidProg.empty 2 { fn := fstatNonneg_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx hSymAddr _ _ hEnv => ?_
    refine (fstatNonneg_lowerSoundWith onExit pl ctx envCtx 240 (fun _ => 240) hCode hVen ?_ ?_ ?_).forget
    · intro d hd; simp only [fstatNonneg_hints, List.mem_singleton] at hd; subst hd; exact Nat.le_refl 240
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [fstatNonneg_hints, List.mem_singleton] at hMem; subst hMem
      have hFn := hEnv 1 1 calleeCc sig spec hLk hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "__fstatat") (V4CallSpec.toCallSpec sig spec) at hFn
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
    · intro desc hMem
      simp only [fstatNonneg_hints, List.mem_singleton] at hMem; subst hMem
      rw [hSymAddr]
      simp [ext, symAddr, Arm64EnvCtx.empty,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, fstat_str1_8Atom]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked rfl (Nat.le_refl 240)
    (fun xs => match xs with
      | [x0, x1] => ⌜x0 = fd0 ∧ (x0.truncate 32).getLsbD 31 = false ∧ x1 = statbuf⌝ ∗
          ptsToUninit statbuf 128 ∗ preP
      | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ ptsTo statbuf .full kstat ∗ postQ | _ => ⌜False⌝)
    (fun _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_mono_left _ hStrRo) ?_
  refine Entails.trans (by sep_perm :
    (ptsTo (pl.atomAddr fstat_str1_8Atom.id) .discarded [0#8] ∗
      (⌜x0 = fd0 ∧ (x0.truncate 32).getLsbD 31 = false ∧ x1 = statbuf⌝ ∗
        ptsToUninit statbuf 128 ∗ preP)) ⊢
    (⌜x0 = fd0 ∧ (x0.truncate 32).getLsbD 31 = false ∧ x1 = statbuf⌝ ∗
      (ptsTo (pl.atomAddr fstat_str1_8Atom.id) .discarded [0#8] ∗
        ptsToUninit statbuf 128 ∗ preP)))
    (pure_sepConj_elim_left fun ⟨hx0, hmsb, hx1⟩ => ?_)
  subst hx0; subst hx1
  prog_inline; intro ab _; prog_steps
  rw [and_bit31_eq_zero_of_getLsbD_31 hmsb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps
  refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
    (preFn := fstatatFixedPreFn x0 (pl.atomAddr fstat_str1_8Atom.id) x1 preP)
    (postFn := fstatatFixedPostFn x1 kstat postQ)
    (xs := [x0, pl.atomAddr fstat_str1_8Atom.id, x1, 0x1000#64]) (F := emp) (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
    (by simp [envGetList, envGet]; rfl) rfl ?_ ?_
  · refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, hmsb, rfl, rfl, by decide⟩ (Entails.refl _))
  · intro r0
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    dsimp only [matchGprList]; exact Entails.refl _

/-! ## 6. Exported Interactive `fstat` Contracts -/

public section

/-- Placement-generic ProofLib V5 (`MidProg`) combinator for musl `fstat` on non-negative fds
    parameterized by any `SYS_fstat` transition returning a zero-padded 128-byte `kstat` buffer. -/
theorem fstat_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    {kstat : MachineRegs → List (BitVec 8)}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : FstatPlacement pl)
    (hpad : ∀ rb, Φ rb → KstatZeroPadded (kstat rb))
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb →
      rSvc.x8 = SYS_FSTAT →
      rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb ∗ ptsToUninit rSvc.x1 128))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          (regsOwn { rSvc with x0 := 0#64 } ∗ Q rb ∗ ptsTo rSvc.x1 .full (kstat rb)))) :
    AbiCallOk onExit (pl.symAddr "fstat") (fstatCtx pl)
      { stackNeed := 240
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).getLsbD 31 = false ∧ Φ rb⌝ ∗
          (ptsToUninit rb.x1 128 ∗ P rb)
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ (ptsTo rb.x1 .full (kstat rb) ∗ Q rb) } := by
  have hsym := hpl.1
  have hplAt := hpl.2.1
  rw [hsym, AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  dsimp only
  refine Reaches.mono_pre
    (P' := ⌜(rb0.x0.truncate 32).getLsbD 31 = false ∧ Φ rb0⌝ ∗
      (fstatCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ (ptsToUninit rb0.x1 128 ∗ P rb0)))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hmsb, hPhi⟩ => ?_)
  have hfstatat0 := fstatat_fixed_ok pl rb0.x0 (pl.atomAddr fstat_str1_8Atom.id) rb0.x1
    (P rb0) (Q rb0) (kstat rb0) hplAt (hpad rb0 hPhi)
    (fun pc rSvc hAl hx8 hx0 => hsvc pc rb0 rSvc hAl hPhi hx8 hx0)
  have hfstatat : AbiCallOk onExit (pl.symAddr "__fstatat") (fstatCtx pl) _ :=
    AbiCallOk.mono_ctx
      (by unfold fstatCtx; exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)) hfstatat0
  have hfstat := fstat_nonneg_fixed_ok pl rb0.x0 rb0.x1 (P rb0) (Q rb0) (kstat rb0) hpl hfstatat
  rw [AbiCallOk.def_iff] at hfstat
  refine Reaches.conseq ?_ (fun _ => ?_) (hfstat rb0 cap hsp hcap)
  · dsimp only
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨rfl, hmsb, rfl⟩ (Entails.refl _))))
  · dsimp only
    exact sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (by sep_perm)))

/-- Interactive `fstat(0, statbuf)` on open `stdinInteractive`. -/
theorem fstat_stdio_0_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : FstatPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    let statBytes := match kIn with
      | .regFile => encodeGenericStatOfEntry (.file (List.replicate (pos + avail.length + queue.flatten.length) 0#8))
      | k => AtomSep.encodeGenericStdioStat k
    AbiCallOk onExit (pl.symAddr "fstat") (fstatCtx pl)
      { stackNeed := 240
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3⌝ ∗
          (ptsToUninit rb.x1 128 ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          (ptsTo rb.x1 .full statBytes ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes) } := by
  intro statBytes
  have hpad : KstatZeroPadded statBytes := by
    dsimp only [statBytes]
    cases kIn with
    | regFile => exact kstatZeroPadded_encodeGenericStatOfEntry _
    | pipe => exact kstatZeroPadded_encodeGenericStdioStat .pipe
    | tty => exact kstatZeroPadded_encodeGenericStdioStat .tty
  have h := fstat_generic_sym_ok (onExit := onExit)
    (Φ := fun rb => rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3)
    (P := fun _ => stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (Q := fun _ => stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (kstat := fun _ => statBytes)
    hpl (fun _ _ => hpad)
    (fun pc rb rSvc hAl ⟨h0, hopen⟩ hnr hx0 => by
      have hfd0 : rSvc.x0.truncate 32 = 0#32 := by rw [hx0, sxtw_truncate32_eq, h0]
      exact Reaches.step_sys_fstat_stdio_0_uninit hAl hnr hfd0 hopen allBytes)
  refine AbiCallOk.conseq (Nat.le_refl 240) ?_ ?_ h
  · intro rb
    dsimp only
    refine pure_sepConj_elim_left fun ⟨h0, hopen⟩ => ?_
    have hmsb : (rb.x0.truncate 32).getLsbD 31 = false := by rw [h0]; decide
    exact pure_sepConj_intro_left ⟨hmsb, h0, hopen⟩ (Entails.refl _)
  · intro _ _; exact Entails.refl _

/-- Interactive `fstat(fd, statbuf)` on an open `.stdio` file descriptor (`fdOwn`). -/
theorem fstat_stdio_fd_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : FstatPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    let k := if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut
    let statBytes := match k with
      | .regFile => encodeGenericStatOfEntry (.file (List.replicate (pos + avail.length + queue.flatten.length) 0#8))
      | k' => AtomSep.encodeGenericStdioStat k'
    AbiCallOk onExit (pl.symAddr "fstat") (fstatCtx pl)
      { stackNeed := 240
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧ desc.kind = .stdio⌝ ∗
          (ptsToUninit rb.x1 128 ∗ fdOwn fd dq desc ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          (ptsTo rb.x1 .full statBytes ∗ fdOwn fd dq desc ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes) } := by
  intro k statBytes
  have hpad : KstatZeroPadded statBytes := by
    dsimp only [statBytes]
    cases k with
    | regFile => exact kstatZeroPadded_encodeGenericStatOfEntry _
    | pipe => exact kstatZeroPadded_encodeGenericStdioStat .pipe
    | tty => exact kstatZeroPadded_encodeGenericStdioStat .tty
  have h := fstat_generic_sym_ok (onExit := onExit)
    (Φ := fun rb => (rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧ desc.kind = .stdio)
    (P := fun _ => fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (Q := fun _ => fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (kstat := fun _ => statBytes)
    hpl (fun _ _ => hpad)
    (fun pc rb rSvc hAl ⟨hfd, hlt, hkind⟩ hnr hx0 => by
      have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by
        rw [hx0, zeroExtend_truncate_sxtw, hfd]
      have hstep := Reaches.step_sys_fstat_stdio_fd_uninit (onExit := onExit)
        (dq := dq) (pos := pos) (avail := avail) (queue := queue)
        (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed)
        hAl hnr hfd' hlt hkind allBytes
      dsimp only at hstep
      exact Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep)
  refine AbiCallOk.conseq (Nat.le_refl 240) ?_ ?_ h
  · intro rb
    dsimp only
    refine pure_sepConj_elim_left fun ⟨hfd, hlt, hkind⟩ => ?_
    exact pure_sepConj_intro_left ⟨getLsbD_31_false_of_zext_lt hfd hlt, hfd, hlt, hkind⟩ (Entails.refl _)
  · intro _ _; exact Entails.refl _

/-- Interactive `fstat(fd, statbuf)` on an open `.localFile` or `.localDir` descriptor. -/
theorem fstat_file_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dqFd dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree)
    (hpl : FstatPlacement pl) :
    let inode :=
      match tree.inodes desc.ino with
      | some i => i
      | none   => if desc.kind == .localDir then FsInode.ofFsEntry .dir else FsInode.ofFsEntry (.file [])
    let statBytes := encodeLinuxStat desc.ino inode (tree.linkCount desc.ino)
    AbiCallOk onExit (pl.symAddr "fstat") (fstatCtx pl)
      { stackNeed := 240
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
            (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
          (ptsToUninit rb.x1 128 ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree)
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          (ptsTo rb.x1 .full statBytes ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree) } := by
  intro inode statBytes
  have h := fstat_generic_sym_ok (onExit := onExit)
    (Φ := fun rb => (rb.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
      (desc.kind = .localFile ∨ desc.kind = .localDir))
    (P := fun _ => fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree)
    (Q := fun _ => fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree)
    (kstat := fun _ => statBytes)
    hpl (fun _ _ => kstatZeroPadded_encodeLinuxStat desc.ino inode (tree.linkCount desc.ino))
    (fun pc rb rSvc hAl ⟨hfd, hpos, hlt, hkind⟩ hnr hx0 => by
      have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by
        rw [hx0, zeroExtend_truncate_sxtw, hfd]
      have hstep := Reaches.step_sys_fstat_file_uninit (onExit := onExit)
        (dqFd := dqFd) (dqFs := dqFs) (tree := tree)
        hAl hnr hfd' hpos hlt hkind
      dsimp only at hstep
      exact Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep)
  refine AbiCallOk.conseq (Nat.le_refl 240) ?_ ?_ h
  · intro rb
    dsimp only
    refine pure_sepConj_elim_left fun ⟨hfd, hpos, hlt, hkind⟩ => ?_
    exact pure_sepConj_intro_left ⟨getLsbD_31_false_of_zext_lt hfd hlt, hfd, hpos, hlt, hkind⟩
      (Entails.refl _)
  · intro _ _; exact Entails.refl _

/-- Negative-fd `fstat(fd, statbuf)` returning `-1` with `ErrnoOwn` without issuing `SVC #0`. -/
theorem fstat_neg_ebadf_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hpl : FstatPlacement pl) :
    AbiCallOk onExit (pl.symAddr "fstat") (fstatCtx pl)
      { stackNeed := 48
        pre := fun rb => ⌜(rb.x0.truncate 32).getLsbD 31 = true⌝ ∗ ErrnoOwn
        post := fun _ rb' => ⌜rb'.x0 = -1#64⌝ ∗ ErrnoOwn } :=
  AbiCallOk.of_sym_eq hpl.1 (fstat_neg_ebadf_atom_ok pl hpl)

end -- public section

end VerifiedLibraries.MuslRust.Interactive
