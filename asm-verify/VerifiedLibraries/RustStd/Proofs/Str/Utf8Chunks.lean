/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8LossyPure
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Str.Utf8LossyAtoms
import VerifiedLibraries.RustStd.Generated.Str.Utf8ChunksBodyDecomp

/-!
# Canonical `core::str::lossy::Utf8Chunks::next` Template (`VerifiedLibraries.RustStd.Proofs.Str.Utf8Chunks`)

Reusable placement-generic, byte-matched ProofLib V5 Tier-1 (`Mem2RegPlan.empty` + `BufReaches`)
verification of the 448-byte (`112`-instruction, zero-callee) AArch64 body emitted by `rustc` for
`_RNvXs2_NtNtCs2kXltWtc1W_4core3str5lossyNtB5_10Utf8ChunksNtNtNtNtB9_4iter6traits8iterator8Iterator4next`.

Supports BOTH AArch64 linker address-materialization variants for the `UTF8_CHAR_WIDTH` table at
`+0x10..+0x14`:
1. **Unrelaxed / relaxable `ADRP + ADD` (`Utf8ChunksNextAdrpAtomOk`)**: `+0x10 adrp x13; +0x14 add x13`
   with `.adrpHi21`/`.addLo12` (whose `CodeAtomLoaded` transparently covers both unrelaxed
   `ADRP + ADD` and `ld.lld`-relaxed `NOP + ADR` realizations in linked binaries), and
2. **Explicitly relaxed `NOP + ADR` (`Utf8ChunksNextAdrAtomOk`)**: `+0x10 nop; +0x14 adr x13` with
   `.adrPrelLo21`.

The shared relocation-free 104-instruction loop/body (`+0x20..+0x1c0`) is verified once over
`utf8ChunksNextBodyCanonAtom` (`utf8ChunksNextBody_l2`) on ProofLib V5 Tier 1 (`BufReaches`) via
`CodeAtomLoaded.sliceSubAtom_noReloc`, yielding:
- full RFC 3629 `utf8ChunksNextSpec` matching `Pure.utf8ChunkNext bs` parameterized over the
  256-byte `UTF8_CHAR_WIDTH` table (`Pure.utf8WidthTabBytes`) and 1-byte `0x00` sentinel (`[0#8]`),
- zero-table pure-ASCII corollary `utf8ChunksNextAsciiSpec` (`∀ b ∈ bs, b.toNat < 0x80`),
- generic preamble lifters `utf8ChunksNext_of_preamble` / `utf8ChunksNext_ascii_of_preamble` plus
  turnkey `utf8ChunksNext_adrp_atom_ok`, `utf8ChunksNext_adrp_ascii_atom_ok`,
  `utf8ChunksNext_adr_atom_ok`, and `utf8ChunksNext_adr_ascii_atom_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.Str.Utf8ChunksBodyDecomp

/-! ## 1. Canonical Instruction Words, Bytes & Atom Predicates -/

/-- Canonical symbol name of `<core::str::lossy::Utf8Chunks as Iterator>::next`. -/
abbrev utf8ChunksNextSym : String :=
  "_RNvXs2_NtNtCs2kXltWtc1W_4core3str5lossyNtB5_10Utf8ChunksNtNtNtNtB9_4iter6traits8iterator8Iterator4next"

/-- Relocation-free 4-word entry prefix (`+0x00..+0x0c`) shared by both linker variants. -/
@[expose] def utf8ChunksNextPrefixWords : List (BitVec 32) :=
  [ 0xf940040a#32, 0xb4000daa#32, 0xf9400009#32, 0xaa1f03eb#32 ]

/-- Byte encoding of `utf8ChunksNextPrefixWords` (`16` bytes). -/
@[expose] def utf8ChunksNextPrefixBytes : List (BitVec 8) :=
  utf8ChunksNextPrefixWords.flatMap Arm64.leBytes32

/-- Relocation-free 104-word loop/body (`+0x20..+0x1bc`) shared by both linker variants. -/
@[expose] def utf8ChunksNextBodyWords : List (BitVec 32) :=
  [ 0x14000005#32, 0x9100116c#32, 0xeb0a019f#32, 0xaa0c03eb#32, 0x54000b42#32, 0x38eb692f#32,
    0x9100056c#32, 0x36ffff6f#32, 0x92401df0#32, 0x12001def#32, 0x387069b0#32, 0x7100121f#32,
    0x54000320#32, 0x71000e1f#32, 0x54000160#32, 0x71000a1f#32, 0x540009c1#32, 0x8b0c012f#32,
    0xeb0a019f#32, 0x9a8e31ef#32, 0x39c001ef#32, 0x310101ff#32, 0x5400090a#32, 0x9100096c#32,
    0x17ffffea#32, 0x8b0c0130#32, 0xeb0a019f#32, 0x9a8e3210#32, 0x710381ff#32, 0x39400210#32,
    0x54000260#32, 0x13001e10#32, 0x7103b5ff#32, 0x54000301#32, 0x3101861f#32, 0x540003cd#32,
    0x1400003a#32, 0x8b0c0130#32, 0xeb0a019f#32, 0x9a8e3210#32, 0x7103c1ff#32, 0x39400210#32,
    0x54000160#32, 0x7103d1ff#32, 0x540003c1#32, 0x13001e0f#32, 0x3101c5ff#32, 0x5400042d#32,
    0x1400002e#32, 0x121b0a0f#32, 0x710281ff#32, 0x540001c0#32, 0x1400002a#32, 0x5102420f#32,
    0x7100c1ff#32, 0x54000323#32, 0x14000026#32, 0x510385f1#32, 0x7100323f#32, 0x54000083#32,
    0x121f19ef#32, 0x7103b9ff#32, 0x54000401#32, 0x3101021f#32, 0x540003ca#32, 0x9100096c#32,
    0x8b0c012f#32, 0xeb0a019f#32, 0x9a8e31ef#32, 0x39c001ef#32, 0x310101ff#32, 0x540002ea#32,
    0x91000d6c#32, 0x17ffffb9#32, 0x5103c5ef#32, 0x710009ff#32, 0x54000248#32, 0x13001e0f#32,
    0x310101ff#32, 0x540001ea#32, 0x9100096c#32, 0x8b0c012f#32, 0xeb0a019f#32, 0x9a8e31ef#32,
    0x39c001ef#32, 0x310105ff#32, 0x5400010c#32, 0x91000d6c#32, 0x8b0c012f#32, 0xeb0a019f#32,
    0x9a8e31ef#32, 0x39c001ef#32, 0x310105ff#32, 0x54fff48d#32, 0x8b0c012d#32, 0xcb0c014a#32,
    0xa9002d09#32, 0xa900280d#32, 0x8b0b0129#32, 0xcb0b018a#32, 0xa9012909#32, 0xd65f03c0#32,
    0xf900011f#32, 0xd65f03c0#32 ]

/-- Byte encoding of `utf8ChunksNextBodyWords` (`416` bytes). -/
@[expose] def utf8ChunksNextBodyBytes : List (BitVec 8) :=
  utf8ChunksNextBodyWords.flatMap Arm64.leBytes32

/-- Canonical 112-word `Utf8Chunks::next` template for the unrelaxed / relaxable `ADRP + ADD`
    variant (`+0x10 adrp x13; +0x14 add x13; +0x18 adrp x14; +0x1c add x14`). -/
@[expose] def utf8ChunksNextAdrpTemplateWords : List (BitVec 32) :=
  utf8ChunksNextPrefixWords ++
    [ 0x9000000d#32, 0x910001ad#32, 0x9000000e#32, 0x910001ce#32 ] ++
    utf8ChunksNextBodyWords

/-- Byte encoding of `utf8ChunksNextAdrpTemplateWords` (`448` bytes). -/
@[expose] def utf8ChunksNextAdrpTemplateBytes : List (BitVec 8) :=
  utf8ChunksNextAdrpTemplateWords.flatMap Arm64.leBytes32

/-- Canonical 112-word `Utf8Chunks::next` template for the explicitly relaxed `NOP + ADR`
    variant (`+0x10 nop; +0x14 adr x13; +0x18 adrp x14; +0x1c add x14`). -/
@[expose] def utf8ChunksNextAdrTemplateWords : List (BitVec 32) :=
  utf8ChunksNextPrefixWords ++
    [ 0xd503201f#32, 0x1000000d#32, 0x9000000e#32, 0x910001ce#32 ] ++
    utf8ChunksNextBodyWords

/-- Byte encoding of `utf8ChunksNextAdrTemplateWords` (`448` bytes). -/
@[expose] def utf8ChunksNextAdrTemplateBytes : List (BitVec 8) :=
  utf8ChunksNextAdrTemplateWords.flatMap Arm64.leBytes32

/-- Expected relocation list for the unrelaxed / relaxable `ADRP + ADD` `Utf8Chunks::next` atom. -/
@[expose] def utf8ChunksNextAdrpRelocsOf (tabTarget : TargetRef) (tabAddend : Int)
    (zeroTarget : TargetRef) (zeroAddend : Int) : List RelocSite :=
  [ { offset := 0x10, kind := .adrpHi21, target := tabTarget, addend := tabAddend },
    { offset := 0x14, kind := .addLo12, target := tabTarget, addend := tabAddend },
    { offset := 0x18, kind := .adrpHi21, target := zeroTarget, addend := zeroAddend },
    { offset := 0x1c, kind := .addLo12, target := zeroTarget, addend := zeroAddend } ]

/-- Expected relocation list for the explicitly relaxed `NOP + ADR` `Utf8Chunks::next` atom. -/
@[expose] def utf8ChunksNextAdrRelocsOf (tabTarget : TargetRef) (tabAddend : Int)
    (zeroTarget : TargetRef) (zeroAddend : Int) : List RelocSite :=
  [ { offset := 0x14, kind := .adrPrelLo21, target := tabTarget, addend := tabAddend },
    { offset := 0x18, kind := .adrpHi21, target := zeroTarget, addend := zeroAddend },
    { offset := 0x1c, kind := .addLo12, target := zeroTarget, addend := zeroAddend } ]

/-- Shape-matching predicate for an `ADRP + ADD` (or `ld.lld`-relaxable) `Utf8Chunks::next` atom. -/
structure Utf8ChunksNextAdrpAtomOk (tabTarget : TargetRef) (tabAddend : Int)
    (zeroTarget : TargetRef) (zeroAddend : Int) (atom : CodeAtom) : Prop where
  align_ok : Nat.max atom.align 4 % 4 = 0 := by decide
  bytes_ok : atom.bytes = utf8ChunksNextAdrpTemplateBytes := by decide
  relocs_ok : atom.relocs = utf8ChunksNextAdrpRelocsOf tabTarget tabAddend zeroTarget zeroAddend :=
    by rfl

/-- Shape-matching predicate for an explicitly relaxed `NOP + ADR` `Utf8Chunks::next` atom. -/
structure Utf8ChunksNextAdrAtomOk (tabTarget : TargetRef) (tabAddend : Int)
    (zeroTarget : TargetRef) (zeroAddend : Int) (atom : CodeAtom) : Prop where
  align_ok : Nat.max atom.align 4 % 4 = 0 := by decide
  bytes_ok : atom.bytes = utf8ChunksNextAdrTemplateBytes := by decide
  relocs_ok : atom.relocs = utf8ChunksNextAdrRelocsOf tabTarget tabAddend zeroTarget zeroAddend :=
    by rfl

/-! ## 2. Public `AbiSpec` Contracts (`utf8ChunksNextSpec` & `utf8ChunksNextAsciiSpec`) -/

/-- Exact AAPCS64 `sret` postcondition on `(outPtr, iterPtr)` for `Utf8Chunks::next` over `bs`. -/
@[expose] def utf8ChunksNextOut (outPtr iterPtr srcPtr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  match Pure.utf8ChunkNext bs with
  | none =>
    ptsToU64 iterPtr .full srcPtr ∗
    ptsToU64 (iterPtr + 8#64) .full 0#64 ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToUninit (outPtr + 8#64) 24
  | some (valid, invalid, rest) =>
    ptsToU64 iterPtr .full (srcPtr + BitVec.ofNat 64 (valid.length + invalid.length)) ∗
    ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
    ptsToU64 outPtr .full srcPtr ∗
    ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 valid.length) ∗
    ptsToU64 (outPtr + 16#64) .full (srcPtr + BitVec.ofNat 64 valid.length) ∗
    ptsToU64 (outPtr + 24#64) .full (BitVec.ofNat 64 invalid.length)

/-- Full AAPCS64 `sret` contract for `core::str::lossy::Utf8Chunks::next` over arbitrary byte
    slices `bs`, parameterized over the 256-byte `UTF8_CHAR_WIDTH` table (`Pure.utf8WidthTabBytes`)
    and the 1-byte `0x00` sentinel (`[0#8]`). -/
@[expose] def utf8ChunksNextSpec (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = iterPtr ∧
      bs.length < 2 ^ 63 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      iterPtr.toNat + 16 ≤ 2 ^ 64 ∧
      tabAddr.toNat + 256 ≤ 2 ^ 64 ∧
      zeroAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsToU64 iterPtr .full srcPtr ∗
    ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo srcPtr dqSrc bs ∗
    ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗
    ptsTo zeroAddr dqZero [0#8]
  post := fun _ _ =>
    ptsTo srcPtr dqSrc bs ∗
    ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗
    ptsTo zeroAddr dqZero [0#8] ∗
    utf8ChunksNextOut outPtr iterPtr srcPtr bs

#derive_abi_frames utf8ChunksNextSpec

/-- Zero-table pure-ASCII AAPCS64 `sret` contract for `core::str::lossy::Utf8Chunks::next`
    (`∀ b ∈ bs, b.toNat < 0x80`), requiring neither the 256-byte width table nor the `0x00`
    sentinel in memory. -/
@[expose] def utf8ChunksNextAsciiSpec (outPtr iterPtr srcPtr : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = iterPtr ∧
      (∀ b ∈ bs, b.toNat < 0x80) ∧
      bs.length < 2 ^ 63 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      iterPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsToU64 iterPtr .full srcPtr ∗
    ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo srcPtr dqSrc bs
  post := fun _ _ =>
    ptsTo srcPtr dqSrc bs ∗
    utf8ChunksNextOut outPtr iterPtr srcPtr bs

#derive_abi_frames utf8ChunksNextAsciiSpec

/-! ## 3. Shared Pure Helpers & Canonical Body Placement -/

private def utf8ChunksPrefixCanonId : AtomId := ⟨"__ruststd_utf8_chunks_prefix", 0⟩

private def utf8ChunksPrefixCanonAtom : CodeAtom where
  id := utf8ChunksPrefixCanonId
  debugName := ".text.utf8_chunks_next_prefix"
  align := 4
  bytes := utf8ChunksNextPrefixBytes
  relocs := []

private def bodyPlacement (pl : LinkPlacement) (parentId : AtomId) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      if id == utf8ChunksNextBodyCanonId then pl.atomAddr parentId + 0x20#64
      else if id == utf8ChunksPrefixCanonId then pl.atomAddr parentId
      else pl.atomAddr id }

private theorem uc_body_bytes_eq :
    utf8ChunksNextBodyCanonAtom.bytes = utf8ChunksNextBodyBytes := by
  decide +kernel

private theorem uc_flatMap_leBytes32_length (ws : List (BitVec 32)) :
    (ws.flatMap Arm64.leBytes32).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change (Arm64.leBytes32 w ++ rest.flatMap Arm64.leBytes32).length = 4 * (rest.length + 1)
    rw [List.length_append, ih]
    change 4 + 4 * rest.length = 4 * (rest.length + 1); omega

private theorem uc_word32OfBytesLE_flatMap (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    word32OfBytesLE (ws.flatMap Arm64.leBytes32) (4 * i) = ws[i]'hi := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, List.getElem_cons_zero]
      unfold word32OfBytesLE Arm64.leBytes32
      simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Nat.zero_add]
      bv_solve
    | succ k =>
      have hdrop : ∀ (a b c d : BitVec 8) (xs : List (BitVec 8)) (n : Nat),
          (a :: b :: c :: d :: xs).getD (4 * (k + 1) + n) 0#8 = xs.getD (4 * k + n) 0#8 := by
        intro a b c d xs n
        have hidx : 4 * (k + 1) + n = (4 * k + n) + 4 := by omega
        rw [hidx]; rfl
      unfold word32OfBytesLE
      simp only [List.flatMap_cons, Arm64.leBytes32, List.cons_append, List.nil_append,
        hdrop, List.getElem_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

private theorem uc_prefix_len : utf8ChunksNextPrefixBytes.length = 16 := by
  rw [utf8ChunksNextPrefixBytes, uc_flatMap_leBytes32_length]; decide

private theorem uc_body_len : utf8ChunksNextBodyBytes.length = 416 := by
  rw [utf8ChunksNextBodyBytes, uc_flatMap_leBytes32_length]; decide

private theorem uc_template_shape (mid : List (BitVec 32)) (hmid : mid.length = 4) :
    let bs := (utf8ChunksNextPrefixWords ++ mid ++ utf8ChunksNextBodyWords).flatMap Arm64.leBytes32
    bs.length = 448 ∧ bs.take 16 = utf8ChunksNextPrefixBytes ∧ bs.drop 32 = utf8ChunksNextBodyBytes := by
  dsimp only []
  have hml : (mid.flatMap Arm64.leBytes32).length = 16 := by
    rw [uc_flatMap_leBytes32_length, hmid]
  have hfl : (utf8ChunksNextPrefixWords ++ mid ++ utf8ChunksNextBodyWords).flatMap Arm64.leBytes32 =
      utf8ChunksNextPrefixBytes ++ mid.flatMap Arm64.leBytes32 ++ utf8ChunksNextBodyBytes := by
    simp [List.flatMap_append, utf8ChunksNextPrefixBytes, utf8ChunksNextBodyBytes]
  rw [hfl]
  refine ⟨?_, ?_, ?_⟩
  · simp [List.length_append, uc_prefix_len, hml, uc_body_len]
  · rw [List.append_assoc, List.take_left' uc_prefix_len]
  · rw [List.drop_left' (by simp [List.length_append, uc_prefix_len, hml])]

/-! ### BitVec 8 Decision Lemmas (all 256 byte values checked once by `Pure.ofAllByte8Forall`) -/

private theorem uc_b3_ascii_cond (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64 &&& 2147483648#64 == 0#64) = decide (b ≤ 0x7f#8) := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_b4_idx (b : BitVec 8) :
    (b.signExtend 32).zeroExtend 64 &&& 255#64 = BitVec.ofNat 64 b.toNat := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_b4_b0 (b : BitVec 8) :
    (b.signExtend 32 &&& 255#32).zeroExtend 64 = b.zeroExtend 64 := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_tab_w_trunc (b : BitVec 8) :
    (BitVec.ofNat 8 (Pure.expectedUtf8Width b.toNat)).zeroExtend 32 =
      BitVec.ofNat 32 (Pure.expectedUtf8Width b.toNat) := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_tab_getElem (b : BitVec 8) :
    Pure.utf8WidthTabBytes[b.toNat]'(by rw [Pure.utf8WidthTabBytes_length]; exact b.isLt) =
      BitVec.ofNat 8 (Pure.expectedUtf8Width b.toNat) := by
  simp only [Pure.utf8WidthTabBytes, List.getElem_map, List.getElem_range]

private theorem uc_is_cont_64 (b : BitVec 8) :
    ((b.signExtend 32 + 64#32).slt 0#32 !=
      evalOvfPred .addS .w32 (b.signExtend 32) 64#32) =
      Pure.isCont b := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_sxtb32 (b : BitVec 8) :
    BitVec.sshiftRight ((b.zeroExtend 64).truncate 32 <<< 24) 24 =
      b.signExtend 32 := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_sxtb32_zext (b : BitVec 8) :
    (BitVec.sshiftRight ((b.zeroExtend 64).truncate 32 <<< 24) 24).zeroExtend 64 =
      (b.signExtend 32).zeroExtend 64 := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_b11_ed_bad (b : BitVec 8) :
    ((b.signExtend 32 + 97#32 != 0#32) &&
      !((b.signExtend 32 + 97#32).slt 0#32 !=
        evalOvfPred .addS .w32 (b.signExtend 32) 97#32)) =
      !(Pure.isCont b && b ≤ 0x9f#8) := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_b15_f4_bad (b : BitVec 8) :
    ((b.signExtend 32 + 113#32 != 0#32) &&
      !((b.signExtend 32 + 113#32).slt 0#32 !=
        evalOvfPred .addS .w32 (b.signExtend 32) 113#32)) =
      !(Pure.isCont b && b ≤ 0x8f#8) := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_b17_e0_ok (b : BitVec 8) :
    (((b.zeroExtend 64).truncate 32 &&& 224#32) == 160#32) =
      (0xa0#8 ≤ b && Pure.isCont b) := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_b19_f0_ok (b : BitVec 8) :
    (((b.zeroExtend 64).truncate 32 - 144#32).ult 48#32) =
      (0x90#8 ≤ b && Pure.isCont b) := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_b28_not_cont (b : BitVec 8) :
    ((b.signExtend 32 + 65#32 != 0#32) &&
      !((b.signExtend 32 + 65#32).slt 0#32 !=
        evalOvfPred .addS .w32 (b.signExtend 32) 65#32)) =
      !Pure.isCont b := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_w3_b0_range (b : BitVec 8) :
    Pure.expectedUtf8Width b.toNat = 3 → b ≠ 0xe0#8 → b ≠ 0xed#8 →
      ((((b.zeroExtend 64).truncate 32 - 225#32).ult 12#32) = true) ∨
      ((((b.zeroExtend 64).truncate 32 &&& 254#32) != 238#32) = false) := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_w4_b0_range (b : BitVec 8) :
    Pure.expectedUtf8Width b.toNat = 4 → b ≠ 0xf0#8 → b ≠ 0xf4#8 →
      ((2#32).ult ((b.zeroExtend 64).truncate 32 - 241#32)) = false := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_b0_eq_iff (b c : BitVec 8) :
    ((b.zeroExtend 64).truncate 32 == c.zeroExtend 32) = (b == c) := by
  bv_solve

private theorem uc_b0_ne_iff (b c : BitVec 8) :
    ((b.zeroExtend 64).truncate 32 != c.zeroExtend 32) = (b != c) := by
  simp only [bne, uc_b0_eq_iff]

private theorem uc_expectedWidth_cases (b : BitVec 8) :
    Pure.expectedUtf8Width b.toNat = 0 ∨ Pure.expectedUtf8Width b.toNat = 1 ∨
    Pure.expectedUtf8Width b.toNat = 2 ∨ Pure.expectedUtf8Width b.toNat = 3 ∨
    Pure.expectedUtf8Width b.toNat = 4 := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_expectedWidth_ne1_of_nonascii (b : BitVec 8) :
    ¬(b ≤ 0x7f#8) → Pure.expectedUtf8Width b.toNat ≠ 1 := by
  revert b; exact Pure.ofAllByte8Forall (by decide +kernel)

private theorem uc_bv64_ule_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem uc_bv64_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem uc_bufCell_write_init_u64 (base old val : BitVec 64) :
    (BufCell.init base .full (leBytes64 old)).write base .w64 (.int .w64 val) =
      some [.init base .full (leBytes64 val)] := by
  rw [BufCell.write_init_zero base (leBytes64 old) .w64 (.int .w64 val)
    (by simp [leBytes64_length]) (by simp [MemW.bytes, leBytes64_length])]
  dsimp only [Val.encodeLE]
  simp only [updateBytes, List.take_zero, List.nil_append, leBytes64_length]
  rw [List.drop_of_length_le (by simp [leBytes64_length]), List.append_nil]

private theorem uc_bufCell_write_uninit_u64 (base val : BitVec 64) :
    (BufCell.uninit base 8).write base .w64 (.int .w64 val) =
      some [.init base .full (leBytes64 val)] := by
  rw [BufCell.write_uninit_w64_zero_eq]; rfl

/-! ## 4. ProofLib V5 Tier-1 (`BufReaches`) Verification of `utf8ChunksNextBody_l2` -/

private structure UcBounds (useTables : Bool) (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (bs : List (BitVec 8)) : Prop where
  len_lt : bs.length < 2 ^ 63
  src_bnd : srcPtr.toNat + bs.length ≤ 2 ^ 64
  out_bnd : outPtr.toNat + 32 ≤ 2 ^ 64
  iter_bnd : iterPtr.toNat + 16 ≤ 2 ^ 64
  tab_bnd : useTables = true → tabAddr.toNat + 256 ≤ 2 ^ 64
  zero_bnd : useTables = true → zeroAddr.toNat + 1 ≤ 2 ^ 64
  ascii_only : useTables = false → ∀ b ∈ bs, b.toNat < 0x80

private def ucTables (useTables : Bool) (tabAddr zeroAddr : BitVec 64)
    (dqTab dqZero : Dfrac) : SepProp :=
  if useTables then ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗ ptsTo zeroAddr dqZero [0#8] else emp

private abbrev ucBodyPfn : PromotedFn := promoteFn utf8ChunksNextBody_l2 Mem2RegPlan.empty

private abbrev ucTabMem (useTables : Bool) (tabAddr zeroAddr : BitVec 64)
    (dqTab dqZero : Dfrac) (tabBytes : List (BitVec 8)) : BufMem :=
  if useTables then
    [.init tabAddr dqTab tabBytes, .init zeroAddr dqZero [0#8]]
  else
    []

private abbrev ucBufMem0 (useTables : Bool) (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs tabBytes : List (BitVec 8)) : BufMem :=
  [ .init iterPtr .full (leBytes64 srcPtr),
    .init (iterPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)),
    .uninit outPtr 8,
    .uninit (outPtr + 8#64) 8,
    .uninit (outPtr + 16#64) 8,
    .uninit (outPtr + 24#64) 8,
    .init srcPtr dqSrc bs ] ++
  ucTabMem useTables tabAddr zeroAddr dqTab dqZero tabBytes

private abbrev ucBufMem1 (useTables : Bool) (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs tabBytes : List (BitVec 8)) (validLen errLen : Nat) : BufMem :=
  [ .init iterPtr .full (leBytes64 (srcPtr + BitVec.ofNat 64 (validLen + errLen))),
    .init (iterPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (bs.length - (validLen + errLen)))),
    .init outPtr .full (leBytes64 srcPtr),
    .init (outPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 validLen)),
    .init (outPtr + 16#64) .full (leBytes64 (srcPtr + BitVec.ofNat 64 validLen)),
    .init (outPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 errLen)),
    .init srcPtr dqSrc bs ] ++
  ucTabMem useTables tabAddr zeroAddr dqTab dqZero tabBytes

private abbrev ucStop (useTables : Bool) (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs tabBytes : List (BitVec 8)) (v e : Nat) :
    StepOutcome → BufMem → Prop :=
  fun out m' => (∃ nrs, out = .ret [] nrs) ∧
    m' = ucBufMem1 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e

private theorem uc_read_src_w8 {srcPtr : BitVec 64} {dqSrc : Dfrac} {bs : List (BitVec 8)}
    {pos : Nat} (hlen : bs.length < 2 ^ 63) (hpos : pos < bs.length) :
    (BufCell.init srcPtr dqSrc bs).read (srcPtr + BitVec.ofNat 64 pos) .w8 =
      some (.int .w8 (bs[pos]'hpos)) :=
  BufCell.read_init_w8 srcPtr dqSrc bs pos (by omega) hpos

private theorem uc_read_tab_w8 {tabAddr : BitVec 64} {dqTab : Dfrac} {tabBytes : List (BitVec 8)}
    (htab : tabBytes = Pure.utf8WidthTabBytes) (b : BitVec 8) :
    (BufCell.init tabAddr dqTab tabBytes).read (tabAddr + BitVec.ofNat 64 b.toNat) .w8 =
      some (.int .w8 (BitVec.ofNat 8 (Pure.expectedUtf8Width b.toNat))) := by
  subst htab
  rw [BufCell.read_init_w8 tabAddr dqTab Pure.utf8WidthTabBytes b.toNat
    (by rw [Pure.utf8WidthTabBytes_length]; decide) (by rw [Pure.utf8WidthTabBytes_length]; exact b.isLt)]
  rw [uc_tab_getElem]

private theorem uc_read_zero_w8 {zeroAddr : BitVec 64} {dqZero : Dfrac} :
    (BufCell.init zeroAddr dqZero [0#8]).read zeroAddr .w8 = some (.int .w8 0#8) := by
  have h := BufCell.read_init_w8 zeroAddr dqZero [0#8] 0 (by decide) (by decide)
  simpa only [BitVec.add_zero, List.getElem_cons_zero] using h

private theorem uc_bool_false_of_not_true {b : Bool} (h : ¬b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

private theorem uc_bool_true_of_not_neg {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem uc_bool_false_of_neg {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

/-- Block 30 (`off 0x178`): write all 6 output/iterator `u64` fields and return `[]`. -/
private theorem ucBody_blk30_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {useTables : Bool}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs tabBytes : List (BitVec 8)}
    {v e : Nat} (hle : v + e ≤ bs.length) :
    BufReaches ucBodyPfn symAddr ab tls
      (ucStop useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
      30
      [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
       .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.ofNat 64 v),
       .int .w64 (BitVec.ofNat 64 (v + e))]
      []
      (ucBufMem0 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
  buf_enter; buf_pure
  rw [ProofLib.Core.V5.bv64_sub_ofNat hle]
  buf_store 2; · exact uc_bufCell_write_uninit_u64 _ _
  buf_pure
  buf_store 3; · exact uc_bufCell_write_uninit_u64 _ _
  buf_store 0; · exact uc_bufCell_write_init_u64 _ _ _
  buf_pure
  buf_store 1; · exact uc_bufCell_write_init_u64 _ _ _
  buf_pure
  rw [ProofLib.Core.V5.bv64_sub_ofNat (Nat.le_add_right v e), Nat.add_sub_cancel_left]
  buf_store 4; · exact uc_bufCell_write_uninit_u64 _ _
  buf_pure
  buf_store 5; · exact uc_bufCell_write_uninit_u64 _ _
  buf_ret
  exact ⟨⟨[], rfl⟩, rfl⟩

/-- Block 2 (`off 0x08`): check `nextPos ≥ bs.length`, either exiting to Block 30 or continuing
    the loop at Block 3 with `pos := nextPos`. -/
private theorem ucBody_blk2_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {useTables : Bool}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs tabBytes : List (BitVec 8)}
    {nextPos v e : Nat} (hlen : bs.length < 2 ^ 63) (hle : nextPos ≤ bs.length)
    (hdone : nextPos = bs.length → v = bs.length ∧ e = 0)
    (hcont : nextPos < bs.length →
      BufReaches ucBodyPfn symAddr ab tls
        (ucStop useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
        3
        [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
         .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 nextPos),
         .int .w64 tabAddr, .int .w64 zeroAddr]
        []
        (ucBufMem0 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes)) :
    BufReaches ucBodyPfn symAddr ab tls
      (ucStop useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
      2
      [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
       .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 tabAddr, .int .w64 zeroAddr,
       .int .w64 (BitVec.ofNat 64 nextPos)]
      []
      (ucBufMem0 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
  buf_enter; buf_pure
  rw [uc_bv64_ule_ofNat (by omega) (by omega)]
  buf_branch
  · rename_i hge
    have heq : nextPos = bs.length := by simp at hge; omega
    obtain ⟨rfl, rfl⟩ := hdone heq
    rw [heq]
    simpa only [Nat.add_zero] using
      ucBody_blk30_ok symAddr ab tls (useTables := useTables)
        (outPtr := outPtr) (iterPtr := iterPtr) (srcPtr := srcPtr)
        (tabAddr := tabAddr) (zeroAddr := zeroAddr)
        (dqSrc := dqSrc) (dqTab := dqTab) (dqZero := dqZero) (bs := bs) (tabBytes := tabBytes)
        (v := bs.length) (e := 0) (Nat.le_refl _)
  · rename_i hlt
    have hlt' : nextPos < bs.length := by simp at hlt; omega
    exact hcont hlt'

/-- Block 24 (`off 0x104`): check 3rd byte `b2` of a 3-byte UTF-8 sequence. -/
private theorem ucBody_blk24_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs tabBytes : List (BitVec 8)}
    {pos : Nat} (hlen : bs.length < 2 ^ 63) (hpos : pos < bs.length)
    (hb0 : Pure.expectedUtf8Width (bs[pos]'hpos).toNat = 3)
    (hb1 : ∃ h1 : pos + 1 < bs.length, Pure.utf8Width3SecondOk (bs[pos]'hpos) (bs[pos + 1]'h1) = true)
    {v e : Nat}
    (hscan : (v, e) = (pos + (Pure.utf8ChunkScan (bs.drop pos)).1, (Pure.utf8ChunkScan (bs.drop pos)).2))
    (hstep : ∀ nextPos, pos < nextPos → nextPos ≤ bs.length →
      (v, e) = (nextPos + (Pure.utf8ChunkScan (bs.drop nextPos)).1, (Pure.utf8ChunkScan (bs.drop nextPos)).2) →
      BufReaches ucBodyPfn symAddr ab tls
        (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
        2
        [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
         .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 tabAddr, .int .w64 zeroAddr,
         .int .w64 (BitVec.ofNat 64 nextPos)]
        []
        (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes)) :
    BufReaches ucBodyPfn symAddr ab tls
      (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
      24
      [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
       .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.ofNat 64 pos),
       .int .w64 tabAddr, .int .w64 zeroAddr]
      []
      (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
  obtain ⟨h1, hok1⟩ := hb1
  have hdrop0 : bs.drop pos = (bs[pos]'hpos) :: (bs[pos + 1]'h1) :: bs.drop (pos + 2) := by
    rw [List.drop_eq_getElem_cons hpos, List.drop_eq_getElem_cons h1]
  buf_enter; buf_pure
  rw [← BitVec.ofNat_add, uc_bv64_ult_ofNat (by omega) (by omega)]
  by_cases h2 : pos + 2 < bs.length
  · have hcond : decide (pos + 2 < bs.length) = true := decide_eq_true h2
    simp only [hcond, ite_true]
    buf_load 6; · exact uc_read_src_w8 hlen h2
    buf_pure
    rw [uc_is_cont_64]
    have hdrop2 : bs.drop (pos + 2) = (bs[pos + 2]'h2) :: bs.drop (pos + 3) :=
      List.drop_eq_getElem_cons h2
    buf_branch
    · rename_i hgood
      have hc2 : Pure.isCont (bs[pos + 2]'h2) = true := hgood
      have hpre := Pure.utf8StepPrefix_width3_valid hb0 hok1 hc2 (bs.drop (pos + 3))
      have hsc := Pure.utf8ChunkScan_step_valid (List.cons_ne_nil _ _) hpre
      have hdrop3 : ((bs[pos]'hpos) :: (bs[pos + 1]'h1) :: (bs[pos + 2]'h2) :: bs.drop (pos + 3)).drop 3 =
          bs.drop (pos + 3) := rfl
      rw [hdrop3] at hsc
      rw [hdrop0, hdrop2, hsc] at hscan
      buf_enter; buf_pure
      rw [← BitVec.ofNat_add]
      exact hstep (pos + 3) (by omega) (by omega) (by
        rcases Prod.mk.inj hscan with ⟨rfl, rfl⟩; exact Prod.ext (by omega) rfl)
    · rename_i hbad
      have hc2 : Pure.isCont (bs[pos + 2]'h2) = false := uc_bool_false_of_not_true hbad
      have hpre := Pure.utf8StepPrefix_width3_err2 hb0 hok1 ((bs[pos + 2]'h2) :: bs.drop (pos + 3)) hc2
      have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
      rw [hdrop0, hdrop2, hsc] at hscan
      rcases Prod.mk.inj hscan with ⟨rfl, rfl⟩
      rw [Nat.add_zero]
      exact ucBody_blk30_ok symAddr ab tls (by omega)
  · have hcond : decide (pos + 2 < bs.length) = false := decide_eq_false h2
    simp only [hcond, Bool.false_eq_true, ite_false]
    buf_load 8; · exact uc_read_zero_w8
    buf_pure
    rw [uc_is_cont_64, Pure.isCont_zero]
    buf_branch
    · rename_i hne; cases hne
    · have hdrop2 : bs.drop (pos + 2) = [] := List.drop_of_length_le (by omega)
      have hpre := Pure.utf8StepPrefix_width3_err2 hb0 hok1 [] trivial
      have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
      rw [hdrop0, hdrop2, hsc] at hscan
      rcases Prod.mk.inj hscan with ⟨rfl, rfl⟩
      rw [Nat.add_zero]
      exact ucBody_blk30_ok symAddr ab tls (by omega)

/-- Block 28 (`off 0x140`): check 3rd & 4th bytes `(b2, b3)` of a 4-byte UTF-8 sequence. -/
private theorem ucBody_blk28_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs tabBytes : List (BitVec 8)}
    {pos : Nat} (hlen : bs.length < 2 ^ 63) (hpos : pos < bs.length)
    (hb0 : Pure.expectedUtf8Width (bs[pos]'hpos).toNat = 4)
    (hb1 : ∃ h1 : pos + 1 < bs.length, Pure.utf8Width4SecondOk (bs[pos]'hpos) (bs[pos + 1]'h1) = true)
    {v e : Nat}
    (hscan : (v, e) = (pos + (Pure.utf8ChunkScan (bs.drop pos)).1, (Pure.utf8ChunkScan (bs.drop pos)).2))
    (hstep : ∀ nextPos, pos < nextPos → nextPos ≤ bs.length →
      (v, e) = (nextPos + (Pure.utf8ChunkScan (bs.drop nextPos)).1, (Pure.utf8ChunkScan (bs.drop nextPos)).2) →
      BufReaches ucBodyPfn symAddr ab tls
        (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
        2
        [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
         .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 tabAddr, .int .w64 zeroAddr,
         .int .w64 (BitVec.ofNat 64 nextPos)]
        []
        (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes)) :
    BufReaches ucBodyPfn symAddr ab tls
      (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
      28
      [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
       .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.ofNat 64 pos),
       .int .w64 tabAddr, .int .w64 zeroAddr]
      []
      (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
  obtain ⟨h1, hok1⟩ := hb1
  have hdrop0 : bs.drop pos = (bs[pos]'hpos) :: (bs[pos + 1]'h1) :: bs.drop (pos + 2) := by
    rw [List.drop_eq_getElem_cons hpos, List.drop_eq_getElem_cons h1]
  buf_enter; buf_pure
  rw [← BitVec.ofNat_add, uc_bv64_ult_ofNat (by omega) (by omega)]
  by_cases h2 : pos + 2 < bs.length
  · have hcond2 : decide (pos + 2 < bs.length) = true := decide_eq_true h2
    simp only [hcond2, ite_true]
    buf_load 6; · exact uc_read_src_w8 hlen h2
    buf_pure
    rw [uc_b28_not_cont]
    have hdrop2 : bs.drop (pos + 2) = (bs[pos + 2]'h2) :: bs.drop (pos + 3) :=
      List.drop_eq_getElem_cons h2
    buf_branch
    · rename_i hbad2
      have hc2 : Pure.isCont (bs[pos + 2]'h2) = false := uc_bool_false_of_neg hbad2
      have hpre := Pure.utf8StepPrefix_width4_err2 hb0 hok1 ((bs[pos + 2]'h2) :: bs.drop (pos + 3)) hc2
      have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
      rw [hdrop0, hdrop2, hsc] at hscan
      rcases Prod.mk.inj hscan with ⟨rfl, rfl⟩
      rw [Nat.add_zero]
      exact ucBody_blk30_ok symAddr ab tls (by omega)
    · rename_i hgood2
      have hc2 : Pure.isCont (bs[pos + 2]'h2) = true := uc_bool_true_of_not_neg hgood2
      buf_enter; buf_pure
      rw [← BitVec.ofNat_add, uc_bv64_ult_ofNat (by omega) (by omega)]
      by_cases h3 : pos + 3 < bs.length
      · have hcond3 : decide (pos + 3 < bs.length) = true := decide_eq_true h3
        simp only [hcond3, ite_true]
        buf_load 6; · exact uc_read_src_w8 hlen h3
        buf_pure
        rw [uc_b28_not_cont]
        have hdrop3 : bs.drop (pos + 3) = (bs[pos + 3]'h3) :: bs.drop (pos + 4) :=
          List.drop_eq_getElem_cons h3
        buf_branch
        · rename_i hbad3
          have hc3 : Pure.isCont (bs[pos + 3]'h3) = false := uc_bool_false_of_neg hbad3
          have hpre := Pure.utf8StepPrefix_width4_err3 hb0 hok1 hc2 ((bs[pos + 3]'h3) :: bs.drop (pos + 4)) hc3
          have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
          rw [hdrop0, hdrop2, hdrop3, hsc] at hscan
          rcases Prod.mk.inj hscan with ⟨rfl, rfl⟩
          rw [Nat.add_zero]
          exact ucBody_blk30_ok symAddr ab tls (by omega)
        · rename_i hgood3
          have hc3 : Pure.isCont (bs[pos + 3]'h3) = true := uc_bool_true_of_not_neg hgood3
          have hpre := Pure.utf8StepPrefix_width4_valid hb0 hok1 hc2 hc3 (bs.drop (pos + 4))
          have hsc := Pure.utf8ChunkScan_step_valid (List.cons_ne_nil _ _) hpre
          have hdrop4 :
              ((bs[pos]'hpos) :: (bs[pos + 1]'h1) :: (bs[pos + 2]'h2) :: (bs[pos + 3]'h3) ::
                bs.drop (pos + 4)).drop 4 = bs.drop (pos + 4) := rfl
          rw [hdrop4] at hsc
          rw [hdrop0, hdrop2, hdrop3, hsc] at hscan
          buf_enter; buf_pure
          rw [← BitVec.ofNat_add]
          exact hstep (pos + 4) (by omega) (by omega) (by
            rcases Prod.mk.inj hscan with ⟨rfl, rfl⟩; exact Prod.ext (by omega) rfl)
      · have hcond3 : decide (pos + 3 < bs.length) = false := decide_eq_false h3
        simp only [hcond3, Bool.false_eq_true, ite_false]
        buf_load 8; · exact uc_read_zero_w8
        buf_pure
        rw [uc_b28_not_cont, Pure.isCont_zero]
        buf_branch
        · have hdrop3 : bs.drop (pos + 3) = [] := List.drop_of_length_le (by omega)
          have hpre := Pure.utf8StepPrefix_width4_err3 hb0 hok1 hc2 [] trivial
          have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
          rw [hdrop0, hdrop2, hdrop3, hsc] at hscan
          rcases Prod.mk.inj hscan with ⟨rfl, rfl⟩
          rw [Nat.add_zero]
          exact ucBody_blk30_ok symAddr ab tls (by omega)
        · rename_i hne; exact absurd rfl hne
  · have hcond2 : decide (pos + 2 < bs.length) = false := decide_eq_false h2
    simp only [hcond2, Bool.false_eq_true, ite_false]
    buf_load 8; · exact uc_read_zero_w8
    buf_pure
    rw [uc_b28_not_cont, Pure.isCont_zero]
    buf_branch
    · have hdrop2 : bs.drop (pos + 2) = [] := List.drop_of_length_le (by omega)
      have hpre := Pure.utf8StepPrefix_width4_err2 hb0 hok1 [] trivial
      have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
      rw [hdrop0, hdrop2, hsc] at hscan
      rcases Prod.mk.inj hscan with ⟨rfl, rfl⟩
      rw [Nat.add_zero]
      exact ucBody_blk30_ok symAddr ab tls (by omega)
    · rename_i hne; exact absurd rfl hne

/-- Loop proof at Block 3 (`off 0x14`) by strong induction on `bs.length - pos`. -/
private theorem ucBody_blk3_loop (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {useTables : Bool}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs tabBytes : List (BitVec 8)}
    (htab : tabBytes = Pure.utf8WidthTabBytes)
    (hb : UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs) :
    ∀ (rem : Nat) (pos : Nat),
      pos < bs.length →
      rem = bs.length - pos →
      let v := pos + (Pure.utf8ChunkScan (bs.drop pos)).1
      let e := (Pure.utf8ChunkScan (bs.drop pos)).2
      BufReaches ucBodyPfn symAddr ab tls
        (ucStop useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
        3
        [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
         .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 pos),
         .int .w64 tabAddr, .int .w64 zeroAddr]
        []
        (ucBufMem0 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pos hpos hrem v e
    have hlen := hb.len_lt
    have hdrop0 : bs.drop pos = (bs[pos]'hpos) :: bs.drop (pos + 1) := List.drop_eq_getElem_cons hpos
    have hstepBlk2 : ∀ nextPos, pos < nextPos → nextPos ≤ bs.length →
        (v, e) = (nextPos + (Pure.utf8ChunkScan (bs.drop nextPos)).1,
                  (Pure.utf8ChunkScan (bs.drop nextPos)).2) →
        BufReaches ucBodyPfn symAddr ab tls
          (ucStop useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
          2
          [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
           .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 tabAddr, .int .w64 zeroAddr,
           .int .w64 (BitVec.ofNat 64 nextPos)]
          []
          (ucBufMem0 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
      intro nextPos hgt hle hve
      refine ucBody_blk2_ok symAddr ab tls hlen hle ?_ ?_
      · intro heq
        have hd : bs.drop nextPos = [] := List.drop_of_length_le (by omega)
        rw [hd, Pure.utf8ChunkScan_nil] at hve
        rcases Prod.mk.inj hve with ⟨hv, he⟩; omega
      · intro hlt
        rcases Prod.mk.inj hve with ⟨hv, he⟩
        rw [hv, he]
        exact ih (bs.length - nextPos) (by omega) nextPos hlt rfl
    buf_enter; buf_pure
    buf_load 6; · exact uc_read_src_w8 hlen hpos
    buf_pure
    rw [← BitVec.ofNat_add, uc_b3_ascii_cond]
    buf_branch
    · -- ASCII (`b0 ≤ 0x7f`)
      rename_i hascii
      have hb0 : bs[pos]'hpos ≤ 0x7f#8 := of_decide_eq_true hascii
      have hpre := Pure.utf8StepPrefix_ascii hb0 (bs.drop (pos + 1))
      have hsc := Pure.utf8ChunkScan_step_valid (List.cons_ne_nil _ _) hpre
      have hd1 : ((bs[pos]'hpos) :: bs.drop (pos + 1)).drop 1 = bs.drop (pos + 1) := rfl
      rw [hd1] at hsc
      exact hstepBlk2 (pos + 1) (by omega) (by omega) (by
        dsimp only [v, e]; rw [hdrop0, hsc]; exact Prod.ext (by omega) rfl)
    · -- Non-ASCII (`¬ b0 ≤ 0x7f`): requires `useTables = true`
      rename_i hnonascii
      have hnot7f : ¬(bs[pos]'hpos ≤ 0x7f#8) := fun h => hnonascii (decide_eq_true h)
      cases useTables with
      | false =>
        exfalso
        have ha := hb.ascii_only rfl (bs[pos]'hpos) (List.getElem_mem hpos)
        exact hnot7f (BitVec.le_def.mpr (by change (bs[pos]'hpos).toNat ≤ 127; omega))
      | true =>
        let b0 : BitVec 8 := bs[pos]'hpos
        buf_enter; buf_pure
        rw [uc_b4_idx, uc_b4_b0]
        buf_load 7; · exact uc_read_tab_w8 htab b0
        buf_pure
        rw [uc_tab_w_trunc]
        have hweq : ∀ k : Nat, k ≤ 4 →
            ((BitVec.ofNat 32 (Pure.expectedUtf8Width b0.toNat)) == BitVec.ofNat 32 k) =
              decide (Pure.expectedUtf8Width b0.toNat = k) := by
          intro k hk
          rcases uc_expectedWidth_cases b0 with h | h | h | h | h <;> rw [h] <;>
            (cases k with
             | zero => decide
             | succ k => cases k with
               | zero => decide
               | succ k => cases k with
                 | zero => decide
                 | succ k => cases k with
                   | zero => decide
                   | succ k => cases k with
                     | zero => decide
                     | succ _ => omega)
        have hweq8 : ∀ k : Nat, k ≤ 4 →
            (((BitVec.ofNat 8 (Pure.expectedUtf8Width b0.toNat)).zeroExtend 64).truncate 32 == BitVec.ofNat 32 k) =
              decide (Pure.expectedUtf8Width b0.toNat = k) := by
          intro k hk
          have hzt : ((BitVec.ofNat 8 (Pure.expectedUtf8Width b0.toNat)).zeroExtend 64).truncate 32 =
              BitVec.ofNat 32 (Pure.expectedUtf8Width b0.toNat) := by
            rcases uc_expectedWidth_cases b0 with h | h | h | h | h <;> rw [h] <;> decide
          rw [hzt]; exact hweq k hk
        rw [hweq 4 (by decide)]
        buf_branch
        · -- Width 4 (`Block 13`)
          rename_i hw4_d
          have hw4 : Pure.expectedUtf8Width b0.toNat = 4 := of_decide_eq_true hw4_d
          have hread1_err : ∀ (hbad : match bs.drop (pos + 1) with | b1 :: _ => Pure.utf8Width4SecondOk b0 b1 = false | [] => True),
              BufReaches ucBodyPfn symAddr ab tls
                (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
                30
                [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
                 .int .w64 (BitVec.ofNat 64 bs.length),
                 .int .w64 (BitVec.ofNat 64 pos),
                 .int .w64 (BitVec.ofNat 64 (pos + 1))]
                []
                (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
            intro hbad
            have hpre := Pure.utf8StepPrefix_width4_err1 hw4 (bs.drop (pos + 1)) hbad
            have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
            have hv0 : v = pos := by dsimp only [v]; rw [hdrop0, hsc]; omega
            have he1 : e = 1 := by dsimp only [e]; rw [hdrop0, hsc]
            rw [hv0, he1]
            exact ucBody_blk30_ok symAddr ab tls (by omega)
          have hblk13_after_load : ∀ (b1 : BitVec 8)
              (hmatch : (∃ h1 : pos + 1 < bs.length, b1 = bs[pos + 1]'h1) ∨
                        (bs.drop (pos + 1) = [] ∧ b1 = 0#8)),
              if (((b0.zeroExtend 64).truncate 32 == 240#32) = true) then
                BufReaches ucBodyPfn symAddr ab tls
                  (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
                  19
                  [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
                   .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 pos),
                   .int .w64 tabAddr, .int .w64 zeroAddr,
                   .int .w64 (BitVec.ofNat 64 (pos + 1)), .int .w64 (b1.zeroExtend 64)]
                  []
                  (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes)
              else
                BufReaches ucBodyPfn symAddr ab tls
                  (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
                  14
                  [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
                   .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 pos),
                   .int .w64 tabAddr, .int .w64 zeroAddr,
                   .int .w64 (BitVec.ofNat 64 (pos + 1)), .int .w64 (b0.zeroExtend 64),
                   .int .w64 (b1.zeroExtend 64)]
                  []
                  (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
            intro b1 hmatch
            have hok_or_err : ∀ (hok_val : Bool),
                hok_val = Pure.utf8Width4SecondOk b0 b1 →
                (hok_val = true → ∃ h1 : pos + 1 < bs.length, Pure.utf8Width4SecondOk b0 (bs[pos + 1]'h1) = true) ∧
                (hok_val = false → match bs.drop (pos + 1) with | b1' :: _ => Pure.utf8Width4SecondOk b0 b1' = false | [] => True) := by
              intro hok_val heq
              constructor
              · intro ht
                rcases hmatch with ⟨h1, rfl⟩ | ⟨_, rfl⟩
                · exact ⟨h1, heq ▸ ht⟩
                · rw [Pure.utf8Width4SecondOk_zero] at heq; rw [heq] at ht; cases ht
              · intro hf
                rcases hmatch with ⟨h1, rfl⟩ | ⟨hnil, _⟩
                · rw [List.drop_eq_getElem_cons h1]; dsimp only []; exact heq ▸ hf
                · rw [hnil]; trivial
            have hcond0 : ((b0.zeroExtend 64).truncate 32 == 240#32) = (b0 == 0xf0#8) :=
              uc_b0_eq_iff b0 0xf0#8
            rw [hcond0]
            by_cases hf0 : b0 = 0xf0#8
            · simp only [hf0, beq_self_eq_true, ↓reduceIte]
              buf_enter; buf_pure; rw [uc_b19_f0_ok]
              have hdef : (0x90#8 ≤ b1 && Pure.isCont b1) = Pure.utf8Width4SecondOk b0 b1 := by
                simp [Pure.utf8Width4SecondOk, hf0]
              buf_branch
              · rename_i ht
                exact ucBody_blk28_ok symAddr ab tls hlen hpos hw4 ((hok_or_err _ hdef).1 ht) rfl hstepBlk2
              · rename_i hf
                buf_enter; buf_br
                exact hread1_err ((hok_or_err _ hdef).2 (uc_bool_false_of_not_true hf))
            · have hf0_b : (b0 == 0xf0#8) = false := beq_eq_false_iff_ne.mpr hf0
              simp only [hf0_b, Bool.false_eq_true, ↓reduceIte]
              buf_enter; buf_pure
              have hne244 : ((b0.zeroExtend 64).truncate 32 != 244#32) = (b0 != 0xf4#8) :=
                uc_b0_ne_iff b0 0xf4#8
              rw [hne244]
              by_cases hf4 : b0 = 0xf4#8
              · simp only [hf4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                buf_enter; buf_pure
                rw [uc_sxtb32, uc_b15_f4_bad]
                have hdef : (Pure.isCont b1 && b1 ≤ 0x8f#8) = Pure.utf8Width4SecondOk b0 b1 := by
                  simp [Pure.utf8Width4SecondOk, hf4]
                buf_branch
                · rename_i hbad
                  buf_enter; buf_br
                  exact hread1_err ((hok_or_err _ hdef).2 (uc_bool_false_of_neg hbad))
                · rename_i hgood
                  exact ucBody_blk28_ok symAddr ab tls hlen hpos hw4
                    ((hok_or_err _ hdef).1 (uc_bool_true_of_not_neg hgood)) rfl hstepBlk2
              · have hf4_b : (b0 == 0xf4#8) = false := beq_eq_false_iff_ne.mpr hf4
                have hf4_ne : (b0 != 0xf4#8) = true := bne_iff_ne.mpr hf4
                simp only [hf4_ne, ↓reduceIte]
                buf_enter; buf_pure
                rw [uc_w4_b0_range b0 hw4 hf0 hf4]
                buf_branch
                · rename_i hne; cases hne
                · buf_enter; buf_pure
                  rw [uc_sxtb32, uc_is_cont_64]
                  have hdef : Pure.isCont b1 = Pure.utf8Width4SecondOk b0 b1 := by
                    simp [Pure.utf8Width4SecondOk, hf0_b, hf4_b]
                  buf_branch
                  · rename_i hgood
                    exact ucBody_blk28_ok symAddr ab tls hlen hpos hw4 ((hok_or_err _ hdef).1 hgood) rfl hstepBlk2
                  · rename_i hbad
                    exact hread1_err ((hok_or_err _ hdef).2 (uc_bool_false_of_not_true hbad))
          buf_enter; buf_pure
          rw [uc_bv64_ult_ofNat (by omega) (by omega)]
          by_cases h1 : pos + 1 < bs.length
          · have hc1 : decide (pos + 1 < bs.length) = true := decide_eq_true h1
            simp only [hc1, ite_true]
            buf_load 6; · exact uc_read_src_w8 hlen h1
            buf_pure
            exact hblk13_after_load (bs[pos + 1]'h1) (Or.inl ⟨h1, rfl⟩)
          · have hc1 : decide (pos + 1 < bs.length) = false := decide_eq_false h1
            simp only [hc1, Bool.false_eq_true, ite_false]
            buf_load 8; · exact uc_read_zero_w8
            buf_pure
            exact hblk13_after_load 0#8 (Or.inr ⟨List.drop_of_length_le (by omega), rfl⟩)
        · -- Width ≠ 4 (`Block 5`)
          rename_i hne4
          have hne4' : Pure.expectedUtf8Width b0.toNat ≠ 4 := by simp at hne4; exact hne4
          buf_enter; buf_pure
          rw [hweq8 3 (by decide)]
          buf_branch
          · -- Width 3 (`Block 9`)
            rename_i hw3_d
            have hw3 : Pure.expectedUtf8Width b0.toNat = 3 := of_decide_eq_true hw3_d
            have hread1_err : ∀ (hbad : match bs.drop (pos + 1) with | b1 :: _ => Pure.utf8Width3SecondOk b0 b1 = false | [] => True),
                BufReaches ucBodyPfn symAddr ab tls
                  (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
                  30
                  [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
                   .int .w64 (BitVec.ofNat 64 bs.length),
                   .int .w64 (BitVec.ofNat 64 pos),
                   .int .w64 (BitVec.ofNat 64 (pos + 1))]
                  []
                  (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
              intro hbad
              have hpre := Pure.utf8StepPrefix_width3_err1 hw3 (bs.drop (pos + 1)) hbad
              have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
              have hv0 : v = pos := by dsimp only [v]; rw [hdrop0, hsc]; omega
              have he1 : e = 1 := by dsimp only [e]; rw [hdrop0, hsc]
              rw [hv0, he1]
              exact ucBody_blk30_ok symAddr ab tls (by omega)
            have hblk9_after_load : ∀ (b1 : BitVec 8)
                (hmatch : (∃ h1 : pos + 1 < bs.length, b1 = bs[pos + 1]'h1) ∨
                          (bs.drop (pos + 1) = [] ∧ b1 = 0#8)),
                if (((b0.zeroExtend 64).truncate 32 == 224#32) = true) then
                  BufReaches ucBodyPfn symAddr ab tls
                    (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
                    17
                    [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
                     .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 pos),
                     .int .w64 tabAddr, .int .w64 zeroAddr,
                     .int .w64 (BitVec.ofNat 64 (pos + 1)), .int .w64 (b1.zeroExtend 64)]
                    []
                    (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes)
                else
                  BufReaches ucBodyPfn symAddr ab tls
                    (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
                    10
                    [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
                     .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 pos),
                     .int .w64 tabAddr, .int .w64 zeroAddr,
                     .int .w64 (BitVec.ofNat 64 (pos + 1)), .int .w64 (b0.zeroExtend 64),
                     .int .w64 (b1.zeroExtend 64)]
                    []
                    (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
              intro b1 hmatch
              have hok_or_err : ∀ (hok_val : Bool),
                  hok_val = Pure.utf8Width3SecondOk b0 b1 →
                  (hok_val = true → ∃ h1 : pos + 1 < bs.length, Pure.utf8Width3SecondOk b0 (bs[pos + 1]'h1) = true) ∧
                  (hok_val = false → match bs.drop (pos + 1) with | b1' :: _ => Pure.utf8Width3SecondOk b0 b1' = false | [] => True) := by
                intro hok_val heq
                constructor
                · intro ht
                  rcases hmatch with ⟨h1, rfl⟩ | ⟨_, rfl⟩
                  · exact ⟨h1, heq ▸ ht⟩
                  · rw [Pure.utf8Width3SecondOk_zero] at heq; rw [heq] at ht; cases ht
                · intro hf
                  rcases hmatch with ⟨h1, rfl⟩ | ⟨hnil, _⟩
                  · rw [List.drop_eq_getElem_cons h1]; dsimp only []; exact heq ▸ hf
                  · rw [hnil]; trivial
              have hblk23 : ∀ (hb0_ne : b0 ≠ 0xe0#8 ∧ b0 ≠ 0xed#8),
                  BufReaches ucBodyPfn symAddr ab tls
                    (ucStop true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
                    23
                    [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
                     .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 pos),
                     .int .w64 tabAddr, .int .w64 zeroAddr,
                     .int .w64 (BitVec.ofNat 64 (pos + 1)),
                     .int .w64 ((b1.signExtend 32).zeroExtend 64)]
                    []
                    (ucBufMem0 true outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
                intro ⟨he0, hed⟩
                buf_enter; buf_pure; rw [uc_is_cont_64]
                have hdef : Pure.isCont b1 = Pure.utf8Width3SecondOk b0 b1 := by
                  simp [Pure.utf8Width3SecondOk, beq_eq_false_iff_ne.mpr he0, beq_eq_false_iff_ne.mpr hed]
                buf_branch
                · rename_i hgood
                  exact ucBody_blk24_ok symAddr ab tls hlen hpos hw3 ((hok_or_err _ hdef).1 hgood) rfl hstepBlk2
                · rename_i hbad
                  exact hread1_err ((hok_or_err _ hdef).2 (uc_bool_false_of_not_true hbad))
              have hcond0 : ((b0.zeroExtend 64).truncate 32 == 224#32) = (b0 == 0xe0#8) :=
                uc_b0_eq_iff b0 0xe0#8
              rw [hcond0]
              by_cases he0 : b0 = 0xe0#8
              · simp only [he0, beq_self_eq_true, ↓reduceIte]
                buf_enter; buf_pure; rw [uc_b17_e0_ok]
                have hdef : (0xa0#8 ≤ b1 && Pure.isCont b1) = Pure.utf8Width3SecondOk b0 b1 := by
                  simp [Pure.utf8Width3SecondOk, he0]
                buf_branch
                · rename_i ht
                  exact ucBody_blk24_ok symAddr ab tls hlen hpos hw3 ((hok_or_err _ hdef).1 ht) rfl hstepBlk2
                · rename_i hf
                  buf_enter; buf_br
                  exact hread1_err ((hok_or_err _ hdef).2 (uc_bool_false_of_not_true hf))
              · have he0_b : (b0 == 0xe0#8) = false := beq_eq_false_iff_ne.mpr he0
                simp only [he0_b, Bool.false_eq_true, ↓reduceIte]
                buf_enter; buf_pure
                have hne237 : ((b0.zeroExtend 64).truncate 32 != 237#32) = (b0 != 0xed#8) :=
                  uc_b0_ne_iff b0 0xed#8
                rw [uc_sxtb32_zext, hne237]
                by_cases hed : b0 = 0xed#8
                · simp only [hed, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  buf_enter; buf_pure; rw [uc_b11_ed_bad]
                  have hdef : (Pure.isCont b1 && b1 ≤ 0x9f#8) = Pure.utf8Width3SecondOk b0 b1 := by
                    simp [Pure.utf8Width3SecondOk, hed]
                  buf_branch
                  · rename_i hbad
                    buf_enter; buf_br
                    exact hread1_err ((hok_or_err _ hdef).2 (uc_bool_false_of_neg hbad))
                  · rename_i hgood
                    exact ucBody_blk24_ok symAddr ab tls hlen hpos hw3
                      ((hok_or_err _ hdef).1 (uc_bool_true_of_not_neg hgood)) rfl hstepBlk2
                · have hed_ne : (b0 != 0xed#8) = true := bne_iff_ne.mpr hed
                  simp only [hed_ne, ↓reduceIte]
                  buf_enter; buf_pure
                  rcases uc_w3_b0_range b0 hw3 he0 hed with hlo | hhi
                  · rw [hlo]; buf_branch
                    · exact hblk23 ⟨he0, hed⟩
                    · rename_i hne; exact absurd rfl hne
                  · buf_branch
                    · exact hblk23 ⟨he0, hed⟩
                    · buf_enter; buf_pure; rw [hhi]
                      buf_branch
                      · rename_i hne; cases hne
                      · exact hblk23 ⟨he0, hed⟩
            buf_enter; buf_pure
            rw [uc_bv64_ult_ofNat (by omega) (by omega)]
            by_cases h1 : pos + 1 < bs.length
            · have hc1 : decide (pos + 1 < bs.length) = true := decide_eq_true h1
              simp only [hc1, ite_true]
              buf_load 6; · exact uc_read_src_w8 hlen h1
              buf_pure
              exact hblk9_after_load (bs[pos + 1]'h1) (Or.inl ⟨h1, rfl⟩)
            · have hc1 : decide (pos + 1 < bs.length) = false := decide_eq_false h1
              simp only [hc1, Bool.false_eq_true, ite_false]
              buf_load 8; · exact uc_read_zero_w8
              buf_pure
              exact hblk9_after_load 0#8 (Or.inr ⟨List.drop_of_length_le (by omega), rfl⟩)
          · -- Width ∉ {3, 4} (`Block 6`)
            rename_i hne3
            have hne3' : Pure.expectedUtf8Width b0.toNat ≠ 3 := by simp at hne3; exact hne3
            buf_enter; buf_pure
            have hne2_eq :
                (((BitVec.ofNat 8 (Pure.expectedUtf8Width b0.toNat)).zeroExtend 64).truncate 32 != 2#32) =
                  !decide (Pure.expectedUtf8Width b0.toNat = 2) := by
              simp only [bne, hweq8 2 (by decide)]
            rw [hne2_eq]
            buf_branch
            · -- Width = 0 (`err = 1`)
              rename_i hne2
              have hne2' : Pure.expectedUtf8Width b0.toNat ≠ 2 := by
                intro heq; rw [heq] at hne2; cases hne2
              have hw0 : Pure.expectedUtf8Width b0.toNat = 0 := by
                have hne1 := uc_expectedWidth_ne1_of_nonascii b0 hnot7f
                rcases uc_expectedWidth_cases b0 with h | h | h | h | h <;> first | exact h | contradiction
              have hpre := Pure.utf8StepPrefix_width0 hnot7f hw0 (bs.drop (pos + 1))
              have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
              have hv0 : v = pos := by dsimp only [v]; rw [hdrop0, hsc]; omega
              have he1 : e = 1 := by dsimp only [e]; rw [hdrop0, hsc]
              rw [hv0, he1]
              exact ucBody_blk30_ok symAddr ab tls (by omega)
            · -- Width = 2 (`Block 7`)
              rename_i hw2_d
              have hw2 : Pure.expectedUtf8Width b0.toNat = 2 :=
                of_decide_eq_true (uc_bool_true_of_not_neg hw2_d)
              buf_enter; buf_pure
              rw [uc_bv64_ult_ofNat (by omega) (by omega)]
              by_cases h1 : pos + 1 < bs.length
              · have hc1 : decide (pos + 1 < bs.length) = true := decide_eq_true h1
                simp only [hc1, ite_true]
                buf_load 6; · exact uc_read_src_w8 hlen h1
                buf_pure; rw [uc_is_cont_64]
                have hdrop1 : bs.drop (pos + 1) = (bs[pos + 1]'h1) :: bs.drop (pos + 2) :=
                  List.drop_eq_getElem_cons h1
                buf_branch
                · rename_i hgood
                  have hpre := Pure.utf8StepPrefix_width2_valid hw2 hgood (bs.drop (pos + 2))
                  have hsc := Pure.utf8ChunkScan_step_valid (List.cons_ne_nil _ _) hpre
                  have hd2 : (b0 :: (bs[pos + 1]'h1) :: bs.drop (pos + 2)).drop 2 = bs.drop (pos + 2) := rfl
                  rw [hd2] at hsc
                  buf_enter; buf_pure; rw [← BitVec.ofNat_add]
                  exact hstepBlk2 (pos + 2) (by omega) (by omega) (by
                    dsimp only [v, e]; rw [hdrop0, hdrop1, hsc]; exact Prod.ext (by omega) rfl)
                · rename_i hbad
                  have hc : Pure.isCont (bs[pos + 1]'h1) = false := uc_bool_false_of_not_true hbad
                  have hpre := Pure.utf8StepPrefix_width2_err1 hw2 ((bs[pos + 1]'h1) :: bs.drop (pos + 2)) hc
                  have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
                  have hv0 : v = pos := by dsimp only [v]; rw [hdrop0, hdrop1, hsc]; omega
                  have he1 : e = 1 := by dsimp only [e]; rw [hdrop0, hdrop1, hsc]
                  rw [hv0, he1]
                  exact ucBody_blk30_ok symAddr ab tls (by omega)
              · have hc1 : decide (pos + 1 < bs.length) = false := decide_eq_false h1
                simp only [hc1, Bool.false_eq_true, ite_false]
                buf_load 8; · exact uc_read_zero_w8
                buf_pure; rw [uc_is_cont_64, Pure.isCont_zero]
                buf_branch
                · rename_i hne; cases hne
                · have hdrop1 : bs.drop (pos + 1) = [] := List.drop_of_length_le (by omega)
                  have hpre := Pure.utf8StepPrefix_width2_err1 hw2 [] trivial
                  have hsc := Pure.utf8ChunkScan_step_invalid (List.cons_ne_nil _ _) hpre
                  have hv0 : v = pos := by dsimp only [v]; rw [hdrop0, hdrop1, hsc]; omega
                  have he1 : e = 1 := by dsimp only [e]; rw [hdrop0, hdrop1, hsc]
                  rw [hv0, he1]
                  exact ucBody_blk30_ok symAddr ab tls (by omega)

/-- Entry Tier-1 `BufReaches` proof for the 104-instruction `utf8ChunksNextBody_l2` on non-empty `bs`. -/
private theorem ucBody_entry_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {useTables : Bool}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs tabBytes : List (BitVec 8)}
    (htab : tabBytes = Pure.utf8WidthTabBytes)
    (hb : UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (hne : bs ≠ []) :
    let v := (Pure.utf8ChunkScan bs).1
    let e := (Pure.utf8ChunkScan bs).2
    BufReaches ucBodyPfn symAddr ab tls
      (ucStop useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes v e)
      utf8ChunksNextBody_l2.entry
      [.int .w64 iterPtr, .int .w64 outPtr, .int .w64 srcPtr,
       .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 0#64,
       .int .w64 tabAddr, .int .w64 zeroAddr]
      (initRegs Mem2RegPlan.empty)
      (ucBufMem0 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs tabBytes) := by
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  dsimp only []
  buf_enter; buf_br
  have hloop := ucBody_blk3_loop symAddr ab tls
    (dqSrc := dqSrc) (dqTab := dqTab) (dqZero := dqZero) htab hb bs.length 0 hpos (by omega)
  simpa only [List.drop_zero, Nat.zero_add] using hloop

/-! ## 5. Relocation-Free 6-Insn Preamble Wrapper & Public Theorems -/

private theorem step_atom_pure_noReloc {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ R) post)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have hw := Entails.trans hctx (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)
  have hpure : (ctx ∗ regsOwn rb ∗ R) ⊢ ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx _) (Entails.trans hw (sepConj_elim_left _ _))
  have hcode := Entails.trans hw (sepConj_elim_right _ _)
  exact Reaches.assert_pure hpure fun halign => Reaches.step_pure_in_ctx hcode halign hdec heval hcont hcpu

private theorem uc_slice_prefix_valid {atom : CodeAtom}
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hpre : atom.bytes.take 16 = utf8ChunksNextPrefixBytes)
    (hlen : atom.bytes.length = 448)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true) :
    (0 % 4 == 0 &&
      utf8ChunksPrefixCanonAtom.bytes.length % 4 == 0 &&
      decide (0 + utf8ChunksPrefixCanonAtom.bytes.length ≤ atom.bytes.length) &&
      Nat.max atom.align 4 % Nat.max utf8ChunksPrefixCanonAtom.align 4 == 0 &&
      0 % Nat.max utf8ChunksPrefixCanonAtom.align 4 == 0 &&
      utf8ChunksPrefixCanonAtom.bytes == (atom.bytes.drop 0).take utf8ChunksPrefixCanonAtom.bytes.length &&
      atom.relocs.all (fun r =>
        decide (r.offset < 0 ∨ 0 + utf8ChunksPrefixCanonAtom.bytes.length ≤ r.offset))) = true := by
  have hall : atom.relocs.all (fun r => decide (r.offset < 0 ∨ 0 + 16 ≤ r.offset)) = true := by
    rw [List.all_eq_true] at hrel ⊢
    intro r hr; have := of_decide_eq_true (hrel r hr); exact decide_eq_true (Or.inr (by omega))
  simp only [utf8ChunksPrefixCanonAtom, uc_prefix_len, hlen, halign, List.drop_zero, hpre,
    beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.max_self, Nat.zero_mod]
  exact ⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by omega⟩, by decide⟩, by decide⟩, trivial⟩, hall⟩

private theorem uc_slice_body_valid {atom : CodeAtom}
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hbody : atom.bytes.drop 32 = utf8ChunksNextBodyBytes)
    (hlen : atom.bytes.length = 448)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true) :
    (32 % 4 == 0 &&
      utf8ChunksNextBodyCanonAtom.bytes.length % 4 == 0 &&
      decide (32 + utf8ChunksNextBodyCanonAtom.bytes.length ≤ atom.bytes.length) &&
      Nat.max atom.align 4 % Nat.max utf8ChunksNextBodyCanonAtom.align 4 == 0 &&
      32 % Nat.max utf8ChunksNextBodyCanonAtom.align 4 == 0 &&
      utf8ChunksNextBodyCanonAtom.bytes == (atom.bytes.drop 32).take utf8ChunksNextBodyCanonAtom.bytes.length &&
      atom.relocs.all (fun r =>
        decide (r.offset < 32 ∨ 32 + utf8ChunksNextBodyCanonAtom.bytes.length ≤ r.offset))) = true := by
  have hall : atom.relocs.all (fun r => decide (r.offset < 32 ∨ 32 + 416 ≤ r.offset)) = true := by
    rw [List.all_eq_true] at hrel ⊢
    intro r hr; have := of_decide_eq_true (hrel r hr); exact decide_eq_true (Or.inl (by omega))
  have htake : (atom.bytes.drop 32).take 416 = utf8ChunksNextBodyBytes := by
    rw [hbody, List.take_of_length_le (Nat.le_of_eq uc_body_len)]
  have hbytes : utf8ChunksNextBodyCanonAtom.bytes = utf8ChunksNextBodyBytes := uc_body_bytes_eq
  have halignC : utf8ChunksNextBodyCanonAtom.align = 4 := rfl
  simp only [hbytes, halignC, uc_body_len, hlen, halign, htake, beq_self_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Nat.max_self]
  exact ⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by omega⟩, by decide⟩, by decide⟩, trivial⟩, hall⟩

private theorem uc_interpBufMem0 {useTables : Bool}
    (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) :
    (ptsToUninit outPtr 32 ∗
     ptsToU64 iterPtr .full srcPtr ∗
     ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo srcPtr dqSrc bs ∗
     ucTables useTables tabAddr zeroAddr dqTab dqZero) ⊢
      interpBufMem arm64V4Arch.logic
        (ucBufMem0 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs Pure.utf8WidthTabBytes) := by
  have hsp1 : ptsToUninit outPtr 32 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 24) :=
    ptsToUninit_split outPtr 8 24 (by decide)
  have hsp2 : ptsToUninit (outPtr + 8#64) 24 =
      (ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 16) := by
    simpa only [show outPtr + 8#64 + 8#64 = outPtr + 16#64 by bv_omega] using
      ptsToUninit_split (outPtr + 8#64) 8 16 (by decide)
  have hsp3 : ptsToUninit (outPtr + 16#64) 16 =
      (ptsToUninit (outPtr + 16#64) 8 ∗ ptsToUninit (outPtr + 24#64) 8) := by
    simpa only [show outPtr + 16#64 + 8#64 = outPtr + 24#64 by bv_omega] using
      ptsToUninit_split (outPtr + 16#64) 8 8 (by decide)
  rw [hsp1, hsp2, hsp3]
  cases useTables <;>
    (simp only [ucBufMem0, ucTabMem, ucTables, List.cons_append, List.nil_append, ptsToU64,
      ite_true, Bool.false_eq_true, ite_false,
      interpBufMem_arm64_nil, interpBufMem_arm64_init, interpBufMem_arm64_uninit];
     sep_perm)

private theorem uc_interpBufMem1 {useTables : Bool}
    (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) (hne : bs ≠ []) :
    interpBufMem arm64V4Arch.logic
        (ucBufMem1 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs
          Pure.utf8WidthTabBytes (Pure.utf8ChunkScan bs).1 (Pure.utf8ChunkScan bs).2) ⊢
      (ptsTo srcPtr dqSrc bs ∗
       ucTables useTables tabAddr zeroAddr dqTab dqZero ∗
       utf8ChunksNextOut outPtr iterPtr srcPtr bs) := by
  cases hbs : bs with
  | nil => exact absurd hbs hne
  | cons b0 r1 =>
    have hspec := Pure.utf8ChunkScan_spec (b0 :: r1)
    dsimp only [] at hspec
    let v := (Pure.utf8ChunkScan (b0 :: r1)).1
    let e := (Pure.utf8ChunkScan (b0 :: r1)).2
    have hve_le : v + e ≤ (b0 :: r1).length := hspec.1
    have hnext : Pure.utf8ChunkNext (b0 :: r1) =
        some ((b0 :: r1).take v, ((b0 :: r1).drop v).take e, (b0 :: r1).drop (v + e)) := rfl
    have hv_len : ((b0 :: r1).take v).length = v := by rw [List.length_take]; omega
    have he_len : (((b0 :: r1).drop v).take e).length = e := by
      rw [List.length_take, List.length_drop]; omega
    have hr_len : ((b0 :: r1).drop (v + e)).length = (b0 :: r1).length - (v + e) := List.length_drop
    unfold utf8ChunksNextOut; rw [hnext]
    dsimp only []
    rw [hv_len, he_len, hr_len]
    cases useTables <;>
      (simp only [ucBufMem1, ucTabMem, ucTables, List.cons_append, List.nil_append, ptsToU64,
        ite_true, Bool.false_eq_true, ite_false,
        interpBufMem_arm64_nil, interpBufMem_arm64_init];
       sep_perm)

private theorem uc_core_of_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {useTables : Bool} {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hlen : atom.bytes.length = 448)
    (hpre : atom.bytes.take 16 = utf8ChunksNextPrefixBytes)
    (hbody : atom.bytes.drop 32 = utf8ChunksNextBodyBytes)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true)
    (hpre10 : ∀ (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr atom.id + 0x20#64)
        (ctx ∗ regsOwn { rb with x13 := tabAddr, x14 := zeroAddr } ∗ R) post →
      Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x8 = outPtr ∧ rb.x0 = iterPtr ∧
            UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs⌝ ∗
          ptsToUninit outPtr 32 ∗
          ptsToU64 iterPtr .full srcPtr ∗
          ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo srcPtr dqSrc bs ∗
          ucTables useTables tabAddr zeroAddr dqTab dqZero
        post := fun _ _ =>
          ptsTo srcPtr dqSrc bs ∗
          ucTables useTables tabAddr zeroAddr dqTab dqZero ∗
          utf8ChunksNextOut outPtr iterPtr srcPtr bs } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only []
  apply Reaches.assert_pure
    (φ := rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧
      UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (by sep_frame)
  rintro ⟨hx8, hx0, hb⟩
  let plB := bodyPlacement pl atom.id
  have hpre_addr : plB.atomAddr utf8ChunksPrefixCanonAtom.id =
      pl.atomAddr atom.id + BitVec.ofNat 64 0 := by
    simp [plB, bodyPlacement, utf8ChunksPrefixCanonAtom, utf8ChunksPrefixCanonId, utf8ChunksNextBodyCanonId]
  have hbody_addr : plB.atomAddr utf8ChunksNextBodyCanonAtom.id =
      pl.atomAddr atom.id + BitVec.ofNat 64 32 := by
    have hid : utf8ChunksNextBodyCanonAtom.id = utf8ChunksNextBodyCanonId := rfl
    rw [hid]
    simp [plB, bodyPlacement]
  have hcode_pre : ctx ⊢ CodeAtomLoaded utf8ChunksPrefixCanonAtom plB :=
    Entails.trans hcode (CodeAtomLoaded.sliceSubAtom_noReloc (startOff := 0) hpre_addr rfl
      (uc_slice_prefix_valid halign hpre hlen hrel))
  have hcode_body : ctx ⊢ CodeAtomLoaded utf8ChunksNextBodyCanonAtom plB :=
    Entails.trans hcode (CodeAtomLoaded.sliceSubAtom_noReloc (startOff := 32) hbody_addr rfl
      (uc_slice_body_valid halign hbody hlen hrel))
  have hbase_eq : pl.atomAddr atom.id = plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 0 := by
    simpa [BitVec.add_zero] using hpre_addr.symm
  rw [hbase_eq]
  -- +0x00: ldr x10, [x0, #8]
  let rb1 : MachineRegs := { rb0 with x10 := BitVec.ofNat 64 bs.length }
  refine Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
    (step_atom_memRead_noReloc (off := 0) (inst := .ldr .W64 .X64 false .x10 (.Offset .x0 8#64))
      (rb := rb0) (rb' := rb1) (nextPc := plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 4)
      (addr := iterPtr + 8#64) (dq := .full) (bs := leBytes64 (BitVec.ofNat 64 bs.length)) (width := 8)
      hcode_pre (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
      (by rw [← hx0]; rfl)
      (leBytes64_length _)
      (by
        have hpc : (plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 0) + 4#64 =
            plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 4 := by bv_omega
        change some (plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 0 + 4#64,
            { rb0 with x10 := word64OfBytesLE (leBytes64 (BitVec.ofNat 64 bs.length)) 0 }) =
          some (plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 4, rb1)
        rw [hpc, word64OfBytesLE_leBytes64]) ?_)
  -- +0x04: cbz x10, +0x1b8
  by_cases hbs : bs = []
  · subst hbs
    simp only [List.length_nil] at rb1 ⊢
    refine Reaches.mono_pre (by sep_perm)
      (step_atom_pure_noReloc (off := 4) (inst := .cbz .W64 false .x10 0x1b4#64)
        (rb := rb1) (rb' := rb1) (nextPc := plB.atomAddr utf8ChunksNextBodyCanonAtom.id + BitVec.ofNat 64 0x198)
        hcode_pre (by decide) (by decide) (by decide) (by decide)
        (by decide)
        (by
          rw [stepper_evalPureInstr?_cbz]
          have hpc : (plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 4) + 0x1b4#64 =
              plB.atomAddr utf8ChunksNextBodyCanonAtom.id + BitVec.ofNat 64 0x198 := by
            rw [hpre_addr, hbody_addr]; bv_omega
          have hr10 : rb1.readReg .W64 .x10 = 0#64 := rfl
          rw [hr10, hpc]; rfl) ?_)
    -- +0x1b8 (body +0x198): str xzr, [x8]
    have hsp_out : ptsToUninit outPtr 32 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 24) :=
      ptsToUninit_split outPtr 8 24 (by decide)
    have hdec198 : Arm64.decode (word32OfBytesLE utf8ChunksNextBodyCanonAtom.bytes 0x198) =
        some (.str .X64 .xzr (.Offset .x8 0#64)) := by decide +kernel
    have hdec19c : Arm64.decode (word32OfBytesLE utf8ChunksNextBodyCanonAtom.bytes 0x19c) =
        some (.ret .x30) := by decide +kernel
    have hlen198 : 0x198 + 4 ≤ utf8ChunksNextBodyCanonAtom.bytes.length := by decide +kernel
    have hlen19c : 0x19c + 4 ≤ utf8ChunksNextBodyCanonAtom.bytes.length := by decide +kernel
    refine Reaches.mono_pre (by rw [hsp_out]; sep_perm)
      (step_atom_memWrite_uninit_noReloc (off := 0x198) (inst := .str .X64 .xzr (.Offset .x8 0#64))
        (rb := rb1) (rb' := rb1) (nextPc := plB.atomAddr utf8ChunksNextBodyCanonAtom.id + BitVec.ofNat 64 0x19c)
        (addr := outPtr) (newBs := leBytes64 0#64)
        hcode_body (by decide) hlen198 (by decide) (by decide)
        hdec198 rfl
        (by
          have hpc : (plB.atomAddr utf8ChunksNextBodyCanonAtom.id + BitVec.ofNat 64 0x198) + 4#64 =
              plB.atomAddr utf8ChunksNextBodyCanonAtom.id + BitVec.ofNat 64 0x19c := by bv_omega
          change some (rb0.x8 + 0#64, leBytes64 0#64,
              (plB.atomAddr utf8ChunksNextBodyCanonAtom.id + BitVec.ofNat 64 0x198) + 4#64, rb1) = _
          rw [hx8, BitVec.add_zero, hpc]) ?_)
    -- +0x1bc (body +0x19c): ret
    refine Reaches.mono_pre (by sep_perm)
      (step_atom_pure_noReloc (off := 0x19c) (inst := .ret .x30)
        (rb := rb1) (rb' := rb1) (nextPc := rb0.x30)
        hcode_body (by decide) hlen19c (by decide) (by decide)
        hdec19c
        (by rw [evalPureInstr?_ret]; rfl) ?_)
    have hcs : CalleeSavedPreserved rb0 rb1 := by constructor <;> rfl
    refine Reaches.ret rfl hcs (Entails.trans ?_ (bupd_intro _))
    dsimp only [utf8ChunksNextOut, Pure.utf8ChunkNext, ptsToU64]
    sep_frame
  · have hpos : 0 < bs.length := List.length_pos_iff.mpr hbs
    have hnz : BitVec.ofNat 64 bs.length ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      have hlt : bs.length < 2 ^ 64 := by have := hb.len_lt; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
      omega
    refine Reaches.mono_pre (by sep_perm)
      (step_atom_pure_noReloc (off := 4) (inst := .cbz .W64 false .x10 0x1b4#64)
        (rb := rb1) (rb' := rb1) (nextPc := plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 8)
        hcode_pre (by decide) (by decide) (by decide) (by decide)
        (by decide)
        (by
          rw [stepper_evalPureInstr?_cbz]
          have hpc : (plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 4) + 4#64 =
              plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 8 := by bv_omega
          have hr10 : rb1.readReg .W64 .x10 = BitVec.ofNat 64 bs.length := rfl
          have hbeq : (BitVec.ofNat 64 bs.length == 0#64) = false := beq_eq_false_iff_ne.mpr hnz
          rw [hr10, hpc, hbeq]; rfl) ?_)
    -- +0x08: ldr x9, [x0]
    let rb2 : MachineRegs := { rb1 with x9 := srcPtr }
    refine Reaches.mono_pre (by sep_perm)
      (step_atom_memRead_noReloc (off := 8) (inst := .ldr .W64 .X64 false .x9 (.Offset .x0 0#64))
        (rb := rb1) (rb' := rb2) (nextPc := plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 12)
        (addr := iterPtr) (dq := .full) (bs := leBytes64 srcPtr) (width := 8)
        hcode_pre (by decide) (by decide) (by decide) (by decide)
        (by decide) rfl
        (by change some (rb0.x0 + 0#64, 8) = some (iterPtr, 8); rw [hx0, BitVec.add_zero])
        (leBytes64_length _)
        (by
          have hpc : (plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 8) + 4#64 =
              plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 12 := by bv_omega
          change some (plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 8 + 4#64,
              { rb1 with x9 := word64OfBytesLE (leBytes64 srcPtr) 0 }) =
            some (plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 12, rb2)
          rw [hpc, word64OfBytesLE_leBytes64]) ?_)
    -- +0x0c: mov x11, xzr
    let rb3 : MachineRegs := { rb2 with x11 := 0#64 }
    refine Reaches.mono_pre (by sep_perm)
      (step_atom_pure_noReloc (off := 12) (inst := .logicalShift .W64 .ORR .x11 .xzr .xzr .LSL 0)
        (rb := rb2) (rb' := rb3) (nextPc := pl.atomAddr atom.id + 0x10#64)
        hcode_pre (by decide) (by decide) (by decide) (by decide)
        (by decide)
        (by
          rw [evalPureInstr?_logicalShift]
          have hpc : (plB.atomAddr utf8ChunksPrefixCanonAtom.id + BitVec.ofNat 64 12) + 4#64 =
              pl.atomAddr atom.id + 0x10#64 := by rw [hpre_addr]; bv_omega
          simp only [evalLogicalShiftPure, evalLogicalPure, Arm64.shiftVal, applyOptPState,
            MachineRegs.readReg, MachineRegs.writeReg, MachineRegs.readReg64,
            MachineRegs.writeReg64, Arm64.shift64, Bool.false_eq_true, ite_false, hpc]
          rfl) ?_)
    -- +0x10..+0x20: caller-supplied preamble (`hpre10`)
    let rFrame : SepProp :=
      StackBelow rb0.sp 0 ∗ ptsToUninit outPtr 32 ∗
      ptsToU64 iterPtr .full srcPtr ∗
      ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo srcPtr dqSrc bs ∗ ucTables useTables tabAddr zeroAddr dqTab dqZero
    refine Reaches.mono_pre (by dsimp only [rFrame, ptsToU64]; sep_perm)
      (hpre10 rb3 rFrame _ ?_)
    -- +0x20..+0x1b4: ProofLib V5 Tier-1 verified 104-insn body (`utf8ChunksNextBody_l2`)
    let rbBody : MachineRegs := { rb3 with x13 := tabAddr, x14 := zeroAddr }
    have hpc20 : pl.atomAddr atom.id + 0x20#64 = plB.atomAddr utf8ChunksNextBodyCanonAtom.id := by
      simpa using hbody_addr.symm
    rw [hpc20]
    have hVenBody : ctx ⊢ AtomVeneersLoaded utf8ChunksNextBodyCanonAtom plB :=
      Entails.trans (affine_elim ctx)
        (atomVeneersLoaded_of_relocs (fun _ hr => by
          have hnil : utf8ChunksNextBodyCanonAtom.relocs = [] := rfl
          rw [hnil] at hr; cases hr))
    let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) utf8ChunksNextBody_ccTable
    let bodyPost : List Val → SepProp := fun _ =>
      ptsTo srcPtr dqSrc bs ∗
      ucTables useTables tabAddr zeroAddr dqTab dqZero ∗
      utf8ChunksNextOut outPtr iterPtr srcPtr bs
    obtain ⟨ab, hLowerReach⟩ := utf8ChunksNextBody_lowerSound onExit plB ctx envCtx
      hcode_body hVenBody 0#64 rbBody 0 bodyPost bodyPost hsp (Nat.le_refl 0)
    have hArgsEq : readCallConvArgs utf8ChunksNextBody_cc rbBody =
        [Val.int .w64 iterPtr, Val.int .w64 outPtr, Val.int .w64 srcPtr,
         Val.int .w64 (BitVec.ofNat 64 bs.length), Val.int .w64 0#64,
         Val.int .w64 tabAddr, Val.int .w64 zeroAddr] := by
      change [Val.int .w64 rb0.x0, Val.int .w64 rb0.x8, Val.int .w64 srcPtr,
              Val.int .w64 (BitVec.ofNat 64 bs.length), Val.int .w64 0#64,
              Val.int .w64 tabAddr, Val.int .w64 zeroAddr] = _
      rw [hx0, hx8]
    have hWp :
        interpBufMem arm64V4Arch.logic
          (ucBufMem0 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs Pure.utf8WidthTabBytes) ⊢
        (allocaRes utf8ChunksNextBody_l2.allocas ab -∗
          uninitBupd arm64V4Arch.logic
            (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } utf8ChunksNextBody_l2 ab
              (fun rets => |==> (allocaRes utf8ChunksNextBody_l2.allocas ab ∗ bodyPost rets))
              (fun rets => |==> (allocaRes utf8ChunksNextBody_l2.allocas ab ∗ bodyPost rets))
              (fun out _ => onExit out) (readCallConvArgs utf8ChunksNextBody_cc rbBody))) := by
      rw [hArgsEq]
      refine sepImp_intro ?_
      have hBuf := wpFnTerm_of_bufReaches_noKept (A := arm64V4Arch) (envCtx := envCtx)
        (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun out _ => onExit out)
        (arm64WpSyscall_frame_l .erased { tlsBase := 0#64 } (fun out _ => onExit out))
        utf8ChunksNextBody_l2 Mem2RegPlan.empty (checkMem2Reg_empty utf8ChunksNextBody_l2) rfl
        [Val.int .w64 iterPtr, Val.int .w64 outPtr, Val.int .w64 srcPtr,
         Val.int .w64 (BitVec.ofNat 64 bs.length), Val.int .w64 0#64,
         Val.int .w64 tabAddr, Val.int .w64 zeroAddr] []
        (ucBufMem0 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs Pure.utf8WidthTabBytes)
        (ucBufMem1 useTables outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs
          Pure.utf8WidthTabBytes (Pure.utf8ChunkScan bs).1 (Pure.utf8ChunkScan bs).2)
        emp bodyPost bodyPost
        (ucBody_entry_ok envCtx.symAddr ab 0#64 rfl hb hbs)
        (Entails.trans (sepConj_elim_left _ emp)
          (uc_interpBufMem1 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs hbs))
      simp only [boundedAllocas_eq_allocaRes] at hBuf
      refine Entails.trans ?_ (Entails.trans hBuf (uninitBupd_intro arm64V4Arch.logic _))
      change (interpBufMem arm64V4Arch.logic _ ∗ allocaRes utf8ChunksNextBody_l2.allocas ab) ⊢
        ((interpBufMem arm64V4Arch.logic _ ∗ emp) ∗ allocaRes utf8ChunksNextBody_l2.allocas ab)
      sep_perm
    have hPreEnt :
        (ctx ∗ regsOwn rbBody ∗ rFrame) ⊢
        (ctx ∗ regsOwn rbBody ∗ StackBelow rbBody.sp 0 ∗
          (allocaRes utf8ChunksNextBody_l2.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } utf8ChunksNextBody_l2 ab
                (fun rets => |==> (allocaRes utf8ChunksNextBody_l2.allocas ab ∗ bodyPost rets))
                (fun rets => |==> (allocaRes utf8ChunksNextBody_l2.allocas ab ∗ bodyPost rets))
                (fun out _ => onExit out) (readCallConvArgs utf8ChunksNextBody_cc rbBody)))) := by
      dsimp only [rFrame]
      change (ctx ∗ regsOwn rbBody ∗ StackBelow rb0.sp 0 ∗
        (ptsToUninit outPtr 32 ∗ ptsToU64 iterPtr .full srcPtr ∗
         ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsTo srcPtr dqSrc bs ∗ ucTables useTables tabAddr zeroAddr dqTab dqZero)) ⊢ _
      have hspEq : rbBody.sp = rb0.sp := rfl
      rw [hspEq]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact Entails.trans (uc_interpBufMem0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) hWp
    refine Reaches.conseq hPreEnt (fun pc' => ?_) hLowerReach
    have hx30Eq : rbBody.x30 = rb0.x30 := rfl
    have hspEq : rbBody.sp = rb0.sp := rfl
    rw [hx30Eq, hspEq]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine pure_sepConj_elim_left fun hcsBody => ?_
    have hcs0 : CalleeSavedPreserved rb0 rb' := by
      have hcsPre : CalleeSavedPreserved rb0 rbBody := by constructor <;> rfl
      exact CalleeSavedPreserved.trans hcsPre (by simpa [CalleeSavedPreservedFor] using hcsBody)
    refine Entails.trans (pure_sepConj_intro_left hcs0 (Entails.refl _)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-- Generic preamble lifter for full RFC 3629 `utf8ChunksNextSpec`. -/
theorem utf8ChunksNext_of_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hlen : atom.bytes.length = 448)
    (hpre : atom.bytes.take 16 = utf8ChunksNextPrefixBytes)
    (hbody : atom.bytes.drop 32 = utf8ChunksNextBodyBytes)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true)
    (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8))
    (hpre10 : ∀ (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr atom.id + 0x20#64)
        (ctx ∗ regsOwn { rb with x13 := tabAddr, x14 := zeroAddr } ∗ R) post →
      Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextSpec outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hbase := uc_core_of_preamble (useTables := true) (outPtr := outPtr) (iterPtr := iterPtr)
    (srcPtr := srcPtr) (tabAddr := tabAddr) (zeroAddr := zeroAddr)
    (dqSrc := dqSrc) (dqTab := dqTab) (dqZero := dqZero) (bs := bs)
    hcode halign hlen hpre hbody hrel hpre10
  intro rb0 stackAvail hsp hst
  dsimp only [utf8ChunksNextSpec]
  apply Reaches.assert_pure
    (φ := rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧ bs.length < 2 ^ 63 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      iterPtr.toNat + 16 ≤ 2 ^ 64 ∧ tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ zeroAddr.toNat + 1 ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx8, hx0, hlt, hsrc, hout, hit, htab, hzero⟩
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) (hbase rb0 stackAvail hsp hst))
  · dsimp only [ucTables]; simp only [↓reduceIte]
    have hbd : rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧
        UcBounds true outPtr iterPtr srcPtr tabAddr zeroAddr bs :=
      ⟨hx8, hx0, ⟨hlt, hsrc, hout, hit, fun _ => htab, fun _ => hzero, fun h => by cases h⟩⟩
    exact Entails.trans (pure_sepConj_intro_left hbd (Entails.refl _)) (by sep_frame)
  · dsimp only [ucTables]; simp only [↓reduceIte]
    exact sepConj_mono_right _ (sepExists_mono fun _ => by sep_frame)

/-- Generic preamble lifter for zero-table pure-ASCII `utf8ChunksNextAsciiSpec`. -/
theorem utf8ChunksNext_ascii_of_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hlen : atom.bytes.length = 448)
    (hpre : atom.bytes.take 16 = utf8ChunksNextPrefixBytes)
    (hbody : atom.bytes.drop 32 = utf8ChunksNextBodyBytes)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true)
    (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8))
    (hpre10 : ∀ (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr atom.id + 0x20#64)
        (ctx ∗ regsOwn { rb with x13 := tabAddr, x14 := zeroAddr } ∗ R) post →
      Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextAsciiSpec outPtr iterPtr srcPtr dqSrc bs) := by
  have hbase := uc_core_of_preamble (useTables := false) (outPtr := outPtr) (iterPtr := iterPtr)
    (srcPtr := srcPtr) (tabAddr := tabAddr) (zeroAddr := zeroAddr)
    (dqSrc := dqSrc) (dqTab := .discarded) (dqZero := .discarded) (bs := bs)
    hcode halign hlen hpre hbody hrel hpre10
  intro rb0 stackAvail hsp hst
  dsimp only [utf8ChunksNextAsciiSpec]
  apply Reaches.assert_pure
    (φ := rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧ (∀ b ∈ bs, b.toNat < 0x80) ∧
      bs.length < 2 ^ 63 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧ iterPtr.toNat + 16 ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx8, hx0, hascii, hlt, hsrc, hout, hit⟩
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) (hbase rb0 stackAvail hsp hst))
  · dsimp only [ucTables]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hbd : rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧
        UcBounds false outPtr iterPtr srcPtr tabAddr zeroAddr bs :=
      ⟨hx8, hx0, ⟨hlt, hsrc, hout, hit, (fun h => by cases h), (fun h => by cases h), fun _ => hascii⟩⟩
    exact Entails.trans (pure_sepConj_intro_left hbd (Entails.refl _)) (by sep_frame)
  · dsimp only [ucTables]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact sepConj_mono_right _ (sepExists_mono fun _ => by sep_frame)

/-- Standalone `.adrPrelLo21` stepper (`ADR Xd, target`) inside `CodeAtomLoaded atom pl`. -/
private theorem step_atom_single_adr {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .adrPrelLo21)
    (hstand : isStandaloneRelocOffset atom off = true)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hw0_hdr : (word32OfBytesLE atom.bytes off) &&& 0x9f000000#32 = 0x10000000#32)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64
        (Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5))
        (pl.resolveTarget r.target r.addend)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have hextr := codeAtomLoaded_word_singleReloc (atom := atom) (pl := pl) hrel hstand halign_atom
  apply Reaches.dupl_pers (C := ctx)
  refine Reaches.mono_pre (P' := (∃ₛ wElf,
      ⌜SingleRelocProp atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (word32OfBytesLE atom.bytes off) wElf r ∧
        (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 wElf)) ∗
      (ctx ∗ regsOwn rb ∗ R)) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono (Entails.trans hctx hextr) (Entails.refl _))
    sep_frame
  · rw [sepExists_sepConj_left]
    apply Reaches.exists_left; intro wElf
    refine Reaches.mono_pre (by sep_perm) ?_
    apply Reaches.pure_left; rintro ⟨hprop, halign_pc⟩
    have hsr : singleRelocRealizesWord atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (word32OfBytesLE atom.bytes off) wElf r = true :=
      (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hprop
    simp only [singleRelocRealizesWord, hkind, Bool.and_eq_true, adrInRangeBV_iff,
      beq_iff_eq] at hsr
    rcases hsr with ⟨hrange, hwElf⟩
    rw [hwElf]
    have hdec := decode_adrWord hw0_hdr hrange
    have hev := evalPureInstr?_adr (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (pl.resolveTarget r.target r.addend)
      (Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5)) rb
    have hcode_w : (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (Arm64.Obj.adrWord (word32OfBytesLE atom.bytes off)
          (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pl.resolveTarget r.target r.addend))) ∗ ctx) ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (leBytes32 (Arm64.Obj.adrWord (word32OfBytesLE atom.bytes off)
            (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pl.resolveTarget r.target r.addend))) :=
      sepConj_elim_left _ _
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.step_pure_in_ctx hcode_w halign_pc hdec hev ?_)
    exact Reaches.mono_pre (by sep_frame) hcont

private theorem utf8ChunksNext_adrp_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrpAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : Reaches onExit (pl.atomAddr atom.id + 0x20#64)
      (ctx ∗ regsOwn { rb with
        x13 := pl.resolveTarget tabTarget tabAddend,
        x14 := pl.resolveTarget zeroTarget zeroAddend } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post := by
  have hw4 : word32OfBytesLE utf8ChunksNextAdrpTemplateBytes 16 = 0x9000000d#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrpTemplateWords 4 (by decide)).trans (by decide)
  have hw5 : word32OfBytesLE utf8ChunksNextAdrpTemplateBytes 20 = 0x910001ad#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrpTemplateWords 5 (by decide)).trans (by decide)
  have hw6 : word32OfBytesLE utf8ChunksNextAdrpTemplateBytes 24 = 0x9000000e#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrpTemplateWords 6 (by decide)).trans (by decide)
  have hw7 : word32OfBytesLE utf8ChunksNextAdrpTemplateBytes 28 = 0x910001ce#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrpTemplateWords 7 (by decide)).trans (by decide)
  have hpair10 : relaxableAdrpAddAt atom 0x10 =
      some (13#32, { offset := 0x10, kind := .adrpHi21, target := tabTarget, addend := tabAddend }) := by
    unfold relaxableAdrpAddAt; rw [hok.relocs_ok, hok.bytes_ok]
    simp [utf8ChunksNextAdrpRelocsOf, relocSiteAt, hw4, hw5]; decide
  have hpair18 : relaxableAdrpAddAt atom 0x18 =
      some (14#32, { offset := 0x18, kind := .adrpHi21, target := zeroTarget, addend := zeroAddend }) := by
    unfold relaxableAdrpAddAt; rw [hok.relocs_ok, hok.bytes_ok]
    simp [utf8ChunksNextAdrpRelocsOf, relocSiteAt, hw6, hw7]; decide
  refine step_atom_adrpAdd (off := 0x10) hcode hpair10 hok.align_ok ?_
  have h18 : (pl.atomAddr atom.id + BitVec.ofNat 64 0x10) + 8#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 0x18 := by bv_solve
  rw [h18]
  refine step_atom_adrpAdd (off := 0x18) hcode hpair18 hok.align_ok ?_
  have h20 : (pl.atomAddr atom.id + BitVec.ofNat 64 0x18) + 8#64 =
      pl.atomAddr atom.id + 0x20#64 := by bv_solve
  rw [h20]; exact hcont

private theorem utf8ChunksNext_adr_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : Reaches onExit (pl.atomAddr atom.id + 0x20#64)
      (ctx ∗ regsOwn { rb with
        x13 := pl.resolveTarget tabTarget tabAddend,
        x14 := pl.resolveTarget zeroTarget zeroAddend } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post := by
  have hw4 : word32OfBytesLE atom.bytes 0x10 = 0xd503201f#32 := by
    rw [hok.bytes_ok]
    exact (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrTemplateWords 4 (by decide)).trans (by decide)
  have hw5 : word32OfBytesLE atom.bytes 0x14 = 0x1000000d#32 := by
    rw [hok.bytes_ok]
    exact (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrTemplateWords 5 (by decide)).trans (by decide)
  have hw6 : word32OfBytesLE utf8ChunksNextAdrTemplateBytes 24 = 0x9000000e#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrTemplateWords 6 (by decide)).trans (by decide)
  have hw7 : word32OfBytesLE utf8ChunksNextAdrTemplateBytes 28 = 0x910001ce#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrTemplateWords 7 (by decide)).trans (by decide)
  have hrel10 : relocSiteAt atom.relocs 0x10 = none := by
    rw [hok.relocs_ok]; simp [utf8ChunksNextAdrRelocsOf, relocSiteAt]
  have hrel14 : relocSiteAt atom.relocs 0x14 =
      some { offset := 0x14, kind := .adrPrelLo21, target := tabTarget, addend := tabAddend } := by
    rw [hok.relocs_ok]; simp [utf8ChunksNextAdrRelocsOf, relocSiteAt]
  have hstand14 : isStandaloneRelocOffset atom 0x14 = true := by
    refine isStandaloneRelocOffset_of_kind hrel14 ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro h; cases h)
  have hlen : 0x10 + 4 ≤ atom.bytes.length := by
    rw [hok.bytes_ok]
    have hsh := uc_template_shape [0xd503201f#32, 0x1000000d#32, 0x9000000e#32, 0x910001ce#32] rfl
    dsimp only [utf8ChunksNextAdrTemplateBytes, utf8ChunksNextAdrTemplateWords]
    rw [hsh.1]; omega
  have hpair18 : relaxableAdrpAddAt atom 0x18 =
      some (14#32, { offset := 0x18, kind := .adrpHi21, target := zeroTarget, addend := zeroAddend }) := by
    unfold relaxableAdrpAddAt; rw [hok.relocs_ok, hok.bytes_ok]
    simp [utf8ChunksNextAdrRelocsOf, relocSiteAt, hw6, hw7]; decide
  have hcode10 : ctx ⊢
      ⌜(pl.atomAddr atom.id + 0x10#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr atom.id + 0x10#64) (leBytes32 0xd503201f#32) := by
    have h := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) (off := 0x10)
      (by decide) hlen hrel10 hok.align_ok
    rw [hw4] at h; exact Entails.trans hcode h
  apply Reaches.dupl_pers (C := ctx)
  refine Reaches.mono_pre (P' :=
    (⌜(pl.atomAddr atom.id + 0x10#64).toNat % 4 = 0⌝ ∗
     codeAt (pl.atomAddr atom.id + 0x10#64) (leBytes32 0xd503201f#32)) ∗
    (ctx ∗ regsOwn rb ∗ R)) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono hcode10 (Entails.refl _)); sep_frame
  · refine Reaches.mono_pre (by sep_perm) ?_
    apply Reaches.pure_left; intro halign10
    have hcw : (codeAt (pl.atomAddr atom.id + 0x10#64) (leBytes32 0xd503201f#32) ∗ ctx) ⊢
        codeAt (pl.atomAddr atom.id + 0x10#64) (leBytes32 0xd503201f#32) := sepConj_elim_left _ _
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.step_pure_in_ctx hcw halign10 decode_nopWord
        (evalPureInstr?_nop (pl.atomAddr atom.id + 0x10#64) rb) ?_)
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ R) (by sep_frame) ?_
    have h14 : (pl.atomAddr atom.id + 0x10#64) + 4#64 =
        pl.atomAddr atom.id + BitVec.ofNat 64 0x14 := by bv_solve
    rw [h14]
    refine step_atom_single_adr (off := 0x14) hcode hrel14 rfl hstand14 hok.align_ok
      (by rw [hw5]; decide) ?_
    have h18 : (pl.atomAddr atom.id + BitVec.ofNat 64 0x14) + 4#64 =
        pl.atomAddr atom.id + BitVec.ofNat 64 0x18 := by bv_solve
    rw [h18, hw5]
    refine step_atom_adrpAdd (off := 0x18) hcode hpair18 hok.align_ok ?_
    have h20 : (pl.atomAddr atom.id + BitVec.ofNat 64 0x18) + 8#64 =
        pl.atomAddr atom.id + 0x20#64 := by bv_solve
    rw [h20]; exact hcont

/-- Turnkey full-UTF-8 verification of `Utf8Chunks::next` for the unrelaxed / `ld.lld`-relaxable
    `ADRP + ADD` variant (`+0x10 adrp x13; +0x14 add x13; +0x18 adrp x14; +0x1c add x14`). -/
theorem utf8ChunksNext_adrp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrpAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (outPtr iterPtr srcPtr : BitVec 64) (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextSpec outPtr iterPtr srcPtr
        (pl.resolveTarget tabTarget tabAddend) (pl.resolveTarget zeroTarget zeroAddend)
        dqSrc dqTab dqZero bs) := by
  have hsh := uc_template_shape [0x9000000d#32, 0x910001ad#32, 0x9000000e#32, 0x910001ce#32] rfl
  exact utf8ChunksNext_of_preamble hcode hok.align_ok
    (by rw [hok.bytes_ok]; exact hsh.1) (by rw [hok.bytes_ok]; exact hsh.2.1)
    (by rw [hok.bytes_ok]; exact hsh.2.2)
    (by rw [hok.relocs_ok]; simp [utf8ChunksNextAdrpRelocsOf])
    outPtr iterPtr srcPtr _ _ dqSrc dqTab dqZero bs (utf8ChunksNext_adrp_preamble hok hcode)

/-- Zero-table pure-ASCII corollary for the `ADRP + ADD` (or `ld.lld`-relaxable) `Utf8Chunks::next`
    atom (`∀ b ∈ bs, b.toNat < 0x80`). -/
theorem utf8ChunksNext_adrp_ascii_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrpAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (outPtr iterPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextAsciiSpec outPtr iterPtr srcPtr dqSrc bs) := by
  have hsh := uc_template_shape [0x9000000d#32, 0x910001ad#32, 0x9000000e#32, 0x910001ce#32] rfl
  exact utf8ChunksNext_ascii_of_preamble hcode hok.align_ok
    (by rw [hok.bytes_ok]; exact hsh.1) (by rw [hok.bytes_ok]; exact hsh.2.1)
    (by rw [hok.bytes_ok]; exact hsh.2.2)
    (by rw [hok.relocs_ok]; simp [utf8ChunksNextAdrpRelocsOf])
    outPtr iterPtr srcPtr _ _ dqSrc bs (utf8ChunksNext_adrp_preamble hok hcode)

/-- Turnkey full-UTF-8 verification of `Utf8Chunks::next` for the explicitly relaxed `NOP + ADR`
    variant (`+0x10 nop; +0x14 adr x13; +0x18 adrp x14; +0x1c add x14`). -/
theorem utf8ChunksNext_adr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (outPtr iterPtr srcPtr : BitVec 64) (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextSpec outPtr iterPtr srcPtr
        (pl.resolveTarget tabTarget tabAddend) (pl.resolveTarget zeroTarget zeroAddend)
        dqSrc dqTab dqZero bs) := by
  have hsh := uc_template_shape [0xd503201f#32, 0x1000000d#32, 0x9000000e#32, 0x910001ce#32] rfl
  exact utf8ChunksNext_of_preamble hcode hok.align_ok
    (by rw [hok.bytes_ok]; exact hsh.1) (by rw [hok.bytes_ok]; exact hsh.2.1)
    (by rw [hok.bytes_ok]; exact hsh.2.2)
    (by rw [hok.relocs_ok]; simp [utf8ChunksNextAdrRelocsOf])
    outPtr iterPtr srcPtr _ _ dqSrc dqTab dqZero bs (utf8ChunksNext_adr_preamble hok hcode)

/-- Zero-table pure-ASCII corollary for the explicitly relaxed `NOP + ADR` `Utf8Chunks::next`
    atom (`∀ b ∈ bs, b.toNat < 0x80`). -/
theorem utf8ChunksNext_adr_ascii_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (outPtr iterPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextAsciiSpec outPtr iterPtr srcPtr dqSrc bs) := by
  have hsh := uc_template_shape [0xd503201f#32, 0x1000000d#32, 0x9000000e#32, 0x910001ce#32] rfl
  exact utf8ChunksNext_ascii_of_preamble hcode hok.align_ok
    (by rw [hok.bytes_ok]; exact hsh.1) (by rw [hok.bytes_ok]; exact hsh.2.1)
    (by rw [hok.bytes_ok]; exact hsh.2.2)
    (by rw [hok.relocs_ok]; simp [utf8ChunksNextAdrRelocsOf])
    outPtr iterPtr srcPtr _ _ dqSrc bs (utf8ChunksNext_adr_preamble hok hcode)

end VerifiedLibraries.RustStd

end
