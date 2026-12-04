/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import ProofLib
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Post-Refill Slot Shift & `12 × memcpy` Column Write-Back (`KyberKeyGenSampleRow`)

Proves `kg_sample_row_ok : KgSampleRowSpec` (`+0x31d0 → +0x023c` of `kyberKeyGenNeonAtom`),
shifting the four `512`-byte sampled polynomials in `[sp + 0x0950 .. sp + 0x11d0)`, executing
the four `3 × memcpy` bounce triples into strided column `aColSep sp c`, restoring scratch
buffers to `ptsToUninit`, and proving `Col4Represents col16 (sampleMatrixWith sampleNtt 4 rho true) c`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRow

open Arm64 (word32OfBytesLE leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved Reaches
  regsOwn ptsTo ptsToUninit
)
open Carbon.ObjLink (CodeAtom LinkPlacement relocSiteAt CodeAtomLoaded word32OfBytesLE_drop_take)
open CryptoGames.MLKEM (Poly Poly16 bytesToPoly16 sampleNtt sampleMatrixWith zeroPoly)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE packHalfwordsLE_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  poly32Bytes poly32Bytes_polyVec128_bytesToPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (sampleMatrixPoly_of_clamped256)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap slotWordsFrom slot34WordsAt poly32WordsAt
  unfold_slot544_to_words34 fold_words32_to_take512
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail step_sample_memcpy_uninit
  RowClampedInv enter_seg_block exit_seg_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_memcpy
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  Col4Represents aColSep aColUninit
  kgColHdrOff kgPostRefillOff
  KgPostSqzRegs KgColEndRegs kgRowConsts KgSampleRowSpec
)

/-! ## 1. Tight Region Slice (`+0x31d0 .. +0x376c`, `1,436` B) & Sub-Atoms -/

private theorem kgNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 0x72d4 := by
  decide +kernel

private theorem kgNeonAtom_align : Nat.max kyberKeyGenNeonAtom.align 4 % 4 = 0 := rfl

private def kgTailBytes : List (BitVec 8) :=
  kyber_slice_bytes% kyberKeyGenNeonAtom 0x31d0 0x59c

private theorem kgTailBytes_eq :
    kgTailBytes = (kyberKeyGenNeonAtom.bytes.drop 0x31d0).take 0x59c := by
  decide +kernel

private theorem list_drop_take_sub {α : Type} (l : List α) {base N off len : Nat}
    (hle : off + len ≤ N) :
    (((l.drop base).take N).drop off).take len = (l.drop (base + off)).take len := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

private theorem kgSub_bytes_eq {off len : Nat} {bs : List (BitVec 8)}
    (hle : off + len ≤ 0x59c) (hslice : bs = (kgTailBytes.drop off).take len) :
    bs = (kyberKeyGenNeonAtom.bytes.drop (0x31d0 + off)).take len := by
  rw [hslice, kgTailBytes_eq, list_drop_take_sub _ hle]

private theorem kgBlWord_of_tail {off : Nat} (hle : off + 4 ≤ 0x59c)
    (hw : (word32OfBytesLE kgTailBytes off) &&& 0xfc000000#32 = 0x94000000#32) :
    (word32OfBytesLE kyberKeyGenNeonAtom.bytes (0x31d0 + off)) &&& 0xfc000000#32 =
      0x94000000#32 := by
  rw [← word32OfBytesLE_drop_take kyberKeyGenNeonAtom.bytes hle, ← kgTailBytes_eq]
  exact hw

private def kgShift1Atom : CodeAtom := subAtom 1450 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x31d0 0x1ec)
private theorem kgShift1Atom_len : kgShift1Atom.bytes.length = 0x1ec := by decide +kernel
private theorem kgShift1Atom_norel : kgShift1Atom.relocs = [] := rfl
private theorem kgShift1Atom_align : Nat.max kgShift1Atom.align 4 % 4 = 0 := rfl
private theorem kgShift1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgShift1Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x31d0#64)) := by
  rw [show kgShift1Atom = subAtom 1450 kgShift1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x31d0) (len := 0x1ec) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x000) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgShift2Atom : CodeAtom := subAtom 1451 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x33bc 0x228)
private theorem kgShift2Atom_len : kgShift2Atom.bytes.length = 0x228 := by decide +kernel
private theorem kgShift2Atom_norel : kgShift2Atom.relocs = [] := rfl
private theorem kgShift2Atom_align : Nat.max kgShift2Atom.align 4 % 4 = 0 := rfl
private theorem kgShift2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgShift2Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x33bc#64)) := by
  rw [show kgShift2Atom = subAtom 1451 kgShift2Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x33bc) (len := 0x228) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x1ec) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgShift3Atom : CodeAtom := subAtom 1452 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x35e4 0x08)
private theorem kgShift3Atom_len : kgShift3Atom.bytes.length = 0x08 := by decide +kernel
private theorem kgShift3Atom_norel : kgShift3Atom.relocs = [] := rfl
private theorem kgShift3Atom_align : Nat.max kgShift3Atom.align 4 % 4 = 0 := rfl
private theorem kgShift3Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgShift3Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x35e4#64)) := by
  rw [show kgShift3Atom = subAtom 1452 kgShift3Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x35e4) (len := 0x08) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x414) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgRow0PreAtom : CodeAtom := subAtom 1453 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x35ec 0x2c)
private theorem kgRow0PreAtom_len : kgRow0PreAtom.bytes.length = 0x2c := by decide +kernel
private theorem kgRow0PreAtom_norel : kgRow0PreAtom.relocs = [] := rfl
private theorem kgRow0PreAtom_align : Nat.max kgRow0PreAtom.align 4 % 4 = 0 := rfl
private theorem kgRow0PreAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRow0PreAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x35ec#64)) := by
  rw [show kgRow0PreAtom = subAtom 1453 kgRow0PreAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x35ec) (len := 0x2c) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x41c) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgMidAtom : CodeAtom := subAtom 1454 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x361c 0x14)
private theorem kgMidAtom_len : kgMidAtom.bytes.length = 0x14 := by decide +kernel
private theorem kgMidAtom_norel : kgMidAtom.relocs = [] := rfl
private theorem kgMidAtom_align : Nat.max kgMidAtom.align 4 % 4 = 0 := rfl

private theorem kgRow0MidAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgMidAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x361c#64)) := by
  rw [show kgMidAtom = subAtom 1454 kgMidAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x361c) (len := 0x14) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x44c) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private theorem kgRow1MidAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgMidAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x3678#64)) := by
  rw [show kgMidAtom = subAtom 1454 kgMidAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x3678) (len := 0x14) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x4a8) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private theorem kgRow2MidAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgMidAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x36dc#64)) := by
  rw [show kgMidAtom = subAtom 1454 kgMidAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x36dc) (len := 0x14) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x50c) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private theorem kgRow3MidAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgMidAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x3730#64)) := by
  rw [show kgMidAtom = subAtom 1454 kgMidAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x3730) (len := 0x14) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x560) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgRow0FinAtom : CodeAtom := subAtom 1455 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x3634 0x14)
private theorem kgRow0FinAtom_len : kgRow0FinAtom.bytes.length = 0x14 := by decide +kernel
private theorem kgRow0FinAtom_norel : kgRow0FinAtom.relocs = [] := rfl
private theorem kgRow0FinAtom_align : Nat.max kgRow0FinAtom.align 4 % 4 = 0 := rfl
private theorem kgRow0FinAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRow0FinAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x3634#64)) := by
  rw [show kgRow0FinAtom = subAtom 1455 kgRow0FinAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x3634) (len := 0x14) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x464) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgRow1BrAtom : CodeAtom := subAtom 1456 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x364c 0x28)
private theorem kgRow1BrAtom_len : kgRow1BrAtom.bytes.length = 0x28 := by decide +kernel
private theorem kgRow1BrAtom_norel : kgRow1BrAtom.relocs = [] := rfl
private theorem kgRow1BrAtom_align : Nat.max kgRow1BrAtom.align 4 % 4 = 0 := rfl
private theorem kgRow1BrAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRow1BrAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x364c#64)) := by
  rw [show kgRow1BrAtom = subAtom 1456 kgRow1BrAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x364c) (len := 0x28) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x47c) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgRow1FinAtom : CodeAtom := subAtom 1457 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x3690 0x14)
private theorem kgRow1FinAtom_len : kgRow1FinAtom.bytes.length = 0x14 := by decide +kernel
private theorem kgRow1FinAtom_norel : kgRow1FinAtom.relocs = [] := rfl
private theorem kgRow1FinAtom_align : Nat.max kgRow1FinAtom.align 4 % 4 = 0 := rfl
private theorem kgRow1FinAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRow1FinAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x3690#64)) := by
  rw [show kgRow1FinAtom = subAtom 1457 kgRow1FinAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x3690) (len := 0x14) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x4c0) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgRow2BrAtom : CodeAtom := subAtom 1458 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x36a8 0x30)
private theorem kgRow2BrAtom_len : kgRow2BrAtom.bytes.length = 0x30 := by decide +kernel
private theorem kgRow2BrAtom_norel : kgRow2BrAtom.relocs = [] := rfl
private theorem kgRow2BrAtom_align : Nat.max kgRow2BrAtom.align 4 % 4 = 0 := rfl
private theorem kgRow2BrAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRow2BrAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x36a8#64)) := by
  rw [show kgRow2BrAtom = subAtom 1458 kgRow2BrAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x36a8) (len := 0x30) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x4d8) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgRow2FinAtom : CodeAtom := subAtom 1459 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x36f4 0x14)
private theorem kgRow2FinAtom_len : kgRow2FinAtom.bytes.length = 0x14 := by decide +kernel
private theorem kgRow2FinAtom_norel : kgRow2FinAtom.relocs = [] := rfl
private theorem kgRow2FinAtom_align : Nat.max kgRow2FinAtom.align 4 % 4 = 0 := rfl
private theorem kgRow2FinAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRow2FinAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x36f4#64)) := by
  rw [show kgRow2FinAtom = subAtom 1459 kgRow2FinAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x36f4) (len := 0x14) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x524) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgRow3BrAtom : CodeAtom := subAtom 1460 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x370c 0x20)
private theorem kgRow3BrAtom_len : kgRow3BrAtom.bytes.length = 0x20 := by decide +kernel
private theorem kgRow3BrAtom_norel : kgRow3BrAtom.relocs = [] := rfl
private theorem kgRow3BrAtom_align : Nat.max kgRow3BrAtom.align 4 % 4 = 0 := rfl
private theorem kgRow3BrAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRow3BrAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x370c#64)) := by
  rw [show kgRow3BrAtom = subAtom 1460 kgRow3BrAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x370c) (len := 0x20) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x53c) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgRow3FinAtom : CodeAtom := subAtom 1461 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x3748 0x18)
private theorem kgRow3FinAtom_len : kgRow3FinAtom.bytes.length = 0x18 := by decide +kernel
private theorem kgRow3FinAtom_norel : kgRow3FinAtom.relocs = [] := rfl
private theorem kgRow3FinAtom_align : Nat.max kgRow3FinAtom.align 4 % 4 = 0 := rfl
private theorem kgRow3FinAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRow3FinAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x3748#64)) := by
  rw [show kgRow3FinAtom = subAtom 1461 kgRow3FinAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x3748) (len := 0x18) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x578) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private def kgRow3JmpAtom : CodeAtom := subAtom 1462 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x3764 0x08)
private theorem kgRow3JmpAtom_len : kgRow3JmpAtom.bytes.length = 0x08 := by decide +kernel
private theorem kgRow3JmpAtom_norel : kgRow3JmpAtom.relocs = [] := rfl
private theorem kgRow3JmpAtom_align : Nat.max kgRow3JmpAtom.align 4 % 4 = 0 := rfl
private theorem kgRow3JmpAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRow3JmpAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x3764#64)) := by
  rw [show kgRow3JmpAtom = subAtom 1462 kgRow3JmpAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x3764) (len := 0x08) kgNeonAtom_len
    (kgSub_bytes_eq (off := 0x594) (by decide) (by decide +kernel))
    (by decide) (by decide) rfl (by decide) (by decide +kernel)

private theorem kg_rel_3618 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x3618 = some ⟨0x3618, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_3618 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x3618) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x448) (by decide) (by decide +kernel)
private theorem kg_rel_3630 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x3630 = some ⟨0x3630, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_3630 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x3630) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x460) (by decide) (by decide +kernel)
private theorem kg_rel_3648 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x3648 = some ⟨0x3648, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_3648 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x3648) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x478) (by decide) (by decide +kernel)
private theorem kg_rel_3674 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x3674 = some ⟨0x3674, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_3674 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x3674) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x4a4) (by decide) (by decide +kernel)
private theorem kg_rel_368c : relocSiteAt kyberKeyGenNeonAtom.relocs 0x368c = some ⟨0x368c, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_368c : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x368c) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x4bc) (by decide) (by decide +kernel)
private theorem kg_rel_36a4 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x36a4 = some ⟨0x36a4, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_36a4 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x36a4) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x4d4) (by decide) (by decide +kernel)
private theorem kg_rel_36d8 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x36d8 = some ⟨0x36d8, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_36d8 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x36d8) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x508) (by decide) (by decide +kernel)
private theorem kg_rel_36f0 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x36f0 = some ⟨0x36f0, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_36f0 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x36f0) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x520) (by decide) (by decide +kernel)
private theorem kg_rel_3708 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x3708 = some ⟨0x3708, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_3708 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x3708) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x538) (by decide) (by decide +kernel)
private theorem kg_rel_372c : relocSiteAt kyberKeyGenNeonAtom.relocs 0x372c = some ⟨0x372c, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_372c : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x372c) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x55c) (by decide) (by decide +kernel)
private theorem kg_rel_3744 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x3744 = some ⟨0x3744, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_3744 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x3744) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x574) (by decide) (by decide +kernel)
private theorem kg_rel_3760 : relocSiteAt kyberKeyGenNeonAtom.relocs 0x3760 = some ⟨0x3760, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
private theorem kg_w0_3760 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x3760) &&& 0xfc000000#32 = 0x94000000#32 := kgBlWord_of_tail (off := 0x590) (by decide) (by decide +kernel)

/-! ## 2. NEON Slot-Shift Phase (`+0x31d0 → +0x35ec`) -/

private theorem slots4_0950_eq (sp : BitVec 64) (h0 h1 h2 h3 : List (BitVec 16)) :
    slots4 (sp + 0x0950#64) h0 h1 h2 h3 =
      (ptsTo (sp + 0x0950#64) .full (packHalfwordsLE h0) ∗
       ptsTo (sp + 0x0b70#64) .full (packHalfwordsLE h1) ∗
       ptsTo (sp + 0x0d90#64) .full (packHalfwordsLE h2) ∗
       ptsTo (sp + 0x0fb0#64) .full (packHalfwordsLE h3)) := by
  unfold slots4
  rw [show (sp + 0x0950#64) + 544#64 = sp + 0x0b70#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x0950#64) + 1088#64 = sp + 0x0d90#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x0950#64) + 1632#64 = sp + 0x0fb0#64 by rw [BitVec.add_assoc]; rfl]

private theorem split_hdr128_0_4 (sp : BitVec 64) :
    ptsTo (sp + 0x0950#64) .full (leBytes128 0x00000000000000040000000000000000#128) =
      (ptsTo (sp + 0x0950#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x0958#64) .full (leBytes64 4#64)) := by
  rw [show leBytes128 0x00000000000000040000000000000000#128 = leBytes64 0#64 ++ leBytes64 4#64 by decide,
      Carbon.ptsTo_append (by rw [Carbon.length_leBytes64, Carbon.length_leBytes64]; decide),
      Carbon.length_leBytes64, Carbon.atomAddr_add_off_add sp 0x0950 8]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem kg_shift_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {rho : List (BitVec 8)} {c : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hh0 : h0.length = 272) (hh1 : h1.length = 272) (hh2 : h2.length = 272) (hh3 : h3.length = 272)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hps : KgPostSqzRegs pl sp c rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (c + 1) → rb'.x19 = sp + 0x0950#64 →
      rb'.x20 = pl.atomAddr keccakRcAtom.id → rb'.x21 = BitVec.ofNat 64 c → rb'.x22 = 4#64 →
      rb'.x23 = 544#64 → rb'.x24 = sp + 0x61d0#64 → rb'.x27 = sp + 0x5cd8#64 →
      rb'.x28 = 0#64 → rb'.x29 = sp + 0x63a0#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x35ec#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (kgRowConsts sp rho ∗
           ptsTo (sp + 0x0960#64) .full ((packHalfwordsLE h0).take 512) ∗
           ptsTo (sp + 0x0b60#64) .full ((packHalfwordsLE h1).take 512) ∗
           ptsTo (sp + 0x0d60#64) .full ((packHalfwordsLE h2).take 512) ∗
           ptsTo (sp + 0x0f60#64) .full ((packHalfwordsLE h3).take 512) ∗
           ptsToUninit (sp + 0x0950#64) 16 ∗ ptsToUninit (sp + 0x1160#64) 8 ∗
           ptsToUninit (sp + 0x1168#64) 104 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (kgRowConsts sp rho ∗ slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗ R))) post := by
  have hb0 : (packHalfwordsLE h0).length = 544 := by rw [packHalfwordsLE_length, hh0]
  have hb1 : (packHalfwordsLE h1).length = 544 := by rw [packHalfwordsLE_length, hh1]
  have hb2 : (packHalfwordsLE h2).length = 544 := by rw [packHalfwordsLE_length, hh2]
  have hb3 : (packHalfwordsLE h3).length = 544 := by rw [packHalfwordsLE_length, hh3]
  rcases hps with ⟨⟨hsp, hx29, hx19, hx20, hx21, _, hx23, hx24, _, _, hx27, _⟩, hx1⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx23 hx24 hx27 hx29; cases hsp.symm
  dsimp only [kgPostRefillOff]
  rw [slots4_0950_eq sp h0 h1 h2 h3,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0950) hb0,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0b70) hb1,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0d90) hb2,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0fb0) hb3]
  dsimp only [slot34WordsAt, slotWordsFrom, Nat.reduceAdd]
  unfold kgRowConsts; flat_sp
  refine enter_seg_block 0x31d0 (ctx_kyberKeyGenNeon pl) (kgShift1Atom_sub pl) ?_
  sym_sample_seg kgShift1Atom kgShift1Atom_len kgShift1Atom_norel kgShift1Atom_align hsp16 to 0x1ec
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  exit_seg 0x31d0 0x1ec; flat_sp; pull_sp sp [0x0950]; rw [split_hdr128_0_4 sp]; flat_sp
  rw [hrbS1]
  refine enter_seg_block 0x33bc (ctx_kyberKeyGenNeon pl) (kgShift2Atom_sub pl) ?_
  sym_sample_seg kgShift2Atom kgShift2Atom_len kgShift2Atom_norel kgShift2Atom_align hsp16 to 0x228
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  exit_seg 0x33bc 0x228; flat_sp; prep_sp16 sp [] [0x1160]
  rw [show ptsToUninit (sp + 0x1160#64) 16 =
      (ptsToUninit (sp + 0x1160#64) 8 ∗ ptsToUninit (sp + 0x1168#64) 8) by
    rw [show (16 : Nat) = 8 + 8 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x1160 8]]
  flat_sp; rw [hrbS2]
  refine enter_seg_block 0x35e4 (ctx_kyberKeyGenNeon pl) (kgShift3Atom_sub pl) ?_
  sym_sample_seg kgShift3Atom kgShift3Atom_len kgShift3Atom_norel kgShift3Atom_align hsp16 to 0x04
  sym_branch hbr
  refine bind_regs_code fun rb' hrb' => ?_
  exit_seg 0x35e4 0x08; flat_sp
  pull_sp16_group sp 0x0960 32
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0960 (packHalfwordsLE h0) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0b60 32
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0b60 (packHalfwordsLE h1) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0d60 32
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0d60 (packHalfwordsLE h2) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0f60 32
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0f60 (packHalfwordsLE h3) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  uninit_sp8 sp [0x0950, 0x0958, 0x1160]
  pull_sp_group sp [0x0950, 0x0958]
  rw [show (ptsToUninit (sp + 0x0950#64) 8 ∗ ptsToUninit (sp + 0x0958#64) 8) =
      ptsToUninit (sp + 0x0950#64) 16 by
    rw [show (16 : Nat) = 8 + 8 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x0950 8]]
  prep_sp16_flat sp [] [0x1170, 0x1180, 0x1190, 0x11a0, 0x11b0, 0x11c0]
  pull_sp_group sp [0x1168, 0x1170, 0x1180, 0x1190, 0x11a0, 0x11b0, 0x11c0]
  rw [show (ptsToUninit (sp + 0x1168#64) 8 ∗
      (ptsToUninit (sp + 0x1170#64) 16 ∗ (ptsToUninit (sp + 0x1180#64) 16 ∗
        (ptsToUninit (sp + 0x1190#64) 16 ∗ (ptsToUninit (sp + 0x11a0#64) 16 ∗
          (ptsToUninit (sp + 0x11b0#64) 16 ∗ ptsToUninit (sp + 0x11c0#64) 16)))))) =
      ptsToUninit (sp + 0x1168#64) 104 by
    symm
    rw [show (104 : Nat) = 8 + (16 + (16 + (16 + (16 + (16 + 16))))) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1168 8,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1170 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1180 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1190 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x11a0 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x11b0 16]]
  pull_sp_group sp [0x040, 0x050, 0x060, 0x070, 0x080, 0x088, 0x090, 0x098, 0x0a0, 0x0c0, 0x0d0, 0x0e0, 0x0f0, 0x100]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (kgRowConsts sp rho ∗ _))) post
  refine Carbon.Reaches.mono_pre ?_
    (hcont rb' (by rw [hrb']) (by rw [hrb']; exact hx1) (by rw [hrb']; exact hx19)
      (by rw [hrb']; exact hx20) (by rw [hrb']; exact hx21) (by rw [hrb'])
      (by rw [hrb']; exact hx23) (by rw [hrb']; exact hx24) (by rw [hrb']; exact hx27)
      (by rw [hrb']) (by rw [hrb']; exact hx29))
  sep_perm

/-! ## 3. Shared `3 × memcpy` Row Bounce Combinator & 4-Row Column Dispatch (`+0x35ec → +0x023c`) -/

private theorem merge_8_512 {sp : BitVec 64} (off off8 : Nat) (hoff8 : off + 8 = off8)
    {hdr p : List (BitVec 8)} (hhdr : hdr.length = 8) (hp : p.length = 512) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full hdr ∗ ptsTo (sp + BitVec.ofNat 64 off8) .full p) =
      ptsTo (sp + BitVec.ofNat 64 off) .full (hdr ++ p) := by
  subst hoff8
  rw [Carbon.ptsTo_append (by rw [hhdr, hp]; decide), hhdr, Carbon.atomAddr_add_off_add sp off 8]

private def KgColKeepRegs (pl : LinkPlacement) (sp colPtr : BitVec 64) (c rNext : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x19 = sp + 0x0950#64 ∧ rb.x20 = pl.atomAddr keccakRcAtom.id ∧
  rb.x21 = colPtr ∧ rb.x22 = 4#64 ∧ rb.x23 = 544#64 ∧
  rb.x24 = sp + 0x61d0#64 ∧ rb.x25 = BitVec.ofNat 64 (c + 1) ∧
  rb.x26 = BitVec.ofNat 64 rNext ∧ rb.x27 = sp + 0x5cd8#64 ∧
  rb.x28 = 0#64 ∧ rb.x29 = sp + 0x63a0#64

private theorem colKeep_of_cs {pl : LinkPlacement} {sp colPtr : BitVec 64} {c rNext : Nat}
    {rb rb' : MachineRegs} (h : KgColKeepRegs pl sp colPtr c rNext rb)
    (hcs : CalleeSavedPreserved rb rb') : KgColKeepRegs pl sp colPtr c rNext rb' := by
  rcases h with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x19_eq.trans h19, hcs.x20_eq.trans h20,
    hcs.x21_eq.trans h21, hcs.x22_eq.trans h22, hcs.x23_eq.trans h23,
    hcs.x24_eq.trans h24, hcs.x25_eq.trans h25, hcs.x26_eq.trans h26,
    hcs.x27_eq.trans h27, hcs.x28_eq.trans h28, hcs.x29_eq.trans h29⟩

private theorem colPtr_eq {sp : BitVec 64} {c : Nat} (hc : c < 4) :
    (sp + 0x29d0#64) + (BitVec.ofNat 64 c <<< 9) = sp + BitVec.ofNat 64 (0x29d0 + 0x0200 * c) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    (rw [BitVec.add_assoc]; rfl)

private theorem step_kg_row_bounce {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c rNext : Nat} {hdr8 pBs : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp : pBs.length = 512)
    (off1 off2 off3 srcOff dstOff : Nat) (hsrcOff : srcOff + 512 ≤ 0x6400) (hdstOff : dstOff + 512 ≤ 0x1a00)
    (hven1 : pl.veneerAt kyberKeyGenNeonAtom.id off1 = none)
    (hrel1 : relocSiteAt kyberKeyGenNeonAtom.relocs off1 = some ⟨off1, .call26, .sym "memcpy" false, 0⟩)
    (hw1 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes off1) &&& 0xfc000000#32 = 0x94000000#32)
    (hven2 : pl.veneerAt kyberKeyGenNeonAtom.id off2 = none)
    (hrel2 : relocSiteAt kyberKeyGenNeonAtom.relocs off2 = some ⟨off2, .call26, .sym "memcpy" false, 0⟩)
    (hw2 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes off2) &&& 0xfc000000#32 = 0x94000000#32)
    (hven3 : pl.veneerAt kyberKeyGenNeonAtom.id off3 = none)
    (hrel3 : relocSiteAt kyberKeyGenNeonAtom.relocs off3 = some ⟨off3, .call26, .sym "memcpy" false, 0⟩)
    (hw3 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes off3) &&& 0xfc000000#32 = 0x94000000#32)
    (hmid_step : ∀ (rb1 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp),
      KgColKeepRegs pl sp colPtr c rNext rb1 →
      (∀ rb2 : MachineRegs, KgColKeepRegs pl sp colPtr c rNext rb2 →
        rb2.x0 = sp + 0x5bd0#64 → rb2.x1 = sp + 0x5250#64 → rb2.x2.toNat = 520 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off2)
          (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb2 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off1 + 4))
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb1 ∗ rT)) pst)
    (hfin_step : ∀ (rb3 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp),
      KgColKeepRegs pl sp colPtr c rNext rb3 →
      (∀ rb4 : MachineRegs, KgColKeepRegs pl sp colPtr c rNext rb4 →
        rb4.x0 = colPtr + BitVec.ofNat 64 dstOff → rb4.x1 = sp + 0x5bd8#64 → rb4.x2.toNat = 512 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off3)
          (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb4 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off2 + 4))
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb3 ∗ rT)) pst)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hkeep : KgColKeepRegs pl sp colPtr c rNext rb)
    (hx0 : rb.x0 = sp + 0x5258#64) (hx1 : rb.x1 = sp + BitVec.ofNat 64 srcOff) (hx2 : rb.x2.toNat = 512)
    (hcont : ∀ rb' : MachineRegs, KgColKeepRegs pl sp colPtr c rNext rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off3 + 4))
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + BitVec.ofNat 64 dstOff) .full pBs ∗
           ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off1)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x5258#64) 512 ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + BitVec.ofNat 64 dstOff) 512 ∗ R))) post := by
  have h520 : (hdr8 ++ pBs).length = 520 := by rw [List.length_append, hhdr, hp]
  have hd_bnd : (colPtr + BitVec.ofNat 64 dstOff).toNat + 512 ≤ 2 ^ 64 := by
    by_cases h0 : dstOff = 0
    · subst h0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine step_sample_memcpy_uninit (ctx_kyberKeyGenNeon pl) (ctx_memcpy pl) hpl.sym_memcpy hven1 hrel1 hw1
    kgNeonAtom_align (by rw [hkeep.1]; exact hsp16) hx0 hx1 hx2 hp
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd hsrcOff) fun rb1 hcs1 _ => ?_
  refine hmid_step rb1 _ post (colKeep_of_cs hkeep hcs1) fun rb2 hk2 hx0_2 hx1_2 hx2_2 => ?_
  flat_sp; pull_sp_group sp [0x5250, 0x5258]; rw [merge_8_512 0x5250 0x5258 rfl hhdr hp]; pull_sp sp [0x5bd0, 0x5250]
  refine step_sample_memcpy_uninit (ctx_kyberKeyGenNeon pl) (ctx_memcpy pl) hpl.sym_memcpy hven2 hrel2 hw2
    kgNeonAtom_align (by rw [hk2.1]; exact hsp16) hx0_2 hx1_2 hx2_2 h520
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide)) fun rb3 hcs3 _ => ?_
  refine hfin_step rb3 _ post (colKeep_of_cs hk2 hcs3) fun rb4 hk4 hx0_4 hx1_4 hx2_4 => ?_
  rw [← merge_8_512 0x5bd0 0x5bd8 rfl hhdr hp]; flat_sp
  pull_sp sp [0x5250]; rw [← merge_8_512 0x5250 0x5258 rfl hhdr hp]; flat_sp
  pull_sp sp [0x5258]; refine bupd_uninit_at_tail hp rfl ?_
  have hperm3 :
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb4 ∗
        (ptsToUninit (sp + 0x5258#64) 512 ∗
         (ptsTo (sp + 0x5250#64) .full hdr8 ∗
          (ptsTo (sp + 0x5bd0#64) .full hdr8 ∗
           (ptsTo (sp + 0x5bd8#64) .full pBs ∗
            (ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
             (ptsToUninit (colPtr + BitVec.ofNat 64 dstOff) 512 ∗ R)))))))) ⊢
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb4 ∗
        (ptsToUninit (colPtr + BitVec.ofNat 64 dstOff) 512 ∗
         (ptsTo (sp + 0x5bd8#64) .full pBs ∗
          (ptsTo (sp + 0x5bd0#64) .full hdr8 ∗
           ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗
           ptsToUninit (sp + 0x5258#64) 512 ∗ R))))) := by sep_perm
  refine Carbon.Reaches.mono_pre hperm3 ?_
  refine step_sample_memcpy_uninit (ctx_kyberKeyGenNeon pl) (ctx_memcpy pl) hpl.sym_memcpy hven3 hrel3 hw3
    kgNeonAtom_align (by rw [hk4.1]; exact hsp16) hx0_4 hx1_4 hx2_4
    hp hd_bnd (sp_off_no_wrap hspBnd (by decide)) fun rb5 hcs5 _ => ?_
  have hk5 := colKeep_of_cs hk4 hcs5
  flat_sp; pull_sp_group sp [0x5bd0, 0x5bd8]; rw [merge_8_512 0x5bd0 0x5bd8 rfl hhdr hp]
  refine bupd_uninit_at_tail h520 rfl ?_
  refine Carbon.Reaches.mono_pre ?_ (hcont rb5 hk5)
  sep_perm

private theorem step_kg_mid5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp colPtr : BitVec 64} {c rNext startOff : Nat}
    (_hsp16 : sp.toNat % 16 = 0)
    (hsub : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgMidAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 startOff)))
    (rb1 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp)
    (hk1 : KgColKeepRegs pl sp colPtr c rNext rb1)
    (hc : ∀ rb2 : MachineRegs, KgColKeepRegs pl sp colPtr c rNext rb2 →
      rb2.x0 = sp + 0x5bd0#64 → rb2.x1 = sp + 0x5250#64 → rb2.x2.toNat = 520 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (startOff + 0x14))
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb2 ∗ rT)) pst) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 startOff)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb1 ∗ rT)) pst := by
  rcases hk1 with ⟨hs1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv1⟩
  rcases sv1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at *; cases hs1.symm
  refine enter_seg_block startOff (ctx_kyberKeyGenNeon pl) hsub ?_
  sym_sample_seg kgMidAtom kgMidAtom_len kgMidAtom_norel kgMidAtom_align _hsp16 to 0x14
  refine bind_regs_code fun rb2 hrb2 => ?_
  refine exit_seg_block startOff 0x14 ?_
  exact hc rb2 (by rw [hrb2]; exact ⟨rfl, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩)
    (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; rfl)

local macro "prove_kg_fin" startStx:num lenStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hsp16Id:ident : term =>
  `(fun rb3 _ _ hk3 hc => by
    rcases hk3 with ⟨hs3, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv3⟩
    rcases sv3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at *; cases hs3.symm; cases h21.symm
    refine enter_seg_block $startStx (ctx_kyberKeyGenNeon $plId) ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to $lenStx
    refine bind_regs_code fun rb4 hrb4 => ?_
    refine exit_seg_block $startStx $lenStx ?_
    exact hc rb4 (by rw [hrb4]; exact ⟨rfl, h19, h20, rfl, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb4]; try (dsimp only; first | rfl | rw [BitVec.add_zero])) (by rw [hrb4]) (by rw [hrb4]; rfl))

set_option maxHeartbeats 400000 in
private theorem kg_row0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c : Nat} (hc : c < 4) (hcolPtr : colPtr = sp + BitVec.ofNat 64 (0x29d0 + 0x0200 * c))
    {hdr8 p0 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp0 : p0.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hx1 : rb.x1 = BitVec.ofNat 64 (c + 1))
    (hx19 : rb.x19 = sp + 0x0950#64) (hx20 : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hx21 : rb.x21 = BitVec.ofNat 64 c) (hx22 : rb.x22 = 4#64)
    (hx23 : rb.x23 = 544#64) (hx24 : rb.x24 = sp + 0x61d0#64)
    (hx27 : rb.x27 = sp + 0x5cd8#64) (hx28 : rb.x28 = 0#64) (hx29 : rb.x29 = sp + 0x63a0#64)
    (hcont : ∀ rb' : MachineRegs, KgColKeepRegs pl sp colPtr c 1 rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x364c#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + 0#64) .full p0 ∗ ptsTo (sp + 0x0960#64) .full p0 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x35ec#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x5258#64) 512 ∗ ptsTo (sp + 0x0960#64) .full p0 ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + 0#64) 512 ∗ R))) post := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx27 hx28 hx29
  cases hsp.symm; subst hx1 hx19 hx21 hx22 hx28
  refine enter_seg_block 0x35ec (ctx_kyberKeyGenNeon pl) (kgRow0PreAtom_sub pl) ?_
  sym_sample_seg kgRow0PreAtom kgRow0PreAtom_len kgRow0PreAtom_norel kgRow0PreAtom_align hsp16 to 0x2c
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x35ec 0x2c
  have hk0 : KgColKeepRegs pl sp colPtr c 1 rb0 := by
    rw [hrb0]
    exact ⟨rfl, rfl, hx20, by dsimp only; rw [hcolPtr]; exact colPtr_eq hc, rfl, hx23, hx24, rfl, rfl, hx27, rfl, hx29⟩
  exact step_kg_row_bounce (onExit := onExit) (post := post) hpl hsp16 hspBnd hcolBnd hhdr hp0
    0x3618 0x3630 0x3648 0x0960 0 (by decide) (by decide)
    (hpl.veneerAt_none (off := 0x3618)) kg_rel_3618 kg_w0_3618
    (hpl.veneerAt_none (off := 0x3630)) kg_rel_3630 kg_w0_3630
    (hpl.veneerAt_none (off := 0x3648)) kg_rel_3648 kg_w0_3648
    (step_kg_mid5 hsp16 (kgRow0MidAtom_sub pl))
    (prove_kg_fin 0x3634 0x14 kgRow0FinAtom kgRow0FinAtom_len kgRow0FinAtom_norel kgRow0FinAtom_align kgRow0FinAtom_sub pl hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont

set_option maxHeartbeats 400000 in
private theorem kg_row1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c : Nat} {hdr8 p1 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp1 : p1.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : KgColKeepRegs pl sp colPtr c 1 rb)
    (hcont : ∀ rb' : MachineRegs, KgColKeepRegs pl sp colPtr c 2 rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x36a8#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + 0x0800#64) .full p1 ∗ ptsTo (sp + 0x0b60#64) .full p1 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x364c#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x5258#64) 512 ∗ ptsTo (sp + 0x0b60#64) .full p1 ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + 0x0800#64) 512 ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h21.symm; subst h19 h22 h25 h26 h28
  refine enter_seg_block 0x364c (ctx_kyberKeyGenNeon pl) (kgRow1BrAtom_sub pl) ?_
  sym_sample_seg kgRow1BrAtom kgRow1BrAtom_len kgRow1BrAtom_norel kgRow1BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg kgRow1BrAtom kgRow1BrAtom_len kgRow1BrAtom_norel kgRow1BrAtom_align hsp16 to 0x28
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x364c 0x28
  have hk0 : KgColKeepRegs pl sp colPtr c 2 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, h20, rfl, rfl, h23, h24, rfl, rfl, h27, rfl, h29⟩
  exact step_kg_row_bounce (onExit := onExit) (post := post) hpl hsp16 hspBnd hcolBnd hhdr hp1
    0x3674 0x368c 0x36a4 0x0b60 0x0800 (by decide) (by decide)
    (hpl.veneerAt_none (off := 0x3674)) kg_rel_3674 kg_w0_3674
    (hpl.veneerAt_none (off := 0x368c)) kg_rel_368c kg_w0_368c
    (hpl.veneerAt_none (off := 0x36a4)) kg_rel_36a4 kg_w0_36a4
    (step_kg_mid5 hsp16 (kgRow1MidAtom_sub pl))
    (prove_kg_fin 0x3690 0x14 kgRow1FinAtom kgRow1FinAtom_len kgRow1FinAtom_norel kgRow1FinAtom_align kgRow1FinAtom_sub pl hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont

set_option maxHeartbeats 400000 in
private theorem kg_row2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c : Nat} {hdr8 p2 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp2 : p2.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : KgColKeepRegs pl sp colPtr c 2 rb)
    (hcont : ∀ rb' : MachineRegs, KgColKeepRegs pl sp colPtr c 3 rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x370c#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + 0x1000#64) .full p2 ∗ ptsTo (sp + 0x0d60#64) .full p2 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ ptsToUninit (sp + 0x1160#64) 8 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x36a8#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x1160#64) 8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
         ptsTo (sp + 0x0d60#64) .full p2 ∗ ptsTo (sp + 0x5250#64) .full hdr8 ∗
         ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + 0x1000#64) 512 ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h21.symm; subst h19 h22 h25 h26 h28
  refine enter_seg_block 0x36a8 (ctx_kyberKeyGenNeon pl) (kgRow2BrAtom_sub pl) ?_
  sym_sample_seg kgRow2BrAtom kgRow2BrAtom_len kgRow2BrAtom_norel kgRow2BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg kgRow2BrAtom kgRow2BrAtom_len kgRow2BrAtom_norel kgRow2BrAtom_align hsp16 to 0x30
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x36a8 0x30; flat_sp; uninit_sp8 sp [0x1160]
  have hk0 : KgColKeepRegs pl sp colPtr c 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, h20, rfl, rfl, h23, h24, rfl, rfl, h27, rfl, h29⟩
  refine Carbon.Reaches.mono_pre ?_
    (step_kg_row_bounce (onExit := onExit) (post := post) hpl hsp16 hspBnd hcolBnd hhdr hp2
      0x36d8 0x36f0 0x3708 0x0d60 0x1000 (by decide) (by decide)
      (hpl.veneerAt_none (off := 0x36d8)) kg_rel_36d8 kg_w0_36d8
      (hpl.veneerAt_none (off := 0x36f0)) kg_rel_36f0 kg_w0_36f0
      (hpl.veneerAt_none (off := 0x3708)) kg_rel_3708 kg_w0_3708
      (step_kg_mid5 hsp16 (kgRow2MidAtom_sub pl))
      (prove_kg_fin 0x36f4 0x14 kgRow2FinAtom kgRow2FinAtom_len kgRow2FinAtom_norel kgRow2FinAtom_align kgRow2FinAtom_sub pl hsp16)
      hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont)
  sep_perm

set_option maxHeartbeats 400000 in
private theorem kg_row3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c : Nat} {hdr8 p3 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp3 : p3.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : KgColKeepRegs pl sp colPtr c 3 rb)
    (hcont : ∀ rb' : MachineRegs, KgColEndRegs pl sp (c + 1) rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColHdrOff)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + 0x1800#64) .full p3 ∗ ptsTo (sp + 0x0f60#64) .full p3 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x370c#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x5258#64) 512 ∗ ptsTo (sp + 0x0f60#64) .full p3 ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + 0x1800#64) 512 ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h21.symm; subst h19 h22 h25 h26 h28
  refine enter_seg_block 0x370c (ctx_kyberKeyGenNeon pl) (kgRow3BrAtom_sub pl) ?_
  sym_sample_seg kgRow3BrAtom kgRow3BrAtom_len kgRow3BrAtom_norel kgRow3BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg kgRow3BrAtom kgRow3BrAtom_len kgRow3BrAtom_norel kgRow3BrAtom_align hsp16 to 0x20
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x370c 0x20
  have hk0 : KgColKeepRegs pl sp colPtr c 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, h20, rfl, rfl, h23, h24, rfl, rfl, h27, rfl, h29⟩
  refine step_kg_row_bounce (onExit := onExit) (post := post) hpl hsp16 hspBnd hcolBnd hhdr hp3
    0x372c 0x3744 0x3760 0x0f60 0x1800 (by decide) (by decide)
    (hpl.veneerAt_none (off := 0x372c)) kg_rel_372c kg_w0_372c
    (hpl.veneerAt_none (off := 0x3744)) kg_rel_3744 kg_w0_3744
    (hpl.veneerAt_none (off := 0x3760)) kg_rel_3760 kg_w0_3760
    (step_kg_mid5 hsp16 (kgRow3MidAtom_sub pl))
    (prove_kg_fin 0x3748 0x18 kgRow3FinAtom kgRow3FinAtom_len kgRow3FinAtom_norel kgRow3FinAtom_align kgRow3FinAtom_sub pl hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) fun rb5 hk5 => ?_
  rcases hk5 with ⟨hs5, h19_5, h20_5, _, _, h23_5, h24_5, h25_5, _, h27_5, _, h29_5⟩
  rcases rb5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv5⟩
  rcases sv5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at *; cases hs5.symm; subst h25_5
  refine enter_seg_block 0x3764 (ctx_kyberKeyGenNeon pl) (kgRow3JmpAtom_sub pl) ?_
  sym_sample_seg kgRow3JmpAtom kgRow3JmpAtom_len kgRow3JmpAtom_norel kgRow3JmpAtom_align hsp16 to 0x04
  sym_step
  refine bind_regs_code fun rbJ hrbJ => ?_
  exit_seg_back 0x3764 0x3528
  exact hcont rbJ (by rw [hrbJ]; exact ⟨rfl, h29_5, rfl, h19_5, h20_5, h23_5, h24_5, h27_5⟩)

/-! ## 4. Transpose Indexing Bridge & Main Theorem (`kg_sample_row_ok`) -/

private theorem sampleMatrixWith_true_eq_false {rho : List (BitVec 8)} {r c : Nat}
    (hr : r < 4) (hc : c < 4) :
    ((sampleMatrixWith sampleNtt 4 rho true).getD r #[]).getD c zeroPoly =
      ((sampleMatrixWith sampleNtt 4 rho false).getD c #[]).getD r zeroPoly := by
  unfold sampleMatrixWith
  simp [Array.getD, hr, hc]

set_option maxHeartbeats 400000 in
/-- Discharges `KgSampleRowSpec` (`+0x31d0 → +0x023c`). -/
theorem kg_sample_row_ok : KgSampleRowSpec := by
  constructor
  intro onExit pl hpl sp rho hdr8 c extra h0 h1 h2 h3 rb R post
    hrho hhdr hsp16 hspBnd hps hinv hcont
  have hok0 := sampleMatrixPoly_of_clamped256 hrho c.isLt (j := 0) (by decide) hinv.1
  have hok1 := sampleMatrixPoly_of_clamped256 hrho c.isLt (j := 1) (by decide) hinv.2.1
  have hok2 := sampleMatrixPoly_of_clamped256 hrho c.isLt (j := 2) (by decide) hinv.2.2.1
  have hok3 := sampleMatrixPoly_of_clamped256 hrho c.isLt (j := 3) (by decide) hinv.2.2.2
  have hpre0 :
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgRowConsts sp rho ∗
       slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗ ptsTo (sp + 0x5250#64) .full hdr8 ∗
       ptsToUninit (sp + 0x5258#64) 0x0200 ∗ ptsToUninit (sp + 0x5bd0#64) 0x0208 ∗
       aColUninit sp c ∗ R) ⊢
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
       (kgRowConsts sp rho ∗ slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
        (ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 0x0200 ∗
         ptsToUninit (sp + 0x5bd0#64) 0x0208 ∗ aColUninit sp c ∗ R)))) := by
    sep_perm
  refine Carbon.Reaches.mono_pre hpre0 ?_
  refine kg_shift_ok hsp16 hinv.1.1.1 hinv.2.1.1.1 hinv.2.2.1.1.1 hinv.2.2.2.1.1 hps
    fun rbS hspS hx1S hx19S hx20S hx21S hx22S hx23S hx24S hx27S hx28S hx29S => ?_
  let colPtr := sp + BitVec.ofNat 64 (0x29d0 + 0x0200 * c.val)
  have hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64 := by
    have hc4 := c.isLt
    dsimp only [colPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hc0 : ptsToUninit colPtr 512 = ptsToUninit (colPtr + 0#64) 512 := by
    rw [BitVec.add_zero]
  unfold aColUninit
  dsimp only
  change Reaches onExit _
    (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbS ∗
      (kgRowConsts sp rho ∗
       ptsTo (sp + 0x0960#64) .full ((packHalfwordsLE h0).take 512) ∗
       ptsTo (sp + 0x0b60#64) .full ((packHalfwordsLE h1).take 512) ∗
       ptsTo (sp + 0x0d60#64) .full ((packHalfwordsLE h2).take 512) ∗
       ptsTo (sp + 0x0f60#64) .full ((packHalfwordsLE h3).take 512) ∗
       ptsToUninit (sp + 0x0950#64) 16 ∗ ptsToUninit (sp + 0x1160#64) 8 ∗
       ptsToUninit (sp + 0x1168#64) 104 ∗
       (ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
        ptsToUninit (sp + 0x5bd0#64) 520 ∗
        (ptsToUninit colPtr 512 ∗ ptsToUninit (colPtr + 0x0800#64) 512 ∗
         ptsToUninit (colPtr + 0x1000#64) 512 ∗ ptsToUninit (colPtr + 0x1800#64) 512) ∗ R)))) post
  rw [hc0]
  flat_sp
  pull_sp colPtr [0]; pull_sp sp [0x5258, 0x0960, 0x5250, 0x5bd0]
  refine kg_row0_ok hpl hsp16 hspBnd hcolBnd c.isLt rfl hhdr hok0.1
    hspS hx1S hx19S hx20S hx21S hx22S hx23S hx24S hx27S hx28S hx29S fun rbR0 hkR0 => ?_
  pull_sp colPtr [0x0800]; pull_sp sp [0x5258, 0x0b60, 0x5250, 0x5bd0]
  refine kg_row1_ok hpl hsp16 hspBnd hcolBnd hhdr hok1.1 hkR0 fun rbR1 hkR1 => ?_
  pull_sp colPtr [0x1000]; pull_sp sp [0x1160, 0x5258, 0x0d60, 0x5250, 0x5bd0]
  refine kg_row2_ok hpl hsp16 hspBnd hcolBnd hhdr hok2.1 hkR1 fun rbR2 hkR2 => ?_
  pull_sp colPtr [0x1800]; pull_sp sp [0x5258, 0x0f60, 0x5250, 0x5bd0]
  refine kg_row3_ok hpl hsp16 hspBnd hcolBnd hhdr hok3.1 hkR2 fun rbOut hendOut => ?_
  flat_sp
  pull_sp sp [0x0960]; refine bupd_uninit_at_tail hok0.1 rfl ?_
  pull_sp sp [0x0b60]; refine bupd_uninit_at_tail hok1.1 rfl ?_
  pull_sp sp [0x0d60]; refine bupd_uninit_at_tail hok2.1 rfl ?_
  pull_sp sp [0x0f60]; refine bupd_uninit_at_tail hok3.1 rfl ?_
  pull_sp sp [0x5250]; refine bupd_uninit_at_tail hhdr rfl ?_
  pull_sp_group sp [0x0950, 0x0960, 0x0b60, 0x0d60, 0x0f60, 0x1160, 0x1168]
  rw [show (ptsToUninit (sp + 0x0950#64) 16 ∗
      (ptsToUninit (sp + 0x0960#64) 512 ∗ (ptsToUninit (sp + 0x0b60#64) 512 ∗
        (ptsToUninit (sp + 0x0d60#64) 512 ∗ (ptsToUninit (sp + 0x0f60#64) 512 ∗
          (ptsToUninit (sp + 0x1160#64) 8 ∗ ptsToUninit (sp + 0x1168#64) 104)))))) =
      ptsToUninit (sp + 0x0950#64) 0x0880 by
    symm
    rw [show (0x0880 : Nat) = 16 + (512 + (512 + (512 + (512 + (8 + 104))))) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x0950 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x0960 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x0b60 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x0d60 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x0f60 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1160 8]]
  pull_sp_group sp [0x5250, 0x5258]
  rw [show (ptsToUninit (sp + 0x5250#64) 8 ∗ ptsToUninit (sp + 0x5258#64) 512) =
      ptsToUninit (sp + 0x5250#64) 0x0208 by
    symm
    rw [show (0x0208 : Nat) = 8 + 512 from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x5250 8]]
  let col16 : Fin 4 → Poly16 := fun r =>
    match r.val with
    | 0 => bytesToPoly16 ((packHalfwordsLE h0).take 512)
    | 1 => bytesToPoly16 ((packHalfwordsLE h1).take 512)
    | 2 => bytesToPoly16 ((packHalfwordsLE h2).take 512)
    | _ => bytesToPoly16 ((packHalfwordsLE h3).take 512)
  have hrep : Col4Represents col16 (sampleMatrixWith sampleNtt 4 rho true) c := by
    intro r
    rcases r with ⟨rv, hrv⟩
    rw [sampleMatrixWith_true_eq_false hrv c.isLt]
    rcases (by omega : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3) with rfl | rfl | rfl | rfl
    · exact ⟨hok0.2.2.1, hok0.2.2.2⟩
    · exact ⟨hok1.2.2.1, hok1.2.2.2⟩
    · exact ⟨hok2.2.2.1, hok2.2.2.2⟩
    · exact ⟨hok3.2.2.1, hok3.2.2.2⟩
  have hcolSep :
      aColSep sp c .full col16 =
        (ptsTo (colPtr + 0#64) .full ((packHalfwordsLE h0).take 512) ∗
         ptsTo (colPtr + 0x0800#64) .full ((packHalfwordsLE h1).take 512) ∗
         ptsTo (colPtr + 0x1000#64) .full ((packHalfwordsLE h2).take 512) ∗
         ptsTo (colPtr + 0x1800#64) .full ((packHalfwordsLE h3).take 512)) := by
    unfold aColSep
    rw [show col16 0 = bytesToPoly16 ((packHalfwordsLE h0).take 512) from rfl,
        show col16 1 = bytesToPoly16 ((packHalfwordsLE h1).take 512) from rfl,
        show col16 2 = bytesToPoly16 ((packHalfwordsLE h2).take 512) from rfl,
        show col16 3 = bytesToPoly16 ((packHalfwordsLE h3).take 512) from rfl,
        poly32Bytes_polyVec128_bytesToPoly16 hok0.1,
        poly32Bytes_polyVec128_bytesToPoly16 hok1.1,
        poly32Bytes_polyVec128_bytesToPoly16 hok2.1,
        poly32Bytes_polyVec128_bytesToPoly16 hok3.1,
        show ptsTo (colPtr + 0#64) .full ((packHalfwordsLE h0).take 512) =
          ptsTo colPtr .full ((packHalfwordsLE h0).take 512) by rw [BitVec.add_zero]]
  have hcont' := hcont rbOut col16 hendOut hrep
  rw [hcolSep] at hcont'
  refine Carbon.Reaches.mono_pre ?_ hcont'
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRow
