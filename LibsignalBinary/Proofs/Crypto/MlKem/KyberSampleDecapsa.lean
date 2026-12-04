/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Decaps `SampleNTT` Per-Row Shift & `4 × 3` `memcpy` Dispatch (`KyberSampleDecapsa`)

Proves `dec_row_copy_ok` (`kyberDecapsNeonAtom` `+0x70f0 -> +0x412c`), shifting the four `512`-byte
sampled polynomials in `sp + 0x10c0..0x1940`, executing the four `memcpy` bounce triples into
`sp + 0x38e0 + 0x800 * i + 0x200 * j` (`j = 0..3`), restoring scratch buffers to `ptsToUninit`,
and discharging `PolyBounded16 3328` and `PolyRepresents` via `sampleMatrixPoly_of_clamped256`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa

open Arm64 (word32OfBytesLE leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved Reaches
  regsOwn ptsTo ptsToUninit
)
open Carbon.ObjLink (CodeAtom LinkPlacement relocSiteAt CodeAtomLoaded)
open CryptoGames.MLKEM (bytesToPoly16 sampleNtt sampleMatrixWith zeroPoly)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE packHalfwordsLE_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap slotWordsFrom slot34WordsAt poly32WordsAt
  unfold_slot544_to_words34 fold_words32_to_take512
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail step_sample_memcpy_uninit step_sample_memcpy_overwrite
  RowClampedInv enter_seg_block exit_seg_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (sampleMatrixPoly_of_clamped256)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a (
  KyberSampleDecapsPlacement DecapsSampleCtx decRowConsts
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (DecPostSqueezeRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a (cnts4_6750_eq slots4_10c0_eq)

/-! ## 1. Output Polynomial Bundle & Sub-Atoms -/

/-- Functional and range guarantees for the `(i, j)` sampled matrix polynomial (`512` B). -/
@[expose] def DecSamplePolyOk (rho : List (BitVec 8)) (i j : Nat) (pBs : List (BitVec 8)) : Prop :=
  let matPoly := ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j zeroPoly
  pBs.length = 512 ∧
  bytesToPoly16 pBs = matPoly.map (BitVec.ofNat 16 ·) ∧
  PolyBounded16 3328 (bytesToPoly16 pBs) ∧
  PolyRepresents (bytesToPoly16 pBs) matPoly

@[expose] def decShift1Atom : CodeAtom := subAtom 1240 (kyber_slice_bytes% kyberDecapsNeonAtom 0x70f0 0x1ec)
theorem decShift1Atom_len : decShift1Atom.bytes.length = 0x1ec := by decide +kernel
theorem decShift1Atom_norel : decShift1Atom.relocs = [] := rfl
theorem decShift1Atom_align : Nat.max decShift1Atom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decShift1Atom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decShift1Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)) := by rw [show decShift1Atom = subAtom 1240 decShift1Atom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x70f0) (len := 0x1ec) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decShift2Atom : CodeAtom := subAtom 1241 (kyber_slice_bytes% kyberDecapsNeonAtom 0x72dc 0x228)
theorem decShift2Atom_len : decShift2Atom.bytes.length = 0x228 := by decide +kernel
theorem decShift2Atom_norel : decShift2Atom.relocs = [] := rfl
theorem decShift2Atom_align : Nat.max decShift2Atom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decShift2Atom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decShift2Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x72dc#64)) := by rw [show decShift2Atom = subAtom 1241 decShift2Atom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x72dc) (len := 0x228) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decShift3Atom : CodeAtom := subAtom 1255 (kyber_slice_bytes% kyberDecapsNeonAtom 0x7504 0x08)
theorem decShift3Atom_len : decShift3Atom.bytes.length = 0x08 := by decide +kernel
theorem decShift3Atom_norel : decShift3Atom.relocs = [] := rfl
theorem decShift3Atom_align : Nat.max decShift3Atom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decShift3Atom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decShift3Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7504#64)) := by rw [show decShift3Atom = subAtom 1255 decShift3Atom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x7504) (len := 0x08) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol0PreAtom : CodeAtom := subAtom 1242 (kyber_slice_bytes% kyberDecapsNeonAtom 0x750c 0x2c)
theorem decCol0PreAtom_len : decCol0PreAtom.bytes.length = 0x2c := by decide +kernel
theorem decCol0PreAtom_norel : decCol0PreAtom.relocs = [] := rfl
theorem decCol0PreAtom_align : Nat.max decCol0PreAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol0PreAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol0PreAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x750c#64)) := by rw [show decCol0PreAtom = subAtom 1242 decCol0PreAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x750c) (len := 0x2c) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol0MidAtom : CodeAtom := subAtom 1243 (kyber_slice_bytes% kyberDecapsNeonAtom 0x753c 0x14)
theorem decCol0MidAtom_len : decCol0MidAtom.bytes.length = 0x14 := by decide +kernel
theorem decCol0MidAtom_norel : decCol0MidAtom.relocs = [] := rfl
theorem decCol0MidAtom_align : Nat.max decCol0MidAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol0MidAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol0MidAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x753c#64)) := by rw [show decCol0MidAtom = subAtom 1243 decCol0MidAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x753c) (len := 0x14) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol0FinAtom : CodeAtom := subAtom 1244 (kyber_slice_bytes% kyberDecapsNeonAtom 0x7554 0x14)
theorem decCol0FinAtom_len : decCol0FinAtom.bytes.length = 0x14 := by decide +kernel
theorem decCol0FinAtom_norel : decCol0FinAtom.relocs = [] := rfl
theorem decCol0FinAtom_align : Nat.max decCol0FinAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol0FinAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol0FinAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7554#64)) := by rw [show decCol0FinAtom = subAtom 1244 decCol0FinAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x7554) (len := 0x14) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol1BrAtom : CodeAtom := subAtom 1245 (kyber_slice_bytes% kyberDecapsNeonAtom 0x756c 0x28)
theorem decCol1BrAtom_len : decCol1BrAtom.bytes.length = 0x28 := by decide +kernel
theorem decCol1BrAtom_norel : decCol1BrAtom.relocs = [] := rfl
theorem decCol1BrAtom_align : Nat.max decCol1BrAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol1BrAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol1BrAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x756c#64)) := by rw [show decCol1BrAtom = subAtom 1245 decCol1BrAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x756c) (len := 0x28) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol1MidAtom : CodeAtom := subAtom 1246 (kyber_slice_bytes% kyberDecapsNeonAtom 0x7598 0x14)
theorem decCol1MidAtom_len : decCol1MidAtom.bytes.length = 0x14 := by decide +kernel
theorem decCol1MidAtom_norel : decCol1MidAtom.relocs = [] := rfl
theorem decCol1MidAtom_align : Nat.max decCol1MidAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol1MidAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol1MidAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7598#64)) := by rw [show decCol1MidAtom = subAtom 1246 decCol1MidAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x7598) (len := 0x14) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol1FinAtom : CodeAtom := subAtom 1247 (kyber_slice_bytes% kyberDecapsNeonAtom 0x75b0 0x14)
theorem decCol1FinAtom_len : decCol1FinAtom.bytes.length = 0x14 := by decide +kernel
theorem decCol1FinAtom_norel : decCol1FinAtom.relocs = [] := rfl
theorem decCol1FinAtom_align : Nat.max decCol1FinAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol1FinAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol1FinAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x75b0#64)) := by rw [show decCol1FinAtom = subAtom 1247 decCol1FinAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x75b0) (len := 0x14) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol2BrAtom : CodeAtom := subAtom 1248 (kyber_slice_bytes% kyberDecapsNeonAtom 0x75c8 0x30)
theorem decCol2BrAtom_len : decCol2BrAtom.bytes.length = 0x30 := by decide +kernel
theorem decCol2BrAtom_norel : decCol2BrAtom.relocs = [] := rfl
theorem decCol2BrAtom_align : Nat.max decCol2BrAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol2BrAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol2BrAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x75c8#64)) := by rw [show decCol2BrAtom = subAtom 1248 decCol2BrAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x75c8) (len := 0x30) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol2MidAtom : CodeAtom := subAtom 1249 (kyber_slice_bytes% kyberDecapsNeonAtom 0x75fc 0x14)
theorem decCol2MidAtom_len : decCol2MidAtom.bytes.length = 0x14 := by decide +kernel
theorem decCol2MidAtom_norel : decCol2MidAtom.relocs = [] := rfl
theorem decCol2MidAtom_align : Nat.max decCol2MidAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol2MidAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol2MidAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x75fc#64)) := by rw [show decCol2MidAtom = subAtom 1249 decCol2MidAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x75fc) (len := 0x14) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol2FinAtom : CodeAtom := subAtom 1250 (kyber_slice_bytes% kyberDecapsNeonAtom 0x7614 0x14)
theorem decCol2FinAtom_len : decCol2FinAtom.bytes.length = 0x14 := by decide +kernel
theorem decCol2FinAtom_norel : decCol2FinAtom.relocs = [] := rfl
theorem decCol2FinAtom_align : Nat.max decCol2FinAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol2FinAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol2FinAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7614#64)) := by rw [show decCol2FinAtom = subAtom 1250 decCol2FinAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x7614) (len := 0x14) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol3BrAtom : CodeAtom := subAtom 1251 (kyber_slice_bytes% kyberDecapsNeonAtom 0x762c 0x20)
theorem decCol3BrAtom_len : decCol3BrAtom.bytes.length = 0x20 := by decide +kernel
theorem decCol3BrAtom_norel : decCol3BrAtom.relocs = [] := rfl
theorem decCol3BrAtom_align : Nat.max decCol3BrAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol3BrAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol3BrAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x762c#64)) := by rw [show decCol3BrAtom = subAtom 1251 decCol3BrAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x762c) (len := 0x20) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol3MidAtom : CodeAtom := subAtom 1252 (kyber_slice_bytes% kyberDecapsNeonAtom 0x7650 0x14)
theorem decCol3MidAtom_len : decCol3MidAtom.bytes.length = 0x14 := by decide +kernel
theorem decCol3MidAtom_norel : decCol3MidAtom.relocs = [] := rfl
theorem decCol3MidAtom_align : Nat.max decCol3MidAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol3MidAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol3MidAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7650#64)) := by rw [show decCol3MidAtom = subAtom 1252 decCol3MidAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x7650) (len := 0x14) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol3FinAtom : CodeAtom := subAtom 1253 (kyber_slice_bytes% kyberDecapsNeonAtom 0x7668 0x14)
theorem decCol3FinAtom_len : decCol3FinAtom.bytes.length = 0x14 := by decide +kernel
theorem decCol3FinAtom_norel : decCol3FinAtom.relocs = [] := rfl
theorem decCol3FinAtom_align : Nat.max decCol3FinAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol3FinAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol3FinAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7668#64)) := by rw [show decCol3FinAtom = subAtom 1253 decCol3FinAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x7668) (len := 0x14) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def decCol3JmpAtom : CodeAtom := subAtom 1254 (kyber_slice_bytes% kyberDecapsNeonAtom 0x7680 0x08)
theorem decCol3JmpAtom_len : decCol3JmpAtom.bytes.length = 0x08 := by decide +kernel
theorem decCol3JmpAtom_norel : decCol3JmpAtom.relocs = [] := rfl
theorem decCol3JmpAtom_align : Nat.max decCol3JmpAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decCol3JmpAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decCol3JmpAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7680#64)) := by rw [show decCol3JmpAtom = subAtom 1254 decCol3JmpAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x7680) (len := 0x08) kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

theorem kyberDecapsNeonAtom_align : Nat.max kyberDecapsNeonAtom.align 4 % 4 = 0 := rfl
theorem dec_rel_7538 : relocSiteAt kyberDecapsNeonAtom.relocs 0x7538 = some ⟨0x7538, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_7538 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x7538) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_7550 : relocSiteAt kyberDecapsNeonAtom.relocs 0x7550 = some ⟨0x7550, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_7550 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x7550) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_7568 : relocSiteAt kyberDecapsNeonAtom.relocs 0x7568 = some ⟨0x7568, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_7568 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x7568) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_7594 : relocSiteAt kyberDecapsNeonAtom.relocs 0x7594 = some ⟨0x7594, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_7594 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x7594) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_75ac : relocSiteAt kyberDecapsNeonAtom.relocs 0x75ac = some ⟨0x75ac, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_75ac : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x75ac) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_75c4 : relocSiteAt kyberDecapsNeonAtom.relocs 0x75c4 = some ⟨0x75c4, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_75c4 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x75c4) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_75f8 : relocSiteAt kyberDecapsNeonAtom.relocs 0x75f8 = some ⟨0x75f8, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_75f8 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x75f8) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_7610 : relocSiteAt kyberDecapsNeonAtom.relocs 0x7610 = some ⟨0x7610, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_7610 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x7610) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_7628 : relocSiteAt kyberDecapsNeonAtom.relocs 0x7628 = some ⟨0x7628, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_7628 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x7628) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_764c : relocSiteAt kyberDecapsNeonAtom.relocs 0x764c = some ⟨0x764c, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_764c : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x764c) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_7664 : relocSiteAt kyberDecapsNeonAtom.relocs 0x7664 = some ⟨0x7664, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_7664 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x7664) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem dec_rel_767c : relocSiteAt kyberDecapsNeonAtom.relocs 0x767c = some ⟨0x767c, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem dec_w0_767c : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x767c) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel

/-! ## 2. NEON Slot-Shift Phase (`+0x70f0 -> +0x750c`) -/

private theorem split_hdr128_0_4 (sp : BitVec 64) :
    ptsTo (sp + 0x10c0#64) .full (leBytes128 0x00000000000000040000000000000000#128) =
      (ptsTo (sp + 0x10c0#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x10c8#64) .full (leBytes64 4#64)) := by
  rw [show leBytes128 0x00000000000000040000000000000000#128 = leBytes64 0#64 ++ leBytes64 4#64 by decide,
      Carbon.ptsTo_append (by rw [Carbon.length_leBytes64, Carbon.length_leBytes64]; decide),
      Carbon.length_leBytes64, Carbon.atomAddr_add_off_add sp 0x10c0 8]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem dec_shift_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dq108 : Dfrac} {rho : List (BitVec 8)} {i : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hh0 : h0.length = 272) (hh1 : h1.length = 272) (hh2 : h2.length = 272) (hh3 : h3.length = 272)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hps : DecPostSqueezeRegs pl sp fp i rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = pl.atomAddr keccakRcAtom.id →
      rb'.x20 = sp + 0x7058#64 → rb'.x21 = BitVec.ofNat 64 i → rb'.x22 = sp + 0x10c0#64 →
      rb'.x24 = sp + 0x6750#64 → rb'.x25 = 4#64 → rb'.x26 = 0#64 →
      rb'.x27 = 544#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x750c#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowConsts sp dq108 rho ∗
           ptsTo (sp + 0x10d0#64) .full ((packHalfwordsLE h0).take 512) ∗
           ptsTo (sp + 0x12d0#64) .full ((packHalfwordsLE h1).take 512) ∗
           ptsTo (sp + 0x14d0#64) .full ((packHalfwordsLE h2).take 512) ∗
           ptsTo (sp + 0x16d0#64) .full ((packHalfwordsLE h3).take 512) ∗
           ptsToUninit (sp + 0x10c0#64) 16 ∗ ptsToUninit (sp + 0x18d0#64) 8 ∗
           ptsToUninit (sp + 0x18d8#64) 104 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)
      (ctx ∗ (regsOwn rb ∗ (decRowConsts sp dq108 rho ∗ slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗ R))) post := by
  have hb0 : (packHalfwordsLE h0).length = 544 := by rw [packHalfwordsLE_length, hh0]
  have hb1 : (packHalfwordsLE h1).length = 544 := by rw [packHalfwordsLE_length, hh1]
  have hb2 : (packHalfwordsLE h2).length = 544 := by rw [packHalfwordsLE_length, hh2]
  have hb3 : (packHalfwordsLE h3).length = 544 := by rw [packHalfwordsLE_length, hh3]
  rcases hps with ⟨hsp, hx1, hx19, hx20, hx21, hx22, _, hx24, _, _, hx27, hx29⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx24 hx27 hx29; cases hsp.symm
  rw [slots4_10c0_eq sp h0 h1 h2 h3,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x10c0) hb0,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x12e0) hb1,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x1500) hb2,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x1720) hb3]
  dsimp only [slot34WordsAt, slotWordsFrom, Nat.reduceAdd]
  unfold decRowConsts; flat_sp
  refine enter_seg_block 0x70f0 hctx.code (decShift1Atom_sub pl) ?_
  sym_sample_seg decShift1Atom decShift1Atom_len decShift1Atom_norel decShift1Atom_align hsp16 to 0x1ec
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  exit_seg 0x70f0 0x1ec; flat_sp; pull_sp sp [0x10c0]; rw [split_hdr128_0_4 sp]; flat_sp
  rw [hrbS1]
  refine enter_seg_block 0x72dc hctx.code (decShift2Atom_sub pl) ?_
  sym_sample_seg decShift2Atom decShift2Atom_len decShift2Atom_norel decShift2Atom_align hsp16 to 0x228
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  exit_seg 0x72dc 0x228; flat_sp; prep_sp16 sp [] [0x18d0]
  rw [show ptsToUninit (sp + 0x18d0#64) 16 =
      (ptsToUninit (sp + 0x18d0#64) 8 ∗ ptsToUninit (sp + 0x18d8#64) 8) by
    rw [show (16 : Nat) = 8 + 8 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x18d0 8]]
  flat_sp; rw [hrbS2]
  refine enter_seg_block 0x7504 hctx.code (decShift3Atom_sub pl) ?_
  sym_sample_seg decShift3Atom decShift3Atom_len decShift3Atom_norel decShift3Atom_align hsp16 to 0x04
  sym_branch hbr
  refine bind_regs_code fun rb' hrb' => ?_
  exit_seg 0x7504 0x08; flat_sp
  pull_sp16_group sp 0x10d0 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x10d0 (packHalfwordsLE h0) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x12d0 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x12d0 (packHalfwordsLE h1) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x14d0 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x14d0 (packHalfwordsLE h2) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x16d0 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x16d0 (packHalfwordsLE h3) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  uninit_sp8 sp [0x10c0, 0x10c8, 0x18d0]
  pull_sp_group sp [0x10c0, 0x10c8]
  rw [show (ptsToUninit (sp + 0x10c0#64) 8 ∗ ptsToUninit (sp + 0x10c8#64) 8) =
      ptsToUninit (sp + 0x10c0#64) 16 by
    rw [show (16 : Nat) = 8 + 8 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x10c0 8]]
  prep_sp16_flat sp [] [0x18e0, 0x18f0, 0x1900, 0x1910, 0x1920, 0x1930]
  pull_sp_group sp [0x18d8, 0x18e0, 0x18f0, 0x1900, 0x1910, 0x1920, 0x1930]
  rw [show (ptsToUninit (sp + 0x18d8#64) 8 ∗
      (ptsToUninit (sp + 0x18e0#64) 16 ∗ (ptsToUninit (sp + 0x18f0#64) 16 ∗
        (ptsToUninit (sp + 0x1900#64) 16 ∗ (ptsToUninit (sp + 0x1910#64) 16 ∗
          (ptsToUninit (sp + 0x1920#64) 16 ∗ ptsToUninit (sp + 0x1930#64) 16)))))) =
      ptsToUninit (sp + 0x18d8#64) 104 by
    symm
    rw [show (104 : Nat) = 8 + (16 + (16 + (16 + (16 + (16 + 16))))) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x18d8 8,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x18e0 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x18f0 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1900 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1910 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1920 16]]
  pull_sp_group sp [0x0b0, 0x0c0, 0x0d0, 0x0e0, 0x0f8, 0x100, 0x108, 0x130, 0x140, 0x150, 0x160, 0x170]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (decRowConsts sp dq108 rho ∗ _))) post
  refine Carbon.Reaches.mono_pre ?_
    (hcont rb' (by rw [hrb']) (by rw [hrb']; exact hx1) (by rw [hrb']; exact hx19)
      (by rw [hrb']; exact hx20) (by rw [hrb']; exact hx21) (by rw [hrb']; exact hx22)
      (by rw [hrb']; exact hx24) (by rw [hrb']) (by rw [hrb'])
      (by rw [hrb']; exact hx27) (by rw [hrb']; exact hx29))
  sep_perm

/-! ## 3. Shared `3 × memcpy` Column Bounce Combinator & 4-Column Dispatch (`+0x750c -> +0x412c`) -/

private theorem merge_8_512 {sp : BitVec 64} (off off8 : Nat) (hoff8 : off + 8 = off8)
    {hdr p : List (BitVec 8)} (hhdr : hdr.length = 8) (hp : p.length = 512) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full hdr ∗ ptsTo (sp + BitVec.ofNat 64 off8) .full p) =
      ptsTo (sp + BitVec.ofNat 64 off) .full (hdr ++ p) := by
  subst hoff8
  rw [Carbon.ptsTo_append (by rw [hhdr, hp]; decide), hhdr, Carbon.atomAddr_add_off_add sp off 8]

@[expose] def DecColKeepRegs (pl : LinkPlacement) (sp fp rowPtr : BitVec 64) (i j : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x19 = pl.atomAddr keccakRcAtom.id ∧ rb.x20 = sp + 0x7058#64 ∧
  rb.x21 = rowPtr ∧ rb.x22 = sp + 0x10c0#64 ∧ rb.x23 = BitVec.ofNat 64 j ∧
  rb.x24 = sp + 0x6750#64 ∧ rb.x25 = 4#64 ∧ rb.x26 = 0#64 ∧
  rb.x27 = 544#64 ∧ rb.x28 = BitVec.ofNat 64 (i + 1) ∧ rb.x29 = fp

private theorem colKeep_of_cs {pl : LinkPlacement} {sp fp rowPtr : BitVec 64} {i j : Nat}
    {rb rb' : MachineRegs} (h : DecColKeepRegs pl sp fp rowPtr i j rb)
    (hcs : CalleeSavedPreserved rb rb') : DecColKeepRegs pl sp fp rowPtr i j rb' := by
  rcases h with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x19_eq.trans h19, hcs.x20_eq.trans h20,
    hcs.x21_eq.trans h21, hcs.x22_eq.trans h22, hcs.x23_eq.trans h23,
    hcs.x24_eq.trans h24, hcs.x25_eq.trans h25, hcs.x26_eq.trans h26,
    hcs.x27_eq.trans h27, hcs.x28_eq.trans h28, hcs.x29_eq.trans h29⟩

private theorem rowPtr_eq {sp : BitVec 64} {i : Nat} (hi : i < 4) :
    (sp + 0x38e0#64) + (BitVec.ofNat 64 i <<< 11) = sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> bv_omega

private theorem step_col_bounce {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i j : Nat} {hdr8 pBs : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp : pBs.length = 512)
    (off1 off2 off3 srcOff dstOff : Nat) (hsrcOff : srcOff + 512 ≤ 0x8000) (hdstOff : dstOff + 512 ≤ 0x800)
    (hven1 : pl.veneerAt kyberDecapsNeonAtom.id off1 = none)
    (hrel1 : relocSiteAt kyberDecapsNeonAtom.relocs off1 = some ⟨off1, .call26, .sym "memcpy" false, 0⟩)
    (hw1 : (word32OfBytesLE kyberDecapsNeonAtom.bytes off1) &&& 0xfc000000#32 = 0x94000000#32)
    (hven2 : pl.veneerAt kyberDecapsNeonAtom.id off2 = none)
    (hrel2 : relocSiteAt kyberDecapsNeonAtom.relocs off2 = some ⟨off2, .call26, .sym "memcpy" false, 0⟩)
    (hw2 : (word32OfBytesLE kyberDecapsNeonAtom.bytes off2) &&& 0xfc000000#32 = 0x94000000#32)
    (hven3 : pl.veneerAt kyberDecapsNeonAtom.id off3 = none)
    (hrel3 : relocSiteAt kyberDecapsNeonAtom.relocs off3 = some ⟨off3, .call26, .sym "memcpy" false, 0⟩)
    (hw3 : (word32OfBytesLE kyberDecapsNeonAtom.bytes off3) &&& 0xfc000000#32 = 0x94000000#32)
    (hmid_step : ∀ (rb1 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp),
      DecColKeepRegs pl sp fp rowPtr i j rb1 →
      (∀ rb2 : MachineRegs, DecColKeepRegs pl sp fp rowPtr i j rb2 →
        rb2.x0 = sp + 0x6f50#64 → rb2.x1 = sp + 0x7770#64 → rb2.x2.toNat = 520 →
        Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off2)
          (ctx ∗ (regsOwn rb2 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off1 + 4))
        (ctx ∗ (regsOwn rb1 ∗ rT)) pst)
    (hfin_step : ∀ (rb3 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp),
      DecColKeepRegs pl sp fp rowPtr i j rb3 →
      (∀ rb4 : MachineRegs, DecColKeepRegs pl sp fp rowPtr i j rb4 →
        rb4.x0 = rowPtr + BitVec.ofNat 64 dstOff → rb4.x1 = sp + 0x6f58#64 → rb4.x2.toNat = 512 →
        Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off3)
          (ctx ∗ (regsOwn rb4 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off2 + 4))
        (ctx ∗ (regsOwn rb3 ∗ rT)) pst)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hkeep : DecColKeepRegs pl sp fp rowPtr i j rb)
    (hx0 : rb.x0 = sp + 0x7778#64) (hx1 : rb.x1 = sp + BitVec.ofNat 64 srcOff) (hx2 : rb.x2.toNat = 512)
    (hcont : ∀ rb' : MachineRegs, DecColKeepRegs pl sp fp rowPtr i j rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off3 + 4))
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full pBs ∗
           ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
           ptsToUninit (sp + 0x6f50#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off1)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x7778#64) 512 ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x6f50#64) 520 ∗
         ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R))) post := by
  have h520 : (hdr8 ++ pBs).length = 520 := by rw [List.length_append, hhdr, hp]
  have hd_bnd : (rowPtr + BitVec.ofNat 64 dstOff).toNat + 512 ≤ 2 ^ 64 := by
    by_cases h0 : dstOff = 0
    · subst h0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine step_sample_memcpy_uninit hctx.code hctx.memcpy hpl.sym_memcpy hven1 hrel1 hw1
    kyberDecapsNeonAtom_align (by rw [hkeep.1]; exact hsp16) hx0 hx1 hx2 hp
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd hsrcOff) fun rb1 hcs1 _ => ?_
  refine hmid_step rb1 _ post (colKeep_of_cs hkeep hcs1) fun rb2 hk2 hx0_2 hx1_2 hx2_2 => ?_
  flat_sp; pull_sp_group sp [0x7770, 0x7778]; rw [merge_8_512 0x7770 0x7778 rfl hhdr hp]; pull_sp sp [0x6f50, 0x7770]
  refine step_sample_memcpy_uninit hctx.code hctx.memcpy hpl.sym_memcpy hven2 hrel2 hw2
    kyberDecapsNeonAtom_align (by rw [hk2.1]; exact hsp16) hx0_2 hx1_2 hx2_2 h520
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide)) fun rb3 hcs3 _ => ?_
  refine hfin_step rb3 _ post (colKeep_of_cs hk2 hcs3) fun rb4 hk4 hx0_4 hx1_4 hx2_4 => ?_
  rw [← merge_8_512 0x6f50 0x6f58 rfl hhdr hp]; flat_sp
  pull_sp sp [0x7770]; rw [← merge_8_512 0x7770 0x7778 rfl hhdr hp]; flat_sp
  pull_sp sp [0x7778]; refine bupd_uninit_at_tail hp rfl ?_
  have hperm3 :
      (ctx ∗ (regsOwn rb4 ∗
        (ptsToUninit (sp + 0x7778#64) 512 ∗
         (ptsTo (sp + 0x7770#64) .full hdr8 ∗
          (ptsTo (sp + 0x6f50#64) .full hdr8 ∗
           (ptsTo (sp + 0x6f58#64) .full pBs ∗
            (ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
             (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R)))))))) ⊢
      (ctx ∗ (regsOwn rb4 ∗
        (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗
         (ptsTo (sp + 0x6f58#64) .full pBs ∗
          (ptsTo (sp + 0x6f50#64) .full hdr8 ∗
           ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗
           ptsToUninit (sp + 0x7778#64) 512 ∗ R))))) := by sep_perm
  refine Carbon.Reaches.mono_pre hperm3 ?_
  refine step_sample_memcpy_overwrite hctx.code hctx.memcpy hpl.sym_memcpy hven3 hrel3 hw3
    kyberDecapsNeonAtom_align (by rw [hk4.1]; exact hsp16) hx0_4 hx1_4 hx2_4
    (List.length_replicate) hp hd_bnd (sp_off_no_wrap hspBnd (by decide)) fun rb5 hcs5 _ => ?_
  have hk5 := colKeep_of_cs hk4 hcs5
  flat_sp; pull_sp_group sp [0x6f50, 0x6f58]; rw [merge_8_512 0x6f50 0x6f58 rfl hhdr hp]
  refine bupd_uninit_at_tail h520 rfl ?_
  refine Carbon.Reaches.mono_pre ?_ (hcont rb5 hk5)
  sep_perm

local macro "prove_mid5" startStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hctxId:ident hsp16Id:ident : term =>
  `(fun rb1 _ _ hk1 hc => by
    rcases hk1 with ⟨hs1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv1⟩
    rcases sv1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at *; cases hs1.symm
    refine enter_seg_block $startStx ($hctxId).code ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to 0x14
    refine bind_regs_code fun rb2 hrb2 => ?_
    refine exit_seg_block $startStx 0x14 ?_
    exact hc rb2 (by rw [hrb2]; exact ⟨rfl, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; rfl))

local macro "prove_fin5" startStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hctxId:ident hsp16Id:ident : term =>
  `(fun rb3 _ _ hk3 hc => by
    rcases hk3 with ⟨hs3, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv3⟩
    rcases sv3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at *; cases hs3.symm; cases h21.symm
    refine enter_seg_block $startStx ($hctxId).code ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to 0x14
    refine bind_regs_code fun rb4 hrb4 => ?_
    refine exit_seg_block $startStx 0x14 ?_
    exact hc rb4 (by rw [hrb4]; exact ⟨rfl, h19, h20, rfl, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb4]; try (dsimp only; rw [BitVec.add_zero])) (by rw [hrb4]) (by rw [hrb4]; rfl))

set_option maxHeartbeats 400000 in
theorem dec_col0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} (hi : i < 4) (hrowPtr : rowPtr = sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i))
    {hdr8 p0 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp0 : p0.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hx1 : rb.x1 = BitVec.ofNat 64 (i + 1))
    (hx19 : rb.x19 = pl.atomAddr keccakRcAtom.id) (hx20 : rb.x20 = sp + 0x7058#64)
    (hx21 : rb.x21 = BitVec.ofNat 64 i) (hx22 : rb.x22 = sp + 0x10c0#64)
    (hx24 : rb.x24 = sp + 0x6750#64) (hx25 : rb.x25 = 4#64) (hx26 : rb.x26 = 0#64)
    (hx27 : rb.x27 = 544#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs, DecColKeepRegs pl sp fp rowPtr i 1 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x756c#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0#64) .full p0 ∗ ptsTo (sp + 0x10d0#64) .full p0 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
           ptsToUninit (sp + 0x6f50#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x750c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x7778#64) 512 ∗ ptsTo (sp + 0x10d0#64) .full p0 ∗
         ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x6f50#64) 520 ∗
         ptsTo (rowPtr + 0#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx29
  cases hsp.symm; subst hx1 hx21 hx22 hx25 hx26
  refine enter_seg_block 0x750c hctx.code (decCol0PreAtom_sub pl) ?_
  sym_sample_seg decCol0PreAtom decCol0PreAtom_len decCol0PreAtom_norel decCol0PreAtom_align hsp16 to 0x2c
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x750c 0x2c
  have hk0 : DecColKeepRegs pl sp fp rowPtr i 1 rb0 := by
    rw [hrb0]; exact ⟨rfl, hx19, hx20, by dsimp only; rw [hrowPtr]; exact rowPtr_eq hi, rfl, rfl, hx24, rfl, rfl, hx27, rfl, hx29⟩
  exact step_col_bounce (onExit := onExit) (post := post) hpl hctx hsp16 hspBnd hrowBnd hhdr hp0 0x7538 0x7550 0x7568 0x10d0 0 (by decide) (by decide)
    hpl.ven_7538 dec_rel_7538 dec_w0_7538 hpl.ven_7550 dec_rel_7550 dec_w0_7550 hpl.ven_7568 dec_rel_7568 dec_w0_7568
    (prove_mid5 0x753c decCol0MidAtom decCol0MidAtom_len decCol0MidAtom_norel decCol0MidAtom_align decCol0MidAtom_sub pl hctx hsp16)
    (prove_fin5 0x7554 decCol0FinAtom decCol0FinAtom_len decCol0FinAtom_norel decCol0FinAtom_align decCol0FinAtom_sub pl hctx hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont

set_option maxHeartbeats 400000 in
theorem dec_col1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p1 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp1 : p1.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : DecColKeepRegs pl sp fp rowPtr i 1 rb)
    (hcont : ∀ rb' : MachineRegs, DecColKeepRegs pl sp fp rowPtr i 2 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x75c8#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x200#64) .full p1 ∗ ptsTo (sp + 0x12d0#64) .full p1 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
           ptsToUninit (sp + 0x6f50#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x756c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x7778#64) 512 ∗ ptsTo (sp + 0x12d0#64) .full p1 ∗
         ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x6f50#64) 520 ∗
         ptsTo (rowPtr + 0x200#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h21.symm; subst h22 h23 h25 h26 h28
  refine enter_seg_block 0x756c hctx.code (decCol1BrAtom_sub pl) ?_
  sym_sample_seg decCol1BrAtom decCol1BrAtom_len decCol1BrAtom_norel decCol1BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg decCol1BrAtom decCol1BrAtom_len decCol1BrAtom_norel decCol1BrAtom_align hsp16 to 0x28
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x756c 0x28
  have hk0 : DecColKeepRegs pl sp fp rowPtr i 2 rb0 := by
    rw [hrb0]; exact ⟨rfl, h19, h20, rfl, rfl, rfl, h24, rfl, rfl, h27, rfl, h29⟩
  exact step_col_bounce (onExit := onExit) (post := post) hpl hctx hsp16 hspBnd hrowBnd hhdr hp1 0x7594 0x75ac 0x75c4 0x12d0 0x200 (by decide) (by decide)
    hpl.ven_7594 dec_rel_7594 dec_w0_7594 hpl.ven_75ac dec_rel_75ac dec_w0_75ac hpl.ven_75c4 dec_rel_75c4 dec_w0_75c4
    (prove_mid5 0x7598 decCol1MidAtom decCol1MidAtom_len decCol1MidAtom_norel decCol1MidAtom_align decCol1MidAtom_sub pl hctx hsp16)
    (prove_fin5 0x75b0 decCol1FinAtom decCol1FinAtom_len decCol1FinAtom_norel decCol1FinAtom_align decCol1FinAtom_sub pl hctx hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont

set_option maxHeartbeats 400000 in
theorem dec_col2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p2 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp2 : p2.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : DecColKeepRegs pl sp fp rowPtr i 2 rb)
    (hcont : ∀ rb' : MachineRegs, DecColKeepRegs pl sp fp rowPtr i 3 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x762c#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x400#64) .full p2 ∗ ptsTo (sp + 0x14d0#64) .full p2 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
           ptsToUninit (sp + 0x6f50#64) 520 ∗ ptsToUninit (sp + 0x18d0#64) 8 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x75c8#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x18d0#64) 8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
         ptsTo (sp + 0x14d0#64) .full p2 ∗ ptsTo (sp + 0x7770#64) .full hdr8 ∗
         ptsToUninit (sp + 0x6f50#64) 520 ∗
         ptsTo (rowPtr + 0x400#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h21.symm; subst h22 h23 h25 h26 h28
  refine enter_seg_block 0x75c8 hctx.code (decCol2BrAtom_sub pl) ?_
  sym_sample_seg decCol2BrAtom decCol2BrAtom_len decCol2BrAtom_norel decCol2BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg decCol2BrAtom decCol2BrAtom_len decCol2BrAtom_norel decCol2BrAtom_align hsp16 to 0x30
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x75c8 0x30; flat_sp; uninit_sp8 sp [0x18d0]
  have hk0 : DecColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, h19, h20, rfl, rfl, rfl, h24, rfl, rfl, h27, rfl, h29⟩
  refine Carbon.Reaches.mono_pre ?_
    (step_col_bounce (onExit := onExit) (post := post) hpl hctx hsp16 hspBnd hrowBnd hhdr hp2 0x75f8 0x7610 0x7628 0x14d0 0x400 (by decide) (by decide)
      hpl.ven_75f8 dec_rel_75f8 dec_w0_75f8 hpl.ven_7610 dec_rel_7610 dec_w0_7610 hpl.ven_7628 dec_rel_7628 dec_w0_7628
      (prove_mid5 0x75fc decCol2MidAtom decCol2MidAtom_len decCol2MidAtom_norel decCol2MidAtom_align decCol2MidAtom_sub pl hctx hsp16)
      (prove_fin5 0x7614 decCol2FinAtom decCol2FinAtom_len decCol2FinAtom_norel decCol2FinAtom_align decCol2FinAtom_sub pl hctx hsp16)
      hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont)
  sep_perm

set_option maxHeartbeats 400000 in
theorem dec_col3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p3 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp3 : p3.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : DecColKeepRegs pl sp fp rowPtr i 3 rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) →
      rb'.x19 = pl.atomAddr keccakRcAtom.id → rb'.x20 = sp + 0x7058#64 →
      rb'.x22 = sp + 0x10c0#64 → rb'.x24 = sp + 0x6750#64 →
      rb'.x27 = 544#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x412c#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x600#64) .full p3 ∗ ptsTo (sp + 0x16d0#64) .full p3 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
           ptsToUninit (sp + 0x6f50#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x762c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x7778#64) 512 ∗ ptsTo (sp + 0x16d0#64) .full p3 ∗
         ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x6f50#64) 520 ∗
         ptsTo (rowPtr + 0x600#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h21.symm; subst h22 h23 h25 h26 h28
  refine enter_seg_block 0x762c hctx.code (decCol3BrAtom_sub pl) ?_
  sym_sample_seg decCol3BrAtom decCol3BrAtom_len decCol3BrAtom_norel decCol3BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg decCol3BrAtom decCol3BrAtom_len decCol3BrAtom_norel decCol3BrAtom_align hsp16 to 0x20
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x762c 0x20
  have hk0 : DecColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, h19, h20, rfl, rfl, rfl, h24, rfl, rfl, h27, rfl, h29⟩
  refine step_col_bounce (onExit := onExit) (post := post) hpl hctx hsp16 hspBnd hrowBnd hhdr hp3 0x764c 0x7664 0x767c 0x16d0 0x600 (by decide) (by decide)
    hpl.ven_764c dec_rel_764c dec_w0_764c hpl.ven_7664 dec_rel_7664 dec_w0_7664 hpl.ven_767c dec_rel_767c dec_w0_767c
    (prove_mid5 0x7650 decCol3MidAtom decCol3MidAtom_len decCol3MidAtom_norel decCol3MidAtom_align decCol3MidAtom_sub pl hctx hsp16)
    (prove_fin5 0x7668 decCol3FinAtom decCol3FinAtom_len decCol3FinAtom_norel decCol3FinAtom_align decCol3FinAtom_sub pl hctx hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) fun rb5 hk5 => ?_
  rcases hk5 with ⟨hs5, h19_5, h20_5, _, h22_5, _, h24_5, _, _, h27_5, h28_5, h29_5⟩
  rcases rb5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv5⟩
  rcases sv5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at *; cases hs5.symm; subst h28_5
  refine enter_seg_block 0x7680 hctx.code (decCol3JmpAtom_sub pl) ?_
  sym_sample_seg decCol3JmpAtom decCol3JmpAtom_len decCol3JmpAtom_norel decCol3JmpAtom_align hsp16 to 0x04
  sym_step
  refine bind_regs_code fun rbJ hrbJ => ?_
  exit_seg_back 0x7680 0x3554
  exact hcont rbJ (by rw [hrbJ]) (by rw [hrbJ]) (by rw [hrbJ]; exact h19_5)
    (by rw [hrbJ]; exact h20_5) (by rw [hrbJ]; exact h22_5) (by rw [hrbJ]; exact h24_5)
    (by rw [hrbJ]; exact h27_5) (by rw [hrbJ]; exact h29_5)

/-! ## 4. Full Per-Row Shift + Copy + Scratch-Restore Stepper (`+0x70f0 -> +0x412c`) -/

set_option maxHeartbeats 400000 in
theorem dec_row_copy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dq108 : Dfrac} {rho hdr8 : List (BitVec 8)} (hrho : rho.length = 32) (hhdr8 : hdr8.length = 8)
    {i extra : Nat} (hi : i < 4) {h0 h1 h2 h3 : List (BitVec 16)}
    (hinv : RowClampedInv rho i extra 256 256 256 256 h0 h1 h2 h3)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hps : DecPostSqueezeRegs pl sp fp i rb)
    (hcont : ∀ (rb' : MachineRegs) (p0 p1 p2 p3 : List (BitVec 8)),
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) →
      rb'.x19 = pl.atomAddr keccakRcAtom.id → rb'.x20 = sp + 0x7058#64 →
      rb'.x22 = sp + 0x10c0#64 → rb'.x24 = sp + 0x6750#64 →
      rb'.x27 = 544#64 → rb'.x29 = fp →
      DecSamplePolyOk rho i 0 p0 → DecSamplePolyOk rho i 1 p1 →
      DecSamplePolyOk rho i 2 p2 → DecSamplePolyOk rho i 3 p3 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x412c#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowConsts sp dq108 rho ∗
           ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full p0 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full p1 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full p2 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full p3 ∗
           ptsToUninit (sp + 0x6750#64) 32 ∗ ptsToUninit (sp + 0x10c0#64) 2176 ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗ ptsToUninit (sp + 0x7770#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)
      (ctx ∗ (regsOwn rb ∗
        (decRowConsts sp dq108 rho ∗ cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
         slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x6f50#64) 672 ∗
         ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 2008 ∗
         ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) post := by
  have hok0 := sampleMatrixPoly_of_clamped256 hrho hi (j := 0) (by decide) hinv.1
  have hok1 := sampleMatrixPoly_of_clamped256 hrho hi (j := 1) (by decide) hinv.2.1
  have hok2 := sampleMatrixPoly_of_clamped256 hrho hi (j := 2) (by decide) hinv.2.2.1
  have hok3 := sampleMatrixPoly_of_clamped256 hrho hi (j := 3) (by decide) hinv.2.2.2
  rw [← Carbon.sepConj_assoc (cnts4 (sp + 0x6750#64) 256 256 256 256) (slots4 (sp + 0x10c0#64) h0 h1 h2 h3),
      Carbon.sepConj_comm (cnts4 (sp + 0x6750#64) 256 256 256 256) (slots4 (sp + 0x10c0#64) h0 h1 h2 h3),
      Carbon.sepConj_assoc]
  refine dec_shift_ok hctx hsp16 hinv.1.1.1 hinv.2.1.1.1 hinv.2.2.1.1.1 hinv.2.2.2.1.1 hps
    fun rbS hspS hx1S hx19S hx20S hx21S hx22S hx24S hx25S hx26S hx27S hx29S => ?_
  rw [cnts4_6750_eq sp 256 256 256 256]; flat_sp
  uninit_sp8 sp [0x6750, 0x6758, 0x6760, 0x6768]
  pull_sp_group sp [0x6750, 0x6758, 0x6760, 0x6768]
  rw [show (ptsToUninit (sp + 0x6750#64) 8 ∗ (ptsToUninit (sp + 0x6758#64) 8 ∗
      (ptsToUninit (sp + 0x6760#64) 8 ∗ ptsToUninit (sp + 0x6768#64) 8))) =
      ptsToUninit (sp + 0x6750#64) 32 by
    symm
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x6750 8,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x6758 8,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x6760 8]]
  let rowPtr := sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)
  have hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64 := by
    dsimp only [rowPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hr0 : sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i) = rowPtr + 0#64 := (BitVec.add_zero _).symm
  have hr1 : sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i) = rowPtr + 0x200#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr2 : sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i) = rowPtr + 0x400#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr3 : sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i) = rowPtr + 0x600#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have h6f50 : ptsToUninit (sp + 0x6f50#64) 672 =
      (ptsToUninit (sp + 0x6f50#64) 520 ∗ ptsToUninit (sp + 0x7158#64) 152) := by
    rw [show (672 : Nat) = 520 + 152 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x6f50 520]
  have h7778 : ptsToUninit (sp + 0x7778#64) 2008 =
      (ptsToUninit (sp + 0x7778#64) 512 ∗ ptsToUninit (sp + 0x7978#64) 1496) := by
    rw [show (2008 : Nat) = 512 + 1496 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x7778 512]
  rw [hr0, hr1, hr2, hr3, h6f50, h7778]; flat_sp
  pull_sp rowPtr [0]; pull_sp sp [0x7778, 0x10d0, 0x7770, 0x6f50]
  refine dec_col0_ok hpl hctx hsp16 hspBnd hrowBnd hi rfl hhdr8 hok0.1
    hspS hx1S hx19S hx20S hx21S hx22S hx24S hx25S hx26S hx27S hx29S fun rbC0 hkC0 => ?_
  pull_sp rowPtr [0x200]; pull_sp sp [0x7778, 0x12d0, 0x7770, 0x6f50]
  refine dec_col1_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok1.1 hkC0 fun rbC1 hkC1 => ?_
  pull_sp rowPtr [0x400]; pull_sp sp [0x18d0, 0x7778, 0x14d0, 0x7770, 0x6f50]
  refine dec_col2_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok2.1 hkC1 fun rbC2 hkC2 => ?_
  pull_sp rowPtr [0x600]; pull_sp sp [0x7778, 0x16d0, 0x7770, 0x6f50]
  refine dec_col3_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok3.1 hkC2
    fun rbOut hspOut hx1Out hx19Out hx20Out hx22Out hx24Out hx27Out hx29Out => ?_
  flat_sp
  pull_sp sp [0x10d0]; refine bupd_uninit_at_tail hok0.1 rfl ?_
  pull_sp sp [0x12d0]; refine bupd_uninit_at_tail hok1.1 rfl ?_
  pull_sp sp [0x14d0]; refine bupd_uninit_at_tail hok2.1 rfl ?_
  pull_sp sp [0x16d0]; refine bupd_uninit_at_tail hok3.1 rfl ?_
  pull_sp sp [0x7770]; refine bupd_uninit_at_tail hhdr8 rfl ?_
  pull_sp_group sp [0x10c0, 0x10d0, 0x12d0, 0x14d0, 0x16d0, 0x18d0, 0x18d8]
  rw [show (ptsToUninit (sp + 0x10c0#64) 16 ∗
      (ptsToUninit (sp + 0x10d0#64) 512 ∗ (ptsToUninit (sp + 0x12d0#64) 512 ∗
        (ptsToUninit (sp + 0x14d0#64) 512 ∗ (ptsToUninit (sp + 0x16d0#64) 512 ∗
          (ptsToUninit (sp + 0x18d0#64) 8 ∗ ptsToUninit (sp + 0x18d8#64) 104)))))) =
      ptsToUninit (sp + 0x10c0#64) 2176 by
    symm
    rw [show (2176 : Nat) = 16 + (512 + (512 + (512 + (512 + (8 + 104))))) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x10c0 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x10d0 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x12d0 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x14d0 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x16d0 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x18d0 8]]
  pull_sp_group sp [0x6f50, 0x7158]; rw [← h6f50]
  pull_sp_group sp [0x7770, 0x7778, 0x7978]
  rw [show (ptsToUninit (sp + 0x7770#64) 8 ∗
      (ptsToUninit (sp + 0x7778#64) 512 ∗ ptsToUninit (sp + 0x7978#64) 1496)) =
      ptsToUninit (sp + 0x7770#64) 2016 by
    symm
    rw [show (2016 : Nat) = 8 + (512 + 1496) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x7770 8,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x7778 512]]
  rw [← hr0, ← hr1, ← hr2, ← hr3]
  refine Carbon.Reaches.mono_pre ?_
    (hcont rbOut _ _ _ _ hspOut hx1Out hx19Out hx20Out hx22Out hx24Out hx27Out hx29Out
      hok0 hok1 hok2 hok3)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa
