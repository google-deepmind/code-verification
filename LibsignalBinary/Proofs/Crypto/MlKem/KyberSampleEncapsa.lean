/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Encaps `SampleNTT` Per-Row Shift & `4 × 3` `memcpy` Dispatch (`KyberSampleEncapsa`)

Proves `enc_row_copy_ok` (`kyberEncapsNeonAtom` `+0x3780 -> +0x07cc`), shifting the four `512`-byte
sampled polynomials in `sp + 0x0a30..0x12b0`, executing the four `memcpy` bounce triples into
`sp + 0x3250 + 0x800 * i + 0x200 * j` (`j = 0..3`), restoring scratch buffers to `ptsToUninit`,
and discharging `PolyBounded16 3328` and `PolyRepresents` via `sampleMatrixPoly_of_clamped256`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa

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
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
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
  ptsTo_128_split64 RowClampedInv
  enter_seg_block exit_seg_block exit_seg_block_back
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (sampleMatrixPoly_of_clamped256)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  KyberSampleEncapsPlacement EncapsSampleCtx encRowConsts
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a (
  EncPostSqueezeRegsLocal cnts4_60c0_eq slots4_0a30_eq
)

/-! ## 1. Output Polynomial Bundle, `ptsToUninit` Materializer, & Sub-Atoms -/

/-- Functional and range guarantees for the `(i, j)` sampled matrix polynomial (`512` B). -/
@[expose] def EncSamplePolyOk (rho : List (BitVec 8)) (i j : Nat) (pBs : List (BitVec 8)) : Prop :=
  let matPoly := ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j zeroPoly
  pBs.length = 512 ∧
  bytesToPoly16 pBs = matPoly.map (BitVec.ofNat 16 ·) ∧
  PolyBounded16 3328 (bytesToPoly16 pBs) ∧
  PolyRepresents (bytesToPoly16 pBs) matPoly

theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {addr : BitVec 64} {len : Nat}
    {post : BitVec 64 → SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo addr .full bs ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsToUninit addr len ∗ rAfter))) post := by
  rw [Carbon.Reaches.iff_execAt]
  have hperm1 :
      ((ctx ∗ (regsAtom ∗ (ptsToUninit addr len ∗ rAfter))) ∗
        (∀ₛ pc', post pc' -∗ Carbon.ExecAt onExit pc')) =
      (ptsToUninit addr len ∗
        ((ctx ∗ (regsAtom ∗ rAfter)) ∗ (∀ₛ pc', post pc' -∗ Carbon.ExecAt onExit pc'))) := by
    apply Carbon.Entails.antisymm <;> sep_perm
  rw [hperm1]
  refine Carbon.ExecAt.materialize_uninit addr len fun bs hbs => ?_
  exact Carbon.Entails.trans (by sep_perm) (Carbon.Reaches.iff_execAt.mp (h bs hbs))

@[expose] def encShift1Atom : CodeAtom := subAtom 1140 (slice_atom_bytes% kyberEncapsNeonAtom 0x3780 0x1ec)
theorem encShift1Atom_len : encShift1Atom.bytes.length = 0x1ec := by decide +kernel
theorem encShift1Atom_norel : encShift1Atom.relocs = [] := rfl
theorem encShift1Atom_align : Nat.max encShift1Atom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encShift1Atom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encShift1Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)) := by rw [show encShift1Atom = subAtom 1140 encShift1Atom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3780) (len := 0x1ec) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encShift2Atom : CodeAtom := subAtom 1141 (slice_atom_bytes% kyberEncapsNeonAtom 0x396c 0x228)
theorem encShift2Atom_len : encShift2Atom.bytes.length = 0x228 := by decide +kernel
theorem encShift2Atom_norel : encShift2Atom.relocs = [] := rfl
theorem encShift2Atom_align : Nat.max encShift2Atom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encShift2Atom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encShift2Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x396c#64)) := by rw [show encShift2Atom = subAtom 1141 encShift2Atom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x396c) (len := 0x228) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encShift3Atom : CodeAtom := subAtom 1155 (slice_atom_bytes% kyberEncapsNeonAtom 0x3b94 0x08)
theorem encShift3Atom_len : encShift3Atom.bytes.length = 0x08 := by decide +kernel
theorem encShift3Atom_norel : encShift3Atom.relocs = [] := rfl
theorem encShift3Atom_align : Nat.max encShift3Atom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encShift3Atom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encShift3Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3b94#64)) := by rw [show encShift3Atom = subAtom 1155 encShift3Atom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3b94) (len := 0x08) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol0PreAtom : CodeAtom := subAtom 1142 (slice_atom_bytes% kyberEncapsNeonAtom 0x3b9c 0x2c)
theorem encCol0PreAtom_len : encCol0PreAtom.bytes.length = 0x2c := by decide +kernel
theorem encCol0PreAtom_norel : encCol0PreAtom.relocs = [] := rfl
theorem encCol0PreAtom_align : Nat.max encCol0PreAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol0PreAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol0PreAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3b9c#64)) := by rw [show encCol0PreAtom = subAtom 1142 encCol0PreAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3b9c) (len := 0x2c) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol0MidAtom : CodeAtom := subAtom 1143 (slice_atom_bytes% kyberEncapsNeonAtom 0x3bcc 0x14)
theorem encCol0MidAtom_len : encCol0MidAtom.bytes.length = 0x14 := by decide +kernel
theorem encCol0MidAtom_norel : encCol0MidAtom.relocs = [] := rfl
theorem encCol0MidAtom_align : Nat.max encCol0MidAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol0MidAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol0MidAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3bcc#64)) := by rw [show encCol0MidAtom = subAtom 1143 encCol0MidAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3bcc) (len := 0x14) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol0FinAtom : CodeAtom := subAtom 1144 (slice_atom_bytes% kyberEncapsNeonAtom 0x3be4 0x14)
theorem encCol0FinAtom_len : encCol0FinAtom.bytes.length = 0x14 := by decide +kernel
theorem encCol0FinAtom_norel : encCol0FinAtom.relocs = [] := rfl
theorem encCol0FinAtom_align : Nat.max encCol0FinAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol0FinAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol0FinAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3be4#64)) := by rw [show encCol0FinAtom = subAtom 1144 encCol0FinAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3be4) (len := 0x14) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol1BrAtom : CodeAtom := subAtom 1145 (slice_atom_bytes% kyberEncapsNeonAtom 0x3bfc 0x28)
theorem encCol1BrAtom_len : encCol1BrAtom.bytes.length = 0x28 := by decide +kernel
theorem encCol1BrAtom_norel : encCol1BrAtom.relocs = [] := rfl
theorem encCol1BrAtom_align : Nat.max encCol1BrAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol1BrAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol1BrAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3bfc#64)) := by rw [show encCol1BrAtom = subAtom 1145 encCol1BrAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3bfc) (len := 0x28) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol1MidAtom : CodeAtom := subAtom 1146 (slice_atom_bytes% kyberEncapsNeonAtom 0x3c28 0x14)
theorem encCol1MidAtom_len : encCol1MidAtom.bytes.length = 0x14 := by decide +kernel
theorem encCol1MidAtom_norel : encCol1MidAtom.relocs = [] := rfl
theorem encCol1MidAtom_align : Nat.max encCol1MidAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol1MidAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol1MidAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c28#64)) := by rw [show encCol1MidAtom = subAtom 1146 encCol1MidAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3c28) (len := 0x14) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol1FinAtom : CodeAtom := subAtom 1147 (slice_atom_bytes% kyberEncapsNeonAtom 0x3c40 0x14)
theorem encCol1FinAtom_len : encCol1FinAtom.bytes.length = 0x14 := by decide +kernel
theorem encCol1FinAtom_norel : encCol1FinAtom.relocs = [] := rfl
theorem encCol1FinAtom_align : Nat.max encCol1FinAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol1FinAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol1FinAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c40#64)) := by rw [show encCol1FinAtom = subAtom 1147 encCol1FinAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3c40) (len := 0x14) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol2BrAtom : CodeAtom := subAtom 1148 (slice_atom_bytes% kyberEncapsNeonAtom 0x3c58 0x30)
theorem encCol2BrAtom_len : encCol2BrAtom.bytes.length = 0x30 := by decide +kernel
theorem encCol2BrAtom_norel : encCol2BrAtom.relocs = [] := rfl
theorem encCol2BrAtom_align : Nat.max encCol2BrAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol2BrAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol2BrAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c58#64)) := by rw [show encCol2BrAtom = subAtom 1148 encCol2BrAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3c58) (len := 0x30) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol2MidAtom : CodeAtom := subAtom 1149 (slice_atom_bytes% kyberEncapsNeonAtom 0x3c8c 0x14)
theorem encCol2MidAtom_len : encCol2MidAtom.bytes.length = 0x14 := by decide +kernel
theorem encCol2MidAtom_norel : encCol2MidAtom.relocs = [] := rfl
theorem encCol2MidAtom_align : Nat.max encCol2MidAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol2MidAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol2MidAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c8c#64)) := by rw [show encCol2MidAtom = subAtom 1149 encCol2MidAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3c8c) (len := 0x14) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol2FinAtom : CodeAtom := subAtom 1150 (slice_atom_bytes% kyberEncapsNeonAtom 0x3ca4 0x14)
theorem encCol2FinAtom_len : encCol2FinAtom.bytes.length = 0x14 := by decide +kernel
theorem encCol2FinAtom_norel : encCol2FinAtom.relocs = [] := rfl
theorem encCol2FinAtom_align : Nat.max encCol2FinAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol2FinAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol2FinAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3ca4#64)) := by rw [show encCol2FinAtom = subAtom 1150 encCol2FinAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3ca4) (len := 0x14) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol3BrAtom : CodeAtom := subAtom 1151 (slice_atom_bytes% kyberEncapsNeonAtom 0x3cbc 0x20)
theorem encCol3BrAtom_len : encCol3BrAtom.bytes.length = 0x20 := by decide +kernel
theorem encCol3BrAtom_norel : encCol3BrAtom.relocs = [] := rfl
theorem encCol3BrAtom_align : Nat.max encCol3BrAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol3BrAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol3BrAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3cbc#64)) := by rw [show encCol3BrAtom = subAtom 1151 encCol3BrAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3cbc) (len := 0x20) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol3MidAtom : CodeAtom := subAtom 1152 (slice_atom_bytes% kyberEncapsNeonAtom 0x3ce0 0x14)
theorem encCol3MidAtom_len : encCol3MidAtom.bytes.length = 0x14 := by decide +kernel
theorem encCol3MidAtom_norel : encCol3MidAtom.relocs = [] := rfl
theorem encCol3MidAtom_align : Nat.max encCol3MidAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol3MidAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol3MidAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3ce0#64)) := by rw [show encCol3MidAtom = subAtom 1152 encCol3MidAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3ce0) (len := 0x14) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol3FinAtom : CodeAtom := subAtom 1153 (slice_atom_bytes% kyberEncapsNeonAtom 0x3cf8 0x14)
theorem encCol3FinAtom_len : encCol3FinAtom.bytes.length = 0x14 := by decide +kernel
theorem encCol3FinAtom_norel : encCol3FinAtom.relocs = [] := rfl
theorem encCol3FinAtom_align : Nat.max encCol3FinAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol3FinAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol3FinAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3cf8#64)) := by rw [show encCol3FinAtom = subAtom 1153 encCol3FinAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3cf8) (len := 0x14) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl
@[expose] def encCol3JmpAtom : CodeAtom := subAtom 1154 (slice_atom_bytes% kyberEncapsNeonAtom 0x3d10 0x08)
theorem encCol3JmpAtom_len : encCol3JmpAtom.bytes.length = 0x08 := by decide +kernel
theorem encCol3JmpAtom_norel : encCol3JmpAtom.relocs = [] := rfl
theorem encCol3JmpAtom_align : Nat.max encCol3JmpAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem encCol3JmpAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encCol3JmpAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3d10#64)) := by rw [show encCol3JmpAtom = subAtom 1154 encCol3JmpAtom.bytes from rfl]; exact codeAtomLoaded_subslice_noRelocs (start := 0x3d10) (len := 0x08) kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

theorem kyberEncapsNeonAtom_align : Nat.max kyberEncapsNeonAtom.align 4 % 4 = 0 := rfl
theorem enc_rel_3bc8 : relocSiteAt kyberEncapsNeonAtom.relocs 0x3bc8 = some ⟨0x3bc8, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3bc8 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3bc8) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3be0 : relocSiteAt kyberEncapsNeonAtom.relocs 0x3be0 = some ⟨0x3be0, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3be0 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3be0) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3bf8 : relocSiteAt kyberEncapsNeonAtom.relocs 0x3bf8 = some ⟨0x3bf8, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3bf8 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3bf8) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3c24 : relocSiteAt kyberEncapsNeonAtom.relocs 0x3c24 = some ⟨0x3c24, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3c24 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3c24) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3c3c : relocSiteAt kyberEncapsNeonAtom.relocs 0x3c3c = some ⟨0x3c3c, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3c3c : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3c3c) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3c54 : relocSiteAt kyberEncapsNeonAtom.relocs 0x3c54 = some ⟨0x3c54, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3c54 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3c54) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3c88 : relocSiteAt kyberEncapsNeonAtom.relocs 0x3c88 = some ⟨0x3c88, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3c88 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3c88) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3ca0 : relocSiteAt kyberEncapsNeonAtom.relocs 0x3ca0 = some ⟨0x3ca0, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3ca0 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3ca0) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3cb8 : relocSiteAt kyberEncapsNeonAtom.relocs 0x3cb8 = some ⟨0x3cb8, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3cb8 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3cb8) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3cdc : relocSiteAt kyberEncapsNeonAtom.relocs 0x3cdc = some ⟨0x3cdc, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3cdc : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3cdc) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3cf4 : relocSiteAt kyberEncapsNeonAtom.relocs 0x3cf4 = some ⟨0x3cf4, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3cf4 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3cf4) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_rel_3d0c : relocSiteAt kyberEncapsNeonAtom.relocs 0x3d0c = some ⟨0x3d0c, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel
theorem enc_w0_3d0c : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x3d0c) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel

/-! ## 2. NEON Slot-Shift Phase (`+0x3780 -> +0x3b9c`) -/

private theorem split_hdr128_0_4 (sp : BitVec 64) :
    ptsTo (sp + 0x0a30#64) .full (leBytes128 0x00000000000000040000000000000000#128) =
      (ptsTo (sp + 0x0a30#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x0a38#64) .full (leBytes64 4#64)) := by
  rw [show leBytes128 0x00000000000000040000000000000000#128 = leBytes64 0#64 ++ leBytes64 4#64 by decide,
      Carbon.ptsTo_append (by rw [Carbon.length_leBytes64, Carbon.length_leBytes64]; decide),
      Carbon.length_leBytes64, Carbon.atomAddr_add_off_add sp 0x0a30 8]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem enc_shift_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hh0 : h0.length = 272) (hh1 : h1.length = 272) (hh2 : h2.length = 272) (hh3 : h3.length = 272)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hps : EncPostSqueezeRegsLocal pl sp fp i rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x20 = BitVec.ofNat 64 i → rb'.x21 = pl.atomAddr keccakRcAtom.id →
      rb'.x24 = sp + 0x69c8#64 → rb'.x25 = 0#64 → rb'.x26 = sp + 0x60c0#64 →
      rb'.x27 = 544#64 → rb'.x28 = 4#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3b9c#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           ptsTo (sp + 0x0a40#64) .full ((packHalfwordsLE h0).take 512) ∗
           ptsTo (sp + 0x0c40#64) .full ((packHalfwordsLE h1).take 512) ∗
           ptsTo (sp + 0x0e40#64) .full ((packHalfwordsLE h2).take 512) ∗
           ptsTo (sp + 0x1040#64) .full ((packHalfwordsLE h3).take 512) ∗
           ptsToUninit (sp + 0x0a30#64) 16 ∗ ptsToUninit (sp + 0x1240#64) 8 ∗
           ptsToUninit (sp + 0x1248#64) 104 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
      (ctx ∗ (regsOwn rb ∗ (encRowConsts sp dqE8 rho ∗ slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗ R))) post := by
  have hb0 : (packHalfwordsLE h0).length = 544 := by rw [packHalfwordsLE_length, hh0]
  have hb1 : (packHalfwordsLE h1).length = 544 := by rw [packHalfwordsLE_length, hh1]
  have hb2 : (packHalfwordsLE h2).length = 544 := by rw [packHalfwordsLE_length, hh2]
  have hb3 : (packHalfwordsLE h3).length = 544 := by rw [packHalfwordsLE_length, hh3]
  rcases hps with ⟨hsp, hx1, hx19, hx20, hx21, _, _, hx24, _, hx26, hx27, hx29⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx24 hx26 hx27 hx29; cases hsp.symm
  rw [slots4_0a30_eq sp h0 h1 h2 h3,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0a30) hb0,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0c50) hb1,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0e70) hb2,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x1090) hb3]
  dsimp only [slot34WordsAt, slotWordsFrom, Nat.reduceAdd]
  unfold encRowConsts; flat_sp
  refine enter_seg_block 0x3780 hctx.code (encShift1Atom_sub pl) ?_
  sym_sample_seg encShift1Atom encShift1Atom_len encShift1Atom_norel encShift1Atom_align hsp16 to 0x1ec
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  exit_seg 0x3780 0x1ec; flat_sp; pull_sp sp [0x0a30]; rw [split_hdr128_0_4 sp]; flat_sp
  rw [hrbS1]
  refine enter_seg_block 0x396c hctx.code (encShift2Atom_sub pl) ?_
  sym_sample_seg encShift2Atom encShift2Atom_len encShift2Atom_norel encShift2Atom_align hsp16 to 0x228
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  exit_seg 0x396c 0x228; flat_sp; prep_sp16 sp [] [0x1240]
  rw [show ptsToUninit (sp + 0x1240#64) 16 =
      (ptsToUninit (sp + 0x1240#64) 8 ∗ ptsToUninit (sp + 0x1248#64) 8) by
    rw [show (16 : Nat) = 8 + 8 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x1240 8]]
  flat_sp; rw [hrbS2]
  refine enter_seg_block 0x3b94 hctx.code (encShift3Atom_sub pl) ?_
  sym_sample_seg encShift3Atom encShift3Atom_len encShift3Atom_norel encShift3Atom_align hsp16 to 0x04
  sym_branch hbr
  refine bind_regs_code fun rb' hrb' => ?_
  exit_seg 0x3b94 0x08; flat_sp
  pull_sp16_group sp 0x0a40 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0a40 (packHalfwordsLE h0) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0c40 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0c40 (packHalfwordsLE h1) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0e40 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0e40 (packHalfwordsLE h2) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x1040 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x1040 (packHalfwordsLE h3) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  uninit_sp8 sp [0x0a30, 0x0a38, 0x1240]
  pull_sp_group sp [0x0a30, 0x0a38]
  rw [show (ptsToUninit (sp + 0x0a30#64) 8 ∗ ptsToUninit (sp + 0x0a38#64) 8) =
      ptsToUninit (sp + 0x0a30#64) 16 by
    rw [show (16 : Nat) = 8 + 8 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x0a30 8]]
  prep_sp16_flat sp [] [0x1250, 0x1260, 0x1270, 0x1280, 0x1290, 0x12a0]
  pull_sp_group sp [0x1248, 0x1250, 0x1260, 0x1270, 0x1280, 0x1290, 0x12a0]
  rw [show (ptsToUninit (sp + 0x1248#64) 8 ∗
      (ptsToUninit (sp + 0x1250#64) 16 ∗ (ptsToUninit (sp + 0x1260#64) 16 ∗
        (ptsToUninit (sp + 0x1270#64) 16 ∗ (ptsToUninit (sp + 0x1280#64) 16 ∗
          (ptsToUninit (sp + 0x1290#64) 16 ∗ ptsToUninit (sp + 0x12a0#64) 16)))))) =
      ptsToUninit (sp + 0x1248#64) 104 by
    symm
    rw [show (104 : Nat) = 8 + (16 + (16 + (16 + (16 + (16 + 16))))) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1248 8,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1250 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1260 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1270 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1280 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1290 16]]
  pull_sp_group sp [0x090, 0x0a0, 0x0b0, 0x0c0, 0x0d8, 0x0e0, 0x0e8, 0x110, 0x120, 0x130, 0x140, 0x150]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (encRowConsts sp dqE8 rho ∗ _))) post
  refine Carbon.Reaches.mono_pre ?_
    (hcont rb' (by rw [hrb']) (by rw [hrb']; exact hx1) (by rw [hrb']; exact hx19)
      (by rw [hrb']; exact hx20) (by rw [hrb']; exact hx21) (by rw [hrb']; exact hx24)
      (by rw [hrb']) (by rw [hrb']; exact hx26) (by rw [hrb']; exact hx27)
      (by rw [hrb']) (by rw [hrb']; exact hx29))
  sep_perm

/-! ## 3. Shared `3 × memcpy` Column Bounce Combinator & 4-Column Dispatch (`+0x3b9c -> +0x07cc`) -/

private theorem merge_8_512 {sp : BitVec 64} (off off8 : Nat) (hoff8 : off + 8 = off8)
    {hdr p : List (BitVec 8)} (hhdr : hdr.length = 8) (hp : p.length = 512) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full hdr ∗ ptsTo (sp + BitVec.ofNat 64 off8) .full p) =
      ptsTo (sp + BitVec.ofNat 64 off) .full (hdr ++ p) := by
  subst hoff8
  rw [Carbon.ptsTo_append (by rw [hhdr, hp]; decide), hhdr, Carbon.atomAddr_add_off_add sp off 8]

@[expose] def EncColKeepRegs (pl : LinkPlacement) (sp fp rowPtr : BitVec 64) (i j : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x19 = sp + 0x0a30#64 ∧ rb.x20 = rowPtr ∧
  rb.x21 = pl.atomAddr keccakRcAtom.id ∧ rb.x22 = BitVec.ofNat 64 (i + 1) ∧
  rb.x23 = BitVec.ofNat 64 j ∧ rb.x24 = sp + 0x69c8#64 ∧
  rb.x25 = 0#64 ∧ rb.x26 = sp + 0x60c0#64 ∧ rb.x27 = 544#64 ∧
  rb.x28 = 4#64 ∧ rb.x29 = fp

private theorem colKeep_of_cs {pl : LinkPlacement} {sp fp rowPtr : BitVec 64} {i j : Nat}
    {rb rb' : MachineRegs} (h : EncColKeepRegs pl sp fp rowPtr i j rb)
    (hcs : CalleeSavedPreserved rb rb') : EncColKeepRegs pl sp fp rowPtr i j rb' := by
  rcases h with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x19_eq.trans h19, hcs.x20_eq.trans h20,
    hcs.x21_eq.trans h21, hcs.x22_eq.trans h22, hcs.x23_eq.trans h23,
    hcs.x24_eq.trans h24, hcs.x25_eq.trans h25, hcs.x26_eq.trans h26,
    hcs.x27_eq.trans h27, hcs.x28_eq.trans h28, hcs.x29_eq.trans h29⟩

private theorem rowPtr_eq {sp : BitVec 64} {i : Nat} (hi : i < 4) :
    (sp + 0x3250#64) + (BitVec.ofNat 64 i <<< 11) = sp + BitVec.ofNat 64 (0x3250 + 0x800 * i) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> bv_omega

private theorem step_col_bounce {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i j : Nat} {hdr8 pBs : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp : pBs.length = 512)
    (off1 off2 off3 srcOff dstOff : Nat) (hsrcOff : srcOff + 512 ≤ 0x8000) (hdstOff : dstOff + 512 ≤ 0x800)
    (hven1 : pl.veneerAt kyberEncapsNeonAtom.id off1 = none)
    (hrel1 : relocSiteAt kyberEncapsNeonAtom.relocs off1 = some ⟨off1, .call26, .sym "memcpy" false, 0⟩)
    (hw1 : (word32OfBytesLE kyberEncapsNeonAtom.bytes off1) &&& 0xfc000000#32 = 0x94000000#32)
    (hven2 : pl.veneerAt kyberEncapsNeonAtom.id off2 = none)
    (hrel2 : relocSiteAt kyberEncapsNeonAtom.relocs off2 = some ⟨off2, .call26, .sym "memcpy" false, 0⟩)
    (hw2 : (word32OfBytesLE kyberEncapsNeonAtom.bytes off2) &&& 0xfc000000#32 = 0x94000000#32)
    (hven3 : pl.veneerAt kyberEncapsNeonAtom.id off3 = none)
    (hrel3 : relocSiteAt kyberEncapsNeonAtom.relocs off3 = some ⟨off3, .call26, .sym "memcpy" false, 0⟩)
    (hw3 : (word32OfBytesLE kyberEncapsNeonAtom.bytes off3) &&& 0xfc000000#32 = 0x94000000#32)
    (hmid_step : ∀ (rb1 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp),
      EncColKeepRegs pl sp fp rowPtr i j rb1 →
      (∀ rb2 : MachineRegs, EncColKeepRegs pl sp fp rowPtr i j rb2 →
        rb2.x0 = sp + 0x68c0#64 → rb2.x1 = sp + 0x70e0#64 → rb2.x2.toNat = 520 →
        Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 off2)
          (ctx ∗ (regsOwn rb2 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 (off1 + 4))
        (ctx ∗ (regsOwn rb1 ∗ rT)) pst)
    (hfin_step : ∀ (rb3 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp),
      EncColKeepRegs pl sp fp rowPtr i j rb3 →
      (∀ rb4 : MachineRegs, EncColKeepRegs pl sp fp rowPtr i j rb4 →
        rb4.x0 = rowPtr + BitVec.ofNat 64 dstOff → rb4.x1 = sp + 0x68c8#64 → rb4.x2.toNat = 512 →
        Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 off3)
          (ctx ∗ (regsOwn rb4 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 (off2 + 4))
        (ctx ∗ (regsOwn rb3 ∗ rT)) pst)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hkeep : EncColKeepRegs pl sp fp rowPtr i j rb)
    (hx0 : rb.x0 = sp + 0x70e8#64) (hx1 : rb.x1 = sp + BitVec.ofNat 64 srcOff) (hx2 : rb.x2.toNat = 512)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i j rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 (off3 + 4))
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full pBs ∗
           ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 off1)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R))) post := by
  have h520 : (hdr8 ++ pBs).length = 520 := by rw [List.length_append, hhdr, hp]
  have hd_bnd : (rowPtr + BitVec.ofNat 64 dstOff).toNat + 512 ≤ 2 ^ 64 := by
    by_cases h0 : dstOff = 0
    · subst h0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine step_sample_memcpy_uninit hctx.code hctx.memcpy hpl.sym_memcpy hven1 hrel1 hw1
    kyberEncapsNeonAtom_align (by rw [hkeep.1]; exact hsp16) hx0 hx1 hx2 hp
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd hsrcOff) fun rb1 hcs1 _ => ?_
  refine hmid_step rb1 _ post (colKeep_of_cs hkeep hcs1) fun rb2 hk2 hx0_2 hx1_2 hx2_2 => ?_
  flat_sp; pull_sp_group sp [0x70e0, 0x70e8]; rw [merge_8_512 0x70e0 0x70e8 rfl hhdr hp]; pull_sp sp [0x68c0, 0x70e0]
  refine step_sample_memcpy_uninit hctx.code hctx.memcpy hpl.sym_memcpy hven2 hrel2 hw2
    kyberEncapsNeonAtom_align (by rw [hk2.1]; exact hsp16) hx0_2 hx1_2 hx2_2 h520
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide)) fun rb3 hcs3 _ => ?_
  refine hfin_step rb3 _ post (colKeep_of_cs hk2 hcs3) fun rb4 hk4 hx0_4 hx1_4 hx2_4 => ?_
  rw [← merge_8_512 0x68c0 0x68c8 rfl hhdr hp]; flat_sp
  pull_sp sp [0x70e0]; rw [← merge_8_512 0x70e0 0x70e8 rfl hhdr hp]; flat_sp
  pull_sp sp [0x70e8]; refine bupd_uninit_at_tail hp rfl ?_
  have hperm3 :
      (ctx ∗ (regsOwn rb4 ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗
         (ptsTo (sp + 0x70e0#64) .full hdr8 ∗
          (ptsTo (sp + 0x68c0#64) .full hdr8 ∗
           (ptsTo (sp + 0x68c8#64) .full pBs ∗
            (ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
             (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R)))))))) ⊢
      (ctx ∗ (regsOwn rb4 ∗
        (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗
         (ptsTo (sp + 0x68c8#64) .full pBs ∗
          (ptsTo (sp + 0x68c0#64) .full hdr8 ∗
           ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗
           ptsToUninit (sp + 0x70e8#64) 512 ∗ R))))) := by sep_perm
  refine Carbon.Reaches.mono_pre hperm3 ?_
  refine step_sample_memcpy_overwrite hctx.code hctx.memcpy hpl.sym_memcpy hven3 hrel3 hw3
    kyberEncapsNeonAtom_align (by rw [hk4.1]; exact hsp16) hx0_4 hx1_4 hx2_4
    (List.length_replicate) hp hd_bnd (sp_off_no_wrap hspBnd (by decide)) fun rb5 hcs5 _ => ?_
  have hk5 := colKeep_of_cs hk4 hcs5
  flat_sp; pull_sp_group sp [0x68c0, 0x68c8]; rw [merge_8_512 0x68c0 0x68c8 rfl hhdr hp]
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
    dsimp only at *; cases hs3.symm; cases h20.symm
    refine enter_seg_block $startStx ($hctxId).code ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to 0x14
    refine bind_regs_code fun rb4 hrb4 => ?_
    refine exit_seg_block $startStx 0x14 ?_
    exact hc rb4 (by rw [hrb4]; exact ⟨rfl, h19, rfl, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb4]; try (dsimp only; rw [BitVec.add_zero])) (by rw [hrb4]) (by rw [hrb4]; rfl))

set_option maxHeartbeats 400000 in
theorem enc_col0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} (hi : i < 4) (hrowPtr : rowPtr = sp + BitVec.ofNat 64 (0x3250 + 0x800 * i))
    {hdr8 p0 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp0 : p0.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hx1 : rb.x1 = BitVec.ofNat 64 (i + 1))
    (hx19 : rb.x19 = sp + 0x0a30#64) (hx20 : rb.x20 = BitVec.ofNat 64 i)
    (hx21 : rb.x21 = pl.atomAddr keccakRcAtom.id) (hx24 : rb.x24 = sp + 0x69c8#64)
    (hx25 : rb.x25 = 0#64) (hx26 : rb.x26 = sp + 0x60c0#64)
    (hx27 : rb.x27 = 544#64) (hx28 : rb.x28 = 4#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i 1 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3bfc#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0#64) .full p0 ∗ ptsTo (sp + 0x0a40#64) .full p0 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3b9c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + 0x0a40#64) .full p0 ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx24 hx25 hx26 hx27 hx28 hx29
  cases hsp.symm; subst hx1 hx19 hx20 hx25 hx28
  refine enter_seg_block 0x3b9c hctx.code (encCol0PreAtom_sub pl) ?_
  sym_sample_seg encCol0PreAtom encCol0PreAtom_len encCol0PreAtom_norel encCol0PreAtom_align hsp16 to 0x2c
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3b9c 0x2c
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 1 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, by dsimp only; rw [hrowPtr]; exact rowPtr_eq hi, hx21, rfl, rfl, hx24, rfl, hx26, hx27, rfl, hx29⟩
  exact step_col_bounce (onExit := onExit) (post := post) hpl hctx hsp16 hspBnd hrowBnd hhdr hp0 0x3bc8 0x3be0 0x3bf8 0x0a40 0 (by decide) (by decide)
    hpl.ven_3bc8 enc_rel_3bc8 enc_w0_3bc8 hpl.ven_3be0 enc_rel_3be0 enc_w0_3be0 hpl.ven_3bf8 enc_rel_3bf8 enc_w0_3bf8
    (prove_mid5 0x3bcc encCol0MidAtom encCol0MidAtom_len encCol0MidAtom_norel encCol0MidAtom_align encCol0MidAtom_sub pl hctx hsp16)
    (prove_fin5 0x3be4 encCol0FinAtom encCol0FinAtom_len encCol0FinAtom_norel encCol0FinAtom_align encCol0FinAtom_sub pl hctx hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont

set_option maxHeartbeats 400000 in
theorem enc_col1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p1 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp1 : p1.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : EncColKeepRegs pl sp fp rowPtr i 1 rb)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i 2 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c58#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x200#64) .full p1 ∗ ptsTo (sp + 0x0c40#64) .full p1 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3bfc#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + 0x0c40#64) .full p1 ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0x200#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h20.symm; subst h19 h22 h23 h25 h28
  refine enter_seg_block 0x3bfc hctx.code (encCol1BrAtom_sub pl) ?_
  sym_sample_seg encCol1BrAtom encCol1BrAtom_len encCol1BrAtom_norel encCol1BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg encCol1BrAtom encCol1BrAtom_len encCol1BrAtom_norel encCol1BrAtom_align hsp16 to 0x28
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3bfc 0x28
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 2 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, rfl, h21, rfl, rfl, h24, rfl, h26, h27, rfl, h29⟩
  exact step_col_bounce (onExit := onExit) (post := post) hpl hctx hsp16 hspBnd hrowBnd hhdr hp1 0x3c24 0x3c3c 0x3c54 0x0c40 0x200 (by decide) (by decide)
    hpl.ven_3c24 enc_rel_3c24 enc_w0_3c24 hpl.ven_3c3c enc_rel_3c3c enc_w0_3c3c hpl.ven_3c54 enc_rel_3c54 enc_w0_3c54
    (prove_mid5 0x3c28 encCol1MidAtom encCol1MidAtom_len encCol1MidAtom_norel encCol1MidAtom_align encCol1MidAtom_sub pl hctx hsp16)
    (prove_fin5 0x3c40 encCol1FinAtom encCol1FinAtom_len encCol1FinAtom_norel encCol1FinAtom_align encCol1FinAtom_sub pl hctx hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont

set_option maxHeartbeats 400000 in
theorem enc_col2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p2 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp2 : p2.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : EncColKeepRegs pl sp fp rowPtr i 2 rb)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i 3 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3cbc#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x400#64) .full p2 ∗ ptsTo (sp + 0x0e40#64) .full p2 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ ptsToUninit (sp + 0x1240#64) 8 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c58#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x1240#64) 8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
         ptsTo (sp + 0x0e40#64) .full p2 ∗ ptsTo (sp + 0x70e0#64) .full hdr8 ∗
         ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0x400#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h20.symm; subst h19 h22 h23 h25 h28
  refine enter_seg_block 0x3c58 hctx.code (encCol2BrAtom_sub pl) ?_
  sym_sample_seg encCol2BrAtom encCol2BrAtom_len encCol2BrAtom_norel encCol2BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg encCol2BrAtom encCol2BrAtom_len encCol2BrAtom_norel encCol2BrAtom_align hsp16 to 0x30
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3c58 0x30; flat_sp; uninit_sp8 sp [0x1240]
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, rfl, h21, rfl, rfl, h24, rfl, h26, h27, rfl, h29⟩
  refine Carbon.Reaches.mono_pre ?_
    (step_col_bounce (onExit := onExit) (post := post) hpl hctx hsp16 hspBnd hrowBnd hhdr hp2 0x3c88 0x3ca0 0x3cb8 0x0e40 0x400 (by decide) (by decide)
      hpl.ven_3c88 enc_rel_3c88 enc_w0_3c88 hpl.ven_3ca0 enc_rel_3ca0 enc_w0_3ca0 hpl.ven_3cb8 enc_rel_3cb8 enc_w0_3cb8
      (prove_mid5 0x3c8c encCol2MidAtom encCol2MidAtom_len encCol2MidAtom_norel encCol2MidAtom_align encCol2MidAtom_sub pl hctx hsp16)
      (prove_fin5 0x3ca4 encCol2FinAtom encCol2FinAtom_len encCol2FinAtom_norel encCol2FinAtom_align encCol2FinAtom_sub pl hctx hsp16)
      hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont)
  sep_perm

set_option maxHeartbeats 400000 in
theorem enc_col3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p3 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp3 : p3.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : EncColKeepRegs pl sp fp rowPtr i 3 rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x21 = pl.atomAddr keccakRcAtom.id → rb'.x24 = sp + 0x69c8#64 →
      rb'.x26 = sp + 0x60c0#64 → rb'.x27 = 544#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x600#64) .full p3 ∗ ptsTo (sp + 0x1040#64) .full p3 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3cbc#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + 0x1040#64) .full p3 ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0x600#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h20.symm; subst h19 h22 h23 h25 h28
  refine enter_seg_block 0x3cbc hctx.code (encCol3BrAtom_sub pl) ?_
  sym_sample_seg encCol3BrAtom encCol3BrAtom_len encCol3BrAtom_norel encCol3BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg encCol3BrAtom encCol3BrAtom_len encCol3BrAtom_norel encCol3BrAtom_align hsp16 to 0x20
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3cbc 0x20
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, rfl, h21, rfl, rfl, h24, rfl, h26, h27, rfl, h29⟩
  refine step_col_bounce (onExit := onExit) (post := post) hpl hctx hsp16 hspBnd hrowBnd hhdr hp3 0x3cdc 0x3cf4 0x3d0c 0x1040 0x600 (by decide) (by decide)
    hpl.ven_3cdc enc_rel_3cdc enc_w0_3cdc hpl.ven_3cf4 enc_rel_3cf4 enc_w0_3cf4 hpl.ven_3d0c enc_rel_3d0c enc_w0_3d0c
    (prove_mid5 0x3ce0 encCol3MidAtom encCol3MidAtom_len encCol3MidAtom_norel encCol3MidAtom_align encCol3MidAtom_sub pl hctx hsp16)
    (prove_fin5 0x3cf8 encCol3FinAtom encCol3FinAtom_len encCol3FinAtom_norel encCol3FinAtom_align encCol3FinAtom_sub pl hctx hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) fun rb5 hk5 => ?_
  rcases hk5 with ⟨hs5, h19_5, _, h21_5, h22_5, _, h24_5, _, h26_5, h27_5, _, h29_5⟩
  rcases rb5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv5⟩
  rcases sv5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at *; cases hs5.symm; subst h22_5
  refine enter_seg_block 0x3d10 hctx.code (encCol3JmpAtom_sub pl) ?_
  sym_sample_seg encCol3JmpAtom encCol3JmpAtom_len encCol3JmpAtom_norel encCol3JmpAtom_align hsp16 to 0x04
  sym_step
  refine bind_regs_code fun rbJ hrbJ => ?_
  exit_seg_back 0x3d10 0x3544
  exact hcont rbJ (by rw [hrbJ]) (by rw [hrbJ]) (by rw [hrbJ]; exact h19_5)
    (by rw [hrbJ]; exact h21_5) (by rw [hrbJ]; exact h24_5) (by rw [hrbJ]; exact h26_5)
    (by rw [hrbJ]; exact h27_5) (by rw [hrbJ]; exact h29_5)

/-! ## 4. Full Per-Row Shift + Copy + Scratch-Restore Stepper (`+0x3780 -> +0x07cc`) -/

set_option maxHeartbeats 400000 in
theorem enc_row_copy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i extra : Nat} (hi : i < 4) {h0 h1 h2 h3 : List (BitVec 16)}
    (hinv : RowClampedInv rho i extra 256 256 256 256 h0 h1 h2 h3)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hps : EncPostSqueezeRegsLocal pl sp fp i rb)
    (hcont : ∀ (rb' : MachineRegs) (p0 p1 p2 p3 : List (BitVec 8)),
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x21 = pl.atomAddr keccakRcAtom.id → rb'.x24 = sp + 0x69c8#64 →
      rb'.x26 = sp + 0x60c0#64 → rb'.x27 = 544#64 → rb'.x29 = fp →
      EncSamplePolyOk rho i 0 p0 → EncSamplePolyOk rho i 1 p1 →
      EncSamplePolyOk rho i 2 p2 → EncSamplePolyOk rho i 3 p3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full p0 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full p1 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full p2 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full p3 ∗
           ptsToUninit (sp + 0x60c0#64) 32 ∗ ptsToUninit (sp + 0x0a30#64) 2176 ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗ ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
      (ctx ∗ (regsOwn rb ∗
        (encRowConsts sp dqE8 rho ∗ cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
         slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x68c0#64) 672 ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) post := by
  have hok0 := sampleMatrixPoly_of_clamped256 hrho hi (j := 0) (by decide) hinv.1
  have hok1 := sampleMatrixPoly_of_clamped256 hrho hi (j := 1) (by decide) hinv.2.1
  have hok2 := sampleMatrixPoly_of_clamped256 hrho hi (j := 2) (by decide) hinv.2.2.1
  have hok3 := sampleMatrixPoly_of_clamped256 hrho hi (j := 3) (by decide) hinv.2.2.2
  rw [← Carbon.sepConj_assoc (cnts4 (sp + 0x60c0#64) 256 256 256 256) (slots4 (sp + 0x0a30#64) h0 h1 h2 h3),
      Carbon.sepConj_comm (cnts4 (sp + 0x60c0#64) 256 256 256 256) (slots4 (sp + 0x0a30#64) h0 h1 h2 h3),
      Carbon.sepConj_assoc]
  refine enc_shift_ok hctx hsp16 hinv.1.1.1 hinv.2.1.1.1 hinv.2.2.1.1.1 hinv.2.2.2.1.1 hps
    fun rbS hspS hx1S hx19S hx20S hx21S hx24S hx25S hx26S hx27S hx28S hx29S => ?_
  rw [cnts4_60c0_eq sp 256 256 256 256]; flat_sp
  uninit_sp8 sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]
  pull_sp_group sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]
  rw [show (ptsToUninit (sp + 0x60c0#64) 8 ∗ (ptsToUninit (sp + 0x60c8#64) 8 ∗
      (ptsToUninit (sp + 0x60d0#64) 8 ∗ ptsToUninit (sp + 0x60d8#64) 8))) =
      ptsToUninit (sp + 0x60c0#64) 32 by
    symm
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x60c0 8,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x60c8 8,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x60d0 8]]
  let rowPtr := sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)
  have hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64 := by
    dsimp only [rowPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hr0 : sp + BitVec.ofNat 64 (0x3250 + 0x800 * i) = rowPtr + 0#64 := (BitVec.add_zero _).symm
  have hr1 : sp + BitVec.ofNat 64 (0x3450 + 0x800 * i) = rowPtr + 0x200#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr2 : sp + BitVec.ofNat 64 (0x3650 + 0x800 * i) = rowPtr + 0x400#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr3 : sp + BitVec.ofNat 64 (0x3850 + 0x800 * i) = rowPtr + 0x600#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have h68c0 : ptsToUninit (sp + 0x68c0#64) 672 =
      (ptsToUninit (sp + 0x68c0#64) 520 ∗ ptsToUninit (sp + 0x6ac8#64) 152) := by
    rw [show (672 : Nat) = 520 + 152 from rfl, Carbon.ptsToUninit_add (by decide),
        Carbon.atomAddr_add_off_add sp 0x68c0 520]
  have h70e0 : ptsToUninit (sp + 0x70e0#64) 2016 =
      (ptsToUninit (sp + 0x70e0#64) 8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
        ptsToUninit (sp + 0x72e8#64) 1496) := by
    rw [show (2016 : Nat) = 8 + (512 + 1496) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x70e0 8,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x70e8 512]
  rw [hr0, hr1, hr2, hr3, h68c0, h70e0]; flat_sp; pull_sp sp [0x70e0]
  refine reaches_materialize_uninit fun hdr8 hhdr8 => ?_
  pull_sp rowPtr [0]; pull_sp sp [0x70e8, 0x0a40, 0x70e0, 0x68c0]
  refine enc_col0_ok hpl hctx hsp16 hspBnd hrowBnd hi rfl hhdr8 hok0.1
    hspS hx1S hx19S hx20S hx21S hx24S hx25S hx26S hx27S hx28S hx29S fun rbC0 hkC0 => ?_
  pull_sp rowPtr [0x200]; pull_sp sp [0x70e8, 0x0c40, 0x70e0, 0x68c0]
  refine enc_col1_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok1.1 hkC0 fun rbC1 hkC1 => ?_
  pull_sp rowPtr [0x400]; pull_sp sp [0x1240, 0x70e8, 0x0e40, 0x70e0, 0x68c0]
  refine enc_col2_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok2.1 hkC1 fun rbC2 hkC2 => ?_
  pull_sp rowPtr [0x600]; pull_sp sp [0x70e8, 0x1040, 0x70e0, 0x68c0]
  refine enc_col3_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok3.1 hkC2
    fun rbOut hspOut hx1Out hx19Out hx21Out hx24Out hx26Out hx27Out hx29Out => ?_
  flat_sp
  pull_sp sp [0x0a40]; refine bupd_uninit_at_tail hok0.1 rfl ?_
  pull_sp sp [0x0c40]; refine bupd_uninit_at_tail hok1.1 rfl ?_
  pull_sp sp [0x0e40]; refine bupd_uninit_at_tail hok2.1 rfl ?_
  pull_sp sp [0x1040]; refine bupd_uninit_at_tail hok3.1 rfl ?_
  pull_sp sp [0x70e0]; refine bupd_uninit_at_tail hhdr8 rfl ?_
  pull_sp_group sp [0x0a30, 0x0a40, 0x0c40, 0x0e40, 0x1040, 0x1240, 0x1248]
  rw [show (ptsToUninit (sp + 0x0a30#64) 16 ∗
      (ptsToUninit (sp + 0x0a40#64) 512 ∗ (ptsToUninit (sp + 0x0c40#64) 512 ∗
        (ptsToUninit (sp + 0x0e40#64) 512 ∗ (ptsToUninit (sp + 0x1040#64) 512 ∗
          (ptsToUninit (sp + 0x1240#64) 8 ∗ ptsToUninit (sp + 0x1248#64) 104)))))) =
      ptsToUninit (sp + 0x0a30#64) 2176 by
    symm
    rw [show (2176 : Nat) = 16 + (512 + (512 + (512 + (512 + (8 + 104))))) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x0a30 16,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x0a40 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x0c40 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x0e40 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1040 512,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x1240 8]]
  pull_sp_group sp [0x68c0, 0x6ac8]; rw [← h68c0]
  pull_sp_group sp [0x70e0, 0x70e8, 0x72e8]; rw [← h70e0]
  rw [← hr0, ← hr1, ← hr2, ← hr3]
  refine Carbon.Reaches.mono_pre ?_
    (hcont rbOut _ _ _ _ hspOut hx1Out hx19Out hx21Out hx24Out hx26Out hx27Out hx29Out
      hok0 hok1 hok2 hok3)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa
