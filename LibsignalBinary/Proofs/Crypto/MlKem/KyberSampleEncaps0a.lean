/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Encaps `SampleNTT` Placement, Row Frame, & Setup (`KyberSampleEncaps0a`)

Defines `KyberSampleEncapsPlacement`, `EncapsSampleCtx`, the 4-row constant and `133`-slot
scratch-spill layout (`encRowConsts`, `encRowScratchUninit`), and proves the `+0x072c -> +0x07e4`
setup block (`enc_setup_ok`) and `+0x07cc` row-loop header dispatch (`enc_row_hdr_lt4`,
`enc_row_hdr_eq4`) of `neon::kyber_encapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a

open Arm64 (word128OfBytesLE leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  cst16_off2550Atom cst16_off2560Atom cst16_off2570Atom cst16_off2580Atom cst16_off2590Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64 pack2x64)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (getLsbD_0xffffffffffffffff_128)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs dup2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberEncapsRodataCtx
  cst16_off2550_word128 cst16_off2560_word128 cst16_off2570_word128
  cst16_off2580_word128 cst16_off2590_word128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  bv64_aligned16_orr_11 ptsToUninit_eq_uninit8Range ptsToUninit_eq_uninit16Range
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  ptsTo_split32_16_16 word128OfBytesLE_take16 word128OfBytesLE_drop16
  enter_seg_block exit_seg_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq
)

/-! ## 1. Placement & Persistent Code/Rodata Context Hypotheses -/

/-- Symbol bindings and `veneerAt = none` facts for the 15 `memset`/`memcpy` calls in
    `kyberEncapsNeonAtom` `+0x072c..+0x3d34`. -/
structure KyberSampleEncapsPlacement (pl : LinkPlacement) : Prop where
  sym_memset : pl.symAddr "memset" = pl.atomAddr VerifiedLibraries.MuslRust.memsetAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr VerifiedLibraries.MuslRust.memcpyAtom.id := by decide
  ven_0800 : pl.veneerAt kyberEncapsNeonAtom.id 0x0800 = none := by decide
  ven_0fb0 : pl.veneerAt kyberEncapsNeonAtom.id 0x0fb0 = none := by decide
  ven_3bc8 : pl.veneerAt kyberEncapsNeonAtom.id 0x3bc8 = none := by decide
  ven_3be0 : pl.veneerAt kyberEncapsNeonAtom.id 0x3be0 = none := by decide
  ven_3bf8 : pl.veneerAt kyberEncapsNeonAtom.id 0x3bf8 = none := by decide
  ven_3c24 : pl.veneerAt kyberEncapsNeonAtom.id 0x3c24 = none := by decide
  ven_3c3c : pl.veneerAt kyberEncapsNeonAtom.id 0x3c3c = none := by decide
  ven_3c54 : pl.veneerAt kyberEncapsNeonAtom.id 0x3c54 = none := by decide
  ven_3c88 : pl.veneerAt kyberEncapsNeonAtom.id 0x3c88 = none := by decide
  ven_3ca0 : pl.veneerAt kyberEncapsNeonAtom.id 0x3ca0 = none := by decide
  ven_3cb8 : pl.veneerAt kyberEncapsNeonAtom.id 0x3cb8 = none := by decide
  ven_3cdc : pl.veneerAt kyberEncapsNeonAtom.id 0x3cdc = none := by decide
  ven_3cf4 : pl.veneerAt kyberEncapsNeonAtom.id 0x3cf4 = none := by decide
  ven_3d0c : pl.veneerAt kyberEncapsNeonAtom.id 0x3d0c = none := by decide
  ven_3d30 : pl.veneerAt kyberEncapsNeonAtom.id 0x3d30 = none := by decide

/-- Persistent code and `.rodata` entailments needed across `kyberEncapsNeonAtom` `+0x072c..+0x3d34`. -/
structure EncapsSampleCtx (pl : LinkPlacement) (ctx : SepProp) : Prop where
  code : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl
  rodata : ctx ⊢ KyberEncapsRodataCtx pl
  memset : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memsetAtom pl
  memcpy : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl

theorem EncapsSampleCtx.keccakRc {pl : LinkPlacement} {ctx : SepProp}
    (h : EncapsSampleCtx pl ctx) :
    ctx ⊢ RODataAtomLoaded keccakRcAtom pl := by
  refine AtomSep.Entails.trans h.rodata ?_
  unfold KyberEncapsRodataCtx
  exact AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _)

/-! ## 2. Row-Loop Register Invariant, Read-Only Constants, & `133`-Slot Scratch Spill Pool -/

/-- Live GPR invariant at `+0x07e4` (`ROW_BODY` entry) for row `i < 4`. -/
@[expose] def EncRowRegs (pl : LinkPlacement) (sp fp : BitVec 64) (i : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧
  rb.x1 = BitVec.ofNat 64 i ∧
  rb.x19 = sp + 0x0a30#64 ∧
  rb.x21 = pl.atomAddr keccakRcAtom.id ∧
  rb.x22 = sp + 0x68c0#64 ∧
  rb.x23 = (sp + 0x68c0#64) + 11#64 ∧
  rb.x24 = sp + 0x69c8#64 ∧
  rb.x25 = 256#64 ∧
  rb.x26 = sp + 0x60c0#64 ∧
  rb.x27 = 544#64 ∧
  rb.x29 = fp

/-- Read-only stack constants & `rho` lane duplicates initialized by `SETUP` (`+0x072c..+0x07cc`)
    and preserved across all 4 outer rows `i = 0, 1, 2, 3`. -/
@[expose] def encRowConsts (sp : BitVec 64) (dqE8 : Dfrac) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x090#64) .full (leBytes128 0x00000000000000040000000000000000#128) ∗
  ptsTo (sp + 0x0a0#64) .full (leBytes128 0x000000000000000000000000001f0300#128) ∗
  ptsTo (sp + 0x0b0#64) .full (leBytes128 0x000000000000000000000000001f0200#128) ∗
  ptsTo (sp + 0x0c0#64) .full (leBytes128 0x000000000000000000000000001f0100#128) ∗
  ptsTo (sp + 0x0d8#64) .full (leBytes64 ((sp + 0x68c0#64) + 11#64)) ∗
  ptsTo (sp + 0x0e0#64) .full (leBytes64 ((sp + 0x70e0#64) + 11#64)) ∗
  ptsTo (sp + 0x0e8#64) dqE8 (leBytes64 (sp + 0x71e8#64)) ∗
  ptsTo (sp + 0x110#64) .full (leBytes128 0xffffffffffffffffffffffffff0000ff#128) ∗
  ptsTo (sp + 0x120#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x130#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩))) ∗
  ptsTo (sp + 0x140#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x150#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩)))

/-- The `133` `16`-byte SIMD spill slots (`0x0f0..0x100`, `0x160..0x7d0`, `0x7f0`, `0x810..0x9a0`)
    used as per-row scratch space inside `neon::kyber_encapsulate`'s `SampleNTT` loop. -/
@[expose] def encRowScratchUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x0f0#64) 16 ∗ ptsToUninit (sp + 0x100#64) 16 ∗ ptsToUninit (sp + 0x160#64) 16 ∗
  ptsToUninit (sp + 0x170#64) 16 ∗ ptsToUninit (sp + 0x180#64) 16 ∗ ptsToUninit (sp + 0x190#64) 16 ∗
  ptsToUninit (sp + 0x1a0#64) 16 ∗ ptsToUninit (sp + 0x1b0#64) 16 ∗ ptsToUninit (sp + 0x1c0#64) 16 ∗
  ptsToUninit (sp + 0x1d0#64) 16 ∗ ptsToUninit (sp + 0x1e0#64) 16 ∗ ptsToUninit (sp + 0x1f0#64) 16 ∗
  ptsToUninit (sp + 0x200#64) 16 ∗ ptsToUninit (sp + 0x210#64) 16 ∗ ptsToUninit (sp + 0x220#64) 16 ∗
  ptsToUninit (sp + 0x230#64) 16 ∗ ptsToUninit (sp + 0x240#64) 16 ∗ ptsToUninit (sp + 0x250#64) 16 ∗
  ptsToUninit (sp + 0x260#64) 16 ∗ ptsToUninit (sp + 0x270#64) 16 ∗ ptsToUninit (sp + 0x280#64) 16 ∗
  ptsToUninit (sp + 0x290#64) 16 ∗ ptsToUninit (sp + 0x2a0#64) 16 ∗ ptsToUninit (sp + 0x2b0#64) 16 ∗
  ptsToUninit (sp + 0x2c0#64) 16 ∗ ptsToUninit (sp + 0x2d0#64) 16 ∗ ptsToUninit (sp + 0x2e0#64) 16 ∗
  ptsToUninit (sp + 0x2f0#64) 16 ∗ ptsToUninit (sp + 0x300#64) 16 ∗ ptsToUninit (sp + 0x310#64) 16 ∗
  ptsToUninit (sp + 0x320#64) 16 ∗ ptsToUninit (sp + 0x330#64) 16 ∗ ptsToUninit (sp + 0x340#64) 16 ∗
  ptsToUninit (sp + 0x350#64) 16 ∗ ptsToUninit (sp + 0x360#64) 16 ∗ ptsToUninit (sp + 0x370#64) 16 ∗
  ptsToUninit (sp + 0x380#64) 16 ∗ ptsToUninit (sp + 0x390#64) 16 ∗ ptsToUninit (sp + 0x3a0#64) 16 ∗
  ptsToUninit (sp + 0x3b0#64) 16 ∗ ptsToUninit (sp + 0x3c0#64) 16 ∗ ptsToUninit (sp + 0x3d0#64) 16 ∗
  ptsToUninit (sp + 0x3e0#64) 16 ∗ ptsToUninit (sp + 0x3f0#64) 16 ∗ ptsToUninit (sp + 0x400#64) 16 ∗
  ptsToUninit (sp + 0x410#64) 16 ∗ ptsToUninit (sp + 0x420#64) 16 ∗ ptsToUninit (sp + 0x430#64) 16 ∗
  ptsToUninit (sp + 0x440#64) 16 ∗ ptsToUninit (sp + 0x450#64) 16 ∗ ptsToUninit (sp + 0x460#64) 16 ∗
  ptsToUninit (sp + 0x470#64) 16 ∗ ptsToUninit (sp + 0x480#64) 16 ∗ ptsToUninit (sp + 0x490#64) 16 ∗
  ptsToUninit (sp + 0x4a0#64) 16 ∗ ptsToUninit (sp + 0x4b0#64) 16 ∗ ptsToUninit (sp + 0x4c0#64) 16 ∗
  ptsToUninit (sp + 0x4d0#64) 16 ∗ ptsToUninit (sp + 0x4e0#64) 16 ∗ ptsToUninit (sp + 0x4f0#64) 16 ∗
  ptsToUninit (sp + 0x500#64) 16 ∗ ptsToUninit (sp + 0x510#64) 16 ∗ ptsToUninit (sp + 0x520#64) 16 ∗
  ptsToUninit (sp + 0x530#64) 16 ∗ ptsToUninit (sp + 0x540#64) 16 ∗ ptsToUninit (sp + 0x550#64) 16 ∗
  ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 16 ∗ ptsToUninit (sp + 0x580#64) 16 ∗
  ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗
  ptsToUninit (sp + 0x5c0#64) 16 ∗ ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5e0#64) 16 ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗ ptsToUninit (sp + 0x600#64) 16 ∗ ptsToUninit (sp + 0x610#64) 16 ∗
  ptsToUninit (sp + 0x620#64) 16 ∗ ptsToUninit (sp + 0x630#64) 16 ∗ ptsToUninit (sp + 0x640#64) 16 ∗
  ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗
  ptsToUninit (sp + 0x680#64) 16 ∗ ptsToUninit (sp + 0x690#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗
  ptsToUninit (sp + 0x6b0#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗ ptsToUninit (sp + 0x6d0#64) 16 ∗
  ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗
  ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗
  ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗
  ptsToUninit (sp + 0x770#64) 16 ∗ ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ ptsToUninit (sp + 0x7c0#64) 16 ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x7f0#64) 16 ∗ ptsToUninit (sp + 0x810#64) 16 ∗
  ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x840#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ ptsToUninit (sp + 0x870#64) 16 ∗
  ptsToUninit (sp + 0x880#64) 16 ∗ ptsToUninit (sp + 0x890#64) 16 ∗ ptsToUninit (sp + 0x8a0#64) 16 ∗
  ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗ ptsToUninit (sp + 0x8d0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗ ptsToUninit (sp + 0x920#64) 16 ∗ ptsToUninit (sp + 0x930#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16 ∗ ptsToUninit (sp + 0x950#64) 16 ∗ ptsToUninit (sp + 0x960#64) 16 ∗
  ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16 ∗ ptsToUninit (sp + 0x990#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16

/-- Contiguous uninitialized low-stack scratch ranges (`0x090..0x0d0`, `0x0d8..0x0e8`,
    `0x0f0..0x7e0`, `0x7f0..0x800`, `0x810..0x9b0`) owned by `SampleNTT` in `kyber_encapsulate`. -/
@[expose] def encLowScratchRanges (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x090#64) 0x40 ∗
  ptsToUninit (sp + 0x0d8#64) 0x10 ∗
  ptsToUninit (sp + 0x0f0#64) 0x6f0 ∗
  ptsToUninit (sp + 0x7f0#64) 0x10 ∗
  ptsToUninit (sp + 0x810#64) 0x1a0

theorem encLowScratchRanges_split (sp : BitVec 64) :
    encLowScratchRanges sp =
      (ptsToUninit (sp + 0x090#64) 16 ∗
       ptsToUninit (sp + 0x0a0#64) 16 ∗
       ptsToUninit (sp + 0x0b0#64) 16 ∗
       ptsToUninit (sp + 0x0c0#64) 16 ∗
       ptsToUninit (sp + 0x0d8#64) 8 ∗
       ptsToUninit (sp + 0x0e0#64) 8 ∗
       ptsToUninit (sp + 0x110#64) 16 ∗
       ptsToUninit (sp + 0x120#64) 16 ∗
       ptsToUninit (sp + 0x130#64) 16 ∗
       ptsToUninit (sp + 0x140#64) 16 ∗
       ptsToUninit (sp + 0x150#64) 16 ∗
       encRowScratchUninit sp) := by
  unfold encLowScratchRanges
  have h090 := ptsToUninit_eq_uninit16Range (sp := sp) 0x090 4 (by decide)
  have h0d8 := ptsToUninit_eq_uninit8Range (sp := sp) 0x0d8 2 (by decide)
  have h0f0_a : ptsToUninit (sp + 0x0f0#64) 0x6f0 =
      (ptsToUninit (sp + 0x0f0#64) 0x70 ∗ ptsToUninit (sp + 0x160#64) 0x680) := by
    rw [show (0x6f0 : Nat) = 0x70 + 0x680 from rfl,
        AtomSep.ptsToUninit_add (by decide),
        AtomSep.atomAddr_add_off_add sp 0x0f0 0x70]
  have h0f0 := ptsToUninit_eq_uninit16Range (sp := sp) 0x0f0 7 (by decide)
  have h160 := ptsToUninit_eq_uninit16Range (sp := sp) 0x160 104 (by decide)
  have h810 := ptsToUninit_eq_uninit16Range (sp := sp) 0x810 26 (by decide)
  rw [h090, h0d8, h0f0_a, h0f0, h160, h810]
  unfold encRowScratchUninit
  -- Reassociate the 7 slots `0x0f0..0x150` so `0x0f0, 0x100` join `encRowScratchUninit`:
  dsimp only [KyberSampleStep0.uninit16Range, KyberSampleStep0.uninit8Range]
  simp only [AtomSep.sepConj_assoc]
  -- Move `0x0f0` and `0x100` past `0x110..0x150` (7 atoms total -> instant `sep_perm`? Wait: this is `=`, use `AtomSep.Entails.antisymm`!)
  apply AtomSep.Entails.antisymm
  · refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))))
    -- Now only `0x0f0, 0x100, 0x110, 0x120, 0x130, 0x140, 0x150` and `(0x160..)` tail!
    let tailRest :=
      ptsToUninit (sp + BitVec.ofNat 64 (0x160 + 0)) 16
    sep_perm
  · refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))))
    sep_perm

/-! ## 3. Row-Loop Header (`+0x07cc`) Sub-Atom & Dispatch (`i < 4` vs `i = 4`) -/

@[expose] def encRowHdrAtom : CodeAtom :=
  subAtom 1100 (slice_atom_bytes% kyberEncapsNeonAtom 0x07cc 0x18)
theorem encRowHdrAtom_len : encRowHdrAtom.bytes.length = 0x18 := by decide +kernel
theorem encRowHdrAtom_norel : encRowHdrAtom.relocs = [] := rfl
theorem encRowHdrAtom_align : Nat.max encRowHdrAtom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encRowHdrAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encRowHdrAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)) := by
  rw [show encRowHdrAtom = subAtom 1100 encRowHdrAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x07cc) (len := 0x18)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

theorem enc_row_hdr_lt4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat} (hi : i < 4)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx1 : rb.x1 = BitVec.ofNat 64 i)
    (hx19 : rb.x19 = sp + 0x0a30#64) (hx21 : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hx24 : rb.x24 = sp + 0x69c8#64) (hx26 : rb.x26 = sp + 0x60c0#64)
    (hx27 : rb.x27 = 544#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs, EncRowRegs pl sp fp i rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07e4#64)
        (ctx ∗ (regsOwn rb' ∗ (encRowConsts sp dqE8 rho ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
      (ctx ∗ (regsOwn rb ∗ (encRowConsts sp dqE8 rho ∗ R))) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  dsimp only at hrb_sp hx1 hx19 hx21 hx24 hx26 hx27 hx29
  cases hrb_sp.symm
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  refine enter_seg_block 0x07cc hctx.code (encRowHdrAtom_sub pl) ?_
  unfold encRowConsts
  simp only [AtomSep.sepConj_assoc]
  sym_sample_seg encRowHdrAtom encRowHdrAtom_len encRowHdrAtom_norel encRowHdrAtom_align hsp16 to 0x14
  sym_branch heq4
  · exfalso
    rw [hx1] at heq4
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      exact Bool.noConfusion heq4
  · refine bind_regs_code fun rb' hrb' => ?_
    refine exit_seg_block 0x07cc 0x18 ?_
    refine AtomSep.Reaches.mono_pre ?_
      (hcont rb' ⟨by rw [hrb'], by rw [hrb']; exact hx1, by rw [hrb']; exact hx19,
        by rw [hrb']; exact hx21, by rw [hrb'], by rw [hrb']; dsimp only; bv_omega,
        by rw [hrb']; exact hx24, by rw [hrb']; rfl, by rw [hrb']; exact hx26,
        by rw [hrb']; exact hx27, by rw [hrb']; exact hx29⟩)
    unfold encRowConsts; sep_perm

theorem enc_row_hdr_eq4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dqE8 : Dfrac} {rho : List (BitVec 8)}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx1 : rb.x1 = 4#64)
    (hx24 : rb.x24 = sp + 0x69c8#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x22 = sp + 0x68c0#64 → rb'.x24 = sp + 0x69c8#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3d18#64)
        (ctx ∗ (regsOwn rb' ∗ (encRowConsts sp dqE8 rho ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
      (ctx ∗ (regsOwn rb ∗ (encRowConsts sp dqE8 rho ∗ R))) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  dsimp only at hrb_sp hx1 hx24 hx29
  cases hrb_sp.symm; subst hx1
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  refine enter_seg_block 0x07cc hctx.code (encRowHdrAtom_sub pl) ?_
  unfold encRowConsts
  simp only [AtomSep.sepConj_assoc]
  sym_sample_seg encRowHdrAtom encRowHdrAtom_len encRowHdrAtom_norel encRowHdrAtom_align hsp16 to 0x14
  sym_branch heq4
  refine bind_regs_code fun rb' hrb' => ?_
  refine exit_seg_block 0x07cc 0x354c ?_
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rb' (by rw [hrb']) (by rw [hrb']) (by rw [hrb']; exact hx24) (by rw [hrb']; exact hx29))
  unfold encRowConsts; sep_perm

/-! ## 4. Initial `SETUP` Block (`+0x072c -> +0x07e4`, `i = 0`) -/

@[expose] def encSetupAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 1129 }
    align := 4
    bytes := slice_atom_bytes% kyberEncapsNeonAtom 0x072c 0xb8
    relocs := [
      { offset := 0x2c, kind := .adrpHi21, target := .atom cst16_off2550Atom.id 0, addend := 0 },
      { offset := 0x34, kind := .adrpHi21, target := .atom cst16_off2560Atom.id 0, addend := 0 },
      { offset := 0x4c, kind := .adrpHi21, target := .atom keccakRcAtom.id 0, addend := 0 },
      { offset := 0x50, kind := .addLo12, target := .atom keccakRcAtom.id 0, addend := 0 },
      { offset := 0x64, kind := .ldst128Lo12, target := .atom cst16_off2550Atom.id 0, addend := 0 },
      { offset := 0x68, kind := .adrpHi21, target := .atom cst16_off2570Atom.id 0, addend := 0 },
      { offset := 0x74, kind := .ldst128Lo12, target := .atom cst16_off2560Atom.id 0, addend := 0 },
      { offset := 0x78, kind := .adrpHi21, target := .atom cst16_off2590Atom.id 0, addend := 0 },
      { offset := 0x80, kind := .ldst128Lo12, target := .atom cst16_off2570Atom.id 0, addend := 0 },
      { offset := 0x84, kind := .adrpHi21, target := .atom cst16_off2580Atom.id 0, addend := 0 },
      { offset := 0x8c, kind := .ldst128Lo12, target := .atom cst16_off2580Atom.id 0, addend := 0 },
      { offset := 0x94, kind := .ldst128Lo12, target := .atom cst16_off2590Atom.id 0, addend := 0 }
    ] }

theorem encSetupAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encSetupAtom 0x072c = true := by decide +kernel

private theorem rodata_setup_sub (pl : LinkPlacement) :
    let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encSetupAtom.id 0x072c
    KyberEncapsRodataCtx pl ⊢
      (RODataAtomLoaded keccakRcAtom plSub ∗
       RODataAtomLoaded cst16_off2550Atom plSub ∗
       RODataAtomLoaded cst16_off2560Atom plSub ∗
       RODataAtomLoaded cst16_off2570Atom plSub ∗
       RODataAtomLoaded cst16_off2580Atom plSub ∗
       RODataAtomLoaded cst16_off2590Atom plSub) := by
  intro plSub
  rw [roDataAtomLoaded_shiftAtomPl_eq (datom := keccakRcAtom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2550Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2560Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2570Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2580Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2590Atom)]
  unfold KyberEncapsRodataCtx
  -- Drop zetaAtom, cst16_off2540, and cst16_off25a0..cst8_off150:
  refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_elim_left _ _))))

theorem mapSimdLanes_getSimdLane64_0 (w : BitVec 128) :
    (Arm64.mapSimdLanes true 64 0#128 fun _ => Arm64.getSimdLane w 64 0) =
      dup2x64 (lane64 w ⟨0, by decide⟩) := by
  have hfold : (Arm64.mapSimdLanes true 64 0#128 fun _ => Arm64.getSimdLane w 64 0) =
      (List.range 2).foldl (fun acc j =>
        acc ||| (((Arm64.getSimdLane w 64 0) &&& 0xffffffffffffffff#128) <<< (j * 64))) 0#128 := by
    dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold]; dsimp only [List.range, List.range.loop, List.foldl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [Arm64.getSimdLane, show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl]
  simp only [dup2x64, pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, hk, decide_true, Bool.true_and, getLsbD_0xffffffffffffffff_128,
    Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero]
  by_cases hk64 : k < 64 <;> simp [hk64, show k - 64 < 64 by omega]

theorem mapSimdLanes_getSimdLane64_1 (w : BitVec 128) :
    (Arm64.mapSimdLanes true 64 0#128 fun _ => Arm64.getSimdLane w 64 1) =
      dup2x64 (lane64 w ⟨1, by decide⟩) := by
  have hfold : (Arm64.mapSimdLanes true 64 0#128 fun _ => Arm64.getSimdLane w 64 1) =
      (List.range 2).foldl (fun acc j =>
        acc ||| (((Arm64.getSimdLane w 64 1) &&& 0xffffffffffffffff#128) <<< (j * 64))) 0#128 := by
    dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold]; dsimp only [List.range, List.range.loop, List.foldl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [Arm64.getSimdLane, show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl]
  simp only [dup2x64, pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, hk, decide_true, Bool.true_and, getLsbD_0xffffffffffffffff_128,
    Nat.one_mul]
  by_cases hk64 : k < 64
  · simp [hk64, show 64 + k < 128 by omega]
  · simp [hk64, show k - 64 < 64 by omega, show 64 + (k - 64) < 128 by omega]

set_option maxHeartbeats 400000 in
theorem enc_setup_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp pkPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dqPk dqE8 : Dfrac} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x0a30#64)
    (hx20 : rb.x20 = pkPtr) (hx22 : rb.x22 = sp + 0x68c0#64)
    (hx24 : rb.x24 = sp + 0x69c8#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs, EncRowRegs pl sp fp 0 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07e4#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (pkPtr + 0x600#64) dqPk rho ∗
           encRowConsts sp dqE8 rho ∗
           encRowScratchUninit sp ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x072c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsTo (pkPtr + 0x600#64) dqPk rho ∗
         ptsTo (sp + 0x0e8#64) dqE8 (leBytes64 (sp + 0x71e8#64)) ∗
         encLowScratchRanges sp ∗ R))) post := by
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encSetupAtom.id 0x072c
  let setupCtx :=
    CodeAtomLoaded encSetupAtom plSub ∗
    RODataAtomLoaded keccakRcAtom plSub ∗
    RODataAtomLoaded cst16_off2550Atom plSub ∗
    RODataAtomLoaded cst16_off2560Atom plSub ∗
    RODataAtomLoaded cst16_off2570Atom plSub ∗
    RODataAtomLoaded cst16_off2580Atom plSub ∗
    RODataAtomLoaded cst16_off2590Atom plSub
  have hpers : ctx ⊢ (setupCtx ∗ ctx) := by
    have hc := AtomSep.extract_pers (AtomSep.Entails.trans hctx.code
      (codeAtomLoaded_subAtom encSetupAtom_ok))
    have hr := AtomSep.extract_pers (AtomSep.Entails.trans hctx.rodata (rodata_setup_sub pl))
    refine AtomSep.Entails.trans hc (AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hr) ?_)
    dsimp only [setupCtx]; simp only [AtomSep.sepConj_assoc]; exact AtomSep.Entails.refl _
  rw [encLowScratchRanges_split sp, ptsTo_split32_16_16 hrho,
      show (pkPtr + 0x600#64) + 16#64 = pkPtr + 0x610#64 by bv_omega]
  have h120_32 :
      (ptsToUninit (sp + 0x120#64) 16 ∗ ptsToUninit (sp + 0x130#64) 16) =
        ptsToUninit (sp + 0x120#64) 32 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, AtomSep.ptsToUninit_add (by decide),
        AtomSep.atomAddr_add_off_add sp 0x120 16]
  have h140_32 :
      (ptsToUninit (sp + 0x140#64) 16 ∗ ptsToUninit (sp + 0x150#64) 16) =
        ptsToUninit (sp + 0x140#64) 32 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, AtomSep.ptsToUninit_add (by decide),
        AtomSep.atomAddr_add_off_add sp 0x140 16]
  let RSetup :=
    ptsTo (sp + 0x0e8#64) dqE8 (leBytes64 (sp + 0x71e8#64)) ∗
    encRowScratchUninit sp ∗ R ∗ ctx
  have hpre :
      (ctx ∗ (regsOwn rb ∗
        ((ptsTo (pkPtr + 0x600#64) dqPk (rho.take 16) ∗
          ptsTo (pkPtr + 0x610#64) dqPk (rho.drop 16)) ∗
         ptsTo (sp + 0x0e8#64) dqE8 (leBytes64 (sp + 0x71e8#64)) ∗
         (ptsToUninit (sp + 0x090#64) 16 ∗
          ptsToUninit (sp + 0x0a0#64) 16 ∗
          ptsToUninit (sp + 0x0b0#64) 16 ∗
          ptsToUninit (sp + 0x0c0#64) 16 ∗
          ptsToUninit (sp + 0x0d8#64) 8 ∗
          ptsToUninit (sp + 0x0e0#64) 8 ∗
          ptsToUninit (sp + 0x110#64) 16 ∗
          ptsToUninit (sp + 0x120#64) 16 ∗
          ptsToUninit (sp + 0x130#64) 16 ∗
          ptsToUninit (sp + 0x140#64) 16 ∗
          ptsToUninit (sp + 0x150#64) 16 ∗
          encRowScratchUninit sp) ∗ R))) ⊢
      (setupCtx ∗ regsOwn rb ∗
        ptsTo (pkPtr + 0x600#64) dqPk (rho.take 16) ∗
        ptsTo (pkPtr + 0x610#64) dqPk (rho.drop 16) ∗
        ptsToUninit (sp + 0x090#64) 16 ∗
        ptsToUninit (sp + 0x0a0#64) 16 ∗
        ptsToUninit (sp + 0x0b0#64) 16 ∗
        ptsToUninit (sp + 0x0c0#64) 16 ∗
        ptsToUninit (sp + 0x0d8#64) 8 ∗
        ptsToUninit (sp + 0x0e0#64) 8 ∗
        ptsToUninit (sp + 0x110#64) 16 ∗
        ptsToUninit (sp + 0x120#64) 32 ∗
        ptsToUninit (sp + 0x140#64) 32 ∗ RSetup) := by
    rw [← AtomSep.sepConj_assoc (ptsToUninit (sp + 0x120#64) 16) (ptsToUninit (sp + 0x130#64) 16),
        h120_32,
        ← AtomSep.sepConj_assoc (ptsToUninit (sp + 0x140#64) 16) (ptsToUninit (sp + 0x150#64) 16),
        h140_32]
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ hpers) ?_
    dsimp only [RSetup]; sep_perm
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + 0x072c#64 =
      plSub.atomAddr encSetupAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]
  refine Reaches.mono_pre hpre ?_
  dsimp only [setupCtx]
  subst hrb_sp hx20
  have hl16a : (rho.take 16).length = 16 := by simp [hrho]
  have hl16b : (rho.drop 16).length = 16 := by simp [hrho]
  mlkem_chunk_steps (maxChunks := 4) to 0xb8
  refine bind_regs_code fun rb' hrb' => ?_
  have hor9 : (rb.sp + 0x70e0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 11#64)) =
      (rb.sp + 0x70e0#64) + 11#64 :=
    bv64_aligned16_orr_11 (off := 0x70e0#64) hsp16 (by decide)
  have hor23 : (rb.sp + 0x68c0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 11#64)) =
      (rb.sp + 0x68c0#64) + 11#64 :=
    bv64_aligned16_orr_11 (off := 0x68c0#64) hsp16 (by decide)
  have hrc_ne : plSub.atomAddr keccakRcAtom.id = pl.atomAddr keccakRcAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberEncapsNeonAtom.id encSetupAtom.id keccakRcAtom.id 0x072c
  have hpc_out : plSub.atomAddr encSetupAtom.id + 0xb8#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x07e4#64 := by
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x072c 0xb8
  rw [hpc_out]
  simp only [cst16_off2550_word128, cst16_off2560_word128, cst16_off2570_word128,
    cst16_off2580_word128, cst16_off2590_word128,
    word128OfBytesLE_take16, word128OfBytesLE_drop16,
    mapSimdLanes_getSimdLane64_0, mapSimdLanes_getSimdLane64_1,
    hor9, hor23, hrc_ne] at hrb' ⊢
  refine Reaches.mono_pre ?_
    (hcont rb' ⟨by rw [hrb'], by rw [hrb'], by rw [hrb']; exact hx19,
      by rw [hrb'], by rw [hrb']; exact hx22,
      by rw [hrb'], by rw [hrb']; exact hx24,
      by rw [hrb']; rfl, by rw [hrb'],
      by rw [hrb']; rfl, by rw [hrb']; exact hx29⟩)
  refine AtomSep.Entails.trans ?_
    (AtomSep.sepConj_elim_right setupCtx
      (ctx ∗ (regsOwn rb' ∗
        (ptsTo (rb.x20 + 0x600#64) dqPk rho ∗
         encRowConsts rb.sp dqE8 rho ∗
         encRowScratchUninit rb.sp ∗ R))))
  dsimp only [RSetup, setupCtx]
  have hsp128 : ∀ (off : Nat) (a b : BitVec 128),
      ptsTo (rb.sp + BitVec.ofNat 64 off) .full (leBytes128 a ++ leBytes128 b) =
        (ptsTo (rb.sp + BitVec.ofNat 64 off) .full (leBytes128 a) ∗
          ptsTo (rb.sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 b)) := by
    intro off a b
    rw [AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
        AtomSep.length_leBytes128, AtomSep.atomAddr_add_off_add rb.sp off 16]
  rw [hsp128 0x120, hsp128 0x140,
      show rb.sp + BitVec.ofNat 64 (0x120 + 16) = rb.sp + 0x130#64 from rfl,
      show rb.sp + BitVec.ofNat 64 (0x140 + 16) = rb.sp + 0x150#64 from rfl,
      ptsTo_split32_16_16 hrho,
      show (rb.x20 + 0x600#64) + 16#64 = rb.x20 + 0x610#64 by bv_omega]
  unfold encRowConsts
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a
