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
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Decaps `SampleNTT` Placement, Row Frame, & Setup (`KyberSampleDecaps0a`)

Defines `KyberSampleDecapsPlacement`, `DecapsSampleCtx`, the 4-row constant and `133`-slot
scratch-spill layout (`decRowConsts`, `decRowScratchUninit`, `decLowUnusedUninit`), and proves
the `+0x408c -> +0x4144` setup block (`dec_setup_ok`), the `+0x412c` row-loop header dispatch
(`dec_row_hdr_lt4`, `dec_row_hdr_eq4`), and exit low-stack uninitialization (`bupd_decLow_to_uninit`)
of `neon::kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a

open Arm64 (word128OfBytesLE leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  cst16_off2180Atom cst16_off2190Atom cst16_off21a0Atom cst16_off21b0Atom cst16_off21c0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs dup2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberDecapsRodataCtx
  cst16_off2180_word128 cst16_off2190_word128 cst16_off21a0_word128
  cst16_off21b0_word128 cst16_off21c0_word128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  bv64_aligned16_orr_11 ptsToUninit_eq_uninit8Range ptsToUninit_eq_uninit16Range
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail ptsTo_split32_16_16 word128OfBytesLE_take16 word128OfBytesLE_drop16
  enter_seg_block exit_seg_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  mapSimdLanes_getSimdLane64_0 mapSimdLanes_getSimdLane64_1
)

/-! ## 1. Placement & Persistent Code/Rodata Context Hypotheses -/

/-- Symbol bindings and `veneerAt = none` facts for the 14 `memset`/`memcpy` calls in
    `kyberDecapsNeonAtom` `+0x408c..+0x7688`. -/
structure KyberSampleDecapsPlacement (pl : LinkPlacement) : Prop where
  sym_memset : pl.symAddr "memset" = pl.atomAddr VerifiedLibraries.MuslRust.memsetAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr VerifiedLibraries.MuslRust.memcpyAtom.id := by decide
  ven_4164 : pl.veneerAt kyberDecapsNeonAtom.id 0x4164 = none := by decide
  ven_491c : pl.veneerAt kyberDecapsNeonAtom.id 0x491c = none := by decide
  ven_7538 : pl.veneerAt kyberDecapsNeonAtom.id 0x7538 = none := by decide
  ven_7550 : pl.veneerAt kyberDecapsNeonAtom.id 0x7550 = none := by decide
  ven_7568 : pl.veneerAt kyberDecapsNeonAtom.id 0x7568 = none := by decide
  ven_7594 : pl.veneerAt kyberDecapsNeonAtom.id 0x7594 = none := by decide
  ven_75ac : pl.veneerAt kyberDecapsNeonAtom.id 0x75ac = none := by decide
  ven_75c4 : pl.veneerAt kyberDecapsNeonAtom.id 0x75c4 = none := by decide
  ven_75f8 : pl.veneerAt kyberDecapsNeonAtom.id 0x75f8 = none := by decide
  ven_7610 : pl.veneerAt kyberDecapsNeonAtom.id 0x7610 = none := by decide
  ven_7628 : pl.veneerAt kyberDecapsNeonAtom.id 0x7628 = none := by decide
  ven_764c : pl.veneerAt kyberDecapsNeonAtom.id 0x764c = none := by decide
  ven_7664 : pl.veneerAt kyberDecapsNeonAtom.id 0x7664 = none := by decide
  ven_767c : pl.veneerAt kyberDecapsNeonAtom.id 0x767c = none := by decide

theorem KyberSampleDecapsPlacement.of_kyber1024 {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) : KyberSampleDecapsPlacement pl :=
  { sym_memset := hpl.sym_memset
    sym_memcpy := hpl.sym_memcpy
    ven_4164 := hpl.veneer_decaps 0x4164
    ven_491c := hpl.veneer_decaps 0x491c
    ven_7538 := hpl.veneer_decaps 0x7538
    ven_7550 := hpl.veneer_decaps 0x7550
    ven_7568 := hpl.veneer_decaps 0x7568
    ven_7594 := hpl.veneer_decaps 0x7594
    ven_75ac := hpl.veneer_decaps 0x75ac
    ven_75c4 := hpl.veneer_decaps 0x75c4
    ven_75f8 := hpl.veneer_decaps 0x75f8
    ven_7610 := hpl.veneer_decaps 0x7610
    ven_7628 := hpl.veneer_decaps 0x7628
    ven_764c := hpl.veneer_decaps 0x764c
    ven_7664 := hpl.veneer_decaps 0x7664
    ven_767c := hpl.veneer_decaps 0x767c }

/-- Persistent code and `.rodata` entailments needed across `kyberDecapsNeonAtom` `+0x408c..+0x7688`. -/
structure DecapsSampleCtx (pl : LinkPlacement) (ctx : SepProp) : Prop where
  code : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl
  rodata : ctx ⊢ KyberDecapsRodataCtx pl
  memset : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memsetAtom pl
  memcpy : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl

theorem DecapsSampleCtx.of_loadedCtx (pl : LinkPlacement) :
    DecapsSampleCtx pl (Kyber1024LoadedCtx pl) :=
  { code := by dsimp only [Kyber1024LoadedCtx]; sep_cancel
    rodata := by dsimp only [Kyber1024LoadedCtx]; sep_cancel
    memset := by dsimp only [Kyber1024LoadedCtx]; sep_cancel
    memcpy := by dsimp only [Kyber1024LoadedCtx]; sep_cancel }

theorem DecapsSampleCtx.keccakRc {pl : LinkPlacement} {ctx : SepProp}
    (h : DecapsSampleCtx pl ctx) :
    ctx ⊢ RODataAtomLoaded keccakRcAtom pl := by
  refine AtomSep.Entails.trans h.rodata ?_
  unfold KyberDecapsRodataCtx
  exact AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _)

/-! ## 2. Row-Loop Register Invariant, Read-Only Constants, & `133`-Slot Scratch Spill Pool -/

/-- Live GPR invariant at `+0x4144` (`ROW_BODY` entry) for row `i < 4`. -/
@[expose] def DecRowRegs (pl : LinkPlacement) (sp fp : BitVec 64) (i : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧
  rb.x1 = BitVec.ofNat 64 i ∧
  rb.x19 = pl.atomAddr keccakRcAtom.id ∧
  rb.x20 = sp + 0x7058#64 ∧
  rb.x22 = sp + 0x10c0#64 ∧
  rb.x23 = (sp + 0x6f50#64) + 11#64 ∧
  rb.x24 = sp + 0x6750#64 ∧
  rb.x25 = 256#64 ∧
  rb.x26 = sp + 0x6f50#64 ∧
  rb.x27 = 544#64 ∧
  rb.x29 = fp

/-- Read-only stack constants & `rho` lane duplicates initialized by `SETUP` (`+0x408c..+0x4128`)
    and preserved across all 4 outer rows `i = 0, 1, 2, 3`.
    Note: `[sp + 0x090..0x0b0)` and `[sp + 0x180..0x1a0)` are untouched! -/
@[expose] def decRowConsts (sp : BitVec 64) (dq108 : Dfrac) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x0b0#64) .full (leBytes128 0x00000000000000040000000000000000#128) ∗
  ptsTo (sp + 0x0c0#64) .full (leBytes128 0x000000000000000000000000001f0300#128) ∗
  ptsTo (sp + 0x0d0#64) .full (leBytes128 0x000000000000000000000000001f0200#128) ∗
  ptsTo (sp + 0x0e0#64) .full (leBytes128 0x000000000000000000000000001f0100#128) ∗
  ptsTo (sp + 0x0f8#64) .full (leBytes64 ((sp + 0x6f50#64) + 11#64)) ∗
  ptsTo (sp + 0x100#64) .full (leBytes64 ((sp + 0x7770#64) + 11#64)) ∗
  ptsTo (sp + 0x108#64) dq108 (leBytes64 (sp + 0x7878#64)) ∗
  ptsTo (sp + 0x130#64) .full (leBytes128 0xffffffffffffffffffffffffff0000ff#128) ∗
  ptsTo (sp + 0x140#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x150#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩))) ∗
  ptsTo (sp + 0x160#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x170#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩)))

/-- The `133` `16`-byte SIMD spill slots (`0x110..0x120`, `0x1a0..0x810`, `0x830`, `0x850`, `0x870..0x9f0`)
    used as per-row scratch space inside `neon::kyber_decapsulate`'s `SampleNTT` loop. -/
@[expose] def decRowScratchUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x110#64) 16 ∗ ptsToUninit (sp + 0x120#64) 16 ∗ ptsToUninit (sp + 0x1a0#64) 16 ∗
  ptsToUninit (sp + 0x1b0#64) 16 ∗ ptsToUninit (sp + 0x1c0#64) 16 ∗ ptsToUninit (sp + 0x1d0#64) 16 ∗
  ptsToUninit (sp + 0x1e0#64) 16 ∗ ptsToUninit (sp + 0x1f0#64) 16 ∗ ptsToUninit (sp + 0x200#64) 16 ∗
  ptsToUninit (sp + 0x210#64) 16 ∗ ptsToUninit (sp + 0x220#64) 16 ∗ ptsToUninit (sp + 0x230#64) 16 ∗
  ptsToUninit (sp + 0x240#64) 16 ∗ ptsToUninit (sp + 0x250#64) 16 ∗ ptsToUninit (sp + 0x260#64) 16 ∗
  ptsToUninit (sp + 0x270#64) 16 ∗ ptsToUninit (sp + 0x280#64) 16 ∗ ptsToUninit (sp + 0x290#64) 16 ∗
  ptsToUninit (sp + 0x2a0#64) 16 ∗ ptsToUninit (sp + 0x2b0#64) 16 ∗ ptsToUninit (sp + 0x2c0#64) 16 ∗
  ptsToUninit (sp + 0x2d0#64) 16 ∗ ptsToUninit (sp + 0x2e0#64) 16 ∗ ptsToUninit (sp + 0x2f0#64) 16 ∗
  ptsToUninit (sp + 0x300#64) 16 ∗ ptsToUninit (sp + 0x310#64) 16 ∗ ptsToUninit (sp + 0x320#64) 16 ∗
  ptsToUninit (sp + 0x330#64) 16 ∗ ptsToUninit (sp + 0x340#64) 16 ∗ ptsToUninit (sp + 0x350#64) 16 ∗
  ptsToUninit (sp + 0x360#64) 16 ∗ ptsToUninit (sp + 0x370#64) 16 ∗ ptsToUninit (sp + 0x380#64) 16 ∗
  ptsToUninit (sp + 0x390#64) 16 ∗ ptsToUninit (sp + 0x3a0#64) 16 ∗ ptsToUninit (sp + 0x3b0#64) 16 ∗
  ptsToUninit (sp + 0x3c0#64) 16 ∗ ptsToUninit (sp + 0x3d0#64) 16 ∗ ptsToUninit (sp + 0x3e0#64) 16 ∗
  ptsToUninit (sp + 0x3f0#64) 16 ∗ ptsToUninit (sp + 0x400#64) 16 ∗ ptsToUninit (sp + 0x410#64) 16 ∗
  ptsToUninit (sp + 0x420#64) 16 ∗ ptsToUninit (sp + 0x430#64) 16 ∗ ptsToUninit (sp + 0x440#64) 16 ∗
  ptsToUninit (sp + 0x450#64) 16 ∗ ptsToUninit (sp + 0x460#64) 16 ∗ ptsToUninit (sp + 0x470#64) 16 ∗
  ptsToUninit (sp + 0x480#64) 16 ∗ ptsToUninit (sp + 0x490#64) 16 ∗ ptsToUninit (sp + 0x4a0#64) 16 ∗
  ptsToUninit (sp + 0x4b0#64) 16 ∗ ptsToUninit (sp + 0x4c0#64) 16 ∗ ptsToUninit (sp + 0x4d0#64) 16 ∗
  ptsToUninit (sp + 0x4e0#64) 16 ∗ ptsToUninit (sp + 0x4f0#64) 16 ∗ ptsToUninit (sp + 0x500#64) 16 ∗
  ptsToUninit (sp + 0x510#64) 16 ∗ ptsToUninit (sp + 0x520#64) 16 ∗ ptsToUninit (sp + 0x530#64) 16 ∗
  ptsToUninit (sp + 0x540#64) 16 ∗ ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗
  ptsToUninit (sp + 0x570#64) 16 ∗ ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 16 ∗
  ptsToUninit (sp + 0x5a0#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗ ptsToUninit (sp + 0x5c0#64) 16 ∗
  ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5e0#64) 16 ∗ ptsToUninit (sp + 0x5f0#64) 16 ∗
  ptsToUninit (sp + 0x600#64) 16 ∗ ptsToUninit (sp + 0x610#64) 16 ∗ ptsToUninit (sp + 0x620#64) 16 ∗
  ptsToUninit (sp + 0x630#64) 16 ∗ ptsToUninit (sp + 0x640#64) 16 ∗ ptsToUninit (sp + 0x650#64) 16 ∗
  ptsToUninit (sp + 0x660#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x680#64) 16 ∗
  ptsToUninit (sp + 0x690#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗
  ptsToUninit (sp + 0x6c0#64) 16 ∗ ptsToUninit (sp + 0x6d0#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗
  ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x710#64) 16 ∗
  ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗
  ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗
  ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x7b0#64) 16 ∗ ptsToUninit (sp + 0x7c0#64) 16 ∗ ptsToUninit (sp + 0x7d0#64) 16 ∗
  ptsToUninit (sp + 0x7e0#64) 16 ∗ ptsToUninit (sp + 0x7f0#64) 16 ∗ ptsToUninit (sp + 0x800#64) 16 ∗
  ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x850#64) 16 ∗
  ptsToUninit (sp + 0x870#64) 16 ∗ ptsToUninit (sp + 0x880#64) 16 ∗ ptsToUninit (sp + 0x890#64) 16 ∗
  ptsToUninit (sp + 0x8a0#64) 16 ∗ ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗
  ptsToUninit (sp + 0x8d0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗ ptsToUninit (sp + 0x910#64) 16 ∗ ptsToUninit (sp + 0x920#64) 16 ∗
  ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16 ∗ ptsToUninit (sp + 0x950#64) 16 ∗
  ptsToUninit (sp + 0x960#64) 16 ∗ ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16 ∗
  ptsToUninit (sp + 0x990#64) 16 ∗ ptsToUninit (sp + 0x9a0#64) 16 ∗ ptsToUninit (sp + 0x9b0#64) 16 ∗
  ptsToUninit (sp + 0x9c0#64) 16 ∗ ptsToUninit (sp + 0x9d0#64) 16 ∗ ptsToUninit (sp + 0x9e0#64) 16 ∗
  ptsToUninit (sp + 0x9f0#64) 16

/-- The 5 untouched low-stack uninitialized sub-windows (`0x0f0..0x0f8`, `0x820..0x830`,
    `0x840..0x850`, `0x860..0x870`, `0xa00..0xa40`) inside `[0x00b0..0x0180)` and `[0x01a0..0x0a40)`. -/
@[expose] def decLowUnusedUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x0f0#64) 8 ∗
  ptsToUninit (sp + 0x820#64) 16 ∗
  ptsToUninit (sp + 0x840#64) 16 ∗
  ptsToUninit (sp + 0x860#64) 16 ∗
  ptsToUninit (sp + 0xa00#64) 0x40

/-- Exact Boundary D1 low-stack precondition (`[0x00b0..0x0180)` and `[0x01a0..0x0a40)`). -/
@[expose] def decLowInitPre (sp skPtr : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x0b0#64) 0x58 ∗
  ptsTo (sp + 0x108#64) .full (leBytes64 (sp + 0x7878#64)) ∗
  ptsToUninit (sp + 0x110#64) 0x70 ∗
  ptsToUninit (sp + 0x1a0#64) 0x6f0 ∗
  ptsTo (sp + 0x890#64) .full (leBytes64 skPtr) ∗
  ptsToUninit (sp + 0x898#64) 0x1a8

/-- Contiguous post-`skPtr` uninitialized low-stack ranges (`0x0b0..0x0f0`, `0x0f8..0x108`,
    `0x110..0x180`, `0x1a0..0x820`, `0x830..0x840`, `0x850..0x860`, `0x870..0xa00`). -/
@[expose] def decLowScratchRanges (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x0b0#64) 0x40 ∗
  ptsToUninit (sp + 0x0f8#64) 0x10 ∗
  ptsToUninit (sp + 0x110#64) 0x70 ∗
  ptsToUninit (sp + 0x1a0#64) 0x680 ∗
  ptsToUninit (sp + 0x830#64) 0x10 ∗
  ptsToUninit (sp + 0x850#64) 0x10 ∗
  ptsToUninit (sp + 0x870#64) 0x190

theorem decLowScratchRanges_split (sp : BitVec 64) :
    decLowScratchRanges sp =
      (ptsToUninit (sp + 0x0b0#64) 16 ∗
       ptsToUninit (sp + 0x0c0#64) 16 ∗
       ptsToUninit (sp + 0x0d0#64) 16 ∗
       ptsToUninit (sp + 0x0e0#64) 16 ∗
       ptsToUninit (sp + 0x0f8#64) 8 ∗
       ptsToUninit (sp + 0x100#64) 8 ∗
       ptsToUninit (sp + 0x130#64) 16 ∗
       ptsToUninit (sp + 0x140#64) 16 ∗
       ptsToUninit (sp + 0x150#64) 16 ∗
       ptsToUninit (sp + 0x160#64) 16 ∗
       ptsToUninit (sp + 0x170#64) 16 ∗
       decRowScratchUninit sp) := by
  unfold decLowScratchRanges
  have h0b0 := ptsToUninit_eq_uninit16Range (sp := sp) 0x0b0 4 (by decide)
  have h0f8 := ptsToUninit_eq_uninit8Range (sp := sp) 0x0f8 2 (by decide)
  have h110 := ptsToUninit_eq_uninit16Range (sp := sp) 0x110 7 (by decide)
  have h1a0 := ptsToUninit_eq_uninit16Range (sp := sp) 0x1a0 104 (by decide)
  have h870 := ptsToUninit_eq_uninit16Range (sp := sp) 0x870 25 (by decide)
  rw [h0b0, h0f8, h110, h1a0, h870]
  unfold decRowScratchUninit
  dsimp only [KyberSampleStep0.uninit16Range, KyberSampleStep0.uninit8Range]
  simp only [AtomSep.sepConj_assoc]
  apply AtomSep.Entails.antisymm
  · refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))))
    sep_perm
  · refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))))
    sep_perm

private theorem split_uninit_at (sp : BitVec 64) (off n a b : Nat)
    (hn : n = a + b := by rfl) (hab : a + b ≤ 2 ^ 64 := by omega) :
    ptsToUninit (sp + BitVec.ofNat 64 off) n =
      (ptsToUninit (sp + BitVec.ofNat 64 off) a ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + a)) b) := by
  subst hn
  rw [AtomSep.ptsToUninit_add hab, AtomSep.atomAddr_add_off_add sp off a]

/-- Demotes `decRowConsts sp .full rho` and merges `decRowScratchUninit` + `decLowUnusedUninit`
    back into the exact Boundary D2 contiguous uninitialized low-stack windows
    `ptsToUninit (sp + 0x0b0#64) 0xd0 ∗ ptsToUninit (sp + 0x1a0#64) 0x8a0`. -/
theorem bupd_decLow_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {rho : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗
        (ptsToUninit (sp + 0x0b0#64) 0xd0 ∗
         ptsToUninit (sp + 0x1a0#64) 0x8a0 ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗
        (decRowConsts sp .full rho ∗
         decRowScratchUninit sp ∗
         decLowUnusedUninit sp ∗ rAfter))) post := by
  unfold decRowConsts
  flat_sp
  prep_sp16_flat sp [] [0x0b0, 0x0c0, 0x0d0, 0x0e0, 0x130, 0x140, 0x150, 0x160, 0x170]
  uninit_sp8 sp [0x0f8, 0x100, 0x108]
  pull_sp_group sp [0x0b0, 0x0c0, 0x0d0, 0x0e0, 0x0f8, 0x100, 0x130, 0x140, 0x150, 0x160, 0x170]
  -- Group `(consts_11 ∗ decRowScratchUninit sp)` and fold `← decLowScratchRanges_split`:
  have hfold :
      ∀ (g11 rRest : SepProp),
      g11 =
        (ptsToUninit (sp + 0x0b0#64) 16 ∗ ptsToUninit (sp + 0x0c0#64) 16 ∗
         ptsToUninit (sp + 0x0d0#64) 16 ∗ ptsToUninit (sp + 0x0e0#64) 16 ∗
         ptsToUninit (sp + 0x0f8#64) 8 ∗ ptsToUninit (sp + 0x100#64) 8 ∗
         ptsToUninit (sp + 0x130#64) 16 ∗ ptsToUninit (sp + 0x140#64) 16 ∗
         ptsToUninit (sp + 0x150#64) 16 ∗ ptsToUninit (sp + 0x160#64) 16 ∗
         ptsToUninit (sp + 0x170#64) 16) →
      (g11 ∗ (ptsToUninit (sp + 0x108#64) 8 ∗ (decRowScratchUninit sp ∗ rRest))) =
        (ptsToUninit (sp + 0x108#64) 8 ∗ (decLowScratchRanges sp ∗ rRest)) := by
    intro g11 rRest hg11
    have h11 : (g11 ∗ decRowScratchUninit sp) = decLowScratchRanges sp := by
      subst hg11; simp only [AtomSep.sepConj_assoc]; exact (decLowScratchRanges_split sp).symm
    rw [AtomSep.sepConj_left_comm g11 (ptsToUninit (sp + 0x108#64) 8),
        ← AtomSep.sepConj_assoc g11 (decRowScratchUninit sp) rRest, h11]
  rw [hfold _ _ rfl]
  unfold decLowScratchRanges decLowUnusedUninit
  flat_sp
  have hm0b0 :
      (ptsToUninit (sp + 0x0b0#64) 0x40 ∗
        (ptsToUninit (sp + 0x0f0#64) 8 ∗
          (ptsToUninit (sp + 0x0f8#64) 0x10 ∗
            (ptsToUninit (sp + 0x108#64) 8 ∗ ptsToUninit (sp + 0x110#64) 0x70)))) =
        ptsToUninit (sp + 0x0b0#64) 0xd0 := by
    symm
    rw [split_uninit_at sp 0x0b0 0xd0 0x40 0x90, split_uninit_at sp 0x0f0 0x90 8 0x88,
        split_uninit_at sp 0x0f8 0x88 0x10 0x78, split_uninit_at sp 0x108 0x78 8 0x70]
  have hm1a0 :
      (ptsToUninit (sp + 0x1a0#64) 0x680 ∗
        (ptsToUninit (sp + 0x820#64) 16 ∗
          (ptsToUninit (sp + 0x830#64) 0x10 ∗
            (ptsToUninit (sp + 0x840#64) 16 ∗
              (ptsToUninit (sp + 0x850#64) 0x10 ∗
                (ptsToUninit (sp + 0x860#64) 16 ∗
                  (ptsToUninit (sp + 0x870#64) 0x190 ∗ ptsToUninit (sp + 0xa00#64) 0x40))))))) =
        ptsToUninit (sp + 0x1a0#64) 0x8a0 := by
    symm
    rw [split_uninit_at sp 0x1a0 0x8a0 0x680 0x220, split_uninit_at sp 0x820 0x220 16 0x210,
        split_uninit_at sp 0x830 0x210 0x10 0x200, split_uninit_at sp 0x840 0x200 16 0x1f0,
        split_uninit_at sp 0x850 0x1f0 0x10 0x1e0, split_uninit_at sp 0x860 0x1e0 16 0x1d0,
        split_uninit_at sp 0x870 0x1d0 0x190 0x40]
  pull_sp_group sp [0x0b0, 0x0f0, 0x0f8, 0x108, 0x110]
  rw [hm0b0]
  pull_sp_group sp [0x1a0, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0xa00]
  rw [hm1a0]
  exact AtomSep.Reaches.mono_pre (by sep_perm) hcont

/-! ## 3. Row-Loop Header (`+0x412c`) Sub-Atom & Dispatch (`i < 4` vs `i = 4`) -/

@[expose] def decRowHdrAtom : CodeAtom :=
  subAtom 1200 (slice_atom_bytes% kyberDecapsNeonAtom 0x412c 0x18)
theorem decRowHdrAtom_len : decRowHdrAtom.bytes.length = 0x18 := by decide +kernel
theorem decRowHdrAtom_norel : decRowHdrAtom.relocs = [] := rfl
theorem decRowHdrAtom_align : Nat.max decRowHdrAtom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem decRowHdrAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decRowHdrAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x412c#64)) := by
  rw [show decRowHdrAtom = subAtom 1200 decRowHdrAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x412c) (len := 0x18)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

theorem dec_row_hdr_lt4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dq108 : Dfrac} {rho : List (BitVec 8)} {i : Nat} (hi : i < 4)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx1 : rb.x1 = BitVec.ofNat 64 i)
    (hx19 : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hx20 : rb.x20 = sp + 0x7058#64) (hx22 : rb.x22 = sp + 0x10c0#64)
    (hx24 : rb.x24 = sp + 0x6750#64) (hx27 : rb.x27 = 544#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs, DecRowRegs pl sp fp i rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x4144#64)
        (ctx ∗ (regsOwn rb' ∗ (decRowConsts sp dq108 rho ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x412c#64)
      (ctx ∗ (regsOwn rb ∗ (decRowConsts sp dq108 rho ∗ R))) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  dsimp only at hrb_sp hx1 hx19 hx20 hx22 hx24 hx27 hx29
  cases hrb_sp.symm
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  refine enter_seg_block 0x412c hctx.code (decRowHdrAtom_sub pl) ?_
  unfold decRowConsts
  simp only [AtomSep.sepConj_assoc]
  sym_sample_seg decRowHdrAtom decRowHdrAtom_len decRowHdrAtom_norel decRowHdrAtom_align hsp16 to 0x14
  sym_branch heq4
  · exfalso
    rw [hx1] at heq4
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      exact Bool.noConfusion heq4
  · refine bind_regs_code fun rb' hrb' => ?_
    refine exit_seg_block 0x412c 0x18 ?_
    refine AtomSep.Reaches.mono_pre ?_
      (hcont rb' ⟨by rw [hrb'], by rw [hrb']; exact hx1, by rw [hrb']; exact hx19,
        by rw [hrb']; exact hx20, by rw [hrb']; exact hx22,
        by rw [hrb']; dsimp only; bv_omega, by rw [hrb']; exact hx24,
        by rw [hrb']; rfl, by rw [hrb'],
        by rw [hrb']; exact hx27, by rw [hrb']; exact hx29⟩)
    unfold decRowConsts; sep_perm

theorem dec_row_hdr_eq4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dq108 : Dfrac} {rho : List (BitVec 8)}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx1 : rb.x1 = 4#64)
    (hx24 : rb.x24 = sp + 0x6750#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x24 = sp + 0x6750#64 → rb'.x26 = sp + 0x6f50#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7688#64)
        (ctx ∗ (regsOwn rb' ∗ (decRowConsts sp dq108 rho ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x412c#64)
      (ctx ∗ (regsOwn rb ∗ (decRowConsts sp dq108 rho ∗ R))) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  dsimp only at hrb_sp hx1 hx24 hx29
  cases hrb_sp.symm; subst hx1
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  refine enter_seg_block 0x412c hctx.code (decRowHdrAtom_sub pl) ?_
  unfold decRowConsts
  simp only [AtomSep.sepConj_assoc]
  sym_sample_seg decRowHdrAtom decRowHdrAtom_len decRowHdrAtom_norel decRowHdrAtom_align hsp16 to 0x14
  sym_branch heq4
  refine bind_regs_code fun rb' hrb' => ?_
  refine exit_seg_block 0x412c 0x355c ?_
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rb' (by rw [hrb']) (by rw [hrb']; exact hx24)
      (by rw [hrb']) (by rw [hrb']; exact hx29))
  unfold decRowConsts; sep_perm

/-! ## 4. Initial `SETUP` Block (`+0x408c -> +0x4144`, `i = 0`) -/

@[expose] def decSetupAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 1229 }
    align := 4
    bytes := slice_atom_bytes% kyberDecapsNeonAtom 0x408c 0xb8
    relocs := [
      { offset := 0x2c, kind := .adrpHi21, target := .atom cst16_off2180Atom.id 0, addend := 0 },
      { offset := 0x3c, kind := .adrpHi21, target := .atom cst16_off2190Atom.id 0, addend := 0 },
      { offset := 0x44, kind := .adrpHi21, target := .atom keccakRcAtom.id 0, addend := 0 },
      { offset := 0x48, kind := .addLo12, target := .atom keccakRcAtom.id 0, addend := 0 },
      { offset := 0x68, kind := .ldst128Lo12, target := .atom cst16_off2180Atom.id 0, addend := 0 },
      { offset := 0x6c, kind := .adrpHi21, target := .atom cst16_off21a0Atom.id 0, addend := 0 },
      { offset := 0x74, kind := .ldst128Lo12, target := .atom cst16_off2190Atom.id 0, addend := 0 },
      { offset := 0x78, kind := .adrpHi21, target := .atom cst16_off21c0Atom.id 0, addend := 0 },
      { offset := 0x80, kind := .ldst128Lo12, target := .atom cst16_off21a0Atom.id 0, addend := 0 },
      { offset := 0x84, kind := .adrpHi21, target := .atom cst16_off21b0Atom.id 0, addend := 0 },
      { offset := 0x8c, kind := .ldst128Lo12, target := .atom cst16_off21b0Atom.id 0, addend := 0 },
      { offset := 0x94, kind := .ldst128Lo12, target := .atom cst16_off21c0Atom.id 0, addend := 0 }
    ] }

theorem decSetupAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom decSetupAtom 0x408c = true := by decide +kernel

private theorem rodata_setup_sub (pl : LinkPlacement) :
    let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decSetupAtom.id 0x408c
    KyberDecapsRodataCtx pl ⊢
      (RODataAtomLoaded keccakRcAtom plSub ∗
       RODataAtomLoaded cst16_off2180Atom plSub ∗
       RODataAtomLoaded cst16_off2190Atom plSub ∗
       RODataAtomLoaded cst16_off21a0Atom plSub ∗
       RODataAtomLoaded cst16_off21b0Atom plSub ∗
       RODataAtomLoaded cst16_off21c0Atom plSub) := by
  intro plSub
  rw [roDataAtomLoaded_shiftAtomPl_eq (datom := keccakRcAtom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2180Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2190Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off21a0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off21b0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off21c0Atom)]
  unfold KyberDecapsRodataCtx
  -- Drop zetaAtom, then keep keccakRcAtom, drop cst16_off2110..cst16_off2170 (7 atoms), keep 2180..21c0:
  refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine AtomSep.sepConj_mono_right _ ?_
  iterate 7 refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_elim_left _ _))))

private theorem decLowInitPre_split (sp skPtr : BitVec 64) :
    decLowInitPre sp skPtr =
      (ptsTo (sp + 0x890#64) .full (leBytes64 skPtr) ∗
       ptsToUninit (sp + 0x898#64) 8 ∗
       ptsTo (sp + 0x108#64) .full (leBytes64 (sp + 0x7878#64)) ∗
       decLowUnusedUninit sp ∗
       ptsToUninit (sp + 0x0b0#64) 0x40 ∗
       ptsToUninit (sp + 0x0f8#64) 0x10 ∗
       ptsToUninit (sp + 0x110#64) 0x70 ∗
       ptsToUninit (sp + 0x1a0#64) 0x680 ∗
       ptsToUninit (sp + 0x830#64) 0x10 ∗
       ptsToUninit (sp + 0x850#64) 0x10 ∗
       ptsToUninit (sp + 0x870#64) 0x20 ∗
       ptsToUninit (sp + 0x8a0#64) 0x160) := by
  unfold decLowInitPre decLowUnusedUninit
  have h0b0 : ptsToUninit (sp + 0x0b0#64) 0x58 =
      (ptsToUninit (sp + 0x0b0#64) 0x40 ∗
        (ptsToUninit (sp + 0x0f0#64) 8 ∗ ptsToUninit (sp + 0x0f8#64) 0x10)) := by
    rw [split_uninit_at sp 0x0b0 0x58 0x40 0x18, split_uninit_at sp 0x0f0 0x18 8 0x10]
  have h1a0 : ptsToUninit (sp + 0x1a0#64) 0x6f0 =
      (ptsToUninit (sp + 0x1a0#64) 0x680 ∗
        (ptsToUninit (sp + 0x820#64) 16 ∗
          (ptsToUninit (sp + 0x830#64) 0x10 ∗
            (ptsToUninit (sp + 0x840#64) 16 ∗
              (ptsToUninit (sp + 0x850#64) 0x10 ∗
                (ptsToUninit (sp + 0x860#64) 16 ∗ ptsToUninit (sp + 0x870#64) 0x20)))))) := by
    rw [split_uninit_at sp 0x1a0 0x6f0 0x680 0x70, split_uninit_at sp 0x820 0x70 16 0x60,
        split_uninit_at sp 0x830 0x60 0x10 0x50, split_uninit_at sp 0x840 0x50 16 0x40,
        split_uninit_at sp 0x850 0x40 0x10 0x30, split_uninit_at sp 0x860 0x30 16 0x20]
  have h898 : ptsToUninit (sp + 0x898#64) 0x1a8 =
      (ptsToUninit (sp + 0x898#64) 8 ∗
        (ptsToUninit (sp + 0x8a0#64) 0x160 ∗ ptsToUninit (sp + 0xa00#64) 0x40)) := by
    rw [split_uninit_at sp 0x898 0x1a8 8 0x1a0, split_uninit_at sp 0x8a0 0x1a0 0x160 0x40]
  rw [h0b0, h1a0, h898]
  apply AtomSep.Entails.antisymm <;> sep_perm

set_option maxHeartbeats 400000 in
theorem dec_setup_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : DecapsSampleCtx pl ctx)
    {sp fp skPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dqSk : Dfrac} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx20 : rb.x20 = sp + 0x7058#64)
    (hx22 : rb.x22 = sp + 0x10c0#64) (hx26 : rb.x26 = sp + 0x6f50#64)
    (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs, DecRowRegs pl sp fp 0 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x4144#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (skPtr + 0xc00#64) dqSk rho ∗
           decRowConsts sp .full rho ∗
           decRowScratchUninit sp ∗
           decLowUnusedUninit sp ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x408c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsTo (skPtr + 0xc00#64) dqSk rho ∗
         decLowInitPre sp skPtr ∗ R))) post := by
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decSetupAtom.id 0x408c
  let setupCtx :=
    CodeAtomLoaded decSetupAtom plSub ∗
    RODataAtomLoaded keccakRcAtom plSub ∗
    RODataAtomLoaded cst16_off2180Atom plSub ∗
    RODataAtomLoaded cst16_off2190Atom plSub ∗
    RODataAtomLoaded cst16_off21a0Atom plSub ∗
    RODataAtomLoaded cst16_off21b0Atom plSub ∗
    RODataAtomLoaded cst16_off21c0Atom plSub
  have hpers : ctx ⊢ (setupCtx ∗ ctx) := by
    have hc := AtomSep.extract_pers (AtomSep.Entails.trans hctx.code
      (codeAtomLoaded_subAtom decSetupAtom_ok))
    have hr := AtomSep.extract_pers (AtomSep.Entails.trans hctx.rodata (rodata_setup_sub pl))
    refine AtomSep.Entails.trans hc (AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hr) ?_)
    dsimp only [setupCtx]; simp only [AtomSep.sepConj_assoc]; exact AtomSep.Entails.refl _
  rw [decLowInitPre_split sp skPtr, ptsTo_split32_16_16 hrho,
      show (skPtr + 0xc00#64) + 16#64 = skPtr + 0xc10#64 by bv_omega]
  have h0b0_split : ptsToUninit (sp + 0x0b0#64) 0x40 =
      (ptsToUninit (sp + 0x0b0#64) 16 ∗ ptsToUninit (sp + 0x0c0#64) 16 ∗
       ptsToUninit (sp + 0x0d0#64) 16 ∗ ptsToUninit (sp + 0x0e0#64) 16) := by
    simpa [KyberSampleStep0.uninit16Range, AtomSep.sepConj_assoc] using
      ptsToUninit_eq_uninit16Range (sp := sp) 0x0b0 4 (by decide)
  have h110_split : ptsToUninit (sp + 0x110#64) 0x70 =
      (ptsToUninit (sp + 0x110#64) 0x20 ∗
        (ptsToUninit (sp + 0x130#64) 16 ∗
          (ptsToUninit (sp + 0x140#64) 32 ∗ ptsToUninit (sp + 0x160#64) 32))) := by
    rw [split_uninit_at sp 0x110 0x70 0x20 0x50, split_uninit_at sp 0x130 0x50 16 0x40,
        split_uninit_at sp 0x140 0x40 32 32]
  rw [h0b0_split, h110_split]
  let RRest :=
    ptsToUninit (sp + 0x898#64) 8 ∗
    ptsTo (sp + 0x108#64) .full (leBytes64 (sp + 0x7878#64)) ∗
    decLowUnusedUninit sp ∗
    ptsToUninit (sp + 0x110#64) 0x20 ∗
    ptsToUninit (sp + 0x1a0#64) 0x680 ∗
    ptsToUninit (sp + 0x830#64) 0x10 ∗
    ptsToUninit (sp + 0x850#64) 0x10 ∗
    ptsToUninit (sp + 0x870#64) 0x20 ∗
    ptsToUninit (sp + 0x8a0#64) 0x160 ∗ R
  have hpre :
      (ctx ∗ (regsOwn rb ∗
        ((ptsTo (skPtr + 0xc00#64) dqSk (rho.take 16) ∗
          ptsTo (skPtr + 0xc10#64) dqSk (rho.drop 16)) ∗
         (ptsTo (sp + 0x890#64) .full (leBytes64 skPtr) ∗
          ptsToUninit (sp + 0x898#64) 8 ∗
          ptsTo (sp + 0x108#64) .full (leBytes64 (sp + 0x7878#64)) ∗
          decLowUnusedUninit sp ∗
          (ptsToUninit (sp + 0x0b0#64) 16 ∗ ptsToUninit (sp + 0x0c0#64) 16 ∗
           ptsToUninit (sp + 0x0d0#64) 16 ∗ ptsToUninit (sp + 0x0e0#64) 16) ∗
          ptsToUninit (sp + 0x0f8#64) 0x10 ∗
          (ptsToUninit (sp + 0x110#64) 0x20 ∗
            (ptsToUninit (sp + 0x130#64) 16 ∗
              (ptsToUninit (sp + 0x140#64) 32 ∗ ptsToUninit (sp + 0x160#64) 32))) ∗
          ptsToUninit (sp + 0x1a0#64) 0x680 ∗
          ptsToUninit (sp + 0x830#64) 0x10 ∗
          ptsToUninit (sp + 0x850#64) 0x10 ∗
          ptsToUninit (sp + 0x870#64) 0x20 ∗
          ptsToUninit (sp + 0x8a0#64) 0x160) ∗ R))) ⊢
      (setupCtx ∗ regsOwn rb ∗
        ptsTo (sp + 0x890#64) .full (leBytes64 skPtr) ∗
        ptsTo (skPtr + 0xc00#64) dqSk (rho.take 16) ∗
        ptsTo (skPtr + 0xc10#64) dqSk (rho.drop 16) ∗
        ptsToUninit (sp + 0x0b0#64) 16 ∗
        ptsToUninit (sp + 0x0c0#64) 16 ∗
        ptsToUninit (sp + 0x0d0#64) 16 ∗
        ptsToUninit (sp + 0x0e0#64) 16 ∗
        ptsToUninit (sp + 0x0f8#64) 0x10 ∗
        ptsToUninit (sp + 0x130#64) 16 ∗
        ptsToUninit (sp + 0x140#64) 32 ∗
        ptsToUninit (sp + 0x160#64) 32 ∗ (RRest ∗ ctx)) := by
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ hpers) ?_
    dsimp only [RRest]; sep_perm
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0x408c#64 =
      plSub.atomAddr decSetupAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]
  refine Reaches.mono_pre hpre ?_
  dsimp only [setupCtx]
  subst hrb_sp
  have hl8 : (leBytes64 skPtr).length = 8 := AtomSep.length_leBytes64 skPtr
  have hl16a : (rho.take 16).length = 16 := by simp [hrho]
  have hl16b : (rho.drop 16).length = 16 := by simp [hrho]
  mlkem_chunk_steps (maxChunks := 4) to 0xb8
  refine bind_regs_code fun rb' hrb' => ?_
  have hor9 : (rb.sp + 0x7770#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 11#64)) =
      (rb.sp + 0x7770#64) + 11#64 :=
    bv64_aligned16_orr_11 (off := 0x7770#64) hsp16 (by decide)
  have hor23 : (rb.sp + 0x6f50#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 11#64)) =
      (rb.sp + 0x6f50#64) + 11#64 :=
    bv64_aligned16_orr_11 (off := 0x6f50#64) hsp16 (by decide)
  have hrc_ne : plSub.atomAddr keccakRcAtom.id = pl.atomAddr keccakRcAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberDecapsNeonAtom.id decSetupAtom.id keccakRcAtom.id 0x408c
  have hpc_out : plSub.atomAddr decSetupAtom.id + 0xb8#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0x4144#64 := by
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberDecapsNeonAtom.id) 0x408c 0xb8
  rw [hpc_out]
  simp only [cst16_off2180_word128, cst16_off2190_word128, cst16_off21a0_word128,
    cst16_off21b0_word128, cst16_off21c0_word128,
    word128OfBytesLE_take16, word128OfBytesLE_drop16,
    mapSimdLanes_getSimdLane64_0, mapSimdLanes_getSimdLane64_1,
    hor9, hor23, hrc_ne] at hrb' ⊢
  let midOut :=
    ptsTo (skPtr + 0xc00#64) dqSk (rho.take 16) ∗
    ptsTo (skPtr + 0xc10#64) dqSk (rho.drop 16) ∗
    ptsTo (rb.sp + 0x0b0#64) .full (leBytes128 0x00000000000000040000000000000000#128) ∗
    ptsTo (rb.sp + 0x0c0#64) .full (leBytes128 0x000000000000000000000000001f0300#128) ∗
    ptsTo (rb.sp + 0x0d0#64) .full (leBytes128 0x000000000000000000000000001f0200#128) ∗
    ptsTo (rb.sp + 0x0e0#64) .full (leBytes128 0x000000000000000000000000001f0100#128) ∗
    ptsTo (rb.sp + 0x0f8#64) .full
      (leBytes64 ((rb.sp + 0x6f50#64) + 11#64) ++ leBytes64 ((rb.sp + 0x7770#64) + 11#64)) ∗
    ptsTo (rb.sp + 0x130#64) .full (leBytes128 0xffffffffffffffffffffffffff0000ff#128) ∗
    ptsTo (rb.sp + 0x140#64) .full
      (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩)) ++
        leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩))) ∗
    ptsTo (rb.sp + 0x160#64) .full
      (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩)) ++
        leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩))) ∗ RRest
  refine Reaches.mono_pre
    (AtomSep.Entails.trans (by dsimp only [setupCtx, midOut, RRest]; sep_perm)
      (AtomSep.sepConj_elim_right setupCtx
        (ctx ∗ (regsOwn rb' ∗ (ptsTo (rb.sp + 0x890#64) .full (leBytes64 skPtr) ∗ midOut))))) ?_
  refine bupd_uninit_at_tail hl8 rfl ?_
  dsimp only [midOut, RRest]
  flat_sp
  pull_sp_group rb.sp [0x890, 0x898, 0x870, 0x8a0]
  have hm870 :
      (ptsToUninit (rb.sp + 0x890#64) 8 ∗
        (ptsToUninit (rb.sp + 0x898#64) 8 ∗
          (ptsToUninit (rb.sp + 0x870#64) 0x20 ∗ ptsToUninit (rb.sp + 0x8a0#64) 0x160))) =
        ptsToUninit (rb.sp + 0x870#64) 0x190 := by
    have h1 :
        ptsToUninit (rb.sp + 0x870#64) 0x190 =
          (ptsToUninit (rb.sp + 0x870#64) 0x20 ∗
            (ptsToUninit (rb.sp + 0x890#64) 8 ∗
              (ptsToUninit (rb.sp + 0x898#64) 8 ∗ ptsToUninit (rb.sp + 0x8a0#64) 0x160))) := by
      rw [split_uninit_at rb.sp 0x870 0x190 0x20 0x170,
          split_uninit_at rb.sp 0x890 0x170 8 0x168,
          split_uninit_at rb.sp 0x898 0x168 8 0x160]
    rw [h1]
    apply AtomSep.Entails.antisymm <;> sep_perm
  rw [hm870]
  refine Reaches.mono_pre ?_
    (hcont rb' ⟨by rw [hrb'], by rw [hrb'], by rw [hrb'],
      by rw [hrb']; exact hx20, by rw [hrb']; exact hx22,
      by rw [hrb'], by rw [hrb'],
      by rw [hrb']; rfl, by rw [hrb']; exact hx26,
      by rw [hrb']; rfl, by rw [hrb']; exact hx29⟩)
  have hsp64 :
      ptsTo (rb.sp + 0x0f8#64) .full
        (leBytes64 ((rb.sp + 0x6f50#64) + 11#64) ++ leBytes64 ((rb.sp + 0x7770#64) + 11#64)) =
      (ptsTo (rb.sp + 0x0f8#64) .full (leBytes64 ((rb.sp + 0x6f50#64) + 11#64)) ∗
       ptsTo (rb.sp + 0x100#64) .full (leBytes64 ((rb.sp + 0x7770#64) + 11#64))) := by
    rw [AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide),
        AtomSep.length_leBytes64, AtomSep.atomAddr_add_off_add rb.sp 0x0f8 8]
  have hsp128 : ∀ (off : Nat) (a b : BitVec 128),
      ptsTo (rb.sp + BitVec.ofNat 64 off) .full (leBytes128 a ++ leBytes128 b) =
        (ptsTo (rb.sp + BitVec.ofNat 64 off) .full (leBytes128 a) ∗
          ptsTo (rb.sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 b)) := by
    intro off a b
    rw [AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
        AtomSep.length_leBytes128, AtomSep.atomAddr_add_off_add rb.sp off 16]
  rw [hsp64, hsp128 0x140, hsp128 0x160,
      show rb.sp + BitVec.ofNat 64 (0x140 + 16) = rb.sp + 0x150#64 from rfl,
      show rb.sp + BitVec.ofNat 64 (0x160 + 16) = rb.sp + 0x170#64 from rfl,
      ptsTo_split32_16_16 hrho,
      show (skPtr + 0xc00#64) + 16#64 = skPtr + 0xc10#64 by bv_omega]
  have hscratch :
      decRowScratchUninit rb.sp =
        (ptsToUninit (rb.sp + 0x110#64) 0x20 ∗
         ptsToUninit (rb.sp + 0x1a0#64) 0x680 ∗
         ptsToUninit (rb.sp + 0x830#64) 0x10 ∗
         ptsToUninit (rb.sp + 0x850#64) 0x10 ∗
         ptsToUninit (rb.sp + 0x870#64) 0x190) := by
    have h110s := ptsToUninit_eq_uninit16Range (sp := rb.sp) 0x110 2 (by decide)
    have h1a0s := ptsToUninit_eq_uninit16Range (sp := rb.sp) 0x1a0 104 (by decide)
    have h870s := ptsToUninit_eq_uninit16Range (sp := rb.sp) 0x870 25 (by decide)
    rw [h110s, h1a0s, h870s]
    unfold decRowScratchUninit
    dsimp only [KyberSampleStep0.uninit16Range]
    simp only [AtomSep.sepConj_assoc]
  rw [hscratch]
  unfold decRowConsts
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a
