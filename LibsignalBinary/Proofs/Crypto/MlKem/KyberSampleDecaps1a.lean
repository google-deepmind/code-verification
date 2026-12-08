/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Helpers, Sub-Atoms, & GPR-Base Stepper for Decaps `SampleNTT` Squeeze (`KyberSampleDecaps1a`)

Provides the post-squeeze register invariant (`DecPostSqueezeRegs`), extra-loop header SIMD/spill
invariants (`decExtraHdrVState`, `decExtraHdrSpills`), `kyber_slice_bytes%` sub-atoms for the
12-block (`2016`-B) squeeze (`+0x5800..+0x5f40`), and the `sym_sample_seg_safe` stepper handling
GPR-base `[x9, #imm]` 8-byte lane stores (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (KeccakState)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len subAtom shiftPl
  codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (
  rejWrapDec1Atom rejWrapDec1Atom_eq sqz4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (RejWrapKeep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (ClampKeepGpr clamp1SpillsDec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail enter_seg_block exit_seg_block)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (lane64_zext64_0)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (spDual spU16)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a (decRowScratchUninit)

/-! ## 1. Post-Squeeze GPR Invariant, Extra-Loop Header State, & Sub-Atoms -/

@[expose] def DecPostSqueezeRegs (pl : LinkPlacement) (sp fp : BitVec 64) (i : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x1 = BitVec.ofNat 64 (i + 1) ∧ rb.x19 = pl.atomAddr keccakRcAtom.id ∧
  rb.x20 = sp + 0x7058#64 ∧ rb.x21 = BitVec.ofNat 64 i ∧ rb.x22 = sp + 0x10c0#64 ∧
  rb.x23 = (sp + 0x6f50#64) + 11#64 ∧ rb.x24 = sp + 0x6750#64 ∧ rb.x25 = 256#64 ∧
  rb.x26 = sp + 0x6f50#64 ∧ rb.x27 = 544#64 ∧ rb.x29 = fp

theorem DecPostSqueezeRegs.of_wrapKeep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : DecPostSqueezeRegs pl sp fp i rb) (hk : RejWrapKeep rb rb') :
    DecPostSqueezeRegs pl sp fp i rb' := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _, _⟩
  exact ⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
         e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e29.trans h29⟩

theorem DecPostSqueezeRegs.of_clampKeep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : DecPostSqueezeRegs pl sp fp i rb) (hk : ClampKeepGpr rb rb') :
    DecPostSqueezeRegs pl sp fp i rb' := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _⟩
  exact ⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
         e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e29.trans h29⟩

@[simp] theorem lane64_zext64_fin0 (w : BitVec 64) : lane64 (w.zeroExtend 128) 0 = w := lane64_zext64_0 w

theorem enter_wrap_block {onExit : ProcessOutcome → Prop} {ctx c4 q4 s4 rAfter : SepProp}
    [SepPersistent ctx] {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hsub : CodeAtomLoaded parent pl ⊢ CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hstep : Reaches onExit ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗ regsOwn rb ∗ c4 ∗ q4 ∗ s4 ∗ (rAfter ∗ ctx)) post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff) (ctx ∗ (regsOwn rb ∗ (c4 ∗ (q4 ∗ (s4 ∗ rAfter))))) post := by
  refine enter_seg_block startOff hcode hsub ?_; rw [BitVec.add_zero]; exact AtomSep.Reaches.mono_pre (by sep_perm) hstep

theorem exit_wrap_block {onExit : ProcessOutcome → Prop} {ctx c4' q4 s4' rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat) {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff)) (ctx ∗ (regsOwn rb' ∗ (q4 ∗ (c4' ∗ (s4' ∗ rAfter))))) post) :
    Reaches onExit ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id + BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗ regsOwn rb' ∗ c4' ∗ q4 ∗ s4' ∗ (rAfter ∗ ctx)) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) (exit_seg_block (ctx := ctx) (parent := parent) (seg := seg) startOff relOff hcont)

theorem enter_clamp1_block {onExit : ProcessOutcome → Prop} {ctx c4 spills rAfter : SepProp}
    [SepPersistent ctx] {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hsub : CodeAtomLoaded parent pl ⊢ CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hstep : Reaches onExit ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗ regsOwn rb ∗ c4 ∗ spills ∗ (rAfter ∗ ctx)) post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff) (ctx ∗ (regsOwn rb ∗ (c4 ∗ (spills ∗ rAfter)))) post := by
  refine enter_seg_block startOff hcode hsub ?_; rw [BitVec.add_zero]; exact AtomSep.Reaches.mono_pre (by sep_perm) hstep

theorem exit_clamp1_block {onExit : ProcessOutcome → Prop} {ctx c4' spills rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat) {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff)) (ctx ∗ (regsOwn rb' ∗ (c4' ∗ (spills ∗ rAfter)))) post) :
    Reaches onExit ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id + BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗ regsOwn rb' ∗ c4' ∗ spills ∗ (rAfter ∗ ctx)) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) (exit_seg_block (ctx := ctx) (parent := parent) (seg := seg) startOff relOff hcont)

@[expose] def decExtraHdrVState (rb : MachineRegs) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane p01_0 p01_1 22 ∧ rb.simd.v1 = dualLane p01_0 p01_1 0 ∧ rb.simd.v2 = dualLane p23_0 p23_1 12 ∧
  rb.simd.v3 = dualLane p01_0 p01_1 4 ∧ rb.simd.v4 = dualLane p01_0 p01_1 10 ∧ rb.simd.v5 = dualLane p01_0 p01_1 20 ∧
  rb.simd.v6 = dualLane p01_0 p01_1 23 ∧ rb.simd.v7 = dualLane p01_0 p01_1 9 ∧ rb.simd.v8 = dualLane p01_0 p01_1 1 ∧
  rb.simd.v9 = dualLane p01_0 p01_1 8 ∧ rb.simd.v11 = dualLane p23_0 p23_1 14 ∧ rb.simd.v13 = dualLane p01_0 p01_1 24 ∧
  rb.simd.v14 = dualLane p01_0 p01_1 13 ∧ rb.simd.v15 = dualLane p01_0 p01_1 2 ∧ rb.simd.v16 = dualLane p01_0 p01_1 17 ∧
  rb.simd.v17 = dualLane p01_0 p01_1 16 ∧ rb.simd.v18 = dualLane p23_0 p23_1 20 ∧ rb.simd.v20 = dualLane p23_0 p23_1 13 ∧
  rb.simd.v21 = dualLane p23_0 p23_1 19 ∧ rb.simd.v22 = dualLane p01_0 p01_1 7 ∧ rb.simd.v23 = dualLane p23_0 p23_1 22 ∧
  rb.simd.v25 = dualLane p01_0 p01_1 11 ∧ rb.simd.v26 = dualLane p01_0 p01_1 12 ∧ rb.simd.v28 = dualLane p01_0 p01_1 18 ∧
  rb.simd.v29 = dualLane p01_0 p01_1 21 ∧ rb.simd.v30 = dualLane p23_0 p23_1 6 ∧ rb.simd.v31 = dualLane p23_0 p23_1 21

@[expose] def decExtraHdrSpills (sp : BitVec 64) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x4b0 p01_0 p01_1 20 ∗ spDual sp 0x4c0 p01_0 p01_1 0 ∗ spDual sp 0x4d0 p01_0 p01_1 16 ∗ spDual sp 0x4e0 p23_0 p23_1 0 ∗
  spDual sp 0x4f0 p01_0 p01_1 10 ∗ spDual sp 0x500 p01_0 p01_1 11 ∗ spDual sp 0x510 p01_0 p01_1 8 ∗ spDual sp 0x530 p01_0 p01_1 21 ∗
  spDual sp 0x710 p23_0 p23_1 22 ∗ spDual sp 0x720 p01_0 p01_1 5 ∗ spDual sp 0x730 p23_0 p23_1 17 ∗ spDual sp 0x750 p23_0 p23_1 18 ∗
  spDual sp 0x760 p01_0 p01_1 17 ∗ spDual sp 0x770 p01_0 p01_1 6 ∗ spDual sp 0x780 p01_0 p01_1 12 ∗ spDual sp 0x790 p01_0 p01_1 18 ∗
  spDual sp 0x7a0 p01_0 p01_1 14 ∗ spDual sp 0x7d0 p23_0 p23_1 15 ∗ spDual sp 0x7e0 p23_0 p23_1 16 ∗ spDual sp 0x7f0 p23_0 p23_1 7 ∗
  spDual sp 0x800 p23_0 p23_1 8 ∗ spDual sp 0x830 p23_0 p23_1 11 ∗ spDual sp 0x850 p23_0 p23_1 23 ∗ spDual sp 0x870 p01_0 p01_1 23 ∗
  spDual sp 0x890 p23_0 p23_1 2 ∗ spDual sp 0x8a0 p01_0 p01_1 15 ∗ spDual sp 0x8b0 p01_0 p01_1 1 ∗ spDual sp 0x8c0 p23_0 p23_1 10 ∗
  spDual sp 0x8d0 p23_0 p23_1 1 ∗ spDual sp 0x8e0 p01_0 p01_1 19 ∗ spDual sp 0x8f0 p01_0 p01_1 7 ∗ spDual sp 0x900 p01_0 p01_1 13 ∗
  spDual sp 0x910 p01_0 p01_1 22 ∗ spDual sp 0x920 p23_0 p23_1 3 ∗ spDual sp 0x930 p23_0 p23_1 5 ∗ spDual sp 0x980 p01_0 p01_1 9 ∗
  spDual sp 0x990 p23_0 p23_1 24 ∗ spDual sp 0x9a0 p01_0 p01_1 3 ∗ spDual sp 0x9b0 p01_0 p01_1 24 ∗ spDual sp 0x9c0 p23_0 p23_1 9 ∗
  spDual sp 0x9d0 p23_0 p23_1 4 ∗ spDual sp 0x9e0 p01_0 p01_1 2 ∗ spDual sp 0x9f0 p01_0 p01_1 4 ∗
  spU16 sp 0x110 ∗ spU16 sp 0x120 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗ spU16 sp 0x290 ∗
  spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗ spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗
  spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x410 ∗ spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗ spU16 sp 0x450 ∗ spU16 sp 0x460 ∗ spU16 sp 0x470 ∗ spU16 sp 0x480 ∗ spU16 sp 0x490 ∗ spU16 sp 0x4a0 ∗ spU16 sp 0x520 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗
  spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗ spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗
  spU16 sp 0x680 ∗ spU16 sp 0x690 ∗ spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗ spU16 sp 0x6d0 ∗ spU16 sp 0x6e0 ∗ spU16 sp 0x6f0 ∗ spU16 sp 0x700 ∗ spU16 sp 0x740 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7c0 ∗ spU16 sp 0x810 ∗ spU16 sp 0x880 ∗ spU16 sp 0x940 ∗ spU16 sp 0x950 ∗ spU16 sp 0x960 ∗ spU16 sp 0x970

/-- Demotes all 43 `spDual` slots of `decExtraHdrSpills` into `decRowScratchUninit`. -/
theorem bupd_extraHdr_to_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64}
    {p01_0 p01_1 p23_0 p23_1 : KeccakState} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (decRowScratchUninit sp ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (decExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post := by
  unfold decExtraHdrSpills spDual spU16
  flat_sp
  prep_sp16 sp [] [0x110, 0x120, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x810, 0x830, 0x850, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0, 0x9b0, 0x9c0, 0x9d0, 0x9e0, 0x9f0]
  change Reaches onExit pc (ctx ∗ (regsAtom ∗ (decRowScratchUninit sp ∗ _))) post
  exact AtomSep.Reaches.mono_pre (by sep_perm) hcont

@[expose] def decSqzExitVState (rb : MachineRegs) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane p01_0 p01_1 22 ∧ rb.simd.v1 = dualLane p01_0 p01_1 0 ∧
  rb.simd.v2 = dualLane p23_0 p23_1 12 ∧ rb.simd.v5 = dualLane p01_0 p01_1 20 ∧
  rb.simd.v8 = dualLane p01_0 p01_1 1 ∧ rb.simd.v15 = dualLane p01_0 p01_1 2 ∧
  rb.simd.v16 = dualLane p01_0 p01_1 17 ∧ rb.simd.v17 = dualLane p01_0 p01_1 16 ∧
  rb.simd.v18 = dualLane p23_0 p23_1 20 ∧ rb.simd.v20 = dualLane p23_0 p23_1 13 ∧
  rb.simd.v21 = dualLane p23_0 p23_1 19 ∧ rb.simd.v26 = dualLane p01_0 p01_1 12 ∧
  rb.simd.v28 = dualLane p01_0 p01_1 18 ∧ rb.simd.v30 = dualLane p23_0 p23_1 6

@[expose] def decPostSqzRest (sp : BitVec 64) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x4b0 p01_0 p01_1 20 ∗ spDual sp 0x4c0 p01_0 p01_1 0 ∗ spDual sp 0x4d0 p01_0 p01_1 16 ∗ spDual sp 0x4e0 p23_0 p23_1 0 ∗
  spDual sp 0x720 p01_0 p01_1 5 ∗ spDual sp 0x730 p23_0 p23_1 17 ∗ spDual sp 0x750 p23_0 p23_1 18 ∗ spDual sp 0x760 p01_0 p01_1 17 ∗
  spDual sp 0x770 p01_0 p01_1 6 ∗ spDual sp 0x780 p01_0 p01_1 12 ∗ spDual sp 0x790 p01_0 p01_1 18 ∗ spDual sp 0x7a0 p01_0 p01_1 14 ∗
  spDual sp 0x7d0 p23_0 p23_1 15 ∗ spDual sp 0x7e0 p23_0 p23_1 16 ∗ spDual sp 0x7f0 p23_0 p23_1 7 ∗ spDual sp 0x800 p23_0 p23_1 8 ∗
  spDual sp 0x830 p23_0 p23_1 11 ∗ spDual sp 0x850 p23_0 p23_1 23 ∗ spDual sp 0x890 p23_0 p23_1 2 ∗ spDual sp 0x8a0 p01_0 p01_1 15 ∗
  spDual sp 0x8b0 p01_0 p01_1 1 ∗ spDual sp 0x8c0 p23_0 p23_1 10 ∗ spDual sp 0x8d0 p23_0 p23_1 1 ∗ spDual sp 0x8e0 p01_0 p01_1 19 ∗
  spDual sp 0x910 p01_0 p01_1 22 ∗ spDual sp 0x920 p23_0 p23_1 3 ∗ spDual sp 0x930 p23_0 p23_1 5 ∗ spDual sp 0x990 p23_0 p23_1 24 ∗
  spDual sp 0x9a0 p01_0 p01_1 3 ∗ spDual sp 0x9c0 p23_0 p23_1 9 ∗ spDual sp 0x9d0 p23_0 p23_1 4 ∗ spDual sp 0x9e0 p01_0 p01_1 2 ∗
  spU16 sp 0x110 ∗ spU16 sp 0x120 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗
  spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗ spU16 sp 0x290 ∗
  spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗ spU16 sp 0x320 ∗
  spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗
  spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x410 ∗ spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗
  spU16 sp 0x450 ∗ spU16 sp 0x460 ∗ spU16 sp 0x470 ∗ spU16 sp 0x480 ∗ spU16 sp 0x490 ∗ spU16 sp 0x4a0 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗ spU16 sp 0x560 ∗
  spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗
  spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗ spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x680 ∗
  spU16 sp 0x690 ∗ spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗ spU16 sp 0x6d0 ∗ spU16 sp 0x6e0 ∗ spU16 sp 0x6f0 ∗ spU16 sp 0x700 ∗ spU16 sp 0x740 ∗
  spU16 sp 0x7b0 ∗ spU16 sp 0x7c0 ∗ spU16 sp 0x810 ∗ spU16 sp 0x880 ∗ spU16 sp 0x940 ∗ spU16 sp 0x950 ∗ spU16 sp 0x960

theorem bupd_clamp1_postSqz_to_extraHdr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {p01_0 p01_1 p23_0 p23_1 : KeccakState}
    {w31 w11 : BitVec 128} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (decExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗
        (clamp1SpillsDec sp
           (dualLane p01_0 p01_1 4) (dualLane p01_0 p01_1 10) (dualLane p01_0 p01_1 23)
           (dualLane p01_0 p01_1 9) (dualLane p01_0 p01_1 8) w11
           (dualLane p01_0 p01_1 24) (dualLane p01_0 p01_1 13) (dualLane p01_0 p01_1 7)
           (dualLane p23_0 p23_1 22) (dualLane p01_0 p01_1 11) (dualLane p01_0 p01_1 21) w31 ∗
         (decPostSqzRest sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter)))) post := by
  unfold clamp1SpillsDec decPostSqzRest spDual spU16; flat_sp
  prep_sp16 sp [0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x530, 0x710, 0x720, 0x730, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x830, 0x850, 0x870, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x980, 0x990, 0x9a0, 0x9b0, 0x9c0, 0x9d0, 0x9e0, 0x9f0] [0x110, 0x120, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x520, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x740, 0x7b0, 0x7c0, 0x810, 0x880, 0x940, 0x950, 0x960, 0x970]
  change Reaches onExit pc (ctx ∗ (regsAtom ∗ (decExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ _))) post
  exact AtomSep.Reaches.mono_pre (by sep_perm) hcont

@[expose] def decSqz3AAtom : CodeAtom := subAtom 1209 (kyber_slice_bytes% kyberDecapsNeonAtom 0x5800 0x1f0)
theorem decSqz3AAtom_len : decSqz3AAtom.bytes.length = 0x1f0 := by decide +kernel
theorem decSqz3AAtom_norel : decSqz3AAtom.relocs = [] := rfl
theorem decSqz3AAtom_align : Nat.max decSqz3AAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decSqz3AAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
    CodeAtomLoaded decSqz3AAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x5800#64)) := by
  rw [show decSqz3AAtom = subAtom 1209 decSqz3AAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x5800) (len := 0x1f0)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

@[expose] def decSqz3BAtom : CodeAtom := subAtom 1260 (kyber_slice_bytes% kyberDecapsNeonAtom 0x59f0 0x1fc)
theorem decSqz3BAtom_len : decSqz3BAtom.bytes.length = 0x1fc := by decide +kernel
theorem decSqz3BAtom_norel : decSqz3BAtom.relocs = [] := rfl
theorem decSqz3BAtom_align : Nat.max decSqz3BAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decSqz3BAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
    CodeAtomLoaded decSqz3BAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x59f0#64)) := by
  rw [show decSqz3BAtom = subAtom 1260 decSqz3BAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x59f0) (len := 0x1fc)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

@[expose] def decSqz3CAtom : CodeAtom := subAtom 1261 (kyber_slice_bytes% kyberDecapsNeonAtom 0x5bec 0x1a4)
theorem decSqz3CAtom_len : decSqz3CAtom.bytes.length = 0x1a4 := by decide +kernel
theorem decSqz3CAtom_norel : decSqz3CAtom.relocs = [] := rfl
theorem decSqz3CAtom_align : Nat.max decSqz3CAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decSqz3CAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
    CodeAtomLoaded decSqz3CAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x5bec#64)) := by
  rw [show decSqz3CAtom = subAtom 1261 decSqz3CAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x5bec) (len := 0x1a4)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

@[expose] def decSqz3DAtom : CodeAtom := subAtom 1262 (kyber_slice_bytes% kyberDecapsNeonAtom 0x5d90 0x1b0)
theorem decSqz3DAtom_len : decSqz3DAtom.bytes.length = 0x1b0 := by decide +kernel
theorem decSqz3DAtom_norel : decSqz3DAtom.relocs = [] := rfl
theorem decSqz3DAtom_align : Nat.max decSqz3DAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in theorem decSqz3DAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
    CodeAtomLoaded decSqz3DAtom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x5d90#64)) := by
  rw [show decSqz3DAtom = subAtom 1262 decSqz3DAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x5d90) (len := 0x1b0)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

set_option maxRecDepth 2000 in theorem rejWrapDec1Atom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
    CodeAtomLoaded rejWrapDec1Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x5f40#64)) := by
  rw [show rejWrapDec1Atom = subAtom 1004 rejWrapDec1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x5f40) (len := 0x334)
    kyberDecapsNeonAtom_bytes_len rejWrapDec1Atom_eq (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

theorem bupd_sqz4_504_keep8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hb0 : b0.length = 504) (hb1 : b1.length = 504) (hb2 : b2.length = 504) (hb3 : b3.length = 504)
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo (sp + 0x7770#64) .full (b0.take 8) ∗ (ptsToUninit (sp + 0x7778#64) 2008 ∗ rAfter)))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (sqz4 (sp + 0x7770#64) 504 .full b0 b1 b2 b3 ∗ rAfter))) post := by
  unfold sqz4
  rw [show (sp + 0x7770#64) + BitVec.ofNat 64 504 = sp + 0x7968#64 by bv_omega,
      show (sp + 0x7770#64) + BitVec.ofNat 64 (2 * 504) = sp + 0x7b60#64 by bv_omega,
      show (sp + 0x7770#64) + BitVec.ofNat 64 (3 * 504) = sp + 0x7d58#64 by bv_omega]
  have hb0_split : ptsTo (sp + 0x7770#64) .full b0 =
      (ptsTo (sp + 0x7770#64) .full (b0.take 8) ∗ ptsTo (sp + 0x7778#64) .full (b0.drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 b0]
    rw [AtomSep.ptsTo_append (by simp [hb0]), show (b0.take 8).length = 8 by simp [hb0], AtomSep.atomAddr_add_off_add sp 0x7770 8]
  rw [hb0_split]; simp only [AtomSep.sepConj_assoc]
  pull_sp sp [0x7778]; refine bupd_uninit_at_tail (by simp [hb0] : (b0.drop 8).length = 496) rfl ?_
  pull_sp sp [0x7968]; refine bupd_uninit_at_tail hb1 rfl ?_
  pull_sp sp [0x7b60]; refine bupd_uninit_at_tail hb2 rfl ?_
  pull_sp sp [0x7d58]; refine bupd_uninit_at_tail hb3 rfl ?_
  pull_sp_group sp [0x7770, 0x7778, 0x7968, 0x7b60, 0x7d58]
  have hmerge : (ptsToUninit (sp + 0x7778#64) 496 ∗ (ptsToUninit (sp + 0x7968#64) 504 ∗ (ptsToUninit (sp + 0x7b60#64) 504 ∗ ptsToUninit (sp + 0x7d58#64) 504))) = ptsToUninit (sp + 0x7778#64) 2008 := by
    symm; rw [show (2008 : Nat) = 496 + (504 + (504 + 504)) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x7778 496,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x7968 504,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x7b60 504]
  rw [AtomSep.sepConj_assoc (ptsTo (sp + 0x7770#64) .full (b0.take 8)), hmerge]
  exact AtomSep.Reaches.mono_pre (by sep_perm) hcont

theorem fold_sqz4_504 (sp : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8)) :
    (ptsTo (sp + 0x7770#64) .full b0 ∗ (ptsTo (sp + 0x7968#64) .full b1 ∗ (ptsTo (sp + 0x7b60#64) .full b2 ∗ ptsTo (sp + 0x7d58#64) .full b3))) =
      sqz4 (sp + 0x7770#64) 504 .full b0 b1 b2 b3 := by
  unfold sqz4
  rw [show (sp + 0x7770#64) + BitVec.ofNat 64 504 = sp + 0x7968#64 by bv_omega,
      show (sp + 0x7770#64) + BitVec.ofNat 64 (2 * 504) = sp + 0x7b60#64 by bv_omega,
      show (sp + 0x7770#64) + BitVec.ofNat 64 (3 * 504) = sp + 0x7d58#64 by bv_omega]

/-! ## 2. GPR-Base & `sp` Squeeze Stepper (`sym_sample_seg_safe`) -/

theorem evalAddr_reg_offset (rb : MachineRegs) (r : Arm64.Reg) (baseOff imm off0 : BitVec 64)
    (hr : rb.readReg64 r = rb.sp + baseOff) (hsum : baseOff + imm = off0) :
    AtomSep.evalAddrModePure rb (.Offset r imm) = (rb.sp + off0, none) := by
  dsimp only [AtomSep.evalAddrModePure]; rw [hr, BitVec.add_assoc, hsum]

theorem evalAddr_reg_uoffset (rb : MachineRegs) (r : Arm64.Reg) (baseOff imm off0 : BitVec 64)
    (hr : rb.readReg64 r = rb.sp + baseOff) (hsum : baseOff + imm = off0) :
    AtomSep.evalAddrModePure rb (.UnscaledOffset r imm) = (rb.sp + off0, none) := by
  dsimp only [AtomSep.evalAddrModePure]; rw [hr, BitVec.add_assoc, hsum]

private meta partial def fastRightAssocSep (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Option Lean.Expr) :=
  open Lean Meta in do
  let ec := e.cleanupAnnotations
  unless ec.isAppOfArity ``AtomSep.sepConj 2 do return (e, none)
  let lhs := ec.getArg! 0; let rhs := ec.getArg! 1
  if lhs.cleanupAnnotations.isAppOfArity ``AtomSep.sepConj 2 then
    let a := lhs.cleanupAnnotations.getArg! 0; let b := lhs.cleanupAnnotations.getArg! 1
    let h1 := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a b rhs
    let (e', h2?) ← fastRightAssocSep (mkApp2 (mkConst ``AtomSep.sepConj) a (mkApp2 (mkConst ``AtomSep.sepConj) b rhs))
    return (e', some (← match h2? with | some h2 => mkEqTrans h1 h2 | none => Pure.pure h1))
  else
    let (rhs', hR?) ← fastRightAssocSep rhs
    match hR? with
    | none => return (e, none)
    | some hR => return (mkApp2 (mkConst ``AtomSep.sepConj) lhs rhs',
        some (← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) lhs) hR))

private meta def chainOptEq (h1? : Option Lean.Expr) (h2 : Lean.Expr) : Lean.MetaM Lean.Expr :=
  match h1? with | none => Pure.pure h2 | some h1 => Lean.Meta.mkEqTrans h1 h2

private meta def resolveSpOrGprOffEx? (spExpr : Lean.Expr) (f34 : Array Lean.Expr)
    (addrExpr : Lean.Expr) : Option (Bool × Bool × Lean.Expr × Lean.Expr × Nat × Nat × Nat) := do
  let ac := addrExpr.cleanupAnnotations
  let (isUnsc, baseE, immE) ←
    if ac.isAppOfArity ``Arm64.AddrMode.Offset 2 then some (false, ac.getArg! 0, ac.getArg! 1)
    else if ac.isAppOfArity ``Arm64.AddrMode.UnscaledOffset 2 then some (true, ac.getArg! 0, ac.getArg! 1)
    else none
  let (_, immVal) ← KyberSampleKeccak0.evalGroundBvAny? immE
  let bc := baseE.cleanupAnnotations
  if bc.isConstOf ``Arm64.Reg.sp then
    guard (immVal < 2 ^ 64); some (true, isUnsc, baseE, immE, 0, immVal, immVal)
  else
    guard (bc.isAppOfArity ``Arm64.Reg.gpr 1)
    let (_, rIdx) ← KyberSampleKeccak0.evalGroundBvAny? (bc.getArg! 0); guard (rIdx < 31)
    let regVal := f34[rIdx]!.cleanupAnnotations
    guard (regVal.isAppOfArity ``HAdd.hAdd 6 && (regVal.getArg! 4).cleanupAnnotations == spExpr.cleanupAnnotations)
    let (_, baseOff) ← KyberSampleKeccak0.evalGroundBvAny? (regVal.getArg! 5)
    guard (baseOff + immVal < 2 ^ 64); some (false, isUnsc, baseE, immE, baseOff, immVal, baseOff + immVal)

private meta def tryFastSp16MVar? (subGoal : Lean.MVarId) (onExit midPost : Lean.Expr)
    (atomConst atomBytesExpr segLenExpr : Lean.Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf hsp16Prf : Lean.Expr)
    (spDecCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Bool × Lean.Expr × Nat × Nat × Lean.Expr × Lean.Expr))))
    (pc P : Lean.Expr) : Lean.MetaM (Option Lean.MVarId) :=
  open Lean Meta in do
  let segLen := rawBytes.size; let pcC := pc.cleanupAnnotations; let pC := P.cleanupAnnotations
  unless pcC.isAppOfArity ``HAdd.hAdd 6 && pC.isAppOfArity ``AtomSep.sepConj 2 do return none
  let baseExpr := pcC.getArg! 4
  let some (64, curOff) := KyberSampleKeccak0.evalGroundBvAny? (pcC.getArg! 5) | return none
  let ctxExpr := pC.getArg! 0; let rest1 := (pC.getArg! 1).cleanupAnnotations
  unless curOff + 4 ≤ segLen && ctxExpr.cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
         ctxExpr.cleanupAnnotations.getArg! 0 == atomConst && rest1.isAppOfArity ``AtomSep.sepConj 2 &&
         (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 do return none
  let plExpr := ctxExpr.cleanupAnnotations.getArg! 1
  let rbC := (rest1.getArg! 0).cleanupAnnotations.getArg! 0 |>.cleanupAnnotations
  let rTail := rest1.getArg! 1
  unless rbC.isAppOfArity ``MachineRegs.mk 35 && (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC
  let wU32 : UInt32 := rawBytes[curOff]!.toUInt32 ||| (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
    (rawBytes[curOff + 2]!.toUInt32 <<< 16) ||| (rawBytes[curOff + 3]!.toUInt32 <<< 24)
  let decOpt ← match (← spDecCacheRef.get)[wU32]? with
    | some c => Pure.pure c
    | none => let r ← KyberSampleKeccak0.decodeSpQ128Opcode? wU32; spDecCacheRef.modify (·.insert wU32 r); Pure.pure r
  let some (isLdr, vt, vtIdx, immNat, immE, hDecLit) := decOpt | return none
  let spExpr := f34[31]!
  subGoal.withContext do
    let targetAddr ← mkAppM ``HAdd.hAdd #[mkApp (mkConst ``MachineRegs.sp) rbC, immE]
    let (eR, hAssoc?) ← fastRightAssocSep rTail
    let some (isU, dq, val128, _, rAfter, hPullR) ← KyberSampleKeccak0.pullSpSlot? (!isLdr) spExpr targetAddr immNat eR | return none
    let hPull ← chainOptEq hAssoc? hPullR
    let offLit := mkNatLit curOff; let off4Lit := mkNatLit (curOff + 4)
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
    let hw ← mkExpectedTypeHint (← mkEqRefl wLit) (← mkEq (mkApp2 (mkConst ``Arm64.word32OfBytesLE) atomBytesExpr offLit) wLit)
    let hoffAl ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
    let hoff4 ← mkEqRefl off4Lit
    let nextPc := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat (curOff + 4))
    let spTargetAddr ← mkAppM ``HAdd.hAdd #[spExpr, AtomSep.SymExecImpl.mkBv64OfNat immNat]
    if isLdr then
      let rbNext := AtomSep.SymExecImpl.mkMachineRegsMk f34 (AtomSep.SymExecImpl.mkSimdRegsMk (sv32.set! vtIdx val128))
      let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNext) (← mkEq (mkApp3 (mkConst ``MachineRegs.writeVReg128) rbC vt val128) rbNext)
      let newSlot := mkApp3 (mkConst ``AtomSep.ptsTo) spTargetAddr dq (mkApp (mkConst ``Arm64.leBytes128) val128)
      let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbNext) (mkApp2 (mkConst ``AtomSep.sepConj) newSlot rAfter))
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal.getTag)
      subGoal.assign (mkAppN (mkConst ``KyberSampleKeccak0.step_seg_ldr128_sp)
        #[onExit, rTail, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit, vt, immE, dq, val128, rbC, rbNext, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf, hrb', hPull, nextMVar])
      return some nextMVar.mvarId!
    else
      let newVal := sv32[vtIdx]!
      let hval ← mkExpectedTypeHint (← mkEqRefl newVal) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt) newVal)
      let newSlot := mkApp3 (mkConst ``AtomSep.ptsTo) spTargetAddr (mkConst ``Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) newVal)
      let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbC) (mkApp2 (mkConst ``AtomSep.sepConj) newSlot rAfter))
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal.getTag)
      let prf := if isU then mkAppN (mkConst ``KyberSampleKeccak0.step_seg_str128_uninit_sp)
          #[onExit, rTail, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit, vt, immE, newVal, rbC, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf, hval, hPull, nextMVar]
        else mkAppN (mkConst ``KyberSampleKeccak0.step_seg_str128_sp)
          #[onExit, rTail, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit, vt, immE, val128, newVal, rbC, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf, hval, hPull, nextMVar]
      subGoal.assign prf; return some nextMVar.mvarId!

meta def tryFastGprBaseSimdMVar? (subGoal0 : Lean.MVarId) (onExit midPost : Lean.Expr)
    (atomConst atomBytesExpr segLenExpr : Lean.Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf hsp16Prf : Lean.Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Lean.Expr × Lean.Expr))))
    (pc P : Lean.Expr) : Lean.MetaM (Option Lean.MVarId) :=
  open Lean Meta in do
  let segLen := rawBytes.size; let pcC := pc.cleanupAnnotations; let pC := P.cleanupAnnotations
  unless pcC.isAppOfArity ``HAdd.hAdd 6 && pC.isAppOfArity ``AtomSep.sepConj 2 do return none
  let baseExpr := pcC.getArg! 4
  let some (64, curOff) := KyberSampleKeccak0.evalGroundBvAny? (pcC.getArg! 5) | return none
  let ctxExpr := pC.getArg! 0; let rest1 := (pC.getArg! 1).cleanupAnnotations
  unless curOff + 4 ≤ segLen && ctxExpr.cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
         ctxExpr.cleanupAnnotations.getArg! 0 == atomConst && rest1.isAppOfArity ``AtomSep.sepConj 2 &&
         (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 do return none
  let plExpr := ctxExpr.cleanupAnnotations.getArg! 1
  let regsAtom := rest1.getArg! 0; let rbC := regsAtom.cleanupAnnotations.getArg! 0 |>.cleanupAnnotations
  let rTail0 := rest1.getArg! 1
  unless rbC.isAppOfArity ``MachineRegs.mk 35 && (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC; let spExpr := f34[31]!
  let wU32 : UInt32 := rawBytes[curOff]!.toUInt32 ||| (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
    (rawBytes[curOff + 2]!.toUInt32 <<< 16) ||| (rawBytes[curOff + 3]!.toUInt32 <<< 24)
  let some (instExpr, hDecLit) ← KyberSampleStep.decodeCachedInstr? wU32 decCacheRef | return none
  let ic := instExpr.cleanupAnnotations
  subGoal0.withContext do
    let rbSpProj := mkApp (mkConst ``MachineRegs.sp) rbC
    let offLit := mkNatLit curOff; let off4Lit := mkNatLit (curOff + 4)
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
    let hw ← mkExpectedTypeHint (← mkEqRefl wLit) (← mkEq (mkApp2 (mkConst ``Arm64.word32OfBytesLE) atomBytesExpr offLit) wLit)
    let hoffAl ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
    let hoff4 ← mkEqRefl off4Lit
    let nextPc := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat (curOff + 4))
    let mkBvOff := AtomSep.SymExecImpl.mkBv64OfNat
    let fin0 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 0, none]
    let fin1 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 1, none]
    let mkHea (addr : Expr) (isSp isUnsc : Bool) (baseE immE : Expr) (baseOff : Nat) (off0E t0 : Expr) : MetaM Expr := do
      if isSp then
        let eaRhs ← mkAppOptM ``Prod.mk #[none, none, t0,
          ← mkAppOptM ``Option.none #[mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Arm64.Reg) AtomSep.SymExecImpl.bv64Type]]
        mkExpectedTypeHint (← mkEqRefl eaRhs) (← mkEq (mkApp2 (mkConst ``AtomSep.evalAddrModePure) rbC addr) eaRhs)
      else
        let baseOffE := mkBvOff baseOff
        let hr ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``HAdd.hAdd #[spExpr, baseOffE]))
          (← mkEq (mkApp2 (mkConst ``MachineRegs.readReg64) rbC baseE) (← mkAppM ``HAdd.hAdd #[rbSpProj, baseOffE]))
        let hsum ← mkExpectedTypeHint (← mkEqRefl off0E) (← mkEq (← mkAppM ``HAdd.hAdd #[baseOffE, immE]) off0E)
        return mkAppN (mkConst (if isUnsc then ``evalAddr_reg_uoffset else ``evalAddr_reg_offset))
          #[rbC, baseE, baseOffE, immE, off0E, hr, hsum]
    if ic.isAppOfArity ``Arm64.Instr.stpSimd 4 && (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 then
      let vt1 := ic.getArg! 1; let vt2 := ic.getArg! 2; let addr := ic.getArg! 3
      let some (_, vt1Idx) := KyberSampleKeccak0.evalGroundBvAny? vt1 | return none
      let some (_, vt2Idx) := KyberSampleKeccak0.evalGroundBvAny? vt2 | return none
      if let some (isSp, isUnsc, baseE, immE, baseOff, _, off0Nat) := resolveSpOrGprOffEx? spExpr f34 addr then
        let off0E := mkBvOff off0Nat; let off8E := mkBvOff (off0Nat + 8)
        let off16E := mkBvOff (off0Nat + 16); let off24E := mkBvOff (off0Nat + 24)
        let t0 ← mkAppM ``HAdd.hAdd #[rbSpProj, off0E]; let t8 ← mkAppM ``HAdd.hAdd #[rbSpProj, off8E]
        let t16 ← mkAppM ``HAdd.hAdd #[rbSpProj, off16E]; let t24 ← mkAppM ``HAdd.hAdd #[rbSpProj, off24E]
        let (eR, hAssoc?) ← fastRightAssocSep rTail0
        if let some (true, _, _, u0, rA0, hQ0) ← KyberSampleStep.pullSpSized? 8 true spExpr t0 off0Nat eR then
          if let some (true, _, _, u8, rA8, hQ8) ← KyberSampleStep.pullSpSized? 8 true spExpr t8 (off0Nat + 8) rA0 then
            if let some (true, _, _, u16, rA16, hQ16) ← KyberSampleStep.pullSpSized? 8 true spExpr t16 (off0Nat + 16) rA8 then
              if let some (true, _, _, _, rAfter, hQ24) ← KyberSampleStep.pullSpSized? 8 true spExpr t24 (off0Nat + 24) rA16 then
                let hea ← mkHea addr isSp isUnsc baseE immE baseOff off0E t0
                let hoff8 ← mkExpectedTypeHint (← mkEqRefl off8E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 8]) off8E)
                let hoff16 ← mkExpectedTypeHint (← mkEqRefl off16E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 16]) off16E)
                let hoff24 ← mkExpectedTypeHint (← mkEqRefl off24E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 24]) off24E)
                let c2 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u16) hQ24
                let c1 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u8) (← mkEqTrans hQ16 c2)
                let c0 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u0) (← mkEqTrans hQ8 c1)
                let hPull ← chainOptEq hAssoc? (← mkEqTrans hQ0 c0)
                let v1 := sv32[vt1Idx]!; let v2 := sv32[vt2Idx]!
                let hv1 ← mkExpectedTypeHint (← mkEqRefl v1) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt1) v1)
                let hv2 ← mkExpectedTypeHint (← mkEqRefl v2) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt2) v2)
                let mkSlot8 (offN : Nat) (vE finE : Expr) : MetaM Expr := do
                  return mkApp3 (mkConst ``AtomSep.ptsTo) (← mkAppM ``HAdd.hAdd #[spExpr, mkBvOff offN])
                    (mkConst ``Dfrac.full) (mkApp (mkConst ``Arm64.leBytes64) (mkApp2 (mkConst ``lane64) vE finE))
                let s0 ← mkSlot8 off0Nat v1 fin0; let s8 ← mkSlot8 (off0Nat + 8) v1 fin1
                let s16 ← mkSlot8 (off0Nat + 16) v2 fin0; let s24 ← mkSlot8 (off0Nat + 24) v2 fin1
                let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) s0 (mkApp2 (mkConst ``AtomSep.sepConj) s8 (mkApp2 (mkConst ``AtomSep.sepConj) s16 (mkApp2 (mkConst ``AtomSep.sepConj) s24 rAfter)))
                let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit nextPc (mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom nextTail)) midPost) (← subGoal0.getTag)
                subGoal0.assign (mkAppN (mkConst ``KyberSampleStep0.step_seg_stpq_uninit8_addr)
                  #[onExit, rTail0, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit, vt1, vt2, addr, off0E, off8E, off16E, off24E, v1, v2, rbC, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf, hea, hoff8, hoff16, hoff24, hv1, hv2, hPull, nextMVar])
                return some nextMVar.mvarId!
    if ic.isAppOfArity ``Arm64.Instr.strSimd 3 && (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 then
      let vt := ic.getArg! 1; let addr := ic.getArg! 2
      let some (_, vtIdx) := KyberSampleKeccak0.evalGroundBvAny? vt | return none
      if let some (isSp, isUnsc, baseE, immE, baseOff, _, off0Nat) := resolveSpOrGprOffEx? spExpr f34 addr then
        let off0E := mkBvOff off0Nat; let off8E := mkBvOff (off0Nat + 8)
        let t0 ← mkAppM ``HAdd.hAdd #[rbSpProj, off0E]; let t8 ← mkAppM ``HAdd.hAdd #[rbSpProj, off8E]
        let (eR, hAssoc?) ← fastRightAssocSep rTail0
        if let some (true, _, _, u0, rA0, hQ0) ← KyberSampleStep.pullSpSized? 8 true spExpr t0 off0Nat eR then
          if let some (true, _, _, _, rAfter, hQ8) ← KyberSampleStep.pullSpSized? 8 true spExpr t8 (off0Nat + 8) rA0 then
            let hea ← mkHea addr isSp isUnsc baseE immE baseOff off0E t0
            let hoff8 ← mkExpectedTypeHint (← mkEqRefl off8E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 8]) off8E)
            let hPull ← chainOptEq hAssoc? (← mkEqTrans hQ0 (← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u0) hQ8))
            let val := sv32[vtIdx]!
            let hval ← mkExpectedTypeHint (← mkEqRefl val) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt) val)
            let sp0 ← mkAppM ``HAdd.hAdd #[spExpr, off0E]; let sp8 ← mkAppM ``HAdd.hAdd #[spExpr, off8E]
            let s0 := mkApp3 (mkConst ``AtomSep.ptsTo) sp0 (mkConst ``Dfrac.full) (mkApp (mkConst ``Arm64.leBytes64) (mkApp2 (mkConst ``lane64) val fin0))
            let s8 := mkApp3 (mkConst ``AtomSep.ptsTo) sp8 (mkConst ``Dfrac.full) (mkApp (mkConst ``Arm64.leBytes64) (mkApp2 (mkConst ``lane64) val fin1))
            let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) s0 (mkApp2 (mkConst ``AtomSep.sepConj) s8 rAfter)
            let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit nextPc (mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom nextTail)) midPost) (← subGoal0.getTag)
            subGoal0.assign (mkAppN (mkConst ``KyberSampleStep0.step_seg_strq_uninit8_addr)
              #[onExit, rTail0, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit, vt, addr, off0E, off8E, val, rbC, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf, hea, hoff8, hval, hPull, nextMVar])
            return some nextMVar.mvarId!
    return none

meta def runSampleSegSafeChunk (mvarId0 : Lean.MVarId)
    (atomConst atomBytesExpr segLenExpr : Lean.Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf hsp16Prf : Lean.Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Lean.Expr × Lean.Expr))))
    (spDecCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Bool × Lean.Expr × Nat × Nat × Lean.Expr × Lean.Expr))))
    (stopOff maxSteps : Nat) : Lean.MetaM (Lean.MVarId × Nat × Bool) :=
  open Lean Meta in do
  let curGoal ← KyberSampleKeccak0.canonKeccakGoal mvarId0 atomConst
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    let onExit := goalTy.getArg! 0; let pc0 := goalTy.getArg! 1
    let P0 := goalTy.getArg! 2; let post := goalTy.getArg! 3
    if let some (_, _, off0, _) ← AtomSep.SymExecImpl.parseAtomPc? pc0 then
      if off0 == stopOff then return (curGoal, 0, true)
    let mPcNext ← mkFreshExprMVar AtomSep.SymExecImpl.bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``SepProp)
    let midPost := Expr.lam `pc' AtomSep.SymExecImpl.bv64Type
      (mkApp2 (mkConst ``AtomSep.sepConj)
        (mkApp (mkConst ``AtomSep.pure)
          (mkApp3 (mkConst ``Eq [Level.one]) AtomSep.SymExecImpl.bv64Type (.bvar 0) mPcNext))
        mPNext) .default
    let rawChunkTy := mkApp4 (mkConst ``Reaches) onExit pc0 P0 midPost
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0; let mut reachedStop := false
    while stepsDone < maxSteps do
      let ty := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pc := ty.getArg! 1; let P := ty.getArg! 2
      if let some (_, _, curOffCheck, _) ← subGoal.withContext (AtomSep.SymExecImpl.parseAtomPc? pc) then
        if curOffCheck == stopOff then reachedStop := true; break
      if let some nextSub ← KyberSampleKeccak0.tryFastPureMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf decCacheRef pc P then
        subGoal := nextSub
      else if let some nextSub ← KyberSampleStep.tryFastGprPureMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf decCacheRef pc P then
        subGoal := nextSub
      else if let some nextSub ← tryFastSp16MVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf hsp16Prf spDecCacheRef pc P then
        subGoal := nextSub
      else if let some nextSub ← tryFastGprBaseSimdMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf hsp16Prf decCacheRef pc P then
        subGoal := nextSub
      else if let some nextSub ← KyberSampleStep.tryFastSampleMemMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf hsp16Prf decCacheRef pc P then
        subGoal := nextSub
      else
        subGoal ← SimdStep.stepSingleMlkemInstr subGoal
        subGoal ← KyberSampleKeccak0.canonKeccakGoal subGoal atomConst
      stepsDone := stepsDone + 1
    subGoal ← AtomSep.SymExecImpl.finishStepCont subGoal (AtomSep.SymExecImpl.mkBv64OfNat 0) 0
      (normPcAndRegs := false) (reassocPre := true)
    subGoal ← KyberSampleKeccak0.canonKeccakGoal subGoal atomConst
    let (pcEnd, PEnd, endHit) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pcE := endTy.getArg! 1; let pE := endTy.getArg! 2
      let hit ← match ← AtomSep.SymExecImpl.parseAtomPc? pcE with
        | some (_, _, curOffCheck, _) => Pure.pure (curOffCheck == stopOff)
        | none => Pure.pure false
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "sym_sample_seg_safe: failed unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE, hit)
    if endHit then reachedStop := true
    let chunkPrf ← instantiateMVars mChunk; let chunkTy ← instantiateMVars rawChunkTy
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← Ntt1024Step.latchSegRegsAndFpsr mNext.mvarId!, stepsDone, reachedStop)

meta def symSampleSegSafeCore (mvarId0 : Lean.MVarId) (atomNm : Lean.Name)
    (hlenPrf hnorelPrf halPrf hsp16Prf : Lean.Expr) (stopOff : Nat)
    (chunkSize : Nat := 64) : Lean.MetaM Lean.MVarId :=
  AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
    let (atomConst, rawBytes) ← KyberSampleKeccak0.extractAtomBytesClean atomNm
    let segLenExpr := Lean.mkNatLit rawBytes.size
    let atomBytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomConst
    let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Lean.Expr × Lean.Expr)))
    let spDecCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Bool × Lean.Expr × Nat × Nat × Lean.Expr × Lean.Expr)))
    let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    for _ in [0 : 128] do
      let (nextGoal, stepsInChunk, reachedStop) ←
        runSampleSegSafeChunk curGoal atomConst atomBytesExpr segLenExpr rawBytes
          hlenPrf hnorelPrf halPrf hsp16Prf decCacheRef spDecCacheRef stopOff chunkSize
      curGoal := nextGoal
      if reachedStop || stepsInChunk == 0 then break
    return curGoal

elab "sym_sample_seg_safe" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace hsp16Id:ident ppSpace "to" ppSpace stopStx:num : tactic =>
  open Lean Elab Tactic Meta in
  withMainContext do
    let hlen := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorel := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let hal := mkConst (← resolveGlobalConstNoOverload halId)
    let hsp16 ← elabTerm hsp16Id none
    replaceMainGoal [← symSampleSegSafeCore (← getMainGoal) (← resolveGlobalConstNoOverload atomId)
      hlen hnorel hal hsp16 stopStx.getNat]

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a
