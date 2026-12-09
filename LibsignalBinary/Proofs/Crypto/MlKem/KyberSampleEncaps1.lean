/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

/-!
# Kyber-1024 Encaps `SampleNTT` Initial 3-Block Squeeze, Reject, & Clamp (`KyberSampleEncaps1`)

Steps `kyberEncapsNeonAtom` from `+0x1e90` (`SQUEEZE3` entry) through the 12-block (`2016`-B)
dual-lane rate-21 extraction (`+0x1e90..+0x25d0`), the 4-lane `21`-chunk `rejWrap_enc1_ok`
(`+0x25d0..+0x2904`), and `rejClampEnc1_ok` (`+0x2904 -> +0x3780 | +0x29bc`), establishing
`RowClampedInv rho i 0` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps1

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  KeccakState keccakF1600 keccakAbsorb keccakPermuteN
  shake128FirstBlocks
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rejSlotClampedInv_init shake128FirstBlocks_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane lane64_dualLane
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  lane64_simdZip1_2d lane64_simdZip2_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (
  rejWrapEnc1Atom rejWrapEnc1Atom_eq rejClampEnc1Atom cnts4 slots4 sqz4
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (RejWrapKeep rejWrap_enc1_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (
  rejClampEnc1Atom_sub ClampKeepGpr cnts4_sp_eq clamp1SpillsEnc rejClampEnc1_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap ptsToUninit_eq_uninit8Range
  rate21LanesAt fold_rate21LanesAt fold_rate21_three
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail replicate_2176_eq_four_slots544
  rej_init3_clamped RowClampedInv enter_seg_block exit_seg_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed lane64_zext64_0 shake128FirstBlocks_three_of_absorb
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc (encK5VState)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  EncapsSampleCtx encRowConsts encRowScratchUninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (
  spDual spU16 EncMidRegs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0 (encAfterK5Spills)

attribute [local irreducible]
  keccakF1600 keccakAbsorb
  Arm64.leBytes64 Arm64.leBytes128 dualLane
  Ntt1024Base.simdZip1_2d Ntt1024Base.simdZip2_2d
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128FirstBlocks

/-! ## 1. Post-Squeeze GPR Invariant, Extra-Loop Header State, & Framing Bridges -/

/-- GPR invariant maintained from `+0x25d0` through `+0x3780` (with `x1 = i + 1`). -/
@[expose] def EncPostSqueezeRegs (pl : LinkPlacement) (sp fp : BitVec 64) (i : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧
  rb.x1 = BitVec.ofNat 64 (i + 1) ∧
  rb.x19 = sp + 0x0a30#64 ∧
  rb.x20 = BitVec.ofNat 64 i ∧
  rb.x21 = pl.atomAddr keccakRcAtom.id ∧
  rb.x22 = sp + 0x68c0#64 ∧
  rb.x23 = (sp + 0x68c0#64) + 11#64 ∧
  rb.x24 = sp + 0x69c8#64 ∧
  rb.x25 = 256#64 ∧
  rb.x26 = sp + 0x60c0#64 ∧
  rb.x27 = 544#64 ∧
  rb.x29 = fp

theorem EncPostSqueezeRegs.of_wrapKeep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : EncPostSqueezeRegs pl sp fp i rb) (hk : RejWrapKeep rb rb') :
    EncPostSqueezeRegs pl sp fp i rb' := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _, _⟩
  exact ⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21,
         e22.trans h22, e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26,
         e27.trans h27, e29.trans h29⟩

theorem EncPostSqueezeRegs.of_clampKeep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : EncPostSqueezeRegs pl sp fp i rb) (hk : ClampKeepGpr rb rb') :
    EncPostSqueezeRegs pl sp fp i rb' := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _⟩
  exact ⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21,
         e22.trans h22, e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26,
         e27.trans h27, e29.trans h29⟩

@[simp] theorem lane64_zext64_fin0 (w : BitVec 64) :
    lane64 (w.zeroExtend 128) 0 = w :=
  lane64_zext64_0 w

/-- Enter an outer 4-lane `rejWrap` sub-atom at `startOff`. -/
theorem enter_wrap_block {onExit : ProcessOutcome → Prop}
    {ctx c4 q4 s4 rAfter : SepProp} [SepPersistent ctx]
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hsub : CodeAtomLoaded parent pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb ∗ c4 ∗ q4 ∗ s4 ∗ (rAfter ∗ ctx)) post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
      (ctx ∗ (regsOwn rb ∗ (c4 ∗ (q4 ∗ (s4 ∗ rAfter))))) post := by
  refine enter_seg_block startOff hcode hsub ?_
  rw [BitVec.add_zero]
  exact AtomSep.Reaches.mono_pre (by sep_perm) hstep

/-- Exit an outer 4-lane `rejWrap` sub-atom at `startOff + relOff`, placing `q4` at the head. -/
theorem exit_wrap_block {onExit : ProcessOutcome → Prop}
    {ctx c4' q4 s4' rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff))
      (ctx ∗ (regsOwn rb' ∗ (q4 ∗ (c4' ∗ (s4' ∗ rAfter))))) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id +
        BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb' ∗ c4' ∗ q4 ∗ s4' ∗ (rAfter ∗ ctx)) post := by
  refine AtomSep.Reaches.mono_pre ?_
    (exit_seg_block (ctx := ctx) (parent := parent) (seg := seg) startOff relOff hcont)
  sep_perm

/-- Enter a 2-arg `rejClamp1` sub-atom at `startOff`. -/
theorem enter_clamp1_block {onExit : ProcessOutcome → Prop}
    {ctx c4 spills rAfter : SepProp} [SepPersistent ctx]
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hsub : CodeAtomLoaded parent pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb ∗ c4 ∗ spills ∗ (rAfter ∗ ctx)) post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
      (ctx ∗ (regsOwn rb ∗ (c4 ∗ (spills ∗ rAfter)))) post := by
  refine enter_seg_block startOff hcode hsub ?_
  rw [BitVec.add_zero]
  exact AtomSep.Reaches.mono_pre (by sep_perm) hstep

/-- Exit a 2-arg `rejClamp1` sub-atom at `startOff + relOff`. -/
theorem exit_clamp1_block {onExit : ProcessOutcome → Prop}
    {ctx c4' spills rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff))
      (ctx ∗ (regsOwn rb' ∗ (c4' ∗ (spills ∗ rAfter)))) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id +
        BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb' ∗ c4' ∗ spills ∗ (rAfter ∗ ctx)) post := by
  refine AtomSep.Reaches.mono_pre ?_
    (exit_seg_block (ctx := ctx) (parent := parent) (seg := seg) startOff relOff hcont)
  sep_perm

@[expose] def encExtraHdrVState (rb : MachineRegs) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane p01_0 p01_1 22 ∧
  rb.simd.v1 = dualLane p01_0 p01_1 0 ∧
  rb.simd.v2 = dualLane p23_0 p23_1 12 ∧
  rb.simd.v3 = dualLane p01_0 p01_1 4 ∧
  rb.simd.v4 = dualLane p01_0 p01_1 10 ∧
  rb.simd.v5 = dualLane p01_0 p01_1 20 ∧
  rb.simd.v6 = dualLane p01_0 p01_1 23 ∧
  rb.simd.v7 = dualLane p01_0 p01_1 9 ∧
  rb.simd.v8 = dualLane p01_0 p01_1 1 ∧
  rb.simd.v9 = dualLane p01_0 p01_1 8 ∧
  rb.simd.v11 = dualLane p23_0 p23_1 14 ∧
  rb.simd.v13 = dualLane p01_0 p01_1 24 ∧
  rb.simd.v14 = dualLane p01_0 p01_1 13 ∧
  rb.simd.v15 = dualLane p01_0 p01_1 2 ∧
  rb.simd.v16 = dualLane p01_0 p01_1 17 ∧
  rb.simd.v17 = dualLane p01_0 p01_1 16 ∧
  rb.simd.v18 = dualLane p23_0 p23_1 20 ∧
  rb.simd.v20 = dualLane p23_0 p23_1 13 ∧
  rb.simd.v21 = dualLane p23_0 p23_1 19 ∧
  rb.simd.v22 = dualLane p01_0 p01_1 7 ∧
  rb.simd.v23 = dualLane p23_0 p23_1 22 ∧
  rb.simd.v25 = dualLane p01_0 p01_1 11 ∧
  rb.simd.v26 = dualLane p01_0 p01_1 12 ∧
  rb.simd.v28 = dualLane p01_0 p01_1 18 ∧
  rb.simd.v29 = dualLane p01_0 p01_1 21 ∧
  rb.simd.v30 = dualLane p23_0 p23_1 6 ∧
  rb.simd.v31 = dualLane p23_0 p23_1 21

@[expose] def encExtraHdrSpills (sp : BitVec 64) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x460 p23_0 p23_1 20 ∗ spDual sp 0x470 p01_0 p01_1 20 ∗
  spDual sp 0x480 p01_0 p01_1 0 ∗ spDual sp 0x490 p01_0 p01_1 16 ∗ spDual sp 0x4a0 p23_0 p23_1 0 ∗
  spDual sp 0x4b0 p01_0 p01_1 10 ∗ spDual sp 0x4c0 p01_0 p01_1 11 ∗
  spDual sp 0x4d0 p01_0 p01_1 8 ∗ spDual sp 0x4e0 p23_0 p23_1 21 ∗
  spDual sp 0x4f0 p01_0 p01_1 21 ∗ spDual sp 0x6d0 p23_0 p23_1 22 ∗
  spDual sp 0x6e0 p01_0 p01_1 5 ∗ spDual sp 0x6f0 p23_0 p23_1 17 ∗
  spDual sp 0x700 p23_0 p23_1 12 ∗ spDual sp 0x710 p23_0 p23_1 18 ∗
  spDual sp 0x720 p01_0 p01_1 17 ∗ spDual sp 0x730 p01_0 p01_1 6 ∗
  spDual sp 0x740 p01_0 p01_1 12 ∗ spDual sp 0x750 p01_0 p01_1 18 ∗
  spDual sp 0x760 p01_0 p01_1 14 ∗ spDual sp 0x790 p23_0 p23_1 15 ∗
  spDual sp 0x7a0 p23_0 p23_1 16 ∗ spDual sp 0x7b0 p23_0 p23_1 7 ∗ spDual sp 0x7c0 p23_0 p23_1 8 ∗
  spDual sp 0x7f0 p23_0 p23_1 11 ∗ spDual sp 0x810 p23_0 p23_1 23 ∗
  spDual sp 0x820 p01_0 p01_1 23 ∗ spDual sp 0x840 p23_0 p23_1 2 ∗
  spDual sp 0x850 p01_0 p01_1 15 ∗ spDual sp 0x860 p01_0 p01_1 1 ∗
  spDual sp 0x870 p23_0 p23_1 10 ∗ spDual sp 0x880 p23_0 p23_1 1 ∗
  spDual sp 0x890 p01_0 p01_1 19 ∗ spDual sp 0x8a0 p01_0 p01_1 7 ∗
  spDual sp 0x8b0 p01_0 p01_1 13 ∗ spDual sp 0x8c0 p01_0 p01_1 22 ∗
  spDual sp 0x8d0 p23_0 p23_1 3 ∗ spDual sp 0x8e0 p23_0 p23_1 5 ∗ spDual sp 0x930 p01_0 p01_1 9 ∗
  spDual sp 0x940 p23_0 p23_1 24 ∗ spDual sp 0x950 p01_0 p01_1 3 ∗
  spDual sp 0x960 p01_0 p01_1 24 ∗ spDual sp 0x970 p23_0 p23_1 9 ∗ spDual sp 0x980 p23_0 p23_1 4 ∗
  spDual sp 0x990 p01_0 p01_1 2 ∗ spDual sp 0x9a0 p01_0 p01_1 4 ∗ spU16 sp 0x0f0 ∗
  spU16 sp 0x100 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗
  spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗
  spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗
  spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗
  spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗
  spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗ spU16 sp 0x320 ∗
  spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗
  spU16 sp 0x380 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗
  spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x410 ∗
  spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗ spU16 sp 0x450 ∗ spU16 sp 0x500 ∗
  spU16 sp 0x510 ∗ spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗
  spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗
  spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗
  spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗
  spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x680 ∗ spU16 sp 0x690 ∗
  spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗ spU16 sp 0x770 ∗ spU16 sp 0x780 ∗
  spU16 sp 0x7d0 ∗ spU16 sp 0x830 ∗ spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x910 ∗
  spU16 sp 0x920

@[expose] def encSqueeze3Atom : CodeAtom :=
  subAtom 1109 (kyber_slice_bytes% kyberEncapsNeonAtom 0x1e90 0x740)
theorem encSqueeze3Atom_len : encSqueeze3Atom.bytes.length = 0x740 := by decide +kernel
theorem encSqueeze3Atom_norel : encSqueeze3Atom.relocs = [] := rfl
theorem encSqueeze3Atom_align : Nat.max encSqueeze3Atom.align 4 % 4 = 0 := rfl

theorem encSqueeze3Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encSqueeze3Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)) := by
  rw [show encSqueeze3Atom = subAtom 1109 encSqueeze3Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x1e90) (len := 0x740)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl

@[expose] def encSqz3AAtom : CodeAtom :=
  subAtom 1160 (kyber_slice_bytes% kyberEncapsNeonAtom 0x1e90 0x1d0)
theorem encSqz3AAtom_len : encSqz3AAtom.bytes.length = 0x1d0 := by decide +kernel
theorem encSqz3AAtom_norel : encSqz3AAtom.relocs = [] := rfl
theorem encSqz3AAtom_align : Nat.max encSqz3AAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in
theorem encSqz3AAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encSqz3AAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)) := by
  rw [show encSqz3AAtom = subAtom 1160 encSqz3AAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x1e90) (len := 0x1d0)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl

@[expose] def encSqz3BAtom : CodeAtom :=
  subAtom 1161 (kyber_slice_bytes% kyberEncapsNeonAtom 0x2060 0x1d0)
theorem encSqz3BAtom_len : encSqz3BAtom.bytes.length = 0x1d0 := by decide +kernel
theorem encSqz3BAtom_norel : encSqz3BAtom.relocs = [] := rfl
theorem encSqz3BAtom_align : Nat.max encSqz3BAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in
theorem encSqz3BAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encSqz3BAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x2060#64)) := by
  rw [show encSqz3BAtom = subAtom 1161 encSqz3BAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x2060) (len := 0x1d0)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl

@[expose] def encSqz3CAtom : CodeAtom :=
  subAtom 1162 (kyber_slice_bytes% kyberEncapsNeonAtom 0x2230 0x1d0)
theorem encSqz3CAtom_len : encSqz3CAtom.bytes.length = 0x1d0 := by decide +kernel
theorem encSqz3CAtom_norel : encSqz3CAtom.relocs = [] := rfl
theorem encSqz3CAtom_align : Nat.max encSqz3CAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in
theorem encSqz3CAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encSqz3CAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x2230#64)) := by
  rw [show encSqz3CAtom = subAtom 1162 encSqz3CAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x2230) (len := 0x1d0)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl

@[expose] def encSqz3DAtom : CodeAtom :=
  subAtom 1163 (kyber_slice_bytes% kyberEncapsNeonAtom 0x2400 0x1d0)
theorem encSqz3DAtom_len : encSqz3DAtom.bytes.length = 0x1d0 := by decide +kernel
theorem encSqz3DAtom_norel : encSqz3DAtom.relocs = [] := rfl
theorem encSqz3DAtom_align : Nat.max encSqz3DAtom.align 4 % 4 = 0 := rfl
set_option maxRecDepth 2000 in
theorem encSqz3DAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encSqz3DAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x2400#64)) := by
  rw [show encSqz3DAtom = subAtom 1163 encSqz3DAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x2400) (len := 0x1d0)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl

set_option maxRecDepth 2000 in
theorem rejWrapEnc1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded rejWrapEnc1Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x25d0#64)) := by
  rw [show rejWrapEnc1Atom = subAtom 1002 rejWrapEnc1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x25d0) (len := 0x334)
    kyberEncapsNeonAtom_bytes_len rejWrapEnc1Atom_eq (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl

private theorem bupd_sqz4_504_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hb0 : b0.length = 504) (hb1 : b1.length = 504) (hb2 : b2.length = 504) (hb3 : b3.length = 504)
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (ptsToUninit (sp + 0x70e0#64) 2016 ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (sqz4 (sp + 0x70e0#64) 504 .full b0 b1 b2 b3 ∗ rAfter))) post := by
  unfold sqz4
  rw [show (sp + 0x70e0#64) + BitVec.ofNat 64 504 = sp + 0x72d8#64 by bv_omega,
      show (sp + 0x70e0#64) + BitVec.ofNat 64 (2 * 504) = sp + 0x74d0#64 by bv_omega,
      show (sp + 0x70e0#64) + BitVec.ofNat 64 (3 * 504) = sp + 0x76c8#64 by bv_omega]
  simp only [AtomSep.sepConj_assoc]
  refine bupd_uninit_at_tail hb0 rfl ?_
  pull_sp sp [0x72d8]
  refine bupd_uninit_at_tail hb1 rfl ?_
  pull_sp sp [0x74d0]
  refine bupd_uninit_at_tail hb2 rfl ?_
  pull_sp sp [0x76c8]
  refine bupd_uninit_at_tail hb3 rfl ?_
  pull_sp_group sp [0x70e0, 0x72d8, 0x74d0, 0x76c8]
  have hmerge :
      (ptsToUninit (sp + 0x70e0#64) 504 ∗
        (ptsToUninit (sp + 0x72d8#64) 504 ∗
          (ptsToUninit (sp + 0x74d0#64) 504 ∗ ptsToUninit (sp + 0x76c8#64) 504))) =
        ptsToUninit (sp + 0x70e0#64) 2016 := by
    symm
    rw [show (2016 : Nat) = 504 + (504 + (504 + 504)) from rfl,
        AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x70e0 504,
        AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x72d8 504,
        AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x74d0 504]
  rw [hmerge]
  exact hcont

private theorem fold_sqz4_504 (sp : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8)) :
    (ptsTo (sp + 0x70e0#64) .full b0 ∗
      (ptsTo (sp + 0x72d8#64) .full b1 ∗
        (ptsTo (sp + 0x74d0#64) .full b2 ∗ ptsTo (sp + 0x76c8#64) .full b3))) =
      sqz4 (sp + 0x70e0#64) 504 .full b0 b1 b2 b3 := by
  unfold sqz4
  rw [show (sp + 0x70e0#64) + BitVec.ofNat 64 504 = sp + 0x72d8#64 by bv_omega,
      show (sp + 0x70e0#64) + BitVec.ofNat 64 (2 * 504) = sp + 0x74d0#64 by bv_omega,
      show (sp + 0x70e0#64) + BitVec.ofNat 64 (3 * 504) = sp + 0x76c8#64 by bv_omega]

private theorem cnts4_60c0_eq (sp : BitVec 64) (s0 s1 s2 s3 : Nat) :
    cnts4 (sp + 0x60c0#64) s0 s1 s2 s3 =
      (ptsTo (sp + 0x60c0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s0)) ∗
       ptsTo (sp + 0x60c8#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s1)) ∗
       ptsTo (sp + 0x60d0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s2)) ∗
       ptsTo (sp + 0x60d8#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s3))) :=
  cnts4_sp_eq sp 0x60c0 s0 s1 s2 s3

private theorem fold_grp_rate21 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom grp rAfter : SepProp} {sp : BitVec 64} (startOff : Nat) (s : KeccakState)
    {post : BitVec 64 → SepProp} (heq : grp = rate21LanesAt sp startOff s)
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗
        (ptsTo (sp + BitVec.ofNat 64 startOff) .full
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate 21 s) ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (grp ∗ rAfter))) post := by
  rw [heq, fold_rate21LanesAt]; exact hcont

local macro "fold_sqz21 " sp:term:max ppSpace off:num ppSpace st:term : tactic =>
  `(tactic| (
    pull_sp8_group $sp $off 21
    refine fold_grp_rate21 $off $st
      (by simp only [lane64_simdZip1_2d, lane64_simdZip2_2d, lane64_dualLane, lane64_zext64_fin0,
            Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]; rfl) ?_))

private theorem bupd_encExtraHdr_to_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64}
    {p01_0 p01_1 p23_0 p23_1 : KeccakState} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (encRowScratchUninit sp ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (encExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post := by
  unfold encExtraHdrSpills spDual spU16
  flat_sp
  prep_sp16 sp [] [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7f0, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0]
  change Reaches onExit pc (ctx ∗ (regsAtom ∗ (encRowScratchUninit sp ∗ _))) post
  exact AtomSep.Reaches.mono_pre (by sep_perm) hcont

/-! ## 2. Initial 3-Block Squeeze, Reject, & Clamp (`+0x1e90 -> +0x3780 | +0x29bc`) -/

private def encSqzExitVState (rb : MachineRegs)
    (p01_0 p01_1 p23_0 p23_1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane p01_0 p01_1 22 ∧ rb.simd.v1 = dualLane p01_0 p01_1 0 ∧
  rb.simd.v2 = dualLane p23_0 p23_1 12 ∧ rb.simd.v5 = dualLane p01_0 p01_1 20 ∧
  rb.simd.v8 = dualLane p01_0 p01_1 1 ∧ rb.simd.v15 = dualLane p01_0 p01_1 2 ∧
  rb.simd.v16 = dualLane p01_0 p01_1 17 ∧ rb.simd.v17 = dualLane p01_0 p01_1 16 ∧
  rb.simd.v18 = dualLane p23_0 p23_1 20 ∧ rb.simd.v20 = dualLane p23_0 p23_1 13 ∧
  rb.simd.v21 = dualLane p23_0 p23_1 19 ∧ rb.simd.v26 = dualLane p01_0 p01_1 12 ∧
  rb.simd.v28 = dualLane p01_0 p01_1 18 ∧ rb.simd.v30 = dualLane p23_0 p23_1 6

private def encPostSqzRest (sp : BitVec 64)
    (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x460 p23_0 p23_1 20 ∗ spDual sp 0x470 p01_0 p01_1 20 ∗
  spDual sp 0x480 p01_0 p01_1 0 ∗ spDual sp 0x490 p01_0 p01_1 16 ∗ spDual sp 0x4a0 p23_0 p23_1 0 ∗
  spDual sp 0x6e0 p01_0 p01_1 5 ∗ spDual sp 0x6f0 p23_0 p23_1 17 ∗
  spDual sp 0x700 p23_0 p23_1 12 ∗ spDual sp 0x710 p23_0 p23_1 18 ∗
  spDual sp 0x720 p01_0 p01_1 17 ∗ spDual sp 0x730 p01_0 p01_1 6 ∗
  spDual sp 0x740 p01_0 p01_1 12 ∗ spDual sp 0x750 p01_0 p01_1 18 ∗
  spDual sp 0x760 p01_0 p01_1 14 ∗ spDual sp 0x790 p23_0 p23_1 15 ∗
  spDual sp 0x7a0 p23_0 p23_1 16 ∗ spDual sp 0x7b0 p23_0 p23_1 7 ∗ spDual sp 0x7c0 p23_0 p23_1 8 ∗
  spDual sp 0x7f0 p23_0 p23_1 11 ∗ spDual sp 0x810 p23_0 p23_1 23 ∗
  spDual sp 0x840 p23_0 p23_1 2 ∗ spDual sp 0x850 p01_0 p01_1 15 ∗
  spDual sp 0x860 p01_0 p01_1 1 ∗ spDual sp 0x870 p23_0 p23_1 10 ∗
  spDual sp 0x880 p23_0 p23_1 1 ∗ spDual sp 0x890 p01_0 p01_1 19 ∗
  spDual sp 0x8c0 p01_0 p01_1 22 ∗ spDual sp 0x8d0 p23_0 p23_1 3 ∗
  spDual sp 0x8e0 p23_0 p23_1 5 ∗ spDual sp 0x940 p23_0 p23_1 24 ∗
  spDual sp 0x950 p01_0 p01_1 3 ∗ spDual sp 0x970 p23_0 p23_1 9 ∗
  spDual sp 0x980 p23_0 p23_1 4 ∗ spDual sp 0x990 p01_0 p01_1 2 ∗ spU16 sp 0x0f0 ∗
  spU16 sp 0x100 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗
  spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗
  spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗
  spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗
  spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗
  spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗ spU16 sp 0x320 ∗
  spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗
  spU16 sp 0x380 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗
  spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x410 ∗
  spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗ spU16 sp 0x450 ∗ spU16 sp 0x500 ∗
  spU16 sp 0x510 ∗ spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗
  spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗
  spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗
  spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗
  spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x680 ∗ spU16 sp 0x690 ∗
  spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗ spU16 sp 0x770 ∗ spU16 sp 0x780 ∗
  spU16 sp 0x7d0 ∗ spU16 sp 0x830 ∗ spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x910

private theorem bupd_clamp1_postSqz_to_extraHdr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64}
    {p01_0 p01_1 p23_0 p23_1 : KeccakState} {w11 : BitVec 128} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (encExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗
        (clamp1SpillsEnc sp
           (dualLane p01_0 p01_1 4) (dualLane p01_0 p01_1 10) (dualLane p01_0 p01_1 23)
           (dualLane p01_0 p01_1 9) (dualLane p01_0 p01_1 8) w11
           (dualLane p01_0 p01_1 24) (dualLane p01_0 p01_1 13) (dualLane p01_0 p01_1 7)
           (dualLane p23_0 p23_1 22) (dualLane p01_0 p01_1 11)
           (dualLane p01_0 p01_1 21) (dualLane p23_0 p23_1 21) ∗
         (encPostSqzRest sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter)))) post := by
  unfold clamp1SpillsEnc encPostSqzRest spDual spU16
  flat_sp
  prep_sp16 sp [0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7f0, 0x810, 0x820, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0] [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x770, 0x780, 0x7d0, 0x830, 0x8f0, 0x900, 0x910, 0x920]
  change Reaches onExit pc (ctx ∗ (regsAtom ∗ (encExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ _))) post
  exact AtomSep.Reaches.mono_pre (by sep_perm) hcont

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem enc_squeeze3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hmid : EncMidRegs pl sp fp i rb)
    (hv5 : encK5VState rb (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)))
    (hcont : ∀ (rbSqz : MachineRegs) (w920 : BitVec 128),
      let p01_0 := keccakPermuteN 2 s0_0; let p01_1 := keccakPermuteN 2 s1_0
      let p23_0 := keccakPermuteN 2 s2_0; let p23_1 := keccakPermuteN 2 s3_0
      EncPostSqueezeRegs pl sp fp i rbSqz → rbSqz.x8 = 0#64 → rbSqz.x9 = (sp + 0x70e0#64) + 11#64 →
      encSqzExitVState rbSqz p01_0 p01_1 p23_0 p23_1 →
      w920 = dualLane p23_0 p23_1 14 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x25d0#64)
        (ctx ∗ (regsOwn rbSqz ∗
          (encRowConsts sp dqE8 rho ∗
           (sqz4 (sp + 0x70e0#64) 504 .full
              (shake128FirstBlocks (shake128Seed rho i 0) 3)
              (shake128FirstBlocks (shake128Seed rho i 1) 3)
              (shake128FirstBlocks (shake128Seed rho i 2) 3)
              (shake128FirstBlocks (shake128Seed rho i 3) 3) ∗
            (clamp1SpillsEnc sp
               (dualLane p01_0 p01_1 4) (dualLane p01_0 p01_1 10) (dualLane p01_0 p01_1 23)
               (dualLane p01_0 p01_1 9) (dualLane p01_0 p01_1 8) w920
               (dualLane p01_0 p01_1 24) (dualLane p01_0 p01_1 13) (dualLane p01_0 p01_1 7)
               (dualLane p23_0 p23_1 22) (dualLane p01_0 p01_1 11)
               (dualLane p01_0 p01_1 21) (dualLane p23_0 p23_1 21) ∗
             (encPostSqzRest sp p01_0 p01_1 p23_0 p23_1 ∗ R)))))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)
      (ctx ∗ (regsOwn rb ∗
        (encRowConsts sp dqE8 rho ∗
         (encAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗
          (ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))))) post := by
  have hu252 : ptsToUninit (sp + 0x70e0#64) 2016 =
      KyberSampleStep0.uninit8Range sp 0x70e0 252 :=
    ptsToUninit_eq_uninit8Range (sp := sp) 0x70e0 252 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu252
  rw [hu252]; clear hu252
  rcases hmid with ⟨hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv5 with ⟨w5_0, w5_1, w5_2, w5_3, w5_4, w5_5, w5_6, w5_7, w5_8, w5_9, w5_10, w5_11, w5_12, w5_13, w5_14, w5_15, w5_16⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29
  dsimp only at w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 w5_11 w5_12 w5_13 w5_14 w5_15 w5_16
  cases hsp.symm; subst hx20 w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 w5_11 w5_12 w5_13 w5_14 w5_15 w5_16
  unfold encRowConsts encAfterK5Spills spDual spU16
  dsimp only; flat_sp
  refine enter_seg_block 0x1e90 hctx.code (encSqz3AAtom_sub pl) ?_
  sym_sample_seg_safe encSqz3AAtom encSqz3AAtom_len encSqz3AAtom_norel encSqz3AAtom_align hsp16 to 0x1d0
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  exit_seg 0x1e90 0x1d0; flat_sp; rw [hrbS1]
  refine enter_seg_block 0x2060 hctx.code (encSqz3BAtom_sub pl) ?_
  sym_sample_seg_safe encSqz3BAtom encSqz3BAtom_len encSqz3BAtom_norel encSqz3BAtom_align hsp16 to 0x1d0
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  exit_seg 0x2060 0x1d0; flat_sp; rw [hrbS2]
  refine enter_seg_block 0x2230 hctx.code (encSqz3CAtom_sub pl) ?_
  sym_sample_seg_safe encSqz3CAtom encSqz3CAtom_len encSqz3CAtom_norel encSqz3CAtom_align hsp16 to 0x1d0
  refine bind_regs_code fun rbS3 hrbS3 => ?_
  exit_seg 0x2230 0x1d0; flat_sp; rw [hrbS3]
  refine enter_seg_block 0x2400 hctx.code (encSqz3DAtom_sub pl) ?_
  sym_sample_seg_safe encSqz3DAtom encSqz3DAtom_len encSqz3DAtom_norel encSqz3DAtom_align hsp16 to 0x1d0
  refine bind_regs_code fun rbSqz hrbSqz => ?_
  exit_seg 0x2400 0x1d0; flat_sp
  fold_sqz21 sp 0x70e0 s0_0; fold_sqz21 sp 0x7188 (keccakF1600 s0_0); fold_sqz21 sp 0x7230 (keccakF1600 (keccakF1600 s0_0))
  fold_sqz21 sp 0x72d8 s1_0; fold_sqz21 sp 0x7380 (keccakF1600 s1_0); fold_sqz21 sp 0x7428 (keccakF1600 (keccakF1600 s1_0))
  fold_sqz21 sp 0x74d0 s2_0; fold_sqz21 sp 0x7578 (keccakF1600 s2_0); fold_sqz21 sp 0x7620 (keccakF1600 (keccakF1600 s2_0))
  fold_sqz21 sp 0x76c8 s3_0; fold_sqz21 sp 0x7770 (keccakF1600 s3_0); fold_sqz21 sp 0x7818 (keccakF1600 (keccakF1600 s3_0))
  pull_sp_group sp [0x70e0, 0x7188, 0x7230]
  rw [fold_rate21_three (sp := sp) (startOff := 0x70e0), shake128FirstBlocks_three_of_absorb hs0]
  pull_sp_group sp [0x72d8, 0x7380, 0x7428]
  rw [fold_rate21_three (sp := sp) (startOff := 0x72d8), shake128FirstBlocks_three_of_absorb hs1]
  pull_sp_group sp [0x74d0, 0x7578, 0x7620]
  rw [fold_rate21_three (sp := sp) (startOff := 0x74d0), shake128FirstBlocks_three_of_absorb hs2]
  pull_sp_group sp [0x76c8, 0x7770, 0x7818]
  rw [fold_rate21_three (sp := sp) (startOff := 0x76c8), shake128FirstBlocks_three_of_absorb hs3]
  prep_sp16 sp [0x460, 0x470, 0x480, 0x490, 0x4a0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7f0, 0x810, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8c0, 0x8d0, 0x8e0, 0x940, 0x950, 0x970, 0x980, 0x990] [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x770, 0x780, 0x7d0, 0x830, 0x8f0, 0x900, 0x910]
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗
    (encPostSqzRest sp (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
      (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) ∗ _))) post
  pull_sp_group sp [0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x6d0, 0x820, 0x8a0, 0x8b0, 0x920, 0x930, 0x960, 0x9a0]
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (clamp1SpillsEnc sp _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) post
  pull_sp_group sp [0x70e0, 0x72d8, 0x74d0, 0x76c8]; rw [fold_sqz4_504]
  pull_sp_group sp [0x090, 0x0a0, 0x0b0, 0x0c0, 0x0d8, 0x0e0, 0x0e8, 0x110, 0x120, 0x130, 0x140, 0x150]
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (encRowConsts sp dqE8 rho ∗ _))) post
  have hps_sqz : EncPostSqueezeRegs pl sp fp i rbSqz := by
    rw [hrbSqz]
    exact ⟨rfl, by dsimp only; rw [← BitVec.ofNat_add],
           hx19, rfl, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  have hv_sqz : encSqzExitVState rbSqz
      (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
      (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) := by
    unfold encSqzExitVState; rw [hrbSqz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hcont rbSqz _ hps_sqz (by rw [hrbSqz]) (by rw [hrbSqz]) hv_sqz rfl

private theorem perm_to_wrap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rc sq cl ps cn sl r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (cn ∗ (sq ∗ (sl ∗ (cl ∗ (ps ∗ (rc ∗ r)))))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (rc ∗ (sq ∗ (cl ∗ (ps ∗ (cn ∗ (sl ∗ r)))))))) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) h

private theorem perm_to_clamp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom u7 cn sl cl ps rc r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (cn ∗ (cl ∗ (ps ∗ (rc ∗ (sl ∗ (u7 ∗ r)))))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (u7 ∗ (cn ∗ (sl ∗ (cl ∗ (ps ∗ (rc ∗ r)))))))) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) h

private theorem swap_head_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom a b c r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (b ∗ (c ∗ (a ∗ r))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (a ∗ (b ∗ (c ∗ r))))) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) h

set_option maxHeartbeats 400000 in
theorem enc_init3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hmid : EncMidRegs pl sp fp i rb)
    (hv5 : encK5VState rb (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)))
    (hcontDone : ∀ (rb' : MachineRegs) (h0 h1 h2 h3 : List (BitVec 16)),
      EncPostSqueezeRegs pl sp fp i rb' →
      RowClampedInv rho i 0 256 256 256 256 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           encRowScratchUninit sp ∗
           cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
           slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
           ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post)
    (hcontMore : ∀ (rb' : MachineRegs) (d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)),
      EncPostSqueezeRegs pl sp fp i rb' →
      encExtraHdrVState rb'
        (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
        (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) →
      (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) →
      RowClampedInv rho i 0 d0 d1 d2 d3 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           encExtraHdrSpills sp
             (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
             (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) ∗
           cnts4 (sp + 0x60c0#64) d0 d1 d2 d3 ∗
           slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
           ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)
      (ctx ∗ (regsOwn rb ∗
        (encRowConsts sp dqE8 rho ∗
         encAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗
         cnts4 (sp + 0x60c0#64) 0 0 0 0 ∗
         ptsTo (sp + 0x0a30#64) .full (List.replicate 2176 0#8) ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post := by
  let z272 := List.replicate 272 0#16
  have hslots_eq :
      ptsTo (sp + 0x0a30#64) .full (List.replicate 2176 0#8) =
        slots4 (sp + 0x0a30#64) z272 z272 z272 z272 := by
    rw [replicate_2176_eq_four_slots544 sp 0x0a30]; unfold slots4
    rw [show (sp + 0x0a30#64) + 544#64 = sp + BitVec.ofNat 64 (0x0a30 + 0x220) by bv_omega,
        show (sp + 0x0a30#64) + 1088#64 = sp + BitVec.ofNat 64 (0x0a30 + 0x440) by bv_omega,
        show (sp + 0x0a30#64) + 1632#64 = sp + BitVec.ofNat 64 (0x0a30 + 0x660) by bv_omega]
  rw [hslots_eq]
  refine AtomSep.Reaches.mono_pre (by sep_perm)
    (enc_squeeze3_ok (R := cnts4 (sp + 0x60c0#64) 0 0 0 0 ∗ (slots4 (sp + 0x0a30#64) z272 z272 z272 z272 ∗ R))
      (dqE8 := dqE8) hctx hsp16 hs0 hs1 hs2 hs3 hmid hv5 fun rbSqz _ hps_sqz hx8 hx9 hv_sqz hv11 => ?_)
  refine perm_to_wrap (enter_wrap_block 0x25d0 hctx.code (rejWrapEnc1Atom_sub pl) ?_)
  refine rejWrap_enc1_ok
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide))
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
    rejSlotClampedInv_init.1 rejSlotClampedInv_init.1
    rejSlotClampedInv_init.1 rejSlotClampedInv_init.1
    hx8 hx9 hps_sqz.2.2.2.2.2.2.2.2.2.1 hps_sqz.2.2.1 hps_sqz.2.2.2.2.2.2.2.2.2.2.1
    fun rbW hkW hr0 hr1 hr2 hr3 => exit_wrap_block 0x25d0 0x334 ?_
  refine bupd_sqz4_504_to_uninit
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3) ?_
  have hpsW : EncPostSqueezeRegs pl sp fp i rbW := hps_sqz.of_wrapKeep hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine perm_to_clamp (enter_clamp1_block 0x2904 hctx.code (rejClampEnc1Atom_sub pl) ?_)
  refine rejClampEnc1_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1 hpsW.2.2.2.2.2.2.2.2.1
    (fun rbD hkD _ hc0 hc1 hc2 hc3 => ?_)
    (fun rbM hkM hsimdM hltM _ _ _ _ => ?_)
  · refine exit_clamp1_block 0x2904 0xe7c (swap_head_pair (bupd_clamp1_postSqz_to_extraHdr
      (bupd_encExtraHdr_to_scratch ?_)))
    rw [List.nil_append] at hc0 hc1 hc2 hc3
    exact AtomSep.Reaches.mono_pre (by sep_perm)
      (hcontDone rbD _ _ _ _ (hpsW.of_clampKeep hkD) ⟨hc0, hc1, hc2, hc3⟩)
  · refine exit_clamp1_block 0x2904 0xb8 (swap_head_pair (bupd_clamp1_postSqz_to_extraHdr ?_))
    rcases hv_sqz with ⟨ev0, ev1, ev2, ev5, ev8, ev15, ev16, ev17, ev18, ev20, ev21, ev26, ev28, ev30⟩
    have hvM : encExtraHdrVState rbM
        (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
        (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) := by
      unfold encExtraHdrVState; rw [hsimdM, hsimdW]
      dsimp +zetaDelta only [KyberSampleClamp.clamp1Simd]
      exact ⟨ev0, ev1, ev2, rfl, rfl, ev5, rfl, rfl, ev8, rfl, hv11, rfl, rfl,
             ev15, ev16, ev17, ev18, ev20, ev21, rfl, rfl, rfl, ev26, ev28, rfl, ev30, rfl⟩
    exact AtomSep.Reaches.mono_pre (by sep_perm)
      (hcontMore rbM _ _ _ _ _ _ _ _ (hpsW.of_clampKeep hkM) hvM hltM
        ⟨rej_init3_clamped i 0 rfl, rej_init3_clamped i 1 rfl,
         rej_init3_clamped i 2 rfl, rej_init3_clamped i 3 rfl⟩)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps1
