/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0 -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Sub-Atoms, Spill Invariant, & GPR-Base Squeeze Stepper for Extra-Block `SampleNTT` (`KyberSampleEncaps2a`)

Provides the `+0x29bc` inductive spill invariant (`encExtraLoopSpills`), sub-atom slices
(`encPreK6Atom`, `encK6ToK7Atom`, `encExtraSqzAtom`, `rejWrapEnc2Atom_sub`), framing bridges, and
the `sym_sqz_seg` stepper handling `[xBase, #imm]` `8`-byte squeeze-lane stores (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (KeccakState)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (
  rejWrapEnc2Atom rejWrapEnc2Atom_eq cnts4 slots4 sqz4
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (RejWrapKeep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (ClampKeepGpr cnts4_sp_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  step_seg_strq_uninit8_addr step_seg_stpq_uninit8_addr
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail enter_seg_block exit_seg_block exit_seg_block_back
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (lane64_zext64_0)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc (encK6Keep encK7Keep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (spDual spU16)

@[expose] def EncPostSqueezeRegsLocal (pl : LinkPlacement) (sp fp : BitVec 64) (i : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x1 = BitVec.ofNat 64 (i + 1) ∧ rb.x19 = sp + 0x0a30#64 ∧
  rb.x20 = BitVec.ofNat 64 i ∧ rb.x21 = pl.atomAddr keccakRcAtom.id ∧
  rb.x22 = sp + 0x68c0#64 ∧ rb.x23 = (sp + 0x68c0#64) + 11#64 ∧ rb.x24 = sp + 0x69c8#64 ∧
  rb.x25 = 256#64 ∧ rb.x26 = sp + 0x60c0#64 ∧ rb.x27 = 544#64 ∧ rb.x29 = fp

@[expose] def encExtraHdrVStateLocal (rb : MachineRegs) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane p01_0 p01_1 22 ∧ rb.simd.v1 = dualLane p01_0 p01_1 0 ∧
  rb.simd.v2 = dualLane p23_0 p23_1 12 ∧ rb.simd.v3 = dualLane p01_0 p01_1 4 ∧
  rb.simd.v4 = dualLane p01_0 p01_1 10 ∧ rb.simd.v5 = dualLane p01_0 p01_1 20 ∧
  rb.simd.v6 = dualLane p01_0 p01_1 23 ∧ rb.simd.v7 = dualLane p01_0 p01_1 9 ∧
  rb.simd.v8 = dualLane p01_0 p01_1 1 ∧ rb.simd.v9 = dualLane p01_0 p01_1 8 ∧
  rb.simd.v11 = dualLane p23_0 p23_1 14 ∧ rb.simd.v13 = dualLane p01_0 p01_1 24 ∧
  rb.simd.v14 = dualLane p01_0 p01_1 13 ∧ rb.simd.v15 = dualLane p01_0 p01_1 2 ∧
  rb.simd.v16 = dualLane p01_0 p01_1 17 ∧ rb.simd.v17 = dualLane p01_0 p01_1 16 ∧
  rb.simd.v18 = dualLane p23_0 p23_1 20 ∧ rb.simd.v20 = dualLane p23_0 p23_1 13 ∧
  rb.simd.v21 = dualLane p23_0 p23_1 19 ∧ rb.simd.v22 = dualLane p01_0 p01_1 7 ∧
  rb.simd.v23 = dualLane p23_0 p23_1 22 ∧ rb.simd.v25 = dualLane p01_0 p01_1 11 ∧
  rb.simd.v26 = dualLane p01_0 p01_1 12 ∧ rb.simd.v28 = dualLane p01_0 p01_1 18 ∧
  rb.simd.v29 = dualLane p01_0 p01_1 21 ∧ rb.simd.v30 = dualLane p23_0 p23_1 6 ∧
  rb.simd.v31 = dualLane p23_0 p23_1 21

/-- Inductive `133`-slot spill invariant at `+0x29bc` (`0x460`, `0x4e0`, `0x700` are overwritten at
    `+0x29bc..+0x29f8` before being read, so they are carried as `spU16`). -/
@[expose] def encExtraLoopSpills (sp : BitVec 64) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x470 p01_0 p01_1 20 ∗ spDual sp 0x480 p01_0 p01_1 0 ∗ spDual sp 0x490 p01_0 p01_1 16 ∗
  spDual sp 0x4a0 p23_0 p23_1 0 ∗ spDual sp 0x4b0 p01_0 p01_1 10 ∗ spDual sp 0x4c0 p01_0 p01_1 11 ∗
  spDual sp 0x4d0 p01_0 p01_1 8 ∗ spDual sp 0x4f0 p01_0 p01_1 21 ∗ spDual sp 0x6d0 p23_0 p23_1 22 ∗
  spDual sp 0x6e0 p01_0 p01_1 5 ∗ spDual sp 0x6f0 p23_0 p23_1 17 ∗ spDual sp 0x710 p23_0 p23_1 18 ∗
  spDual sp 0x720 p01_0 p01_1 17 ∗ spDual sp 0x730 p01_0 p01_1 6 ∗ spDual sp 0x740 p01_0 p01_1 12 ∗
  spDual sp 0x750 p01_0 p01_1 18 ∗ spDual sp 0x760 p01_0 p01_1 14 ∗ spDual sp 0x790 p23_0 p23_1 15 ∗
  spDual sp 0x7a0 p23_0 p23_1 16 ∗ spDual sp 0x7b0 p23_0 p23_1 7 ∗ spDual sp 0x7c0 p23_0 p23_1 8 ∗
  spDual sp 0x7f0 p23_0 p23_1 11 ∗ spDual sp 0x810 p23_0 p23_1 23 ∗ spDual sp 0x820 p01_0 p01_1 23 ∗
  spDual sp 0x840 p23_0 p23_1 2 ∗ spDual sp 0x850 p01_0 p01_1 15 ∗ spDual sp 0x860 p01_0 p01_1 1 ∗
  spDual sp 0x870 p23_0 p23_1 10 ∗ spDual sp 0x880 p23_0 p23_1 1 ∗ spDual sp 0x890 p01_0 p01_1 19 ∗
  spDual sp 0x8a0 p01_0 p01_1 7 ∗ spDual sp 0x8b0 p01_0 p01_1 13 ∗ spDual sp 0x8c0 p01_0 p01_1 22 ∗
  spDual sp 0x8d0 p23_0 p23_1 3 ∗ spDual sp 0x8e0 p23_0 p23_1 5 ∗ spDual sp 0x930 p01_0 p01_1 9 ∗
  spDual sp 0x940 p23_0 p23_1 24 ∗ spDual sp 0x950 p01_0 p01_1 3 ∗ spDual sp 0x960 p01_0 p01_1 24 ∗
  spDual sp 0x970 p23_0 p23_1 9 ∗ spDual sp 0x980 p23_0 p23_1 4 ∗ spDual sp 0x990 p01_0 p01_1 2 ∗
  spDual sp 0x9a0 p01_0 p01_1 4 ∗
  spU16 sp 0x0f0 ∗ spU16 sp 0x100 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗
  spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗
  spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗ spU16 sp 0x250 ∗
  spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗ spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗
  spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗
  spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗
  spU16 sp 0x380 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗
  spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x410 ∗ spU16 sp 0x420 ∗ spU16 sp 0x430 ∗
  spU16 sp 0x440 ∗ spU16 sp 0x450 ∗ spU16 sp 0x460 ∗ spU16 sp 0x4e0 ∗ spU16 sp 0x500 ∗ spU16 sp 0x510 ∗
  spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗
  spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗
  spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗
  spU16 sp 0x640 ∗ spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x680 ∗ spU16 sp 0x690 ∗
  spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗ spU16 sp 0x700 ∗ spU16 sp 0x770 ∗ spU16 sp 0x780 ∗
  spU16 sp 0x7d0 ∗ spU16 sp 0x830 ∗ spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x910 ∗ spU16 sp 0x920

theorem ps_of_k6Keep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : EncPostSqueezeRegsLocal pl sp fp i rb) (hk : encK6Keep rb rb') :
    EncPostSqueezeRegsLocal pl sp fp i rb' := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨_, e1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _⟩
  exact ⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21,
         e22.trans h22, e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26,
         e27.trans h27, e29.trans h29⟩

theorem ps_of_k7Keep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : EncPostSqueezeRegsLocal pl sp fp i rb) (hk : encK7Keep rb rb') :
    EncPostSqueezeRegsLocal pl sp fp i rb' ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = rb.x9 := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨_, e1, _, _, _, _, _, _, e8, e9, _, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _⟩
  exact ⟨⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21,
          e22.trans h22, e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26,
          e27.trans h27, e29.trans h29⟩, e8, e9⟩

theorem ps_of_wrapKeep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : EncPostSqueezeRegsLocal pl sp fp i rb) (hk : RejWrapKeep rb rb') :
    EncPostSqueezeRegsLocal pl sp fp i rb' := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _, _⟩
  exact ⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21,
         e22.trans h22, e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26,
         e27.trans h27, e29.trans h29⟩

theorem ps_of_clampKeep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : EncPostSqueezeRegsLocal pl sp fp i rb) (hk : ClampKeepGpr rb rb') :
    EncPostSqueezeRegsLocal pl sp fp i rb' := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _⟩
  exact ⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21,
         e22.trans h22, e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26,
         e27.trans h27, e29.trans h29⟩

theorem lane64_zext64_fin0 (w : BitVec 64) :
    lane64 (w.zeroExtend 128) 0 = w :=
  lane64_zext64_0 w

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

@[expose] def encPreK6Atom : CodeAtom :=
  subAtom 1110 (slice_atom_bytes% kyberEncapsNeonAtom 0x29bc 0x4c)
theorem encPreK6Atom_len : encPreK6Atom.bytes.length = 0x4c := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem encPreK6Atom_norel : encPreK6Atom.relocs = [] := rfl
theorem encPreK6Atom_align : Nat.max encPreK6Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encPreK6Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encPreK6Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)) := by
  rw [show encPreK6Atom = subAtom 1110 encPreK6Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x29bc) (len := 0x4c)
    kyberEncapsNeonAtom_bytes_len fast_slice_eq (by decide) (by decide)
    rfl (by decide) rfl

@[expose] def encK6ToK7Atom : CodeAtom :=
  subAtom 1111 (slice_atom_bytes% kyberEncapsNeonAtom 0x2d40 0x14c)
theorem encK6ToK7Atom_len : encK6ToK7Atom.bytes.length = 0x14c := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem encK6ToK7Atom_norel : encK6ToK7Atom.relocs = [] := rfl
theorem encK6ToK7Atom_align : Nat.max encK6ToK7Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encK6ToK7Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encK6ToK7Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x2d40#64)) := by
  rw [show encK6ToK7Atom = subAtom 1111 encK6ToK7Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x2d40) (len := 0x14c)
    kyberEncapsNeonAtom_bytes_len fast_slice_eq (by decide) (by decide)
    rfl (by decide) rfl

@[expose] def encExtraSqzAtom : CodeAtom :=
  subAtom 1112 (slice_atom_bytes% kyberEncapsNeonAtom 0x31c8 0x1a8)
theorem encExtraSqzAtom_len : encExtraSqzAtom.bytes.length = 0x1a8 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem encExtraSqzAtom_norel : encExtraSqzAtom.relocs = [] := rfl
theorem encExtraSqzAtom_align : Nat.max encExtraSqzAtom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encExtraSqzAtom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encExtraSqzAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x31c8#64)) := by
  rw [show encExtraSqzAtom = subAtom 1112 encExtraSqzAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x31c8) (len := 0x1a8)
    kyberEncapsNeonAtom_bytes_len fast_slice_eq (by decide) (by decide)
    rfl (by decide) rfl

set_option maxRecDepth 2000 in
theorem rejWrapEnc2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded rejWrapEnc2Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x3370#64)) := by
  rw [show rejWrapEnc2Atom = subAtom 1003 rejWrapEnc2Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x3370) (len := 0x334)
    kyberEncapsNeonAtom_bytes_len rejWrapEnc2Atom_eq (by decide) (by decide) rfl
    (by decide) rfl

theorem enter_sub3_block {onExit : ProcessOutcome → Prop}
    {ctx a b c rAfter : SepProp} [SepPersistent ctx]
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hsub : CodeAtomLoaded parent pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb ∗ a ∗ b ∗ c ∗ (rAfter ∗ ctx)) post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
      (ctx ∗ (regsOwn rb ∗ (a ∗ (b ∗ (c ∗ rAfter))))) post := by
  refine enter_seg_block startOff hcode hsub ?_
  rw [BitVec.add_zero]; exact AtomSep.Reaches.mono_pre (by sep_perm) hstep

theorem exit_wrap2_block {onExit : ProcessOutcome → Prop} {ctx c4' q4 s4' rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff))
      (ctx ∗ (regsOwn rb' ∗ (q4 ∗ (c4' ∗ (s4' ∗ rAfter))))) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id + BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb' ∗ c4' ∗ q4 ∗ s4' ∗ (rAfter ∗ ctx)) post :=
  AtomSep.Reaches.mono_pre (by sep_perm)
    (exit_seg_block (ctx := ctx) (parent := parent) (seg := seg) startOff relOff hcont)

theorem exit_clamp2_done {onExit : ProcessOutcome → Prop} {ctx c4' wr rd rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff))
      (ctx ∗ (regsOwn rb' ∗ (c4' ∗ (wr ∗ (rd ∗ rAfter))))) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id + BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb' ∗ c4' ∗ wr ∗ rd ∗ (rAfter ∗ ctx)) post :=
  AtomSep.Reaches.mono_pre (by sep_perm)
    (exit_seg_block (ctx := ctx) (parent := parent) (seg := seg) startOff relOff hcont)

theorem exit_clamp2_more {onExit : ProcessOutcome → Prop} {ctx c4' wr rd rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff backOff : Nat) (hle : backOff ≤ startOff)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff - backOff))
      (ctx ∗ (regsOwn rb' ∗ (c4' ∗ (wr ∗ (rd ∗ rAfter))))) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id - BitVec.ofNat 64 backOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb' ∗ c4' ∗ wr ∗ rd ∗ (rAfter ∗ ctx)) post :=
  AtomSep.Reaches.mono_pre (by sep_perm)
    (exit_seg_block_back (ctx := ctx) (parent := parent) (seg := seg) startOff backOff hle hcont)

theorem evalAddr_offset (rb : MachineRegs) (base : Arm64.Reg) (baseOff imm off0 : BitVec 64)
    (hr : rb.readReg64 base = rb.sp + baseOff) (hsum : baseOff + imm = off0) :
    AtomSep.evalAddrModePure rb (.Offset base imm) = (rb.sp + off0, none) := by
  dsimp only [AtomSep.evalAddrModePure]; rw [hr, BitVec.add_assoc, hsum]

theorem evalAddr_unscaled (rb : MachineRegs) (base : Arm64.Reg) (baseOff imm off0 : BitVec 64)
    (hr : rb.readReg64 base = rb.sp + baseOff) (hsum : baseOff + imm = off0) :
    AtomSep.evalAddrModePure rb (.UnscaledOffset base imm) = (rb.sp + off0, none) := by
  dsimp only [AtomSep.evalAddrModePure]; rw [hr, BitVec.add_assoc, hsum]

open Lean Meta Elab Tactic
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 (evalGroundBvAny? rightAssocSep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep (pullSpSized? decodeCachedInstr?) in
meta def tryGprQStore8MVar? (subGoal0 : MVarId) (onExit midPost : Expr)
    (atomConst atomBytesExpr segLenExpr : Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf hsp16Prf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (pc P : Expr) : MetaM (Option MVarId) := do
  let pcC := pc.cleanupAnnotations; let pC := P.cleanupAnnotations
  unless pcC.isAppOfArity ``HAdd.hAdd 6 && pC.isAppOfArity ``AtomSep.sepConj 2 do return none
  let baseExpr := pcC.getArg! 4
  let some (64, curOff) := evalGroundBvAny? (pcC.getArg! 5) | return none
  let ctxExpr := pC.getArg! 0; let rest1 := (pC.getArg! 1).cleanupAnnotations
  unless curOff + 4 ≤ rawBytes.size && ctxExpr.cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
         ctxExpr.cleanupAnnotations.getArg! 0 == atomConst && rest1.isAppOfArity ``AtomSep.sepConj 2 &&
         (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 do return none
  let plExpr := ctxExpr.cleanupAnnotations.getArg! 1; let regsAtom := rest1.getArg! 0
  let rbC := regsAtom.cleanupAnnotations.getArg! 0 |>.cleanupAnnotations; let rTail0 := rest1.getArg! 1
  unless rbC.isAppOfArity ``MachineRegs.mk 35 &&
         (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC; let spExpr := f34[31]!
  let wU32 : UInt32 := rawBytes[curOff]!.toUInt32 ||| (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
    (rawBytes[curOff + 2]!.toUInt32 <<< 16) ||| (rawBytes[curOff + 3]!.toUInt32 <<< 24)
  let some (instExpr, hDecLit) ← decodeCachedInstr? wU32 decCacheRef | return none
  let ic := instExpr.cleanupAnnotations
  subGoal0.withContext do
    let rbSpProj := mkApp (mkConst ``MachineRegs.sp) rbC
    let mkGprHea? (addr : Expr) : MetaM (Option (Nat × Expr × Expr)) := do
      let ac := addr.cleanupAnnotations
      let (isOff, baseE, immE) ←
        if ac.isAppOfArity ``Arm64.AddrMode.Offset 2 then Pure.pure (true, ac.getArg! 0, ac.getArg! 1)
        else if ac.isAppOfArity ``Arm64.AddrMode.UnscaledOffset 2 then Pure.pure (false, ac.getArg! 0, ac.getArg! 1)
        else return none
      let bc := baseE.cleanupAnnotations
      unless bc.isAppOfArity ``Arm64.Reg.gpr 1 do return none
      let some (_, rIdx) := evalGroundBvAny? (bc.getArg! 0) | return none
      guard (rIdx < 31)
      let some (64, immVal) := evalGroundBvAny? immE | return none
      let regVal := f34[rIdx]!.cleanupAnnotations
      unless regVal.isAppOfArity ``HAdd.hAdd 6 &&
             (regVal.getArg! 4).cleanupAnnotations == spExpr.cleanupAnnotations do return none
      let baseOffE := regVal.getArg! 5
      let some (64, baseOffNat) := evalGroundBvAny? baseOffE | return none
      let off0Nat := (baseOffNat + immVal) % (2 ^ 64)
      let off0E := AtomSep.SymExecImpl.mkBv64OfNat off0Nat
      let rhsHr ← mkAppM ``HAdd.hAdd #[rbSpProj, baseOffE]
      let hr ← mkExpectedTypeHint (← mkEqRefl rhsHr) (← mkEq (mkApp2 (mkConst ``MachineRegs.readReg64) rbC baseE) rhsHr)
      let hsum ← mkExpectedTypeHint (← mkEqRefl off0E) (← mkEq (← mkAppM ``HAdd.hAdd #[baseOffE, immE]) off0E)
      let thm := if isOff then ``evalAddr_offset else ``evalAddr_unscaled
      return some (off0Nat, off0E, mkAppN (mkConst thm) #[rbC, baseE, baseOffE, immE, off0E, hr, hsum])
    let offLit := mkNatLit curOff; let off4Lit := mkNatLit (curOff + 4)
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
    let hw ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastWord32EqProof atomConst atomBytesExpr curOff wLit
    let hoffAl ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
      (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
    let hoff4 ← mkEqRefl off4Lit
    let nextPc := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat (curOff + 4))
    let mkBvOff := AtomSep.SymExecImpl.mkBv64OfNat
    let fin0 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 0, none]
    let fin1 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 1, none]
    let mkSlot8 (offN : Nat) (vE finE : Expr) : MetaM Expr := do
      let aE ← mkAppM ``HAdd.hAdd #[spExpr, mkBvOff offN]
      return mkApp3 (mkConst ``AtomSep.ptsTo) aE (mkConst ``Dfrac.full)
        (mkApp (mkConst ``Arm64.leBytes64) (mkApp2 (mkConst ``lane64) vE finE))
    if ic.isAppOfArity ``Arm64.Instr.stpSimd 4 &&
       (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 then
      let vt1 := ic.getArg! 1; let vt2 := ic.getArg! 2; let addr := ic.getArg! 3
      let some (_, vt1Idx) := evalGroundBvAny? vt1 | return none
      let some (_, vt2Idx) := evalGroundBvAny? vt2 | return none
      if let some (off0Nat, off0E, hea) ← mkGprHea? addr then
        let off8E := mkBvOff (off0Nat + 8); let off16E := mkBvOff (off0Nat + 16); let off24E := mkBvOff (off0Nat + 24)
        let t0 ← mkAppM ``HAdd.hAdd #[rbSpProj, off0E]; let t8 ← mkAppM ``HAdd.hAdd #[rbSpProj, off8E]
        let t16 ← mkAppM ``HAdd.hAdd #[rbSpProj, off16E]; let t24 ← mkAppM ``HAdd.hAdd #[rbSpProj, off24E]
        let (eR, hAssoc) ← rightAssocSep rTail0
        if let some (true, _, _, u0, rA0, hQ0) ← pullSpSized? 8 true spExpr t0 off0Nat eR then
          if let some (true, _, _, u8, rA8, hQ8) ← pullSpSized? 8 true spExpr t8 (off0Nat + 8) rA0 then
            if let some (true, _, _, u16, rA16, hQ16) ← pullSpSized? 8 true spExpr t16 (off0Nat + 16) rA8 then
              if let some (true, _, _, _, rAfter, hQ24) ← pullSpSized? 8 true spExpr t24 (off0Nat + 24) rA16 then
                let hoff8 ← mkExpectedTypeHint (← mkEqRefl off8E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 8]) off8E)
                let hoff16 ← mkExpectedTypeHint (← mkEqRefl off16E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 16]) off16E)
                let hoff24 ← mkExpectedTypeHint (← mkEqRefl off24E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 24]) off24E)
                let c2 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u16) hQ24
                let c1 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u8) (← mkEqTrans hQ16 c2)
                let c0 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u0) (← mkEqTrans hQ8 c1)
                let hPull ← mkEqTrans hAssoc (← mkEqTrans hQ0 c0)
                let v1 := sv32[vt1Idx]!; let v2 := sv32[vt2Idx]!
                let hv1 ← mkExpectedTypeHint (← mkEqRefl v1) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt1) v1)
                let hv2 ← mkExpectedTypeHint (← mkEqRefl v2) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt2) v2)
                let s0 ← mkSlot8 off0Nat v1 fin0; let s8 ← mkSlot8 (off0Nat + 8) v1 fin1
                let s16 ← mkSlot8 (off0Nat + 16) v2 fin0; let s24 ← mkSlot8 (off0Nat + 24) v2 fin1
                let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) s0
                  (mkApp2 (mkConst ``AtomSep.sepConj) s8 (mkApp2 (mkConst ``AtomSep.sepConj) s16 (mkApp2 (mkConst ``AtomSep.sepConj) s24 rAfter)))
                let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom nextTail)
                let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal0.getTag)
                subGoal0.assign (mkAppN (mkConst ``step_seg_stpq_uninit8_addr)
                  #[onExit, rTail0, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
                    vt1, vt2, addr, off0E, off8E, off16E, off24E, v1, v2, rbC, midPost,
                    hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf,
                    hea, hoff8, hoff16, hoff24, hv1, hv2, hPull, nextMVar])
                return some nextMVar.mvarId!
    if ic.isAppOfArity ``Arm64.Instr.strSimd 3 &&
       (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 then
      let vt := ic.getArg! 1; let addr := ic.getArg! 2
      let some (_, vtIdx) := evalGroundBvAny? vt | return none
      if let some (off0Nat, off0E, hea) ← mkGprHea? addr then
        let off8E := mkBvOff (off0Nat + 8)
        let t0 ← mkAppM ``HAdd.hAdd #[rbSpProj, off0E]; let t8 ← mkAppM ``HAdd.hAdd #[rbSpProj, off8E]
        let (eR, hAssoc) ← rightAssocSep rTail0
        if let some (true, _, _, u0, rA0, hQ0) ← pullSpSized? 8 true spExpr t0 off0Nat eR then
          if let some (true, _, _, _, rAfter, hQ8) ← pullSpSized? 8 true spExpr t8 (off0Nat + 8) rA0 then
            let hoff8 ← mkExpectedTypeHint (← mkEqRefl off8E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 8]) off8E)
            let hPull ← mkEqTrans hAssoc (← mkEqTrans hQ0 (← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u0) hQ8))
            let val := sv32[vtIdx]!
            let hval ← mkExpectedTypeHint (← mkEqRefl val) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt) val)
            let s0 ← mkSlot8 off0Nat val fin0; let s8 ← mkSlot8 (off0Nat + 8) val fin1
            let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) s0 (mkApp2 (mkConst ``AtomSep.sepConj) s8 rAfter)
            let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom nextTail)
            let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal0.getTag)
            subGoal0.assign (mkAppN (mkConst ``step_seg_strq_uninit8_addr)
              #[onExit, rTail0, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
                vt, addr, off0E, off8E, val, rbC, midPost,
                hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf,
                hea, hoff8, hval, hPull, nextMVar])
            return some nextMVar.mvarId!
    return none

open Lean Meta Elab Tactic
open LibsignalBinary.Proofs.Crypto.MlKem.SimdStep (stepSingleMlkemInstr)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step (latchSegRegsAndFpsr)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 (
  extractAtomBytesClean tryFastPureMVar? canonKeccakGoal tryFastLdrStrSpMVar?
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep (
  tryFastGprPureMVar? tryFastSampleMemMVar?
) in
elab "sym_sqz_seg" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace hsp16Id:ident ppSpace "to" ppSpace stopStx:num : tactic =>
  withMainContext do
    let atomNm ← resolveGlobalConstNoOverload atomId
    let hlenPrf := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorelPrf := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let halPrf := mkConst (← resolveGlobalConstNoOverload halId)
    let hsp16Prf ← elabTerm hsp16Id none
    let g0 ← getMainGoal
    let stopOff := stopStx.getNat
    let finalGoal ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let (atomConst, rawBytes) ← extractAtomBytesClean atomNm
      let segLenExpr := mkNatLit rawBytes.size
      let atomBytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomConst
      let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
      let spDecCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Bool × Expr × Nat × Nat × Expr × Expr)))
      let curGoal0 ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let curGoal ← canonKeccakGoal curGoal0 atomConst
      curGoal.withContext do
        let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
        let mPcNext ← mkFreshExprMVar AtomSep.SymExecImpl.bv64Type
        let mPNext ← mkFreshExprMVar (mkConst ``SepProp)
        let midPost := Expr.lam `pc' AtomSep.SymExecImpl.bv64Type
          (mkApp2 (mkConst ``AtomSep.sepConj)
            (mkApp (mkConst ``AtomSep.pure) (mkApp3 (mkConst ``Eq [Level.one]) AtomSep.SymExecImpl.bv64Type (.bvar 0) mPcNext))
            mPNext) .default
        let rawChunkTy := mkApp4 (mkConst ``Reaches) onExit pc0 P0 midPost
        let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
        let mut subGoal := mChunk.mvarId!
        for _ in [0 : 128] do
          let ty := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
          let (pc, P) := (ty.getArg! 1, ty.getArg! 2)
          if let some (_, _, curOffCheck, _) ← subGoal.withContext (AtomSep.SymExecImpl.parseAtomPc? pc) then
            if curOffCheck == stopOff then break
          if let some n ← tryFastPureMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf decCacheRef pc P then
            subGoal := n
          else if let some n ← tryFastGprPureMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf decCacheRef pc P then
            subGoal := n
          else if let some n ← tryFastLdrStrSpMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf hsp16Prf spDecCacheRef pc P then
            subGoal := n
          else if let some n ← tryGprQStore8MVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf hsp16Prf decCacheRef pc P then
            subGoal := n
          else if let some n ← tryFastSampleMemMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf hsp16Prf decCacheRef pc P then
            subGoal := n
          else
            subGoal ← stepSingleMlkemInstr subGoal
            subGoal ← canonKeccakGoal subGoal atomConst
        subGoal ← AtomSep.SymExecImpl.finishStepCont subGoal (AtomSep.SymExecImpl.mkBv64OfNat 0) 0 (normPcAndRegs := false) (reassocPre := true)
        subGoal ← canonKeccakGoal subGoal atomConst
        let (pcEnd, PEnd) ← subGoal.withContext do
          let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
          let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
          unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
            throwError "sym_sqz_seg: failed unifying chunk boundary state"
          subGoal.assign (mkApp3 (mkConst ``Reaches.refl) onExit pcE pE)
          Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
        let chunkPrf ← instantiateMVars mChunk; let chunkTy ← instantiateMVars rawChunkTy
        let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pcEnd PEnd post)
        let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
        curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
        latchSegRegsAndFpsr mNext.mvarId!
    replaceMainGoal [finalGoal]

theorem fold_sqz4_168 (sp : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8)) :
    (ptsTo (sp + 0x68c0#64) .full b0 ∗
      (ptsTo (sp + 0x6968#64) .full b1 ∗
        (ptsTo (sp + 0x6a10#64) .full b2 ∗ ptsTo (sp + 0x6ab8#64) .full b3))) =
      sqz4 (sp + 0x68c0#64) 168 .full b0 b1 b2 b3 := by
  unfold sqz4
  rw [show (sp + 0x68c0#64) + BitVec.ofNat 64 168 = sp + 0x6968#64 by bv_omega,
      show (sp + 0x68c0#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x6a10#64 by bv_omega,
      show (sp + 0x68c0#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x6ab8#64 by bv_omega]

theorem bupd_sqz4_168_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hb0 : b0.length = 168) (hb1 : b1.length = 168) (hb2 : b2.length = 168) (hb3 : b3.length = 168)
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (ptsToUninit (sp + 0x68c0#64) 672 ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (sqz4 (sp + 0x68c0#64) 168 .full b0 b1 b2 b3 ∗ rAfter))) post := by
  unfold sqz4
  rw [show (sp + 0x68c0#64) + BitVec.ofNat 64 168 = sp + 0x6968#64 by bv_omega,
      show (sp + 0x68c0#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x6a10#64 by bv_omega,
      show (sp + 0x68c0#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x6ab8#64 by bv_omega]
  simp only [AtomSep.sepConj_assoc]
  refine bupd_uninit_at_tail hb0 rfl ?_
  pull_sp sp [0x6968]
  refine bupd_uninit_at_tail hb1 rfl ?_
  pull_sp sp [0x6a10]
  refine bupd_uninit_at_tail hb2 rfl ?_
  pull_sp sp [0x6ab8]
  refine bupd_uninit_at_tail hb3 rfl ?_
  pull_sp_group sp [0x68c0, 0x6968, 0x6a10, 0x6ab8]
  have hmerge :
      (ptsToUninit (sp + 0x68c0#64) 168 ∗
        (ptsToUninit (sp + 0x6968#64) 168 ∗
          (ptsToUninit (sp + 0x6a10#64) 168 ∗ ptsToUninit (sp + 0x6ab8#64) 168))) =
        ptsToUninit (sp + 0x68c0#64) 672 := by
    symm
    rw [show (672 : Nat) = 168 + (168 + (168 + 168)) from rfl,
        AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x68c0 168,
        AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x6968 168,
        AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x6a10 168]
  rw [hmerge]
  exact hcont

theorem cnts4_60c0_eq (sp : BitVec 64) (s0 s1 s2 s3 : Nat) :
    cnts4 (sp + 0x60c0#64) s0 s1 s2 s3 =
      (ptsTo (sp + 0x60c0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s0)) ∗
       ptsTo (sp + 0x60c8#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s1)) ∗
       ptsTo (sp + 0x60d0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s2)) ∗
       ptsTo (sp + 0x60d8#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s3))) :=
  cnts4_sp_eq sp 0x60c0 s0 s1 s2 s3

theorem slots4_0a30_eq (sp : BitVec 64) (h0 h1 h2 h3 : List (BitVec 16)) :
    slots4 (sp + 0x0a30#64) h0 h1 h2 h3 =
      (ptsTo (sp + 0x0a30#64) .full (packHalfwordsLE h0) ∗
       ptsTo (sp + 0x0c50#64) .full (packHalfwordsLE h1) ∗
       ptsTo (sp + 0x0e70#64) .full (packHalfwordsLE h2) ∗
       ptsTo (sp + 0x1090#64) .full (packHalfwordsLE h3)) := by
  unfold slots4
  rw [show (sp + 0x0a30#64) + 544#64 = sp + 0x0c50#64 by bv_omega,
      show (sp + 0x0a30#64) + 1088#64 = sp + 0x0e70#64 by bv_omega,
      show (sp + 0x0a30#64) + 1632#64 = sp + 0x1090#64 by bv_omega]

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a
