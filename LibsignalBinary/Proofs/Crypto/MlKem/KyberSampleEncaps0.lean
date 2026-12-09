/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Encaps `SampleNTT` Initial Absorb `K4..K5` & `enc_absorb6_ok` (`KyberSampleEncaps0`)

Steps `kyberEncapsNeonAtom` from `+0x16e8` to `+0x1e90` (`encK4..encK5`) and composes
`enc_k01_ok`, `enc_k23_ok`, and `enc_k45_ok` into `enc_absorb6_ok` (`+0x07e4 -> +0x1e90`)
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakAbsorb
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  enter_seg_block exit_seg_block step_keccak_block exit_keccak_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (shake128Seed)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc (encK3VState)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc (
  encK4Atom encK4Atom_sub encK4Mem encK4ExitMem encK4VState encK4_ok
  encK5Atom encK5Atom_sub encK5Mem encK5ExitMem encK5VState encK5_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  KyberSampleEncapsPlacement EncapsSampleCtx EncRowRegs encRowConsts encRowScratchUninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (
  spDual spU16 EncMidRegs encAfterK1Spills encAfterK3Spills enc_k01_ok enc_k23_ok
)

attribute [local irreducible] keccakF1600 keccakAbsorb

@[expose] def encK3ToK4Atom : CodeAtom :=
  subAtom 1107 (slice_atom_bytes% kyberEncapsNeonAtom 0x16e8 0xb0)
theorem encK3ToK4Atom_len : encK3ToK4Atom.bytes.length = 0xb0 := by decide +kernel
theorem encK3ToK4Atom_norel : encK3ToK4Atom.relocs = [] := rfl
theorem encK3ToK4Atom_align : Nat.max encK3ToK4Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encK3ToK4Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encK3ToK4Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x16e8#64)) := by
  rw [show encK3ToK4Atom = subAtom 1107 encK3ToK4Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x16e8) (len := 0xb0)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def encK4ToK5Atom : CodeAtom :=
  subAtom 1108 (slice_atom_bytes% kyberEncapsNeonAtom 0x1ac4 0x98)
theorem encK4ToK5Atom_len : encK4ToK5Atom.bytes.length = 0x98 := by decide +kernel
theorem encK4ToK5Atom_norel : encK4ToK5Atom.relocs = [] := rfl
theorem encK4ToK5Atom_align : Nat.max encK4ToK5Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encK4ToK5Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encK4ToK5Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x1ac4#64)) := by
  rw [show encK4ToK5Atom = subAtom 1108 encK4ToK5Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x1ac4) (len := 0x98)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def encAfterK5Spills (sp : BitVec 64) (s0_0 s1_0 s2_0 s3_0 : KeccakState) : SepProp :=
  let s0_1 := keccakF1600 s0_0; let s1_1 := keccakF1600 s1_0
  let s0_2 := keccakF1600 s0_1; let s1_2 := keccakF1600 s1_1
  let s2_1 := keccakF1600 s2_0; let s3_1 := keccakF1600 s3_0
  let s2_2 := keccakF1600 s2_1; let s3_2 := keccakF1600 s3_1
  spDual sp 0x0f0 s2_1 s3_1 20 ∗ spDual sp 0x100 s0_1 s1_1 20 ∗ spDual sp 0x160 s2_1 s3_1 0 ∗
  spDual sp 0x170 s2_1 s3_1 10 ∗ spDual sp 0x180 s2_1 s3_1 5 ∗ spDual sp 0x190 s2_1 s3_1 15 ∗
  spDual sp 0x1a0 s2_1 s3_1 16 ∗ spDual sp 0x1b0 s2_1 s3_1 6 ∗ spDual sp 0x1c0 s2_1 s3_1 11 ∗
  spDual sp 0x1d0 s2_1 s3_1 2 ∗ spDual sp 0x1e0 s2_1 s3_1 7 ∗ spDual sp 0x1f0 s2_1 s3_1 13 ∗
  spDual sp 0x200 s0_1 s1_1 0 ∗ spDual sp 0x210 s0_1 s1_1 10 ∗ spDual sp 0x220 s0_1 s1_1 5 ∗
  spDual sp 0x230 s0_1 s1_1 15 ∗ spDual sp 0x240 s0_1 s1_1 16 ∗ spDual sp 0x250 s0_1 s1_1 6 ∗
  spDual sp 0x260 s0_1 s1_1 11 ∗ spDual sp 0x270 s0_1 s1_1 12 ∗ spDual sp 0x280 s0_1 s1_1 7 ∗
  spDual sp 0x290 s0_1 s1_1 18 ∗ spDual sp 0x2a0 s0_1 s1_1 13 ∗ spDual sp 0x2b0 s0_1 s1_1 14 ∗
  spDual sp 0x2c0 s2_0 s3_0 0 ∗ spDual sp 0x2d0 s2_0 s3_0 20 ∗ spDual sp 0x2e0 s2_0 s3_0 5 ∗
  spDual sp 0x2f0 s2_0 s3_0 2 ∗ spDual sp 0x300 s2_0 s3_0 6 ∗ spDual sp 0x310 s2_0 s3_0 3 ∗
  spDual sp 0x320 s0_0 s1_0 0 ∗ spDual sp 0x330 s0_0 s1_0 18 ∗ spDual sp 0x340 s0_0 s1_0 20 ∗
  spDual sp 0x350 s2_0 s3_0 15 ∗ spDual sp 0x360 s2_0 s3_0 10 ∗ spDual sp 0x370 s2_0 s3_0 16 ∗
  spDual sp 0x380 s2_0 s3_0 17 ∗ spDual sp 0x390 s2_0 s3_0 11 ∗ spDual sp 0x3a0 s2_0 s3_0 12 ∗
  spDual sp 0x3b0 s2_0 s3_0 18 ∗ spDual sp 0x3c0 s2_0 s3_0 13 ∗ spDual sp 0x3d0 s0_0 s1_0 15 ∗
  spDual sp 0x3e0 s0_0 s1_0 10 ∗ spDual sp 0x3f0 s0_0 s1_0 16 ∗ spDual sp 0x400 s0_0 s1_0 5 ∗
  spDual sp 0x410 s0_0 s1_0 17 ∗ spDual sp 0x420 s0_0 s1_0 11 ∗ spDual sp 0x430 s0_0 s1_0 6 ∗
  spDual sp 0x440 s0_0 s1_0 12 ∗ spDual sp 0x450 s0_0 s1_0 14 ∗ spDual sp 0x470 s0_2 s1_2 20 ∗
  spDual sp 0x480 s0_2 s1_2 0 ∗ spDual sp 0x490 s0_2 s1_2 16 ∗ spDual sp 0x4b0 s0_2 s1_2 10 ∗
  spDual sp 0x4c0 s0_2 s1_2 11 ∗ spDual sp 0x4d0 s0_2 s1_2 8 ∗ spDual sp 0x4e0 s2_0 s3_0 21 ∗
  spDual sp 0x4f0 s0_2 s1_2 21 ∗ spDual sp 0x500 s2_1 s3_1 1 ∗ spDual sp 0x510 s0_1 s1_1 1 ∗
  spDual sp 0x520 s0_1 s1_1 2 ∗ spDual sp 0x530 s0_1 s1_1 3 ∗ spDual sp 0x540 s0_1 s1_1 8 ∗
  spDual sp 0x550 s0_1 s1_1 9 ∗ spDual sp 0x560 s2_1 s3_1 17 ∗ spDual sp 0x570 s2_1 s3_1 12 ∗
  spDual sp 0x580 s2_1 s3_1 18 ∗ spDual sp 0x590 s2_1 s3_1 19 ∗ spDual sp 0x5a0 s2_1 s3_1 14 ∗
  spDual sp 0x5b0 s0_1 s1_1 17 ∗ spDual sp 0x5c0 s0_1 s1_1 19 ∗ spDual sp 0x5d0 s2_0 s3_0 1 ∗
  spDual sp 0x5e0 s2_0 s3_0 7 ∗ spDual sp 0x5f0 s2_0 s3_0 8 ∗ spDual sp 0x600 s2_0 s3_0 9 ∗
  spDual sp 0x610 s0_0 s1_0 1 ∗ spDual sp 0x620 s0_0 s1_0 2 ∗ spDual sp 0x630 s0_0 s1_0 8 ∗
  spDual sp 0x640 s0_0 s1_0 9 ∗ spDual sp 0x650 s2_1 s3_1 3 ∗ spDual sp 0x660 s0_1 s1_1 4 ∗
  spDual sp 0x670 s2_0 s3_0 19 ∗ spDual sp 0x680 s2_0 s3_0 14 ∗ spDual sp 0x690 s0_0 s1_0 7 ∗
  spDual sp 0x6a0 s0_0 s1_0 13 ∗ spDual sp 0x6b0 s0_0 s1_0 19 ∗ spDual sp 0x6c0 s0_0 s1_0 4 ∗
  spDual sp 0x6d0 s2_0 s3_0 22 ∗ spDual sp 0x6e0 s0_2 s1_2 5 ∗ spDual sp 0x700 s2_2 s3_2 12 ∗
  spDual sp 0x720 s0_2 s1_2 17 ∗ spDual sp 0x730 s0_2 s1_2 6 ∗ spDual sp 0x740 s0_2 s1_2 12 ∗
  spDual sp 0x750 s0_2 s1_2 18 ∗ spDual sp 0x760 s0_2 s1_2 14 ∗ spDual sp 0x770 s2_1 s3_1 8 ∗
  spDual sp 0x780 s2_0 s3_0 4 ∗ spDual sp 0x790 s2_2 s3_2 15 ∗ spDual sp 0x7b0 s2_2 s3_2 7 ∗
  spDual sp 0x7d0 s2_1 s3_1 9 ∗ spDual sp 0x7f0 s2_1 s3_1 4 ∗ spDual sp 0x820 s0_2 s1_2 23 ∗
  spDual sp 0x830 s0_0 s1_0 3 ∗ spDual sp 0x850 s0_2 s1_2 15 ∗ spDual sp 0x860 s0_2 s1_2 1 ∗
  spDual sp 0x890 s0_2 s1_2 19 ∗ spDual sp 0x8a0 s0_2 s1_2 7 ∗ spDual sp 0x8b0 s0_2 s1_2 13 ∗
  spDual sp 0x8c0 s0_2 s1_2 22 ∗ spDual sp 0x8d0 s2_2 s3_2 3 ∗ spDual sp 0x8e0 s2_2 s3_2 5 ∗
  spDual sp 0x8f0 s2_2 s3_2 13 ∗ spDual sp 0x910 s2_2 s3_2 6 ∗ spDual sp 0x930 s0_2 s1_2 9 ∗
  spDual sp 0x950 s0_2 s1_2 3 ∗ spDual sp 0x960 s0_2 s1_2 24 ∗ spDual sp 0x980 s2_2 s3_2 4 ∗
  spDual sp 0x990 s0_2 s1_2 2 ∗ spDual sp 0x9a0 s0_2 s1_2 4 ∗ spU16 sp 0x460 ∗ spU16 sp 0x4a0 ∗
  spU16 sp 0x6f0 ∗ spU16 sp 0x710 ∗ spU16 sp 0x7a0 ∗ spU16 sp 0x7c0 ∗ spU16 sp 0x810 ∗
  spU16 sp 0x840 ∗ spU16 sp 0x870 ∗ spU16 sp 0x880 ∗ spU16 sp 0x900 ∗ spU16 sp 0x920 ∗
  spU16 sp 0x940 ∗ spU16 sp 0x970

set_option maxHeartbeats 400000 in
theorem enc_k45_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    {i : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hmid : EncMidRegs pl sp fp i rb)
    (hv3 : encK3VState rb (keccakF1600 (keccakF1600 s0_0)) (keccakF1600 (keccakF1600 s1_0)))
    (hcont : ∀ rb' : MachineRegs,
      EncMidRegs pl sp fp i rb' →
      encK5VState rb' (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)
        (ctx ∗ (regsOwn rb' ∗ (encAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x16e8#64)
      (ctx ∗ (regsOwn rb ∗ (encAfterK3Spills sp s0_0 s1_0 s2_0 s3_0 ∗ R))) post := by
  have hsp990 : sp.toNat + 0x990 ≤ 2 ^ 64 := by omega
  rcases hmid with ⟨hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv3 with ⟨w3_0, w3_1, w3_2, w3_3, w3_4, w3_5, w3_6, w3_7, w3_8, w3_9, w3_10, w3_11, w3_12, w3_13, w3_14, w3_15, w3_16, w3_17, w3_18, w3_19, w3_20, w3_21, w3_22, w3_23, w3_24⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29
  dsimp only at w3_0 w3_1 w3_2 w3_3 w3_4 w3_5 w3_6 w3_7 w3_8 w3_9 w3_10 w3_11 w3_12
  dsimp only at w3_13 w3_14 w3_15 w3_16 w3_17 w3_18 w3_19 w3_20 w3_21 w3_22 w3_23 w3_24
  cases hsp.symm; subst w3_0 w3_1 w3_2 w3_3 w3_4 w3_5 w3_6 w3_7 w3_8 w3_9 w3_10 w3_11 w3_12
  subst w3_13 w3_14 w3_15 w3_16 w3_17 w3_18 w3_19 w3_20 w3_21 w3_22 w3_23 w3_24
  unfold encAfterK3Spills spDual spU16
  dsimp only
  flat_sp
  refine enter_seg_block 0x16e8 hctx.code (encK3ToK4Atom_sub pl) ?_
  sym_sample_seg encK3ToK4Atom encK3ToK4Atom_len encK3ToK4Atom_norel encK3ToK4Atom_align hsp16 to 0xb0
  refine bind_regs_code fun rbK4 hrbK4 => ?_
  exit_seg 0x16e8 0xb0
  flat_sp
  prep_sp16 sp [0x650, 0x770, 0x7d0, 0x7f0] [0x500, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x940, 0x970, 0x980]
  refine step_keccak_block 0x1798 hctx.code hctx.keccakRc (encK4Atom_sub pl) rfl (by decide)
    fun plSub4 hplSub4 hrcSub4 => ?_
  refine encK4_ok hsp16 hsp990 s2_0 s3_0
    (by rw [hrbK4]) (by rw [hrbK4, hrcSub4]; exact hx21) (by rw [hrbK4])
    (by rw [hrbK4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA4 hk4 _ hvA4 => ?_
  refine exit_keccak_block 0x1798 0x32c hplSub4 ?_
  have hmidA4 : EncMidRegs pl sp fp i rbA4 := by
    rcases hk4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK4] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19, h20.trans hx20, h21.trans hx21, h22.trans hx22,
           h23.trans hx23, h24.trans hx24, h25.trans hx25, h26.trans hx26,
           h27.trans hx27, h29.trans hx29⟩
  rcases hmidA4 with ⟨hspA4, hx19A4, hx20A4, hx21A4, hx22A4, hx23A4, hx24A4, hx25A4, hx26A4, hx27A4, hx29A4⟩
  rcases hvA4 with ⟨w4_0, w4_1, w4_2, w4_3, w4_4, w4_5, w4_6, w4_7, w4_8, w4_9, w4_10, w4_11, w4_12, w4_13, w4_14, w4_15, w4_16, w4_17, w4_18, w4_19, w4_20⟩
  rcases rbA4 with ⟨dx0, dx1, dx2, dx3, dx4, dx5, dx6, dx7, dx8, dx9, dx10, dx11, dx12, dx13, dx14, dx15,
    dx16, dx17, dx18, dx19, dx20, dx21, dx22, dx23, dx24, dx25, dx26, dx27, dx28, dx29, dx30, drsp, dpst, dfpsr, dsv⟩
  rcases dsv with ⟨dv0, dv1, dv2, dv3, dv4, dv5, dv6, dv7, dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15,
    dv16, dv17, dv18, dv19, dv20, dv21, dv22, dv23, dv24, dv25, dv26, dv27, dv28, dv29, dv30, dv31⟩
  dsimp only at hspA4 hx19A4 hx20A4 hx21A4 hx22A4 hx23A4 hx24A4 hx25A4 hx26A4 hx27A4 hx29A4
  dsimp only at w4_0 w4_1 w4_2 w4_3 w4_4 w4_5 w4_6 w4_7 w4_8 w4_9 w4_10
  dsimp only at w4_11 w4_12 w4_13 w4_14 w4_15 w4_16 w4_17 w4_18 w4_19 w4_20
  cases hspA4.symm; subst w4_0 w4_1 w4_2 w4_3 w4_4 w4_5 w4_6 w4_7 w4_8 w4_9 w4_10
  subst w4_11 w4_12 w4_13 w4_14 w4_15 w4_16 w4_17 w4_18 w4_19 w4_20
  unfold encK4ExitMem
  flat_sp
  refine enter_seg_block 0x1ac4 hctx.code (encK4ToK5Atom_sub pl) ?_
  sym_sample_seg encK4ToK5Atom encK4ToK5Atom_len encK4ToK5Atom_norel encK4ToK5Atom_align hsp16 to 0x98
  refine bind_regs_code fun rbK5 hrbK5 => ?_
  exit_seg 0x1ac4 0x98
  flat_sp
  prep_sp16 sp [0x700, 0x790, 0x7b0, 0x8d0, 0x8e0, 0x8f0, 0x910, 0x980] [0x6f0, 0x710, 0x7a0, 0x7c0, 0x810, 0x900, 0x920, 0x940, 0x970]
  refine step_keccak_block 0x1b5c hctx.code hctx.keccakRc (encK5Atom_sub pl) rfl (by decide)
    fun plSub5 hplSub5 hrcSub5 => ?_
  refine encK5_ok hsp16 hsp990 (keccakF1600 s2_0) (keccakF1600 s3_0)
    (by rw [hrbK5]) (by rw [hrbK5, hrcSub5]; exact hx21A4) (by rw [hrbK5])
    (by rw [hrbK5]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rb' hk5 _ hv5 => ?_
  refine exit_keccak_block 0x1b5c 0x334 hplSub5 ?_
  have hmid' : EncMidRegs pl sp fp i rb' := by
    rcases hk5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK5] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19A4, h20.trans hx20A4, h21.trans hx21A4, h22.trans hx22A4,
           h23.trans hx23A4, h24.trans hx24A4, h25.trans hx25A4, h26.trans hx26A4,
           h27.trans hx27A4, h29.trans hx29A4⟩
  unfold encK5ExitMem encK5Mem
  flat_sp
  prep_sp16 sp [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x470, 0x480, 0x490, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x700, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7b0, 0x7d0, 0x7f0, 0x820, 0x830, 0x850, 0x860, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x910, 0x930, 0x950, 0x960, 0x980, 0x990, 0x9a0] [0x460, 0x4a0, 0x6f0, 0x710, 0x7a0, 0x7c0, 0x810, 0x840, 0x870, 0x880, 0x900, 0x920, 0x940, 0x970]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (encAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗ _))) post
  exact hcont rb' hmid' hv5

/-- Combined `+0x07e4 -> +0x1e90` stepper: initializes `cnts4` and `slots4`, and runs all 6
    initial `SHAKE-128` block permutations (`encK0..encK5`). -/
theorem enc_absorb6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i : Nat} (hi : i < 4) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hregs : EncRowRegs pl sp fp i rb)
    (hcont : ∀ rb' : MachineRegs,
      let s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)
      let s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1)
      let s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)
      let s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3)
      EncMidRegs pl sp fp i rb' →
      encK5VState rb' (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           encAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗
           cnts4 (sp + 0x60c0#64) 0 0 0 0 ∗
           ptsTo (sp + 0x0a30#64) .full (List.replicate 2176 0#8) ∗
           ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07e4#64)
      (ctx ∗ (regsOwn rb ∗
        (encRowConsts sp dqE8 rho ∗
         encRowScratchUninit sp ∗
         ptsToUninit (sp + 0x60c0#64) 32 ∗
         ptsToUninit (sp + 0x0a30#64) 2176 ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post := by
  refine enc_k01_ok hpl hctx hsp16 hspBnd hrho hi hregs fun rb1 hm1 hv1 => ?_
  let s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)
  let s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1)
  let s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)
  let s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3)
  have hpre1 :
      (ctx ∗ (regsOwn rb1 ∗
        (encRowConsts sp dqE8 rho ∗ encAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
         cnts4 (sp + 0x60c0#64) 0 0 0 0 ∗
         ptsTo (sp + 0x0a30#64) .full (List.replicate 2176 0#8) ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) ⊢
      (ctx ∗ (regsOwn rb1 ∗
        (encAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗
         (encRowConsts sp dqE8 rho ∗ cnts4 (sp + 0x60c0#64) 0 0 0 0 ∗
          ptsTo (sp + 0x0a30#64) .full (List.replicate 2176 0#8) ∗ R)))) := by
    sep_perm
  refine AtomSep.Reaches.mono_pre hpre1 ?_
  refine enc_k23_ok hpl hctx hsp16 hspBnd hm1 hv1 fun rb2 hm2 hv3 => ?_
  refine enc_k45_ok hctx hsp16 hspBnd hm2 hv3 fun rb' hm' hv5 => ?_
  refine AtomSep.Reaches.mono_pre ?_ (hcont rb' hm' hv5)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0
