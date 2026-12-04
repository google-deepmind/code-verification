/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLetSimp

/-!
# Kyber-1024 `decapsulate` `u'` Unrolled `InvNTT` (`len = 8..128 + Barrett`) — Part 1 (`Ntt1024InvU1a`)

Proves the 662-instruction relocation-free unrolled `invert_ntt_montgomery` slice
(`kyberDecapsNeonAtom +0xa604..+0xb05c`, `subAtom 4110..4112`) via
3-segment stage-folded symbolic execution for Round-3 Kyber-1024
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1a

open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Reaches MachineRegs regsOwn ptsToU128 ptsToUninit sepConj sepConj_assoc)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h simdBarrett8h_eq_mla
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len subAtom uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (reaches_cps_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  Vec32 vec32Slots
  stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
  invMont_k06 invMont_k07 invMont_k08 invMont_k09 invMont_k10 invMont_k11 invMont_k12 invMont_k13
  invMont_k14 invMont_k15 invMont_k16 invMont_k17 invMont_k18 invMont_k19 invMont_k20 invMont_k21
  invMont_k22 invMont_k23 invMont_k24 invMont_k25 invMont_k26 invMont_k27 invMont_k28 invMont_k29
  invMont_k30 invMont_k31
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold (
  fold_s1_00 fold_s1_01 fold_s1_02 fold_s1_03 fold_s1_04 fold_s1_05 fold_s1_06 fold_s1_07
  fold_s1_08 fold_s1_09 fold_s1_10 fold_s1_11 fold_s1_12 fold_s1_13 fold_s1_14 fold_s1_15
  fold_s1_16 fold_s1_17 fold_s1_18 fold_s1_19 fold_s1_20 fold_s1_21 fold_s1_22 fold_s1_23
  fold_s1_24 fold_s1_25 fold_s1_26 fold_s1_27 fold_s1_28 fold_s1_29 fold_s1_30 fold_s1_31
  fold_s2_00 fold_s2_01 fold_s2_02 fold_s2_03 fold_s2_04 fold_s2_05 fold_s2_06 fold_s2_07
  fold_s2_08 fold_s2_09 fold_s2_10 fold_s2_11 fold_s2_12 fold_s2_13 fold_s2_14 fold_s2_15
  fold_s2_16 fold_s2_17 fold_s2_18 fold_s2_19 fold_s2_20 fold_s2_21 fold_s2_22 fold_s2_23
  fold_s2_24 fold_s2_25 fold_s2_26 fold_s2_27 fold_s2_28 fold_s2_29 fold_s2_30 fold_s2_31
  fold_s3_00 fold_s3_01 fold_s3_02 fold_s3_03 fold_s3_04 fold_s3_05 fold_s3_06 fold_s3_07
  fold_s3_08 fold_s3_09 fold_s3_10 fold_s3_11 fold_s3_12 fold_s3_13 fold_s3_16 fold_s3_17
)

private theorem bv_movw_truncate16 (n : Nat) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n))) =
      BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem bv_ofNat64_truncate16 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem apply_seg_hnext {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp} {rb1 : MachineRegs} {MR1 MR2 : SepProp}
    {post : BitVec 64 → SepProp}
    (heq : MR1 = MR2)
    (hcont : Reaches onExit pc (C ∗ regsOwn rb1 ∗ MR2) post) :
    Reaches onExit pc (C ∗ regsOwn rb1 ∗ MR1) post := by
  rw [heq]; exact hcont

private def segAAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4110 (lit_slice_bytes% kyberDecapsNeonAtom 0xa604 0x2fc)
private theorem segAAtom_len : segAAtom.bytes.length = 0x2fc := by decide +kernel
private theorem segAAtom_norel : segAAtom.relocs = [] := rfl
private theorem segAAtom_align : Nat.max segAAtom.align 4 % 4 = 0 := rfl

private def segBAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4111 (lit_slice_bytes% kyberDecapsNeonAtom 0xa900 0x39c)
private theorem segBAtom_len : segBAtom.bytes.length = 0x39c := by decide +kernel
private theorem segBAtom_norel : segBAtom.relocs = [] := rfl
private theorem segBAtom_align : Nat.max segBAtom.align 4 % 4 = 0 := rfl

private def segCAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4112 (lit_slice_bytes% kyberDecapsNeonAtom 0xac9c 0x3c0)
private theorem segCAtom_len : segCAtom.bytes.length = 0x3c0 := by decide +kernel
private theorem segCAtom_norel : segCAtom.relocs = [] := rfl
private theorem segCAtom_align : Nat.max segCAtom.align 4 % 4 = 0 := rfl

/-- GPRs preserved across `kyberDecapsNeonAtom +0xa604..+0xbbbc`. -/
@[expose] def DecUUnrolledRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧
  rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧
  rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧
  rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp

theorem DecUUnrolledRegsPreserved_refl (rb : MachineRegs) : DecUUnrolledRegsPreserved rb rb := by
  simp [DecUUnrolledRegsPreserved]

theorem DecUUnrolledRegsPreserved_trans {a b c : MachineRegs}
    (h1 : DecUUnrolledRegsPreserved a b) (h2 : DecUUnrolledRegsPreserved b c) : DecUUnrolledRegsPreserved a c := by
  simp only [DecUUnrolledRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

private def midMem0 (uBase : BitVec 64) (rb0 : MachineRegs) (s0 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s0.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s0.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s0.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s0.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s0.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s0.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s0.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s0.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s0.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s0.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s0.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s0.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s0.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s0.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s0.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s0.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s0.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s0.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s0.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s0.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s0.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s0.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s0.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s0.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s0.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s0.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s0.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s0.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s0.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s0.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s0.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s0.v31) ∗ ptsToUninit (rb0.sp + 0x870#64) 16 ∗
  ptsToUninit (rb0.sp + 0x880#64) 16 ∗ ptsToUninit (rb0.sp + 0x890#64) 16 ∗ ptsToUninit (rb0.sp + 0x8a0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x8b0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8c0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8d0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x8e0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8f0#64) 16 ∗ ptsToUninit (rb0.sp + 0x900#64) 16 ∗
  ptsToUninit (rb0.sp + 0x910#64) 16 ∗ ptsToUninit (rb0.sp + 0x920#64) 16 ∗ ptsToUninit (rb0.sp + 0x930#64) 16 ∗
  ptsToUninit (rb0.sp + 0x940#64) 16 ∗ ptsToUninit (rb0.sp + 0x950#64) 16 ∗ ptsToUninit (rb0.sp + 0x960#64) 16 ∗
  ptsToUninit (rb0.sp + 0x970#64) 16 ∗ ptsToUninit (rb0.sp + 0x980#64) 16 ∗ ptsToUninit (rb0.sp + 0x990#64) 16 ∗
  ptsToUninit (rb0.sp + 0x9a0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9b0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9c0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x9d0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9e0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9f0#64) 16

private def midMem1 (uBase : BitVec 64) (rb0 : MachineRegs) (s0 s1 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s1.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s1.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s1.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s1.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s1.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s1.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s1.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s1.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s1.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s1.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s1.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s1.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s1.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s1.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s1.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s1.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s1.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s1.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s1.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s1.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s0.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s0.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s0.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s0.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s0.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s0.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s0.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s0.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s0.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s0.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s0.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s0.v31) ∗ ptsToUninit (rb0.sp + 0x870#64) 16 ∗
  ptsToUninit (rb0.sp + 0x880#64) 16 ∗ ptsToUninit (rb0.sp + 0x890#64) 16 ∗ ptsToUninit (rb0.sp + 0x8a0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x8b0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8c0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8d0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x8e0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8f0#64) 16 ∗ ptsToUninit (rb0.sp + 0x900#64) 16 ∗
  ptsToUninit (rb0.sp + 0x910#64) 16 ∗ ptsToUninit (rb0.sp + 0x920#64) 16 ∗ ptsToUninit (rb0.sp + 0x930#64) 16 ∗
  ptsToUninit (rb0.sp + 0x940#64) 16 ∗ ptsToUninit (rb0.sp + 0x950#64) 16 ∗ ptsToUninit (rb0.sp + 0x960#64) 16 ∗
  ptsToUninit (rb0.sp + 0x970#64) 16 ∗ ptsToUninit (rb0.sp + 0x980#64) 16 ∗ ptsToUninit (rb0.sp + 0x990#64) 16 ∗
  ptsToUninit (rb0.sp + 0x9a0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9b0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9c0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x9d0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9e0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9f0#64) 16

private def midMem2 (uBase : BitVec 64) (rb0 : MachineRegs) (s0 s1 s2 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s1.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s1.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s1.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s1.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s1.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s1.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s1.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s1.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s1.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s1.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s1.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s1.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s1.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s1.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s1.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s1.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s1.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s1.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s1.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s1.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s1.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s1.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s1.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s1.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s1.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s0.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s0.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s0.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s0.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s0.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s0.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s1.v31) ∗ ptsToUninit (rb0.sp + 0x870#64) 16 ∗
  ptsToU128 (rb0.sp + 0x880#64) .full (s2.v15) ∗ ptsToU128 (rb0.sp + 0x890#64) .full (s2.v16) ∗ ptsToUninit (rb0.sp + 0x8a0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x8b0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8c0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8d0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x8e0#64) 16 ∗ ptsToU128 (rb0.sp + 0x8f0#64) .full (s2.v00) ∗ ptsToU128 (rb0.sp + 0x900#64) .full (s1.v26) ∗
  ptsToU128 (rb0.sp + 0x910#64) .full (s2.v01) ∗ ptsToU128 (rb0.sp + 0x920#64) .full (s2.v14) ∗ ptsToU128 (rb0.sp + 0x930#64) .full (s2.v10) ∗
  ptsToU128 (rb0.sp + 0x940#64) .full (s2.v11) ∗ ptsToU128 (rb0.sp + 0x950#64) .full (s1.v27) ∗ ptsToU128 (rb0.sp + 0x960#64) .full (s1.v24) ∗
  ptsToU128 (rb0.sp + 0x970#64) .full (s2.v08) ∗ ptsToU128 (rb0.sp + 0x980#64) .full (s2.v06) ∗ ptsToU128 (rb0.sp + 0x990#64) .full (s2.v18) ∗
  ptsToU128 (rb0.sp + 0x9a0#64) .full (s2.v02) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s1.v25) ∗ ptsToU128 (rb0.sp + 0x9c0#64) .full (s1.v30) ∗
  ptsToU128 (rb0.sp + 0x9d0#64) .full (s1.v28) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (s2.v03) ∗ ptsToU128 (rb0.sp + 0x9f0#64) .full (s1.v29)

@[expose] def midMemMid (uBase : BitVec 64) (rb0 : MachineRegs) (s1 s2 s3 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s1.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s1.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s1.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s1.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s1.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s1.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s1.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s1.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s1.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s1.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s1.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s1.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s1.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s1.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s1.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s1.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s1.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s1.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s1.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s1.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s1.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s1.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s1.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s1.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s1.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s1.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s1.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s1.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s1.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s1.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s1.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s1.v31) ∗ ptsToU128 (rb0.sp + 0x870#64) .full (s2.v23) ∗
  ptsToU128 (rb0.sp + 0x880#64) .full (s2.v15) ∗ ptsToU128 (rb0.sp + 0x890#64) .full (s2.v16) ∗ ptsToU128 (rb0.sp + 0x8a0#64) .full (s2.v31) ∗
  ptsToU128 (rb0.sp + 0x8b0#64) .full (s2.v22) ∗ ptsToU128 (rb0.sp + 0x8c0#64) .full (s2.v24) ∗ ptsToU128 (rb0.sp + 0x8d0#64) .full (s2.v25) ∗
  ptsToU128 (rb0.sp + 0x8e0#64) .full (s2.v19) ∗ ptsToU128 (rb0.sp + 0x8f0#64) .full (s2.v30) ∗ ptsToU128 (rb0.sp + 0x900#64) .full (s3.v13) ∗
  ptsToU128 (rb0.sp + 0x910#64) .full (s3.v12) ∗ ptsToU128 (rb0.sp + 0x920#64) .full (s2.v14) ∗ ptsToU128 (rb0.sp + 0x930#64) .full (s2.v10) ∗
  ptsToU128 (rb0.sp + 0x940#64) .full (s2.v11) ∗ ptsToU128 (rb0.sp + 0x950#64) .full (s3.v00) ∗ ptsToU128 (rb0.sp + 0x960#64) .full (s2.v27) ∗
  ptsToU128 (rb0.sp + 0x970#64) .full (s3.v03) ∗ ptsToU128 (rb0.sp + 0x980#64) .full (s3.v02) ∗ ptsToU128 (rb0.sp + 0x990#64) .full (s2.v18) ∗
  ptsToU128 (rb0.sp + 0x9a0#64) .full (s3.v01) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s2.v26) ∗ ptsToU128 (rb0.sp + 0x9c0#64) .full (s3.v05) ∗
  ptsToU128 (rb0.sp + 0x9d0#64) .full (s3.v06) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (s3.v07) ∗ ptsToU128 (rb0.sp + 0x9f0#64) .full (s3.v04)

private theorem generalize_dead_segA {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv6 dv7 dv9 dv10 dv12 dv13 dv14 dv15 dv26 dv28 dv29 dv30 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1, v2, v3, v4, v5, v6 := dv6, v7 := dv7, v8, v9 := dv9, v10 := dv10,
                                 v11, v12 := dv12, v13 := dv13, v14 := dv14, v15 := dv15, v16, v17, v18, v19, v20, v21,
                                 v22, v23, v24, v25, v26 := dv26, v27, v28 := dv28, v29 := dv29, v30 := dv30, v31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v6 v7 v9 v10 v12 v13 v14 v15 v26 v28 v29 v30

set_option maxHeartbeats 400000 in
private theorem segA_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase : BitVec 64) (rb0 rb : MachineRegs) (s0 s1 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs1 : stage8Vec32 s0 = s1)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : DecUUnrolledRegsPreserved rb0 rb)
    (hub0 : rb0.x30 = uBase)
    (hw25_0 : rb0.x25.truncate 16 = 0xfd0a#16)
    (hw26_0 : rb0.x26.truncate 16 = 0x7b0a#16)
    (hv0 : rb.simd.v0 = rb0.simd.v0) (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 → rb'.x9 = 0xfad3#64 →
      rb'.x15 = rb0.x13 → rb'.simd.v0 = rb0.simd.v0 →
      rb'.simd.v1 = s0.v27 → rb'.simd.v2 = s1.v24 →
      rb'.simd.v3 = s0.v26 → rb'.simd.v4 = s1.v22 →
      rb'.simd.v5 = simdMul8h (simdSub8h (s0.v27) (s0.v26)) (dup8x16 39176#16) → rb'.simd.v8 = dup8x16 17363#16 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v18 = s1.v20 →
      rb'.simd.v19 = s1.v23 → rb'.simd.v20 = s0.v29 →
      rb'.simd.v21 = s1.v21 → rb'.simd.v22 = s0.v28 →
      rb'.simd.v23 = simdSqdmulh8h (simdSub8h (s0.v25) (s0.v24)) (dup8x16 383#16) → rb'.simd.v24 = dup8x16 64211#16 →
      rb'.simd.v25 = simdSqdmulh8h (simdMul8h (simdSub8h (s0.v25) (s0.v24)) (dup8x16 36479#16)) (dup8x16 3329#16) → rb'.simd.v27 = simdSqdmulh8h (simdSub8h (s0.v27) (s0.v26)) (dup8x16 264#16) →
      rb'.simd.v31 = simdSub8h (s0.v29) (s0.v28) →
      Reaches onExit (plCode.atomAddr segAAtom.id + 0x2fc#64)
        (CodeAtomLoaded segAAtom plCode ∗ regsOwn rb' ∗ (midMem1 uBase rb0 s0 s1) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segAAtom.id)
      (CodeAtomLoaded segAAtom plCode ∗ regsOwn rb ∗ (midMem0 uBase rb0 s0) ∗ R) post := by
  dsimp only [midMem0]
  simp only [DecUUnrolledRegsPreserved] at hpres
  rcases hpres with ⟨hpx0, hpx2, hpx3, hpx4, hpx5, hpx6, hpx7, hpx8, hpx10, hpx11, hpx12, hpx13, hpx14, hpx16, hpx17, hpx18, hpx19, hpx20, hpx21, hpx22, hpx23, hpx24, hpx25, hpx26, hpx27, hpx28, hpx29, hpx30, hpsp⟩
  rw [hub0] at hpx30
  have hw25 : rb.x25.truncate 16 = 0xfd0a#16 := by rw [hpx25]; exact hw25_0
  have hw26 : rb.x26.truncate 16 = 0x7b0a#16 := by rw [hpx26]; exact hw26_0
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at _hsp0 hw25 hw26 hpsp hpx0 hpx2 hpx3 hpx4 hpx5 hpx6 hpx7 hpx8 hpx10 hpx11 hpx12 hpx13 hpx14 hpx16 hpx17 hpx18 hpx19 hpx20 hpx21 hpx22 hpx23 hpx24 hpx27 hpx28 hpx29 hpx30 hv0 hv11 hv16 hv17 ⊢
  subst rsp; subst rx0; subst rx2; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx8; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx16; subst rx17; subst rx18; subst rx19; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx27; subst rx28; subst rx29; subst rx30; subst rv0; subst rv11; subst rv16; subst rv17
  rw [(BitVec.add_zero (plCode.atomAddr segAAtom.id)).symm]
  sym_inv_seg segAAtom segAAtom_len segAAtom_norel segAAtom_align to 0x2fc
  refine generalize_dead_segA fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    bv_movw_truncate16, invMont_k20, invMont_k21, invMont_k22, invMont_k23, invMont_k24,
    invMont_k25, invMont_k26, invMont_k27, invMont_k28, invMont_k29, invMont_k30,
    invMont_k31, fold_s1_00 hs1, fold_s1_01 hs1, fold_s1_02 hs1, fold_s1_03 hs1, fold_s1_04 hs1,
    fold_s1_05 hs1, fold_s1_06 hs1, fold_s1_07 hs1, fold_s1_08 hs1, fold_s1_09 hs1, fold_s1_10 hs1,
    fold_s1_11 hs1, fold_s1_12 hs1, fold_s1_13 hs1, fold_s1_14 hs1, fold_s1_15 hs1, fold_s1_16 hs1,
    fold_s1_17 hs1, fold_s1_18 hs1, fold_s1_19 hs1, fold_s1_20 hs1, fold_s1_21 hs1, fold_s1_22 hs1,
    fold_s1_23 hs1, fold_s1_24 hs1
  ]
  refine apply_seg_hnext (MR2 := (midMem1 uBase rb0 s0 s1) ∗ R)
    (by dsimp only [midMem1, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [DecUUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem generalize_dead_segB {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv12 dv14 dv15 dv19 dv27 dv29 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10,
                                 v11, v12 := dv12, v13, v14 := dv14, v15 := dv15, v16, v17, v18, v19 := dv19, v20, v21,
                                 v22, v23, v24, v25, v26, v27 := dv27, v28, v29 := dv29, v30, v31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v12 v14 v15 v19 v27 v29

set_option maxHeartbeats 400000 in
private theorem segB_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase : BitVec 64) (rb0 rb : MachineRegs) (s0 s1 s2 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs1 : stage8Vec32 s0 = s1) (hs2 : stage16Vec32 s1 = s2)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : DecUUnrolledRegsPreserved rb0 rb)
    (hub0 : rb0.x30 = uBase)
    (hw25_0 : rb0.x25.truncate 16 = 0xfd0a#16)
    (hw26_0 : rb0.x26.truncate 16 = 0x7b0a#16)
    (hx1 : rb.x1 = 16#64) (hx9 : rb.x9 = 0xfad3#64)
    (hx15 : rb.x15 = rb0.x13) (hv0 : rb.simd.v0 = rb0.simd.v0)
    (hv1 : rb.simd.v1 = s0.v27) (hv2 : rb.simd.v2 = s1.v24)
    (hv3 : rb.simd.v3 = s0.v26) (hv4 : rb.simd.v4 = s1.v22)
    (hv5 : rb.simd.v5 = simdMul8h (simdSub8h (s0.v27) (s0.v26)) (dup8x16 39176#16)) (hv8 : rb.simd.v8 = dup8x16 17363#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16) (hv18 : rb.simd.v18 = s1.v20)
    (hv19 : rb.simd.v19 = s1.v23) (hv20 : rb.simd.v20 = s0.v29)
    (hv21 : rb.simd.v21 = s1.v21) (hv22 : rb.simd.v22 = s0.v28)
    (hv23 : rb.simd.v23 = simdSqdmulh8h (simdSub8h (s0.v25) (s0.v24)) (dup8x16 383#16)) (hv24 : rb.simd.v24 = dup8x16 64211#16)
    (hv25 : rb.simd.v25 = simdSqdmulh8h (simdMul8h (simdSub8h (s0.v25) (s0.v24)) (dup8x16 36479#16)) (dup8x16 3329#16)) (hv27 : rb.simd.v27 = simdSqdmulh8h (simdSub8h (s0.v27) (s0.v26)) (dup8x16 264#16))
    (hv31 : rb.simd.v31 = simdSub8h (s0.v29) (s0.v28))
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 → rb'.x9 = 0x6c6e#64 →
      rb'.x15 = rb0.x13 → rb'.simd.v0 = rb0.simd.v0 →
      rb'.simd.v1 = dup8x16 1577#16 → rb'.simd.v2 = simdSshr8h (simdSqdmulh8h (simdSub8h (s1.v19) (s1.v17)) (dup8x16 182#16)) 1 →
      rb'.simd.v3 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (s1.v19) (s1.v17)) (dup8x16 49846#16)) (dup8x16 3329#16)) 1 → rb'.simd.v4 = s1.v24 →
      rb'.simd.v5 = simdSub8h (s1.v23) (s1.v21) → rb'.simd.v6 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s1.v22) (s1.v20)) (dup8x16 20159#16)) (dup8x16 1024#16) →
      rb'.simd.v7 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s1.v23) (s1.v21)) (dup8x16 20159#16)) (dup8x16 1024#16) → rb'.simd.v8 = s2.v07 →
      rb'.simd.v9 = dup8x16 61737#16 → rb'.simd.v10 = dup8x16 62207#16 →
      rb'.simd.v11 = s1.v27 → rb'.simd.v13 = s2.v17 →
      rb'.simd.v16 = dup8x16 3329#16 → rb'.simd.v17 = dup8x16 20159#16 →
      rb'.simd.v18 = simdSqdmulh8h (simdMul8h (simdSub8h (s1.v22) (s1.v20)) (dup8x16 61737#16)) (dup8x16 3329#16) → rb'.simd.v20 = s2.v12 →
      rb'.simd.v21 = s2.v04 → rb'.simd.v22 = simdAdd8h (s1.v22) (s1.v20) →
      rb'.simd.v23 = s1.v31 → rb'.simd.v24 = s1.v26 →
      rb'.simd.v25 = s2.v13 → rb'.simd.v26 = s2.v05 →
      rb'.simd.v28 = simdAdd8h (s1.v23) (s1.v21) → rb'.simd.v30 = simdSub8h (s1.v22) (s1.v20) →
      rb'.simd.v31 = s2.v09 →
      Reaches onExit (plCode.atomAddr segBAtom.id + 0x39c#64)
        (CodeAtomLoaded segBAtom plCode ∗ regsOwn rb' ∗ (midMem2 uBase rb0 s0 s1 s2) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segBAtom.id)
      (CodeAtomLoaded segBAtom plCode ∗ regsOwn rb ∗ (midMem1 uBase rb0 s0 s1) ∗ R) post := by
  dsimp only [midMem1]
  simp only [DecUUnrolledRegsPreserved] at hpres
  rcases hpres with ⟨hpx0, hpx2, hpx3, hpx4, hpx5, hpx6, hpx7, hpx8, hpx10, hpx11, hpx12, hpx13, hpx14, hpx16, hpx17, hpx18, hpx19, hpx20, hpx21, hpx22, hpx23, hpx24, hpx25, hpx26, hpx27, hpx28, hpx29, hpx30, hpsp⟩
  rw [hub0] at hpx30
  have hw25 : rb.x25.truncate 16 = 0xfd0a#16 := by rw [hpx25]; exact hw25_0
  have hw26 : rb.x26.truncate 16 = 0x7b0a#16 := by rw [hpx26]; exact hw26_0
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at _hsp0 hw25 hw26 hpsp hpx0 hpx2 hpx3 hpx4 hpx5 hpx6 hpx7 hpx8 hpx10 hpx11 hpx12 hpx13 hpx14 hpx16 hpx17 hpx18 hpx19 hpx20 hpx21 hpx22 hpx23 hpx24 hpx27 hpx28 hpx29 hpx30 hx1 hx9 hx15 hv0 hv1 hv2 hv3 hv4 hv5 hv8 hv11 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23 hv24 hv25 hv27 hv31 ⊢
  subst rsp; subst rx0; subst rx2; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx8; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx16; subst rx17; subst rx18; subst rx19; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx27; subst rx28; subst rx29; subst rx30; subst rx1; subst rx9; subst rx15; subst rv0; subst rv1; subst rv2; subst rv3; subst rv4; subst rv5; subst rv8; subst rv11; subst rv16; subst rv17; subst rv18; subst rv19; subst rv20; subst rv21; subst rv22; subst rv23; subst rv24; subst rv25; subst rv27; subst rv31
  rw [(BitVec.add_zero (plCode.atomAddr segBAtom.id)).symm]
  sym_inv_seg segBAtom segBAtom_len segBAtom_norel segBAtom_align to 0x39c
  refine generalize_dead_segB fun _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    bv_movw_truncate16, simdBarrett8h_eq_mla, invMont_k11, invMont_k12, invMont_k13, invMont_k14,
    invMont_k15, invMont_k16, invMont_k17, invMont_k18, invMont_k19, fold_s1_25 hs1,
    fold_s1_26 hs1, fold_s1_27 hs1, fold_s1_28 hs1, fold_s1_29 hs1, fold_s1_30 hs1, fold_s1_31 hs1,
    fold_s2_00 hs2, fold_s2_01 hs2, fold_s2_02 hs2, fold_s2_03 hs2, fold_s2_04 hs2, fold_s2_05 hs2,
    fold_s2_06 hs2, fold_s2_07 hs2, fold_s2_08 hs2, fold_s2_09 hs2, fold_s2_10 hs2, fold_s2_11 hs2,
    fold_s2_12 hs2, fold_s2_13 hs2, fold_s2_14 hs2, fold_s2_15 hs2, fold_s2_16 hs2, fold_s2_17 hs2,
    fold_s2_18 hs2
  ]
  refine apply_seg_hnext (MR2 := (midMem2 uBase rb0 s0 s1 s2) ∗ R)
    (by dsimp only [midMem2, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [DecUUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem generalize_dead_segC {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv2 dv4 dv5 dv7 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1, v2 := dv2, v3, v4 := dv4, v5 := dv5, v6, v7 := dv7, v8, v9, v10,
                                 v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21,
                                 v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v2 v4 v5 v7

set_option maxHeartbeats 400000 in
private theorem segC_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase : BitVec 64) (rb0 rb : MachineRegs) (s0 s1 s2 s3 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs2 : stage16Vec32 s1 = s2) (hs3 : stage32Vec32 s2 = s3)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : DecUUnrolledRegsPreserved rb0 rb)
    (hub0 : rb0.x30 = uBase)
    (hw25_0 : rb0.x25.truncate 16 = 0xfd0a#16)
    (hw26_0 : rb0.x26.truncate 16 = 0x7b0a#16)
    (hx1 : rb.x1 = 16#64) (hx9 : rb.x9 = 0x6c6e#64)
    (hx15 : rb.x15 = rb0.x13) (hv0 : rb.simd.v0 = rb0.simd.v0)
    (hv1 : rb.simd.v1 = dup8x16 1577#16) (hv2 : rb.simd.v2 = simdSshr8h (simdSqdmulh8h (simdSub8h (s1.v19) (s1.v17)) (dup8x16 182#16)) 1)
    (hv3 : rb.simd.v3 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (s1.v19) (s1.v17)) (dup8x16 49846#16)) (dup8x16 3329#16)) 1) (hv4 : rb.simd.v4 = s1.v24)
    (hv5 : rb.simd.v5 = simdSub8h (s1.v23) (s1.v21)) (hv6 : rb.simd.v6 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s1.v22) (s1.v20)) (dup8x16 20159#16)) (dup8x16 1024#16))
    (hv7 : rb.simd.v7 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s1.v23) (s1.v21)) (dup8x16 20159#16)) (dup8x16 1024#16)) (hv8 : rb.simd.v8 = s2.v07)
    (hv9 : rb.simd.v9 = dup8x16 61737#16) (hv10 : rb.simd.v10 = dup8x16 62207#16)
    (hv11 : rb.simd.v11 = s1.v27) (hv13 : rb.simd.v13 = s2.v17)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv18 : rb.simd.v18 = simdSqdmulh8h (simdMul8h (simdSub8h (s1.v22) (s1.v20)) (dup8x16 61737#16)) (dup8x16 3329#16)) (hv20 : rb.simd.v20 = s2.v12)
    (hv21 : rb.simd.v21 = s2.v04) (hv22 : rb.simd.v22 = simdAdd8h (s1.v22) (s1.v20))
    (hv23 : rb.simd.v23 = s1.v31) (hv24 : rb.simd.v24 = s1.v26)
    (hv25 : rb.simd.v25 = s2.v13) (hv26 : rb.simd.v26 = s2.v05)
    (hv28 : rb.simd.v28 = simdAdd8h (s1.v23) (s1.v21)) (hv30 : rb.simd.v30 = simdSub8h (s1.v22) (s1.v20))
    (hv31 : rb.simd.v31 = s2.v09)
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 → rb'.x9 = 0x34d5#64 →
      rb'.x15 = rb0.x13 → rb'.simd.v0 = rb0.simd.v0 →
      rb'.simd.v1 = simdSqdmulh8h (simdMul8h (simdSub8h (s2.v21) (s2.v17)) (dup8x16 53134#16)) (dup8x16 3329#16) → rb'.simd.v3 = simdSub8h (s2.v14) (s2.v10) →
      rb'.simd.v6 = dup8x16 1024#16 → rb'.simd.v8 = dup8x16 53134#16 →
      rb'.simd.v9 = dup8x16 1422#16 → rb'.simd.v10 = dup8x16 62207#16 →
      rb'.simd.v11 = s2.v29 → rb'.simd.v12 = s3.v17 →
      rb'.simd.v13 = simdSub8h (s2.v15) (s2.v11) → rb'.simd.v14 = s3.v16 →
      rb'.simd.v15 = s3.v08 → rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v18 = s3.v10 →
      rb'.simd.v19 = dup8x16 287#16 → rb'.simd.v20 = simdSqdmulh8h (simdSub8h (s2.v20) (s2.v16)) (dup8x16 1422#16) →
      rb'.simd.v21 = simdSqdmulh8h (simdSub8h (s2.v21) (s2.v17)) (dup8x16 1422#16) → rb'.simd.v22 = simdSub8h (s2.v22) (s2.v18) →
      rb'.simd.v23 = dup8x16 28191#16 → rb'.simd.v24 = s3.v11 →
      rb'.simd.v25 = simdSub8h (s2.v23) (s2.v19) → rb'.simd.v26 = simdSqdmulh8h (simdAdd8h (s2.v22) (s2.v18)) (dup8x16 20159#16) →
      rb'.simd.v27 = simdAdd8h (s2.v22) (s2.v18) → rb'.simd.v28 = simdAdd8h (s2.v23) (s2.v19) →
      rb'.simd.v29 = s3.v09 → rb'.simd.v30 = s2.v28 →
      rb'.simd.v31 = simdMul8h (simdSub8h (s2.v20) (s2.v16)) (dup8x16 53134#16) →
      Reaches onExit (plCode.atomAddr segCAtom.id + 0x3c0#64)
        (CodeAtomLoaded segCAtom plCode ∗ regsOwn rb' ∗ (midMemMid uBase rb0 s1 s2 s3) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segCAtom.id)
      (CodeAtomLoaded segCAtom plCode ∗ regsOwn rb ∗ (midMem2 uBase rb0 s0 s1 s2) ∗ R) post := by
  dsimp only [midMem2]
  simp only [DecUUnrolledRegsPreserved] at hpres
  rcases hpres with ⟨hpx0, hpx2, hpx3, hpx4, hpx5, hpx6, hpx7, hpx8, hpx10, hpx11, hpx12, hpx13, hpx14, hpx16, hpx17, hpx18, hpx19, hpx20, hpx21, hpx22, hpx23, hpx24, hpx25, hpx26, hpx27, hpx28, hpx29, hpx30, hpsp⟩
  rw [hub0] at hpx30
  have hw25 : rb.x25.truncate 16 = 0xfd0a#16 := by rw [hpx25]; exact hw25_0
  have hw26 : rb.x26.truncate 16 = 0x7b0a#16 := by rw [hpx26]; exact hw26_0
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at _hsp0 hw25 hw26 hpsp hpx0 hpx2 hpx3 hpx4 hpx5 hpx6 hpx7 hpx8 hpx10 hpx11 hpx12 hpx13 hpx14 hpx16 hpx17 hpx18 hpx19 hpx20 hpx21 hpx22 hpx23 hpx24 hpx27 hpx28 hpx29 hpx30 hx1 hx9 hx15 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv10 hv11 hv13 hv16 hv17 hv18 hv20 hv21 hv22 hv23 hv24 hv25 hv26 hv28 hv30 hv31 ⊢
  subst rsp; subst rx0; subst rx2; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx8; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx16; subst rx17; subst rx18; subst rx19; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx27; subst rx28; subst rx29; subst rx30; subst rx1; subst rx9; subst rx15; subst rv0; subst rv1; subst rv2; subst rv3; subst rv4; subst rv5; subst rv6; subst rv7; subst rv8; subst rv9; subst rv10; subst rv11; subst rv13; subst rv16; subst rv17; subst rv18; subst rv20; subst rv21; subst rv22; subst rv23; subst rv24; subst rv25; subst rv26; subst rv28; subst rv30; subst rv31
  rw [(BitVec.add_zero (plCode.atomAddr segCAtom.id)).symm]
  sym_inv_seg segCAtom segCAtom_len segCAtom_norel segCAtom_align to 0x3c0
  refine generalize_dead_segC fun _ _ _ _ _ _ => ?_
  simp_inv_lets [
    bv_movw_truncate16, bv_ofNat64_truncate16, simdBarrett8h_eq_mla, invMont_k06, invMont_k07, invMont_k08,
    invMont_k09, invMont_k10, invMont_k11, fold_s2_19 hs2, fold_s2_20 hs2, fold_s2_21 hs2,
    fold_s2_22 hs2, fold_s2_23 hs2, fold_s2_24 hs2, fold_s2_25 hs2, fold_s2_26 hs2, fold_s2_27 hs2,
    fold_s2_28 hs2, fold_s2_29 hs2, fold_s2_30 hs2, fold_s2_31 hs2, fold_s3_00 hs3, fold_s3_01 hs3,
    fold_s3_02 hs3, fold_s3_03 hs3, fold_s3_04 hs3, fold_s3_05 hs3, fold_s3_06 hs3, fold_s3_07 hs3,
    fold_s3_08 hs3, fold_s3_09 hs3, fold_s3_10 hs3, fold_s3_11 hs3, fold_s3_12 hs3, fold_s3_13 hs3,
    fold_s3_16 hs3, fold_s3_17 hs3
  ]
  refine apply_seg_hnext (MR2 := (midMemMid uBase rb0 s1 s2 s3) ∗ R)
    (by dsimp only [midMemMid, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [DecUUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- First half (`+0xa604..+0xb05c`) of `decUUnrolled`. -/
theorem decUUnrolledHalf1_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase : BitVec 64) (rb : MachineRegs) (s0 s1 s2 s3 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs1 : stage8Vec32 s0 = s1) (hs2 : stage16Vec32 s1 = s2) (hs3 : stage32Vec32 s2 = s3)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx30 : rb.x30 = uBase)
    (hw25 : rb.x25.truncate 16 = 0xfd0a#16)
    (hw26 : rb.x26.truncate 16 = 0x7b0a#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hnext : ∀ rb3, DecUUnrolledRegsPreserved rb rb3 →
      rb3.x1 = 16#64 →
      rb3.x9 = 0x34d5#64 →
      rb3.x15 = rb.x13 →
      rb3.simd.v0 = rb.simd.v0 →
      rb3.simd.v1 = simdSqdmulh8h (simdMul8h (simdSub8h (s2.v21) (s2.v17)) (dup8x16 53134#16)) (dup8x16 3329#16) →
      rb3.simd.v3 = simdSub8h (s2.v14) (s2.v10) →
      rb3.simd.v6 = dup8x16 1024#16 →
      rb3.simd.v8 = dup8x16 53134#16 →
      rb3.simd.v9 = dup8x16 1422#16 →
      rb3.simd.v10 = dup8x16 62207#16 →
      rb3.simd.v11 = s2.v29 →
      rb3.simd.v12 = s3.v17 →
      rb3.simd.v13 = simdSub8h (s2.v15) (s2.v11) →
      rb3.simd.v14 = s3.v16 →
      rb3.simd.v15 = s3.v08 →
      rb3.simd.v16 = dup8x16 3329#16 →
      rb3.simd.v17 = dup8x16 20159#16 →
      rb3.simd.v18 = s3.v10 →
      rb3.simd.v19 = dup8x16 287#16 →
      rb3.simd.v20 = simdSqdmulh8h (simdSub8h (s2.v20) (s2.v16)) (dup8x16 1422#16) →
      rb3.simd.v21 = simdSqdmulh8h (simdSub8h (s2.v21) (s2.v17)) (dup8x16 1422#16) →
      rb3.simd.v22 = simdSub8h (s2.v22) (s2.v18) →
      rb3.simd.v23 = dup8x16 28191#16 →
      rb3.simd.v24 = s3.v11 →
      rb3.simd.v25 = simdSub8h (s2.v23) (s2.v19) →
      rb3.simd.v26 = simdSqdmulh8h (simdAdd8h (s2.v22) (s2.v18)) (dup8x16 20159#16) →
      rb3.simd.v27 = simdAdd8h (s2.v22) (s2.v18) →
      rb3.simd.v28 = simdAdd8h (s2.v23) (s2.v19) →
      rb3.simd.v29 = s3.v09 →
      rb3.simd.v30 = s2.v28 →
      rb3.simd.v31 = simdMul8h (simdSub8h (s2.v20) (s2.v16)) (dup8x16 53134#16) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xb05c#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb3 ∗ (midMemMid uBase rb s1 s2 s3) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa604#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        vec32Slots uBase .full s0 ∗
        uninitSlots rb.sp 0x870 16 25 ∗ R) post := by
  have hpre_eq : (vec32Slots uBase .full s0 ∗ uninitSlots rb.sp 0x870 16 25 ∗ R) =
      (midMem0 uBase rb s0 ∗ R) := by
    dsimp only [vec32Slots, uninitSlots, midMem0]
    simp only [Carbon.sepConj_emp]
    sep_perm
  rw [hpre_eq]
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segAAtom.bytes)
    (idx := 4110) (start := 0xa604) (len := 0x2fc) (endOff := 0xa900)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl0 hback0 => ?_)
  have hsub0 : subAtom 4110 segAAtom.bytes = segAAtom := rfl
  rw [hsub0] at hback0 ⊢
  rw [sepConj_assoc (regsOwn rb), sepConj_assoc (midMem0 uBase rb s0)]
  refine segA_spec onExit pl0 uBase rb rb s0 s1 _ post hs1 hsp (DecUUnrolledRegsPreserved_refl rb) hx30 hw25 hw26 rfl hv11 hv16 hv17
    (fun rb1 hpres1 hx1_1 hx1_9 hx1_15 hv1_0 hv1_1 hv1_2 hv1_3 hv1_4 hv1_5 hv1_8 hv1_11 hv1_16 hv1_17 hv1_18 hv1_19 hv1_20 hv1_21 hv1_22 hv1_23 hv1_24 hv1_25 hv1_27 hv1_31 => ?_)
  rw [← sepConj_assoc (midMem1 uBase rb s0 s1), ← sepConj_assoc (regsOwn rb1)]
  refine hback0 _ ?_
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segBAtom.bytes)
    (idx := 4111) (start := 0xa900) (len := 0x39c) (endOff := 0xac9c)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl1 hback1 => ?_)
  have hsub1 : subAtom 4111 segBAtom.bytes = segBAtom := rfl
  rw [hsub1] at hback1 ⊢
  rw [sepConj_assoc (regsOwn rb1), sepConj_assoc (midMem1 uBase rb s0 s1)]
  refine segB_spec onExit pl1 uBase rb rb1 s0 s1 s2 _ post hs1 hs2 hsp hpres1 hx30 hw25 hw26 hx1_1 hx1_9 hx1_15 hv1_0 hv1_1 hv1_2 hv1_3 hv1_4 hv1_5 hv1_8 hv1_11 hv1_16 hv1_17 hv1_18 hv1_19 hv1_20 hv1_21 hv1_22 hv1_23 hv1_24 hv1_25 hv1_27 hv1_31
    (fun rb2 hpres12 hx2_1 hx2_9 hx2_15 hv2_0 hv2_1 hv2_2 hv2_3 hv2_4 hv2_5 hv2_6 hv2_7 hv2_8 hv2_9 hv2_10 hv2_11 hv2_13 hv2_16 hv2_17 hv2_18 hv2_20 hv2_21 hv2_22 hv2_23 hv2_24 hv2_25 hv2_26 hv2_28 hv2_30 hv2_31 => ?_)
  have hpres2 := DecUUnrolledRegsPreserved_trans hpres1 hpres12
  rw [← sepConj_assoc (midMem2 uBase rb s0 s1 s2), ← sepConj_assoc (regsOwn rb2)]
  refine hback1 _ ?_
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segCAtom.bytes)
    (idx := 4112) (start := 0xac9c) (len := 0x3c0) (endOff := 0xb05c)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl2 hback2 => ?_)
  have hsub2 : subAtom 4112 segCAtom.bytes = segCAtom := rfl
  rw [hsub2] at hback2 ⊢
  rw [sepConj_assoc (regsOwn rb2), sepConj_assoc (midMem2 uBase rb s0 s1 s2)]
  refine segC_spec onExit pl2 uBase rb rb2 s0 s1 s2 s3 _ post hs2 hs3 hsp hpres2 hx30 hw25 hw26 hx2_1 hx2_9 hx2_15 hv2_0 hv2_1 hv2_2 hv2_3 hv2_4 hv2_5 hv2_6 hv2_7 hv2_8 hv2_9 hv2_10 hv2_11 hv2_13 hv2_16 hv2_17 hv2_18 hv2_20 hv2_21 hv2_22 hv2_23 hv2_24 hv2_25 hv2_26 hv2_28 hv2_30 hv2_31
    (fun rb3 hpres23 hx3_1 hx3_9 hx3_15 hv3_0 hv3_1 hv3_3 hv3_6 hv3_8 hv3_9 hv3_10 hv3_11 hv3_12 hv3_13 hv3_14 hv3_15 hv3_16 hv3_17 hv3_18 hv3_19 hv3_20 hv3_21 hv3_22 hv3_23 hv3_24 hv3_25 hv3_26 hv3_27 hv3_28 hv3_29 hv3_30 hv3_31 => ?_)
  have hpres3 := DecUUnrolledRegsPreserved_trans hpres2 hpres23
  rw [← sepConj_assoc (midMemMid uBase rb s1 s2 s3), ← sepConj_assoc (regsOwn rb3)]
  refine hback2 _ ?_
  exact hnext rb3 hpres3 hx3_1 hx3_9 hx3_15 hv3_0 hv3_1 hv3_3 hv3_6 hv3_8 hv3_9 hv3_10 hv3_11 hv3_12 hv3_13 hv3_14 hv3_15 hv3_16 hv3_17 hv3_18 hv3_19 hv3_20 hv3_21 hv3_22 hv3_23 hv3_24 hv3_25 hv3_26 hv3_27 hv3_28 hv3_29 hv3_30 hv3_31

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1a
