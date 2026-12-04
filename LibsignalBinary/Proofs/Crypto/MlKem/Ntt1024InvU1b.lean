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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1a -- proof-setup: allow-public-import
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
# Kyber-1024 `decapsulate` `u'` Unrolled `InvNTT` (`len = 8..128 + Barrett`) — Part 2 (`Ntt1024InvU1b`)

Proves the 369-instruction relocation-free unrolled `invert_ntt_montgomery` slice
(`kyberDecapsNeonAtom +0xb05c..+0xb620`, `subAtom 4113..4114`) via
2-segment stage-folded symbolic execution for Round-3 Kyber-1024
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1b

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
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1a (
  DecUUnrolledRegsPreserved DecUUnrolledRegsPreserved_trans midMemMid decUUnrolledHalf1_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  Vec32 vec32Slots
  stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
  invMont_k02 invMont_k03 invMont_k04 invMont_k05 invMont_k06
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold (
  fold_s3_14 fold_s3_15 fold_s3_18 fold_s3_19 fold_s3_20 fold_s3_21 fold_s3_22 fold_s3_23
  fold_s3_24 fold_s3_25 fold_s3_26 fold_s3_27 fold_s3_28 fold_s3_29 fold_s3_30 fold_s3_31
  fold_s4_00 fold_s4_01 fold_s4_02 fold_s4_03 fold_s4_04 fold_s4_05 fold_s4_06 fold_s4_07
  fold_s4_08 fold_s4_09 fold_s4_10 fold_s4_11 fold_s4_12 fold_s4_13 fold_s4_14 fold_s4_15
  fold_s4_16 fold_s4_17 fold_s4_18 fold_s4_19 fold_s4_20 fold_s4_21 fold_s4_22 fold_s4_23
  fold_s4_24 fold_s4_25 fold_s4_26 fold_s4_27 fold_s4_28 fold_s4_29 fold_s4_30 fold_s4_31
  fold_s5_00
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

private def segDAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4113 (lit_slice_bytes% kyberDecapsNeonAtom 0xb05c 0x2dc)
private theorem segDAtom_len : segDAtom.bytes.length = 0x2dc := by decide +kernel
private theorem segDAtom_norel : segDAtom.relocs = [] := rfl
private theorem segDAtom_align : Nat.max segDAtom.align 4 % 4 = 0 := rfl

private def segEAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4114 (lit_slice_bytes% kyberDecapsNeonAtom 0xb338 0x2e8)
private theorem segEAtom_len : segEAtom.bytes.length = 0x2e8 := by decide +kernel
private theorem segEAtom_norel : segEAtom.relocs = [] := rfl
private theorem segEAtom_align : Nat.max segEAtom.align 4 % 4 = 0 := rfl

private def midMem4 (uBase : BitVec 64) (rb0 : MachineRegs) (s1 s2 s3 s4 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s4.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s4.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s4.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s4.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s1.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s1.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s1.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s1.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s4.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s4.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s1.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s1.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s1.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s1.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s1.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s1.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s3.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s3.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s3.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s3.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s3.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s3.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s3.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s3.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s3.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s3.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s3.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s3.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s3.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s3.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s3.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s3.v31) ∗ ptsToU128 (rb0.sp + 0x870#64) .full (s2.v23) ∗
  ptsToU128 (rb0.sp + 0x880#64) .full (s2.v15) ∗ ptsToU128 (rb0.sp + 0x890#64) .full (s2.v16) ∗ ptsToU128 (rb0.sp + 0x8a0#64) .full (s2.v31) ∗
  ptsToU128 (rb0.sp + 0x8b0#64) .full (s2.v22) ∗ ptsToU128 (rb0.sp + 0x8c0#64) .full (s2.v24) ∗ ptsToU128 (rb0.sp + 0x8d0#64) .full (s2.v25) ∗
  ptsToU128 (rb0.sp + 0x8e0#64) .full (s2.v19) ∗ ptsToU128 (rb0.sp + 0x8f0#64) .full (s2.v30) ∗ ptsToU128 (rb0.sp + 0x900#64) .full (s3.v13) ∗
  ptsToU128 (rb0.sp + 0x910#64) .full (s3.v12) ∗ ptsToU128 (rb0.sp + 0x920#64) .full (s2.v14) ∗ ptsToU128 (rb0.sp + 0x930#64) .full (s2.v10) ∗
  ptsToU128 (rb0.sp + 0x940#64) .full (s2.v11) ∗ ptsToU128 (rb0.sp + 0x950#64) .full (s3.v00) ∗ ptsToU128 (rb0.sp + 0x960#64) .full (s2.v27) ∗
  ptsToU128 (rb0.sp + 0x970#64) .full (s3.v03) ∗ ptsToU128 (rb0.sp + 0x980#64) .full (s3.v02) ∗ ptsToU128 (rb0.sp + 0x990#64) .full (s2.v18) ∗
  ptsToU128 (rb0.sp + 0x9a0#64) .full (s3.v01) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s2.v26) ∗ ptsToU128 (rb0.sp + 0x9c0#64) .full (s3.v05) ∗
  ptsToU128 (rb0.sp + 0x9d0#64) .full (s3.v06) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (s3.v07) ∗ ptsToU128 (rb0.sp + 0x9f0#64) .full (s3.v04)

@[expose] def midMemMid2 (uBase : BitVec 64) (rb0 : MachineRegs) (s2 s3 s4 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s4.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s4.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s4.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s4.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s4.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s4.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s4.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s4.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s4.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s4.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s4.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s4.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s4.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s4.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s4.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s4.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s4.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s4.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s4.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s4.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s4.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s4.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s4.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s4.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s4.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s4.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s4.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s4.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s4.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s4.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s4.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s4.v31) ∗ ptsToU128 (rb0.sp + 0x870#64) .full (s2.v23) ∗
  ptsToU128 (rb0.sp + 0x880#64) .full (s2.v15) ∗ ptsToU128 (rb0.sp + 0x890#64) .full (s2.v16) ∗ ptsToU128 (rb0.sp + 0x8a0#64) .full (s2.v31) ∗
  ptsToU128 (rb0.sp + 0x8b0#64) .full (s2.v22) ∗ ptsToU128 (rb0.sp + 0x8c0#64) .full (s2.v24) ∗ ptsToU128 (rb0.sp + 0x8d0#64) .full (s2.v25) ∗
  ptsToU128 (rb0.sp + 0x8e0#64) .full (s2.v19) ∗ ptsToU128 (rb0.sp + 0x8f0#64) .full (s2.v30) ∗ ptsToU128 (rb0.sp + 0x900#64) .full (s3.v13) ∗
  ptsToU128 (rb0.sp + 0x910#64) .full (s3.v12) ∗ ptsToU128 (rb0.sp + 0x920#64) .full (s2.v14) ∗ ptsToU128 (rb0.sp + 0x930#64) .full (s2.v10) ∗
  ptsToU128 (rb0.sp + 0x940#64) .full (s2.v11) ∗ ptsToU128 (rb0.sp + 0x950#64) .full (s3.v00) ∗ ptsToU128 (rb0.sp + 0x960#64) .full (s2.v27) ∗
  ptsToU128 (rb0.sp + 0x970#64) .full (s3.v03) ∗ ptsToU128 (rb0.sp + 0x980#64) .full (s3.v02) ∗ ptsToU128 (rb0.sp + 0x990#64) .full (s2.v18) ∗
  ptsToU128 (rb0.sp + 0x9a0#64) .full (s3.v01) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s2.v26) ∗ ptsToU128 (rb0.sp + 0x9c0#64) .full (s3.v05) ∗
  ptsToU128 (rb0.sp + 0x9d0#64) .full (s3.v06) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (s3.v07) ∗ ptsToU128 (rb0.sp + 0x9f0#64) .full (s3.v04)

private theorem generalize_dead_segD {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv8 dv9 dv12 dv13 dv14 dv15 dv20 dv21 dv22 dv25 dv31 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8 := dv8, v9 := dv9, v10,
                                 v11, v12 := dv12, v13 := dv13, v14 := dv14, v15 := dv15, v16, v17, v18, v19, v20 := dv20, v21 := dv21,
                                 v22 := dv22, v23, v24, v25 := dv25, v26, v27, v28, v29, v30, v31 := dv31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v8 v9 v12 v13 v14 v15 v20 v21 v22 v25 v31

set_option maxHeartbeats 400000 in
private theorem segD_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase : BitVec 64) (rb0 rb : MachineRegs) (s1 s2 s3 s4 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs3 : stage32Vec32 s2 = s3) (hs4 : stage64Vec32 s3 = s4)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : DecUUnrolledRegsPreserved rb0 rb)
    (hub0 : rb0.x30 = uBase)
    (hw25_0 : rb0.x25.truncate 16 = 0xfd0a#16)
    (hw26_0 : rb0.x26.truncate 16 = 0x7b0a#16)
    (hx1 : rb.x1 = 16#64) (hx9 : rb.x9 = 0x34d5#64)
    (hx15 : rb.x15 = rb0.x13) (hv0 : rb.simd.v0 = rb0.simd.v0)
    (hv1 : rb.simd.v1 = simdSqdmulh8h (simdMul8h (simdSub8h (s2.v21) (s2.v17)) (dup8x16 53134#16)) (dup8x16 3329#16)) (hv3 : rb.simd.v3 = simdSub8h (s2.v14) (s2.v10))
    (hv6 : rb.simd.v6 = dup8x16 1024#16) (hv8 : rb.simd.v8 = dup8x16 53134#16)
    (hv9 : rb.simd.v9 = dup8x16 1422#16) (hv10 : rb.simd.v10 = dup8x16 62207#16)
    (hv11 : rb.simd.v11 = s2.v29) (hv12 : rb.simd.v12 = s3.v17)
    (hv13 : rb.simd.v13 = simdSub8h (s2.v15) (s2.v11)) (hv14 : rb.simd.v14 = s3.v16)
    (hv15 : rb.simd.v15 = s3.v08) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16) (hv18 : rb.simd.v18 = s3.v10)
    (hv19 : rb.simd.v19 = dup8x16 287#16) (hv20 : rb.simd.v20 = simdSqdmulh8h (simdSub8h (s2.v20) (s2.v16)) (dup8x16 1422#16))
    (hv21 : rb.simd.v21 = simdSqdmulh8h (simdSub8h (s2.v21) (s2.v17)) (dup8x16 1422#16)) (hv22 : rb.simd.v22 = simdSub8h (s2.v22) (s2.v18))
    (hv23 : rb.simd.v23 = dup8x16 28191#16) (hv24 : rb.simd.v24 = s3.v11)
    (hv25 : rb.simd.v25 = simdSub8h (s2.v23) (s2.v19)) (hv26 : rb.simd.v26 = simdSqdmulh8h (simdAdd8h (s2.v22) (s2.v18)) (dup8x16 20159#16))
    (hv27 : rb.simd.v27 = simdAdd8h (s2.v22) (s2.v18)) (hv28 : rb.simd.v28 = simdAdd8h (s2.v23) (s2.v19))
    (hv29 : rb.simd.v29 = s3.v09) (hv30 : rb.simd.v30 = s2.v28)
    (hv31 : rb.simd.v31 = simdMul8h (simdSub8h (s2.v20) (s2.v16)) (dup8x16 53134#16))
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 → rb'.x9 = 0x3999#64 →
      rb'.x15 = rb0.x13 → rb'.simd.v0 = rb0.simd.v0 →
      rb'.simd.v1 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s3.v12) (s3.v04)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 → rb'.simd.v2 = s4.v10 →
      rb'.simd.v3 = simdAdd8h (s3.v12) (s3.v04) → rb'.simd.v4 = simdAdd8h (s3.v13) (s3.v05) →
      rb'.simd.v5 = dup8x16 64019#16 → rb'.simd.v6 = dup8x16 787#16 →
      rb'.simd.v7 = simdAdd8h (s3.v14) (s3.v06) → rb'.simd.v10 = dup8x16 62207#16 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v18 = s4.v11 →
      rb'.simd.v19 = simdSub8h (s3.v13) (s3.v05) → rb'.simd.v23 = simdSqdmulh8h (simdMul8h (simdSub8h (s3.v12) (s3.v04)) (dup8x16 787#16)) (dup8x16 3329#16) →
      rb'.simd.v24 = simdSqdmulh8h (simdSub8h (s3.v12) (s3.v04)) (dup8x16 64019#16) → rb'.simd.v26 = simdSqdmulh8h (simdAdd8h (s3.v13) (s3.v05)) (dup8x16 20159#16) →
      rb'.simd.v27 = s3.v07 → rb'.simd.v28 = s3.v15 →
      rb'.simd.v29 = s3.v06 → rb'.simd.v30 = s3.v14 →
      Reaches onExit (plCode.atomAddr segDAtom.id + 0x2dc#64)
        (CodeAtomLoaded segDAtom plCode ∗ regsOwn rb' ∗ (midMem4 uBase rb0 s1 s2 s3 s4) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segDAtom.id)
      (CodeAtomLoaded segDAtom plCode ∗ regsOwn rb ∗ (midMemMid uBase rb0 s1 s2 s3) ∗ R) post := by
  dsimp only [midMemMid]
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
  dsimp only at _hsp0 hw25 hw26 hpsp hpx0 hpx2 hpx3 hpx4 hpx5 hpx6 hpx7 hpx8 hpx10 hpx11 hpx12 hpx13 hpx14 hpx16 hpx17 hpx18 hpx19 hpx20 hpx21 hpx22 hpx23 hpx24 hpx27 hpx28 hpx29 hpx30 hx1 hx9 hx15 hv0 hv1 hv3 hv6 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23 hv24 hv25 hv26 hv27 hv28 hv29 hv30 hv31 ⊢
  subst rsp; subst rx0; subst rx2; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx8; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx16; subst rx17; subst rx18; subst rx19; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx27; subst rx28; subst rx29; subst rx30; subst rx1; subst rx9; subst rx15; subst rv0; subst rv1; subst rv3; subst rv6; subst rv8; subst rv9; subst rv10; subst rv11; subst rv12; subst rv13; subst rv14; subst rv15; subst rv16; subst rv17; subst rv18; subst rv19; subst rv20; subst rv21; subst rv22; subst rv23; subst rv24; subst rv25; subst rv26; subst rv27; subst rv28; subst rv29; subst rv30; subst rv31
  rw [(BitVec.add_zero (plCode.atomAddr segDAtom.id)).symm]
  sym_inv_seg segDAtom segDAtom_len segDAtom_norel segDAtom_align to 0x2dc
  refine generalize_dead_segD fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    bv_movw_truncate16, bv_ofNat64_truncate16, simdBarrett8h_eq_mla, invMont_k03, invMont_k04, invMont_k05,
    invMont_k06, fold_s3_14 hs3, fold_s3_15 hs3, fold_s3_18 hs3, fold_s3_19 hs3, fold_s3_20 hs3,
    fold_s3_21 hs3, fold_s3_22 hs3, fold_s3_23 hs3, fold_s3_24 hs3, fold_s3_25 hs3, fold_s3_26 hs3,
    fold_s3_27 hs3, fold_s3_28 hs3, fold_s3_29 hs3, fold_s3_30 hs3, fold_s3_31 hs3, fold_s4_00 hs4,
    fold_s4_01 hs4, fold_s4_02 hs4, fold_s4_03 hs4, fold_s4_08 hs4, fold_s4_09 hs4, fold_s4_10 hs4,
    fold_s4_11 hs4
  ]
  refine apply_seg_hnext (MR2 := (midMem4 uBase rb0 s1 s2 s3 s4) ∗ R)
    (by dsimp only [midMem4, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [DecUUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem generalize_dead_segE {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv8 dv9 dv12 dv13 dv14 dv15 dv20 dv27 dv28 dv29 dv30 dv31 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8 := dv8, v9 := dv9, v10,
                                 v11, v12 := dv12, v13 := dv13, v14 := dv14, v15 := dv15, v16, v17, v18, v19, v20 := dv20, v21,
                                 v22, v23, v24, v25, v26, v27 := dv27, v28 := dv28, v29 := dv29, v30 := dv30, v31 := dv31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v8 v9 v12 v13 v14 v15 v20 v27 v28 v29 v30 v31

set_option maxHeartbeats 400000 in
private theorem segE_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase : BitVec 64) (rb0 rb : MachineRegs) (s1 s2 s3 s4 s5 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs4 : stage64Vec32 s3 = s4) (hs5 : stage128Vec32 s4 = s5)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : DecUUnrolledRegsPreserved rb0 rb)
    (hub0 : rb0.x30 = uBase)
    (hw25_0 : rb0.x25.truncate 16 = 0xfd0a#16)
    (hw26_0 : rb0.x26.truncate 16 = 0x7b0a#16)
    (hx1 : rb.x1 = 16#64) (hx9 : rb.x9 = 0x3999#64)
    (hx15 : rb.x15 = rb0.x13) (hv0 : rb.simd.v0 = rb0.simd.v0)
    (hv1 : rb.simd.v1 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s3.v12) (s3.v04)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (hv2 : rb.simd.v2 = s4.v10)
    (hv3 : rb.simd.v3 = simdAdd8h (s3.v12) (s3.v04)) (hv4 : rb.simd.v4 = simdAdd8h (s3.v13) (s3.v05))
    (hv5 : rb.simd.v5 = dup8x16 64019#16) (hv6 : rb.simd.v6 = dup8x16 787#16)
    (hv7 : rb.simd.v7 = simdAdd8h (s3.v14) (s3.v06)) (hv10 : rb.simd.v10 = dup8x16 62207#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16) (hv18 : rb.simd.v18 = s4.v11)
    (hv19 : rb.simd.v19 = simdSub8h (s3.v13) (s3.v05)) (hv23 : rb.simd.v23 = simdSqdmulh8h (simdMul8h (simdSub8h (s3.v12) (s3.v04)) (dup8x16 787#16)) (dup8x16 3329#16))
    (hv24 : rb.simd.v24 = simdSqdmulh8h (simdSub8h (s3.v12) (s3.v04)) (dup8x16 64019#16)) (hv26 : rb.simd.v26 = simdSqdmulh8h (simdAdd8h (s3.v13) (s3.v05)) (dup8x16 20159#16))
    (hv27 : rb.simd.v27 = s3.v07) (hv28 : rb.simd.v28 = s3.v15)
    (hv29 : rb.simd.v29 = s3.v06) (hv30 : rb.simd.v30 = s3.v14)
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 → rb'.x9 = rb0.x11 →
      rb'.x15 = rb0.x13 → rb'.simd.v0 = rb0.simd.v0 →
      rb'.simd.v1 = simdAdd8h (s4.v18) (s4.v02) → rb'.simd.v2 = simdSub8h (s4.v18) (s4.v02) →
      rb'.simd.v3 = simdAdd8h (s4.v19) (s4.v03) → rb'.simd.v4 = s5.v00 →
      rb'.simd.v5 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v17) (s4.v01)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 → rb'.simd.v6 = simdAdd8h (s4.v17) (s4.v01) →
      rb'.simd.v7 = simdSub8h (s4.v19) (s4.v03) → rb'.simd.v10 = dup8x16 62207#16 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v18 = dup8x16 64778#16 →
      rb'.simd.v19 = dup8x16 31498#16 → rb'.simd.v21 = simdSqdmulh8h (simdSub8h (s4.v16) (s4.v00)) (dup8x16 64778#16) →
      rb'.simd.v22 = simdSqdmulh8h (simdMul8h (simdSub8h (s4.v16) (s4.v00)) (dup8x16 31498#16)) (dup8x16 3329#16) → rb'.simd.v23 = simdSqdmulh8h (simdSub8h (s4.v17) (s4.v01)) (dup8x16 64778#16) →
      rb'.simd.v24 = simdSqdmulh8h (simdMul8h (simdSub8h (s4.v17) (s4.v01)) (dup8x16 31498#16)) (dup8x16 3329#16) → rb'.simd.v25 = simdSqdmulh8h (simdAdd8h (s4.v18) (s4.v02)) (dup8x16 20159#16) →
      rb'.simd.v26 = simdSqdmulh8h (simdAdd8h (s4.v19) (s4.v03)) (dup8x16 20159#16) →
      Reaches onExit (plCode.atomAddr segEAtom.id + 0x2e8#64)
        (CodeAtomLoaded segEAtom plCode ∗ regsOwn rb' ∗ (midMemMid2 uBase rb0 s2 s3 s4) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segEAtom.id)
      (CodeAtomLoaded segEAtom plCode ∗ regsOwn rb ∗ (midMem4 uBase rb0 s1 s2 s3 s4) ∗ R) post := by
  dsimp only [midMem4]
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
  dsimp only at _hsp0 hw25 hw26 hpsp hpx0 hpx2 hpx3 hpx4 hpx5 hpx6 hpx7 hpx8 hpx10 hpx11 hpx12 hpx13 hpx14 hpx16 hpx17 hpx18 hpx19 hpx20 hpx21 hpx22 hpx23 hpx24 hpx27 hpx28 hpx29 hpx30 hx1 hx9 hx15 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv10 hv11 hv16 hv17 hv18 hv19 hv23 hv24 hv26 hv27 hv28 hv29 hv30 ⊢
  subst rsp; subst rx0; subst rx2; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx8; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx16; subst rx17; subst rx18; subst rx19; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx27; subst rx28; subst rx29; subst rx30; subst rx1; subst rx9; subst rx15; subst rv0; subst rv1; subst rv2; subst rv3; subst rv4; subst rv5; subst rv6; subst rv7; subst rv10; subst rv11; subst rv16; subst rv17; subst rv18; subst rv19; subst rv23; subst rv24; subst rv26; subst rv27; subst rv28; subst rv29; subst rv30
  rw [(BitVec.add_zero (plCode.atomAddr segEAtom.id)).symm]
  sym_inv_seg segEAtom segEAtom_len segEAtom_norel segEAtom_align to 0x2e8
  refine generalize_dead_segE fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    bv_movw_truncate16, bv_ofNat64_truncate16, hw25, hw26, simdBarrett8h_eq_mla, invMont_k02,
    invMont_k03, fold_s4_04 hs4, fold_s4_05 hs4, fold_s4_06 hs4, fold_s4_07 hs4, fold_s4_12 hs4,
    fold_s4_13 hs4, fold_s4_14 hs4, fold_s4_15 hs4, fold_s4_16 hs4, fold_s4_17 hs4, fold_s4_18 hs4,
    fold_s4_19 hs4, fold_s4_20 hs4, fold_s4_21 hs4, fold_s4_22 hs4, fold_s4_23 hs4, fold_s4_24 hs4,
    fold_s4_25 hs4, fold_s4_26 hs4, fold_s4_27 hs4, fold_s4_28 hs4, fold_s4_29 hs4, fold_s4_30 hs4,
    fold_s4_31 hs4, fold_s5_00 hs5
  ]
  refine apply_seg_hnext (MR2 := (midMemMid2 uBase rb0 s2 s3 s4) ∗ R)
    (by dsimp only [midMemMid2, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [DecUUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Prefix `+0xa604..+0xb620` of `decUUnrolled` (segments A..E). -/
theorem decUUnrolledMid2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase : BitVec 64) (rb : MachineRegs) (s0 s1 s2 s3 s4 s5 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs1 : stage8Vec32 s0 = s1) (hs2 : stage16Vec32 s1 = s2) (hs3 : stage32Vec32 s2 = s3) (hs4 : stage64Vec32 s3 = s4) (hs5 : stage128Vec32 s4 = s5)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx30 : rb.x30 = uBase)
    (hw25 : rb.x25.truncate 16 = 0xfd0a#16)
    (hw26 : rb.x26.truncate 16 = 0x7b0a#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hnext : ∀ rb5, DecUUnrolledRegsPreserved rb rb5 →
      rb5.x1 = 16#64 →
      rb5.x9 = rb.x11 →
      rb5.x15 = rb.x13 →
      rb5.simd.v0 = rb.simd.v0 →
      rb5.simd.v1 = simdAdd8h (s4.v18) (s4.v02) →
      rb5.simd.v2 = simdSub8h (s4.v18) (s4.v02) →
      rb5.simd.v3 = simdAdd8h (s4.v19) (s4.v03) →
      rb5.simd.v4 = s5.v00 →
      rb5.simd.v5 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v17) (s4.v01)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 →
      rb5.simd.v6 = simdAdd8h (s4.v17) (s4.v01) →
      rb5.simd.v7 = simdSub8h (s4.v19) (s4.v03) →
      rb5.simd.v10 = dup8x16 62207#16 →
      rb5.simd.v11 = dup8x16 1024#16 →
      rb5.simd.v16 = dup8x16 3329#16 →
      rb5.simd.v17 = dup8x16 20159#16 →
      rb5.simd.v18 = dup8x16 64778#16 →
      rb5.simd.v19 = dup8x16 31498#16 →
      rb5.simd.v21 = simdSqdmulh8h (simdSub8h (s4.v16) (s4.v00)) (dup8x16 64778#16) →
      rb5.simd.v22 = simdSqdmulh8h (simdMul8h (simdSub8h (s4.v16) (s4.v00)) (dup8x16 31498#16)) (dup8x16 3329#16) →
      rb5.simd.v23 = simdSqdmulh8h (simdSub8h (s4.v17) (s4.v01)) (dup8x16 64778#16) →
      rb5.simd.v24 = simdSqdmulh8h (simdMul8h (simdSub8h (s4.v17) (s4.v01)) (dup8x16 31498#16)) (dup8x16 3329#16) →
      rb5.simd.v25 = simdSqdmulh8h (simdAdd8h (s4.v18) (s4.v02)) (dup8x16 20159#16) →
      rb5.simd.v26 = simdSqdmulh8h (simdAdd8h (s4.v19) (s4.v03)) (dup8x16 20159#16) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xb620#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb5 ∗ (midMemMid2 uBase rb s2 s3 s4) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa604#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        vec32Slots uBase .full s0 ∗
        uninitSlots rb.sp 0x870 16 25 ∗ R) post := by
  refine decUUnrolledHalf1_spec onExit pl uBase rb s0 s1 s2 s3 R post hs1 hs2 hs3 hsp hx30 hw25 hw26 hv11 hv16 hv17
    (fun rb3 hpres3 hx3_1 hx3_9 hx3_15 hv3_0 hv3_1 hv3_3 hv3_6 hv3_8 hv3_9 hv3_10 hv3_11 hv3_12 hv3_13 hv3_14 hv3_15 hv3_16 hv3_17 hv3_18 hv3_19 hv3_20 hv3_21 hv3_22 hv3_23 hv3_24 hv3_25 hv3_26 hv3_27 hv3_28 hv3_29 hv3_30 hv3_31 => ?_)
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segDAtom.bytes)
    (idx := 4113) (start := 0xb05c) (len := 0x2dc) (endOff := 0xb338)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl3 hback3 => ?_)
  have hsub3 : subAtom 4113 segDAtom.bytes = segDAtom := rfl
  rw [hsub3] at hback3 ⊢
  rw [sepConj_assoc (regsOwn rb3), sepConj_assoc (midMemMid uBase rb s1 s2 s3)]
  refine segD_spec onExit pl3 uBase rb rb3 s1 s2 s3 s4 _ post hs3 hs4 hsp hpres3 hx30 hw25 hw26 hx3_1 hx3_9 hx3_15 hv3_0 hv3_1 hv3_3 hv3_6 hv3_8 hv3_9 hv3_10 hv3_11 hv3_12 hv3_13 hv3_14 hv3_15 hv3_16 hv3_17 hv3_18 hv3_19 hv3_20 hv3_21 hv3_22 hv3_23 hv3_24 hv3_25 hv3_26 hv3_27 hv3_28 hv3_29 hv3_30 hv3_31
    (fun rb4 hpres34 hx4_1 hx4_9 hx4_15 hv4_0 hv4_1 hv4_2 hv4_3 hv4_4 hv4_5 hv4_6 hv4_7 hv4_10 hv4_11 hv4_16 hv4_17 hv4_18 hv4_19 hv4_23 hv4_24 hv4_26 hv4_27 hv4_28 hv4_29 hv4_30 => ?_)
  have hpres4 := DecUUnrolledRegsPreserved_trans hpres3 hpres34
  rw [← sepConj_assoc (midMem4 uBase rb s1 s2 s3 s4), ← sepConj_assoc (regsOwn rb4)]
  refine hback3 _ ?_
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segEAtom.bytes)
    (idx := 4114) (start := 0xb338) (len := 0x2e8) (endOff := 0xb620)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl4 hback4 => ?_)
  have hsub4 : subAtom 4114 segEAtom.bytes = segEAtom := rfl
  rw [hsub4] at hback4 ⊢
  rw [sepConj_assoc (regsOwn rb4), sepConj_assoc (midMem4 uBase rb s1 s2 s3 s4)]
  refine segE_spec onExit pl4 uBase rb rb4 s1 s2 s3 s4 s5 _ post hs4 hs5 hsp hpres4 hx30 hw25 hw26 hx4_1 hx4_9 hx4_15 hv4_0 hv4_1 hv4_2 hv4_3 hv4_4 hv4_5 hv4_6 hv4_7 hv4_10 hv4_11 hv4_16 hv4_17 hv4_18 hv4_19 hv4_23 hv4_24 hv4_26 hv4_27 hv4_28 hv4_29 hv4_30
    (fun rb5 hpres45 hx5_1 hx5_9 hx5_15 hv5_0 hv5_1 hv5_2 hv5_3 hv5_4 hv5_5 hv5_6 hv5_7 hv5_10 hv5_11 hv5_16 hv5_17 hv5_18 hv5_19 hv5_21 hv5_22 hv5_23 hv5_24 hv5_25 hv5_26 => ?_)
  have hpres5 := DecUUnrolledRegsPreserved_trans hpres4 hpres45
  rw [← sepConj_assoc (midMemMid2 uBase rb s2 s3 s4), ← sepConj_assoc (regsOwn rb5)]
  refine hback4 _ ?_
  exact hnext rb5 hpres5 hx5_1 hx5_9 hx5_15 hv5_0 hv5_1 hv5_2 hv5_3 hv5_4 hv5_5 hv5_6 hv5_7 hv5_10 hv5_11 hv5_16 hv5_17 hv5_18 hv5_19 hv5_21 hv5_22 hv5_23 hv5_24 hv5_25 hv5_26

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1b
