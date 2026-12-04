/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1b -- proof-setup: allow-public-import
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
# Kyber-1024 `decapsulate` `u'` Unrolled `InvNTT` (`len = 8..128 + Barrett`) (`Ntt1024InvU1`)

Proves the 359-instruction relocation-free unrolled `invert_ntt_montgomery` slice
(`kyberDecapsNeonAtom +0xb620..+0xbbbc`, `subAtom 4115..4117`) via
2-segment stage-folded symbolic execution for Round-3 Kyber-1024
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1a (
  DecUUnrolledRegsPreserved DecUUnrolledRegsPreserved_refl DecUUnrolledRegsPreserved_trans
)

open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Reaches MachineRegs regsOwn ptsToU128 ptsToUninit sepConj sepConj_assoc)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16 neonInvNttMontgomery16)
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
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (reaches_cps_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1a (
  DecUUnrolledRegsPreserved DecUUnrolledRegsPreserved_refl DecUUnrolledRegsPreserved_trans
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1b (
  midMemMid2 decUUnrolledMid2_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  Vec32 vec32Slots polyVecSlots_eq_vec32Slots
  stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
  invUnrolledVec32 invUnrolledVec32_ofPoly_eq
  invMont_k01
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold (
  fold_s5_01 fold_s5_02 fold_s5_03 fold_s5_04 fold_s5_05 fold_s5_06 fold_s5_07 fold_s5_08
  fold_s5_09 fold_s5_10 fold_s5_11 fold_s5_12 fold_s5_13 fold_s5_14 fold_s5_15 fold_s5_16
  fold_s5_17 fold_s5_18 fold_s5_19 fold_s5_20 fold_s5_21 fold_s5_22 fold_s5_23 fold_s5_24
  fold_s5_25 fold_s5_26 fold_s5_27 fold_s5_28 fold_s5_29 fold_s5_30 fold_s5_31 fold_s6_00
  fold_s6_01 fold_s6_02 fold_s6_03 fold_s6_04 fold_s6_05 fold_s6_06 fold_s6_07 fold_s6_08
  fold_s6_09 fold_s6_10 fold_s6_11 fold_s6_12 fold_s6_13 fold_s6_14 fold_s6_15 fold_s6_16
  fold_s6_17 fold_s6_18 fold_s6_19 fold_s6_20 fold_s6_21 fold_s6_22 fold_s6_23 fold_s6_24
  fold_s6_25 fold_s6_26 fold_s6_27 fold_s6_28 fold_s6_29 fold_s6_30 fold_s6_31
)

private theorem apply_seg_hnext {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp} {rb1 : MachineRegs} {MR1 MR2 : SepProp}
    {post : BitVec 64 → SepProp}
    (heq : MR1 = MR2)
    (hcont : Reaches onExit pc (C ∗ regsOwn rb1 ∗ MR2) post) :
    Reaches onExit pc (C ∗ regsOwn rb1 ∗ MR1) post := by
  rw [heq]; exact hcont

private theorem u128_to_uninit (addr : BitVec 64) (v : BitVec 128) :
    ptsToU128 addr .full v ⊢ |==> ptsToUninit addr 16 := by
  dsimp only [ptsToU128]
  have h16 : (Arm64.leBytes128 v).length = 16 := by simp [Arm64.leBytes128]
  rw [← h16]
  exact Carbon.ptsTo_uninit_of_full addr (Arm64.leBytes128 v)

private theorem bupd_pair {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Carbon.Entails.trans (Carbon.sepConj_mono h1 h2) (Carbon.bupd_sepConj Q1 Q2)

private theorem reaches_bupd_mid {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp} {rb : MachineRegs} {M1 M2 R : SepProp}
    {post : BitVec 64 → SepProp}
    (hupd : M1 ⊢ |==> M2)
    (hcont : Reaches onExit pc (C ∗ regsOwn rb ∗ M2 ∗ R) post) :
    Reaches onExit pc (C ∗ regsOwn rb ∗ M1 ∗ R) post :=
  Reaches.bupd_left
    (bupd_pair (Carbon.bupd_intro C)
      (bupd_pair (Carbon.bupd_intro (regsOwn rb))
        (bupd_pair hupd (Carbon.bupd_intro R))))
    hcont

private def segFAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4115 (lit_slice_bytes% kyberDecapsNeonAtom 0xb620 0x2d8)
private theorem segFAtom_len : segFAtom.bytes.length = 0x2d8 := by decide +kernel
private theorem segFAtom_norel : segFAtom.relocs = [] := rfl
private theorem segFAtom_align : Nat.max segFAtom.align 4 % 4 = 0 := rfl

private def segGAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4116 (lit_slice_bytes% kyberDecapsNeonAtom 0xb8f8 0x148)
private theorem segGAtom_len : segGAtom.bytes.length = 0x148 := by decide +kernel
private theorem segGAtom_norel : segGAtom.relocs = [] := rfl
private theorem segGAtom_align : Nat.max segGAtom.align 4 % 4 = 0 := rfl

private def segHAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4117 (lit_slice_bytes% kyberDecapsNeonAtom 0xba40 0x17c)
private theorem segHAtom_len : segHAtom.bytes.length = 0x17c := by decide +kernel
private theorem segHAtom_norel : segHAtom.relocs = [] := rfl
private theorem segHAtom_align : Nat.max segHAtom.align 4 % 4 = 0 := rfl

private def midMem6 (uBase : BitVec 64) (rb0 : MachineRegs) (s2 s3 s4 s5 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s5.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s5.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s5.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s5.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s5.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s5.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s5.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s5.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s5.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s5.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s5.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s5.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s5.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s5.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s4.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s4.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s5.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s5.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s5.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s5.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s5.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s5.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s5.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s5.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s5.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s5.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s5.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s5.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s4.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s4.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s4.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s4.v31) ∗ ptsToU128 (rb0.sp + 0x870#64) .full (s2.v23) ∗
  ptsToU128 (rb0.sp + 0x880#64) .full (s2.v15) ∗ ptsToU128 (rb0.sp + 0x890#64) .full (s2.v16) ∗ ptsToU128 (rb0.sp + 0x8a0#64) .full (s2.v31) ∗
  ptsToU128 (rb0.sp + 0x8b0#64) .full (s2.v22) ∗ ptsToU128 (rb0.sp + 0x8c0#64) .full (s2.v24) ∗ ptsToU128 (rb0.sp + 0x8d0#64) .full (s2.v25) ∗
  ptsToU128 (rb0.sp + 0x8e0#64) .full (s2.v19) ∗ ptsToU128 (rb0.sp + 0x8f0#64) .full (s2.v30) ∗ ptsToU128 (rb0.sp + 0x900#64) .full (s3.v13) ∗
  ptsToU128 (rb0.sp + 0x910#64) .full (s3.v12) ∗ ptsToU128 (rb0.sp + 0x920#64) .full (s2.v14) ∗ ptsToU128 (rb0.sp + 0x930#64) .full (s2.v10) ∗
  ptsToU128 (rb0.sp + 0x940#64) .full (s2.v11) ∗ ptsToU128 (rb0.sp + 0x950#64) .full (s3.v00) ∗ ptsToU128 (rb0.sp + 0x960#64) .full (s2.v27) ∗
  ptsToU128 (rb0.sp + 0x970#64) .full (s3.v03) ∗ ptsToU128 (rb0.sp + 0x980#64) .full (s3.v02) ∗ ptsToU128 (rb0.sp + 0x990#64) .full (s2.v18) ∗
  ptsToU128 (rb0.sp + 0x9a0#64) .full (s3.v01) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s2.v26) ∗ ptsToU128 (rb0.sp + 0x9c0#64) .full (s3.v05) ∗
  ptsToU128 (rb0.sp + 0x9d0#64) .full (s3.v06) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (s3.v07) ∗ ptsToU128 (rb0.sp + 0x9f0#64) .full (s3.v04)

private def midMem7 (uBase : BitVec 64) (rb0 : MachineRegs) (s2 s3 s5 s6 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s6.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s6.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s6.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s6.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s6.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s6.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s6.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s6.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s6.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s6.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s5.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s5.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s5.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s5.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s5.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s5.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s5.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s5.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s5.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s5.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s5.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s5.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s5.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s5.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s5.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s5.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s5.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s5.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s5.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s5.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s5.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s5.v31) ∗ ptsToU128 (rb0.sp + 0x870#64) .full (s2.v23) ∗
  ptsToU128 (rb0.sp + 0x880#64) .full (s2.v15) ∗ ptsToU128 (rb0.sp + 0x890#64) .full (s2.v16) ∗ ptsToU128 (rb0.sp + 0x8a0#64) .full (s2.v31) ∗
  ptsToU128 (rb0.sp + 0x8b0#64) .full (s2.v22) ∗ ptsToU128 (rb0.sp + 0x8c0#64) .full (s2.v24) ∗ ptsToU128 (rb0.sp + 0x8d0#64) .full (s2.v25) ∗
  ptsToU128 (rb0.sp + 0x8e0#64) .full (s2.v19) ∗ ptsToU128 (rb0.sp + 0x8f0#64) .full (s2.v30) ∗ ptsToU128 (rb0.sp + 0x900#64) .full (s3.v13) ∗
  ptsToU128 (rb0.sp + 0x910#64) .full (s3.v12) ∗ ptsToU128 (rb0.sp + 0x920#64) .full (s2.v14) ∗ ptsToU128 (rb0.sp + 0x930#64) .full (s2.v10) ∗
  ptsToU128 (rb0.sp + 0x940#64) .full (s2.v11) ∗ ptsToU128 (rb0.sp + 0x950#64) .full (s3.v00) ∗ ptsToU128 (rb0.sp + 0x960#64) .full (s2.v27) ∗
  ptsToU128 (rb0.sp + 0x970#64) .full (s3.v03) ∗ ptsToU128 (rb0.sp + 0x980#64) .full (s3.v02) ∗ ptsToU128 (rb0.sp + 0x990#64) .full (s2.v18) ∗
  ptsToU128 (rb0.sp + 0x9a0#64) .full (s3.v01) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s2.v26) ∗ ptsToU128 (rb0.sp + 0x9c0#64) .full (s3.v05) ∗
  ptsToU128 (rb0.sp + 0x9d0#64) .full (s3.v06) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (s3.v07) ∗ ptsToU128 (rb0.sp + 0x9f0#64) .full (s3.v04)

private def midMem8 (uBase : BitVec 64) (rb0 : MachineRegs) (s2 s3 s6 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s6.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s6.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s6.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s6.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s6.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s6.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s6.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s6.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s6.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s6.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s6.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s6.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s6.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s6.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s6.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s6.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s6.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s6.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s6.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s6.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s6.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s6.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s6.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s6.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s6.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s6.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s6.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s6.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s6.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s6.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s6.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s6.v31) ∗ ptsToU128 (rb0.sp + 0x870#64) .full (s2.v23) ∗
  ptsToU128 (rb0.sp + 0x880#64) .full (s2.v15) ∗ ptsToU128 (rb0.sp + 0x890#64) .full (s2.v16) ∗ ptsToU128 (rb0.sp + 0x8a0#64) .full (s2.v31) ∗
  ptsToU128 (rb0.sp + 0x8b0#64) .full (s2.v22) ∗ ptsToU128 (rb0.sp + 0x8c0#64) .full (s2.v24) ∗ ptsToU128 (rb0.sp + 0x8d0#64) .full (s2.v25) ∗
  ptsToU128 (rb0.sp + 0x8e0#64) .full (s2.v19) ∗ ptsToU128 (rb0.sp + 0x8f0#64) .full (s2.v30) ∗ ptsToU128 (rb0.sp + 0x900#64) .full (s3.v13) ∗
  ptsToU128 (rb0.sp + 0x910#64) .full (s3.v12) ∗ ptsToU128 (rb0.sp + 0x920#64) .full (s2.v14) ∗ ptsToU128 (rb0.sp + 0x930#64) .full (s2.v10) ∗
  ptsToU128 (rb0.sp + 0x940#64) .full (s2.v11) ∗ ptsToU128 (rb0.sp + 0x950#64) .full (s3.v00) ∗ ptsToU128 (rb0.sp + 0x960#64) .full (s2.v27) ∗
  ptsToU128 (rb0.sp + 0x970#64) .full (s3.v03) ∗ ptsToU128 (rb0.sp + 0x980#64) .full (s3.v02) ∗ ptsToU128 (rb0.sp + 0x990#64) .full (s2.v18) ∗
  ptsToU128 (rb0.sp + 0x9a0#64) .full (s3.v01) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s2.v26) ∗ ptsToU128 (rb0.sp + 0x9c0#64) .full (s3.v05) ∗
  ptsToU128 (rb0.sp + 0x9d0#64) .full (s3.v06) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (s3.v07) ∗ ptsToU128 (rb0.sp + 0x9f0#64) .full (s3.v04)

private def midMem8Dropped (uBase : BitVec 64) (rb0 : MachineRegs) (s6 : Vec32) : SepProp :=
  ptsToU128 uBase .full (s6.v00) ∗ ptsToU128 (uBase + 0x10#64) .full (s6.v01) ∗ ptsToU128 (uBase + 0x20#64) .full (s6.v02) ∗
  ptsToU128 (uBase + 0x30#64) .full (s6.v03) ∗ ptsToU128 (uBase + 0x40#64) .full (s6.v04) ∗ ptsToU128 (uBase + 0x50#64) .full (s6.v05) ∗
  ptsToU128 (uBase + 0x60#64) .full (s6.v06) ∗ ptsToU128 (uBase + 0x70#64) .full (s6.v07) ∗ ptsToU128 (uBase + 0x80#64) .full (s6.v08) ∗
  ptsToU128 (uBase + 0x90#64) .full (s6.v09) ∗ ptsToU128 (uBase + 0xa0#64) .full (s6.v10) ∗ ptsToU128 (uBase + 0xb0#64) .full (s6.v11) ∗
  ptsToU128 (uBase + 0xc0#64) .full (s6.v12) ∗ ptsToU128 (uBase + 0xd0#64) .full (s6.v13) ∗ ptsToU128 (uBase + 0xe0#64) .full (s6.v14) ∗
  ptsToU128 (uBase + 0xf0#64) .full (s6.v15) ∗ ptsToU128 (uBase + 0x100#64) .full (s6.v16) ∗ ptsToU128 (uBase + 0x110#64) .full (s6.v17) ∗
  ptsToU128 (uBase + 0x120#64) .full (s6.v18) ∗ ptsToU128 (uBase + 0x130#64) .full (s6.v19) ∗ ptsToU128 (uBase + 0x140#64) .full (s6.v20) ∗
  ptsToU128 (uBase + 0x150#64) .full (s6.v21) ∗ ptsToU128 (uBase + 0x160#64) .full (s6.v22) ∗ ptsToU128 (uBase + 0x170#64) .full (s6.v23) ∗
  ptsToU128 (uBase + 0x180#64) .full (s6.v24) ∗ ptsToU128 (uBase + 0x190#64) .full (s6.v25) ∗ ptsToU128 (uBase + 0x1a0#64) .full (s6.v26) ∗
  ptsToU128 (uBase + 0x1b0#64) .full (s6.v27) ∗ ptsToU128 (uBase + 0x1c0#64) .full (s6.v28) ∗ ptsToU128 (uBase + 0x1d0#64) .full (s6.v29) ∗
  ptsToU128 (uBase + 0x1e0#64) .full (s6.v30) ∗ ptsToU128 (uBase + 0x1f0#64) .full (s6.v31) ∗ ptsToUninit (rb0.sp + 0x870#64) 16 ∗
  ptsToUninit (rb0.sp + 0x880#64) 16 ∗ ptsToUninit (rb0.sp + 0x890#64) 16 ∗ ptsToUninit (rb0.sp + 0x8a0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x8b0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8c0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8d0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x8e0#64) 16 ∗ ptsToUninit (rb0.sp + 0x8f0#64) 16 ∗ ptsToUninit (rb0.sp + 0x900#64) 16 ∗
  ptsToUninit (rb0.sp + 0x910#64) 16 ∗ ptsToUninit (rb0.sp + 0x920#64) 16 ∗ ptsToUninit (rb0.sp + 0x930#64) 16 ∗
  ptsToUninit (rb0.sp + 0x940#64) 16 ∗ ptsToUninit (rb0.sp + 0x950#64) 16 ∗ ptsToUninit (rb0.sp + 0x960#64) 16 ∗
  ptsToUninit (rb0.sp + 0x970#64) 16 ∗ ptsToUninit (rb0.sp + 0x980#64) 16 ∗ ptsToUninit (rb0.sp + 0x990#64) 16 ∗
  ptsToUninit (rb0.sp + 0x9a0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9b0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9c0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x9d0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9e0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9f0#64) 16

private theorem midMem8_bupd (uBase : BitVec 64) (rb0 : MachineRegs) (s2 s3 s6 : Vec32) :
    midMem8 uBase rb0 s2 s3 s6 ⊢ |==> midMem8Dropped uBase rb0 s6 := by
  dsimp only [midMem8, midMem8Dropped]
  exact bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (u128_to_uninit _ _))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem generalize_dead_segF {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv1 dv3 dv8 dv9 dv12 dv13 dv14 dv15 dv20 dv21 dv22 dv23 dv27 dv28 dv29 dv30 dv31 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1 := dv1, v2, v3 := dv3, v4, v5, v6, v7, v8 := dv8, v9 := dv9, v10,
                                 v11, v12 := dv12, v13 := dv13, v14 := dv14, v15 := dv15, v16, v17, v18, v19, v20 := dv20, v21 := dv21,
                                 v22 := dv22, v23 := dv23, v24, v25, v26, v27 := dv27, v28 := dv28, v29 := dv29, v30 := dv30, v31 := dv31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v1 v3 v8 v9 v12 v13 v14 v15 v20 v21 v22 v23 v27 v28 v29 v30 v31

set_option maxHeartbeats 400000 in
private theorem segF_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase : BitVec 64) (rb0 rb : MachineRegs) (s2 s3 s4 s5 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs5 : stage128Vec32 s4 = s5)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : DecUUnrolledRegsPreserved rb0 rb)
    (hub0 : rb0.x30 = uBase)
    (hw25_0 : rb0.x25.truncate 16 = 0xfd0a#16)
    (hw26_0 : rb0.x26.truncate 16 = 0x7b0a#16)
    (hx1 : rb.x1 = 16#64) (hx9 : rb.x9 = rb0.x11)
    (hx15 : rb.x15 = rb0.x13) (hv0 : rb.simd.v0 = rb0.simd.v0)
    (hv1 : rb.simd.v1 = simdAdd8h (s4.v18) (s4.v02)) (hv2 : rb.simd.v2 = simdSub8h (s4.v18) (s4.v02))
    (hv3 : rb.simd.v3 = simdAdd8h (s4.v19) (s4.v03)) (hv4 : rb.simd.v4 = s5.v00)
    (hv5 : rb.simd.v5 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v17) (s4.v01)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (hv6 : rb.simd.v6 = simdAdd8h (s4.v17) (s4.v01))
    (hv7 : rb.simd.v7 = simdSub8h (s4.v19) (s4.v03)) (hv10 : rb.simd.v10 = dup8x16 62207#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16) (hv18 : rb.simd.v18 = dup8x16 64778#16)
    (hv19 : rb.simd.v19 = dup8x16 31498#16) (hv21 : rb.simd.v21 = simdSqdmulh8h (simdSub8h (s4.v16) (s4.v00)) (dup8x16 64778#16))
    (hv22 : rb.simd.v22 = simdSqdmulh8h (simdMul8h (simdSub8h (s4.v16) (s4.v00)) (dup8x16 31498#16)) (dup8x16 3329#16)) (hv23 : rb.simd.v23 = simdSqdmulh8h (simdSub8h (s4.v17) (s4.v01)) (dup8x16 64778#16))
    (hv24 : rb.simd.v24 = simdSqdmulh8h (simdMul8h (simdSub8h (s4.v17) (s4.v01)) (dup8x16 31498#16)) (dup8x16 3329#16)) (hv25 : rb.simd.v25 = simdSqdmulh8h (simdAdd8h (s4.v18) (s4.v02)) (dup8x16 20159#16))
    (hv26 : rb.simd.v26 = simdSqdmulh8h (simdAdd8h (s4.v19) (s4.v03)) (dup8x16 20159#16))
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 → rb'.x9 = rb0.x11 →
      rb'.x15 = rb0.x13 → rb'.simd.v0 = rb0.simd.v0 →
      rb'.simd.v2 = simdSqdmulh8h (simdSub8h (s4.v30) (s4.v14)) (dup8x16 64778#16) → rb'.simd.v4 = s5.v28 →
      rb'.simd.v5 = s5.v29 → rb'.simd.v6 = simdAdd8h (s4.v30) (s4.v14) →
      rb'.simd.v7 = simdAdd8h (s4.v31) (s4.v15) → rb'.simd.v10 = dup8x16 62207#16 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v18 = simdSqdmulh8h (simdSub8h (s4.v31) (s4.v15)) (dup8x16 64778#16) →
      rb'.simd.v19 = simdMul8h (simdSub8h (s4.v31) (s4.v15)) (dup8x16 31498#16) → rb'.simd.v24 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v30) (s4.v14)) (dup8x16 20159#16)) (dup8x16 1024#16) →
      rb'.simd.v25 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v31) (s4.v15)) (dup8x16 20159#16)) (dup8x16 1024#16) → rb'.simd.v26 = simdMul8h (simdSub8h (s4.v30) (s4.v14)) (dup8x16 31498#16) →
      Reaches onExit (plCode.atomAddr segFAtom.id + 0x2d8#64)
        (CodeAtomLoaded segFAtom plCode ∗ regsOwn rb' ∗ (midMem6 uBase rb0 s2 s3 s4 s5) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segFAtom.id)
      (CodeAtomLoaded segFAtom plCode ∗ regsOwn rb ∗ (midMemMid2 uBase rb0 s2 s3 s4) ∗ R) post := by
  dsimp only [midMemMid2]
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
  dsimp only at _hsp0 hw25 hw26 hpsp hpx0 hpx2 hpx3 hpx4 hpx5 hpx6 hpx7 hpx8 hpx10 hpx11 hpx12 hpx13 hpx14 hpx16 hpx17 hpx18 hpx19 hpx20 hpx21 hpx22 hpx23 hpx24 hpx27 hpx28 hpx29 hpx30 hx1 hx9 hx15 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv10 hv11 hv16 hv17 hv18 hv19 hv21 hv22 hv23 hv24 hv25 hv26 ⊢
  subst rsp; subst rx0; subst rx2; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx8; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx16; subst rx17; subst rx18; subst rx19; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx27; subst rx28; subst rx29; subst rx30; subst rx1; subst rx9; subst rx15; subst rv0; subst rv1; subst rv2; subst rv3; subst rv4; subst rv5; subst rv6; subst rv7; subst rv10; subst rv11; subst rv16; subst rv17; subst rv18; subst rv19; subst rv21; subst rv22; subst rv23; subst rv24; subst rv25; subst rv26
  rw [(BitVec.add_zero (plCode.atomAddr segFAtom.id)).symm]
  sym_inv_seg segFAtom segFAtom_len segFAtom_norel segFAtom_align to 0x2d8
  refine generalize_dead_segF fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    simdBarrett8h_eq_mla, invMont_k01, fold_s5_01 hs5, fold_s5_02 hs5, fold_s5_03 hs5, fold_s5_04 hs5,
    fold_s5_05 hs5, fold_s5_06 hs5, fold_s5_07 hs5, fold_s5_08 hs5, fold_s5_09 hs5, fold_s5_10 hs5,
    fold_s5_11 hs5, fold_s5_12 hs5, fold_s5_13 hs5, fold_s5_16 hs5, fold_s5_17 hs5, fold_s5_18 hs5,
    fold_s5_19 hs5, fold_s5_20 hs5, fold_s5_21 hs5, fold_s5_22 hs5, fold_s5_23 hs5, fold_s5_24 hs5,
    fold_s5_25 hs5, fold_s5_26 hs5, fold_s5_27 hs5, fold_s5_28 hs5, fold_s5_29 hs5
  ]
  refine apply_seg_hnext (MR2 := (midMem6 uBase rb0 s2 s3 s4 s5) ∗ R)
    (by dsimp only [midMem6, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [DecUUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem generalize_dead_segG {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv2 dv8 dv9 dv12 dv13 dv14 dv15 dv19 dv24 dv25 dv27 dv28 dv29 dv30 dv31 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1, v2 := dv2, v3, v4, v5, v6, v7, v8 := dv8, v9 := dv9, v10,
                                 v11, v12 := dv12, v13 := dv13, v14 := dv14, v15 := dv15, v16, v17, v18, v19 := dv19, v20, v21,
                                 v22, v23, v24 := dv24, v25 := dv25, v26, v27 := dv27, v28 := dv28, v29 := dv29, v30 := dv30, v31 := dv31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v2 v8 v9 v12 v13 v14 v15 v19 v24 v25 v27 v28 v29 v30 v31

set_option maxHeartbeats 400000 in
private theorem segG_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase : BitVec 64) (rb0 rb : MachineRegs) (s2 s3 s4 s5 s6 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs5 : stage128Vec32 s4 = s5) (hs6 : barrettVec32 s5 = s6)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : DecUUnrolledRegsPreserved rb0 rb)
    (hub0 : rb0.x30 = uBase)
    (hw25_0 : rb0.x25.truncate 16 = 0xfd0a#16)
    (hw26_0 : rb0.x26.truncate 16 = 0x7b0a#16)
    (hx1 : rb.x1 = 16#64) (hx9 : rb.x9 = rb0.x11)
    (hx15 : rb.x15 = rb0.x13) (hv0 : rb.simd.v0 = rb0.simd.v0)
    (hv2 : rb.simd.v2 = simdSqdmulh8h (simdSub8h (s4.v30) (s4.v14)) (dup8x16 64778#16)) (hv4 : rb.simd.v4 = s5.v28)
    (hv5 : rb.simd.v5 = s5.v29) (hv6 : rb.simd.v6 = simdAdd8h (s4.v30) (s4.v14))
    (hv7 : rb.simd.v7 = simdAdd8h (s4.v31) (s4.v15)) (hv10 : rb.simd.v10 = dup8x16 62207#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16) (hv18 : rb.simd.v18 = simdSqdmulh8h (simdSub8h (s4.v31) (s4.v15)) (dup8x16 64778#16))
    (hv19 : rb.simd.v19 = simdMul8h (simdSub8h (s4.v31) (s4.v15)) (dup8x16 31498#16)) (hv24 : rb.simd.v24 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v30) (s4.v14)) (dup8x16 20159#16)) (dup8x16 1024#16))
    (hv25 : rb.simd.v25 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v31) (s4.v15)) (dup8x16 20159#16)) (dup8x16 1024#16)) (hv26 : rb.simd.v26 = simdMul8h (simdSub8h (s4.v30) (s4.v14)) (dup8x16 31498#16))
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 → rb'.x9 = rb0.x11 →
      rb'.x15 = rb0.x13 → rb'.simd.v0 = rb0.simd.v0 →
      rb'.simd.v1 = s6.v11 → rb'.simd.v3 = s5.v12 →
      rb'.simd.v4 = s5.v13 → rb'.simd.v5 = s5.v14 →
      rb'.simd.v6 = s5.v20 → rb'.simd.v7 = s5.v21 →
      rb'.simd.v10 = dup8x16 62207#16 → rb'.simd.v11 = dup8x16 1024#16 →
      rb'.simd.v16 = dup8x16 3329#16 → rb'.simd.v17 = dup8x16 20159#16 →
      rb'.simd.v18 = s5.v15 → rb'.simd.v20 = s6.v10 →
      rb'.simd.v21 = s5.v18 → rb'.simd.v22 = s5.v19 →
      rb'.simd.v23 = simdSqdmulh8h (s5.v13) (dup8x16 20159#16) → rb'.simd.v26 = simdSshr8h (simdAdd8h (simdSqdmulh8h (s5.v12) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 →
      Reaches onExit (plCode.atomAddr segGAtom.id + 0x148#64)
        (CodeAtomLoaded segGAtom plCode ∗ regsOwn rb' ∗ (midMem7 uBase rb0 s2 s3 s5 s6) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segGAtom.id)
      (CodeAtomLoaded segGAtom plCode ∗ regsOwn rb ∗ (midMem6 uBase rb0 s2 s3 s4 s5) ∗ R) post := by
  dsimp only [midMem6]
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
  dsimp only at _hsp0 hw25 hw26 hpsp hpx0 hpx2 hpx3 hpx4 hpx5 hpx6 hpx7 hpx8 hpx10 hpx11 hpx12 hpx13 hpx14 hpx16 hpx17 hpx18 hpx19 hpx20 hpx21 hpx22 hpx23 hpx24 hpx27 hpx28 hpx29 hpx30 hx1 hx9 hx15 hv0 hv2 hv4 hv5 hv6 hv7 hv10 hv11 hv16 hv17 hv18 hv19 hv24 hv25 hv26 ⊢
  subst rsp; subst rx0; subst rx2; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx8; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx16; subst rx17; subst rx18; subst rx19; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx27; subst rx28; subst rx29; subst rx30; subst rx1; subst rx9; subst rx15; subst rv0; subst rv2; subst rv4; subst rv5; subst rv6; subst rv7; subst rv10; subst rv11; subst rv16; subst rv17; subst rv18; subst rv19; subst rv24; subst rv25; subst rv26
  rw [(BitVec.add_zero (plCode.atomAddr segGAtom.id)).symm]
  sym_inv_seg segGAtom segGAtom_len segGAtom_norel segGAtom_align to 0x148
  refine generalize_dead_segG fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    simdBarrett8h_eq_mla, invMont_k01, fold_s5_14 hs5, fold_s5_15 hs5, fold_s5_30 hs5, fold_s5_31 hs5,
    fold_s6_00 hs6, fold_s6_01 hs6, fold_s6_02 hs6, fold_s6_03 hs6, fold_s6_04 hs6, fold_s6_05 hs6,
    fold_s6_06 hs6, fold_s6_07 hs6, fold_s6_08 hs6, fold_s6_09 hs6, fold_s6_10 hs6, fold_s6_11 hs6
  ]
  refine apply_seg_hnext (MR2 := (midMem7 uBase rb0 s2 s3 s5 s6) ∗ R)
    (by dsimp only [midMem7, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [DecUUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem generalize_dead_segH {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv1 dv2 dv3 dv4 dv5 dv6 dv7 dv8 dv9 dv10 dv12 dv13 dv14 dv15 dv18 dv19 dv20 dv21 dv22 dv24 dv25 dv26 dv27 dv28 dv29 dv30 dv31 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1 := dv1, v2 := dv2, v3 := dv3, v4 := dv4, v5 := dv5, v6 := dv6, v7 := dv7, v8 := dv8, v9 := dv9, v10 := dv10,
                                 v11, v12 := dv12, v13 := dv13, v14 := dv14, v15 := dv15, v16, v17, v18 := dv18, v19 := dv19, v20 := dv20, v21 := dv21,
                                 v22 := dv22, v23, v24 := dv24, v25 := dv25, v26 := dv26, v27 := dv27, v28 := dv28, v29 := dv29, v30 := dv30, v31 := dv31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v15 v18 v19 v20 v21 v22 v24 v25 v26 v27 v28 v29 v30 v31

set_option maxHeartbeats 400000 in
private theorem segH_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase : BitVec 64) (rb0 rb : MachineRegs) (s2 s3 s5 s6 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs6 : barrettVec32 s5 = s6)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : DecUUnrolledRegsPreserved rb0 rb)
    (hub0 : rb0.x30 = uBase)
    (hw25_0 : rb0.x25.truncate 16 = 0xfd0a#16)
    (hw26_0 : rb0.x26.truncate 16 = 0x7b0a#16)
    (hx1 : rb.x1 = 16#64) (hx9 : rb.x9 = rb0.x11)
    (hx15 : rb.x15 = rb0.x13) (hv0 : rb.simd.v0 = rb0.simd.v0)
    (hv1 : rb.simd.v1 = s6.v11) (hv3 : rb.simd.v3 = s5.v12)
    (hv4 : rb.simd.v4 = s5.v13) (hv5 : rb.simd.v5 = s5.v14)
    (hv6 : rb.simd.v6 = s5.v20) (hv7 : rb.simd.v7 = s5.v21)
    (hv10 : rb.simd.v10 = dup8x16 62207#16) (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv18 : rb.simd.v18 = s5.v15) (hv20 : rb.simd.v20 = s6.v10)
    (hv21 : rb.simd.v21 = s5.v18) (hv22 : rb.simd.v22 = s5.v19)
    (hv23 : rb.simd.v23 = simdSqdmulh8h (s5.v13) (dup8x16 20159#16)) (hv26 : rb.simd.v26 = simdSshr8h (simdAdd8h (simdSqdmulh8h (s5.v12) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 → rb'.x9 = rb0.x11 →
      rb'.x15 = rb0.x13 → rb'.simd.v0 = rb0.simd.v0 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v23 = dup8x16 62207#16 →
      Reaches onExit (plCode.atomAddr segHAtom.id + 0x17c#64)
        (CodeAtomLoaded segHAtom plCode ∗ regsOwn rb' ∗ (midMem8 uBase rb0 s2 s3 s6) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segHAtom.id)
      (CodeAtomLoaded segHAtom plCode ∗ regsOwn rb ∗ (midMem7 uBase rb0 s2 s3 s5 s6) ∗ R) post := by
  dsimp only [midMem7]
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
  dsimp only at _hsp0 hw25 hw26 hpsp hpx0 hpx2 hpx3 hpx4 hpx5 hpx6 hpx7 hpx8 hpx10 hpx11 hpx12 hpx13 hpx14 hpx16 hpx17 hpx18 hpx19 hpx20 hpx21 hpx22 hpx23 hpx24 hpx27 hpx28 hpx29 hpx30 hx1 hx9 hx15 hv0 hv1 hv3 hv4 hv5 hv6 hv7 hv10 hv11 hv16 hv17 hv18 hv20 hv21 hv22 hv23 hv26 ⊢
  subst rsp; subst rx0; subst rx2; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx8; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx16; subst rx17; subst rx18; subst rx19; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx27; subst rx28; subst rx29; subst rx30; subst rx1; subst rx9; subst rx15; subst rv0; subst rv1; subst rv3; subst rv4; subst rv5; subst rv6; subst rv7; subst rv10; subst rv11; subst rv16; subst rv17; subst rv18; subst rv20; subst rv21; subst rv22; subst rv23; subst rv26
  rw [(BitVec.add_zero (plCode.atomAddr segHAtom.id)).symm]
  sym_inv_seg segHAtom segHAtom_len segHAtom_norel segHAtom_align to 0x17c
  refine generalize_dead_segH fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    simdBarrett8h_eq_mla, fold_s6_12 hs6, fold_s6_13 hs6, fold_s6_14 hs6, fold_s6_15 hs6, fold_s6_16 hs6,
    fold_s6_17 hs6, fold_s6_18 hs6, fold_s6_19 hs6, fold_s6_20 hs6, fold_s6_21 hs6, fold_s6_22 hs6,
    fold_s6_23 hs6, fold_s6_24 hs6, fold_s6_25 hs6, fold_s6_26 hs6, fold_s6_27 hs6, fold_s6_28 hs6,
    fold_s6_29 hs6, fold_s6_30 hs6, fold_s6_31 hs6
  ]
  refine apply_seg_hnext (MR2 := (midMem8 uBase rb0 s2 s3 s6) ∗ R)
    (by dsimp only [midMem8, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [DecUUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl

/-- Full 1390-instruction unrolled `InvNTT` (`len = 8..128 + Barrett`) specification
    at `kyberDecapsNeonAtom +0xa604..+0xbbbc` on arbitrary `s0 : Vec32`. -/
theorem decUUnrolledVec32_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase : BitVec 64) (s0 : Vec32) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx30 : rb.x30 = uBase)
    (hw25 : rb.x25.truncate 16 = 0xfd0a#16)
    (hw26 : rb.x26.truncate 16 = 0x7b0a#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 →
      rb'.x9 = rb.x11 →
      rb'.x15 = rb.x13 →
      rb'.simd.v0 = rb.simd.v0 →
      rb'.simd.v11 = dup8x16 1024#16 →
      rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 →
      rb'.simd.v23 = dup8x16 62207#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbbbc#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          vec32Slots uBase .full (invUnrolledVec32 s0) ∗
          uninitSlots rb.sp 0x870 16 25 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa604#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        vec32Slots uBase .full s0 ∗
        uninitSlots rb.sp 0x870 16 25 ∗ R) post := by
  let s1 := stage8Vec32 s0
  let s2 := stage16Vec32 s1
  let s3 := stage32Vec32 s2
  let s4 := stage64Vec32 s3
  let s5 := stage128Vec32 s4
  let s6 := barrettVec32 s5
  have hs6_eq : invUnrolledVec32 s0 = s6 := rfl
  refine decUUnrolledMid2_spec onExit pl uBase rb s0 s1 s2 s3 s4 s5 R post rfl rfl rfl rfl rfl hsp hx30 hw25 hw26 hv11 hv16 hv17
    (fun rb5 hpres5 hx5_1 hx5_9 hx5_15 hv5_0 hv5_1 hv5_2 hv5_3 hv5_4 hv5_5 hv5_6 hv5_7 hv5_10 hv5_11 hv5_16 hv5_17 hv5_18 hv5_19 hv5_21 hv5_22 hv5_23 hv5_24 hv5_25 hv5_26 => ?_)
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segFAtom.bytes)
    (idx := 4115) (start := 0xb620) (len := 0x2d8) (endOff := 0xb8f8)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl5 hback5 => ?_)
  have hsub5 : subAtom 4115 segFAtom.bytes = segFAtom := rfl
  rw [hsub5] at hback5 ⊢
  rw [sepConj_assoc (regsOwn rb5), sepConj_assoc (midMemMid2 uBase rb s2 s3 s4)]
  refine segF_spec onExit pl5 uBase rb rb5 s2 s3 s4 s5 _ post rfl hsp hpres5 hx30 hw25 hw26 hx5_1 hx5_9 hx5_15 hv5_0 hv5_1 hv5_2 hv5_3 hv5_4 hv5_5 hv5_6 hv5_7 hv5_10 hv5_11 hv5_16 hv5_17 hv5_18 hv5_19 hv5_21 hv5_22 hv5_23 hv5_24 hv5_25 hv5_26
    (fun rb6 hpres56 hx6_1 hx6_9 hx6_15 hv6_0 hv6_2 hv6_4 hv6_5 hv6_6 hv6_7 hv6_10 hv6_11 hv6_16 hv6_17 hv6_18 hv6_19 hv6_24 hv6_25 hv6_26 => ?_)
  have hpres6 := DecUUnrolledRegsPreserved_trans hpres5 hpres56
  rw [← sepConj_assoc (midMem6 uBase rb s2 s3 s4 s5), ← sepConj_assoc (regsOwn rb6)]
  refine hback5 _ ?_
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segGAtom.bytes)
    (idx := 4116) (start := 0xb8f8) (len := 0x148) (endOff := 0xba40)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl6 hback6 => ?_)
  have hsub6 : subAtom 4116 segGAtom.bytes = segGAtom := rfl
  rw [hsub6] at hback6 ⊢
  rw [sepConj_assoc (regsOwn rb6), sepConj_assoc (midMem6 uBase rb s2 s3 s4 s5)]
  refine segG_spec onExit pl6 uBase rb rb6 s2 s3 s4 s5 s6 _ post rfl rfl hsp hpres6 hx30 hw25 hw26 hx6_1 hx6_9 hx6_15 hv6_0 hv6_2 hv6_4 hv6_5 hv6_6 hv6_7 hv6_10 hv6_11 hv6_16 hv6_17 hv6_18 hv6_19 hv6_24 hv6_25 hv6_26
    (fun rb7 hpres67 hx7_1 hx7_9 hx7_15 hv7_0 hv7_1 hv7_3 hv7_4 hv7_5 hv7_6 hv7_7 hv7_10 hv7_11 hv7_16 hv7_17 hv7_18 hv7_20 hv7_21 hv7_22 hv7_23 hv7_26 => ?_)
  have hpres7 := DecUUnrolledRegsPreserved_trans hpres6 hpres67
  rw [← sepConj_assoc (midMem7 uBase rb s2 s3 s5 s6), ← sepConj_assoc (regsOwn rb7)]
  refine hback6 _ ?_
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segHAtom.bytes)
    (idx := 4117) (start := 0xba40) (len := 0x17c) (endOff := 0xbbbc)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl7 hback7 => ?_)
  have hsub7 : subAtom 4117 segHAtom.bytes = segHAtom := rfl
  rw [hsub7] at hback7 ⊢
  rw [sepConj_assoc (regsOwn rb7), sepConj_assoc (midMem7 uBase rb s2 s3 s5 s6)]
  refine segH_spec onExit pl7 uBase rb rb7 s2 s3 s5 s6 _ post rfl hsp hpres7 hx30 hw25 hw26 hx7_1 hx7_9 hx7_15 hv7_0 hv7_1 hv7_3 hv7_4 hv7_5 hv7_6 hv7_7 hv7_10 hv7_11 hv7_16 hv7_17 hv7_18 hv7_20 hv7_21 hv7_22 hv7_23 hv7_26
    (fun rb8 hpres78 hx8_1 hx8_9 hx8_15 hv8_0 hv8_11 hv8_16 hv8_17 hv8_23 => ?_)
  have hpres8 := DecUUnrolledRegsPreserved_trans hpres7 hpres78
  rw [← sepConj_assoc (midMem8 uBase rb s2 s3 s6), ← sepConj_assoc (regsOwn rb8)]
  refine hback7 _ ?_
  refine reaches_bupd_mid (midMem8_bupd uBase rb s2 s3 s6) ?_
  have hpost_eq : (midMem8Dropped uBase rb s6 ∗ R) =
      (vec32Slots uBase .full (invUnrolledVec32 s0) ∗ uninitSlots rb.sp 0x870 16 25 ∗ R) := by
    rw [hs6_eq]
    dsimp only [vec32Slots, uninitSlots, midMem8Dropped]
    simp only [Carbon.sepConj_emp]
    sep_perm
  rw [hpost_eq]
  exact hnext rb8 hpres8 hx8_1 hx8_9 hx8_15 hv8_0 hv8_11 hv8_16 hv8_17 hv8_23

/-- `Poly16` bridge for `kyberDecapsNeonAtom +0xa604..+0xbbbc` taking the
    `len = 2, 4` output polynomial and producing `neonInvNttMontgomery16 dot`. -/
theorem decUUnrolled_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase : BitVec 64) (dot : Poly16) (hdot : dot.size = 256)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx30 : rb.x30 = uBase)
    (hw25 : rb.x25.truncate 16 = 0xfd0a#16)
    (hw26 : rb.x26.truncate 16 = 0x7b0a#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 →
      rb'.x9 = rb.x11 →
      rb'.x15 = rb.x13 →
      rb'.simd.v0 = rb.simd.v0 →
      rb'.simd.v11 = dup8x16 1024#16 →
      rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 →
      rb'.simd.v23 = dup8x16 62207#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbbbc#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots uBase .full (neonInvNttMontgomery16 dot) ∗
          uninitSlots rb.sp 0x870 16 25 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa604#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots uBase .full
          (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
        uninitSlots rb.sp 0x870 16 25 ∗ R) post := by
  rw [polyVecSlots_eq_vec32Slots uBase .full]
  refine decUUnrolledVec32_spec onExit pl uBase (Vec32.ofPoly (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) rb R post hsp hx30 hw25 hw26 hv11 hv16 hv17
    (fun rb' hpres hx8_1 hx8_9 hx8_15 hv8_0 hv8_11 hv8_16 hv8_17 hv8_23 => ?_)
  rw [invUnrolledVec32_ofPoly_eq hdot, ← polyVecSlots_eq_vec32Slots uBase .full]
  exact hnext rb' hpres hx8_1 hx8_9 hx8_15 hv8_0 hv8_11 hv8_16 hv8_17 hv8_23

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1
