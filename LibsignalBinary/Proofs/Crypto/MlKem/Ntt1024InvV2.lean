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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2a -- proof-setup: allow-public-import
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
# Kyber-1024 `decapsulate` Decrypt `s^T u` Unrolled `InvNTT` (`len = 8..128 + Barrett`) (`Ntt1024InvV2`)

Proves the 823-instruction relocation-free unrolled `invert_ntt_montgomery` slice
(`kyberDecapsNeonAtom +0x2b20..+0x37fc`, `subAtom 4223..4225`) via
3-segment stage-folded symbolic execution for Round-3 Kyber-1024
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2a (
  Dec1VUnrolledRegsPreserved Dec1VUnrolledRegsPreserved_refl Dec1VUnrolledRegsPreserved_trans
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
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2a (
  Dec1VUnrolledRegsPreserved Dec1VUnrolledRegsPreserved_refl Dec1VUnrolledRegsPreserved_trans
  midMemMid dec1VUnrolledHalf1_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  Vec32 vec32Slots polyVecSlots_eq_vec32Slots
  stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
  invUnrolledVec32 invUnrolledVec32_ofPoly_eq
  invMont_k01 invMont_k02 invMont_k03 invMont_k04 invMont_k05 invMont_k08
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold (
  fold_s2_29 fold_s2_30 fold_s2_31 fold_s3_18 fold_s3_19 fold_s3_21 fold_s3_22 fold_s3_23
  fold_s3_24 fold_s3_25 fold_s3_26 fold_s3_27 fold_s3_28 fold_s3_29 fold_s3_30 fold_s3_31
  fold_s4_00 fold_s4_01 fold_s4_02 fold_s4_03 fold_s4_04 fold_s4_05 fold_s4_06 fold_s4_07
  fold_s4_08 fold_s4_09 fold_s4_10 fold_s4_11 fold_s4_12 fold_s4_13 fold_s4_14 fold_s4_15
  fold_s4_16 fold_s4_17 fold_s4_18 fold_s4_19 fold_s4_20 fold_s4_21 fold_s4_22 fold_s4_23
  fold_s4_24 fold_s4_25 fold_s4_26 fold_s4_27 fold_s4_28 fold_s4_29 fold_s4_30 fold_s4_31
  fold_s5_00 fold_s5_01 fold_s5_02 fold_s5_03 fold_s5_04 fold_s5_05 fold_s5_06 fold_s5_07
  fold_s5_08 fold_s5_09 fold_s5_10 fold_s5_11 fold_s5_12 fold_s5_13 fold_s5_14 fold_s5_15
  fold_s5_16 fold_s5_17 fold_s5_18 fold_s5_19 fold_s5_20 fold_s5_21 fold_s5_22 fold_s5_23
  fold_s5_24 fold_s5_25 fold_s5_26 fold_s5_27 fold_s5_28 fold_s5_29 fold_s5_30 fold_s5_31
  fold_s6_00 fold_s6_01 fold_s6_02 fold_s6_03 fold_s6_04 fold_s6_05 fold_s6_06 fold_s6_07
  fold_s6_08 fold_s6_09 fold_s6_10 fold_s6_11 fold_s6_12 fold_s6_13 fold_s6_14 fold_s6_15
  fold_s6_16 fold_s6_17 fold_s6_18 fold_s6_19 fold_s6_20 fold_s6_21 fold_s6_22 fold_s6_23
  fold_s6_24 fold_s6_25 fold_s6_26 fold_s6_27 fold_s6_28 fold_s6_29 fold_s6_30 fold_s6_31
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

private def segDAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4223 (lit_slice_bytes% kyberDecapsNeonAtom 0x2b20 0x49c)
private theorem segDAtom_len : segDAtom.bytes.length = 0x49c := by decide +kernel
private theorem segDAtom_norel : segDAtom.relocs = [] := rfl
private theorem segDAtom_align : Nat.max segDAtom.align 4 % 4 = 0 := rfl

private def segEAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4224 (lit_slice_bytes% kyberDecapsNeonAtom 0x2fbc 0x40c)
private theorem segEAtom_len : segEAtom.bytes.length = 0x40c := by decide +kernel
private theorem segEAtom_norel : segEAtom.relocs = [] := rfl
private theorem segEAtom_align : Nat.max segEAtom.align 4 % 4 = 0 := rfl

private def segFAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4225 (lit_slice_bytes% kyberDecapsNeonAtom 0x33c8 0x434)
private theorem segFAtom_len : segFAtom.bytes.length = 0x434 := by decide +kernel
private theorem segFAtom_norel : segFAtom.relocs = [] := rfl
private theorem segFAtom_align : Nat.max segFAtom.align 4 % 4 = 0 := rfl

private def midMem4 (rb0 : MachineRegs) (s2 s3 s4 : Vec32) : SepProp :=
  ptsToU128 (rb0.sp + 0x6f50#64) .full (s4.v00) ∗ ptsToU128 (rb0.sp + 0x6f60#64) .full (s4.v01) ∗ ptsToU128 (rb0.sp + 0x6f70#64) .full (s4.v02) ∗
  ptsToU128 (rb0.sp + 0x6f80#64) .full (s4.v03) ∗ ptsToU128 (rb0.sp + 0x6f90#64) .full (s4.v04) ∗ ptsToU128 (rb0.sp + 0x6fa0#64) .full (s4.v05) ∗
  ptsToU128 (rb0.sp + 0x6fb0#64) .full (s4.v06) ∗ ptsToU128 (rb0.sp + 0x6fc0#64) .full (s4.v07) ∗ ptsToU128 (rb0.sp + 0x6fd0#64) .full (s4.v08) ∗
  ptsToU128 (rb0.sp + 0x6fe0#64) .full (s4.v09) ∗ ptsToU128 (rb0.sp + 0x6ff0#64) .full (s4.v10) ∗ ptsToU128 (rb0.sp + 0x7000#64) .full (s4.v11) ∗
  ptsToU128 (rb0.sp + 0x7010#64) .full (s4.v12) ∗ ptsToU128 (rb0.sp + 0x7020#64) .full (s4.v13) ∗ ptsToU128 (rb0.sp + 0x7030#64) .full (s4.v14) ∗
  ptsToU128 (rb0.sp + 0x7040#64) .full (s4.v15) ∗ ptsToU128 (rb0.sp + 0x7050#64) .full (s4.v16) ∗ ptsToU128 (rb0.sp + 0x7060#64) .full (s4.v17) ∗
  ptsToU128 (rb0.sp + 0x7070#64) .full (s3.v18) ∗ ptsToU128 (rb0.sp + 0x7080#64) .full (s3.v19) ∗ ptsToU128 (rb0.sp + 0x7090#64) .full (s3.v20) ∗
  ptsToU128 (rb0.sp + 0x70a0#64) .full (s3.v21) ∗ ptsToU128 (rb0.sp + 0x70b0#64) .full (s3.v22) ∗ ptsToU128 (rb0.sp + 0x70c0#64) .full (s3.v23) ∗
  ptsToU128 (rb0.sp + 0x70d0#64) .full (s4.v24) ∗ ptsToU128 (rb0.sp + 0x70e0#64) .full (s3.v25) ∗ ptsToU128 (rb0.sp + 0x70f0#64) .full (s3.v26) ∗
  ptsToU128 (rb0.sp + 0x7100#64) .full (s3.v27) ∗ ptsToU128 (rb0.sp + 0x7110#64) .full (s3.v28) ∗ ptsToU128 (rb0.sp + 0x7120#64) .full (s3.v29) ∗
  ptsToU128 (rb0.sp + 0x7130#64) .full (s3.v30) ∗ ptsToU128 (rb0.sp + 0x7140#64) .full (s3.v31) ∗ ptsToU128 (rb0.sp + 0x90#64) .full (rb0.simd.v7) ∗
  ptsToU128 (rb0.sp + 0x990#64) .full (dup8x16 20159#16) ∗ ptsToU128 (rb0.sp + 0x9a0#64) .full (s2.v25) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s2.v17) ∗
  ptsToU128 (rb0.sp + 0x9c0#64) .full (s2.v16) ∗ ptsToU128 (rb0.sp + 0x9d0#64) .full (s2.v24) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗
  ptsToU128 (rb0.sp + 0x9f0#64) .full (s2.v19)

private def midMem5 (rb0 : MachineRegs) (s2 s4 s5 : Vec32) : SepProp :=
  ptsToU128 (rb0.sp + 0x6f50#64) .full (s5.v00) ∗ ptsToU128 (rb0.sp + 0x6f60#64) .full (s5.v01) ∗ ptsToU128 (rb0.sp + 0x6f70#64) .full (s5.v02) ∗
  ptsToU128 (rb0.sp + 0x6f80#64) .full (s5.v03) ∗ ptsToU128 (rb0.sp + 0x6f90#64) .full (s5.v04) ∗ ptsToU128 (rb0.sp + 0x6fa0#64) .full (s5.v05) ∗
  ptsToU128 (rb0.sp + 0x6fb0#64) .full (s5.v06) ∗ ptsToU128 (rb0.sp + 0x6fc0#64) .full (s5.v07) ∗ ptsToU128 (rb0.sp + 0x6fd0#64) .full (s5.v08) ∗
  ptsToU128 (rb0.sp + 0x6fe0#64) .full (s5.v09) ∗ ptsToU128 (rb0.sp + 0x6ff0#64) .full (s4.v10) ∗ ptsToU128 (rb0.sp + 0x7000#64) .full (s4.v11) ∗
  ptsToU128 (rb0.sp + 0x7010#64) .full (s4.v12) ∗ ptsToU128 (rb0.sp + 0x7020#64) .full (s4.v13) ∗ ptsToU128 (rb0.sp + 0x7030#64) .full (s4.v14) ∗
  ptsToU128 (rb0.sp + 0x7040#64) .full (s4.v15) ∗ ptsToU128 (rb0.sp + 0x7050#64) .full (s5.v16) ∗ ptsToU128 (rb0.sp + 0x7060#64) .full (s5.v17) ∗
  ptsToU128 (rb0.sp + 0x7070#64) .full (s5.v18) ∗ ptsToU128 (rb0.sp + 0x7080#64) .full (s5.v19) ∗ ptsToU128 (rb0.sp + 0x7090#64) .full (s5.v20) ∗
  ptsToU128 (rb0.sp + 0x70a0#64) .full (s5.v21) ∗ ptsToU128 (rb0.sp + 0x70b0#64) .full (s5.v22) ∗ ptsToU128 (rb0.sp + 0x70c0#64) .full (s5.v23) ∗
  ptsToU128 (rb0.sp + 0x70d0#64) .full (s4.v24) ∗ ptsToU128 (rb0.sp + 0x70e0#64) .full (s4.v25) ∗ ptsToU128 (rb0.sp + 0x70f0#64) .full (s4.v26) ∗
  ptsToU128 (rb0.sp + 0x7100#64) .full (s4.v27) ∗ ptsToU128 (rb0.sp + 0x7110#64) .full (s4.v28) ∗ ptsToU128 (rb0.sp + 0x7120#64) .full (s4.v29) ∗
  ptsToU128 (rb0.sp + 0x7130#64) .full (s4.v30) ∗ ptsToU128 (rb0.sp + 0x7140#64) .full (s4.v31) ∗ ptsToU128 (rb0.sp + 0x90#64) .full (rb0.simd.v7) ∗
  ptsToU128 (rb0.sp + 0x990#64) .full (dup8x16 20159#16) ∗ ptsToU128 (rb0.sp + 0x9a0#64) .full (s2.v25) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s2.v17) ∗
  ptsToU128 (rb0.sp + 0x9c0#64) .full (s2.v16) ∗ ptsToU128 (rb0.sp + 0x9d0#64) .full (s2.v24) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗
  ptsToU128 (rb0.sp + 0x9f0#64) .full (s2.v19)

private def midMem6 (rb0 : MachineRegs) (s2 s6 : Vec32) : SepProp :=
  ptsToU128 (rb0.sp + 0x6f50#64) .full (s6.v00) ∗ ptsToU128 (rb0.sp + 0x6f60#64) .full (s6.v01) ∗ ptsToU128 (rb0.sp + 0x6f70#64) .full (s6.v02) ∗
  ptsToU128 (rb0.sp + 0x6f80#64) .full (s6.v03) ∗ ptsToU128 (rb0.sp + 0x6f90#64) .full (s6.v04) ∗ ptsToU128 (rb0.sp + 0x6fa0#64) .full (s6.v05) ∗
  ptsToU128 (rb0.sp + 0x6fb0#64) .full (s6.v06) ∗ ptsToU128 (rb0.sp + 0x6fc0#64) .full (s6.v07) ∗ ptsToU128 (rb0.sp + 0x6fd0#64) .full (s6.v08) ∗
  ptsToU128 (rb0.sp + 0x6fe0#64) .full (s6.v09) ∗ ptsToU128 (rb0.sp + 0x6ff0#64) .full (s6.v10) ∗ ptsToU128 (rb0.sp + 0x7000#64) .full (s6.v11) ∗
  ptsToU128 (rb0.sp + 0x7010#64) .full (s6.v12) ∗ ptsToU128 (rb0.sp + 0x7020#64) .full (s6.v13) ∗ ptsToU128 (rb0.sp + 0x7030#64) .full (s6.v14) ∗
  ptsToU128 (rb0.sp + 0x7040#64) .full (s6.v15) ∗ ptsToU128 (rb0.sp + 0x7050#64) .full (s6.v16) ∗ ptsToU128 (rb0.sp + 0x7060#64) .full (s6.v17) ∗
  ptsToU128 (rb0.sp + 0x7070#64) .full (s6.v18) ∗ ptsToU128 (rb0.sp + 0x7080#64) .full (s6.v19) ∗ ptsToU128 (rb0.sp + 0x7090#64) .full (s6.v20) ∗
  ptsToU128 (rb0.sp + 0x70a0#64) .full (s6.v21) ∗ ptsToU128 (rb0.sp + 0x70b0#64) .full (s6.v22) ∗ ptsToU128 (rb0.sp + 0x70c0#64) .full (s6.v23) ∗
  ptsToU128 (rb0.sp + 0x70d0#64) .full (s6.v24) ∗ ptsToU128 (rb0.sp + 0x70e0#64) .full (s6.v25) ∗ ptsToU128 (rb0.sp + 0x70f0#64) .full (s6.v26) ∗
  ptsToU128 (rb0.sp + 0x7100#64) .full (s6.v27) ∗ ptsToU128 (rb0.sp + 0x7110#64) .full (s6.v28) ∗ ptsToU128 (rb0.sp + 0x7120#64) .full (s6.v29) ∗
  ptsToU128 (rb0.sp + 0x7130#64) .full (s6.v30) ∗ ptsToU128 (rb0.sp + 0x7140#64) .full (s6.v31) ∗ ptsToU128 (rb0.sp + 0x90#64) .full (rb0.simd.v7) ∗
  ptsToU128 (rb0.sp + 0x990#64) .full (dup8x16 20159#16) ∗ ptsToU128 (rb0.sp + 0x9a0#64) .full (s2.v25) ∗ ptsToU128 (rb0.sp + 0x9b0#64) .full (s2.v17) ∗
  ptsToU128 (rb0.sp + 0x9c0#64) .full (s2.v16) ∗ ptsToU128 (rb0.sp + 0x9d0#64) .full (s2.v24) ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗
  ptsToU128 (rb0.sp + 0x9f0#64) .full (s2.v19)

private def midMem6Dropped (rb0 : MachineRegs) (s6 : Vec32) : SepProp :=
  ptsToU128 (rb0.sp + 0x6f50#64) .full (s6.v00) ∗ ptsToU128 (rb0.sp + 0x6f60#64) .full (s6.v01) ∗ ptsToU128 (rb0.sp + 0x6f70#64) .full (s6.v02) ∗
  ptsToU128 (rb0.sp + 0x6f80#64) .full (s6.v03) ∗ ptsToU128 (rb0.sp + 0x6f90#64) .full (s6.v04) ∗ ptsToU128 (rb0.sp + 0x6fa0#64) .full (s6.v05) ∗
  ptsToU128 (rb0.sp + 0x6fb0#64) .full (s6.v06) ∗ ptsToU128 (rb0.sp + 0x6fc0#64) .full (s6.v07) ∗ ptsToU128 (rb0.sp + 0x6fd0#64) .full (s6.v08) ∗
  ptsToU128 (rb0.sp + 0x6fe0#64) .full (s6.v09) ∗ ptsToU128 (rb0.sp + 0x6ff0#64) .full (s6.v10) ∗ ptsToU128 (rb0.sp + 0x7000#64) .full (s6.v11) ∗
  ptsToU128 (rb0.sp + 0x7010#64) .full (s6.v12) ∗ ptsToU128 (rb0.sp + 0x7020#64) .full (s6.v13) ∗ ptsToU128 (rb0.sp + 0x7030#64) .full (s6.v14) ∗
  ptsToU128 (rb0.sp + 0x7040#64) .full (s6.v15) ∗ ptsToU128 (rb0.sp + 0x7050#64) .full (s6.v16) ∗ ptsToU128 (rb0.sp + 0x7060#64) .full (s6.v17) ∗
  ptsToU128 (rb0.sp + 0x7070#64) .full (s6.v18) ∗ ptsToU128 (rb0.sp + 0x7080#64) .full (s6.v19) ∗ ptsToU128 (rb0.sp + 0x7090#64) .full (s6.v20) ∗
  ptsToU128 (rb0.sp + 0x70a0#64) .full (s6.v21) ∗ ptsToU128 (rb0.sp + 0x70b0#64) .full (s6.v22) ∗ ptsToU128 (rb0.sp + 0x70c0#64) .full (s6.v23) ∗
  ptsToU128 (rb0.sp + 0x70d0#64) .full (s6.v24) ∗ ptsToU128 (rb0.sp + 0x70e0#64) .full (s6.v25) ∗ ptsToU128 (rb0.sp + 0x70f0#64) .full (s6.v26) ∗
  ptsToU128 (rb0.sp + 0x7100#64) .full (s6.v27) ∗ ptsToU128 (rb0.sp + 0x7110#64) .full (s6.v28) ∗ ptsToU128 (rb0.sp + 0x7120#64) .full (s6.v29) ∗
  ptsToU128 (rb0.sp + 0x7130#64) .full (s6.v30) ∗ ptsToU128 (rb0.sp + 0x7140#64) .full (s6.v31) ∗ ptsToU128 (rb0.sp + 0x90#64) .full (rb0.simd.v7) ∗
  ptsToU128 (rb0.sp + 0x990#64) .full (dup8x16 20159#16) ∗ ptsToUninit (rb0.sp + 0x9a0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9b0#64) 16 ∗
  ptsToUninit (rb0.sp + 0x9c0#64) 16 ∗ ptsToUninit (rb0.sp + 0x9d0#64) 16 ∗ ptsToU128 (rb0.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗
  ptsToUninit (rb0.sp + 0x9f0#64) 16

private theorem midMem6_bupd (rb0 : MachineRegs) (s2 s6 : Vec32) :
    midMem6 rb0 s2 s6 ⊢ |==> midMem6Dropped rb0 s6 := by
  dsimp only [midMem6, midMem6Dropped]
  exact bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (Carbon.bupd_intro _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (u128_to_uninit _ _) (bupd_pair (Carbon.bupd_intro _) (u128_to_uninit _ _)))))))))))))))))))))))))))))))))))))))

private theorem generalize_dead_segD {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv4 dv5 dv8 dv9 dv10 dv11 dv12 dv13 dv14 dv17 dv20 dv28 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1, v2, v3, v4 := dv4, v5 := dv5, v6, v7, v8 := dv8, v9 := dv9, v10 := dv10,
                                 v11 := dv11, v12 := dv12, v13 := dv13, v14 := dv14, v15, v16, v17 := dv17, v18, v19, v20 := dv20, v21,
                                 v22, v23, v24, v25, v26, v27, v28 := dv28, v29, v30, v31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v4 v5 v8 v9 v10 v11 v12 v13 v14 v17 v20 v28

set_option maxHeartbeats 400000 in
private theorem segD_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (rb0 rb : MachineRegs) (s1 s2 s3 s4 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs2 : stage16Vec32 s1 = s2) (hs3 : stage32Vec32 s2 = s3) (hs4 : stage64Vec32 s3 = s4)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : Dec1VUnrolledRegsPreserved rb0 rb)
    (hx0 : rb.x0 = rb0.sp + 0x38e0#64) (hx1 : rb.x1 = rb0.sp + 0x6f50#64)
    (hx2 : rb.x2 = 0x200#64) (hx8 : rb.x8 = 0x34d5#64)
    (hx9 : rb.x9 = 0x23d#64) (hx19 : rb.x19 = rb0.sp + 0x38e0#64)
    (hv0 : rb.simd.v0 = s2.v19) (hv2 : rb.simd.v2 = dup8x16 1024#16)
    (hv3 : rb.simd.v3 = simdAdd8h (s2.v22) (s2.v18)) (hv4 : rb.simd.v4 = dup8x16 1422#16)
    (hv5 : rb.simd.v5 = dup8x16 20159#16) (hv6 : rb.simd.v6 = s2.v18)
    (hv7 : rb.simd.v7 = s2.v22) (hv9 : rb.simd.v9 = simdSqdmulh8h (simdMul8h (simdSub8h (s2.v21) (s2.v17)) (dup8x16 53134#16)) (dup8x16 3329#16))
    (hv11 : rb.simd.v11 = simdSshr8h (simdSqdmulh8h (simdSub8h (s2.v21) (s2.v17)) (dup8x16 1422#16)) 1) (hv12 : rb.simd.v12 = dup8x16 62207#16)
    (hv15 : rb.simd.v15 = dup8x16 3329#16) (hv16 : rb.simd.v16 = simdAdd8h (s2.v23) (s2.v19))
    (hv17 : rb.simd.v17 = s2.v27) (hv18 : rb.simd.v18 = s2.v26)
    (hv19 : rb.simd.v19 = s2.v23) (hv20 : rb.simd.v20 = s2.v28)
    (hv21 : rb.simd.v21 = simdAdd8h (s1.v31) (s1.v29)) (hv22 : rb.simd.v22 = simdSqdmulh8h (simdSub8h (s1.v30) (s1.v28)) (dup8x16 65365#16))
    (hv23 : rb.simd.v23 = simdSshr8h (simdSqdmulh8h (simdSub8h (s1.v31) (s1.v29)) (dup8x16 65365#16)) 1) (hv24 : rb.simd.v24 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s1.v31) (s1.v29)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (hv25 : rb.simd.v25 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (s1.v31) (s1.v29)) (dup8x16 44629#16)) (dup8x16 3329#16)) 1) (hv27 : rb.simd.v27 = s3.v17)
    (hv28 : rb.simd.v28 = dup8x16 53134#16) (hv29 : rb.simd.v29 = simdSqdmulh8h (simdMul8h (simdSub8h (s1.v30) (s1.v28)) (dup8x16 44629#16)) (dup8x16 3329#16))
    (hv31 : rb.simd.v31 = simdSqdmulh8h (simdAdd8h (s2.v22) (s2.v18)) (dup8x16 20159#16))
    (hnext : ∀ rb', Dec1VUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb0.sp + 0x38e0#64 → rb'.x1 = rb0.sp + 0x6f50#64 →
      rb'.x2 = 0x200#64 → rb'.x8 = 0x7b0a#64 →
      rb'.x9 = 0x23d#64 → rb'.x19 = rb0.sp + 0x38e0#64 →
      rb'.simd.v0 = dup8x16 65177#16 → rb'.simd.v1 = dup8x16 14745#16 →
      rb'.simd.v2 = simdAdd8h (s3.v26) (s3.v18) → rb'.simd.v3 = simdAdd8h (s3.v27) (s3.v19) →
      rb'.simd.v6 = simdAdd8h (s3.v29) (s3.v21) → rb'.simd.v7 = simdAdd8h (s3.v28) (s3.v20) →
      rb'.simd.v15 = dup8x16 3329#16 → rb'.simd.v16 = simdSub8h (s3.v27) (s3.v19) →
      rb'.simd.v18 = simdSqdmulh8h (simdMul8h (simdSub8h (s3.v26) (s3.v18)) (dup8x16 14745#16)) (dup8x16 3329#16) → rb'.simd.v19 = s4.v25 →
      rb'.simd.v21 = simdSshr8h (simdSqdmulh8h (simdSub8h (s3.v26) (s3.v18)) (dup8x16 65177#16)) 1 → rb'.simd.v22 = s3.v20 →
      rb'.simd.v23 = s3.v29 → rb'.simd.v24 = s3.v28 →
      rb'.simd.v25 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s3.v26) (s3.v18)) (dup8x16 20159#16)) (dup8x16 1024#16) → rb'.simd.v26 = s3.v21 →
      rb'.simd.v27 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s3.v27) (s3.v19)) (dup8x16 20159#16)) (dup8x16 1024#16) → rb'.simd.v29 = dup8x16 1024#16 →
      rb'.simd.v30 = dup8x16 62207#16 → rb'.simd.v31 = dup8x16 20159#16 →
      Reaches onExit (plCode.atomAddr segDAtom.id + 0x49c#64)
        (CodeAtomLoaded segDAtom plCode ∗ regsOwn rb' ∗ (midMem4 rb0 s2 s3 s4) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segDAtom.id)
      (CodeAtomLoaded segDAtom plCode ∗ regsOwn rb ∗ (midMemMid rb0 s1 s2 s3) ∗ R) post := by
  dsimp only [midMemMid]
  simp only [Dec1VUnrolledRegsPreserved] at hpres
  rcases hpres with ⟨hpx3, hpx4, hpx5, hpx6, hpx7, hpx10, hpx11, hpx12, hpx13, hpx14, hpx15, hpx16, hpx17, hpx18, hpx20, hpx21, hpx22, hpx23, hpx24, hpx25, hpx26, hpx27, hpx28, hpx29, hpx30, hpsp⟩
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at _hsp0 hpsp hpx3 hpx4 hpx5 hpx6 hpx7 hpx10 hpx11 hpx12 hpx13 hpx14 hpx15 hpx16 hpx17 hpx18 hpx20 hpx21 hpx22 hpx23 hpx24 hpx25 hpx26 hpx27 hpx28 hpx29 hpx30 hx0 hx1 hx2 hx8 hx9 hx19 hv0 hv2 hv3 hv4 hv5 hv6 hv7 hv9 hv11 hv12 hv15 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23 hv24 hv25 hv27 hv28 hv29 hv31 ⊢
  subst rsp; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx15; subst rx16; subst rx17; subst rx18; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx25; subst rx26; subst rx27; subst rx28; subst rx29; subst rx30; subst rx0; subst rx1; subst rx2; subst rx8; subst rx9; subst rx19; subst rv0; subst rv2; subst rv3; subst rv4; subst rv5; subst rv6; subst rv7; subst rv9; subst rv11; subst rv12; subst rv15; subst rv16; subst rv17; subst rv18; subst rv19; subst rv20; subst rv21; subst rv22; subst rv23; subst rv24; subst rv25; subst rv27; subst rv28; subst rv29; subst rv31
  rw [(BitVec.add_zero (plCode.atomAddr segDAtom.id)).symm]
  sym_inv_seg segDAtom segDAtom_len segDAtom_norel segDAtom_align to 0x49c
  refine generalize_dead_segD fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    bv_movw_truncate16, bv_ofNat64_truncate16, simdBarrett8h_eq_mla, invMont_k02, invMont_k03, invMont_k04,
    invMont_k05, invMont_k08, fold_s2_29 hs2, fold_s2_30 hs2, fold_s2_31 hs2, fold_s3_18 hs3,
    fold_s3_19 hs3, fold_s3_21 hs3, fold_s3_22 hs3, fold_s3_23 hs3, fold_s3_24 hs3, fold_s3_25 hs3,
    fold_s3_26 hs3, fold_s3_27 hs3, fold_s3_28 hs3, fold_s3_29 hs3, fold_s3_30 hs3, fold_s3_31 hs3,
    fold_s4_00 hs4, fold_s4_01 hs4, fold_s4_02 hs4, fold_s4_03 hs4, fold_s4_04 hs4, fold_s4_05 hs4,
    fold_s4_06 hs4, fold_s4_07 hs4, fold_s4_08 hs4, fold_s4_09 hs4, fold_s4_10 hs4, fold_s4_11 hs4,
    fold_s4_12 hs4, fold_s4_13 hs4, fold_s4_14 hs4, fold_s4_15 hs4, fold_s4_16 hs4, fold_s4_17 hs4,
    fold_s4_24 hs4, fold_s4_25 hs4
  ]
  refine apply_seg_hnext (MR2 := (midMem4 rb0 s2 s3 s4) ∗ R)
    (by dsimp only [midMem4, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [Dec1VUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem generalize_dead_segE {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dv5 dv8 dv9 dv10 dv11 dv12 dv13 dv14 dv26 dv27 dv28 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0, v1, v2, v3, v4, v5 := dv5, v6, v7, v8 := dv8, v9 := dv9, v10 := dv10,
                                 v11 := dv11, v12 := dv12, v13 := dv13, v14 := dv14, v15, v16, v17, v18, v19, v20, v21,
                                 v22, v23, v24, v25, v26 := dv26, v27 := dv27, v28 := dv28, v29, v30, v31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr v5 v8 v9 v10 v11 v12 v13 v14 v26 v27 v28

set_option maxHeartbeats 400000 in
private theorem segE_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (rb0 rb : MachineRegs) (s2 s3 s4 s5 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs4 : stage64Vec32 s3 = s4) (hs5 : stage128Vec32 s4 = s5)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : Dec1VUnrolledRegsPreserved rb0 rb)
    (hx0 : rb.x0 = rb0.sp + 0x38e0#64) (hx1 : rb.x1 = rb0.sp + 0x6f50#64)
    (hx2 : rb.x2 = 0x200#64) (hx8 : rb.x8 = 0x7b0a#64)
    (hx9 : rb.x9 = 0x23d#64) (hx19 : rb.x19 = rb0.sp + 0x38e0#64)
    (hv0 : rb.simd.v0 = dup8x16 65177#16) (hv1 : rb.simd.v1 = dup8x16 14745#16)
    (hv2 : rb.simd.v2 = simdAdd8h (s3.v26) (s3.v18)) (hv3 : rb.simd.v3 = simdAdd8h (s3.v27) (s3.v19))
    (hv6 : rb.simd.v6 = simdAdd8h (s3.v29) (s3.v21)) (hv7 : rb.simd.v7 = simdAdd8h (s3.v28) (s3.v20))
    (hv15 : rb.simd.v15 = dup8x16 3329#16) (hv16 : rb.simd.v16 = simdSub8h (s3.v27) (s3.v19))
    (hv18 : rb.simd.v18 = simdSqdmulh8h (simdMul8h (simdSub8h (s3.v26) (s3.v18)) (dup8x16 14745#16)) (dup8x16 3329#16)) (hv19 : rb.simd.v19 = s4.v25)
    (hv21 : rb.simd.v21 = simdSshr8h (simdSqdmulh8h (simdSub8h (s3.v26) (s3.v18)) (dup8x16 65177#16)) 1) (hv22 : rb.simd.v22 = s3.v20)
    (hv23 : rb.simd.v23 = s3.v29) (hv24 : rb.simd.v24 = s3.v28)
    (hv25 : rb.simd.v25 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s3.v26) (s3.v18)) (dup8x16 20159#16)) (dup8x16 1024#16)) (hv26 : rb.simd.v26 = s3.v21)
    (hv27 : rb.simd.v27 = simdAdd8h (simdSqdmulh8h (simdAdd8h (s3.v27) (s3.v19)) (dup8x16 20159#16)) (dup8x16 1024#16)) (hv29 : rb.simd.v29 = dup8x16 1024#16)
    (hv30 : rb.simd.v30 = dup8x16 62207#16) (hv31 : rb.simd.v31 = dup8x16 20159#16)
    (hnext : ∀ rb', Dec1VUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb0.sp + 0x38e0#64 → rb'.x1 = rb0.sp + 0x6f50#64 →
      rb'.x2 = 0x200#64 → rb'.x8 = 0xfd0a#64 →
      rb'.x9 = 0x23d#64 → rb'.x19 = rb0.sp + 0x38e0#64 →
      rb'.simd.v0 = dup8x16 64778#16 → rb'.simd.v1 = dup8x16 31498#16 →
      rb'.simd.v2 = simdAdd8h (s4.v26) (s4.v10) → rb'.simd.v3 = simdAdd8h (s4.v27) (s4.v11) →
      rb'.simd.v4 = simdAdd8h (s4.v28) (s4.v12) → rb'.simd.v6 = simdMul8h (simdSub8h (s4.v26) (s4.v10)) (dup8x16 31498#16) →
      rb'.simd.v7 = simdSqdmulh8h (simdSub8h (s4.v26) (s4.v10)) (dup8x16 64778#16) → rb'.simd.v15 = dup8x16 3329#16 →
      rb'.simd.v16 = s5.v24 → rb'.simd.v17 = s5.v25 →
      rb'.simd.v18 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v26) (s4.v10)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 → rb'.simd.v19 = simdSub8h (s4.v27) (s4.v11) →
      rb'.simd.v20 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v27) (s4.v11)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 → rb'.simd.v21 = simdMul8h (simdSub8h (s4.v27) (s4.v11)) (dup8x16 31498#16) →
      rb'.simd.v22 = s4.v12 → rb'.simd.v23 = s4.v29 →
      rb'.simd.v24 = s4.v28 → rb'.simd.v25 = s4.v13 →
      rb'.simd.v29 = dup8x16 1024#16 → rb'.simd.v30 = dup8x16 62207#16 →
      rb'.simd.v31 = dup8x16 20159#16 →
      Reaches onExit (plCode.atomAddr segEAtom.id + 0x40c#64)
        (CodeAtomLoaded segEAtom plCode ∗ regsOwn rb' ∗ (midMem5 rb0 s2 s4 s5) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segEAtom.id)
      (CodeAtomLoaded segEAtom plCode ∗ regsOwn rb ∗ (midMem4 rb0 s2 s3 s4) ∗ R) post := by
  dsimp only [midMem4]
  simp only [Dec1VUnrolledRegsPreserved] at hpres
  rcases hpres with ⟨hpx3, hpx4, hpx5, hpx6, hpx7, hpx10, hpx11, hpx12, hpx13, hpx14, hpx15, hpx16, hpx17, hpx18, hpx20, hpx21, hpx22, hpx23, hpx24, hpx25, hpx26, hpx27, hpx28, hpx29, hpx30, hpsp⟩
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at _hsp0 hpsp hpx3 hpx4 hpx5 hpx6 hpx7 hpx10 hpx11 hpx12 hpx13 hpx14 hpx15 hpx16 hpx17 hpx18 hpx20 hpx21 hpx22 hpx23 hpx24 hpx25 hpx26 hpx27 hpx28 hpx29 hpx30 hx0 hx1 hx2 hx8 hx9 hx19 hv0 hv1 hv2 hv3 hv6 hv7 hv15 hv16 hv18 hv19 hv21 hv22 hv23 hv24 hv25 hv26 hv27 hv29 hv30 hv31 ⊢
  subst rsp; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx15; subst rx16; subst rx17; subst rx18; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx25; subst rx26; subst rx27; subst rx28; subst rx29; subst rx30; subst rx0; subst rx1; subst rx2; subst rx8; subst rx9; subst rx19; subst rv0; subst rv1; subst rv2; subst rv3; subst rv6; subst rv7; subst rv15; subst rv16; subst rv18; subst rv19; subst rv21; subst rv22; subst rv23; subst rv24; subst rv25; subst rv26; subst rv27; subst rv29; subst rv30; subst rv31
  rw [(BitVec.add_zero (plCode.atomAddr segEAtom.id)).symm]
  sym_inv_seg segEAtom segEAtom_len segEAtom_norel segEAtom_align to 0x40c
  refine generalize_dead_segE fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    bv_movw_truncate16, bv_ofNat64_truncate16, simdBarrett8h_eq_mla, invMont_k01, invMont_k02, fold_s4_18 hs4,
    fold_s4_19 hs4, fold_s4_20 hs4, fold_s4_21 hs4, fold_s4_22 hs4, fold_s4_23 hs4, fold_s4_26 hs4,
    fold_s4_27 hs4, fold_s4_28 hs4, fold_s4_29 hs4, fold_s4_30 hs4, fold_s4_31 hs4, fold_s5_00 hs5,
    fold_s5_01 hs5, fold_s5_02 hs5, fold_s5_03 hs5, fold_s5_04 hs5, fold_s5_05 hs5, fold_s5_06 hs5,
    fold_s5_07 hs5, fold_s5_08 hs5, fold_s5_09 hs5, fold_s5_16 hs5, fold_s5_17 hs5, fold_s5_18 hs5,
    fold_s5_19 hs5, fold_s5_20 hs5, fold_s5_21 hs5, fold_s5_22 hs5, fold_s5_23 hs5, fold_s5_24 hs5,
    fold_s5_25 hs5
  ]
  refine apply_seg_hnext (MR2 := (midMem5 rb0 s2 s4 s5) ∗ R)
    (by dsimp only [midMem5, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [Dec1VUnrolledRegsPreserved]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem generalize_dead_segF {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {MR : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (pstate' : Arm64.PState) (fpsr' : BitVec 32) (dx8 dx9 : BitVec 64) (dv0 dv1 dv2 dv3 dv4 dv5 dv6 dv7 dv8 dv9 dv10 dv11 dv12 dv13 dv14 dv15 dv16 dv17 dv18 dv19 dv20 dv21 dv22 dv23 dv24 dv25 dv26 dv27 dv28 dv29 dv30 dv31 : BitVec 128),
      Reaches onExit pc
        (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8 := dx8, x9 := dx9, x10, x11,
                       x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
                       x24, x25, x26, x27, x28, x29, x30, sp, pstate := pstate', fpsr := fpsr',
                       simd := { v0 := dv0, v1 := dv1, v2 := dv2, v3 := dv3, v4 := dv4, v5 := dv5, v6 := dv6, v7 := dv7, v8 := dv8, v9 := dv9, v10 := dv10,
                                 v11 := dv11, v12 := dv12, v13 := dv13, v14 := dv14, v15 := dv15, v16 := dv16, v17 := dv17, v18 := dv18, v19 := dv19, v20 := dv20, v21 := dv21,
                                 v22 := dv22, v23 := dv23, v24 := dv24, v25 := dv25, v26 := dv26, v27 := dv27, v28 := dv28, v29 := dv29, v30 := dv30, v31 := dv31 } } ∗ MR) post) :
    Reaches onExit pc
      (C ∗ regsOwn { x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
                     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
                     sp, pstate, fpsr,
                     simd := { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
                               v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31 } } ∗ MR) post :=
  h pstate fpsr x8 x9 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31

set_option maxHeartbeats 400000 in
private theorem segF_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (rb0 rb : MachineRegs) (s2 s4 s5 s6 : Vec32)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hs5 : stage128Vec32 s4 = s5) (hs6 : barrettVec32 s5 = s6)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hpres : Dec1VUnrolledRegsPreserved rb0 rb)
    (hx0 : rb.x0 = rb0.sp + 0x38e0#64) (hx1 : rb.x1 = rb0.sp + 0x6f50#64)
    (hx2 : rb.x2 = 0x200#64) (hx8 : rb.x8 = 0xfd0a#64)
    (hx9 : rb.x9 = 0x23d#64) (hx19 : rb.x19 = rb0.sp + 0x38e0#64)
    (hv0 : rb.simd.v0 = dup8x16 64778#16) (hv1 : rb.simd.v1 = dup8x16 31498#16)
    (hv2 : rb.simd.v2 = simdAdd8h (s4.v26) (s4.v10)) (hv3 : rb.simd.v3 = simdAdd8h (s4.v27) (s4.v11))
    (hv4 : rb.simd.v4 = simdAdd8h (s4.v28) (s4.v12)) (hv6 : rb.simd.v6 = simdMul8h (simdSub8h (s4.v26) (s4.v10)) (dup8x16 31498#16))
    (hv7 : rb.simd.v7 = simdSqdmulh8h (simdSub8h (s4.v26) (s4.v10)) (dup8x16 64778#16)) (hv15 : rb.simd.v15 = dup8x16 3329#16)
    (hv16 : rb.simd.v16 = s5.v24) (hv17 : rb.simd.v17 = s5.v25)
    (hv18 : rb.simd.v18 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v26) (s4.v10)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (hv19 : rb.simd.v19 = simdSub8h (s4.v27) (s4.v11))
    (hv20 : rb.simd.v20 = simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (s4.v27) (s4.v11)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (hv21 : rb.simd.v21 = simdMul8h (simdSub8h (s4.v27) (s4.v11)) (dup8x16 31498#16))
    (hv22 : rb.simd.v22 = s4.v12) (hv23 : rb.simd.v23 = s4.v29)
    (hv24 : rb.simd.v24 = s4.v28) (hv25 : rb.simd.v25 = s4.v13)
    (hv29 : rb.simd.v29 = dup8x16 1024#16) (hv30 : rb.simd.v30 = dup8x16 62207#16)
    (hv31 : rb.simd.v31 = dup8x16 20159#16)
    (hnext : ∀ rb', Dec1VUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb0.sp + 0x38e0#64 → rb'.x1 = rb0.sp + 0x6f50#64 →
      rb'.x2 = 0x200#64 → rb'.x19 = rb0.sp + 0x38e0#64 →
      Reaches onExit (plCode.atomAddr segFAtom.id + 0x434#64)
        (CodeAtomLoaded segFAtom plCode ∗ regsOwn rb' ∗ (midMem6 rb0 s2 s6) ∗ R) post) :
    Reaches onExit (plCode.atomAddr segFAtom.id)
      (CodeAtomLoaded segFAtom plCode ∗ regsOwn rb ∗ (midMem5 rb0 s2 s4 s5) ∗ R) post := by
  dsimp only [midMem5]
  simp only [Dec1VUnrolledRegsPreserved] at hpres
  rcases hpres with ⟨hpx3, hpx4, hpx5, hpx6, hpx7, hpx10, hpx11, hpx12, hpx13, hpx14, hpx15, hpx16, hpx17, hpx18, hpx20, hpx21, hpx22, hpx23, hpx24, hpx25, hpx26, hpx27, hpx28, hpx29, hpx30, hpsp⟩
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at _hsp0 hpsp hpx3 hpx4 hpx5 hpx6 hpx7 hpx10 hpx11 hpx12 hpx13 hpx14 hpx15 hpx16 hpx17 hpx18 hpx20 hpx21 hpx22 hpx23 hpx24 hpx25 hpx26 hpx27 hpx28 hpx29 hpx30 hx0 hx1 hx2 hx8 hx9 hx19 hv0 hv1 hv2 hv3 hv4 hv6 hv7 hv15 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23 hv24 hv25 hv29 hv30 hv31 ⊢
  subst rsp; subst rx3; subst rx4; subst rx5; subst rx6; subst rx7; subst rx10; subst rx11; subst rx12; subst rx13; subst rx14; subst rx15; subst rx16; subst rx17; subst rx18; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24; subst rx25; subst rx26; subst rx27; subst rx28; subst rx29; subst rx30; subst rx0; subst rx1; subst rx2; subst rx8; subst rx9; subst rx19; subst rv0; subst rv1; subst rv2; subst rv3; subst rv4; subst rv6; subst rv7; subst rv15; subst rv16; subst rv17; subst rv18; subst rv19; subst rv20; subst rv21; subst rv22; subst rv23; subst rv24; subst rv25; subst rv29; subst rv30; subst rv31
  rw [(BitVec.add_zero (plCode.atomAddr segFAtom.id)).symm]
  sym_inv_seg segFAtom segFAtom_len segFAtom_norel segFAtom_align to 0x434
  refine generalize_dead_segF fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp_inv_lets [
    simdBarrett8h_eq_mla, invMont_k01, fold_s5_10 hs5, fold_s5_11 hs5, fold_s5_12 hs5, fold_s5_13 hs5,
    fold_s5_14 hs5, fold_s5_15 hs5, fold_s5_26 hs5, fold_s5_27 hs5, fold_s5_28 hs5, fold_s5_29 hs5,
    fold_s5_30 hs5, fold_s5_31 hs5, fold_s6_00 hs6, fold_s6_01 hs6, fold_s6_02 hs6, fold_s6_03 hs6,
    fold_s6_04 hs6, fold_s6_05 hs6, fold_s6_06 hs6, fold_s6_07 hs6, fold_s6_08 hs6, fold_s6_09 hs6,
    fold_s6_10 hs6, fold_s6_11 hs6, fold_s6_12 hs6, fold_s6_13 hs6, fold_s6_14 hs6, fold_s6_15 hs6,
    fold_s6_16 hs6, fold_s6_17 hs6, fold_s6_18 hs6, fold_s6_19 hs6, fold_s6_20 hs6, fold_s6_21 hs6,
    fold_s6_22 hs6, fold_s6_23 hs6, fold_s6_24 hs6, fold_s6_25 hs6, fold_s6_26 hs6, fold_s6_27 hs6,
    fold_s6_28 hs6, fold_s6_29 hs6, fold_s6_30 hs6, fold_s6_31 hs6
  ]
  refine apply_seg_hnext (MR2 := (midMem6 rb0 s2 s6) ∗ R)
    (by dsimp only [midMem6, ptsToU128]; sep_perm) ?_
  exact hnext _ (by simp [Dec1VUnrolledRegsPreserved]) rfl rfl rfl rfl

/-- Full 1561-instruction unrolled `InvNTT` (`len = 8..128 + Barrett`) specification
    at `kyberDecapsNeonAtom +0x1f98..+0x37fc` on arbitrary `s0 : Vec32`. -/
theorem dec1VUnrolledVec32_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (s0 : Vec32) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hnext : ∀ rb', Dec1VUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb.sp + 0x38e0#64 →
      rb'.x1 = rb.sp + 0x6f50#64 →
      rb'.x2 = 0x200#64 →
      rb'.x19 = rb.sp + 0x38e0#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x37fc#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          vec32Slots (rb.sp + 0x6f50#64) .full (invUnrolledVec32 s0) ∗
          ptsToU128 (rb.sp + 0x90#64) .full rb.simd.v7 ∗ ptsToU128 (rb.sp + 0x990#64) .full (dup8x16 20159#16) ∗ uninitSlots rb.sp 0x9a0 16 4 ∗ ptsToU128 (rb.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗ ptsToUninit (rb.sp + 0x9f0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f98#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        vec32Slots (rb.sp + 0x6f50#64) .full s0 ∗
        ptsToUninit (rb.sp + 0x90#64) 16 ∗ uninitSlots rb.sp 0x990 16 7 ∗ R) post := by
  let s1 := stage8Vec32 s0
  let s2 := stage16Vec32 s1
  let s3 := stage32Vec32 s2
  let s4 := stage64Vec32 s3
  let s5 := stage128Vec32 s4
  let s6 := barrettVec32 s5
  have hs6_eq : invUnrolledVec32 s0 = s6 := rfl
  refine dec1VUnrolledHalf1_spec onExit pl rb s0 s1 s2 s3 R post rfl rfl rfl hsp
    (fun rb3 hpres3 hx3_0 hx3_1 hx3_2 hx3_8 hx3_9 hx3_19 hv3_0 hv3_2 hv3_3 hv3_4 hv3_5 hv3_6 hv3_7 hv3_9 hv3_11 hv3_12 hv3_15 hv3_16 hv3_17 hv3_18 hv3_19 hv3_20 hv3_21 hv3_22 hv3_23 hv3_24 hv3_25 hv3_27 hv3_28 hv3_29 hv3_31 => ?_)
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segDAtom.bytes)
    (idx := 4223) (start := 0x2b20) (len := 0x49c) (endOff := 0x2fbc)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl3 hback3 => ?_)
  have hsub3 : subAtom 4223 segDAtom.bytes = segDAtom := rfl
  rw [hsub3] at hback3 ⊢
  rw [sepConj_assoc (regsOwn rb3), sepConj_assoc (midMemMid rb s1 s2 s3)]
  refine segD_spec onExit pl3 rb rb3 s1 s2 s3 s4 _ post rfl rfl rfl hsp hpres3 hx3_0 hx3_1 hx3_2 hx3_8 hx3_9 hx3_19 hv3_0 hv3_2 hv3_3 hv3_4 hv3_5 hv3_6 hv3_7 hv3_9 hv3_11 hv3_12 hv3_15 hv3_16 hv3_17 hv3_18 hv3_19 hv3_20 hv3_21 hv3_22 hv3_23 hv3_24 hv3_25 hv3_27 hv3_28 hv3_29 hv3_31
    (fun rb4 hpres34 hx4_0 hx4_1 hx4_2 hx4_8 hx4_9 hx4_19 hv4_0 hv4_1 hv4_2 hv4_3 hv4_6 hv4_7 hv4_15 hv4_16 hv4_18 hv4_19 hv4_21 hv4_22 hv4_23 hv4_24 hv4_25 hv4_26 hv4_27 hv4_29 hv4_30 hv4_31 => ?_)
  have hpres4 := Dec1VUnrolledRegsPreserved_trans hpres3 hpres34
  rw [← sepConj_assoc (midMem4 rb s2 s3 s4), ← sepConj_assoc (regsOwn rb4)]
  refine hback3 _ ?_
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segEAtom.bytes)
    (idx := 4224) (start := 0x2fbc) (len := 0x40c) (endOff := 0x33c8)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl4 hback4 => ?_)
  have hsub4 : subAtom 4224 segEAtom.bytes = segEAtom := rfl
  rw [hsub4] at hback4 ⊢
  rw [sepConj_assoc (regsOwn rb4), sepConj_assoc (midMem4 rb s2 s3 s4)]
  refine segE_spec onExit pl4 rb rb4 s2 s3 s4 s5 _ post rfl rfl hsp hpres4 hx4_0 hx4_1 hx4_2 hx4_8 hx4_9 hx4_19 hv4_0 hv4_1 hv4_2 hv4_3 hv4_6 hv4_7 hv4_15 hv4_16 hv4_18 hv4_19 hv4_21 hv4_22 hv4_23 hv4_24 hv4_25 hv4_26 hv4_27 hv4_29 hv4_30 hv4_31
    (fun rb5 hpres45 hx5_0 hx5_1 hx5_2 hx5_8 hx5_9 hx5_19 hv5_0 hv5_1 hv5_2 hv5_3 hv5_4 hv5_6 hv5_7 hv5_15 hv5_16 hv5_17 hv5_18 hv5_19 hv5_20 hv5_21 hv5_22 hv5_23 hv5_24 hv5_25 hv5_29 hv5_30 hv5_31 => ?_)
  have hpres5 := Dec1VUnrolledRegsPreserved_trans hpres4 hpres45
  rw [← sepConj_assoc (midMem5 rb s2 s4 s5), ← sepConj_assoc (regsOwn rb5)]
  refine hback4 _ ?_
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := segFAtom.bytes)
    (idx := 4225) (start := 0x33c8) (len := 0x434) (endOff := 0x37fc)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun pl5 hback5 => ?_)
  have hsub5 : subAtom 4225 segFAtom.bytes = segFAtom := rfl
  rw [hsub5] at hback5 ⊢
  rw [sepConj_assoc (regsOwn rb5), sepConj_assoc (midMem5 rb s2 s4 s5)]
  refine segF_spec onExit pl5 rb rb5 s2 s4 s5 s6 _ post rfl rfl hsp hpres5 hx5_0 hx5_1 hx5_2 hx5_8 hx5_9 hx5_19 hv5_0 hv5_1 hv5_2 hv5_3 hv5_4 hv5_6 hv5_7 hv5_15 hv5_16 hv5_17 hv5_18 hv5_19 hv5_20 hv5_21 hv5_22 hv5_23 hv5_24 hv5_25 hv5_29 hv5_30 hv5_31
    (fun rb6 hpres56 hx6_0 hx6_1 hx6_2 hx6_19 => ?_)
  have hpres6 := Dec1VUnrolledRegsPreserved_trans hpres5 hpres56
  rw [← sepConj_assoc (midMem6 rb s2 s6), ← sepConj_assoc (regsOwn rb6)]
  refine hback5 _ ?_
  refine reaches_bupd_mid (midMem6_bupd rb s2 s6) ?_
  have hpost_eq : (midMem6Dropped rb s6 ∗ R) =
      (vec32Slots (rb.sp + 0x6f50#64) .full (invUnrolledVec32 s0) ∗ ptsToU128 (rb.sp + 0x90#64) .full rb.simd.v7 ∗ ptsToU128 (rb.sp + 0x990#64) .full (dup8x16 20159#16) ∗ uninitSlots rb.sp 0x9a0 16 4 ∗ ptsToU128 (rb.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗ ptsToUninit (rb.sp + 0x9f0#64) 16 ∗ R) := by
    rw [hs6_eq]
    have hv6 : vec32Slots (rb.sp + 0x6f50#64) .full s6 =
        (ptsToU128 (rb.sp + 0x6f50#64) .full s6.v00 ∗ ptsToU128 (rb.sp + 0x6f60#64) .full s6.v01 ∗ ptsToU128 (rb.sp + 0x6f70#64) .full s6.v02 ∗ ptsToU128 (rb.sp + 0x6f80#64) .full s6.v03 ∗ ptsToU128 (rb.sp + 0x6f90#64) .full s6.v04 ∗ ptsToU128 (rb.sp + 0x6fa0#64) .full s6.v05 ∗ ptsToU128 (rb.sp + 0x6fb0#64) .full s6.v06 ∗ ptsToU128 (rb.sp + 0x6fc0#64) .full s6.v07 ∗ ptsToU128 (rb.sp + 0x6fd0#64) .full s6.v08 ∗ ptsToU128 (rb.sp + 0x6fe0#64) .full s6.v09 ∗ ptsToU128 (rb.sp + 0x6ff0#64) .full s6.v10 ∗ ptsToU128 (rb.sp + 0x7000#64) .full s6.v11 ∗ ptsToU128 (rb.sp + 0x7010#64) .full s6.v12 ∗ ptsToU128 (rb.sp + 0x7020#64) .full s6.v13 ∗ ptsToU128 (rb.sp + 0x7030#64) .full s6.v14 ∗ ptsToU128 (rb.sp + 0x7040#64) .full s6.v15 ∗ ptsToU128 (rb.sp + 0x7050#64) .full s6.v16 ∗ ptsToU128 (rb.sp + 0x7060#64) .full s6.v17 ∗ ptsToU128 (rb.sp + 0x7070#64) .full s6.v18 ∗ ptsToU128 (rb.sp + 0x7080#64) .full s6.v19 ∗ ptsToU128 (rb.sp + 0x7090#64) .full s6.v20 ∗ ptsToU128 (rb.sp + 0x70a0#64) .full s6.v21 ∗ ptsToU128 (rb.sp + 0x70b0#64) .full s6.v22 ∗ ptsToU128 (rb.sp + 0x70c0#64) .full s6.v23 ∗ ptsToU128 (rb.sp + 0x70d0#64) .full s6.v24 ∗ ptsToU128 (rb.sp + 0x70e0#64) .full s6.v25 ∗ ptsToU128 (rb.sp + 0x70f0#64) .full s6.v26 ∗ ptsToU128 (rb.sp + 0x7100#64) .full s6.v27 ∗ ptsToU128 (rb.sp + 0x7110#64) .full s6.v28 ∗ ptsToU128 (rb.sp + 0x7120#64) .full s6.v29 ∗ ptsToU128 (rb.sp + 0x7130#64) .full s6.v30 ∗ ptsToU128 (rb.sp + 0x7140#64) .full s6.v31) := by
      dsimp only [vec32Slots]; simp only [BitVec.add_assoc]; rfl
    rw [hv6]
    dsimp only [vec32Slots, uninitSlots, midMem6Dropped]
    simp only [Carbon.sepConj_emp]
    sep_perm
  rw [hpost_eq]
  exact hnext rb6 hpres6 hx6_0 hx6_1 hx6_2 hx6_19

/-- `Poly16` bridge for `kyberDecapsNeonAtom +0x1f98..+0x37fc` taking the
    `len = 2, 4` output polynomial and producing `neonInvNttMontgomery16 dot`. -/
theorem dec1VUnrolled_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dot : Poly16) (hdot : dot.size = 256)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hnext : ∀ rb', Dec1VUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb.sp + 0x38e0#64 →
      rb'.x1 = rb.sp + 0x6f50#64 →
      rb'.x2 = 0x200#64 →
      rb'.x19 = rb.sp + 0x38e0#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x37fc#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots (rb.sp + 0x6f50#64) .full (neonInvNttMontgomery16 dot) ∗
          ptsToU128 (rb.sp + 0x90#64) .full rb.simd.v7 ∗ ptsToU128 (rb.sp + 0x990#64) .full (dup8x16 20159#16) ∗ uninitSlots rb.sp 0x9a0 16 4 ∗ ptsToU128 (rb.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗ ptsToUninit (rb.sp + 0x9f0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f98#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots (rb.sp + 0x6f50#64) .full
          (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
        ptsToUninit (rb.sp + 0x90#64) 16 ∗ uninitSlots rb.sp 0x990 16 7 ∗ R) post := by
  rw [polyVecSlots_eq_vec32Slots (rb.sp + 0x6f50#64) .full]
  refine dec1VUnrolledVec32_spec onExit pl (Vec32.ofPoly (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) rb R post hsp
    (fun rb' hpres hx6_0 hx6_1 hx6_2 hx6_19  => ?_)
  rw [invUnrolledVec32_ofPoly_eq hdot, ← polyVecSlots_eq_vec32Slots (rb.sp + 0x6f50#64) .full]
  exact hnext rb' hpres hx6_0 hx6_1 hx6_2 hx6_19

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2
