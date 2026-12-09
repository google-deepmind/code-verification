/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0c
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV1a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV1

/-!
# Re-Encrypt `(u', v') -> (c1', c2')` Boundary D4 -> D5 Bridge (`+0xa1dc .. +0xe544`) (`KyberDecapsUV`)

Composes `step_dec_u_rows` (`+0xa1dc..+0xbc58`), `step_decaps_c1_ser11` (`+0xbc58..+0xbfd4`),
`step_decaps_v_prep` (`+0xbfd4..+0xc5a8`), and `step_decaps_v_and_c2` (`+0xc5a8..+0xe544`)
into `step_decaps_uv_core` and `step_decaps_uv`, matching `KyberDecapsCbdE.step_decaps_cbd_e` +
`KyberDecapsCbdR.step_decaps_cbd_r` at `+0xa1dc` and `KyberDecapsGlueFin.step_decaps_finish`
at `+0xe544` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow
  ptsTo ptsTo_append ptsToUninit regsOwn sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly polyAdd polyInvNtt vecDotNtt
  bytesToPoly16 compressAndEncode decodeAndDecompress
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (compressAndEncode_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes poly16Bytes_length bytesToPoly16_poly16Bytes
  polyVecSlots ptsTo_poly16Bytes_eq_polyVecSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 (kyberE2SpillRegion)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE (DecapsULoopInitRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a (decMsgSpillBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b (merge_uninit_sp ptsTo_merge4_512)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0c (step_decaps_c1_ser11)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0 (polyBounded16_mono step_dec_u_rows)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV1a (step_decaps_v_prep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV1 (step_decaps_v_and_c2)

/-! ## 1. Pure & Stack-Partition Bridges -/

private theorem polyAdd_size (a b : Poly) : (polyAdd a b).size = 256 := by
  unfold polyAdd; exact Array.size_ofFn

private theorem sp_off_add (spF : BitVec 64) (a b c : Nat) (h : a + b = c := by rfl) :
    (spF + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = spF + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem uSpec4_getD_size (u0 u1 u2 u3 : Poly)
    (h0 : u0.size = 256) (h1 : u1.size = 256) (h2 : u2.size = 256) (h3 : u3.size = 256) :
    ∀ k < 4, (#[u0, u1, u2, u3].getD k #[]).size = 256 := by
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simpa [Array.getD]

private theorem flatMap_c1_eq (u0 u1 u2 u3 : Poly) :
    ((List.range 4).flatMap fun k => compressAndEncode 11 (#[u0, u1, u2, u3].getD k #[])) =
      compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
        compressAndEncode 11 u2 ++ compressAndEncode 11 u3 := by
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr4]; simp [List.flatMap, Array.getD, List.append_assoc]

private theorem ptsTo_c1_c2_merge (spF : BitVec 64) (u0 u1 u2 u3 vEnc : Poly) :
    let c1' := compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
      compressAndEncode 11 u2 ++ compressAndEncode 11 u3
    let c2' := compressAndEncode 5 vEnc
    (ptsTo (spF + 0x6100#64) .full c1' ∗ ptsTo (spF + 0x6680#64) .full c2') =
      ptsTo (spF + 0x6100#64) .full (c1' ++ c2') := by
  intro c1' c2'
  have hc1 : c1'.length = 1408 := by
    dsimp only [c1']
    simp [compressAndEncode_length]
  have hc2 : c2'.length = 160 := compressAndEncode_length 5 vEnc
  have hm := (ptsTo_append (addr := spF + 0x6100#64) (dq := .full) (bs1 := c1') (bs2 := c2') (by omega)).symm
  rwa [hc1, sp_off_add spF 0x6100 1408 0x6680] at hm

/-- 20-polynomial unpacked public-key layout (`16 × Âᵀ` + `4 × t̂`) at `spF + 0x10c0 .. 0x38c0`. -/
@[expose] def pkUnpacked20Slots (spF : BitVec 64) (dP : Dfrac)
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 t0 t1 t2 t3 : List (BitVec 8)) :
    SepProp :=
  ptsTo (spF + 0x10c0#64) dP a00 ∗ ptsTo (spF + 0x12c0#64) dP a01 ∗
  ptsTo (spF + 0x14c0#64) dP a02 ∗ ptsTo (spF + 0x16c0#64) dP a03 ∗
  ptsTo (spF + 0x18c0#64) dP a10 ∗ ptsTo (spF + 0x1ac0#64) dP a11 ∗
  ptsTo (spF + 0x1cc0#64) dP a12 ∗ ptsTo (spF + 0x1ec0#64) dP a13 ∗
  ptsTo (spF + 0x20c0#64) dP a20 ∗ ptsTo (spF + 0x22c0#64) dP a21 ∗
  ptsTo (spF + 0x24c0#64) dP a22 ∗ ptsTo (spF + 0x26c0#64) dP a23 ∗
  ptsTo (spF + 0x28c0#64) dP a30 ∗ ptsTo (spF + 0x2ac0#64) dP a31 ∗
  ptsTo (spF + 0x2cc0#64) dP a32 ∗ ptsTo (spF + 0x2ec0#64) dP a33 ∗
  ptsTo (spF + 0x30c0#64) dP t0 ∗ ptsTo (spF + 0x32c0#64) dP t1 ∗
  ptsTo (spF + 0x34c0#64) dP t2 ∗ ptsTo (spF + 0x36c0#64) dP t3

private theorem ptsTo_row4_split (spF : BitVec 64) (off : Nat) (dP : Dfrac)
    {p0 p1 p2 p3 : List (BitVec 8)}
    (h0 : p0.length = 512) (h1 : p1.length = 512) (h2 : p2.length = 512) (h3 : p3.length = 512) :
    ptsTo (spF + BitVec.ofNat 64 off) dP (p0 ++ p1 ++ p2 ++ p3) =
      (ptsTo (spF + BitVec.ofNat 64 off) dP p0 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 512)) dP p1 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 1024)) dP p2 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 1536)) dP p3) := by
  rw [ptsTo_append (by simp [h0, h1, h2, h3]), List.length_append, List.length_append, h0, h1, h2,
      sp_off_add spF off 1536 (off + 1536) rfl,
      ptsTo_append (by simp [h0, h1, h2]), List.length_append, h0, h1,
      sp_off_add spF off 1024 (off + 1024) rfl,
      ptsTo_append (by simp [h0, h1]), h0,
      sp_off_add spF off 512 (off + 512) rfl]
  simp only [sepConj_assoc]

/-- Splits `ptsTo (spF + 0x10c0#64) dP pkUnpackedBs` (`0x2800` B) into `pkUnpacked20Slots`. -/
theorem ptsTo_pkUnpacked20_eq (spF : BitVec 64) (dP : Dfrac)
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 t0 t1 t2 t3 : List (BitVec 8)}
    (ha0 : a00.length = 512 ∧ a01.length = 512 ∧ a02.length = 512 ∧ a03.length = 512)
    (ha1 : a10.length = 512 ∧ a11.length = 512 ∧ a12.length = 512 ∧ a13.length = 512)
    (ha2 : a20.length = 512 ∧ a21.length = 512 ∧ a22.length = 512 ∧ a23.length = 512)
    (ha3 : a30.length = 512 ∧ a31.length = 512 ∧ a32.length = 512 ∧ a33.length = 512)
    (ht : t0.length = 512 ∧ t1.length = 512 ∧ t2.length = 512 ∧ t3.length = 512) :
    ptsTo (spF + 0x10c0#64) dP
      ((a00 ++ a01 ++ a02 ++ a03) ++ (a10 ++ a11 ++ a12 ++ a13) ++
       (a20 ++ a21 ++ a22 ++ a23) ++ (a30 ++ a31 ++ a32 ++ a33) ++
       (t0 ++ t1 ++ t2 ++ t3)) =
    pkUnpacked20Slots spF dP a00 a01 a02 a03 a10 a11 a12 a13
      a20 a21 a22 a23 a30 a31 a32 a33 t0 t1 t2 t3 := by
  let r0 := a00 ++ a01 ++ a02 ++ a03; let r1 := a10 ++ a11 ++ a12 ++ a13
  let r2 := a20 ++ a21 ++ a22 ++ a23; let r3 := a30 ++ a31 ++ a32 ++ a33
  let rt := t0 ++ t1 ++ t2 ++ t3
  have hr0 : r0.length = 2048 := by dsimp [r0]; simp [ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2]
  have hr1 : r1.length = 2048 := by dsimp [r1]; simp [ha1.1, ha1.2.1, ha1.2.2.1, ha1.2.2.2]
  have hr2 : r2.length = 2048 := by dsimp [r2]; simp [ha2.1, ha2.2.1, ha2.2.2.1, ha2.2.2.2]
  have hr3 : r3.length = 2048 := by dsimp [r3]; simp [ha3.1, ha3.2.1, ha3.2.2.1, ha3.2.2.2]
  have hrt : rt.length = 2048 := by dsimp [rt]; simp [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  change ptsTo (spF + 0x10c0#64) dP (r0 ++ r1 ++ r2 ++ r3 ++ rt) = _
  rw [ptsTo_append (by simp [hr0, hr1, hr2, hr3, hrt]),
      List.length_append, List.length_append, List.length_append, hr0, hr1, hr2, hr3,
      sp_off_add spF 0x10c0 8192 0x30c0,
      ptsTo_append (by simp [hr0, hr1, hr2, hr3]),
      List.length_append, List.length_append, hr0, hr1, hr2,
      sp_off_add spF 0x10c0 6144 0x28c0,
      ptsTo_append (by simp [hr0, hr1, hr2]),
      List.length_append, hr0, hr1,
      sp_off_add spF 0x10c0 4096 0x20c0,
      ptsTo_append (by simp [hr0, hr1]), hr0,
      sp_off_add spF 0x10c0 2048 0x18c0]
  dsimp only [r0, r1, r2, r3, rt]
  rw [ptsTo_row4_split spF 0x10c0 dP ha0.1 ha0.2.1 ha0.2.2.1 ha0.2.2.2,
      ptsTo_row4_split spF 0x18c0 dP ha1.1 ha1.2.1 ha1.2.2.1 ha1.2.2.2,
      ptsTo_row4_split spF 0x20c0 dP ha2.1 ha2.2.1 ha2.2.2.1 ha2.2.2.2,
      ptsTo_row4_split spF 0x28c0 dP ha3.1 ha3.2.1 ha3.2.2.1 ha3.2.2.2,
      ptsTo_row4_split spF 0x30c0 dP ht.1 ht.2.1 ht.2.2.1 ht.2.2.2]
  dsimp only [pkUnpacked20Slots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [sepConj_assoc]

/-! ## 2. Core Re-Encrypt Composition (`step_decaps_uv_core`, `+0xa1dc .. +0xe544`) -/

section CoreCompose
attribute [local irreducible]
  BitVec.add
  Kyber1024LoadedCtx PolyVec128 polyVecSlots poly16Bytes kyberE2SpillRegion
  decMsgSpillBytes polyAdd polyInvNtt vecDotNtt bytesToPoly16
  compressAndEncode decodeAndDecompress leBytes64 leBytes128

/-- Minimal-footprint Re-Encrypt stepper (`kyberDecapsNeonAtom` `+0xa1dc .. +0xe544`):
    computes `c1' ++ c2'` (`1568` B at `spF + 0x6100`), reloads `x22 = ctPtr`, and demotes all
    consumed scratch buffers while preserving `pkUnpacked20Slots` at arbitrary fraction `dP`. -/
theorem step_decaps_uv_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (rb : MachineRegs) {spF ctPtr : BitVec 64} {dP : Dfrac}
    {a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
     a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs
     t0Bs t1Bs t2Bs t3Bs rHat0Bs rHat1Bs rHat2Bs rHat3Bs m' : List (BitVec 8)}
    {e1_0 e1_1 e1_2 e1_3 e2Poly : Poly16}
    {aTrans : Array (Array Poly)} {tHat rHat : Array Poly}
    {e1Spec0 e1Spec1 e1Spec2 e1Spec3 e2Spec : Poly}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hinit : DecapsULoopInitRegs pl spF rb)
    (hm' : m'.length = 32)
    (ha0_len : a00Bs.length = 512 ∧ a01Bs.length = 512 ∧ a02Bs.length = 512 ∧ a03Bs.length = 512)
    (ha1_len : a10Bs.length = 512 ∧ a11Bs.length = 512 ∧ a12Bs.length = 512 ∧ a13Bs.length = 512)
    (ha2_len : a20Bs.length = 512 ∧ a21Bs.length = 512 ∧ a22Bs.length = 512 ∧ a23Bs.length = 512)
    (ha3_len : a30Bs.length = 512 ∧ a31Bs.length = 512 ∧ a32Bs.length = 512 ∧ a33Bs.length = 512)
    (ht_len : t0Bs.length = 512 ∧ t1Bs.length = 512 ∧ t2Bs.length = 512 ∧ t3Bs.length = 512)
    (hr_len : rHat0Bs.length = 512 ∧ rHat1Bs.length = 512 ∧ rHat2Bs.length = 512 ∧ rHat3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a00Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a01Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a02Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a03Bs))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a10Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a11Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a12Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a13Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a20Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a21Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a22Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a23Bs))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a30Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a31Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a32Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a33Bs))
    (ht_b : PolyBounded16 4095 (bytesToPoly16 t0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 t2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t3Bs))
    (hr_b : PolyBounded16 4095 (bytesToPoly16 rHat0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 rHat1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 rHat2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 rHat3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a00Bs) ((aTrans.getD 0 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a01Bs) ((aTrans.getD 0 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a02Bs) ((aTrans.getD 0 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a03Bs) ((aTrans.getD 0 #[]).getD 3 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a10Bs) ((aTrans.getD 1 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a11Bs) ((aTrans.getD 1 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a12Bs) ((aTrans.getD 1 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a13Bs) ((aTrans.getD 1 #[]).getD 3 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a20Bs) ((aTrans.getD 2 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a21Bs) ((aTrans.getD 2 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a22Bs) ((aTrans.getD 2 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a23Bs) ((aTrans.getD 2 #[]).getD 3 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a30Bs) ((aTrans.getD 3 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a31Bs) ((aTrans.getD 3 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a32Bs) ((aTrans.getD 3 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a33Bs) ((aTrans.getD 3 #[]).getD 3 zeroPoly))
    (ht_r : PolyRepresents (bytesToPoly16 t0Bs) (tHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t1Bs) (tHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t2Bs) (tHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t3Bs) (tHat.getD 3 zeroPoly))
    (hr_r : PolyRepresents (bytesToPoly16 rHat0Bs) (rHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 rHat1Bs) (rHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 rHat2Bs) (rHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 rHat3Bs) (rHat.getD 3 zeroPoly))
    (he_b : PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧
            PolyBounded16 2 e1_2 ∧ PolyBounded16 2 e1_3 ∧ PolyBounded16 2 e2Poly)
    (he_r : PolyRepresents e1_0 e1Spec0 ∧ PolyRepresents e1_1 e1Spec1 ∧
            PolyRepresents e1_2 e1Spec2 ∧ PolyRepresents e1_3 e1Spec3 ∧
            PolyRepresents e2Poly e2Spec)
    (hcont : ∀ rbOut : MachineRegs,
      let u0 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1Spec0
      let u1 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1Spec1
      let u2 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1Spec2
      let u3 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1Spec3
      let mPoly := decodeAndDecompress 1 m'
      let vEnc := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) mPoly
      let c1' := compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
        compressAndEncode 11 u2 ++ compressAndEncode 11 u3
      let c2' := compressAndEncode 5 vEnc
      rbOut.sp = spF → rbOut.x22 = ctPtr → rbOut.x29 = spF + 0x8830#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe544#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsToUninit spF 0x80 ∗
          ptsToUninit (spF + 0x88#64) 0x28 ∗
          ptsToUninit (spF + 0x640#64) 0x3c0 ∗
          pkUnpacked20Slots spF dP a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
            a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs t0Bs t1Bs t2Bs t3Bs ∗
          ptsToUninit (spF + 0x38e0#64) 0x2820 ∗
          ptsTo (spF + 0x6100#64) .full (c1' ++ c2') ∗
          ptsToUninit (spF + 0x6750#64) 0x1ef0 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo spF .full (decMsgSpillBytes m') ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
        ptsToUninit (spF + 0x860#64) 0x1a0 ∗
        pkUnpacked20Slots spF dP a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
          a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs t0Bs t1Bs t2Bs t3Bs ∗
        ptsToUninit (spF + 0x38e0#64) 0x2820 ∗
        ptsToUninit (spF + 0x6100#64) 0x620 ∗
        ptsTo (spF + 0x6750#64) .full rHat0Bs ∗ ptsTo (spF + 0x6950#64) .full rHat1Bs ∗
        ptsTo (spF + 0x6b50#64) .full rHat2Bs ∗ ptsTo (spF + 0x6d50#64) .full rHat3Bs ∗
        polyVecSlots (spF + 0x6f50#64) .full e1_0 ∗ polyVecSlots (spF + 0x7150#64) .full e1_1 ∗
        polyVecSlots (spF + 0x7350#64) .full e1_2 ∗ polyVecSlots (spF + 0x7550#64) .full e1_3 ∗
        ptsToUninit (spF + 0x7750#64) 0x20 ∗
        ptsTo (spF + 0x7770#64) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0x7970#64) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0x7b70#64) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0x7d70#64) .full (List.replicate 512 0#8) ∗
        ptsToUninit (spF + 0x7f70#64) 0x200 ∗
        ptsToUninit (spF + 0x8170#64) 0x4d0 ∗ R) post := by
  dsimp only [pkUnpacked20Slots]
  rw [sp_uninit_split spF 0x860 16 0x190, sp_uninit_split spF 0x38e0 512 0x2620,
      sp_uninit_split spF 0x6100 0x580 160]
  -- 1. `+0xa1dc .. +0xbc58`: 4-row `u'` loop (`step_dec_u_rows`)
  let uTail : SepProp :=
    StackBelow spF 1136 ∗ ptsTo spF .full (decMsgSpillBytes m') ∗
    ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗ kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
    ptsToUninit (spF + 0x860#64) 16 ∗
    ptsTo (spF + 0x30c0#64) dP t0Bs ∗ ptsTo (spF + 0x32c0#64) dP t1Bs ∗
    ptsTo (spF + 0x34c0#64) dP t2Bs ∗ ptsTo (spF + 0x36c0#64) dP t3Bs ∗
    ptsToUninit (spF + 0x3ae0#64) 0x2620 ∗ ptsToUninit (spF + 0x6100#64) 0x580 ∗
    ptsToUninit (spF + 0x6680#64) 160 ∗ ptsToUninit (spF + 0x7750#64) 0x20 ∗
    ptsToUninit (spF + 0x7f70#64) 0x200 ∗ ptsToUninit (spF + 0x8170#64) 0x4d0 ∗ R
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [uTail]; sep_perm))
    (step_dec_u_rows (dR := .full) (dA := dP) (R := uTail) hsp_al hinit
      hr_len hr_b hr_r ha0_len ha1_len ha2_len ha3_len ha0_b ha1_b ha2_b ha3_b
      ha0_r ha1_r ha2_r ha3_r ⟨he_b.1, he_b.2.1, he_b.2.2.1, he_b.2.2.2.1⟩
      ⟨he_r.1, he_r.2.1, he_r.2.2.1, he_r.2.2.2.1⟩
      fun rb1 u0Poly u1Poly u2Poly u3Poly hsp1 hx19_1 hx29_1 hu_b hu_r => ?_)
  dsimp only [uTail]
  -- Demote `e1_0..e1_3` (`[0x6f50..0x7750)`) now that `u'` is computed
  rw [← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x6f50#64) .full e1_0,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x7150#64) .full e1_1,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x7350#64) .full e1_2,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x7550#64) .full e1_3]
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x6f50#64) .full (poly16Bytes e1_0) ∗
           ptsTo (spF + 0x7150#64) .full (poly16Bytes e1_1) ∗
           ptsTo (spF + 0x7350#64) .full (poly16Bytes e1_2) ∗
           ptsTo (spF + 0x7550#64) .full (poly16Bytes e1_3) ∗
           (ptsToUninit (spF + 0x38e0#64) 512 ∗ ptsToUninit (spF + 0x3ae0#64) 0x2620 ∗
            Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow spF 1136 ∗
            ptsTo spF .full (decMsgSpillBytes m') ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
            ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
            ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
            kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
            ptsToUninit (spF + 0x860#64) 16 ∗ ptsToUninit (spF + 0x870#64) 0x190 ∗
            pkUnpacked20Slots spF dP a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
              a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs t0Bs t1Bs t2Bs t3Bs ∗
            ptsToUninit (spF + 0x6100#64) 0x580 ∗ ptsToUninit (spF + 0x6680#64) 160 ∗
            ptsTo (spF + 0x6750#64) .full rHat0Bs ∗ ptsTo (spF + 0x6950#64) .full rHat1Bs ∗
            ptsTo (spF + 0x6b50#64) .full rHat2Bs ∗ ptsTo (spF + 0x6d50#64) .full rHat3Bs ∗
            ptsToUninit (spF + 0x7750#64) 0x20 ∗
            ptsTo (spF + 0x7770#64) .full (poly16Bytes u0Poly) ∗
            ptsTo (spF + 0x7970#64) .full (poly16Bytes u1Poly) ∗
            ptsTo (spF + 0x7b70#64) .full (poly16Bytes u2Poly) ∗
            ptsTo (spF + 0x7d70#64) .full (poly16Bytes u3Poly) ∗
            ptsToUninit (spF + 0x7f70#64) 0x200 ∗ ptsToUninit (spF + 0x8170#64) 0x4d0 ∗ R))
    (Entails.of_eq (by dsimp only [pkUnpacked20Slots]; sep_perm)) ?_
  refine forget_ptsTo_at (addr := spF + 0x6f50#64) (bs := poly16Bytes e1_0) ?_
  refine forget_ptsTo_at (addr := spF + 0x7150#64) (bs := poly16Bytes e1_1) ?_
  refine forget_ptsTo_at (addr := spF + 0x7350#64) (bs := poly16Bytes e1_2) ?_
  refine forget_ptsTo_at (addr := spF + 0x7550#64) (bs := poly16Bytes e1_3) ?_
  rw [poly16Bytes_length, poly16Bytes_length, poly16Bytes_length, poly16Bytes_length]
  refine merge_uninit_sp spF 0x7350 512 512 0x7550 0x400 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7150 512 0x400 0x7350 0x600 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x38e0 512 0x2620 0x3ae0 0x2820 rfl rfl (by decide) ?_
  -- 2. `+0xbc58 .. +0xbfd4`: 4-row `c1'` `ser11` (`step_decaps_c1_ser11`)
  rw [sp_uninit_split spF 0x870 0x150 0x40]
  let u0S := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1Spec0
  let u1S := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1Spec1
  let u2S := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1Spec2
  let u3S := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1Spec3
  have hb2p0 := bytesToPoly16_poly16Bytes hu_b.1.1
  have hb2p1 := bytesToPoly16_poly16Bytes hu_b.2.1.1
  have hb2p2 := bytesToPoly16_poly16Bytes hu_b.2.2.1.1
  have hb2p3 := bytesToPoly16_poly16Bytes hu_b.2.2.2.1
  let c1Tail : SepProp :=
    ptsTo spF .full (decMsgSpillBytes m') ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
    ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
    ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
    kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
    ptsToUninit (spF + 0x860#64) 16 ∗ ptsToUninit (spF + 0x870#64) 0x150 ∗
    pkUnpacked20Slots spF dP a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
      a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs t0Bs t1Bs t2Bs t3Bs ∗
    ptsToUninit (spF + 0x6680#64) 160 ∗
    ptsTo (spF + 0x6750#64) .full rHat0Bs ∗ ptsTo (spF + 0x6950#64) .full rHat1Bs ∗
    ptsTo (spF + 0x6b50#64) .full rHat2Bs ∗ ptsTo (spF + 0x6d50#64) .full rHat3Bs ∗
    ptsToUninit (spF + 0x6f50#64) 512 ∗ ptsToUninit (spF + 0x7150#64) 0x600 ∗
    ptsToUninit (spF + 0x7750#64) 0x20 ∗ ptsToUninit (spF + 0x7f70#64) 0x200 ∗ R
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [c1Tail]; sep_perm))
    (step_decaps_c1_ser11 hpl rb1 (uSpec := #[u0S, u1S, u2S, u3S]) (R := c1Tail)
      hsp_al hsp_va hsp1 hx19_1 hx29_1
      (poly16Bytes_length _) (poly16Bytes_length _) (poly16Bytes_length _) (poly16Bytes_length _)
      (uSpec4_getD_size u0S u1S u2S u3S (polyAdd_size _ _) (polyAdd_size _ _) (polyAdd_size _ _) (polyAdd_size _ _))
      (hb2p0.symm ▸ hu_b.1) (hb2p1.symm ▸ hu_b.2.1) (hb2p2.symm ▸ hu_b.2.2.1) (hb2p3.symm ▸ hu_b.2.2.2)
      (hb2p0.symm ▸ hu_r.1) (hb2p1.symm ▸ hu_r.2.1) (hb2p2.symm ▸ hu_r.2.2.1) (hb2p3.symm ▸ hu_r.2.2.2)
      fun rb2 hsp2 hx19_2 hx29_2 => ?_)
  rw [flatMap_c1_eq]
  dsimp only [c1Tail]
  -- 3. `+0xbfd4 .. +0xc5a8`: `step_decaps_v_prep`
  refine merge_uninit_sp spF 0x870 0x150 0x40 0x9c0 0x190 rfl rfl (by decide) ?_
  rw [sp_uninit_split spF 0x870 0xc0 0xd0,
      sp_uninit_split spF 0x38e0 0x800 0x2020,
      sp_uninit_split spF 0x8170 0x200 0x2d0]
  let c1' := compressAndEncode 11 u0S ++ compressAndEncode 11 u1S ++
    compressAndEncode 11 u2S ++ compressAndEncode 11 u3S
  let vPrepTail : SepProp :=
    ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
    ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
    ptsToUninit (spF + 0x860#64) 16 ∗ ptsToUninit (spF + 0x870#64) 0xc0 ∗
    pkUnpacked20Slots spF dP a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
      a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs t0Bs t1Bs t2Bs t3Bs ∗
    ptsToUninit (spF + 0x40e0#64) 0x2020 ∗
    ptsTo (spF + 0x6100#64) .full c1' ∗ ptsToUninit (spF + 0x6680#64) 160 ∗
    ptsToUninit (spF + 0x7150#64) 0x600 ∗ ptsToUninit (spF + 0x7750#64) 0x20 ∗
    ptsToUninit (spF + 0x7770#64) 0x800 ∗ ptsToUninit (spF + 0x7f70#64) 0x200 ∗
    ptsToUninit (spF + 0x8370#64) 0x2d0 ∗ R
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [vPrepTail, c1']; sep_perm))
    (step_decaps_v_prep hpl rb2 (ctPtr := ctPtr) (e2Poly := e2Poly) (R := vPrepTail)
      hsp_al hsp_va hsp2 hx19_2 hx29_2
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2 hm'
      fun rb3 hm_b hm_r hsp3 hx8_3 hx9_3 hx10_3 hx11_3 hx12_3 hx19_3 hx20_3 hx22_3 hx29_3 hv0_3 hz_3 => ?_)
  -- 4. `+0xc5a8 .. +0xe544`: `step_decaps_v_and_c2`
  dsimp only [vPrepTail, pkUnpacked20Slots]
  rw [sp_uninit_split spF 0x7770 512 0x600]
  let a16Slots : SepProp :=
    ptsTo (spF + 0x10c0#64) dP a00Bs ∗ ptsTo (spF + 0x12c0#64) dP a01Bs ∗
    ptsTo (spF + 0x14c0#64) dP a02Bs ∗ ptsTo (spF + 0x16c0#64) dP a03Bs ∗
    ptsTo (spF + 0x18c0#64) dP a10Bs ∗ ptsTo (spF + 0x1ac0#64) dP a11Bs ∗
    ptsTo (spF + 0x1cc0#64) dP a12Bs ∗ ptsTo (spF + 0x1ec0#64) dP a13Bs ∗
    ptsTo (spF + 0x20c0#64) dP a20Bs ∗ ptsTo (spF + 0x22c0#64) dP a21Bs ∗
    ptsTo (spF + 0x24c0#64) dP a22Bs ∗ ptsTo (spF + 0x26c0#64) dP a23Bs ∗
    ptsTo (spF + 0x28c0#64) dP a30Bs ∗ ptsTo (spF + 0x2ac0#64) dP a31Bs ∗
    ptsTo (spF + 0x2cc0#64) dP a32Bs ∗ ptsTo (spF + 0x2ec0#64) dP a33Bs
  let vEndTail : SepProp :=
    ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x88#64) 8 ∗
    ptsToUninit (spF + 0x640#64) 0x220 ∗ ptsToUninit (spF + 0x860#64) 16 ∗
    ptsToUninit (spF + 0x870#64) 0xc0 ∗ a16Slots ∗
    ptsToUninit (spF + 0x40e0#64) 0x2020 ∗ ptsTo (spF + 0x6100#64) .full c1' ∗
    ptsToUninit (spF + 0x6950#64) 0x600 ∗ ptsToUninit (spF + 0x7150#64) 0x600 ∗
    ptsToUninit (spF + 0x7750#64) 0x20 ∗ ptsToUninit (spF + 0x7970#64) 0x600 ∗
    ptsToUninit (spF + 0x8370#64) 0x2d0 ∗ R
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [vEndTail, a16Slots]; sep_perm))
    (step_decaps_v_and_c2 hpl rb3 (dT := dP) (R := vEndTail) hsp_al hsp_va
      hsp3 hx8_3 hx9_3 hx10_3 hx11_3 hx12_3 hx19_3 hx20_3 hx22_3 hx29_3 hv0_3 hz_3
      ht_len hr_len ht_b hr_b ht_r hr_r he_b.2.2.2.2 he_r.2.2.2.2 hm_b hm_r
      fun rbOut hspOut hx22Out hx29Out => ?_)
  -- 5. Merge `c1' ++ c2'` and coalesce all active `ptsToUninit` windows
  dsimp only [vEndTail]
  refine merge_uninit_sp spF 0x88 8 32 0x90 0x28 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x870 0xc0 208 0x930 0x190 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x860 16 0x190 0x870 0x1a0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x640 0x220 0x1a0 0x860 0x3c0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x38e0 0x800 0x2020 0x40e0 0x2820 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7f70 0x400 0x2d0 0x8370 0x6d0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7970 0x600 0x6d0 0x7f70 0xcd0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7770 512 0xcd0 0x7970 0xed0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7750 0x20 0xed0 0x7770 0xef0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7150 0x600 0xef0 0x7750 0x14f0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6f50 512 0x14f0 0x7150 0x16f0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6950 0x600 0x16f0 0x6f50 0x1cf0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6750 512 0x1cf0 0x6950 0x1ef0 rfl rfl (by decide) ?_
  have hcMerge := ptsTo_c1_c2_merge spF u0S u1S u2S u3S
    (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) (decodeAndDecompress 1 m'))
  dsimp only at hcMerge
  refine Reaches.mono_pre
    (P' := (ptsTo (spF + 0x6100#64) .full c1' ∗
            ptsTo (spF + 0x6680#64) .full
              (compressAndEncode 5
                (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) (decodeAndDecompress 1 m')))) ∗
           (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
            ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x88#64) 0x28 ∗
            ptsToUninit (spF + 0x640#64) 0x3c0 ∗
            pkUnpacked20Slots spF dP a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
              a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs t0Bs t1Bs t2Bs t3Bs ∗
            ptsToUninit (spF + 0x38e0#64) 0x2820 ∗
            ptsToUninit (spF + 0x6750#64) 0x1ef0 ∗ R))
    (Entails.of_eq (by dsimp only [c1', a16Slots, pkUnpacked20Slots]; sep_perm)) ?_
  rw [hcMerge]
  have hcont' := hcont rbOut; dsimp only at hcont'
  exact Reaches.mono_pre (Entails.of_eq (by dsimp only [u0S, u1S, u2S, u3S]; sep_perm))
    (hcont' hspOut hx22Out hx29Out)

/-! ## 3. Full Boundary D4 (`+0xa1dc`) -> Boundary D5 (`+0xe544`) Bridge (`step_decaps_uv`) -/

/-- Steps `kyberDecapsNeonAtom` from **Boundary D4 (`+0xa1dc`)** to **Boundary D5 (`+0xe544`)**,
    accepting `rHat0..3` at `PolyBounded16 1664` (from `KyberDecapsCbdR.step_decaps_cbd_r`) and
    `aTrans`/`tHat` at `PolyBounded16 3328` (or `4095`), demoting `pkUnpacked20Slots` (`.full`) and
    coalescing the entire local frame into `KyberDecapsGlueFin.step_decaps_finish`'s exact layout. -/
theorem step_decaps_uv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (rb : MachineRegs) {spF ctPtr : BitVec 64}
    {a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
     a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs
     t0Bs t1Bs t2Bs t3Bs rHat0Bs rHat1Bs rHat2Bs rHat3Bs m' : List (BitVec 8)}
    {e1_0 e1_1 e1_2 e1_3 e2Poly : Poly16}
    {aTrans : Array (Array Poly)} {tHat rHat : Array Poly}
    {e1Spec0 e1Spec1 e1Spec2 e1Spec3 e2Spec : Poly}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hinit : DecapsULoopInitRegs pl spF rb) (hm' : m'.length = 32)
    (ha0_len : a00Bs.length = 512 ∧ a01Bs.length = 512 ∧ a02Bs.length = 512 ∧ a03Bs.length = 512)
    (ha1_len : a10Bs.length = 512 ∧ a11Bs.length = 512 ∧ a12Bs.length = 512 ∧ a13Bs.length = 512)
    (ha2_len : a20Bs.length = 512 ∧ a21Bs.length = 512 ∧ a22Bs.length = 512 ∧ a23Bs.length = 512)
    (ha3_len : a30Bs.length = 512 ∧ a31Bs.length = 512 ∧ a32Bs.length = 512 ∧ a33Bs.length = 512)
    (ht_len : t0Bs.length = 512 ∧ t1Bs.length = 512 ∧ t2Bs.length = 512 ∧ t3Bs.length = 512)
    (hr_len : rHat0Bs.length = 512 ∧ rHat1Bs.length = 512 ∧ rHat2Bs.length = 512 ∧ rHat3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a00Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a01Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a02Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a03Bs))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a10Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a11Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a12Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a13Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a20Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a21Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a22Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a23Bs))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a30Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a31Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a32Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a33Bs))
    (ht_b : PolyBounded16 4095 (bytesToPoly16 t0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 t2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t3Bs))
    (hr_b : PolyBounded16 1664 (bytesToPoly16 rHat0Bs) ∧ PolyBounded16 1664 (bytesToPoly16 rHat1Bs) ∧
            PolyBounded16 1664 (bytesToPoly16 rHat2Bs) ∧ PolyBounded16 1664 (bytesToPoly16 rHat3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a00Bs) ((aTrans.getD 0 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a01Bs) ((aTrans.getD 0 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a02Bs) ((aTrans.getD 0 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a03Bs) ((aTrans.getD 0 #[]).getD 3 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a10Bs) ((aTrans.getD 1 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a11Bs) ((aTrans.getD 1 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a12Bs) ((aTrans.getD 1 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a13Bs) ((aTrans.getD 1 #[]).getD 3 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a20Bs) ((aTrans.getD 2 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a21Bs) ((aTrans.getD 2 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a22Bs) ((aTrans.getD 2 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a23Bs) ((aTrans.getD 2 #[]).getD 3 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a30Bs) ((aTrans.getD 3 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a31Bs) ((aTrans.getD 3 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a32Bs) ((aTrans.getD 3 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a33Bs) ((aTrans.getD 3 #[]).getD 3 zeroPoly))
    (ht_r : PolyRepresents (bytesToPoly16 t0Bs) (tHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t1Bs) (tHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t2Bs) (tHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t3Bs) (tHat.getD 3 zeroPoly))
    (hr_r : PolyRepresents (bytesToPoly16 rHat0Bs) (rHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 rHat1Bs) (rHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 rHat2Bs) (rHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 rHat3Bs) (rHat.getD 3 zeroPoly))
    (he_b : PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧
            PolyBounded16 2 e1_2 ∧ PolyBounded16 2 e1_3 ∧ PolyBounded16 2 e2Poly)
    (he_r : PolyRepresents e1_0 e1Spec0 ∧ PolyRepresents e1_1 e1Spec1 ∧
            PolyRepresents e1_2 e1Spec2 ∧ PolyRepresents e1_3 e1Spec3 ∧
            PolyRepresents e2Poly e2Spec)
    (hcont : ∀ rbOut : MachineRegs,
      let u0 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1Spec0
      let u1 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1Spec1
      let u2 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1Spec2
      let u3 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1Spec3
      let mPoly := decodeAndDecompress 1 m'
      let vEnc := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) mPoly
      let c1' := compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
        compressAndEncode 11 u2 ++ compressAndEncode 11 u3
      let c2' := compressAndEncode 5 vEnc
      rbOut.sp = spF → rbOut.x29 = spF + 0x8830#64 → rbOut.x22 = ctPtr →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe544#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsToUninit spF 0x80 ∗
          ptsToUninit (spF + 0x88#64) 0x9b8 ∗
          ptsToUninit (spF + 0xa60#64) 0x56a0 ∗
          ptsTo (spF + 0x6100#64) .full (c1' ++ c2') ∗
          ptsToUninit (spF + 0x6720#64) 0x1fe0 ∗ Q) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo spF .full (decMsgSpillBytes m') ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsToUninit (spF + 0x0b0#64) 0x590 ∗
        kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
        ptsToUninit (spF + 0x860#64) 0x1a0 ∗
        ptsToUninit (spF + 0xa00#64) 0x40 ∗
        ptsToUninit (spF + 0xa60#64) 0x660 ∗
        pkUnpacked20Slots spF .full a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
          a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs t0Bs t1Bs t2Bs t3Bs ∗
        ptsToUninit (spF + 0x38c0#64) 0x20 ∗
        ptsToUninit (spF + 0x38e0#64) 0x200 ∗
        ptsToUninit (spF + 0x3ae0#64) 0x2620 ∗
        ptsToUninit (spF + 0x6100#64) 0x620 ∗
        ptsToUninit (spF + 0x6720#64) 0x30 ∗
        ptsTo (spF + 0x6750#64) .full rHat0Bs ∗ ptsTo (spF + 0x6950#64) .full rHat1Bs ∗
        ptsTo (spF + 0x6b50#64) .full rHat2Bs ∗ ptsTo (spF + 0x6d50#64) .full rHat3Bs ∗
        polyVecSlots (spF + 0x6f50#64) .full e1_0 ∗ polyVecSlots (spF + 0x7150#64) .full e1_1 ∗
        polyVecSlots (spF + 0x7350#64) .full e1_2 ∗ polyVecSlots (spF + 0x7550#64) .full e1_3 ∗
        ptsToUninit (spF + 0x7750#64) 0x20 ∗
        ptsTo (spF + 0x7770#64) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0x7970#64) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0x7b70#64) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0x7d70#64) .full (List.replicate 512 0#8) ∗
        ptsToUninit (spF + 0x7f70#64) 0x200 ∗
        ptsToUninit (spF + 0x8170#64) 0x3f0 ∗
        ptsToUninit (spF + 0x8560#64) 0x1a0 ∗ Q) post := by
  refine merge_uninit_sp spF 0x38e0 0x200 0x2620 0x3ae0 0x2820 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x8170 0x3f0 0x1a0 0x8560 0x590 rfl rfl (by decide) ?_
  rw [sp_uninit_split spF 0x8170 0x4d0 0xc0]
  have hr_b4095 :
      PolyBounded16 4095 (bytesToPoly16 rHat0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 rHat1Bs) ∧
      PolyBounded16 4095 (bytesToPoly16 rHat2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 rHat3Bs) :=
    ⟨polyBounded16_mono (by decide) hr_b.1, polyBounded16_mono (by decide) hr_b.2.1,
     polyBounded16_mono (by decide) hr_b.2.2.1, polyBounded16_mono (by decide) hr_b.2.2.2⟩
  let idleWin : SepProp :=
    ptsToUninit (spF + 0x0b0#64) 0x590 ∗ ptsToUninit (spF + 0xa00#64) 0x40 ∗
    ptsToUninit (spF + 0xa60#64) 0x660 ∗ ptsToUninit (spF + 0x38c0#64) 0x20 ∗
    ptsToUninit (spF + 0x6720#64) 0x30 ∗ ptsToUninit (spF + 0x8640#64) 0xc0 ∗ Q
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [idleWin]; sep_perm))
    (step_decaps_uv_core hpl rb (ctPtr := ctPtr) (dP := .full) (R := idleWin) hsp_al hsp_va hinit hm'
      ha0_len ha1_len ha2_len ha3_len ht_len hr_len
      ha0_b ha1_b ha2_b ha3_b ht_b hr_b4095
      ha0_r ha1_r ha2_r ha3_r ht_r hr_r he_b he_r
      fun rbOut hspOut hx22Out hx29Out => ?_)
  dsimp only [idleWin]
  -- Collapse `pkUnpacked20Slots` (`0x2800` B at `0x10c0`) and demote to `ptsToUninit`
  have hpk20 := (ptsTo_pkUnpacked20_eq spF .full ha0_len ha1_len ha2_len ha3_len ht_len).symm
  let pkBs :=
    (a00Bs ++ a01Bs ++ a02Bs ++ a03Bs) ++ (a10Bs ++ a11Bs ++ a12Bs ++ a13Bs) ++
    (a20Bs ++ a21Bs ++ a22Bs ++ a23Bs) ++ (a30Bs ++ a31Bs ++ a32Bs ++ a33Bs) ++
    (t0Bs ++ t1Bs ++ t2Bs ++ t3Bs)
  have hpk_len : pkBs.length = 0x2800 := by
    dsimp only [pkBs]
    simp [ha0_len.1, ha0_len.2.1, ha0_len.2.2.1, ha0_len.2.2.2,
          ha1_len.1, ha1_len.2.1, ha1_len.2.2.1, ha1_len.2.2.2,
          ha2_len.1, ha2_len.2.1, ha2_len.2.2.1, ha2_len.2.2.2,
          ha3_len.1, ha3_len.2.1, ha3_len.2.2.1, ha3_len.2.2.2,
          ht_len.1, ht_len.2.1, ht_len.2.2.1, ht_len.2.2.2]
  let ctPrime :=
    (compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1Spec0) ++
     compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1Spec1) ++
     compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1Spec2) ++
     compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1Spec3)) ++
    compressAndEncode 5 (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) (decodeAndDecompress 1 m'))
  rw [hpk20]
  change Reaches onExit _
    (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
      ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x88#64) 0x28 ∗
      ptsToUninit (spF + 0x640#64) 0x3c0 ∗ ptsTo (spF + 0x10c0#64) .full pkBs ∗
      ptsToUninit (spF + 0x38e0#64) 0x2820 ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗
      ptsToUninit (spF + 0x6750#64) 0x1ef0 ∗
      (ptsToUninit (spF + 0x0b0#64) 0x590 ∗ ptsToUninit (spF + 0xa00#64) 0x40 ∗
       ptsToUninit (spF + 0xa60#64) 0x660 ∗ ptsToUninit (spF + 0x38c0#64) 0x20 ∗
       ptsToUninit (spF + 0x6720#64) 0x30 ∗ ptsToUninit (spF + 0x8640#64) 0xc0 ∗ Q)) post
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x10c0#64) .full pkBs ∗
      (ptsToUninit (spF + 0x88#64) 0x28 ∗ ptsToUninit (spF + 0x0b0#64) 0x590 ∗
       ptsToUninit (spF + 0x640#64) 0x3c0 ∗ ptsToUninit (spF + 0xa00#64) 0x40 ∗
       ptsToUninit (spF + 0xa60#64) 0x660 ∗ ptsToUninit (spF + 0x38c0#64) 0x20 ∗
       ptsToUninit (spF + 0x38e0#64) 0x2820 ∗
       ptsToUninit (spF + 0x6720#64) 0x30 ∗ ptsToUninit (spF + 0x6750#64) 0x1ef0 ∗
       ptsToUninit (spF + 0x8640#64) 0xc0 ∗
       Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
       ptsToUninit spF 0x80 ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗ Q))
    (Entails.of_eq (by sep_perm)) ?_
  refine forget_ptsTo_at (addr := spF + 0x10c0#64) (bs := pkBs) ?_
  rw [hpk_len]
  refine merge_uninit_sp spF 0x88 0x28 0x590 0x0b0 0x5b8 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x88 0x5b8 0x3c0 0x640 0x978 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x88 0x978 0x40 0xa00 0x9b8 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0xa60 0x660 0x2800 0x10c0 0x2e60 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0xa60 0x2e60 0x20 0x38c0 0x2e80 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0xa60 0x2e80 0x2820 0x38e0 0x56a0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6720 0x30 0x1ef0 0x6750 0x1f20 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6720 0x1f20 0xc0 0x8640 0x1fe0 rfl rfl (by decide) ?_
  have hcont' := hcont rbOut; dsimp only at hcont'
  exact Reaches.mono_pre (Entails.of_eq (by dsimp only [ctPrime]; sep_perm))
    (hcont' hspOut hx29Out hx22Out)

end CoreCompose

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV
