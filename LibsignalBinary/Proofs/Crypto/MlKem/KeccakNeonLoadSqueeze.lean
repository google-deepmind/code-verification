/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# Dual-Lane NEON `load_block<136>` & `squeeze2<136>` Proofs (`KeccakNeonLoadSqueeze`)

Proves `0-sorry` AAPCS64 `AbiCallOk` contracts for the two `libcrux_sha3` rate-`136` helper atoms:
- `loadBlock136Atom` (`load_block<136>`): absorbs `136`-byte blocks from two input slices into a
  400-byte dual-lane `KeccakState<2, uint64x2_t>` (`packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)`).
- `squeeze2_136Atom` (`squeeze2<136>`): extracts `32`-byte (`SHA3-256`, `SHAKE-256(32)`) and
  `128`-byte (`SHAKE-256(128)`) prefixes of `keccakExtractRate 17 s0` and `keccakExtractRate 17 s1`
  (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze

open Arm64 (
  leBytes128 word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac AbiSpec AbiCallOk SepProp Reaches regsOwn StackBelow ptsTo ptsToUninit
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState packLane64 unpackLane64 keccakExtractRate
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  ext_lane64 lane64_xor
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom squeeze2_136Atom keccakXorBlock dualLane packDualState
  lane64_dualLane word64OfBytesLE_eq_packLane64 leBytes128_pack2x64
  zip1_2d_pack zip2_2d_pack ld1_d1_pack ld2_2d_s0 ld2_2d_s1
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes
)

/-! ## 1. `Pure.simdZip1_64` / `Pure.simdZip2_64` & Dual-State Slot Splitting -/

@[simp] theorem simdZip1_64_pack (vn vm : BitVec 128) :
    Carbon.Pure.simdZip1_64 vn vm =
      pack2x64 (fun l => if l.val = 0 then lane64 vn ⟨0, by decide⟩ else lane64 vm ⟨0, by decide⟩) := by
  rw [← Carbon.evalSimdPermuteVal_zip1_2d, zip1_2d_pack]

@[simp] theorem simdZip2_64_pack (vn vm : BitVec 128) :
    Carbon.Pure.simdZip2_64 vn vm =
      pack2x64 (fun l => if l.val = 0 then lane64 vn ⟨1, by decide⟩ else lane64 vm ⟨1, by decide⟩) := by
  rw [← Carbon.evalSimdPermuteVal_zip2_2d, zip2_2d_pack]

/-- First `nLanes` little-endian 64-bit lanes of `s` (`8 * nLanes` bytes). -/
@[expose] def keccakExtractPrefix (nLanes : Nat) (s : KeccakState) : List (BitVec 8) :=
  ((List.range nLanes).map fun idx => unpackLane64 (s.getD idx 0#64)).flatten

theorem unpackLane64_length (w : BitVec 64) : (unpackLane64 w).length = 8 := rfl

@[simp] theorem keccakExtractPrefix_length (nLanes : Nat) (s : KeccakState) :
    (keccakExtractPrefix nLanes s).length = 8 * nLanes := by
  unfold keccakExtractPrefix
  simp [List.length_flatten, List.map_map, Function.comp_def, unpackLane64_length]
  omega

theorem keccakExtractPrefix_eq_spongeOut {nLanes rateLanes : Nat} (hle : nLanes ≤ rateLanes)
    (s : KeccakState) :
    keccakExtractPrefix nLanes s =
      (List.range (8 * nLanes)).map fun i => (keccakExtractRate rateLanes s).getD i 0#8 := by
  have hsplit : List.range rateLanes = List.range nLanes ++ (List.range (rateLanes - nLanes)).map (nLanes + ·) := by
    have := @List.range_add nLanes (rateLanes - nLanes)
    rwa [Nat.add_sub_of_le hle] at this
  have hrate :
      keccakExtractRate rateLanes s =
        keccakExtractPrefix nLanes s ++
          (((List.range (rateLanes - nLanes)).map (nLanes + ·)).map fun idx =>
            unpackLane64 (s.getD idx 0#64)).flatten := by
    unfold keccakExtractRate keccakExtractPrefix
    rw [hsplit, List.map_append, List.flatten_append]
  have hlen : (keccakExtractPrefix nLanes s).length = 8 * nLanes := keccakExtractPrefix_length nLanes s
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [hrate, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Capacity tail (`lanes 17..24`, `128` B at `+0x110..+0x190`) untouched by rate-`136` operations. -/
def dualCapTail17 (base : BitVec 64) (dq : Dfrac) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (base + 0x110#64) dq
    (((List.range 8).map fun i => leBytes128 (dualLane s0 s1 (17 + i))).flatten)

/-- Lanes `4..24` (`336` B at `+0x40..+0x190`) untouched by `32`-byte `squeeze2<136>`. -/
def dualRateTail4 (base : BitVec 64) (dq : Dfrac) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (base + 0x40#64) dq (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (base + 0x60#64) dq (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (base + 0x80#64) dq (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (base + 0xa0#64) dq (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
  ptsTo (base + 0xc0#64) dq (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (base + 0xe0#64) dq (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (base + 0x100#64) dq (leBytes128 (dualLane s0 s1 16)) ∗
  dualCapTail17 base dq s0 s1

/-- 8 × 32-byte rate pairs (`lanes 0..15`), 1 × 16-byte slot (`lane 16`), and 128-byte capacity tail (`lanes 17..24`). -/
def dualRateSlots (base : BitVec 64) (dq : Dfrac) (s0 s1 : KeccakState) : SepProp :=
  ptsTo base dq (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (base + 0x20#64) dq (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (base + 0x40#64) dq (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (base + 0x60#64) dq (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (base + 0x80#64) dq (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (base + 0xa0#64) dq (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
  ptsTo (base + 0xc0#64) dq (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (base + 0xe0#64) dq (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (base + 0x100#64) dq (leBytes128 (dualLane s0 s1 16)) ∗
  dualCapTail17 base dq s0 s1

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 8))
    (off : Nat) (hxs : xs.length = off) (hbnd : off + ys.length ≤ 2 ^ 64) :
    ptsTo base dq (xs ++ ys) =
      (ptsTo base dq xs ∗ ptsTo (base + BitVec.ofNat 64 off) dq ys) := by
  rw [Carbon.ptsTo_append (by omega), hxs]

theorem ptsTo_packDualState_eq_dualRateSlots (base : BitVec 64) (dq : Dfrac)
    (s0 s1 : KeccakState) :
    ptsTo base dq (packDualState s0 s1) = dualRateSlots base dq s0 s1 := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := Carbon.length_leBytes128
  have h32 : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 32 := by
    intro a b; simp [h16]
  have htail_len :
      (((List.range 8).map fun i => leBytes128 (dualLane s0 s1 (17 + i))).flatten).length = 128 := by
    simp [List.length_flatten, List.map_map, Function.comp_def, h16]
  have hsplit25 : List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ++
      (List.range 8).map (17 + ·) := by decide
  have hexpand :
      packDualState s0 s1 =
        (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ++
        ((leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ++
        ((leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ++
        ((leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ++
        ((leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ++
        ((leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ++
        ((leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ++
        ((leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ++
        (leBytes128 (dualLane s0 s1 16) ++
          (((List.range 8).map fun i => leBytes128 (dualLane s0 s1 (17 + i))).flatten))))))))) := by
    unfold packDualState
    rw [hsplit25, List.map_append, List.flatten_append, List.map_map]
    dsimp only [Function.comp_def, List.map, List.flatten]
    simp only [List.append_eq, List.append_nil, List.append_assoc]
  rw [hexpand]
  unfold dualRateSlots dualCapTail17
  rw [ptsTo_split_at base dq _ _ 32 (h32 _ _) (by simp only [List.length_append, h16, htail_len]; omega)]
  rw [ptsTo_split_at (base + 0x20#64) dq _ _ 32 (h32 _ _) (by simp only [List.length_append, h16, htail_len]; omega),
    show (base + 0x20#64) + 32#64 = base + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x40#64) dq _ _ 32 (h32 _ _) (by simp only [List.length_append, h16, htail_len]; omega),
    show (base + 0x40#64) + 32#64 = base + 0x60#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x60#64) dq _ _ 32 (h32 _ _) (by simp only [List.length_append, h16, htail_len]; omega),
    show (base + 0x60#64) + 32#64 = base + 0x80#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x80#64) dq _ _ 32 (h32 _ _) (by simp only [List.length_append, h16, htail_len]; omega),
    show (base + 0x80#64) + 32#64 = base + 0xa0#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0xa0#64) dq _ _ 32 (h32 _ _) (by simp only [List.length_append, h16, htail_len]; omega),
    show (base + 0xa0#64) + 32#64 = base + 0xc0#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0xc0#64) dq _ _ 32 (h32 _ _) (by simp only [List.length_append, h16, htail_len]; omega),
    show (base + 0xc0#64) + 32#64 = base + 0xe0#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0xe0#64) dq _ _ 32 (h32 _ _) (by simp only [List.length_append, h16, htail_len]; omega),
    show (base + 0xe0#64) + 32#64 = base + 0x100#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x100#64) dq _ _ 16 (h16 _) (by simp only [htail_len]; omega),
    show (base + 0x100#64) + 16#64 = base + 0x110#64 by rw [BitVec.add_assoc]; rfl]

theorem ptsTo_packDualState_eq_head4 (base : BitVec 64) (dq : Dfrac)
    (s0 s1 : KeccakState) :
    ptsTo base dq (packDualState s0 s1) =
      (ptsTo base dq (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
        ptsTo (base + 0x20#64) dq (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
        dualRateTail4 base dq s0 s1) := by
  rw [ptsTo_packDualState_eq_dualRateSlots]
  rfl

/-! ## 2. `squeeze2<136>` (`32`-Byte and `128`-Byte Output Contracts) -/

/-- Persistent loaded context for `squeeze2<136>` (`0` relocations executed on `32`/`128`-B outputs). -/
@[expose] def Squeeze2_136Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded squeeze2_136Atom pl

instance instSepPersistentSqueeze2_136Ctx (pl : LinkPlacement) :
    Carbon.SepPersistent (Squeeze2_136Ctx pl) := by
  unfold Squeeze2_136Ctx; infer_instance

/-- AAPCS64 contract for `squeeze2<136>` extracting `32` bytes (`4` lanes) per lane (`SHA3-256` / `SHAKE-256(32)`). -/
@[expose] def squeeze2_136_32Spec (dqS : Dfrac) (s0 s1 : KeccakState) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x2 = 32#64 ∧ rb.x4 = 32#64 ∧ rb.x5 = 32#64⌝ ∗
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsToUninit rb.x1 32 ∗
    ptsToUninit rb.x3 32
  post := fun rb _ =>
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsTo rb.x1 .full (keccakExtractPrefix 4 s0) ∗
    ptsTo rb.x3 .full (keccakExtractPrefix 4 s1)

theorem squeeze2_136_32Spec_frameX16 (dqS : Dfrac) (s0 s1 : KeccakState) :
    (squeeze2_136_32Spec dqS s0 s1).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem squeeze2_136_32Spec_frameX30 (dqS : Dfrac) (s0 s1 : KeccakState) :
    (squeeze2_136_32Spec dqS s0 s1).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `squeeze2<136>` extracting `128` bytes (`16` lanes) per lane (`SHAKE-256(128)`). -/
@[expose] def squeeze2_136_128Spec (dqS : Dfrac) (s0 s1 : KeccakState) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x2 = 128#64 ∧ rb.x4 = 128#64 ∧ rb.x5 = 128#64⌝ ∗
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsToUninit rb.x1 128 ∗
    ptsToUninit rb.x3 128
  post := fun rb _ =>
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsTo rb.x1 .full (keccakExtractPrefix 16 s0) ∗
    ptsTo rb.x3 .full (keccakExtractPrefix 16 s1)

theorem squeeze2_136_128Spec_frameX16 (dqS : Dfrac) (s0 s1 : KeccakState) :
    (squeeze2_136_128Spec dqS s0 s1).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem squeeze2_136_128Spec_frameX30 (dqS : Dfrac) (s0 s1 : KeccakState) :
    (squeeze2_136_128Spec dqS s0 s1).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem leBytes128_zip1_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) =
      unpackLane64 (s0.getD k 0#64) ++ unpackLane64 (s0.getD (k + 1) 0#64) := by
  rw [zip1_2d_pack, lane64_dualLane, lane64_dualLane]
  exact leBytes128_pack2x64 _ _

private theorem leBytes128_zip2_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) =
      unpackLane64 (s1.getD k 0#64) ++ unpackLane64 (s1.getD (k + 1) 0#64) := by
  rw [zip2_2d_pack, lane64_dualLane, lane64_dualLane]
  exact leBytes128_pack2x64 _ _

private theorem leBytes128_ld2_s0_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1)) 0#128 0#128) =
      unpackLane64 (s0.getD k 0#64) ++ unpackLane64 (s0.getD (k + 1) 0#64) := by
  rw [ld2_2d_s0, lane64_dualLane, lane64_dualLane]
  exact leBytes128_pack2x64 _ _

private theorem leBytes128_ld2_s1_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1)) 0#128 0#128) =
      unpackLane64 (s1.getD k 0#64) ++ unpackLane64 (s1.getD (k + 1) 0#64) := by
  rw [ld2_2d_s1, lane64_dualLane, lane64_dualLane]
  exact leBytes128_pack2x64 _ _

private theorem ptsTo_merge32_unpack (p : BitVec 64) (s : KeccakState) :
    (ptsTo p .full (unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64)) ∗
      ptsTo (p + 16#64) .full (unpackLane64 (s.getD 2 0#64) ++ unpackLane64 (s.getD 3 0#64))) =
    ptsTo p .full (keccakExtractPrefix 4 s) := by
  have h1 : (unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64)).length = 16 := by
    simp only [List.length_append, unpackLane64_length]
  have h2 : (unpackLane64 (s.getD 2 0#64) ++ unpackLane64 (s.getD 3 0#64)).length = 16 := by
    simp only [List.length_append, unpackLane64_length]
  have hbnd : (unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64)).length +
      (unpackLane64 (s.getD 2 0#64) ++ unpackLane64 (s.getD 3 0#64)).length ≤ 2 ^ 64 := by
    rw [h1, h2]; decide
  have hp : p + 16#64 = p + BitVec.ofNat 64 (unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64)).length := by
    rw [h1]
  rw [hp, ← Carbon.ptsTo_append hbnd]
  refine congrArg (ptsTo p .full) ?_
  unfold keccakExtractPrefix
  simp [show List.range 4 = [0, 1, 2, 3] from rfl]

private theorem ptsTo_merge32_sqz (p : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo p .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
      ptsTo (p + 16#64) .full
        (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128))) =
    ptsTo p .full (keccakExtractPrefix 4 s0) := by
  rw [leBytes128_zip1_dual s0 s1 0, leBytes128_ld2_s0_dual s0 s1 2]
  exact ptsTo_merge32_unpack p s0

private theorem ptsTo_merge32_sqz_s1 (p : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo p .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
      ptsTo (p + 16#64) .full
        (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128))) =
    ptsTo p .full (keccakExtractPrefix 4 s1) := by
  rw [leBytes128_zip2_dual s0 s1 0, leBytes128_ld2_s1_dual s0 s1 2]
  exact ptsTo_merge32_unpack p s1

set_option maxHeartbeats 400000 in
theorem squeeze2_136_32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqS : Dfrac) (s0 s1 : KeccakState) :
    AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id) (Squeeze2_136Ctx pl)
      (squeeze2_136_32Spec dqS s0 s1) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [squeeze2_136_32Spec, Squeeze2_136Ctx]
  have hpure :
      (CodeAtomLoaded squeeze2_136Atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 96 ∗
        (⌜rb.x2 = 32#64 ∧ rb.x4 = 32#64 ∧ rb.x5 = 32#64⌝ ∗
          ptsTo rb.x0 dqS (packDualState s0 s1) ∗
          ptsToUninit rb.x1 32 ∗ ptsToUninit rb.x3 32)) =
      (⌜rb.x2 = 32#64 ∧ rb.x4 = 32#64 ∧ rb.x5 = 32#64⌝ ∗
        (CodeAtomLoaded squeeze2_136Atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 96 ∗
          ptsTo rb.x0 dqS (packDualState s0 s1) ∗
          ptsToUninit rb.x1 32 ∗ ptsToUninit rb.x3 32)) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun ⟨hx2, hx4, hx5⟩ => ?_
  rw [ptsTo_packDualState_eq_head4 rb.x0 dqS s0 s1,
    ← ptsTo_merge32_sqz rb.x1 s0 s1, ← ptsTo_merge32_sqz_s1 rb.x3 s0 s1]
  rw [show ptsToUninit rb.x1 (16 + 16) = (ptsToUninit rb.x1 16 ∗ ptsToUninit (rb.x1 + 16#64) 16) from
      Carbon.ptsToUninit_add (by decide),
    show ptsToUninit rb.x3 (16 + 16) = (ptsToUninit rb.x3 16 ∗ ptsToUninit (rb.x3 + 16#64) 16) from
      Carbon.ptsToUninit_add (by decide)]
  have hrb : rb = { rb with x2 := 32#64, x4 := 32#64, x5 := 32#64 } := by
    cases rb; simp_all
  conv =>
    arg 3
    rw [show regsOwn rb = regsOwn { rb with x2 := 32#64, x4 := 32#64, x5 := 32#64 } from
      congrArg regsOwn hrb]
  sym_stack_alloc 96
  mlkem_chunk_steps to 0x26c
  sym_stack_free
  sym_ret

private theorem ptsToUninit_split128 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗
       ptsToUninit (p + 0x10#64) 16 ∗
       ptsToUninit (p + 0x20#64) 16 ∗
       ptsToUninit (p + 0x30#64) 16 ∗
       ptsToUninit (p + 0x40#64) 16 ∗
       ptsToUninit (p + 0x50#64) 16 ∗
       ptsToUninit (p + 0x60#64) 16 ∗
       ptsToUninit (p + 0x70#64) 16) := by
  have split16 : ∀ (a : BitVec 64) (n : Nat), n ≤ 112 →
      ptsToUninit a (16 + n) = (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) n) :=
    fun a n _ => Carbon.ptsToUninit_add (by omega)
  rw [split16 p 112 (by omega)]
  rw [split16 (p + 16#64) 96 (by omega),
    show (p + 16#64) + 16#64 = p + 0x20#64 by rw [BitVec.add_assoc]; rfl]
  rw [split16 (p + 0x20#64) 80 (by omega),
    show (p + 0x20#64) + 16#64 = p + 0x30#64 by rw [BitVec.add_assoc]; rfl]
  rw [split16 (p + 0x30#64) 64 (by omega),
    show (p + 0x30#64) + 16#64 = p + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  rw [split16 (p + 0x40#64) 48 (by omega),
    show (p + 0x40#64) + 16#64 = p + 0x50#64 by rw [BitVec.add_assoc]; rfl]
  rw [split16 (p + 0x50#64) 32 (by omega),
    show (p + 0x50#64) + 16#64 = p + 0x60#64 by rw [BitVec.add_assoc]; rfl]
  rw [split16 (p + 0x60#64) 16 (by omega),
    show (p + 0x60#64) + 16#64 = p + 0x70#64 by rw [BitVec.add_assoc]; rfl]

private theorem ptsTo_merge128_16lanes (p : BitVec 64) (s : KeccakState) :
    (ptsTo p .full (unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64)) ∗
     ptsTo (p + 0x10#64) .full (unpackLane64 (s.getD 2 0#64) ++ unpackLane64 (s.getD 3 0#64)) ∗
     ptsTo (p + 0x20#64) .full (unpackLane64 (s.getD 4 0#64) ++ unpackLane64 (s.getD 5 0#64)) ∗
     ptsTo (p + 0x30#64) .full (unpackLane64 (s.getD 6 0#64) ++ unpackLane64 (s.getD 7 0#64)) ∗
     ptsTo (p + 0x40#64) .full (unpackLane64 (s.getD 8 0#64) ++ unpackLane64 (s.getD 9 0#64)) ∗
     ptsTo (p + 0x50#64) .full (unpackLane64 (s.getD 10 0#64) ++ unpackLane64 (s.getD 11 0#64)) ∗
     ptsTo (p + 0x60#64) .full (unpackLane64 (s.getD 12 0#64) ++ unpackLane64 (s.getD 13 0#64)) ∗
     ptsTo (p + 0x70#64) .full (unpackLane64 (s.getD 14 0#64) ++ unpackLane64 (s.getD 15 0#64))) =
    ptsTo p .full (keccakExtractPrefix 16 s) := by
  have h8 : ∀ w : BitVec 64, (unpackLane64 w).length = 8 := unpackLane64_length
  have h16 : ∀ a b : Nat, (unpackLane64 (s.getD a 0#64) ++ unpackLane64 (s.getD b 0#64)).length = 16 := by
    intro a b; simp only [List.length_append, h8]
  have hexpand :
      keccakExtractPrefix 16 s =
        (unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64)) ++
        ((unpackLane64 (s.getD 2 0#64) ++ unpackLane64 (s.getD 3 0#64)) ++
        ((unpackLane64 (s.getD 4 0#64) ++ unpackLane64 (s.getD 5 0#64)) ++
        ((unpackLane64 (s.getD 6 0#64) ++ unpackLane64 (s.getD 7 0#64)) ++
        ((unpackLane64 (s.getD 8 0#64) ++ unpackLane64 (s.getD 9 0#64)) ++
        ((unpackLane64 (s.getD 10 0#64) ++ unpackLane64 (s.getD 11 0#64)) ++
        ((unpackLane64 (s.getD 12 0#64) ++ unpackLane64 (s.getD 13 0#64)) ++
         (unpackLane64 (s.getD 14 0#64) ++ unpackLane64 (s.getD 15 0#64)))))))) := by
    unfold keccakExtractPrefix
    rfl
  symm
  rw [hexpand]
  rw [ptsTo_split_at p .full _ _ 16 (h16 0 1) (by simp only [List.length_append, h8]; decide)]
  rw [ptsTo_split_at (p + 0x10#64) .full _ _ 16 (h16 2 3) (by simp only [List.length_append, h8]; decide),
    show (p + 0x10#64) + 16#64 = p + 0x20#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (p + 0x20#64) .full _ _ 16 (h16 4 5) (by simp only [List.length_append, h8]; decide),
    show (p + 0x20#64) + 16#64 = p + 0x30#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (p + 0x30#64) .full _ _ 16 (h16 6 7) (by simp only [List.length_append, h8]; decide),
    show (p + 0x30#64) + 16#64 = p + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (p + 0x40#64) .full _ _ 16 (h16 8 9) (by simp only [List.length_append, h8]; decide),
    show (p + 0x40#64) + 16#64 = p + 0x50#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (p + 0x50#64) .full _ _ 16 (h16 10 11) (by simp only [List.length_append, h8]; decide),
    show (p + 0x50#64) + 16#64 = p + 0x60#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (p + 0x60#64) .full _ _ 16 (h16 12 13) (by simp only [List.length_append, h8]; decide),
    show (p + 0x60#64) + 16#64 = p + 0x70#64 by rw [BitVec.add_assoc]; rfl]

private theorem ptsTo_merge128_sqz_s0 (p : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo p .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
     ptsTo (p + 0x10#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 4) (dualLane s0 s1 5) 0#128 0#128)) ∗
     ptsTo (p + 0x30#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 6) (dualLane s0 s1 7) 0#128 0#128)) ∗
     ptsTo (p + 0x40#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 8) (dualLane s0 s1 9) 0#128 0#128)) ∗
     ptsTo (p + 0x50#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 10) (dualLane s0 s1 11) 0#128 0#128)) ∗
     ptsTo (p + 0x60#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 12) (dualLane s0 s1 13) 0#128 0#128)) ∗
     ptsTo (p + 0x70#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 14) (dualLane s0 s1 15) 0#128 0#128))) =
    ptsTo p .full (keccakExtractPrefix 16 s0) := by
  rw [leBytes128_zip1_dual s0 s1 0,
    leBytes128_ld2_s0_dual s0 s1 2, leBytes128_ld2_s0_dual s0 s1 4,
    leBytes128_ld2_s0_dual s0 s1 6, leBytes128_ld2_s0_dual s0 s1 8,
    leBytes128_ld2_s0_dual s0 s1 10, leBytes128_ld2_s0_dual s0 s1 12,
    leBytes128_ld2_s0_dual s0 s1 14]
  exact ptsTo_merge128_16lanes p s0

private theorem ptsTo_merge128_sqz_s1 (p : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo p .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
     ptsTo (p + 0x10#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 4) (dualLane s0 s1 5) 0#128 0#128)) ∗
     ptsTo (p + 0x30#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 6) (dualLane s0 s1 7) 0#128 0#128)) ∗
     ptsTo (p + 0x40#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 8) (dualLane s0 s1 9) 0#128 0#128)) ∗
     ptsTo (p + 0x50#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 10) (dualLane s0 s1 11) 0#128 0#128)) ∗
     ptsTo (p + 0x60#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 12) (dualLane s0 s1 13) 0#128 0#128)) ∗
     ptsTo (p + 0x70#64) .full (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 14) (dualLane s0 s1 15) 0#128 0#128))) =
    ptsTo p .full (keccakExtractPrefix 16 s1) := by
  rw [leBytes128_zip2_dual s0 s1 0,
    leBytes128_ld2_s1_dual s0 s1 2, leBytes128_ld2_s1_dual s0 s1 4,
    leBytes128_ld2_s1_dual s0 s1 6, leBytes128_ld2_s1_dual s0 s1 8,
    leBytes128_ld2_s1_dual s0 s1 10, leBytes128_ld2_s1_dual s0 s1 12,
    leBytes128_ld2_s1_dual s0 s1 14]
  exact ptsTo_merge128_16lanes p s1

set_option maxHeartbeats 400000 in
theorem squeeze2_136_128_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqS : Dfrac) (s0 s1 : KeccakState) :
    AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id) (Squeeze2_136Ctx pl)
      (squeeze2_136_128Spec dqS s0 s1) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [squeeze2_136_128Spec, Squeeze2_136Ctx]
  have hpure :
      (CodeAtomLoaded squeeze2_136Atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 96 ∗
        (⌜rb.x2 = 128#64 ∧ rb.x4 = 128#64 ∧ rb.x5 = 128#64⌝ ∗
          ptsTo rb.x0 dqS (packDualState s0 s1) ∗
          ptsToUninit rb.x1 128 ∗ ptsToUninit rb.x3 128)) =
      (⌜rb.x2 = 128#64 ∧ rb.x4 = 128#64 ∧ rb.x5 = 128#64⌝ ∗
        (CodeAtomLoaded squeeze2_136Atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 96 ∗
          ptsTo rb.x0 dqS (packDualState s0 s1) ∗
          ptsToUninit rb.x1 128 ∗ ptsToUninit rb.x3 128)) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun ⟨hx2, hx4, hx5⟩ => ?_
  rw [ptsTo_packDualState_eq_dualRateSlots rb.x0 dqS s0 s1,
    ← ptsTo_merge128_sqz_s0 rb.x1 s0 s1, ← ptsTo_merge128_sqz_s1 rb.x3 s0 s1]
  unfold dualRateSlots
  rw [ptsToUninit_split128 rb.x1, ptsToUninit_split128 rb.x3]
  have hrb : rb = { rb with x2 := 128#64, x4 := 128#64, x5 := 128#64 } := by
    cases rb; simp_all
  conv =>
    arg 3
    rw [show regsOwn rb = regsOwn { rb with x2 := 128#64, x4 := 128#64, x5 := 128#64 } from
      congrArg regsOwn hrb]
  sym_stack_alloc 96
  mlkem_chunk_steps to 0x26c
  sym_stack_free
  sym_ret

/-! ## 3. `load_block<136>` (`136`-Byte Dual-Slice Block Absorption) -/

/-- Persistent loaded context for `load_block<136>` (`0` relocations executed on valid bounds). -/
@[expose] def LoadBlock136Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded loadBlock136Atom pl

instance instSepPersistentLoadBlock136Ctx (pl : LinkPlacement) :
    Carbon.SepPersistent (LoadBlock136Ctx pl) := by
  unfold LoadBlock136Ctx; infer_instance

/-- AAPCS64 contract for `load_block<136>`: absorbs `136`-byte blocks `blk0`, `blk1` at byte offset `off`
    from slice pair `[(p0, len0), (p1, len1)]` into `400`-byte `packDualState s0 s1`. -/
@[expose] def loadBlock136Spec (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x2 = BitVec.ofNat 64 off ∧
      blk0.length = 136 ∧ blk1.length = 136 ∧
      off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧
      len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
      p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full (packDualState s0 s1) ∗
    ptsTo rb.x1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
    ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1
  post := fun rb _ =>
    ptsTo rb.x0 .full (packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)) ∗
    ptsTo rb.x1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
    ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1

theorem loadBlock136Spec_frameX16 (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) :
    (loadBlock136Spec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem loadBlock136Spec_frameX30 (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) :
    (loadBlock136Spec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem getD_keccakXorBlock17_lt {s : KeccakState} {blk : List (BitVec 8)} {idx : Nat}
    (hidx : idx < 17) :
    (keccakXorBlock 17 s blk).getD idx 0#64 = s.getD idx 0#64 ^^^ packLane64 blk (8 * idx) := by
  have hlt25 : idx < 25 := by omega
  unfold keccakXorBlock Array.getD
  simp [hlt25, hidx]

private theorem getD_keccakXorBlock17_ge {s : KeccakState} {blk : List (BitVec 8)} {idx : Nat}
    (hge : 17 ≤ idx) (hlt25 : idx < 25) :
    (keccakXorBlock 17 s blk).getD idx 0#64 = s.getD idx 0#64 := by
  have hnlt : ¬ (idx < 17) := by omega
  unfold keccakXorBlock Array.getD
  simp [hlt25, hnlt]

private theorem dualCapTail17_xorBlock (base : BitVec 64) (dq : Dfrac)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) :
    dualCapTail17 base dq s0 s1 =
      dualCapTail17 base dq (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) := by
  unfold dualCapTail17
  refine congrArg (ptsTo (base + 0x110#64) dq) (congrArg List.flatten ?_)
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  refine congrArg leBytes128 ?_
  have hge : 17 ≤ 17 + i := by omega
  have hlt : 17 + i < 25 := by omega
  apply ext_lane64 <;>
    rw [lane64_dualLane, lane64_dualLane,
      getD_keccakXorBlock17_ge hge hlt, getD_keccakXorBlock17_ge hge hlt]

private theorem lane64_word128_0 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) ⟨0, by decide⟩ = packLane64 bs off := by
  rw [← word64OfBytesLE_eq_packLane64]
  unfold lane64 word128OfBytesLE
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [-BitVec.getLsbD_eq_getElem, hk]

private theorem lane64_word128_1 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) ⟨1, by decide⟩ = packLane64 bs (off + 8) := by
  rw [← word64OfBytesLE_eq_packLane64]
  unfold lane64 word128OfBytesLE
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [-BitVec.getLsbD_eq_getElem, hk, show ¬ (1 * 64 + k < 64) by omega]

private theorem xor_zip1_word128_eq_dualLane (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8))
    (offBytes idx : Nat) (hoff : 8 * idx = offBytes) (hidx : idx < 17) :
    Carbon.evalSimdPermuteVal true 3#2 3#3
        (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes) ^^^
      dualLane s0 s1 idx =
    dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) idx := by
  apply ext_lane64
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_0, getD_keccakXorBlock17_lt hidx,
      hoff, BitVec.xor_comm]
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_0,
      getD_keccakXorBlock17_lt hidx, hoff, BitVec.xor_comm]

private theorem xor_zip2_word128_eq_dualLane (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8))
    (offBytes idx : Nat) (hoff : 8 * idx = offBytes + 8) (hidx : idx < 17) :
    dualLane s0 s1 idx ^^^
      Carbon.evalSimdPermuteVal true 3#2 7#3
        (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes) =
    dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) idx := by
  apply ext_lane64
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_1, getD_keccakXorBlock17_lt hidx, hoff]
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_1,
      getD_keccakXorBlock17_lt hidx, hoff]

private theorem xor_ld1_word64_eq_dualLane16 (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) :
    Arm64.setSimdLane ((word64OfBytesLE blk0 128).zeroExtend 128) 64 1
        ((word64OfBytesLE blk1 128).zeroExtend 128) ^^^
      dualLane s0 s1 16 =
    dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 16 := by
  have hidx : (16 : Nat) < 17 := by decide
  apply ext_lane64
  · rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, word64OfBytesLE_eq_packLane64,
      getD_keccakXorBlock17_lt hidx, show 8 * 16 = 128 from rfl, BitVec.xor_comm]
  · rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, word64OfBytesLE_eq_packLane64,
      getD_keccakXorBlock17_lt hidx, show 8 * 16 = 128 from rfl, BitVec.xor_comm]

private theorem not_bhi_of_le {off k len : Nat} (hk : k ≤ 136) (hle : off + 136 ≤ len)
    (hlen : len < 2 ^ 32)
    (hbr : decide (BitVec.ofNat 64 len < BitVec.ofNat 64 off + BitVec.ofNat 64 k) = true) :
    False := by
  have hpow : (2 : Nat) ^ 32 < 2 ^ 64 := by decide
  have hlen_lt : len < 2 ^ 64 := by omega
  have hlt := of_decide_eq_true hbr
  rw [BitVec.lt_def] at hlt
  have htoNat_lhs : (BitVec.ofNat 64 len).toNat = len := Nat.mod_eq_of_lt hlen_lt
  have htoNat_rhs : (BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = off + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  omega

private theorem getD_readSlice_lt (bs : List (BitVec 8)) (off len i : Nat) (hi : i < len) :
    (Carbon.Pure.readSlice bs off len).getD i 0#8 = bs.getD (off + i) 0#8 := by
  unfold Carbon.Pure.readSlice
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop]

private theorem word32OfBytesLE_readSlice (bs : List (BitVec 8)) (off len k : Nat)
    (hk : k + 4 ≤ len) :
    Arm64.word32OfBytesLE (Carbon.Pure.readSlice bs off len) k =
      Arm64.word32OfBytesLE bs (off + k) := by
  unfold Arm64.word32OfBytesLE
  rw [getD_readSlice_lt bs off len k (by omega),
    getD_readSlice_lt bs off len (k + 1) (by omega),
    getD_readSlice_lt bs off len (k + 2) (by omega),
    getD_readSlice_lt bs off len (k + 3) (by omega)]
  simp only [Nat.add_assoc]

@[simp] theorem word64OfBytesLE_readSlice_8 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (Carbon.Pure.readSlice bs off 8) 0 = word64OfBytesLE bs off := by
  unfold word64OfBytesLE
  rw [word32OfBytesLE_readSlice bs off 8 0 (by decide),
    word32OfBytesLE_readSlice bs off 8 4 (by decide)]
  simp only [Nat.add_zero]

@[simp] theorem word128OfBytesLE_readSlice_16 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE (Carbon.Pure.readSlice bs off 16) 0 = word128OfBytesLE bs off := by
  unfold word128OfBytesLE word64OfBytesLE
  rw [word32OfBytesLE_readSlice bs off 16 0 (by decide),
    word32OfBytesLE_readSlice bs off 16 4 (by decide),
    word32OfBytesLE_readSlice bs off 16 8 (by decide),
    word32OfBytesLE_readSlice bs off 16 12 (by decide)]
  simp only [Nat.add_zero]

@[simp] theorem word128OfBytesLE_readSlice_32_0 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0 = word128OfBytesLE bs off := by
  unfold word128OfBytesLE word64OfBytesLE
  rw [word32OfBytesLE_readSlice bs off 32 0 (by decide),
    word32OfBytesLE_readSlice bs off 32 4 (by decide),
    word32OfBytesLE_readSlice bs off 32 8 (by decide),
    word32OfBytesLE_readSlice bs off 32 12 (by decide)]
  simp only [Nat.add_zero]

@[simp] theorem word128OfBytesLE_readSlice_32_16 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 16 = word128OfBytesLE bs (off + 16) := by
  unfold word128OfBytesLE word64OfBytesLE
  rw [word32OfBytesLE_readSlice bs off 32 16 (by decide),
    word32OfBytesLE_readSlice bs off 32 20 (by decide),
    word32OfBytesLE_readSlice bs off 32 24 (by decide),
    word32OfBytesLE_readSlice bs off 32 28 (by decide)]

private theorem dualRateSlots_xorBlock17 (base : BitVec 64) (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) :
    dualRateSlots base .full (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) =
      (ptsTo base .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 0 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 0 16) 0) ^^^ dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1 ^^^ Carbon.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 0 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 0 16) 0))) ∗
       ptsTo (base + 0x20#64) .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 16 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 16 16) 0) ^^^ dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3 ^^^ Carbon.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 16 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 16 16) 0))) ∗
       ptsTo (base + 0x40#64) .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 32 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 32 16) 0) ^^^ dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5 ^^^ Carbon.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 32 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 32 16) 0))) ∗
       ptsTo (base + 0x60#64) .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 48 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 48 16) 0) ^^^ dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7 ^^^ Carbon.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 48 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 48 16) 0))) ∗
       ptsTo (base + 0x80#64) .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 64 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 64 16) 0) ^^^ dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9 ^^^ Carbon.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 64 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 64 16) 0))) ∗
       ptsTo (base + 0xa0#64) .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 80 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 80 16) 0) ^^^ dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11 ^^^ Carbon.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 80 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 80 16) 0))) ∗
       ptsTo (base + 0xc0#64) .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 96 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 96 16) 0) ^^^ dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13 ^^^ Carbon.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 96 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 96 16) 0))) ∗
       ptsTo (base + 0xe0#64) .full (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 112 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 112 16) 0) ^^^ dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15 ^^^ Carbon.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE (Carbon.Pure.readSlice blk0 112 16) 0) (word128OfBytesLE (Carbon.Pure.readSlice blk1 112 16) 0))) ∗
       ptsTo (base + 0x100#64) .full (leBytes128 (Arm64.setSimdLane ((word64OfBytesLE (Carbon.Pure.readSlice blk0 128 8) 0).zeroExtend 128) 64 1 ((word64OfBytesLE (Carbon.Pure.readSlice blk1 128 8) 0).zeroExtend 128) ^^^ dualLane s0 s1 16)) ∗
       dualCapTail17 base .full s0 s1) := by
  simp only [word128OfBytesLE_readSlice_16, word64OfBytesLE_readSlice_8]
  unfold dualRateSlots
  rw [xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 0 0 rfl (by decide), xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 0 1 rfl (by decide),
    xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 16 2 rfl (by decide), xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 16 3 rfl (by decide),
    xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 32 4 rfl (by decide), xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 32 5 rfl (by decide),
    xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 48 6 rfl (by decide), xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 48 7 rfl (by decide),
    xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 64 8 rfl (by decide), xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 64 9 rfl (by decide),
    xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 80 10 rfl (by decide), xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 80 11 rfl (by decide),
    xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 96 12 rfl (by decide), xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 96 13 rfl (by decide),
    xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 112 14 rfl (by decide), xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 112 15 rfl (by decide),
    xor_ld1_word64_eq_dualLane16 s0 s1 blk0 blk1, dualCapTail17_xorBlock base .full s0 s1 blk0 blk1]

set_option maxHeartbeats 400000 in
theorem load_block_136_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr loadBlock136Atom.id) (LoadBlock136Ctx pl)
      (loadBlock136Spec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [loadBlock136Spec, LoadBlock136Ctx]
  have hpure :
      (CodeAtomLoaded loadBlock136Atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        (⌜rb.x2 = BitVec.ofNat 64 off ∧ blk0.length = 136 ∧ blk1.length = 136 ∧
            off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧ len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
            p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 .full (packDualState s0 s1) ∗ ptsTo rb.x1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
          ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗ ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1)) =
      (⌜rb.x2 = BitVec.ofNat 64 off ∧ blk0.length = 136 ∧ blk1.length = 136 ∧
          off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧ len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
          p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded loadBlock136Atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
          ptsTo rb.x0 .full (packDualState s0 s1) ∗ ptsTo rb.x1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
          ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗ ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1)) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun ⟨hx2, hblk0, hblk1, hle0, hle1, hlt0, hlt1, _hp0, _hp1⟩ => ?_
  rw [ptsTo_packDualState_eq_dualRateSlots rb.x0 .full s0 s1,
    ptsTo_packDualState_eq_dualRateSlots rb.x0 .full (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1),
    dualRateSlots_xorBlock17 rb.x0 s0 s1 blk0 blk1]
  unfold dualRateSlots keccakSlicePairBytes
  have hrb : rb = { rb with x2 := BitVec.ofNat 64 off } := by cases rb; simp_all
  conv => arg 3; rw [show regsOwn rb = regsOwn { rb with x2 := BitVec.ofNat 64 off } from congrArg regsOwn hrb]
  sym_stack_alloc 16
  have ha0_10 : p0 + (BitVec.ofNat 64 off + 0x10#64) = (p0 + BitVec.ofNat 64 off) + 0x10#64 := (BitVec.add_assoc _ _ _).symm
  have ha1_10 : p1 + (BitVec.ofNat 64 off + 0x10#64) = (p1 + BitVec.ofNat 64 off) + 0x10#64 := (BitVec.add_assoc _ _ _).symm
  have ha0_20 : p0 + (BitVec.ofNat 64 off + 0x20#64) = (p0 + BitVec.ofNat 64 off) + 0x20#64 := (BitVec.add_assoc _ _ _).symm
  have ha1_20 : p1 + (BitVec.ofNat 64 off + 0x20#64) = (p1 + BitVec.ofNat 64 off) + 0x20#64 := (BitVec.add_assoc _ _ _).symm
  have ha0_30 : p0 + (BitVec.ofNat 64 off + 0x30#64) = (p0 + BitVec.ofNat 64 off) + 0x30#64 := (BitVec.add_assoc _ _ _).symm
  have ha1_30 : p1 + (BitVec.ofNat 64 off + 0x30#64) = (p1 + BitVec.ofNat 64 off) + 0x30#64 := (BitVec.add_assoc _ _ _).symm
  have ha0_40 : p0 + (BitVec.ofNat 64 off + 0x40#64) = (p0 + BitVec.ofNat 64 off) + 0x40#64 := (BitVec.add_assoc _ _ _).symm
  have ha1_40 : p1 + (BitVec.ofNat 64 off + 0x40#64) = (p1 + BitVec.ofNat 64 off) + 0x40#64 := (BitVec.add_assoc _ _ _).symm
  have ha0_50 : p0 + (BitVec.ofNat 64 off + 0x50#64) = (p0 + BitVec.ofNat 64 off) + 0x50#64 := (BitVec.add_assoc _ _ _).symm
  have ha1_50 : p1 + (BitVec.ofNat 64 off + 0x50#64) = (p1 + BitVec.ofNat 64 off) + 0x50#64 := (BitVec.add_assoc _ _ _).symm
  have ha0_60 : p0 + (BitVec.ofNat 64 off + 0x60#64) = (p0 + BitVec.ofNat 64 off) + 0x60#64 := (BitVec.add_assoc _ _ _).symm
  have ha1_60 : p1 + (BitVec.ofNat 64 off + 0x60#64) = (p1 + BitVec.ofNat 64 off) + 0x60#64 := (BitVec.add_assoc _ _ _).symm
  have ha0_70 : p0 + (BitVec.ofNat 64 off + 0x70#64) = (p0 + BitVec.ofNat 64 off) + 0x70#64 := (BitVec.add_assoc _ _ _).symm
  have ha1_70 : p1 + (BitVec.ofNat 64 off + 0x70#64) = (p1 + BitVec.ofNat 64 off) + 0x70#64 := (BitVec.add_assoc _ _ _).symm
  have ha0_80 : p0 + (BitVec.ofNat 64 off + 0x80#64) = (p0 + BitVec.ofNat 64 off) + 0x80#64 := (BitVec.add_assoc _ _ _).symm
  have ha1_80 : p1 + (BitVec.ofNat 64 off + 0x80#64) = (p1 + BitVec.ofNat 64 off) + 0x80#64 := (BitVec.add_assoc _ _ _).symm
  mlkem_chunk_steps to 0x18
  sym_branch hb0; · exact False.elim (not_bhi_of_le (by decide) hle0 hlt0 hb0)
  mlkem_chunk_steps to 0x24
  sym_branch hb1; · exact False.elim (not_bhi_of_le (by decide) hle1 hlt1 hb1)
  mlkem_chunk_steps to 0x58
  sym_branch hb2; · exact False.elim (not_bhi_of_le (by decide) hle0 hlt0 hb2)
  mlkem_chunk_steps to 0x60
  sym_branch hb3; · exact False.elim (not_bhi_of_le (by decide) hle1 hlt1 hb3)
  mlkem_chunk_steps to 0x90
  sym_branch hb4; · exact False.elim (not_bhi_of_le (by decide) hle0 hlt0 hb4)
  mlkem_chunk_steps to 0x98
  sym_branch hb5; · exact False.elim (not_bhi_of_le (by decide) hle1 hlt1 hb5)
  mlkem_chunk_steps to 0xc8
  sym_branch hb6; · exact False.elim (not_bhi_of_le (by decide) hle0 hlt0 hb6)
  mlkem_chunk_steps to 0xd0
  sym_branch hb7; · exact False.elim (not_bhi_of_le (by decide) hle1 hlt1 hb7)
  mlkem_chunk_steps to 0x100
  sym_branch hb8; · exact False.elim (not_bhi_of_le (by decide) hle0 hlt0 hb8)
  mlkem_chunk_steps to 0x108
  sym_branch hb9; · exact False.elim (not_bhi_of_le (by decide) hle1 hlt1 hb9)
  mlkem_chunk_steps to 0x138
  sym_branch hb10; · exact False.elim (not_bhi_of_le (by decide) hle0 hlt0 hb10)
  mlkem_chunk_steps to 0x140
  sym_branch hb11; · exact False.elim (not_bhi_of_le (by decide) hle1 hlt1 hb11)
  mlkem_chunk_steps to 0x170
  sym_branch hb12; · exact False.elim (not_bhi_of_le (by decide) hle0 hlt0 hb12)
  mlkem_chunk_steps to 0x178
  sym_branch hb13; · exact False.elim (not_bhi_of_le (by decide) hle1 hlt1 hb13)
  mlkem_chunk_steps to 0x1a8
  sym_branch hb14; · exact False.elim (not_bhi_of_le (by decide) hle0 hlt0 hb14)
  mlkem_chunk_steps to 0x1b0
  sym_branch hb15; · exact False.elim (not_bhi_of_le (by decide) hle1 hlt1 hb15)
  mlkem_chunk_steps to 0x1e0
  sym_branch hb16; · exact False.elim (not_bhi_of_le (by decide) hle0 hlt0 hb16)
  mlkem_chunk_steps to 0x1e8
  sym_branch hb17; · exact False.elim (not_bhi_of_le (by decide) hle1 hlt1 hb17)
  mlkem_chunk_steps to 0x208
  sym_stack_free
  sym_ret

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze
