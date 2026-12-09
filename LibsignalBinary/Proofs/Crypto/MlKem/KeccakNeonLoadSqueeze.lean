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
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import ProofLib.IPM
import GeneratedLean.VDec.MlkemKeccakLoadBlock136Decomp
import GeneratedLean.VDec.MlkemKeccakSqueeze2_136Decomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs

/-!
# Dual-Lane NEON `load_block<136>` & `squeeze2<136>` Proofs (`KeccakNeonLoadSqueeze`)

Proves `0-sorry` AAPCS64 `AbiCallOk` contracts on ProofLib V2 for the two `libcrux_sha3`
rate-`136` helper atoms:
- `loadBlock136Atom` (`load_block<136>`): absorbs `136`-byte blocks from two input slices into a
  400-byte dual-lane `KeccakState<2, uint64x2_t>` (`packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)`).
- `squeeze2_136Atom` (`squeeze2<136>`): extracts `32`-byte (`SHA3-256`, `SHAKE-256(32)`) and
  `128`-byte (`SHAKE-256(128)`) prefixes of `keccakExtractRate 17 s0` and `keccakExtractRate 17 s1`
  via `LD2 {v0.2d, v1.2d}` (`Op.loadVecN true 2` + `PureOp.simdDeinterleave`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze

open Arm64 (
  leBytes128 word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiSpec AbiCallOk Entails SepProp SepPersistent ptsTo ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt abiCallOk_of_fnSpecAt)
open VDec.V2 (CallCfg checkFnCallSpecShape)
open GeneratedLean.VDec.MlkemKeccakLoadBlock136Decomp (
  mlkemKeccakLoadBlock136MachCFG mlkemKeccakLoadBlock136Hints
  mlkemKeccakLoadBlock136IR mlkemKeccakLoadBlock136_decompiled
)
open GeneratedLean.VDec.MlkemKeccakSqueeze2_136Decomp (
  mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints
  mlkemKeccakSqueeze2_136IR mlkemKeccakSqueeze2_136_decompiled
)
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
  keccakSlicePairBytes keccakSlicePairBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  liftFn_abiCallOk_liveVen noLiveVen_of_empty
  word128OfBytesLE_leBytes128_append_0 word128OfBytesLE_leBytes128_append_16
  wpOps_load64_slice wpOps_loadD_slice wpOps_loadQ_slice
  wpOps_loadQ_of_ptsTo32 wpOps_loadPairQ_of_ptsTo32 wpOps_storePairQ_of_ptsTo32
)

/-! ## 1. Prefix Extraction & Dual-State Slot Splitting -/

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
  rw [AtomSep.ptsTo_append (by omega), hxs]

theorem ptsTo_packDualState_eq_dualRateSlots (base : BitVec 64) (dq : Dfrac)
    (s0 s1 : KeccakState) :
    ptsTo base dq (packDualState s0 s1) = dualRateSlots base dq s0 s1 := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := AtomSep.Pure.leBytes128_length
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
    SepPersistent (Squeeze2_136Ctx pl) := by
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

private theorem leBytes128_zip1_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) =
      unpackLane64 (s0.getD k 0#64) ++ unpackLane64 (s0.getD (k + 1) 0#64) := by
  change leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) = _
  rw [zip1_2d_pack, lane64_dualLane, lane64_dualLane]
  exact leBytes128_pack2x64 _ _

private theorem leBytes128_zip2_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) =
      unpackLane64 (s1.getD k 0#64) ++ unpackLane64 (s1.getD (k + 1) 0#64) := by
  change leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) = _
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
  rw [hp, ← AtomSep.ptsTo_append hbnd]
  refine congrArg (ptsTo p .full) ?_
  unfold keccakExtractPrefix
  simp [show List.range 4 = [0, 1, 2, 3] from rfl]

private theorem ptsTo_merge32_sqz (p : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo p .full
        (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
      ptsTo (p + 16#64) .full
        (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128))) =
    ptsTo p .full (keccakExtractPrefix 4 s0) := by
  rw [leBytes128_zip1_dual s0 s1 0, leBytes128_ld2_s0_dual s0 s1 2]
  exact ptsTo_merge32_unpack p s0

private theorem ptsTo_merge32_sqz_s1 (p : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo p .full
        (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
      ptsTo (p + 16#64) .full
        (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128))) =
    ptsTo p .full (keccakExtractPrefix 4 s1) := by
  rw [leBytes128_zip2_dual s0 s1 0, leBytes128_ld2_s1_dual s0 s1 2]
  exact ptsTo_merge32_unpack p s1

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
    fun a n _ => AtomSep.ptsToUninit_add (by omega)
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
    unfold keccakExtractPrefix; rfl
  symm; rw [hexpand]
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

private theorem squeeze2_chkShape :
    checkFnCallSpecShape mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints
      mlkemKeccakSqueeze2_136IR (CallSig.c 6 0).argLocs (CallSig.c 6 0).retLocs = true := by
  decide

private abbrev squeeze2_136_32CallSpec (dqS : Dfrac) (s0 s1 : KeccakState) : CallSpec :=
  CallSpec.fn6_void (stackNeed := 96)
    (pre := fun a0 a1 a2 a3 a4 a5 =>
      ⌜a2 = 32#64 ∧ a4 = 32#64 ∧ a5 = 32#64⌝ ∗
      ptsTo a0 dqS (packDualState s0 s1) ∗
      ptsToUninit a1 32 ∗ ptsToUninit a3 32)
    (post := fun a0 a1 _ a3 _ _ =>
      ptsTo a0 dqS (packDualState s0 s1) ∗
      ptsTo a1 .full (keccakExtractPrefix 4 s0) ∗
      ptsTo a3 .full (keccakExtractPrefix 4 s1))

private abbrev squeeze2_136_128CallSpec (dqS : Dfrac) (s0 s1 : KeccakState) : CallSpec :=
  CallSpec.fn6_void (stackNeed := 96)
    (pre := fun a0 a1 a2 a3 a4 a5 =>
      ⌜a2 = 128#64 ∧ a4 = 128#64 ∧ a5 = 128#64⌝ ∗
      ptsTo a0 dqS (packDualState s0 s1) ∗
      ptsToUninit a1 128 ∗ ptsToUninit a3 128)
    (post := fun a0 a1 _ a3 _ _ =>
      ptsTo a0 dqS (packDualState s0 s1) ∗
      ptsTo a1 .full (keccakExtractPrefix 16 s0) ∗
      ptsTo a3 .full (keccakExtractPrefix 16 s1))

theorem squeeze2_136_32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqS : Dfrac) (s0 s1 : KeccakState) :
    AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id) (Squeeze2_136Ctx pl)
      (squeeze2_136_32Spec dqS s0 s1) := by
  refine liftFn_abiCallOk_liveVen
    squeeze2_136Atom mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints
    mlkemKeccakSqueeze2_136IR (squeeze2_136_32CallSpec dqS s0 s1) 0
    Entails.rfl noLiveVen_of_empty mlkemKeccakSqueeze2_136_decompiled ?_
    (hstack := by dsimp [squeeze2_136_32CallSpec, CallSpec.fn6_void, CallSig.c]; rfl)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    (hchkShape := squeeze2_chkShape)
  v2_start as [#hctx [%hp hS hu1 hu3]]
  rcases hp with ⟨ha2, ha4, ha5⟩
  subst ha2; subst ha4; subst ha5
  have hSsplit := ptsTo_packDualState_eq_head4 a0 dqS s0 s1
  have hu1split : ptsToUninit a1 32 = (ptsToUninit a1 16 ∗ ptsToUninit (a1 + 16#64) 16) :=
    show ptsToUninit a1 (16 + 16) = _ from AtomSep.ptsToUninit_add (by decide)
  have hu3split : ptsToUninit a3 32 = (ptsToUninit a3 16 ∗ ptsToUninit (a3 + 16#64) 16) :=
    show ptsToUninit a3 (16 + 16) = _ from AtomSep.ptsToUninit_add (by decide)
  iDestruct (Entails.of_eq hSsplit) with [hS] as [hS01 hS23 hTail4]
  iDestruct (Entails.of_eq hu1split) with [hu1] as [hu1_0 hu1_1]
  iDestruct (Entails.of_eq hu3split) with [hu3] as [hu3_0 hu3_1]
  -- B0: loadPairQ lanes 0..1, zip1 -> storeQ a1
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 0) (b := dualLane s0 s1 1))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS01]; · iExact hS01
  iIntros hS01
  wp_steps
  wp_branch hcbz; · exfalso; revert hcbz; decide
  -- B1: zip2 -> storeQ a3
  wp_steps
  wp_branch hb1; · exfalso; revert hb1; decide
  -- B2: LD2 {v0.2d, v1.2d}, [a0 + 0x20] via wp_steps (.loadVecN true 2) -> storeQ (a1 + 0x10)
  wp_steps
  wp_branch hb2; · exfalso; revert hb2; decide
  -- B3: storeQ (a3 + 0x10), EQ (2 == 2) -> B22
  wp_steps
  wp_branch hb3
  · -- B22: rem = 32 &&& 0xf = 0 <= 8 -> B26 -> B31 -> ret
    wp_steps
    wp_branch hb22
    · wp_steps
      wp_branch hb26
      · wp_ret
        iDestruct (Entails.of_eq hSsplit.symm) with [hS01 hS23 hTail4] as hS'
        rw [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
        iDestruct (Entails.of_eq (ptsTo_merge32_sqz a1 s0 s1)) with [hu1_0 hu1_1] as ho1
        iDestruct (Entails.of_eq (ptsTo_merge32_sqz_s1 a3 s0 s1)) with [hu3_0 hu3_1] as ho3
        iFrame
      · exfalso; revert hb26; decide
    · exfalso; revert hb22; decide
  · exfalso; revert hb3; decide

private abbrev sqzCfg (pl : LinkPlacement) : CallCfg :=
  CallCfg.ofFn pl mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints 0

private theorem sqz128_b17_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dqS : Dfrac} {a0 a1 a3 : BitVec 64} {s0 s1 : KeccakState} :
    ((ptsTo (a0 + 0xc0#64) dqS (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
      ptsTo (a0 + 0xe0#64) dqS (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
      ptsToUninit (a1 + 0x60#64) 16 ∗ ptsToUninit (a1 + 0x70#64) 16 ∗
      ptsToUninit (a3 + 0x60#64) 16 ∗ ptsToUninit (a3 + 0x70#64) 16) ∗
     ((ptsTo (a0 + 0xc0#64) dqS (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
       ptsTo (a0 + 0xe0#64) dqS (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
       ptsTo (a1 + 0x60#64) .full (unpackLane64 (s0.getD 12 0#64) ++ unpackLane64 (s0.getD 13 0#64)) ∗
       ptsTo (a1 + 0x70#64) .full (unpackLane64 (s0.getD 14 0#64) ++ unpackLane64 (s0.getD 15 0#64)) ∗
       ptsTo (a3 + 0x60#64) .full (unpackLane64 (s1.getD 12 0#64) ++ unpackLane64 (s1.getD 13 0#64)) ∗
       ptsTo (a3 + 0x70#64) .full (unpackLane64 (s1.getD 14 0#64) ++ unpackLane64 (s1.getD 15 0#64)))
      -∗ post [])) ⊢
    VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 17
      [.i64 a0, .i64 8#64, .i64 a1, .i64 8#64, .i64 a3, .i64 128#64, .i64 128#64] tailPost := by
  iStart as [[hS1213 hS1415 hu1_6 hu1_7 hu3_6 hu3_7] hpost]
  -- B17..B19: lanes 12..13
  wp_steps
  iApply (wpOps_loadQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 12) (b := dualLane s0 s1 13))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS1213]; · iExact hS1213
  iIntros hS1213
  wp_steps
  simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
  wp_branch h17; · exfalso; revert h17; decide
  wp_steps
  wp_branch h18; · exfalso; revert h18; decide
  wp_steps
  wp_branch h19; · exfalso; revert h19; decide
  -- B20..B21: lanes 14..15
  wp_steps
  iApply (wpOps_loadQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 14) (b := dualLane s0 s1 15))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS1415]; · iExact hS1415
  iIntros hS1415
  wp_steps
  simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
  wp_branch h20; · exfalso; revert h20; decide
  wp_steps; wp_jump
  -- B22 -> B26 -> B31 -> ret
  wp_steps
  wp_branch hb22
  · wp_steps
    wp_branch hb26
    · wp_ret
      iApply hpost
      rw [← leBytes128_ld2_s0_dual s0 s1 12, ← leBytes128_ld2_s0_dual s0 s1 14,
        ← leBytes128_ld2_s1_dual s0 s1 12, ← leBytes128_ld2_s1_dual s0 s1 14]
      iFrame
    · exfalso; revert hb26; decide
  · exfalso; revert hb22; decide

private theorem sqz128_b11_to_b17 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dqS : Dfrac} {a0 a1 a3 : BitVec 64} {s0 s1 : KeccakState} :
    ((ptsTo (a0 + 0x80#64) dqS (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
      ptsTo (a0 + 0xa0#64) dqS (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
      ptsToUninit (a1 + 0x40#64) 16 ∗ ptsToUninit (a1 + 0x50#64) 16 ∗
      ptsToUninit (a3 + 0x40#64) 16 ∗ ptsToUninit (a3 + 0x50#64) 16) ∗
     ((ptsTo (a0 + 0x80#64) dqS (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
       ptsTo (a0 + 0xa0#64) dqS (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
       ptsTo (a1 + 0x40#64) .full (unpackLane64 (s0.getD 8 0#64) ++ unpackLane64 (s0.getD 9 0#64)) ∗
       ptsTo (a1 + 0x50#64) .full (unpackLane64 (s0.getD 10 0#64) ++ unpackLane64 (s0.getD 11 0#64)) ∗
       ptsTo (a3 + 0x40#64) .full (unpackLane64 (s1.getD 8 0#64) ++ unpackLane64 (s1.getD 9 0#64)) ∗
       ptsTo (a3 + 0x50#64) .full (unpackLane64 (s1.getD 10 0#64) ++ unpackLane64 (s1.getD 11 0#64)))
      -∗ VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 17
        [.i64 a0, .i64 8#64, .i64 a1, .i64 8#64, .i64 a3, .i64 128#64, .i64 128#64] tailPost)) ⊢
    VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 11
      [.i64 a0, .i64 8#64, .i64 a1, .i64 8#64, .i64 a3, .i64 128#64, .i64 128#64] tailPost := by
  iStart as [[hS89 hS1011 hu1_4 hu1_5 hu3_4 hu3_5] hnext]
  -- B11..B13: lanes 8..9
  wp_steps
  iApply (wpOps_loadQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 8) (b := dualLane s0 s1 9))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS89]; · iExact hS89
  iIntros hS89
  wp_steps
  simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
  wp_branch h11; · exfalso; revert h11; decide
  wp_steps
  wp_branch h12; · exfalso; revert h12; decide
  wp_steps
  wp_branch h13; · exfalso; revert h13; decide
  -- B14..B16: lanes 10..11
  wp_steps
  iApply (wpOps_loadQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 10) (b := dualLane s0 s1 11))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS1011]; · iExact hS1011
  iIntros hS1011
  wp_steps
  simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
  wp_branch h14; · exfalso; revert h14; decide
  wp_steps
  wp_branch h15; · exfalso; revert h15; decide
  wp_steps
  wp_branch h16; · exfalso; revert h16; decide
  iApply hnext
  rw [← leBytes128_ld2_s0_dual s0 s1 8, ← leBytes128_ld2_s0_dual s0 s1 10,
    ← leBytes128_ld2_s1_dual s0 s1 8, ← leBytes128_ld2_s1_dual s0 s1 10]
  iFrame

private theorem sqz128_b5_to_b11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dqS : Dfrac} {a0 a1 a3 : BitVec 64} {s0 s1 : KeccakState} :
    ((ptsTo (a0 + 0x40#64) dqS (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
      ptsTo (a0 + 0x60#64) dqS (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
      ptsToUninit (a1 + 0x20#64) 16 ∗ ptsToUninit (a1 + 0x30#64) 16 ∗
      ptsToUninit (a3 + 0x20#64) 16 ∗ ptsToUninit (a3 + 0x30#64) 16) ∗
     ((ptsTo (a0 + 0x40#64) dqS (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
       ptsTo (a0 + 0x60#64) dqS (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
       ptsTo (a1 + 0x20#64) .full (unpackLane64 (s0.getD 4 0#64) ++ unpackLane64 (s0.getD 5 0#64)) ∗
       ptsTo (a1 + 0x30#64) .full (unpackLane64 (s0.getD 6 0#64) ++ unpackLane64 (s0.getD 7 0#64)) ∗
       ptsTo (a3 + 0x20#64) .full (unpackLane64 (s1.getD 4 0#64) ++ unpackLane64 (s1.getD 5 0#64)) ∗
       ptsTo (a3 + 0x30#64) .full (unpackLane64 (s1.getD 6 0#64) ++ unpackLane64 (s1.getD 7 0#64)))
      -∗ VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 11
        [.i64 a0, .i64 8#64, .i64 a1, .i64 8#64, .i64 a3, .i64 128#64, .i64 128#64] tailPost)) ⊢
    VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 5
      [.i64 a0, .i64 8#64, .i64 a1, .i64 8#64, .i64 a3, .i64 128#64, .i64 128#64] tailPost := by
  iStart as [[hS45 hS67 hu1_2 hu1_3 hu3_2 hu3_3] hnext]
  -- B5..B7: lanes 4..5
  wp_steps
  iApply (wpOps_loadQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 4) (b := dualLane s0 s1 5))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS45]; · iExact hS45
  iIntros hS45
  wp_steps
  simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
  wp_branch h5; · exfalso; revert h5; decide
  wp_steps
  wp_branch h6; · exfalso; revert h6; decide
  wp_steps
  wp_branch h7; · exfalso; revert h7; decide
  -- B8..B10: lanes 6..7
  wp_steps
  iApply (wpOps_loadQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 6) (b := dualLane s0 s1 7))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS67]; · iExact hS67
  iIntros hS67
  wp_steps
  simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
  wp_branch h8; · exfalso; revert h8; decide
  wp_steps
  wp_branch h9; · exfalso; revert h9; decide
  wp_steps
  wp_branch h10; · exfalso; revert h10; decide
  iApply hnext
  rw [← leBytes128_ld2_s0_dual s0 s1 4, ← leBytes128_ld2_s0_dual s0 s1 6,
    ← leBytes128_ld2_s1_dual s0 s1 4, ← leBytes128_ld2_s1_dual s0 s1 6]
  iFrame

private theorem sqz128_b0_to_b5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dqS : Dfrac} {a0 a1 a3 : BitVec 64} {s0 s1 : KeccakState} :
    ((ptsTo a0 dqS (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
      ptsTo (a0 + 0x20#64) dqS (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
      ptsToUninit a1 16 ∗ ptsToUninit (a1 + 0x10#64) 16 ∗
      ptsToUninit a3 16 ∗ ptsToUninit (a3 + 0x10#64) 16) ∗
     ((ptsTo a0 dqS (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
       ptsTo (a0 + 0x20#64) dqS (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
       ptsTo a1 .full (unpackLane64 (s0.getD 0 0#64) ++ unpackLane64 (s0.getD 1 0#64)) ∗
       ptsTo (a1 + 0x10#64) .full (unpackLane64 (s0.getD 2 0#64) ++ unpackLane64 (s0.getD 3 0#64)) ∗
       ptsTo a3 .full (unpackLane64 (s1.getD 0 0#64) ++ unpackLane64 (s1.getD 1 0#64)) ∗
       ptsTo (a3 + 0x10#64) .full (unpackLane64 (s1.getD 2 0#64) ++ unpackLane64 (s1.getD 3 0#64)))
      -∗ VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 5
        [.i64 a0, .i64 8#64, .i64 a1, .i64 8#64, .i64 a3, .i64 128#64, .i64 128#64] tailPost)) ⊢
    VDec.V2.wpBlock onExit (sqzCfg pl) mlkemKeccakSqueeze2_136IR ab post 0
      [.i64 a0, .i64 a1, .i64 128#64, .i64 a3, .i64 128#64, .i64 128#64] tailPost := by
  iStart as [[hS01 hS23 hu1_0 hu1_1 hu3_0 hu3_1] hnext]
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := dqS) (a := dualLane s0 s1 0) (b := dualLane s0 s1 1))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS01]; · iExact hS01
  iIntros hS01
  wp_steps
  wp_branch hcbz; · exfalso; revert hcbz; decide
  wp_steps
  wp_branch hb1; · exfalso; revert hb1; decide
  wp_steps
  simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
  wp_branch hb2; · exfalso; revert hb2; decide
  wp_steps
  wp_branch hb3; · exfalso; revert hb3; decide
  wp_steps
  wp_branch hb4; · exfalso; revert hb4; decide
  rw [show (128#64 >>> 4) = 8#64 from rfl]
  iApply hnext
  rw [← leBytes128_zip1_dual s0 s1 0, ← leBytes128_ld2_s0_dual s0 s1 2,
    ← leBytes128_zip2_dual s0 s1 0, ← leBytes128_ld2_s1_dual s0 s1 2]
  iFrame

private theorem sqz128_split_4groups (a0 a1 a3 : BitVec 64) (dqS : Dfrac) (s0 s1 : KeccakState) :
    (ptsTo a0 dqS (packDualState s0 s1) ∗ ptsToUninit a1 128 ∗ ptsToUninit a3 128) =
    ((ptsTo a0 dqS (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
      ptsTo (a0 + 0x20#64) dqS (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
      ptsToUninit a1 16 ∗ ptsToUninit (a1 + 0x10#64) 16 ∗
      ptsToUninit a3 16 ∗ ptsToUninit (a3 + 0x10#64) 16) ∗
     (ptsTo (a0 + 0x40#64) dqS (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
      ptsTo (a0 + 0x60#64) dqS (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
      ptsToUninit (a1 + 0x20#64) 16 ∗ ptsToUninit (a1 + 0x30#64) 16 ∗
      ptsToUninit (a3 + 0x20#64) 16 ∗ ptsToUninit (a3 + 0x30#64) 16) ∗
     (ptsTo (a0 + 0x80#64) dqS (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
      ptsTo (a0 + 0xa0#64) dqS (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
      ptsToUninit (a1 + 0x40#64) 16 ∗ ptsToUninit (a1 + 0x50#64) 16 ∗
      ptsToUninit (a3 + 0x40#64) 16 ∗ ptsToUninit (a3 + 0x50#64) 16) ∗
     (ptsTo (a0 + 0xc0#64) dqS (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
      ptsTo (a0 + 0xe0#64) dqS (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
      ptsToUninit (a1 + 0x60#64) 16 ∗ ptsToUninit (a1 + 0x70#64) 16 ∗
      ptsToUninit (a3 + 0x60#64) 16 ∗ ptsToUninit (a3 + 0x70#64) 16) ∗
     (ptsTo (a0 + 0x100#64) dqS (leBytes128 (dualLane s0 s1 16)) ∗
      dualCapTail17 a0 dqS s0 s1)) := by
  rw [ptsTo_packDualState_eq_dualRateSlots a0 dqS s0 s1, ptsToUninit_split128 a1, ptsToUninit_split128 a3]
  unfold dualRateSlots
  exact Entails.antisymm (by iStart as [[a b c d e f g h i j] [k l m n o p q r] [s t u v w x y z]]; iFrame)
    (by iStart as [[a b k l s t] [c d m n u v] [e f o p w x] [g h q r y z] [i j]]; iFrame)

private theorem sqz128_merge_4groups (a0 a1 a3 : BitVec 64) (dqS : Dfrac) (s0 s1 : KeccakState) :
    ((ptsTo a0 dqS (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
      ptsTo (a0 + 0x20#64) dqS (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
      ptsTo a1 .full (unpackLane64 (s0.getD 0 0#64) ++ unpackLane64 (s0.getD 1 0#64)) ∗
      ptsTo (a1 + 0x10#64) .full (unpackLane64 (s0.getD 2 0#64) ++ unpackLane64 (s0.getD 3 0#64)) ∗
      ptsTo a3 .full (unpackLane64 (s1.getD 0 0#64) ++ unpackLane64 (s1.getD 1 0#64)) ∗
      ptsTo (a3 + 0x10#64) .full (unpackLane64 (s1.getD 2 0#64) ++ unpackLane64 (s1.getD 3 0#64))) ∗
     (ptsTo (a0 + 0x40#64) dqS (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
      ptsTo (a0 + 0x60#64) dqS (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
      ptsTo (a1 + 0x20#64) .full (unpackLane64 (s0.getD 4 0#64) ++ unpackLane64 (s0.getD 5 0#64)) ∗
      ptsTo (a1 + 0x30#64) .full (unpackLane64 (s0.getD 6 0#64) ++ unpackLane64 (s0.getD 7 0#64)) ∗
      ptsTo (a3 + 0x20#64) .full (unpackLane64 (s1.getD 4 0#64) ++ unpackLane64 (s1.getD 5 0#64)) ∗
      ptsTo (a3 + 0x30#64) .full (unpackLane64 (s1.getD 6 0#64) ++ unpackLane64 (s1.getD 7 0#64))) ∗
     (ptsTo (a0 + 0x80#64) dqS (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
      ptsTo (a0 + 0xa0#64) dqS (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
      ptsTo (a1 + 0x40#64) .full (unpackLane64 (s0.getD 8 0#64) ++ unpackLane64 (s0.getD 9 0#64)) ∗
      ptsTo (a1 + 0x50#64) .full (unpackLane64 (s0.getD 10 0#64) ++ unpackLane64 (s0.getD 11 0#64)) ∗
      ptsTo (a3 + 0x40#64) .full (unpackLane64 (s1.getD 8 0#64) ++ unpackLane64 (s1.getD 9 0#64)) ∗
      ptsTo (a3 + 0x50#64) .full (unpackLane64 (s1.getD 10 0#64) ++ unpackLane64 (s1.getD 11 0#64))) ∗
     (ptsTo (a0 + 0xc0#64) dqS (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
      ptsTo (a0 + 0xe0#64) dqS (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
      ptsTo (a1 + 0x60#64) .full (unpackLane64 (s0.getD 12 0#64) ++ unpackLane64 (s0.getD 13 0#64)) ∗
      ptsTo (a1 + 0x70#64) .full (unpackLane64 (s0.getD 14 0#64) ++ unpackLane64 (s0.getD 15 0#64)) ∗
      ptsTo (a3 + 0x60#64) .full (unpackLane64 (s1.getD 12 0#64) ++ unpackLane64 (s1.getD 13 0#64)) ∗
      ptsTo (a3 + 0x70#64) .full (unpackLane64 (s1.getD 14 0#64) ++ unpackLane64 (s1.getD 15 0#64))) ∗
     (ptsTo (a0 + 0x100#64) dqS (leBytes128 (dualLane s0 s1 16)) ∗
      dualCapTail17 a0 dqS s0 s1)) ⊢
    (ptsTo a0 dqS (packDualState s0 s1) ∗
     ptsTo a1 .full (keccakExtractPrefix 16 s0) ∗
     ptsTo a3 .full (keccakExtractPrefix 16 s1)) := by
  rw [ptsTo_packDualState_eq_dualRateSlots a0 dqS s0 s1,
    ← ptsTo_merge128_16lanes a1 s0, ← ptsTo_merge128_16lanes a3 s1]
  unfold dualRateSlots
  iStart as [[a b k l s t] [c d m n u v] [e f o p w x] [g h q r y z] [i j]]
  iFrame

theorem squeeze2_136_128_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqS : Dfrac) (s0 s1 : KeccakState) :
    AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id) (Squeeze2_136Ctx pl)
      (squeeze2_136_128Spec dqS s0 s1) := by
  refine liftFn_abiCallOk_liveVen
    squeeze2_136Atom mlkemKeccakSqueeze2_136MachCFG mlkemKeccakSqueeze2_136Hints
    mlkemKeccakSqueeze2_136IR (squeeze2_136_128CallSpec dqS s0 s1) 0
    Entails.rfl noLiveVen_of_empty mlkemKeccakSqueeze2_136_decompiled ?_
    (hstack := by dsimp [squeeze2_136_128CallSpec, CallSpec.fn6_void, CallSig.c]; rfl)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    (hchkShape := squeeze2_chkShape)
  v2_start as [#hctx [%hp hS hu1 hu3]]
  rcases hp with ⟨ha2, ha4, ha5⟩
  subst ha2; subst ha4; subst ha5
  iDestruct (Entails.of_eq (sqz128_split_4groups a0 a1 a3 dqS s0 s1)) with [hS hu1 hu3] as
    [hg0 hg1 hg2 hg3 htail]
  iApply (sqz128_b0_to_b5 (pl := pl) (dqS := dqS) (a0 := a0) (a1 := a1) (a3 := a3) (s0 := s0) (s1 := s1))
  iSplitL [hg0]; · iExact hg0
  iIntros hg0
  iApply (sqz128_b5_to_b11 (pl := pl) (dqS := dqS) (a0 := a0) (a1 := a1) (a3 := a3) (s0 := s0) (s1 := s1))
  iSplitL [hg1]; · iExact hg1
  iIntros hg1
  iApply (sqz128_b11_to_b17 (pl := pl) (dqS := dqS) (a0 := a0) (a1 := a1) (a3 := a3) (s0 := s0) (s1 := s1))
  iSplitL [hg2]; · iExact hg2
  iIntros hg2
  iApply (sqz128_b17_to_end (pl := pl) (dqS := dqS) (a0 := a0) (a1 := a1) (a3 := a3) (s0 := s0) (s1 := s1))
  iSplitL [hg3]; · iExact hg3
  iIntros hg3
  rw [AtomSep.sepConj_emp]
  iApply (sqz128_merge_4groups a0 a1 a3 dqS s0 s1)
  iFrame

/-! ## 3. `load_block<136>` (`136`-Byte Dual-Slice Block Absorption) -/

/-- Persistent loaded context for `load_block<136>` (`0` relocations executed on valid bounds). -/
@[expose] def LoadBlock136Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded loadBlock136Atom pl

instance instSepPersistentLoadBlock136Ctx (pl : LinkPlacement) :
    SepPersistent (LoadBlock136Ctx pl) := by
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
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (VDec.IR.evalSimdPermuteVal true 3#2 3#3
        (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes))
      (dualLane s0 s1 idx) 0#128 =
    dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) idx := by
  change AtomSep.evalSimdPermuteVal true 3#2 3#3
      (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes) ^^^
    dualLane s0 s1 idx = _
  apply ext_lane64
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_0, getD_keccakXorBlock17_lt hidx,
      hoff, BitVec.xor_comm]
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_0,
      getD_keccakXorBlock17_lt hidx, hoff, BitVec.xor_comm]

private theorem xor_zip2_word128_eq_dualLane (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8))
    (offBytes idx : Nat) (hoff : 8 * idx = offBytes + 8) (hidx : idx < 17) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (dualLane s0 s1 idx)
      (VDec.IR.evalSimdPermuteVal true 3#2 7#3
        (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes)) 0#128 =
    dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) idx := by
  change dualLane s0 s1 idx ^^^
    AtomSep.evalSimdPermuteVal true 3#2 7#3
      (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes) = _
  apply ext_lane64
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_1, getD_keccakXorBlock17_lt hidx, hoff]
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_1,
      getD_keccakXorBlock17_lt hidx, hoff]

private theorem xor_ld1_word64_eq_dualLane16 (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (Arm64.setSimdLane ((word64OfBytesLE blk0 128).zeroExtend 128) 64 1
        ((word64OfBytesLE blk1 128).zeroExtend 128))
      (dualLane s0 s1 16) 0#128 =
    dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 16 := by
  change Arm64.setSimdLane ((word64OfBytesLE blk0 128).zeroExtend 128) 64 1
      ((word64OfBytesLE blk1 128).zeroExtend 128) ^^^
    dualLane s0 s1 16 = _
  have hidx : (16 : Nat) < 17 := by decide
  apply ext_lane64
  · rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, word64OfBytesLE_eq_packLane64,
      getD_keccakXorBlock17_lt hidx, show 8 * 16 = 128 from rfl, BitVec.xor_comm]
  · rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, word64OfBytesLE_eq_packLane64,
      getD_keccakXorBlock17_lt hidx, show 8 * 16 = 128 from rfl, BitVec.xor_comm]

private theorem not_hi_of_le {off k len : Nat} (hk : k ≤ 136) (hle : off + 136 ≤ len)
    (hlen : len < 2 ^ 32)
    (hbr : Arm64.ConditionHolds .HI
      (AtomSep.subPState (BitVec.ofNat 64 off + BitVec.ofNat 64 k) (BitVec.ofNat 64 len)) = true) :
    False := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState_c, AtomSep.subPState_z, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, beq_eq_false_iff_ne] at hbr
  have htoNat_lhs : (BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = off + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have htoNat_rhs : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; omega
  have hge : len ≤ off + k := by
    have hc := hbr.1
    rwa [BitVec.le_def, htoNat_lhs, htoNat_rhs] at hc
  have heq : off + k = len := by omega
  apply hbr.2
  apply BitVec.eq_of_toNat_eq
  rw [htoNat_lhs, htoNat_rhs, heq]

private theorem slicePair_word64 (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 0 = p0 ∧
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 8 = BitVec.ofNat 64 len0 ∧
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 16 = p1 ∧
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 24 = BitVec.ofNat 64 len1 := by
  have h8 : ∀ w : BitVec 64, (Arm64.leBytes64 w).length = 8 := AtomSep.Pure.leBytes64_length
  have hdrop : ∀ (bs : List (BitVec 8)) (off : Nat),
      word64OfBytesLE bs off = word64OfBytesLE ((bs.drop off).take 8) 0 :=
    fun bs off => (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs.word64OfBytesLE_drop_take8 bs off).symm
  unfold keccakSlicePairBytes
  have h0 : ((Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0) ++ Arm64.leBytes64 p1 ++ Arm64.leBytes64 (BitVec.ofNat 64 len1)).drop 0).take 8 = Arm64.leBytes64 p0 := by
    simp [List.append_assoc, h8]
  have h1 : ((Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0) ++ Arm64.leBytes64 p1 ++ Arm64.leBytes64 (BitVec.ofNat 64 len1)).drop 8).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 len0) := by
    simp [List.append_assoc, h8]
  have h2 : ((Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0) ++ Arm64.leBytes64 p1 ++ Arm64.leBytes64 (BitVec.ofNat 64 len1)).drop 16).take 8 = Arm64.leBytes64 p1 := by
    have h16 : (Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0)).length = 16 := by simp [h8]
    rw [List.append_assoc (Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0)),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    simp [h8]
  have h3 : ((Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0) ++ Arm64.leBytes64 p1 ++ Arm64.leBytes64 (BitVec.ofNat 64 len1)).drop 24).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 len1) := by
    have h24 : (Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0) ++ Arm64.leBytes64 p1).length = 24 := by simp [h8]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    simp [h8]
  exact ⟨by rw [hdrop, h0, AtomSep.Pure.word64OfBytesLE_leBytes64],
         by rw [hdrop, h1, AtomSep.Pure.word64OfBytesLE_leBytes64],
         by rw [hdrop, h2, AtomSep.Pure.word64OfBytesLE_leBytes64],
         by rw [hdrop, h3, AtomSep.Pure.word64OfBytesLE_leBytes64]⟩

private theorem loadBlock136_chkShape :
    checkFnCallSpecShape mlkemKeccakLoadBlock136MachCFG mlkemKeccakLoadBlock136Hints
      mlkemKeccakLoadBlock136IR (CallSig.c 3 0).argLocs (CallSig.c 3 0).retLocs = true := by
  decide

private abbrev loadBlock136CallSpec (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) : CallSpec :=
  CallSpec.fn3_void (stackNeed := 16)
    (pre := fun a0 a1 a2 =>
      ⌜a2 = BitVec.ofNat 64 off ∧
        blk0.length = 136 ∧ blk1.length = 136 ∧
        off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧
        len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
        p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
      ptsTo a0 .full (packDualState s0 s1) ∗
      ptsTo a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
      ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
      ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1)
    (post := fun a0 a1 _ =>
      ptsTo a0 .full (packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)) ∗
      ptsTo a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
      ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
      ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1)

private abbrev lbCfg (pl : LinkPlacement) : CallCfg :=
  CallCfg.ofFn pl mlkemKeccakLoadBlock136MachCFG mlkemKeccakLoadBlock136Hints 0

private theorem loadBlock136_b9_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dq0 dq1 : Dfrac} {a0 p0 p1 : BitVec 64} {len0 len1 off : Nat}
    {s0 s1 : KeccakState} {blk0 blk1 : List (BitVec 8)} (R : SepProp)
    (hblk0 : blk0.length = 136) (hblk1 : blk1.length = 136)
    (hle0 : off + 136 ≤ len0) (hle1 : off + 136 ≤ len1)
    (hlt0 : len0 < 2 ^ 32) (hlt1 : len1 < 2 ^ 32)
    (hpost :
      (ptsTo (a0 + 0x80#64) .full
          (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 8) ++
           leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 9)) ∗
       ptsTo (a0 + 0xa0#64) .full
          (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 10) ++
           leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 11)) ∗
       ptsTo (a0 + 0xc0#64) .full
          (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 12) ++
           leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 13)) ∗
       ptsTo (a0 + 0xe0#64) .full
          (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 14) ++
           leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 15)) ∗
       ptsTo (a0 + 0x100#64) .full
          (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 16)) ∗
       ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
       ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1 ∗ R) ⊢ post []) :
    (ptsTo (a0 + 0x80#64) .full (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
     ptsTo (a0 + 0xa0#64) .full (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
     ptsTo (a0 + 0xc0#64) .full (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
     ptsTo (a0 + 0xe0#64) .full (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
     ptsTo (a0 + 0x100#64) .full (leBytes128 (dualLane s0 s1 16)) ∗
     ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
     ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1 ∗ R) ⊢
    VDec.V2.wpBlock onExit (lbCfg pl) mlkemKeccakLoadBlock136IR ab post 9
      [.i64 (BitVec.ofNat 64 off + 0x50#64), .i64 (BitVec.ofNat 64 len1), .i64 p0,
       .i64 (BitVec.ofNat 64 off + 0x40#64), .i64 p1, .i64 (BitVec.ofNat 64 off),
       .i64 (BitVec.ofNat 64 len0), .i64 a0] tailPost := by
  iStart as [hS89 hS1011 hS1213 hS1415 hS16 hb0 hb1 hR]
  -- B9..B10: lanes 8..9 (blk off 64)
  wp_steps
  wp_branch h9; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 h9)
  wp_steps
  iApply (wpOps_loadQ_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 64)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0
  wp_steps
  iApply (wpOps_loadQ_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 64)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := .full) (a := dualLane s0 s1 8) (b := dualLane s0 s1 9))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS89]; · iExact hS89
  iIntros hS89
  wp_steps
  iApply (wpOps_storePairQ_of_ptsTo32 (a := dualLane s0 s1 8) (b := dualLane s0 s1 9))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS89]; · iExact hS89
  iIntros hS89
  wp_steps
  wp_branch h10; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 h10)
  -- B11..B12: lanes 10..11 (blk off 80)
  wp_steps
  wp_branch h11; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 h11)
  wp_steps
  iApply (wpOps_loadQ_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 80)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0
  wp_steps
  iApply (wpOps_loadQ_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 80)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := .full) (a := dualLane s0 s1 10) (b := dualLane s0 s1 11))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS1011]; · iExact hS1011
  iIntros hS1011
  wp_steps
  iApply (wpOps_storePairQ_of_ptsTo32 (a := dualLane s0 s1 10) (b := dualLane s0 s1 11))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS1011]; · iExact hS1011
  iIntros hS1011
  wp_steps
  wp_branch h12; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 h12)
  -- B13..B14: lanes 12..13 (blk off 96)
  wp_steps
  wp_branch h13; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 h13)
  wp_steps
  iApply (wpOps_loadQ_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 96)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0
  wp_steps
  iApply (wpOps_loadQ_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 96)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := .full) (a := dualLane s0 s1 12) (b := dualLane s0 s1 13))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS1213]; · iExact hS1213
  iIntros hS1213
  wp_steps
  iApply (wpOps_storePairQ_of_ptsTo32 (a := dualLane s0 s1 12) (b := dualLane s0 s1 13))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS1213]; · iExact hS1213
  iIntros hS1213
  wp_steps
  wp_branch h14; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 h14)
  -- B15..B16: lanes 14..15 (blk off 112)
  wp_steps
  wp_branch h15; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 h15)
  wp_steps
  iApply (wpOps_loadQ_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 112)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0
  wp_steps
  iApply (wpOps_loadQ_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 112)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := .full) (a := dualLane s0 s1 14) (b := dualLane s0 s1 15))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS1415]; · iExact hS1415
  iIntros hS1415
  wp_steps
  iApply (wpOps_storePairQ_of_ptsTo32 (a := dualLane s0 s1 14) (b := dualLane s0 s1 15))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS1415]; · iExact hS1415
  iIntros hS1415
  wp_steps
  wp_branch h16; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 h16)
  -- B17..B18: lane 16 via loadD (blk0+128) + loadQ (hS16) + load64 (blk1+128) + simdSetLane + eor + storeQ
  wp_steps
  wp_branch h17; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 h17)
  wp_steps
  iApply (wpOps_loadD_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 128)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0
  wp_steps
  iApply (wpOps_load64_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 128)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1
  wp_steps
  wp_ret
  iApply (hpost)
  rw [← xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 64 8 rfl (by decide),
      ← xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 64 9 rfl (by decide),
      ← xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 80 10 rfl (by decide),
      ← xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 80 11 rfl (by decide),
      ← xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 96 12 rfl (by decide),
      ← xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 96 13 rfl (by decide),
      ← xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 112 14 rfl (by decide),
      ← xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 112 15 rfl (by decide),
      ← xor_ld1_word64_eq_dualLane16 s0 s1 blk0 blk1]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  iFrame

private theorem loadBlock136_b5_to_b9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {dq0 dq1 : Dfrac} {a0 p0 p1 : BitVec 64} {len0 len1 off : Nat}
    {s0 s1 : KeccakState} {blk0 blk1 : List (BitVec 8)}
    (hblk0 : blk0.length = 136) (hblk1 : blk1.length = 136)
    (hle0 : off + 136 ≤ len0) (hle1 : off + 136 ≤ len1)
    (hlt0 : len0 < 2 ^ 32) (hlt1 : len1 < 2 ^ 32) :
    ((ptsTo (a0 + 0x40#64) .full (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
      ptsTo (a0 + 0x60#64) .full (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
      ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
      ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1) ∗
     ((ptsTo (a0 + 0x40#64) .full
          (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 4) ++
           leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 5)) ∗
       ptsTo (a0 + 0x60#64) .full
          (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 6) ++
           leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 7)) ∗
       ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
       ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1) -∗
      VDec.V2.wpBlock onExit (lbCfg pl) mlkemKeccakLoadBlock136IR ab post 9
        [.i64 (BitVec.ofNat 64 off + 0x50#64), .i64 (BitVec.ofNat 64 len1), .i64 p0,
         .i64 (BitVec.ofNat 64 off + 0x40#64), .i64 p1, .i64 (BitVec.ofNat 64 off),
         .i64 (BitVec.ofNat 64 len0), .i64 a0] tailPost)) ⊢
    VDec.V2.wpBlock onExit (lbCfg pl) mlkemKeccakLoadBlock136IR ab post 5
      [.i64 (BitVec.ofNat 64 off + 0x30#64), .i64 (BitVec.ofNat 64 len1), .i64 p0,
       .i64 (BitVec.ofNat 64 off + 0x20#64), .i64 p1, .i64 (BitVec.ofNat 64 off),
       .i64 (BitVec.ofNat 64 len0), .i64 a0] tailPost := by
  iStart as [[hS45 hS67 hb0 hb1] hnext]
  -- B5..B6: lanes 4..5 (blk off 32)
  wp_steps
  wp_branch hhi5; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 hhi5)
  wp_steps
  iApply (wpOps_loadQ_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 32)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0
  wp_steps
  iApply (wpOps_loadQ_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 32)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := .full) (a := dualLane s0 s1 4) (b := dualLane s0 s1 5))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS45]; · iExact hS45
  iIntros hS45
  wp_steps
  iApply (wpOps_storePairQ_of_ptsTo32 (a := dualLane s0 s1 4) (b := dualLane s0 s1 5))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS45]; · iExact hS45
  iIntros hS45
  wp_steps
  wp_branch hhi6; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 hhi6)
  -- B7..B8: lanes 6..7 (blk off 48)
  wp_steps
  wp_branch hhi7; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 hhi7)
  wp_steps
  iApply (wpOps_loadQ_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 48)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0
  wp_steps
  iApply (wpOps_loadQ_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 48)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := .full) (a := dualLane s0 s1 6) (b := dualLane s0 s1 7))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS67]; · iExact hS67
  iIntros hS67
  wp_steps
  iApply (wpOps_storePairQ_of_ptsTo32 (a := dualLane s0 s1 6) (b := dualLane s0 s1 7))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS67]; · iExact hS67
  iIntros hS67
  wp_steps
  wp_branch hhi8; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 hhi8)
  iApply hnext
  rw [← xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 32 4 rfl (by decide),
      ← xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 32 5 rfl (by decide),
      ← xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 48 6 rfl (by decide),
      ← xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 48 7 rfl (by decide)]
  iFrame

theorem load_block_136_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr loadBlock136Atom.id) (LoadBlock136Ctx pl)
      (loadBlock136Spec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1) := by
  refine liftFn_abiCallOk_liveVen
    loadBlock136Atom mlkemKeccakLoadBlock136MachCFG mlkemKeccakLoadBlock136Hints
    mlkemKeccakLoadBlock136IR (loadBlock136CallSpec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1) 0
    Entails.rfl noLiveVen_of_empty mlkemKeccakLoadBlock136_decompiled ?_
    (hstack := by dsimp [loadBlock136CallSpec, CallSpec.fn3_void, CallSig.c]; rfl)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    (hchkShape := loadBlock136_chkShape)
  v2_start as [#hctx [%hp hS hdesc hb0 hb1]]
  rcases hp with ⟨ha2, hblk0, hblk1, hle0, hle1, hlt0, hlt1, _hp0, _hp1⟩
  subst ha2
  have ⟨hsp0, hsp8, hsp16, hsp24⟩ := slicePair_word64 p0 len0 p1 len1
  have hdescLen : (keccakSlicePairBytes p0 len0 p1 len1).length = 32 :=
    keccakSlicePairBytes_length p0 len0 p1 len1
  have hSsplit : ptsTo a0 .full (packDualState s0 s1) =
      (ptsTo a0 .full (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
       ptsTo (a0 + 0x20#64) .full (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
       ptsTo (a0 + 0x40#64) .full (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
       ptsTo (a0 + 0x60#64) .full (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
       ptsTo (a0 + 0x80#64) .full (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
       ptsTo (a0 + 0xa0#64) .full (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
       ptsTo (a0 + 0xc0#64) .full (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
       ptsTo (a0 + 0xe0#64) .full (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
       ptsTo (a0 + 0x100#64) .full (leBytes128 (dualLane s0 s1 16)) ∗
       dualCapTail17 a0 .full s0 s1) :=
    ptsTo_packDualState_eq_dualRateSlots a0 .full s0 s1
  iDestruct (Entails.of_eq hSsplit) with [hS] as
    [hS01 hS23 hS45 hS67 hS89 hS1011 hS1213 hS1415 hS16 hCap]
  -- B0: load len0 at a1 + 8, check off + 16 <= len0
  wp_steps
  iApply (wpOps_load64_slice (base := a1) (dq := dqDesc) (bs := keccakSlicePairBytes p0 len0 p1 len1) (off := 8)
    (by rfl) (by omega) (by omega))
  iSplitL [hdesc]; · iExact hdesc
  iIntros hdesc
  rw [hsp8]
  wp_steps
  wp_branch hhi0; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 hhi0)
  -- B1: load len1 at a1 + 24, check off + 16 <= len1
  wp_steps
  iApply (wpOps_load64_slice (base := a1) (dq := dqDesc) (bs := keccakSlicePairBytes p0 len0 p1 len1) (off := 24)
    (by rfl) (by omega) (by omega))
  iSplitL [hdesc]; · iExact hdesc
  iIntros hdesc
  rw [hsp24]
  wp_steps
  wp_branch hhi1; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 hhi1)
  -- B2: load p1 (a1+16), p0 (a1+0), absorb lanes 0..1 (blk off 0)
  wp_steps
  iApply (wpOps_load64_slice (base := a1) (dq := dqDesc) (bs := keccakSlicePairBytes p0 len0 p1 len1) (off := 16)
    (by rfl) (by omega) (by omega))
  iSplitL [hdesc]; · iExact hdesc
  iIntros hdesc
  rw [hsp16]
  iApply (wpOps_load64_slice (base := a1) (dq := dqDesc) (bs := keccakSlicePairBytes p0 len0 p1 len1) (off := 0)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_zero]) (by omega) (by omega))
  iSplitL [hdesc]; · iExact hdesc
  iIntros hdesc
  rw [hsp0]
  wp_steps
  iApply (wpOps_loadQ_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 0)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_zero]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0
  wp_steps
  iApply (wpOps_loadQ_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 0)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_zero]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := .full) (a := dualLane s0 s1 0) (b := dualLane s0 s1 1))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS01]; · iExact hS01
  iIntros hS01
  wp_steps
  iApply (wpOps_storePairQ_of_ptsTo32 (a := dualLane s0 s1 0) (b := dualLane s0 s1 1))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS01]; · iExact hS01
  iIntros hS01
  wp_steps
  wp_branch hhi2; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 hhi2)
  -- B3..B4: lanes 2..3 (blk off 16)
  wp_steps
  wp_branch hhi3; · exact False.elim (not_hi_of_le (by decide) hle1 hlt1 hhi3)
  wp_steps
  iApply (wpOps_loadQ_slice (base := p0 + BitVec.ofNat 64 off) (dq := dq0) (bs := blk0) (off := 16)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb0]; · iExact hb0
  iIntros hb0
  wp_steps
  iApply (wpOps_loadQ_slice (base := p1 + BitVec.ofNat 64 off) (dq := dq1) (bs := blk1) (off := 16)
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc]) (by omega) (by omega))
  iSplitL [hb1]; · iExact hb1
  iIntros hb1
  wp_steps
  iApply (wpOps_loadPairQ_of_ptsTo32 (dq := .full) (a := dualLane s0 s1 2) (b := dualLane s0 s1 3))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS23]; · iExact hS23
  iIntros hS23
  wp_steps
  iApply (wpOps_storePairQ_of_ptsTo32 (a := dualLane s0 s1 2) (b := dualLane s0 s1 3))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  iSplitL [hS23]; · iExact hS23
  iIntros hS23
  wp_steps
  wp_branch hhi4; · exact False.elim (not_hi_of_le (by decide) hle0 hlt0 hhi4)
  iApply (loadBlock136_b5_to_b9 (pl := pl) (dq0 := dq0) (dq1 := dq1) (a0 := a0) (p0 := p0) (p1 := p1)
    (len0 := len0) (len1 := len1) (off := off) (s0 := s0) (s1 := s1) (blk0 := blk0) (blk1 := blk1)
    hblk0 hblk1 hle0 hle1 hlt0 hlt1)
  iSplitL [hS45 hS67 hb0 hb1]; · iFrame
  iIntros [hS45 hS67 hb0 hb1]
  iApply (loadBlock136_b9_to_end (pl := pl) (dq0 := dq0) (dq1 := dq1) (a0 := a0) (p0 := p0) (p1 := p1)
    (len0 := len0) (len1 := len1) (off := off) (s0 := s0) (s1 := s1) (blk0 := blk0) (blk1 := blk1)
    (ptsTo a0 .full
        (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 0) ++
         leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 1)) ∗
     ptsTo (a0 + 0x20#64) .full
        (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 2) ++
         leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 3)) ∗
     ptsTo (a0 + 0x40#64) .full
        (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 4) ++
         leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 5)) ∗
     ptsTo (a0 + 0x60#64) .full
        (leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 6) ++
         leBytes128 (dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 7)) ∗
     dualCapTail17 a0 .full s0 s1 ∗
     ptsTo a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1))
    hblk0 hblk1 hle0 hle1 hlt0 hlt1 ?_)
  · rw [← xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 0 0 rfl (by decide),
        ← xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 0 1 rfl (by decide),
        ← xor_zip1_word128_eq_dualLane s0 s1 blk0 blk1 16 2 rfl (by decide),
        ← xor_zip2_word128_eq_dualLane s0 s1 blk0 blk1 16 3 rfl (by decide)]
    iFrame
  · iStart as [hS89 hS1011 hS1213 hS1415 hS16 hb0 hb1 [hS01 hS23 hS45 hS67 hCap hdesc]]
    rw [ptsTo_packDualState_eq_dualRateSlots a0 .full
      (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)]
    unfold dualRateSlots
    rw [← dualCapTail17_xorBlock a0 .full s0 s1 blk0 blk1]
    iFrame

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze
