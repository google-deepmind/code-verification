/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.EdwardsDecompressDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `CompressedEdwardsY::decompress` (`EdwardsDecompCompress`)

Proves `0-sorry` `AbiCallOk` contract `decompress_ctx_ok` for
`curve25519_dalek::edwards::CompressedEdwardsY::decompress` in `LibsignalBinary`,
via verified decompilation (`GeneratedLean.VDec.EdwardsDecompressDecomp`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
  sepConj_mono sepConj_mono_right pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (edD fpAdd fpSub fpNeg fpMul fpSq EdPoint decodeEdDalek leBytesToNat)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom cst16_off180Atom cst16_off190Atom cst16_off1a0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide
  fe51One fe51One_tight fe51ToFp_one fe51WeakReduce fe51Add fe51Add_wide_of_tight
  fe51Sub fe51Sub_props fe51Neg fe51Neg_props fe51FromBytes fe51FromBytes_tight
  subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (umaddl_ushr51_19)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  extractLsb_lo64 extractLsb_hi64 ptsToU128_pair64 fe51Bytes_ptsToU128_hi
  sub_bias1_0_and_mask51 iterFpSq_one
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Ed51Valid ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq SqrtRatioIPost fe51SqrtRatioISpec
  optEd51PtsTo decompressSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (
  fe51EdD fe51EdD_tight fe51ToFp_edD roData_fe51EdD roData_cst16_off180 roData_cst16_off190
  roData_cst16_off1a0 decompress_sign_eq_top_bit decompress_some_valid decompress_none_eq
)
open GeneratedLean.VDec.EdwardsDecompressDecomp (
  edwardsDecompressMachCFG edwardsDecompressHints edwardsDecompressIR edwardsDecompress_ir_1
  edwardsDecompress_decompiled edwardsDecompress_all64
)
open VDec.IR (CalleeEnv IRReaches allocasUninit wpOps)
open VDec.Lift (
  CalleeAbiEnv calleeEnvOfList abiCallSpec abiCallSpecSret
  calleeAbiEnv_8 calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_abi_atom calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack irFnOk_abiSret1
)

abbrev decompressAtom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom

/-- Call-site byte offsets of `CompressedEdwardsY::decompress`. -/
@[expose] def decompressCallOffsets : List Nat := [0x64, 0xe4, 0x110, 0x16c, 0x210]

/-! ## 1. Callee Environment, Slice Loaders, & 2D SIMD Helpers -/

private def decompressCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl edwardsDecompressMachCFG.symSigs
    [fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec,
     fun s => ∃ dst src dqIn fe k, s = abiCallSpecSret 2 0 (fe51Pow2kSpec dst src dqIn fe k),
     fun s => ∃ dst pA pB dA dB a b, s = abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
     fun s => ∃ dst uPtr vPtr dqU dqV u v, s = abiCallSpec 3 0 (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v),
     fun _ => False, fun _ => False, fun _ => False, fun _ => False]

private theorem decompress_relocs_mem :
    ∀ r ∈ decompressAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ decompressCallOffsets := by
  decide

private theorem ro_symAddr_4 (pl : LinkPlacement) :
    (decompressCallees pl).symAddr 4 = pl.atomAddr cst16_off180Atom.id := by
  simp [decompressCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, edwardsDecompressMachCFG,
    LinkPlacement.targetBase]; rfl

private theorem ro_symAddr_5 (pl : LinkPlacement) :
    (decompressCallees pl).symAddr 5 = pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id := by
  simp [decompressCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, edwardsDecompressMachCFG,
    LinkPlacement.targetBase]; rfl

private theorem ro_symAddr_6 (pl : LinkPlacement) :
    (decompressCallees pl).symAddr 6 = pl.atomAddr cst16_off190Atom.id := by
  simp [decompressCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, edwardsDecompressMachCFG,
    LinkPlacement.targetBase]; rfl

private theorem ro_symAddr_7 (pl : LinkPlacement) :
    (decompressCallees pl).symAddr 7 = pl.atomAddr cst16_off1a0Atom.id := by
  simp [decompressCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, edwardsDecompressMachCFG,
    LinkPlacement.targetBase]; rfl

private theorem ab_slot_bnd {base : BitVec 64} (hab : base.toNat + 416 ≤ Arm64.USER_VA_LIMIT)
    {off sz : Nat} (hle : off + sz ≤ 416 := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have hoff : off < 2 ^ 64 := by omega
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem leBytes64_word64OfBytesLE (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE bs off) = (bs.drop off).take 8 := by
  have hlen : ((bs.drop off).take 8).length = 8 := by simp; omega
  have hb (k : Nat) (hk : k < 8) : bs.getD (off + k) 0#8 = ((bs.drop off).take 8)[k]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_take, List.getElem_drop]
  rcases h8 : (bs.drop off).take 8 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [h8] at hlen; simp at hlen)
  have hget : ∀ k (hk : k < 8), bs.getD (off + k) 0#8 = [b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simpa using hk) := by
    intro k hk; rw [hb k hk]; simp [h8]
  dsimp only [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
  rw [show off + 4 + 1 = off + 5 from by omega, show off + 4 + 2 = off + 6 from by omega,
      show off + 4 + 3 = off + 7 from by omega]
  have h0 : bs.getD off 0#8 = b0 := by simpa using hget 0 (by decide)
  rw [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
      hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, Arm64.leBytes64]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem ptsTo_split_u64_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hlen : bs.length = 32) (hoff : off + 8 ≤ 32) :
    ptsTo base dq bs =
      (ptsToU64 (base + BitVec.ofNat 64 off) dq (Arm64.word64OfBytesLE bs off) ∗
       ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 8)) dq (bs.drop (off + 8))) := by
  have hs0 : (bs.drop off).take 8 ++ bs.drop (off + 8) = bs.drop off := by
    have hd : bs.drop (off + 8) = (bs.drop off).drop 8 := by simp [List.drop_drop]
    rw [hd, List.take_append_drop]
  have hs1 : bs = bs.take off ++ ((bs.drop off).take 8 ++ bs.drop (off + 8)) := by
    rw [hs0, List.take_append_drop]
  conv => lhs; rw [hs1]
  have hl1 : (bs.take off).length = off := by simp; omega
  have hl2 : ((bs.drop off).take 8).length = 8 := by simp; omega
  have hl3 : (bs.drop (off + 8)).length = 32 - (off + 8) := by simp [hlen]
  rw [AtomSep.ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega),
      hl1, AtomSep.ptsTo_append (by rw [hl2, hl3]; omega), hl2, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← leBytes64_word64OfBytesLE bs off (by omega)]
  change (ptsTo base dq (bs.take off) ∗
    (ptsToU64 (base + BitVec.ofNat 64 off) dq (Arm64.word64OfBytesLE bs off) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) dq (bs.drop (off + 8)))) = _
  sep_perm

private theorem ptsTo_split_u8_31 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo base dq bs =
      (ptsToU8 (base + 31#64) dq (bs[31]'(by omega)) ∗ ptsTo base dq (bs.take 31)) := by
  have hs : bs = bs.take 31 ++ [bs[31]'(by omega)] := by
    have hdrop : bs.drop 31 = [bs[31]'(by omega)] := by
      rcases hd : bs.drop 31 with _ | ⟨x, _ | _⟩
      · have := congrArg List.length hd; simp [hlen] at this
      · have hx : x = bs[31]'(by omega) := by
          have := congrArg (fun l => l[0]?) hd
          simpa [List.getElem?_eq_getElem (by omega : 31 < bs.length)] using this.symm
        rw [hx]
      · have := congrArg List.length hd; simp [hlen] at this
    rw [← hdrop, List.take_append_drop]
  conv => lhs; rw [hs]
  rw [AtomSep.ptsTo_append (by simp [hlen]), show (bs.take 31).length = 31 by simp [hlen]]
  change (ptsTo base dq (bs.take 31) ∗ ptsToU8 (base + 31#64) dq (bs[31]'(by omega))) = _
  sep_perm

private theorem fe51Bytes_ptsTo16_eq (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsToU64 (p + 32#64) dq fe.l4) := by
  change _ = (ptsToU128 p dq (fe.l1 ++ fe.l0) ∗
    ptsToU128 (p + 16#64) dq (fe.l3 ++ fe.l2) ∗
    ptsToU64 (p + 32#64) dq fe.l4)
  rw [ptsTo_fe51Bytes_eq, ptsToU128_pair64 p, ptsToU128_pair64 (p + 16#64)]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem fe51Bytes_ptsTo16_hi (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU64 p dq fe.l0 ∗
       ptsTo (p + 8#64) dq (Arm64.leBytes128 (fe.l2 ++ fe.l1)) ∗
       ptsTo (p + 24#64) dq (Arm64.leBytes128 (fe.l4 ++ fe.l3))) :=
  fe51Bytes_ptsToU128_hi p dq fe

private theorem fe51Bytes_to_u64 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU64 p dq fe.l0 ∗ ptsToU64 (p + 8#64) dq fe.l1 ∗
       ptsToU64 (p + 16#64) dq fe.l2 ∗ ptsToU64 (p + 24#64) dq fe.l3 ∗
       ptsToU64 (p + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq]; rfl

private theorem bupd_fe51_uninit (p : BitVec 64) (fe : Fe51) :
    ptsTo p .full (fe51Bytes fe) ⊢ |==> ptsToUninit p 40 := by
  have hlen : (fe51Bytes fe).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
  exact hlen ▸ ptsTo_uninit_of_full p (fe51Bytes fe)

private theorem bupd_q16_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Arm64.leBytes128 v) ⊢ |==> ptsToUninit p 16 := by
  have h : (Arm64.leBytes128 v).length = 16 := by simp [Arm64.leBytes128, Arm64.leBytes64]
  exact h ▸ ptsTo_uninit_of_full p (Arm64.leBytes128 v)

private theorem join_uninit_32_8 (p : BitVec 64) :
    (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 8) = ptsToUninit p 40 :=
  (@ptsToUninit_add p 32 8 (by decide)).symm

private theorem join_uninit_8_8 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) = ptsToUninit p 16 :=
  (@ptsToUninit_add p 8 8 (by decide)).symm

private theorem join_uninit_16_16 (p : BitVec 64) :
    (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) = ptsToUninit p 32 :=
  (@ptsToUninit_add p 16 16 (by decide)).symm

private theorem ubfm64_3_53 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 3 53 = (x >>> 3) &&& mask51 := rfl
private theorem ubfm64_6_56 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 6 56 = (x >>> 6) &&& mask51 := rfl
private theorem ubfm64_1_51 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 1 51 = (x >>> 1) &&& mask51 := rfl
private theorem ubfm64_12_62 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 12 62 = (x >>> 12) &&& mask51 := rfl

/-! ### 2D SIMD `VDec.IR.evalSimd*` Lemmas -/

private theorem toNat_zeroExtend_64_128 (x : BitVec 64) :
    (x.zeroExtend 128).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv128_join_pair (hi lo : BitVec 64) :
    (lo.zeroExtend 128 ||| hi.zeroExtend 128 <<< 64 : BitVec 128) = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  by_cases h64 : k < 64
  · simp [h64]
  · simp [h64, show 64 ≤ k by omega, show k - 64 < 128 by omega]

private theorem bv128_mask64_bit (i : Nat) (hi : i < 128) :
    (0xffffffffffffffff#128 : BitVec 128).getLsbD i = decide (i < 64) := by
  rw [show (0xffffffffffffffff#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) from rfl,
      BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem bv64_getLsbD_ge (x : BitVec 64) (i : Nat) (hi : 64 ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))

private theorem bv128_lo_mask (x y : BitVec 64) :
    (x ++ y : BitVec 128) &&& 0xffffffffffffffff#128 = y.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_append, bv128_mask64_bit i hi,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · simp [h64, hi]
  · simp [h64, hi, bv64_getLsbD_ge y i (by omega)]

private theorem bv128_hi_mask (x y : BitVec 64) :
    ((x ++ y : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, bv128_mask64_bit i hi,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · simp [h64, hi, show ¬(64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  · simp [h64, hi, bv64_getLsbD_ge x i (by omega)]

private theorem simd_dup_cond_f :
    ((!false && (1#4 == 7#4 || 1#4 == 5#4)) = false) := rfl
private theorem simd_dup_cond_t :
    ((!false && (1#4 == 1#4 || 1#4 == 3#4)) = true) := rfl
private theorem simd_umov_cond_t :
    ((!false && (7#4 == 7#4 || 7#4 == 5#4)) = true) := rfl

private theorem vdec_dup2d_eval (x : BitVec 64) :
    VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 = x ++ x := by
  have hev : VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 =
      ((x.zeroExtend 128 &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) |||
      (((x.zeroExtend 128 &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) <<< 64) := by
    simp [VDec.IR.evalSimdInsDupVecVal, VDec.IR.simdInsDupEsize,
          Arm64.mapSimdLanes, show List.range' 0 2 = [0, 1] from rfl]
  have hm : x.zeroExtend 128 &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by
    have h := bv128_lo_mask 0#64 x
    have hz : (0#64 ++ x : BitVec 128) = x.zeroExtend 128 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_append, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
      by_cases h64 : i < 64
      · simp [h64, hi]
      · simp [h64, hi, bv64_getLsbD_ge x i (by omega)]
    rwa [hz] at h
  rw [hev, hm, hm, bv128_join_pair]

private theorem vdec_umov_d1 (hi lo : BitVec 64) :
    VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) = hi := by
  have hev : VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) =
      (((hi ++ lo : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128).truncate 64 := by
    simp [VDec.IR.evalSimdInsDupGprVal, VDec.IR.simdInsDupEsize, VDec.IR.simdInsDupDstIdx, Arm64.getSimdLane]
  rw [hev, bv128_hi_mask]
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp [hi64, show i < 128 by omega]

private theorem vdec_fmov_d0 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).truncate 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi64]

private theorem vdec_simd_add2d (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true false 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      (a1 + b1) ++ (a0 + b0) := by
  have hadd (x y : BitVec 64) :
      ((x.zeroExtend 128 + y.zeroExtend 128) &&& 0xffffffffffffffff#128) = (x + y).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_and, BitVec.toNat_add, toNat_zeroExtend_64_128, BitVec.toNat_ofNat]
    rw [show 0xffffffffffffffff % 2 ^ 128 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hev : VDec.IR.evalSimdThreeSameVal true false 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128) + ((b1 ++ b0 : BitVec 128) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) |||
      ((((((a1 ++ a0 : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128) + (((b1 ++ b0 : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) <<< 64) := by
    simp [VDec.IR.evalSimdThreeSameVal, Arm64.zipSimdLanes, show List.range' 0 2 = [0, 1] from rfl]
  rw [hev, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask, hadd, hadd, bv128_join_pair]

private theorem vdec_simd_sub2d (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      (a1 - b1) ++ (a0 - b0) := by
  have hsub (x y : BitVec 64) :
      ((x.zeroExtend 128 - y.zeroExtend 128) &&& 0xffffffffffffffff#128) = (x - y).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_and, BitVec.toNat_sub, toNat_zeroExtend_64_128, BitVec.toNat_ofNat]
    rw [show 0xffffffffffffffff % 2 ^ 128 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hev : VDec.IR.evalSimdThreeSameVal true true 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128) - ((b1 ++ b0 : BitVec 128) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) |||
      ((((((a1 ++ a0 : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128) - (((b1 ++ b0 : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) <<< 64) := by
    simp [VDec.IR.evalSimdThreeSameVal, Arm64.zipSimdLanes, show List.range' 0 2 = [0, 1] from rfl]
  rw [hev, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask, hsub, hsub, bv128_join_pair]

private theorem vdec_simd_and16b (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      (a1 &&& b1) ++ (a0 &&& b0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [VDec.IR.evalSimdThreeSameVal, beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_and]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h64 : i < 64 <;> simp [h64]

private theorem vdec_simd_ext8 (b1 b0 a1 a0 : BitVec 64) :
    VDec.IR.evalSimdExtVal true 8#4 (a1 ++ a0) (b1 ++ b0) = b0 ++ a1 := by
  have hev : VDec.IR.evalSimdExtVal true 8#4 (a1 ++ a0) (b1 ++ b0) =
      BitVec.truncate 128 (((b1 ++ b0) ++ (a1 ++ a0)) >>> 64) := rfl
  rw [hev]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
  by_cases h64 : k < 64
  · simp [h64, show 64 + k < 64 + 64 by omega, show ¬(64 + k < 64) by omega]
  · simp [h64, show ¬(64 + k < 64 + 64) by omega, show 64 + k - (64 + 64) = k - 64 by omega,
          show k - 64 < 64 by omega]

private theorem vdec_simd_usra51 (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (a1 ++ a0) (b1 ++ b0) =
      (b1 + (a1 >>> 51)) ++ (b0 + (a0 >>> 51)) := by
  have hev : VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (a1 ++ a0) (b1 ++ b0) =
      ((((b1 ++ b0 : BitVec 128) &&& 0xffffffffffffffff#128) +
        (BitVec.ofInt 128 (Int.ofNat (((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128).toNat) / 2251799813685248) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) |||
      (((((b1 ++ b0 : BitVec 128) >>> 64 &&& 0xffffffffffffffff#128) +
        (BitVec.ofInt 128 (Int.ofNat (((a1 ++ a0 : BitVec 128) >>> 64 &&& 0xffffffffffffffff#128).toNat) / 2251799813685248) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) <<< 64) := by
    simp [VDec.IR.evalSimdImmShiftVal, Arm64.zipSimdLanes,
          Arm64.simdLaneUInt, Arm64.intToSimdLane, Arm64.aslRShr,
          show List.range' 0 2 = [0, 1] from rfl, Nat.and_assoc]
  have hstep (x y : BitVec 64) :
      ((y.zeroExtend 128 + (BitVec.ofInt 128 (Int.ofNat x.toNat / 2251799813685248) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) =
        (y + (x >>> 51)).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    have hdiv : Int.ofNat x.toNat / 2251799813685248 = Int.ofNat (x.toNat / 2 ^ 51) := rfl
    have hq : x.toNat / 2 ^ 51 < 2 ^ 64 := by omega
    have hofInt : (BitVec.ofInt 128 (Int.ofNat (x.toNat / 2 ^ 51))).toNat = x.toNat / 2 ^ 51 := by
      change (BitVec.ofNat 128 (x.toNat / 2 ^ 51)).toNat = x.toNat / 2 ^ 51
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv]
    simp only [BitVec.toNat_and, BitVec.toNat_add, toNat_zeroExtend_64_128, hofInt,
      BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [show 0xffffffffffffffff % 2 ^ 128 = 2 ^ 64 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hq]
    omega
  rw [hev, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask,
      toNat_zeroExtend_64_128, toNat_zeroExtend_64_128, hstep, hstep, bv128_join_pair]

private theorem vdec_simd_bit16b_sel (c : Bool) (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true true 2#2 3#5 (b1 ++ b0)
      ((if c then 0xffffffffffffffff#64 else 0#64) ++ (if c then 0xffffffffffffffff#64 else 0#64))
      (a1 ++ a0) =
      (if c then b1 else a1) ++ (if c then b0 else a0) := by
  have hall : (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 : BitVec 128) = BitVec.allOnes 128 := rfl
  have hz : (0#64 ++ 0#64 : BitVec 128) = 0#128 := rfl
  cases c
  · simp [hz, VDec.IR.evalSimdThreeSameVal]
  · simp only [↓reduceIte, hall, VDec.IR.evalSimdThreeSameVal, beq_self_eq_true, BitVec.and_allOnes]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem neg_mask64_of_bool (c : Bool) :
    0#64 - ((if c then (1#64 : BitVec 64) else 0#64) &&& 0xff#64) =
      if c then 0xffffffffffffffff#64 else 0#64 := by
  cases c <;> rfl

private theorem bv64_sel_neg_sub1 (c : Bool) (a b : BitVec 64) :
    ((b &&& (if c then 0xffffffffffffffff#64 else 0#64)) |||
     (a &&& (((if c then 1#64 else 0#64) &&& 0xff#64) - 1#64))) = if c then b else a := by
  cases c <;> simp [BitVec.and_zero, BitVec.or_zero, BitVec.zero_or]

private theorem bb_top_bit_eq (b : BitVec 8) :
    ((((((b.zeroExtend 32) >>> 7).zeroExtend 64).truncate 8).zeroExtend 64) : BitVec 64) =
      if (b.toNat / 128 == 1) then 1#64 else 0#64 := by
  have hb : b.toNat < 256 := b.isLt
  have hdiv : b.toNat / 128 = 0 ∨ b.toNat / 128 = 1 := by omega
  apply BitVec.eq_of_toNat_eq
  have hsh : ((b.zeroExtend 32) >>> 7).toNat = b.toNat / 128 := by
    rw [BitVec.toNat_ushiftRight, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32), Nat.shiftRight_eq_div_pow]
  rcases hdiv with h0 | h1
  · simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hsh]; rfl
  · simp only [h1, beq_self_eq_true, ↓reduceIte,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hsh]; rfl

private theorem roData_decompress_ent (pl : LinkPlacement) :
    (RODataAtomLoaded cst16_off180Atom pl ∗
     RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ∗
     RODataAtomLoaded cst16_off190Atom pl ∗
     RODataAtomLoaded cst16_off1a0Atom pl) ⊢
      (⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ (bias16_0 - 1#64))) ∗
       ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .discarded (fe51Bytes fe51EdD) ∗
       ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded (Arm64.leBytes128 (0#64 ++ 1#64)) ∗
       ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0))) := by
  have h1 := roData_cst16_off180 pl
  have h2 := roData_fe51EdD pl
  have h3 := roData_cst16_off190 pl
  have h4 := roData_cst16_off1a0 pl
  have h1' : RODataAtomLoaded cst16_off180Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ (bias16_0 - 1#64))) :=
    Entails.trans h1 (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
  have h2' : RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .discarded (fe51Bytes fe51EdD) :=
    Entails.trans h2 (AtomSep.pure_sepConj_elim_left fun ⟨_, hb⟩ =>
      AtomSep.pure_sepConj_intro_left (by omega) (Entails.refl _))
  have h3' : RODataAtomLoaded cst16_off190Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded (Arm64.leBytes128 (0#64 ++ 1#64)) :=
    Entails.trans h3 (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
  have h4' : RODataAtomLoaded cst16_off1a0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) :=
    Entails.trans h4 (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
  refine Entails.trans (sepConj_mono h1' (sepConj_mono h2' (sepConj_mono h3' h4'))) ?_
  sep_cancel

private theorem ed51_mid_reslice (p : BitVec 64) (X Y T : Fe51) :
    (ptsToU64 (p + 32#64) .full X.l4 ∗
     ptsTo (p + 40#64) .full (Arm64.leBytes128 (Y.l1 ++ Y.l0)) ∗
     ptsTo (p + 56#64) .full (Arm64.leBytes128 (Y.l3 ++ Y.l2)) ∗
     ptsToU64 (p + 72#64) .full Y.l4 ∗
     ptsToU64 (p + 80#64) .full 1#64 ∗
     ptsTo (p + 88#64) .full (Arm64.leBytes128 (0#64 ++ 0#64)) ∗
     ptsTo (p + 104#64) .full (Arm64.leBytes128 (0#64 ++ 0#64)) ∗
     ptsToU64 (p + 120#64) .full T.l0) =
    (ptsTo (p + 32#64) .full (Arm64.leBytes128 (Y.l0 ++ X.l4)) ∗
     ptsTo (p + 48#64) .full (Arm64.leBytes128 (Y.l2 ++ Y.l1)) ∗
     ptsTo (p + 64#64) .full (Arm64.leBytes128 (Y.l4 ++ Y.l3)) ∗
     ptsTo (p + 80#64) .full (Arm64.leBytes128 (0#64 ++ 1#64)) ∗
     ptsTo (p + 96#64) .full (Arm64.leBytes128 (0#64 ++ 0#64)) ∗
     ptsTo (p + 112#64) .full (Arm64.leBytes128 (T.l0 ++ 0#64))) := by
  change (ptsToU64 (p + 32#64) .full X.l4 ∗
    ptsToU128 (p + 40#64) .full (Y.l1 ++ Y.l0) ∗
    ptsToU128 (p + 56#64) .full (Y.l3 ++ Y.l2) ∗
    ptsToU64 (p + 72#64) .full Y.l4 ∗
    ptsToU64 (p + 80#64) .full 1#64 ∗
    ptsToU128 (p + 88#64) .full (0#64 ++ 0#64) ∗
    ptsToU128 (p + 104#64) .full (0#64 ++ 0#64) ∗
    ptsToU64 (p + 120#64) .full T.l0) =
   (ptsToU128 (p + 32#64) .full (Y.l0 ++ X.l4) ∗
    ptsToU128 (p + 48#64) .full (Y.l2 ++ Y.l1) ∗
    ptsToU128 (p + 64#64) .full (Y.l4 ++ Y.l3) ∗
    ptsToU128 (p + 80#64) .full (0#64 ++ 1#64) ∗
    ptsToU128 (p + 96#64) .full (0#64 ++ 0#64) ∗
    ptsToU128 (p + 112#64) .full (T.l0 ++ 0#64))
  simp only [ptsToU128_pair64, BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

private theorem ed51_out_join (p : BitVec 64) (X Y T : Fe51) :
    (ptsTo p .full (Arm64.leBytes128 (X.l1 ++ X.l0)) ∗
     ptsTo (p + 16#64) .full (Arm64.leBytes128 (X.l3 ++ X.l2)) ∗
     ptsTo (p + 32#64) .full (Arm64.leBytes128 (Y.l0 ++ X.l4)) ∗
     ptsTo (p + 48#64) .full (Arm64.leBytes128 (Y.l2 ++ Y.l1)) ∗
     ptsTo (p + 64#64) .full (Arm64.leBytes128 (Y.l4 ++ Y.l3)) ∗
     ptsTo (p + 80#64) .full (Arm64.leBytes128 (0#64 ++ 1#64)) ∗
     ptsTo (p + 96#64) .full (Arm64.leBytes128 (0#64 ++ 0#64)) ∗
     ptsTo (p + 112#64) .full (Arm64.leBytes128 (T.l0 ++ 0#64)) ∗
     ptsTo (p + 128#64) .full (Arm64.leBytes128 (T.l2 ++ T.l1)) ∗
     ptsTo (p + 144#64) .full (Arm64.leBytes128 (T.l4 ++ T.l3))) =
    ptsTo p .full (ed51Bytes ⟨X, Y, fe51One, T⟩) := by
  rw [ptsTo_ed51Bytes_eq]; dsimp only [ed51PtsTo, fe51One]
  rw [ptsTo_fe51Bytes_eq p, ptsTo_fe51Bytes_eq (p + 40#64),
      ptsTo_fe51Bytes_eq (p + 80#64), ptsTo_fe51Bytes_eq (p + 120#64)]
  dsimp only [fe51PtsTo]
  change (ptsToU128 p .full (X.l1 ++ X.l0) ∗
    ptsToU128 (p + 16#64) .full (X.l3 ++ X.l2) ∗
    ptsToU128 (p + 32#64) .full (Y.l0 ++ X.l4) ∗
    ptsToU128 (p + 48#64) .full (Y.l2 ++ Y.l1) ∗
    ptsToU128 (p + 64#64) .full (Y.l4 ++ Y.l3) ∗
    ptsToU128 (p + 80#64) .full (0#64 ++ 1#64) ∗
    ptsToU128 (p + 96#64) .full (0#64 ++ 0#64) ∗
    ptsToU128 (p + 112#64) .full (T.l0 ++ 0#64) ∗
    ptsToU128 (p + 128#64) .full (T.l2 ++ T.l1) ∗
    ptsToU128 (p + 144#64) .full (T.l4 ++ T.l3)) = _
  simp only [ptsToU128_pair64, BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

private theorem bupd_sqrt_out_uninit (p : BitVec 64) (isSq : Bool) (r : Fe51) :
    (ptsToU8 p .full (if isSq then 1#8 else 0#8) ∗
     ptsToUninit (p + 1#64) 7 ∗
     ptsTo (p + 8#64) .full (fe51Bytes r)) ⊢ |==> ptsToUninit p 48 := by
  have h1 : ptsToU8 p .full (if isSq then 1#8 else 0#8) ⊢ |==> ptsToUninit p 1 := by
    simpa [ptsToU8] using ptsTo_uninit_of_full p [if isSq then 1#8 else 0#8]
  have h2 : ptsTo (p + 8#64) .full (fe51Bytes r) ⊢ |==> ptsToUninit (p + 8#64) 40 :=
    bupd_fe51_uninit (p + 8#64) r
  refine Entails.trans (sepConj_mono h1 (sepConj_mono (AtomSep.bupd_intro _) h2)) ?_
  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
  rw [show (48 : Nat) = 1 + (7 + 40) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.refl _

private theorem sub_bias16_0_lo_mask51 (x : BitVec 64) :
    (((((0xfffffffffffffed0#64 : BitVec 64) &&& 0xffffffffffff#64) ||| 0x7000000000000#64) - x) &&& mask51) =
      (bias16_0 - x) &&& mask51 := by
  have hlo : ((((0xfffffffffffffed0#64 : BitVec 64) &&& 0xffffffffffff#64) ||| 0x7000000000000#64) : BitVec 64) =
      0x7fffffffffed0#64 := rfl
  have hdiff : bias16_0 = 0x78000000000000#64 + 0x7fffffffffed0#64 := rfl
  rw [hlo, hdiff]
  have hadd : (0x78000000000000#64 + 0x7fffffffffed0#64) - x =
      (0x7fffffffffed0#64 - x) + 0x78000000000000#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm 0x78000000000000#64]
  rw [hadd]
  apply BitVec.eq_of_toNat_eq
  have hm51 : mask51.toNat = 2 ^ 51 - 1 := by decide
  have hc : (0x78000000000000#64 : BitVec 64).toNat = 15 * 2 ^ 51 := by decide
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_add, hm51, hc,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ ⟨2 ^ 13, by decide⟩, Nat.add_mul_mod_self_right]

private theorem trunc32_ushr51_eq (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (x >>> 51)) = x >>> 51 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
  by_cases h32 : i < 32
  · simp [h32]
  · have hlt : x.toNat < 2 ^ (51 + i) :=
      Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h32, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

private theorem add_bias16_0_sub1 (x : BitVec 64) :
    x + (bias16_0 - 1#64) = (x + bias16_0) - 1#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem mod64_51_eq : (51 : Nat) % 64 = 51 := rfl

private theorem fe51_cond_neg_props (c : Bool) (x : Fe51) (hx : Fe51Tight x) :
    Fe51Tight (if c then fe51Neg x else x) ∧
    fe51ToFp (if c then fe51Neg x else x) = if c then fpNeg (fe51ToFp x) else fe51ToFp x := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hx, trivial⟩
  · exact fe51Neg_props hx.toWide

private theorem fe51_cond_neg_fold_hi (p : BitVec 64) (c : Bool) (x : Fe51) :
    (ptsToU64 (p + 320#64) .full
        (if c then (bias16_0 - x.l0 &&& mask51) + (bias16_k - x.l4) >>> 51 * 19#64 else x.l0) ∗
     ptsTo (p + 328#64) .full
        (Arm64.leBytes128
          ((if c then (bias16_k - x.l2 &&& mask51) + (bias16_k - x.l1) >>> 51 else x.l2) ++
           (if c then (bias16_k - x.l1 &&& mask51) + (bias16_0 - x.l0) >>> 51 else x.l1))) ∗
     ptsTo (p + 344#64) .full
        (Arm64.leBytes128
          ((if c then (bias16_k - x.l4 &&& mask51) + (bias16_k - x.l3) >>> 51 else x.l4) ++
           (if c then (bias16_k - x.l3 &&& mask51) + (bias16_k - x.l2) >>> 51 else x.l3)))) =
    (ptsTo (p + 320#64) .full (Arm64.leBytes128 ((if c then fe51Neg x else x).l1 ++ (if c then fe51Neg x else x).l0)) ∗
     ptsTo (p + 336#64) .full (Arm64.leBytes128 ((if c then fe51Neg x else x).l3 ++ (if c then fe51Neg x else x).l2)) ∗
     ptsToU64 (p + 352#64) .full (if c then fe51Neg x else x).l4) := by
  have h1 := fe51Bytes_ptsTo16_hi (p + 320#64) .full (if c then fe51Neg x else x)
  have h2 := fe51Bytes_ptsTo16_eq (p + 320#64) .full (if c then fe51Neg x else x)
  rw [BitVec.add_assoc, show (320#64 + 8#64 : BitVec 64) = 328#64 from rfl,
      BitVec.add_assoc, show (320#64 + 24#64 : BitVec 64) = 344#64 from rfl] at h1
  rw [BitVec.add_assoc, show (320#64 + 16#64 : BitVec 64) = 336#64 from rfl,
      BitVec.add_assoc, show (320#64 + 32#64 : BitVec 64) = 352#64 from rfl] at h2
  rw [← h2, h1]; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

/-! ## 2. Block 1 (`isSq = true`) & Top-Level `AbiCallOk` Contract (`decompress_ctx_ok`) -/

private theorem decompress_b1_tail_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret a0 : BitVec 64)
    (dqIn : Dfrac) (yBytes : List (BitVec 8)) (yFe xEven xOut : Fe51)
    (env68 : List VDec.IR.Val)
    (hptr : VDec.IR.envGet env68 0 = .i64 (ab 0 + 352#64))
    (hsret : VDec.IR.envGet env68 66 = .i64 sret)
    (hy_len : yBytes.length = 32)
    (hab : (ab 0).toNat + 416 ≤ Arm64.USER_VA_LIMIT)
    (hyFe : fe51FromBytes yBytes = yFe) (hyFe_t : Fe51Tight yFe)
    (hxEven_t : Fe51Tight xEven)
    (hxOut_t : Fe51Tight xOut)
    (hxOut_fp : fe51ToFp xOut =
      if ((leBytesToNat yBytes / 2 ^ 255) % 2 == 1) then fpNeg (fe51ToFp xEven) else fe51ToFp xEven)
    (hsqrt_post' : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) true (fe51ToFp xEven))
    (Q Qtail : List VDec.IR.Val → SepProp)
    (hQ : Q [] = (optEd51PtsTo sret (decodeEdDalek yBytes) ∗ ptsTo a0 dqIn yBytes) ∗
        ptsToUninit (ab 0) 416 ∗ emp) :
    wpOps (decompressCallees pl) ab (edwardsDecompress_ir_1.ops.drop 66) env68
      (ptsToU64 (ab 0 + 352#64) .full xOut.l4 ∗
       ptsTo (ab 0) .full (Arm64.leBytes128 (mask51 ++ mask51)) ∗
       ptsTo (ab 0 + 16#64) .full (Arm64.leBytes128 (bias16_k ++ bias16_k)) ∗
       ptsTo (ab 0 + 32#64) .full (Arm64.leBytes128 (xEven.l1 ++ xEven.l0)) ∗
       ptsTo (ab 0 + 48#64) .full (Arm64.leBytes128 (xEven.l3 ++ xEven.l2)) ∗
       ptsToU64 (ab 0 + 64#64) .full xEven.l4 ∗
       ptsTo (ab 0 + 72#64) .full (Arm64.leBytes128 (yFe.l1 ++ yFe.l0)) ∗
       ptsTo (ab 0 + 88#64) .full (Arm64.leBytes128 (yFe.l3 ++ yFe.l2)) ∗
       ptsToU64 (ab 0 + 104#64) .full yFe.l4 ∗
       ptsToUninit (ab 0 + 112#64) 40 ∗
       ptsToUninit (ab 0 + 152#64) 40 ∗
       ptsToUninit (ab 0 + 192#64) 128 ∗
       ptsTo (ab 0 + 320#64) .full (Arm64.leBytes128 (xOut.l1 ++ xOut.l0)) ∗
       ptsTo (ab 0 + 336#64) .full (Arm64.leBytes128 (xOut.l3 ++ xOut.l2)) ∗
       ptsToUninit (ab 0 + 360#64) 8 ∗
       ptsTo (ab 0 + 368#64) .full (Arm64.leBytes128 (yFe.l1 ++ yFe.l0)) ∗
       ptsTo (ab 0 + 384#64) .full (Arm64.leBytes128 (yFe.l3 ++ yFe.l2)) ∗
       ptsToU64 (ab 0 + 400#64) .full yFe.l4 ∗
       ptsToUninit (ab 0 + 408#64) 8 ∗
       ptsToUninit sret 168 ∗
       ptsTo a0 dqIn yBytes)
      (fun env' P' =>
        VDec.IR.wpTerm (decompressCallees pl)
          (fun bid args P'' => IRReaches edwardsDecompressIR (decompressCallees pl) ab Q bid args P'' Qtail)
          (fun retVals P'' => P'' ⊢ Q retVals)
          edwardsDecompress_ir_1.term env' P' edwardsDecompressIR.allocas ab
          (fun retVals P'' => P'' ⊢ Qtail retVals)) := by
  dsimp only [edwardsDecompress_ir_1, List.drop]
  refine VDec.IR.wpOps_load64_at (addr := ab 0 + 352#64) (v := xOut.l4)
    (haddr := by simp [hptr]) (hent := Entails.refl _) ?_
  ir_steps
  have hxOut_320_eq :
      (ptsTo (ab 0 + 320#64) .full (Arm64.leBytes128 (xOut.l1 ++ xOut.l0)) ∗
       ptsTo (ab 0 + 336#64) .full (Arm64.leBytes128 (xOut.l3 ++ xOut.l2)) ∗
       ptsToU64 (ab 0 + 352#64) .full xOut.l4) =
      ptsTo (ab 0 + 320#64) .full (fe51Bytes xOut) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (fe51Bytes_ptsTo16_eq (ab 0 + 320#64) .full xOut).symm
  have hyFe_368_eq :
      (ptsTo (ab 0 + 368#64) .full (Arm64.leBytes128 (yFe.l1 ++ yFe.l0)) ∗
       ptsTo (ab 0 + 384#64) .full (Arm64.leBytes128 (yFe.l3 ++ yFe.l2)) ∗
       ptsToU64 (ab 0 + 400#64) .full yFe.l4) =
      ptsTo (ab 0 + 368#64) .full (fe51Bytes yFe) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (fe51Bytes_ptsTo16_eq (ab 0 + 368#64) .full yFe).symm
  ir_sep_rw [hxOut_320_eq, hyFe_368_eq]
  ir_call (fe51MulSpec (ab 0 + 152#64) (ab 0 + 320#64) (ab 0 + 368#64) .full .full xOut yFe)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hxOut_t.toWide, hyFe_t.toWide,
    ab_slot_bnd hab (off := 152) (sz := 40), ab_slot_bnd hab (off := 320) (sz := 40), ab_slot_bnd hab (off := 368) (sz := 40)⟩
  ir_exists tOut; ir_pure_left ⟨htOut_t, htOut_fp⟩
  ir_alloca_split (ab 0 + 112#64) [8, 16, 16]
  ir_alloca_split sret [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  ir_sep_rw [← hyFe_368_eq, fe51Bytes_ptsTo16_hi (ab 0 + 152#64) .full tOut]
  ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem
  ir_step_mem; ir_step_mem; ir_step_mem
  ir_pure; simp only [hsret]; ir_step_mem
  ir_pure; simp only [hsret]; ir_step_mem
  ir_step_mem; ir_step_mem
  ir_pure; simp only [hsret]; ir_step_mem
  ir_pure; simp only [hsret]; ir_step_mem
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl,
    show (0#128 : BitVec 128) = 0#64 ++ 0#64 from rfl,
    BitVec.add_assoc]
  have hmid := ed51_mid_reslice (ab 0 + 32#64) xOut yFe tOut
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmid
  ir_sep_rw [hmid]
  ir_step_mem; ir_pure; simp only [hsret]; ir_step_mem
  ir_step_mem; ir_pure; simp only [hsret]; ir_step_mem
  ir_pure; simp only [hsret]; ir_step_mem
  ir_step_mem; ir_pure; simp only [hsret]; ir_step_mem
  ir_pure; simp only [hsret]; ir_step_mem
  ir_pure; simp only [hsret]; ir_step_mem
  ir_steps
  simp only [hsret]
  ir_enter; ir_steps; ir_enter; ir_step_mem
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 320#64) xOut)
  ir_alloca_reclaim (ab 0)
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
  have hvalid := decompress_some_valid hy_len hyFe.symm hxEven_t hsqrt_post' hxOut_t hxOut_fp htOut_t htOut_fp
  rcases hvalid with ⟨hsome, hEdValid⟩
  have hout := ed51_out_join (sret + 8#64) xOut yFe tOut
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hout
  rw [hQ, hsome]; dsimp only [optEd51PtsTo]
  refine Entails.trans ?_ (sepConj_mono (AtomSep.sepConj_mono_left _ (sepConj_mono_right _ (AtomSep.sepExists_intro _ ⟨xOut, yFe, fe51One, tOut⟩))) (Entails.refl _))
  refine Entails.trans ?_ (sepConj_mono (AtomSep.sepConj_mono_left _ (sepConj_mono_right _ (AtomSep.pure_sepConj_intro_left hEdValid (Entails.refl _)))) (Entails.refl _))
  rw [← hout]
  sep_cancel

private theorem decompress_b1_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret a0 : BitVec 64)
    (dqIn : Dfrac) (yBytes : List (BitVec 8)) (yFe xEven : Fe51)
    (hy_len : yBytes.length = 32)
    (hab : (ab 0).toNat + 416 ≤ Arm64.USER_VA_LIMIT)
    (hyFe : fe51FromBytes yBytes = yFe) (hyFe_t : Fe51Tight yFe)
    (hxEven_t : Fe51Tight xEven)
    (hsqrt_post' : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) true (fe51ToFp xEven))
    (Q Qtail : List VDec.IR.Val → SepProp)
    (hQ : Q [] = (optEd51PtsTo sret (decodeEdDalek yBytes) ∗ ptsTo a0 dqIn yBytes) ∗
        ptsToUninit (ab 0) 416 ∗ emp) :
    IRReaches edwardsDecompressIR (decompressCallees pl) ab Q 1
      [VDec.IR.Val.i64 a0, VDec.IR.Val.i64 sret]
      (ptsTo (ab 0) .full (Arm64.leBytes128 (mask51 ++ mask51)) ∗
       ptsTo (ab 0 + 16#64) .full (Arm64.leBytes128 (bias16_k ++ bias16_k)) ∗
       ptsTo (ab 0 + 32#64) .full (Arm64.leBytes128 (xEven.l1 ++ xEven.l0)) ∗
       ptsTo (ab 0 + 48#64) .full (Arm64.leBytes128 (xEven.l3 ++ xEven.l2)) ∗
       ptsToU64 (ab 0 + 64#64) .full xEven.l4 ∗
       ptsTo (ab 0 + 72#64) .full (Arm64.leBytes128 (yFe.l1 ++ yFe.l0)) ∗
       ptsTo (ab 0 + 88#64) .full (Arm64.leBytes128 (yFe.l3 ++ yFe.l2)) ∗
       ptsToU64 (ab 0 + 104#64) .full yFe.l4 ∗
       ptsToUninit (ab 0 + 112#64) 40 ∗
       ptsToUninit (ab 0 + 152#64) 40 ∗
       ptsToUninit (ab 0 + 192#64) 128 ∗
       ptsTo (ab 0 + 320#64) .full (Arm64.leBytes128 (xEven.l1 ++ xEven.l0)) ∗
       ptsTo (ab 0 + 336#64) .full (Arm64.leBytes128 (xEven.l3 ++ xEven.l2)) ∗
       ptsToU64 (ab 0 + 352#64) .full xEven.l4 ∗
       ptsToUninit (ab 0 + 360#64) 8 ∗
       ptsTo (ab 0 + 368#64) .full (Arm64.leBytes128 (yFe.l1 ++ yFe.l0)) ∗
       ptsTo (ab 0 + 384#64) .full (Arm64.leBytes128 (yFe.l3 ++ yFe.l2)) ∗
       ptsToU64 (ab 0 + 400#64) .full yFe.l4 ∗
       ptsToUninit (ab 0 + 408#64) 8 ∗
       ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) ∗
       ptsToUninit sret 168 ∗
       ptsTo a0 dqIn yBytes) Qtail := by
  ir_enter
  have hs31 := ptsTo_split_u8_31 a0 dqIn yBytes hy_len
  ir_sep_rw [hs31]; ir_step_mem; ir_sep_rw [← hs31]
  ir_steps
  ir_call subtleBlackBoxU8Spec with topBit
  ir_pure_left htopBit
  simp only [bb_top_bit_eq] at htopBit
  obtain ⟨signBit, hsignBit⟩ : ∃ b : Bool, ((yBytes[31]'(by omega)).toNat / 128 == 1) = b := ⟨_, rfl⟩
  rw [hsignBit] at htopBit
  have hsign_eq : signBit = ((leBytesToNat yBytes / 2 ^ 255) % 2 == 1) := by
    rw [← hsignBit, decompress_sign_eq_top_bit hy_len]
  have hxEven_320_eq :
      (ptsTo (ab 0 + 320#64) .full (Arm64.leBytes128 (xEven.l1 ++ xEven.l0)) ∗
       ptsTo (ab 0 + 336#64) .full (Arm64.leBytes128 (xEven.l3 ++ xEven.l2)) ∗
       ptsToU64 (ab 0 + 352#64) .full xEven.l4) =
      ptsTo (ab 0 + 320#64) .full (fe51Bytes xEven) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (fe51Bytes_ptsTo16_eq (ab 0 + 320#64) .full xEven).symm
  have hxEven_320_hi :
      ptsTo (ab 0 + 320#64) .full (fe51Bytes xEven) =
      (ptsToU64 (ab 0 + 320#64) .full xEven.l0 ∗
       ptsTo (ab 0 + 328#64) .full (Arm64.leBytes128 (xEven.l2 ++ xEven.l1)) ∗
       ptsTo (ab 0 + 344#64) .full (Arm64.leBytes128 (xEven.l4 ++ xEven.l3))) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using fe51Bytes_ptsTo16_hi (ab 0 + 320#64) .full xEven
  ir_sep_rw [hxEven_320_eq, hxEven_320_hi]
  rw [← ro_symAddr_7 pl]
  ir_step_mem; ir_step_mem
  ir_sep_rw [← hxEven_320_hi, ← hxEven_320_eq]
  ir_step_mem; ir_step_mem
  ir_sep_rw [hxEven_320_eq, hxEven_320_hi]
  ir_step_mem
  have hm51 : (0x7ffffffffffff#64 : BitVec 64) = mask51 := rfl
  have h19 : (0x13#32 : BitVec 32).zeroExtend 64 = 19#64 := rfl
  -- Step ONLY %30 (load .X64) without auto-running ir_pure over all 28 SIMD ops at once
  refine VDec.IR.wpOps.conseq (Entails.of_eq (by rw [AtomSep.sepConj_comm (ptsTo _ _ _), AtomSep.sepConj_assoc, AtomSep.sepConj_assoc])) ?_
  refine VDec.IR.wpOps_load64_at (addr := ab 0 + 320#64) (v := xEven.l0)
    (haddr := by simp [VDec.IR.envGet]) (hent := Entails.refl _) ?_
  -- Step %31..%37 (3x sub2d), simplify immediately to prevent DAG duplication in env
  iterate 7 apply VDec.IR.wpOps_pure_intro
  simp only [VDec.IR.evalPureOp, VDec.IR.envGet,
    AtomSep.Pure.word128OfBytesLE_leBytes128, htopBit, neg_mask64_of_bool,
    vdec_simd_sub2d]
  -- Step %38..%49 (and16b, ext8, umov, dup2d), simplify immediately
  iterate 12 apply VDec.IR.wpOps_pure_intro
  simp only [VDec.IR.evalPureOp, VDec.IR.envGetList, VDec.IR.envGet,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    simd_dup_cond_f, simd_dup_cond_t, simd_umov_cond_t, Bool.false_eq_true, ↓reduceIte,
    vdec_dup2d_eval, vdec_simd_and16b, vdec_simd_ext8, vdec_umov_d1,
    hm51, sub_bias16_0_lo_mask51]
  -- Step %50..%58 (usra51, umaddl, bit16b, scalar sel), simplify immediately
  iterate 9 apply VDec.IR.wpOps_pure_intro
  simp only [VDec.IR.evalPureOp, VDec.IR.envGet,
    vdec_simd_usra51, vdec_simd_bit16b_sel,
    h19, mod64_51_eq, trunc32_ushr51_eq, bv64_sel_neg_sub1]
  -- Now storePairQ at 328,344 and store .X64 at 320
  ir_step_mem; ir_step_mem; ir_step_mem; ir_pure
  have hprops := fe51_cond_neg_props signBit xEven hxEven_t
  have hfold := fe51_cond_neg_fold_hi (ab 0) signBit xEven
  ir_sep_rw [hfold]
  refine VDec.IR.wpOps.conseq ?_
    (decompress_b1_tail_ok ab sret a0 dqIn yBytes yFe xEven (if signBit then fe51Neg xEven else xEven) _
      (by simp [VDec.IR.envGet]) rfl
      hy_len hab hyFe hyFe_t hxEven_t hprops.1 (hsign_eq ▸ hprops.2) hsqrt_post' Q Qtail hQ)
  sep_cancel

set_option maxHeartbeats 1600000 in
/-- Persistent-context `AbiCallOk` contract for `CompressedEdwardsY::decompress`. -/
theorem decompress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (yBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (hro180 : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl)
    (hroEdD : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl)
    (hro190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl)
    (hven : ∀ off ∈ decompressCallOffsets, pl.veneerAt decompressAtom.id off = none)
    (hpow2k_ok : ∀ dst src dqSrc fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqSrc fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hsqrt_ok : ∀ dst uPtr vPtr dqU dqV u v,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId)
        ctx (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr decompressAtom.id) ctx
      (decompressSpec outPtr inPtr dqIn yBytes) := by
  have hdup : ctx ⊢ ctx ∗
      (RODataAtomLoaded cst16_off180Atom pl ∗
       RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ∗
       RODataAtomLoaded cst16_off190Atom pl ∗
       RODataAtomLoaded cst16_off1a0Atom pl) := by
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ ?_)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hro180 ?_)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hroEdD ?_)
    exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hro190 hro1a0)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hcallees : CalleeAbiEnv onExit decompressAtom pl ctx 1760
      edwardsDecompressMachCFG.symSigs (decompressCallees pl) edwardsDecompressMachCFG.sretSyms :=
    calleeAbiEnv_8
      (calleeEntryOk_abi rfl (fun r hr hk _ => hven r.offset (decompress_relocs_mem r hr hk))
        (by rintro _ rfl; exact ⟨_, rfl, {}, by dsimp [subtleBlackBoxU8Spec]; decide, hbb_ok⟩))
      (calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (decompress_relocs_mem r hr hk))
        (by rintro _ ⟨dst, src, dqSrc, fe, k, rfl⟩
            exact ⟨_, rfl, {}, by dsimp [fe51Pow2kSpec]; decide, hpow2k_ok dst src dqSrc fe k⟩))
      (calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (decompress_relocs_mem r hr hk))
        (by rintro _ ⟨dst, pA, pB, dA, dB, a, b, rfl⟩
            exact ⟨_, rfl, {}, by dsimp [fe51MulSpec]; decide, hmul_ok dst pA pB dA dB a b⟩))
      (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hven r.offset (decompress_relocs_mem r hr hk))
        (by rintro _ ⟨dst, uPtr, vPtr, dqU, dqV, u, v, rfl⟩
            exact ⟨_, rfl, {}, by dsimp [fe51SqrtRatioISpec]; decide, hsqrt_ok dst uPtr vPtr dqU dqV u v⟩))
      calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack
    decompressAtom edwardsDecompressMachCFG edwardsDecompressHints edwardsDecompressIR (decompressCallees pl)
    (AbiSpec.withPersCtx
      (RODataAtomLoaded cst16_off180Atom pl ∗
       RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ∗
       RODataAtomLoaded cst16_off190Atom pl ∗
       RODataAtomLoaded cst16_off1a0Atom pl)
      (decompressSpec outPtr inPtr dqIn yBytes))
    1 0 1760 hcode edwardsDecompress_decompiled edwardsDecompress_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, decompressSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret1; intro ab sret a0
  have halloc : allocasUninit ab edwardsDecompressIR.allocas 0 = ptsToUninit (ab 0) 416 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, decompressSpec]; rw [halloc]
  ir_sep_apply (roData_decompress_ent pl)
  ir_pure_left hEdD_bnd
  ir_pure_left ⟨rfl, rfl, hy_len, hout_bnd, hin_bnd⟩
  refine IRReaches.conseq
    (P' := ptsToUninit (ab 0) 416 ∗
      ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ (bias16_0 - 1#64))) ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .discarded (fe51Bytes fe51EdD) ∗
      ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded (Arm64.leBytes128 (0#64 ++ 1#64)) ∗
      ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) ∗
      ptsToUninit sret 168 ∗ ptsTo a0 dqIn yBytes)
    (by sep_cancel)
    (IRReaches.ptsToUninit_va_bound (len := 416) (by decide) fun hab => ?_)
  ir_alloca_split (ab 0) [32, 40, 16, 16, 8, 40, 40, 8, 16, 16, 8, 40, 8, 16, 16, 32, 8, 8, 48]
  -- B0 part 1: load yBytes as 5 overlapping u64 slices -> store yFe at ab 0 + 200 -> call pow2k(yFe, 1) -> y2
  ir_enter
  have hs6 := ptsTo_split_u64_slice a0 dqIn yBytes 6 hy_len (by decide)
  have hs0 : ptsTo a0 dqIn yBytes =
      (ptsToU64 a0 dqIn (Arm64.word64OfBytesLE yBytes 0) ∗
       ptsTo a0 dqIn (yBytes.take 0) ∗ ptsTo (a0 + 8#64) dqIn (yBytes.drop 8)) := by
    simpa using ptsTo_split_u64_slice a0 dqIn yBytes 0 hy_len (by decide)
  have hs12 := ptsTo_split_u64_slice a0 dqIn yBytes 12 hy_len (by decide)
  have hs19 := ptsTo_split_u64_slice a0 dqIn yBytes 19 hy_len (by decide)
  have hs24 := ptsTo_split_u64_slice a0 dqIn yBytes 24 hy_len (by decide)
  ir_sep_rw [hs6]; ir_step_mem; ir_sep_rw [← hs6]
  ir_sep_rw [hs0]; ir_step_mem; ir_sep_rw [← hs0]
  ir_sep_rw [hs12]; ir_step_mem; ir_sep_rw [← hs12]
  ir_sep_rw [hs19]; ir_step_mem; ir_sep_rw [← hs19]
  ir_sep_rw [hs24]; ir_step_mem; ir_sep_rw [← hs24]
  ir_steps
  have hm51 : (0x7ffffffffffff#64 : BitVec 64) = mask51 := rfl
  simp only [hm51, ubfm64_3_53, ubfm64_6_56, ubfm64_1_51, ubfm64_12_62, BitVec.add_assoc]
  obtain ⟨yFe, hyFe⟩ : ∃ v, fe51FromBytes yBytes = v := ⟨_, rfl⟩
  have hyFe_t : Fe51Tight yFe := hyFe ▸ fe51FromBytes_tight yBytes
  have hfold_yFe := (fe51Bytes_to_u64 (ab 0 + 200#64) .full yFe).symm
  conv at hfold_yFe => lhs; rw [← hyFe]; dsimp only [fe51FromBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_yFe
  ir_sep_rw [hfold_yFe]
  ir_call (fe51Pow2kSpec (ab 0 + 240#64) (ab 0 + 200#64) .full yFe 1)
  rotate_left 1; exact ⟨rfl, rfl, rfl, by decide, by decide, hyFe_t.toWide,
    ab_slot_bnd hab (off := 240) (sz := 40), ab_slot_bnd hab (off := 200) (sz := 40)⟩
  ir_exists y2; ir_pure_left ⟨hy2_t, hy2_fp⟩
  -- B0 part 2: compute u = y2 - 1 at ab 0 + 280 using 2D SIMD, store mask51/bias16_k at ab 0 + 0..32, call mul(y2, edD) -> dy2
  rw [← ro_symAddr_4 pl, ← ro_symAddr_5 pl]
  ir_sep_rw [fe51Bytes_ptsTo16_hi (ab 0 + 240#64) .full y2]
  ir_step_mem; ir_step_mem
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, simd_dup_cond_f, simd_dup_cond_t,
    Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    vdec_dup2d_eval]
  ir_step_mem
  ir_sep_rw [← fe51Bytes_ptsTo16_hi (ab 0 + 240#64) .full y2, fe51Bytes_ptsTo16_eq (ab 0 + 240#64) .full y2]
  ir_steps
  have h19 : (0x13#32 : BitVec 32).zeroExtend 64 = 19#64 := rfl
  have hbk : (0x7ffffffffffff0#64 : BitVec 64) = bias16_k := rfl
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, simd_dup_cond_f, simd_dup_cond_t,
    simd_umov_cond_t, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil, vdec_dup2d_eval, vdec_simd_add2d, vdec_simd_and16b,
    vdec_simd_ext8, vdec_umov_d1, vdec_fmov_d0, vdec_simd_usra51,
    h19, hbk, mod64_51_eq, trunc32_ushr51_eq, show (1 : BitVec 64) = 1#64 from rfl, add_bias16_0_sub1,
    BitVec.add_assoc]
  obtain ⟨uFe, huFe⟩ : ∃ v, fe51Sub y2 fe51One = v := ⟨_, rfl⟩
  have hu_props := fe51Sub_props hy2_t.toWide fe51One_tight.toWide
  have hu_t : Fe51Tight uFe := huFe ▸ hu_props.1
  have hu_fp : fe51ToFp uFe = fpSub (fe51ToFp y2) (fe51ToFp fe51One) := huFe ▸ hu_props.2
  have hfold_u := (fe51Bytes_ptsTo16_hi (ab 0 + 280#64) .full uFe).symm
  conv at hfold_u => lhs; rw [← huFe]; dsimp only [fe51Sub, fe51One, fe51WeakReduce]
  simp only [BitVec.sub_zero, BitVec.add_assoc, BitVec.reduceAdd] at hfold_u
  ir_sep_rw [hfold_u, ← fe51Bytes_ptsTo16_eq (ab 0 + 240#64) .full y2]
  rw [ro_symAddr_5 pl]
  ir_call (fe51MulSpec (ab 0 + 32#64) (ab 0 + 240#64) (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id)
    .full .discarded y2 fe51EdD)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hy2_t.toWide, fe51EdD_tight.toWide,
    ab_slot_bnd hab (off := 32) (sz := 40), ab_slot_bnd hab (off := 240) (sz := 40), hEdD_bnd⟩
  ir_exists dy2; ir_pure_left ⟨hdy2_t, hdy2_fp⟩
  -- B0 part 3: compute v = dy2 + 1 at ab 0 + 320, call sqrt_ratio_i(u, v) at ab 0 + 368
  rw [← ro_symAddr_6 pl]
  ir_sep_rw [fe51Bytes_ptsTo16_eq (ab 0 + 32#64) .full dy2]
  ir_steps
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, vdec_simd_add2d,
    show (0 : BitVec 64) = 0#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl,
    BitVec.add_zero, BitVec.add_assoc]
  obtain ⟨vFe, hvFe⟩ : ∃ v, fe51Add dy2 fe51One = v := ⟨_, rfl⟩
  have hv_props := fe51Add_wide_of_tight hdy2_t fe51One_tight
  have hv_w : Fe51Wide vFe := hvFe ▸ hv_props.1
  have hv_fp : fe51ToFp vFe = fpAdd (fe51ToFp dy2) (fe51ToFp fe51One) := hvFe ▸ hv_props.2
  have hfold_v := (fe51Bytes_ptsTo16_eq (ab 0 + 320#64) .full vFe).symm
  conv at hfold_v => lhs; rw [← hvFe]; dsimp only [fe51Add, fe51One]
  simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hfold_v
  ir_sep_rw [hfold_v, ← fe51Bytes_ptsTo16_eq (ab 0 + 32#64) .full dy2]
  ir_call (fe51SqrtRatioISpec (ab 0 + 368#64) (ab 0 + 280#64) (ab 0 + 320#64) .full .full uFe vFe)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hu_t.toWide, hv_w,
    ab_slot_bnd hab (off := 368) (sz := 48), ab_slot_bnd hab (off := 280) (sz := 40), ab_slot_bnd hab (off := 320) (sz := 40)⟩
  ir_exists isSq; ir_exists xEven; ir_pure_left ⟨hxEven_t, hsqrt_post⟩
  -- B0 part 4: shuffle xEven & yFe copies in ab 0, read isSq byte, branch on isSq == 0
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 32#64) dy2)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 320#64) vFe)
  ir_alloca_split (ab 0 + 32#64) [32, 8]
  ir_alloca_split (ab 0 + 320#64) [32, 8]
  ir_sep_rw [fe51Bytes_ptsTo16_eq (ab 0 + 200#64) .full yFe,
             fe51Bytes_ptsTo16_eq (ab 0 + 376#64) .full xEven]
  ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem
  ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem
  ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem
  ir_sep_rw [← fe51Bytes_ptsTo16_eq (ab 0 + 376#64) .full xEven]
  ir_sep_apply (bupd_sqrt_out_uninit (ab 0 + 368#64) isSq xEven)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 240#64) y2)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 280#64) uFe)
  ir_alloca_split (ab 0 + 368#64) [32, 8, 8]
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]
  have hsqrt_post' : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) isSq (fe51ToFp xEven) := by
    have hmul_comm : fpMul (fpSq (fe51ToFp yFe)) edD = fpMul edD (fpSq (fe51ToFp yFe)) := by
      dsimp only [fpMul]; rw [Nat.mul_comm]
    rw [hu_fp, hv_fp, hdy2_fp, hy2_fp, iterFpSq_one, fe51ToFp_one, fe51ToFp_edD, hmul_comm] at hsqrt_post
    exact hsqrt_post
  cases isSq with
  | false =>
    -- B3 -> B4: store 0#64 to sret, leave sret+8..168 uninit
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    ir_alloca_split sret [8, 160]
    ir_enter; ir_steps; ir_enter; ir_step_mem
    ir_alloca_reclaim (ab 0)
    ir_steps
    have hnone : decodeEdDalek yBytes = none :=
      decompress_none_eq hy_len hyFe.symm hsqrt_post'
    dsimp only [VDec.Lift.abiCallPostSret, AbiSpec.withPersCtx, decompressSpec]
    rw [hnone]; dsimp only [optEd51PtsTo]
    change _ ⊢ ((ptsToU64 sret .full 0#64 ∗ ptsToUninit (sret + 8#64) 160) ∗
      ptsTo a0 dqIn yBytes) ∗ ptsToUninit (ab 0) 416 ∗ emp
    sep_cancel
  | true =>
    -- B1 -> B2 -> B4: delegate to `decompress_b1_ok`
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    ir_sep_rw [← fe51Bytes_ptsTo16_eq (ab 0 + 200#64) .full yFe]
    ir_sep_apply (bupd_fe51_uninit (ab 0 + 200#64) yFe)
    have hjoin128 :
        (ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 40 ∗
         ptsToUninit (ab 0 + 240#64) 40 ∗ ptsToUninit (ab 0 + 280#64) 40) =
        ptsToUninit (ab 0 + 192#64) 128 := by
      have h1 : (ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 40) = ptsToUninit (ab 0 + 192#64) 48 := by
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using (@ptsToUninit_add (ab 0 + 192#64) 8 40 (by decide)).symm
      have h2 : (ptsToUninit (ab 0 + 192#64) 48 ∗ ptsToUninit (ab 0 + 240#64) 40) = ptsToUninit (ab 0 + 192#64) 88 := by
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using (@ptsToUninit_add (ab 0 + 192#64) 48 40 (by decide)).symm
      have h3 : (ptsToUninit (ab 0 + 192#64) 88 ∗ ptsToUninit (ab 0 + 280#64) 40) = ptsToUninit (ab 0 + 192#64) 128 := by
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using (@ptsToUninit_add (ab 0 + 192#64) 88 40 (by decide)).symm
      rw [← h3, ← h2, ← h1]; sep_perm
    ir_sep_rw [hjoin128]
    refine IRReaches.conseq ?_
      (decompress_b1_ok ab sret a0 dqIn yBytes yFe xEven hy_len hab hyFe hyFe_t hxEven_t hsqrt_post' _ _ rfl)
    sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress
