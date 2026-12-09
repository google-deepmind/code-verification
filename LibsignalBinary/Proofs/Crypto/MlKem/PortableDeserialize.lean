/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.MlkemPortableDeser11Decomp

/-!
# `PortableVector::deserialize_{4, 5, 11}` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize`)

Re-exports `PortableDeserializeBase` (`deserialize_4` and `deserialize_5`) and proves the `0-sorry`
`AbiCallOk` contract and `byteDecodeRaw` bit-unpacking bridge for `PortableVector::deserialize_11`
in `GeneratedLean.CryptoAtoms` (`LibsignalBinary`) via VDec.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp Entails ptsTo ptsToU64 ptsToUninit ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VDec.IR (evalSimdThreeSameVal evalSimdImmShiftVal evalSimdModImmRmwVal evalSimdInsDupVecVal evalSimdExtVal)
open VDec.Lift (calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_data
  liftFnAtom_abi_sret_sound_alloca_ctx irFnOkWithCtx_abiSret2 irReaches_noAllocas)
open LibsignalBinary.Generated.Crypto (
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom
  cst8_off2b0Atom cst8_off2b8Atom cst8_off2c0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  deserialize11Sym decodeCoeff16 deserializeChunk16Bytes getLsbD_decodeCoeff16
)
open GeneratedLean.VDec.MlkemPortableDeser11Decomp (
  mlkemPortableDeser11MachCFG mlkemPortableDeser11Hints mlkemPortableDeser11IR
  mlkemPortableDeser11_decompiled mlkemPortableDeser11_all64
)

/-! ## `PortableVector::deserialize_11` (`0-sorry`, VDec) -/

/-- Explicit 11-byte → 16-byte (`8 × i16`) unpacker for half of `PortableVector::deserialize_11`. -/
@[expose] def deserialize11Half (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : BitVec 8) :
    List (BitVec 8) :=
  leBytes16 (b0.zeroExtend 16 ||| (((b1 &&& 0x07#8).zeroExtend 16) <<< 8)) ++
  leBytes16 (((b1 >>> 3).zeroExtend 16) ||| (((b2 &&& 0x3f#8).zeroExtend 16) <<< 5)) ++
  leBytes16 (((b2 >>> 6).zeroExtend 16) ||| (b3.zeroExtend 16 <<< 2) |||
    (((b4 &&& 0x01#8).zeroExtend 16) <<< 10)) ++
  leBytes16 (((b4 >>> 1).zeroExtend 16) ||| (((b5 &&& 0x0f#8).zeroExtend 16) <<< 7)) ++
  leBytes16 (((b5 >>> 4).zeroExtend 16) ||| (((b6 &&& 0x7f#8).zeroExtend 16) <<< 4)) ++
  leBytes16 (((b6 >>> 7).zeroExtend 16) ||| (b7.zeroExtend 16 <<< 1) |||
    (((b8 &&& 0x03#8).zeroExtend 16) <<< 9)) ++
  leBytes16 (((b8 >>> 2).zeroExtend 16) ||| (((b9 &&& 0x1f#8).zeroExtend 16) <<< 6)) ++
  leBytes16 (((b9 >>> 5).zeroExtend 16) ||| (b10.zeroExtend 16 <<< 3))

/-- Explicit 22-byte → 32-byte (`16 × i16`) unpacker for `PortableVector::deserialize_11`. -/
@[expose] def deserialize11Out
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) : List (BitVec 8) :=
  deserialize11Half b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ++
  deserialize11Half b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21

/-- `deserialize11Out` matches `deserializeChunk16Bytes 11` on the 22 input bytes. -/
theorem deserialize11Out_eq_chunk
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    deserialize11Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 =
      deserializeChunk16Bytes 11
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
         b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] := by
  let bs : List (BitVec 8) :=
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
     b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  change deserialize11Half b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ++
      deserialize11Half b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 =
    ((List.range 16).map fun i => leBytes16 (decodeCoeff16 11 bs i)).flatten
  rw [hr]; simp only [deserialize11Half, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_assoc, List.append_nil]
  repeat (apply congrArg₂ (· ++ ·); swap)
  all_goals
    apply congrArg leBytes16; apply BitVec.eq_of_getLsbD_eq; intro r hr'
    rw [getLsbD_decodeCoeff16 11 bs _ r (by decide) (by simp [bs])]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp [bs, List.getD_eq_getElem?_getD]

/-- Loaded persistent context for `PortableVector::deserialize_11`. -/
@[expose] def Deserialize11Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom pl ∗
  RODataAtomLoaded cst8_off2b0Atom pl ∗
  RODataAtomLoaded cst8_off2b8Atom pl ∗
  RODataAtomLoaded cst8_off2c0Atom pl

instance (pl : LinkPlacement) : AtomSep.SepPersistent (Deserialize11Ctx pl) := by
  unfold Deserialize11Ctx; infer_instance

/-- AAPCS64 contract for `PortableVector::deserialize_11(bytes: &[u8]) -> PortableVector` (`x8` sret). -/
@[expose] def deserialize11Spec (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜22 ≤ rb.x1.toNat⌝ ∗
    ptsTo rb.x0 dq
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
       b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
    ptsToUninit rb.x8 32
  post := fun rb _ =>
    ptsTo rb.x0 dq
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
       b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
    ptsTo rb.x8 .full
      (deserialize11Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)

#derive_abi_frames deserialize11Spec

private theorem ptsToUninit_32_split_deser11 (p : BitVec 64) :
    ptsToUninit p 32 =
      (ptsToUninit p 8 ∗
       ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 2 ∗
       ptsToUninit (p + 12#64) 2 ∗ ptsToUninit (p + 14#64) 2 ∗
       ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 2 ∗ ptsToUninit (p + 26#64) 2 ∗
       ptsToUninit (p + 28#64) 2 ∗ ptsToUninit (p + 30#64) 2) := by
  have h8 : ∀ q : BitVec 64, ptsToUninit q 8 =
      (ptsToUninit q 2 ∗ ptsToUninit (q + 2#64) 2 ∗ ptsToUninit (q + 4#64) 2 ∗ ptsToUninit (q + 6#64) 2) := fun q => by
    rw [show (8 : Nat) = 4 + 4 from rfl, ptsToUninit_add (by decide),
        show (4 : Nat) = 2 + 2 from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; sep_perm
  rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide),
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  rw [show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl, show BitVec.ofNat 64 8 = 8#64 from rfl,
      show (p + 16#64) + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  rw [h8 (p + 8#64), h8 (p + 24#64)]; simp only [BitVec.add_assoc]; sep_perm

private theorem leBytes64_eq_leBytes16x4 {v : BitVec 64} {w0 w1 w2 w3 : BitVec 16}
    (h0 : v.extractLsb' 0 16 = w0) (h1 : v.extractLsb' 16 16 = w1)
    (h2 : v.extractLsb' 32 16 = w2) (h3 : v.extractLsb' 48 16 = w3) :
    leBytes64 v = leBytes16 w0 ++ (leBytes16 w1 ++ (leBytes16 w2 ++ leBytes16 w3)) := by
  subst h0 h1 h2 h3
  dsimp only [leBytes64, leBytes16, List.cons_append, List.nil_append]
  have hb (s k : Nat) (hk : k ≤ 8) : (v.extractLsb' s 16).extractLsb' k 8 = v.extractLsb' (s + k) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show k + i < 16 by omega, Nat.add_assoc]
  rw [hb 0 0 (by decide), hb 0 8 (by decide), hb 16 0 (by decide), hb 16 8 (by decide),
      hb 32 0 (by decide), hb 32 8 (by decide), hb 48 0 (by decide), hb 48 8 (by decide)]

private theorem roData_deser11 (pl : LinkPlacement) :
    Deserialize11Ctx pl ⊢
      ptsToU64 (pl.atomAddr cst8_off2b8Atom.id) .discarded 0x0780000007e00700#64 ∗
      ptsToU64 (pl.atomAddr cst8_off2b0Atom.id) .discarded 0x0007000200050008#64 ∗
      ptsToU64 (pl.atomAddr cst8_off2c0Atom.id) .discarded 0xfffffffafffd0000#64 := by
  have hb0 : cst8_off2b0Atom.bytes = leBytes64 0x0007000200050008#64 := by decide
  have hb8 : cst8_off2b8Atom.bytes = leBytes64 0x0780000007e00700#64 := by decide
  have hc0 : cst8_off2c0Atom.bytes = leBytes64 0xfffffffafffd0000#64 := by decide
  have h0 : RODataAtomLoaded cst8_off2b0Atom pl ⊢ ptsToU64 (pl.atomAddr cst8_off2b0Atom.id) .discarded 0x0007000200050008#64 := by
    unfold ptsToU64; rw [← hb0]; exact roDataAtomLoaded_noRelocs
  have h8 : RODataAtomLoaded cst8_off2b8Atom pl ⊢ ptsToU64 (pl.atomAddr cst8_off2b8Atom.id) .discarded 0x0780000007e00700#64 := by
    unfold ptsToU64; rw [← hb8]; exact roDataAtomLoaded_noRelocs
  have hc : RODataAtomLoaded cst8_off2c0Atom pl ⊢ ptsToU64 (pl.atomAddr cst8_off2c0Atom.id) .discarded 0xfffffffafffd0000#64 := by
    unfold ptsToU64; rw [← hc0]; exact roDataAtomLoaded_noRelocs
  unfold Deserialize11Ctx
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono h0 (AtomSep.sepConj_mono h8 hc)) (by sep_perm)

private def lane16 (v : BitVec 128) (k : Nat) : BitVec 16 := (v >>> (16 * k)).truncate 16

private theorem bv8_getLsbD_ge (b : BitVec 8) (k : Nat) (h : 8 ≤ k) : b.getLsbD k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) h))

private theorem testBit_eq_decide (n k : Nat) : Nat.testBit n k = decide (Nat.testBit n k = true) := by
  cases Nat.testBit n k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem lane16_uxtl4 (b0 b1 b2 b3 : BitVec 8) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdImmShiftVal false true 1#4 0#3 20#5
      (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0))) 0#128) k =
      (match k with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3).zeroExtend 16 := by
  have hrng : List.range' ([0:8] : Std.Legacy.Range).start ([0:8] : Std.Legacy.Range).size
      ([0:8] : Std.Legacy.Range).step = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  dsimp only [lane16, evalSimdImmShiftVal, evalSimdImmShiftNonZeroExt, word32OfBytesLE]
  simp +decide only [↓reduceIte, show (1#4 ++ 0#3).toNat = 8 from rfl, show 64 / 8 = 8 from rfl,
    show 8 - 8 = 0 from rfl, show 2 * 8 = 16 from rfl, show (1#64 <<< 8 - 1#64) = 255#64 from rfl]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrng]
  simp only [List.forIn_cons, List.forIn_nil, pure, bind, Id.run, List.getD_cons_zero, List.getD_cons_succ]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp +decide only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_ofNat,
        testBit_eq_decide, bv8_getLsbD_ge, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceMul, Nat.reduceLT, Nat.reduceLeDiff, decide_true, decide_false, ↓reduceIte,
        Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or,
        Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false]
      try (rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]; simp +decide)
    | _ + 16, _ => omega
  | _ + 4, _ => omega

private theorem lane16_ext2 (vn vm : BitVec 128) (k : Nat) (hk : k < 3) :
    lane16 (evalSimdExtVal false 2#4 vn vm) k = lane16 vn (k + 1) := by
  dsimp only [lane16, evalSimdExtVal]
  simp +decide only [↓reduceIte]
  match k, hk with
  | 0, _ | 1, _ | 2, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      show (2#4).toNat * 8 = 16 from rfl, Nat.reduceMul, Nat.zero_add,
      show r < 16 by omega, show r < 64 by omega, show r < 128 by omega,
      show 16 + r < 64 by omega, show 16 + r < 128 by omega,
      show 32 + r < 64 by omega, show 32 + r < 128 by omega,
      show 48 + r < 64 by omega,
      show 16 + (16 + r) = 32 + r by omega, show 16 + (32 + r) = 48 + r by omega,
      decide_true, Bool.true_and, ↓reduceIte]
  | _ + 3, _ => omega

set_option linter.unusedSimpArgs false in
private theorem lane16_ins_gpr (imm5 : BitVec 5) (x : BitVec 64) (vd : BitVec 128) (k : Nat) (hk : k < 4)
    (h14 : imm5 = 14#5 ∨ imm5 = 10#5) :
    lane16 (evalSimdInsDupVecVal true false imm5 3#4 (BitVec.zeroExtend 128 x) vd) k =
      if k = (if imm5 = 14#5 then 3 else 2) then x.truncate 16 else lane16 vd k := by
  rcases h14 with rfl | rfl <;> (
    dsimp only [lane16, evalSimdInsDupVecVal, VDec.IR.simdInsDupEsize, VDec.IR.simdInsDupDstIdx]
    simp +decide only [↓reduceIte, show (1#128 <<< 16 - 1#128) = 65535#128 from rfl,
      show (14#5).toNat >>> 2 = 3 from rfl, show (10#5).toNat >>> 2 = 2 from rfl]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      apply BitVec.eq_of_getLsbD_eq; intro r hr
      match r, hr with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
      | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
        simp +decide only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
          testBit_eq_decide, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT, Nat.reduceLeDiff,
          decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
          Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false]
      | _ + 16, _ => omega
    | _ + 4, _ => omega)

set_option linter.unusedSimpArgs false in
private theorem lane16_ins_vec22 (vs vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdInsDupVecVal true true 10#5 4#4 vs vd) k =
      if k = 2 then lane16 vs 2 else lane16 vd k := by
  dsimp only [lane16, evalSimdInsDupVecVal, VDec.IR.simdInsDupEsize, VDec.IR.simdInsDupDstIdx, getSimdLane]
  simp +decide only [↓reduceIte, show (1#128 <<< 16 - 1#128) = 65535#128 from rfl,
    show (10#5).toNat >>> 2 = 2 from rfl, show (4#4).toNat >>> 1 = 2 from rfl]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp +decide only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
        testBit_eq_decide, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT, Nat.reduceLeDiff,
        decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false]
    | _ + 16, _ => omega
  | _ + 4, _ => omega

set_option linter.unusedSimpArgs false in
private theorem lane16_bic4h (vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdModImmRmwVal false true 7#3 22#5 31#5 vd) k = lane16 vd k &&& 0xff#16 := by
  have hmask : ~~~advSimdExpandImm true (BitVec.extractLsb' 1 4 22#5) (7#3 ++ 31#5) =
      0x00ff00ff00ff00ff#64 := by decide
  dsimp only [lane16, evalSimdModImmRmwVal, evalSimdModImmExt]
  simp +decide only [↓reduceIte, hmask]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp +decide only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
        BitVec.getLsbD_ofNat, testBit_eq_decide, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false]
    | _ + 16, _ => omega
  | _ + 4, _ => omega

private theorem lane16_threeSame_bitop (q : Bool) (vn vm vd : BitVec 128) (k : Nat) (hk : k < 4) :
    (lane16 (evalSimdThreeSameVal q false 0#2 3#5 vn vm vd) k = lane16 vn k &&& lane16 vm k) ∧
    (lane16 (evalSimdThreeSameVal q false 2#2 3#5 vn vm vd) k = lane16 vn k ||| lane16 vm k) := by
  cases q <;> constructor <;> (
    dsimp only [lane16, evalSimdThreeSameVal]
    simp +decide only [↓reduceIte]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      apply BitVec.eq_of_getLsbD_eq; intro r hr
      simp [show r < 16 by omega, show 16 + r < 64 by omega, show 32 + r < 64 by omega,
        show 48 + r < 64 by omega, show 16 + r < 128 by omega, show 32 + r < 128 by omega,
        show 48 + r < 128 by omega]
    | _ + 4, _ => omega)

private theorem lane16_and8b (vn vm vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdThreeSameVal false false 0#2 3#5 vn vm vd) k = lane16 vn k &&& lane16 vm k :=
  (lane16_threeSame_bitop false vn vm vd k hk).1

private theorem lane16_orr8b (vn vm vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdThreeSameVal false false 2#2 3#5 vn vm vd) k = lane16 vn k ||| lane16 vm k :=
  (lane16_threeSame_bitop false vn vm vd k hk).2

private theorem lane16_orr16b (vn vm vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdThreeSameVal true false 2#2 3#5 vn vm vd) k = lane16 vn k ||| lane16 vm k :=
  (lane16_threeSame_bitop true vn vm vd k hk).2

private theorem lane16_ins_gpr14 (x : BitVec 64) (vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdInsDupVecVal true false 14#5 3#4 (BitVec.zeroExtend 128 x) vd) k =
      if k = 3 then x.truncate 16 else lane16 vd k :=
  lane16_ins_gpr 14#5 x vd k hk (Or.inl rfl)

private theorem lane16_ins_gpr10 (x : BitVec 64) (vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdInsDupVecVal true false 10#5 3#4 (BitVec.zeroExtend 128 x) vd) k =
      if k = 2 then x.truncate 16 else lane16 vd k :=
  lane16_ins_gpr 10#5 x vd k hk (Or.inr rfl)

set_option linter.unusedSimpArgs false in
private theorem lane16_ushl_cst2b0 (vn vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdThreeSameVal false true 1#2 8#5 vn (BitVec.zeroExtend 128 0x0007000200050008#64) vd) k =
      lane16 vn k <<< (match k with | 0 => 8 | 1 => 5 | 2 => 2 | _ => 7) := by
  have hrng : List.range' ([:64 / 16] : Std.Legacy.Range).start ([:64 / 16] : Std.Legacy.Range).size
      ([:64 / 16] : Std.Legacy.Range).step = [0, 1, 2, 3] := rfl
  dsimp only [lane16, evalSimdThreeSameVal, zipSimdLanes]
  simp +decide only [↓reduceIte, show 8 <<< (1#2).toNat = 16 from rfl]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrng]
  simp only [List.forIn_cons, List.forIn_nil, pure, bind, Id.run,
    show (1#128 <<< 16 - 1#128) = 65535#128 from rfl]
  simp +decide only [↓reduceIte,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (0 * 16) &&& 65535#128)).toInt.toNat = 8 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (1 * 16) &&& 65535#128)).toInt.toNat = 5 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (2 * 16) &&& 65535#128)).toInt.toNat = 2 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (3 * 16) &&& 65535#128)).toInt.toNat = 7 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (0 * 16) &&& 65535#128)).toInt.toNat = 0 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (1 * 16) &&& 65535#128)).toInt).toNat = 3 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (2 * 16) &&& 65535#128)).toInt).toNat = 6 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (3 * 16) &&& 65535#128)).toInt).toNat = 1 from rfl]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp +decide only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_ofNat,
        testBit_eq_decide, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT, Nat.reduceLeDiff,
        decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false]
    | _ + 16, _ => omega
  | _ + 4, _ => omega

set_option linter.unusedSimpArgs false in
private theorem lane16_ushl_cst2c0 (vn vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (evalSimdThreeSameVal false true 1#2 8#5 vn (BitVec.zeroExtend 128 0xfffffffafffd0000#64) vd) k =
      lane16 vn k >>> (match k with | 0 => 0 | 1 => 3 | 2 => 6 | _ => 1) := by
  have hrng : List.range' ([:64 / 16] : Std.Legacy.Range).start ([:64 / 16] : Std.Legacy.Range).size
      ([:64 / 16] : Std.Legacy.Range).step = [0, 1, 2, 3] := rfl
  dsimp only [lane16, evalSimdThreeSameVal, zipSimdLanes]
  simp +decide only [↓reduceIte, show 8 <<< (1#2).toNat = 16 from rfl]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrng]
  simp only [List.forIn_cons, List.forIn_nil, pure, bind, Id.run,
    show (1#128 <<< 16 - 1#128) = 65535#128 from rfl]
  simp +decide only [↓reduceIte,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (0 * 16) &&& 65535#128)).toInt.toNat = 8 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (1 * 16) &&& 65535#128)).toInt.toNat = 5 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (2 * 16) &&& 65535#128)).toInt.toNat = 2 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (3 * 16) &&& 65535#128)).toInt.toNat = 7 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (0 * 16) &&& 65535#128)).toInt.toNat = 0 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (1 * 16) &&& 65535#128)).toInt).toNat = 3 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (2 * 16) &&& 65535#128)).toInt).toNat = 6 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (3 * 16) &&& 65535#128)).toInt).toNat = 1 from rfl]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp +decide only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_ofNat,
        testBit_eq_decide, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT, Nat.reduceLeDiff,
        decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false]
    | _ + 16, _ => omega
  | _ + 4, _ => omega

private theorem extract16_eq_lane16 (v : BitVec 128) (k : Nat) (hk : k < 4) :
    (v.truncate 64).extractLsb' (16 * k) 16 = lane16 v k := by
  dsimp only [lane16]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp [show r < 16 by omega, show 16 + r < 64 by omega,
      show 32 + r < 64 by omega, show 48 + r < 64 by omega, show r < 64 by omega]
  | _ + 4, _ => omega

set_option linter.unusedSimpArgs false in
private theorem deser11_simd_pack4 (u0 u1 u2 u3 u4 u5 : BitVec 8)
    (v0 v1 d1 d2 d3 d4 d5 d6 d7 : BitVec 128)
    (hv0 : ∀ k < 4, lane16 v0 k = (match k with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3).zeroExtend 16)
    (hv1 : ∀ k < 3, lane16 v1 k = (match k with | 0 => u1 | 1 => u2 | _ => u3).zeroExtend 16) :
    leBytes64 (BitVec.truncate 64 (evalSimdThreeSameVal false false 2#2 3#5
      (evalSimdInsDupVecVal true true 10#5 4#4
        (evalSimdThreeSameVal false false 2#2 3#5
          (evalSimdThreeSameVal false true 1#2 8#5
            (evalSimdInsDupVecVal true false 14#5 3#4 (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 u5))) v1)
            (BitVec.zeroExtend 128 0x0007000200050008#64) d1)
          (evalSimdInsDupVecVal true false 10#5 3#4
            (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32
              (Arm64.evalBitfield .W32 .UBFM 0#64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 u4)) 22 0))))
            (evalSimdThreeSameVal true false 2#2 3#5
              (BitVec.zeroExtend 128 0x0780000007e00700#64) (BitVec.zeroExtend 128 0x0780000007e00700#64) d2)) d3)
        (evalSimdThreeSameVal false false 0#2 3#5
          (evalSimdThreeSameVal false true 1#2 8#5
            (evalSimdInsDupVecVal true false 14#5 3#4 (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 u5))) v1)
            (BitVec.zeroExtend 128 0x0007000200050008#64) d4)
          (BitVec.zeroExtend 128 0x0780000007e00700#64) d5))
      (evalSimdThreeSameVal false true 1#2 8#5
        (evalSimdModImmRmwVal false true 7#3 22#5 31#5
          (evalSimdInsDupVecVal true false 14#5 3#4 (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 u4))) v0))
        (BitVec.zeroExtend 128 0xfffffffafffd0000#64) d6) d7)) =
    leBytes16 (u0.zeroExtend 16 ||| (u1 &&& 0x07#8).zeroExtend 16 <<< 8) ++
    (leBytes16 ((u1 >>> 3).zeroExtend 16 ||| (u2 &&& 0x3f#8).zeroExtend 16 <<< 5) ++
    (leBytes16 ((u2 >>> 6).zeroExtend 16 ||| u3.zeroExtend 16 <<< 2 ||| (u4 &&& 0x01#8).zeroExtend 16 <<< 10) ++
     leBytes16 ((u4 >>> 1).zeroExtend 16 ||| (u5 &&& 0x0f#8).zeroExtend 16 <<< 7))) := by
  refine leBytes64_eq_leBytes16x4 ?_ ?_ ?_ ?_
  all_goals
    first
    | rw [show ∀ v : BitVec 128, (v.truncate 64).extractLsb' 0 16 = lane16 v 0 from fun v => extract16_eq_lane16 v 0 (by decide)]
    | rw [show ∀ v : BitVec 128, (v.truncate 64).extractLsb' 16 16 = lane16 v 1 from fun v => extract16_eq_lane16 v 1 (by decide)]
    | rw [show ∀ v : BitVec 128, (v.truncate 64).extractLsb' 32 16 = lane16 v 2 from fun v => extract16_eq_lane16 v 2 (by decide)]
    | rw [show ∀ v : BitVec 128, (v.truncate 64).extractLsb' 48 16 = lane16 v 3 from fun v => extract16_eq_lane16 v 3 (by decide)]
    repeat simp +decide only [lane16_and8b, lane16_orr8b, lane16_orr16b, lane16_ins_vec22,
      lane16_ushl_cst2b0, lane16_ushl_cst2c0, lane16_bic4h, lane16_ins_gpr14, lane16_ins_gpr10,
      hv0, hv1, ↓reduceIte]
    try simp +decide only [Arm64.evalBitfield, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp +decide only [lane16, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
        testBit_eq_decide, bv8_getLsbD_ge, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
        Nat.reduceLT, Nat.reduceLeDiff, decide_true, decide_false, ↓reduceIte,
        Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        Bool.not_true, Bool.not_false]
    | _ + 16, _ => omega

set_option linter.unusedSimpArgs false in
theorem deserialize11_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom.id)
      (Deserialize11Ctx pl)
      (deserialize11Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21) := by
  let env := calleeEnvOfList pl mlkemPortableDeser11MachCFG.symSigs [fun _ => False, fun _ => False, fun _ => False]
  refine liftFnAtom_abi_sret_sound_alloca_ctx
    rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom
    mlkemPortableDeser11MachCFG mlkemPortableDeser11Hints mlkemPortableDeser11IR env
    (deserialize11Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21) 2 0
    (by unfold Deserialize11Ctx; sep_cancel) mlkemPortableDeser11_decompiled mlkemPortableDeser11_all64
    rfl rfl rfl rfl {}
    (calleeAbiEnv_ofList fun i P hP => by
      match i with | 0 | 1 | 2 => cases hP; exact calleeEntryOk_data | _ + 3 => simp at hP) ?_
  apply irFnOkWithCtx_abiSret2; intro ab sret a0 a1 _
  dsimp only [deserialize11Spec, deserialize11Out, deserialize11Half, mlkemPortableDeser11IR, VDec.IR.allocasUninit]
  ir_conseq (ptsToU64 (env.symAddr 0) .discarded 0x0780000007e00700#64 ∗
    ptsToU64 (env.symAddr 1) .discarded 0x0007000200050008#64 ∗
    ptsToU64 (env.symAddr 2) .discarded 0xfffffffafffd0000#64 ∗
    ⌜22 ≤ a1.toNat⌝ ∗
    ptsTo a0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
      b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
    ptsToUninit sret 32)
  · rw [show env.symAddr 0 = pl.atomAddr cst8_off2b8Atom.id by dsimp [env, calleeEnvOfList]; exact BitVec.add_zero _,
        show env.symAddr 1 = pl.atomAddr cst8_off2b0Atom.id by dsimp [env, calleeEnvOfList]; exact BitVec.add_zero _,
        show env.symAddr 2 = pl.atomAddr cst8_off2c0Atom.id by dsimp [env, calleeEnvOfList]; exact BitVec.add_zero _]
    exact Entails.trans (AtomSep.sepConj_mono_left _ (roData_deser11 pl)) (by sep_perm)
  ir_pure_left hx1
  ir_sep_rw [ptsToUninit_32_split_deser11 sret]
  ir_enter; ir_branch_bv hbr1
  · exfalso; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr1; omega
  · ir_enter; ir_branch_bv hbr2
    · exfalso; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr2; omega
    · ir_enter; ir_steps_slice
      ir_ptsTo_merge sret 32
      ir_abi_simp; sep_cancel
      refine Entails.trans (AtomSep.sepConj_elim_left _ _) (Entails.of_eq (congrArg (ptsTo sret .full) ?_))
      simp +zetaDelta +decide only [List.append_assoc, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
        BitVec.ofNat_eq_ofNat]
      rw [deser11_simd_pack4 b0 b1 b2 b3 b4 b5]
      · rw [deser11_simd_pack4 b11 b12 b13 b14 b15 b16]
        · simp only [List.append_assoc]
          repeat (first | exact congrArg₂ (· ++ ·) rfl ?_ | apply congrArg₂ (· ++ ·); swap)
          all_goals
            first | rfl | (
              apply congrArg leBytes16; apply BitVec.eq_of_getLsbD_eq; intro r hr
              try simp +decide only [Arm64.evalBitfield, ↓reduceIte]
              match r, hr with
              | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
              | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
                simp +decide only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
                  BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
                  BitVec.getLsbD_ofNat, testBit_eq_decide, bv8_getLsbD_ge,
                  Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceLT, Nat.reduceLeDiff,
                  decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_and,
                  Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
                  Bool.not_true, Bool.not_false]
              | _ + 16, _ => omega)
        · exact lane16_uxtl4 b11 b12 b13 b14
        · intro k hk; rw [lane16_ext2 _ _ k hk, lane16_uxtl4 b11 b12 b13 b14 (k + 1) (by omega)]
          rcases k with _ | _ | _ | _ <;> rfl
      · exact lane16_uxtl4 b0 b1 b2 b3
      · intro k hk; rw [lane16_ext2 _ _ k hk, lane16_uxtl4 b0 b1 b2 b3 (k + 1) (by omega)]
        rcases k with _ | _ | _ | _ <;> rfl

theorem deserialize11_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [AtomSep.SepPersistent ctx]
    (hctx : ctx ⊢ Deserialize11Ctx pl)
    (hsym : pl.symAddr deserialize11Sym =
      pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom.id := by decide)
    (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    AbiCallOk onExit (pl.symAddr deserialize11Sym) ctx
      (deserialize11Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hctx
    (deserialize11_atom_ok onExit pl dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)

end LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize
