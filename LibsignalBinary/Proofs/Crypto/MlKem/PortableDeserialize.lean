/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import ProofLib.Arm64.V5
import GeneratedLean.VDec.MlKemV5PortDeser11Decomp

/-!
# `PortableVector::deserialize_{4, 5, 11}` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize`)

Re-exports `PortableDeserializeBase` (`deserialize_4` and `deserialize_5`) and proves the `0-sorry`
`AbiCallOk` contract and `byteDecodeRaw` bit-unpacking bridge for `PortableVector::deserialize_11`
in `GeneratedLean.CryptoAtoms` (`LibsignalBinary`) via ProofLib V5.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp Entails emp ptsTo ptsTo_append ptsToU64 ptsToUninit ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open LibsignalBinary.Generated.Crypto (
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom
  cst8_off2b0Atom cst8_off2b8Atom cst8_off2c0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  deserialize11Sym decodeCoeff16 deserializeChunk16Bytes getLsbD_decodeCoeff16
)
open GeneratedLean.VDec.MlKemV5PortDeser11Decomp (
  mlkemV5PortDeser11_cc mlkemV5PortDeser11_ccTable mlkemV5PortDeser11_hints
  mlkemV5PortDeser11_l2 mlkemV5PortDeser11_lowerSoundWith_liveVeneers
)

/-! ## `PortableVector::deserialize_11` (`0-sorry`, ProofLib V5) -/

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

private theorem extract16_eq_lane16 (v : BitVec 128) (k : Nat) (hk : k < 4) :
    (v.truncate 64).extractLsb' (16 * k) 16 = lane16 v k := by
  dsimp only [lane16]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp [show r < 16 by omega, show 16 + r < 64 by omega,
      show 32 + r < 64 by omega, show 48 + r < 64 by omega, show r < 64 by omega]
  | _ + 4, _ => omega

private theorem bufCell_read_ro64 (base v : BitVec 64) :
    (BufCell.init base .discarded (leBytes64 v)).read base .w64 = some (.int .w64 v) := by
  have h := BufCell.read_init_w64 base .discarded (leBytes64 v) 0 (by simp [leBytes64]) (by simp [leBytes64])
  simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h

private theorem bufCell_read_w32_zero (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hBound : bs.length ≤ 2 ^ 64) (hRange : 4 ≤ bs.length) :
    (BufCell.init base dq bs).read base .w32 = some (.int .w32 (word32OfBytesLE bs 0)) := by
  have h := BufCell.read_init_w32 base dq bs 0 hBound hRange
  simpa using h

private theorem bufCell_write_uninit_w16 (base : BitVec 64) (v : Val) :
    (BufCell.uninit base 2).write base .w16 v =
      some [BufCell.init base .full (Val.encodeLE .w16 v)] :=
  BufCell.write_uninit_zero_eq base .w16 v

private theorem bufCell_write_uninit_w64 (base : BitVec 64) (v : Val) :
    (BufCell.uninit base 8).write base .w64 v =
      some [BufCell.init base .full (Val.encodeLE .w64 v)] :=
  BufCell.write_uninit_zero_eq base .w64 v

private def and8bVal (vn vm : BitVec 128) : BitVec 128 :=
  ((vn &&& vm).truncate 64).zeroExtend 128

private def orr8bVal (vn vm : BitVec 128) : BitVec 128 :=
  ((vn ||| vm).truncate 64).zeroExtend 128

private def ushl4hVal (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes false 16 vn vm (fun a b =>
    let shByte : BitVec 8 := b.truncate 8
    let shInt : Int := shByte.toInt
    if shInt >= 0 then
      let amt := shInt.toNat
      if amt >= 16 then 0#128 else (a <<< amt) &&& 65535#128
    else
      let amt := (-shInt).toNat
      if amt >= 16 then 0#128 else a >>> amt)

private def insH2GprVal (vd : BitVec 128) (xn : BitVec 64) : BitVec 128 :=
  (vd &&& ~~~(65535#128 <<< 32)) ||| (((xn.zeroExtend 128) &&& 65535#128) <<< 32)

private def insH3GprVal (vd : BitVec 128) (xn : BitVec 64) : BitVec 128 :=
  (vd &&& ~~~(65535#128 <<< 48)) ||| (((xn.zeroExtend 128) &&& 65535#128) <<< 48)

private def insH2ElemVal (vd vn : BitVec 128) : BitVec 128 :=
  (vd &&& ~~~(65535#128 <<< 32)) ||| (getSimdLane vn 16 2 <<< 32)

private def bic4hFFVal (vd : BitVec 128) : BitVec 128 :=
  (vd.truncate 64).zeroExtend 128 &&& (0x00ff00ff00ff00ff#64).zeroExtend 128

private theorem bic4hFFVal_lane16 (vd : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (bic4hFFVal vd) k = lane16 vd k &&& 0xff#16 := by
  dsimp only [lane16, bic4hFFVal]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

private theorem and8bVal_lane16 (vn vm : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (and8bVal vn vm) k = lane16 vn k &&& lane16 vm k := by
  dsimp only [lane16, and8bVal]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

private theorem orr8bVal_lane16 (vn vm : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (orr8bVal vn vm) k = lane16 vn k ||| lane16 vm k := by
  dsimp only [lane16, orr8bVal]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

private theorem orr128_lane16 (vn vm : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (vn ||| vm) k = lane16 vn k ||| lane16 vm k := by
  dsimp only [lane16]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

private theorem insH2GprVal_lane16 (vd : BitVec 128) (xn : BitVec 64) (k : Nat) (hk : k < 4) :
    lane16 (insH2GprVal vd xn) k = if k = 2 then xn.truncate 16 else lane16 vd k := by
  dsimp only [lane16, insH2GprVal]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

private theorem insH3GprVal_lane16 (vd : BitVec 128) (xn : BitVec 64) (k : Nat) (hk : k < 4) :
    lane16 (insH3GprVal vd xn) k = if k = 3 then xn.truncate 16 else lane16 vd k := by
  dsimp only [lane16, insH3GprVal]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

private theorem insH2ElemVal_lane16 (vd vn : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (insH2ElemVal vd vn) k = if k = 2 then lane16 vn 2 else lane16 vd k := by
  dsimp only [lane16, insH2ElemVal, getSimdLane]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

private theorem ext2_lane16 (vn vm : BitVec 128) (k : Nat) (hk : k < 3) :
    lane16 (evalSimdExtVal false 2#4 vn vm) k = lane16 vn (k + 1) := by
  dsimp only [lane16, evalSimdExtVal]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => bv_solve
  | _ + 3, _ => omega

private theorem ushll4_lane16 (u0 u1 u2 u3 : BitVec 8) (k : Nat) (hk : k < 4) :
    lane16 (ushll8hVal false 0 (BitVec.zeroExtend 128 (u3 ++ u2 ++ u1 ++ u0))) k =
      (match k with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3).zeroExtend 16 := by
  have hrng : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  dsimp only [lane16, ushll8hVal]
  rw [hrng]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul,
    Bool.false_eq_true, ↓reduceIte]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

set_option linter.unusedSimpArgs false in
private theorem ushl4h_cst2b0_lane16 (vn : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (ushl4hVal vn (BitVec.zeroExtend 128 0x0007000200050008#64)) k =
      lane16 vn k <<< (match k with | 0 => 8 | 1 => 5 | 2 => 2 | _ => 7) := by
  have hrng : List.range' ([:64 / 16] : Std.Legacy.Range).start ([:64 / 16] : Std.Legacy.Range).size
      ([:64 / 16] : Std.Legacy.Range).step = [0, 1, 2, 3] := rfl
  dsimp only [lane16, ushl4hVal, zipSimdLanes]
  simp +decide only [↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrng]
  simp only [List.forIn_cons, List.forIn_nil, pure, bind, Id.run,
    show (1#128 <<< 16 - 1#128) = 65535#128 from rfl]
  simp +decide only [↓reduceIte,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (0 * 16) &&& 65535#128)).toInt.toNat = 8 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (1 * 16) &&& 65535#128)).toInt.toNat = 5 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (2 * 16) &&& 65535#128)).toInt.toNat = 2 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> (3 * 16) &&& 65535#128)).toInt.toNat = 7 from rfl]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

set_option linter.unusedSimpArgs false in
private theorem ushl4h_cst2c0_lane16 (vn : BitVec 128) (k : Nat) (hk : k < 4) :
    lane16 (ushl4hVal vn (BitVec.zeroExtend 128 0xfffffffafffd0000#64)) k =
      lane16 vn k >>> (match k with | 0 => 0 | 1 => 3 | 2 => 6 | _ => 1) := by
  have hrng : List.range' ([:64 / 16] : Std.Legacy.Range).start ([:64 / 16] : Std.Legacy.Range).size
      ([:64 / 16] : Std.Legacy.Range).step = [0, 1, 2, 3] := rfl
  dsimp only [lane16, ushl4hVal, zipSimdLanes]
  simp +decide only [↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrng]
  simp only [List.forIn_cons, List.forIn_nil, pure, bind, Id.run,
    show (1#128 <<< 16 - 1#128) = 65535#128 from rfl]
  simp +decide only [↓reduceIte,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (0 * 16) &&& 65535#128)).toInt.toNat = 0 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (1 * 16) &&& 65535#128)).toInt).toNat = 3 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (2 * 16) &&& 65535#128)).toInt).toNat = 6 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> (3 * 16) &&& 65535#128)).toInt).toNat = 1 from rfl]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => bv_solve
  | _ + 4, _ => omega

set_option linter.unusedSimpArgs false in
private theorem deser11_simd_pack4 (u0 u1 u2 u3 u4 u5 : BitVec 8) (v0 v1 : BitVec 128)
    (hv0 : ∀ k < 4, lane16 v0 k = (match k with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3).zeroExtend 16)
    (hv1 : ∀ k < 3, lane16 v1 k = (match k with | 0 => u1 | 1 => u2 | _ => u3).zeroExtend 16) :
    leBytes64 (BitVec.truncate 64
      (orr8bVal
        (insH2ElemVal
          (and8bVal
            (ushl4hVal (insH3GprVal v1 (BitVec.zeroExtend 64 u5))
              (BitVec.zeroExtend 128 0x0007000200050008#64))
            (BitVec.zeroExtend 128 0x0780000007e00700#64))
          (orr8bVal
            (ushl4hVal (insH3GprVal v1 (BitVec.zeroExtend 64 u5))
              (BitVec.zeroExtend 128 0x0007000200050008#64))
            (insH2GprVal
              (BitVec.zeroExtend 128 0x0780000007e00700#64 |||
               BitVec.zeroExtend 128 0x0780000007e00700#64)
              (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.zeroExtend 64 u4) &&& 1#32) <<< 10)))))
        (ushl4hVal
          (bic4hFFVal (insH3GprVal v0 (BitVec.zeroExtend 64 u4)))
          (BitVec.zeroExtend 128 0xfffffffafffd0000#64)))) =
      leBytes16 (u0.zeroExtend 16 ||| (((u1 &&& 0x07#8).zeroExtend 16) <<< 8)) ++
      leBytes16 (((u1 >>> 3).zeroExtend 16) ||| (((u2 &&& 0x3f#8).zeroExtend 16) <<< 5)) ++
      leBytes16 (((u2 >>> 6).zeroExtend 16) ||| (u3.zeroExtend 16 <<< 2) |||
        (((u4 &&& 0x01#8).zeroExtend 16) <<< 10)) ++
      leBytes16 (((u4 >>> 1).zeroExtend 16) ||| (((u5 &&& 0x0f#8).zeroExtend 16) <<< 7)) := by
  simp only [List.append_assoc]
  refine leBytes64_eq_leBytes16x4 ?_ ?_ ?_ ?_
  all_goals
    first
    | rw [show ∀ v : BitVec 128, (v.truncate 64).extractLsb' 0 16 = lane16 v 0 from fun v => extract16_eq_lane16 v 0 (by decide)]
    | rw [show ∀ v : BitVec 128, (v.truncate 64).extractLsb' 16 16 = lane16 v 1 from fun v => extract16_eq_lane16 v 1 (by decide)]
    | rw [show ∀ v : BitVec 128, (v.truncate 64).extractLsb' 32 16 = lane16 v 2 from fun v => extract16_eq_lane16 v 2 (by decide)]
    | rw [show ∀ v : BitVec 128, (v.truncate 64).extractLsb' 48 16 = lane16 v 3 from fun v => extract16_eq_lane16 v 3 (by decide)]
    repeat simp +decide only [and8bVal_lane16, orr8bVal_lane16, orr128_lane16, insH2ElemVal_lane16,
      ushl4h_cst2b0_lane16, ushl4h_cst2c0_lane16, bic4hFFVal_lane16, insH3GprVal_lane16,
      insH2GprVal_lane16, hv0, hv1, ↓reduceIte]
    try dsimp only [lane16]
    bv_solve

private theorem deser11_scalar_ins (a b : BitVec 8) (pos w s : Nat) (m : BitVec 8)
    (h : (pos = 4 ∧ w = 7 ∧ s = 4 ∧ m = 0x7f#8) ∨ (pos = 6 ∧ w = 5 ∧ s = 2 ∧ m = 0x1f#8)) :
    BitVec.truncate 16 (BitVec.zeroExtend 64
      (bvInsertBits pos w (BitVec.truncate 32 (BitVec.zeroExtend 64 a) >>> s)
        (BitVec.truncate 32 (BitVec.zeroExtend 64 b)))) =
      (a >>> s).zeroExtend 16 ||| (((b &&& m).zeroExtend 16) <<< pos) := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    (dsimp only [bvInsertBits]; bv_solve)

private theorem deser11_scalar_triple (a b c : BitVec 8) :
    BitVec.truncate 16 (BitVec.zeroExtend 64
      (bvInsertBits 9 2 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) <<< 1)
        (BitVec.truncate 32 (BitVec.zeroExtend 64 c)) |||
       BitVec.truncate 32 (BitVec.zeroExtend 64 a) >>> 7)) =
      (a >>> 7).zeroExtend 16 ||| (b.zeroExtend 16 <<< 1) ||| (((c &&& 0x03#8).zeroExtend 16) <<< 9) := by
  dsimp only [bvInsertBits]; bv_solve

private theorem deser11_scalar_pair (a b : BitVec 8) :
    BitVec.truncate 16 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 a) >>> 5 |||
       BitVec.truncate 32 (BitVec.zeroExtend 64 b) <<< 3)) =
      (a >>> 5).zeroExtend 16 ||| (b.zeroExtend 16 <<< 3) := by
  bv_solve

private theorem ptsTo_32_merge_deser11 (p : BitVec 64)
    (w0 w16 : List (BitVec 8)) (c4 c5 c6 c7 c12 c13 c14 c15 : BitVec 16)
    (hw0 : w0.length = 8) (hw16 : w16.length = 8) :
    (ptsTo p .full w0 ∗
     ptsTo (p + 8#64) .full (leBytes16 c4) ∗
     ptsTo (p + 10#64) .full (leBytes16 c5) ∗
     ptsTo (p + 12#64) .full (leBytes16 c6) ∗
     ptsTo (p + 14#64) .full (leBytes16 c7) ∗
     ptsTo (p + 16#64) .full w16 ∗
     ptsTo (p + 24#64) .full (leBytes16 c12) ∗
     ptsTo (p + 26#64) .full (leBytes16 c13) ∗
     ptsTo (p + 28#64) .full (leBytes16 c14) ∗
     ptsTo (p + 30#64) .full (leBytes16 c15)) ⊢
    ptsTo p .full
      (w0 ++ leBytes16 c4 ++ leBytes16 c5 ++ leBytes16 c6 ++ leBytes16 c7 ++
       (w16 ++ leBytes16 c12 ++ leBytes16 c13 ++ leBytes16 c14 ++ leBytes16 c15)) := by
  have hlen : ∀ c : BitVec 16, (leBytes16 c).length = 2 := fun c => by simp [leBytes16]
  repeat rw [ptsTo_append (by simp [hw0, hw16, hlen])]
  simp only [List.length_append, hw0, hw16, hlen, Nat.reduceAdd, BitVec.add_assoc,
    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    show (16#64 : BitVec 64) + 10#64 = 26#64 from rfl,
    show (16#64 : BitVec 64) + 12#64 = 28#64 from rfl,
    show (16#64 : BitVec 64) + 14#64 = 30#64 from rfl]
  sep_perm

private theorem buf_step_raw_s32ToV128 {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {x : BitVec 32}
    (hIns : envGetList env argVars = [.int .w32 x])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (x.zeroExtend 128) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 258 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.scalarToV128 .w32).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]) hCont

private theorem buf_step_raw_s64ToV128 {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {x : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 x])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (x.zeroExtend 128) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 259 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.scalarToV128 .w64).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]) hCont

private theorem buf_step_raw_v128ToS64 {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {v : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 (v.truncate 64) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 263 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.int .w64]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.v128ToScalar .w64).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]) hCont

private theorem buf_step_raw_and8b {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (and8bVal vn vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 515 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.threeSame false false 0#2 3#5).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdThreeSameValid, simdThreeSameReadsRd,
      ProofLib.Arm64.V4.evalSimdThreeSameVal, and8bVal]) hCont

private theorem buf_step_raw_orr8b {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (orr8bVal vn vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 579 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.threeSame false false 2#2 3#5).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdThreeSameValid, simdThreeSameReadsRd,
      ProofLib.Arm64.V4.evalSimdThreeSameVal, orr8bVal]) hCont

private theorem buf_step_raw_ushl4h {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushl4hVal vn vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 680 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.threeSame false true 1#2 8#5).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdThreeSameValid, simdThreeSameReadsRd,
      ProofLib.Arm64.V4.evalSimdThreeSameVal, ushl4hVal]) hCont

private theorem buf_step_raw_ext2 {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (evalSimdExtVal false 2#4 vn vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 2114 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.ext false 2#4).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdExtValid]) hCont

private theorem buf_step_raw_insH2Gpr {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {vd : BitVec 128} {xn : BitVec 64}
    (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (insH2GprVal vd xn) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 5283 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true false 10#5 3#4).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdInsDupKind?, simdInsDupEsize,
      simdInsDupDstIdx, insH2GprVal]) hCont

private theorem buf_step_raw_insH3Gpr {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {vd : BitVec 128} {xn : BitVec 64}
    (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (insH3GprVal vd xn) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 5347 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true false 14#5 3#4).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdInsDupKind?, simdInsDupEsize,
      simdInsDupDstIdx, insH3GprVal]) hCont

private theorem buf_step_raw_insH2Elem {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (insH2ElemVal vd vn) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 5796 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true true 10#5 4#4).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdInsDupKind?, simdInsDupEsize,
      simdInsDupDstIdx, insH2ElemVal]) hCont

private theorem buf_step_raw_bic4hFF {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}
    {vd : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (bic4hFFVal vd) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 39935 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) (by decide) hIns (by
    change arm64RawSimdEval (SimdRawKey.modImmRmw false true 11#4 0xff#8).toRawId _ = _
    have hmask : ~~~AsmCore.advSimdExpandImm true 11#4 0xff#8 = 0x00ff00ff00ff00ff#64 := by decide
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdModImmRmwValid,
      ProofLib.Arm64.V4.evalSimdModImmRmwVal, hmask, bic4hFFVal]) hCont

private theorem buf_load_x0_w8 {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {addrVar : VarId}
    {x0 : BitVec 64} {off : Nat} {dq : Dfrac} {bs : List (BitVec 8)} {b : BitVec 8}
    (hAt : m[0]? = some (BufCell.init x0 dq bs))
    (hAddr : (envGet env addrVar).as64 = x0 + (OfNat.ofNat off : BitVec 64))
    (hBound : bs.length ≤ 2 ^ 64) (hLt : off < bs.length) (hGet : bs[off] = b)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w8 b :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w8 addrVar) :: rest) env regs k) Q arm64BufRawSem := by
  refine buf_step_load_at 0 hAddr hAt ?_ hCont
  have h := BufCell.read_init_w8 x0 dq bs off hBound hLt
  rw [hGet] at h
  exact h

private theorem buf_load_x0_w32_off {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {addrVar : VarId}
    {x0 : BitVec 64} {off : Nat} {dq : Dfrac} {bs : List (BitVec 8)}
    (hAt : m[0]? = some (BufCell.init x0 dq bs))
    (hAddr : (envGet env addrVar).as64 = x0 + (OfNat.ofNat off : BitVec 64))
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + 4 ≤ bs.length)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 (word32OfBytesLE bs off) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs k) Q arm64BufRawSem := by
  refine buf_step_load_at 0 hAddr hAt ?_ hCont
  exact BufCell.read_init_w32 x0 dq bs off hBound hRange

private theorem buf_load_x0_w32_zero {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {addrVar : VarId}
    {x0 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hAt : m[0]? = some (BufCell.init x0 dq bs))
    (hAddr : (envGet env addrVar).as64 = x0)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : 4 ≤ bs.length)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 (word32OfBytesLE bs 0) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_load_at 0 hAddr hAt (bufCell_read_w32_zero _ _ _ hBound hRange) hCont

private theorem buf_load_ro64 {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop} {addrVar : VarId}
    (idx : Nat) {base v : BitVec 64}
    (hAt : m[idx]? = some (BufCell.init base .discarded (leBytes64 v)))
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 v :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_load_at idx hAddr hAt (bufCell_read_ro64 base v) hCont

private def deser11Ext (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty
    (fun s => match s with
      | 0 => pl.atomAddr cst8_off2b8Atom.id
      | 1 => pl.atomAddr cst8_off2b0Atom.id
      | 2 => pl.atomAddr cst8_off2c0Atom.id
      | _ => pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom.id)
    mlkemV5PortDeser11_ccTable

private def deser11Prog : MidProg :=
  MidProg.add MidProg.empty 3 { fn := mlkemV5PortDeser11_l2, cc := 0 }

private theorem liveVeneers_deser11 (pl : LinkPlacement) :
    (AtomSep.emp : SepProp) ⊢
      AtomLiveVeneersLoaded
        rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom
        mlkemV5PortDeser11_hints pl := by
  have hchk :
      rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom.relocs.all
        (fun r =>
          !(r.kind == .call26 || r.kind == .jump26) ||
          !mlkemV5PortDeser11_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  exfalso
  have hall := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, Bool.not_true, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at hall
  rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
  have hbad := hall b hb
  simp [hnd, hlo, hhi] at hbad

private theorem deser11Linked (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    Arm64ProgLinked onExit (Deserialize11Ctx pl) deser11Prog (deser11Ext pl) (fun _ => 16) .sysv := by
  refine arm64ProgLinked_single (fun _ _ _ _ _ h => False.elim h) rfl fun envCtx hSym _ _ _ => ?_
  refine (mlkemV5PortDeser11_lowerSoundWith_liveVeneers onExit pl (Deserialize11Ctx pl) envCtx
    (by unfold Deserialize11Ctx; sep_cancel)
    (AtomSep.Entails.trans (by sep_cancel) (liveVeneers_deser11 pl))
    (fun desc hmem => by
      rw [hSym]
      simp only [mlkemV5PortDeser11_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;>
        (simp only [deser11Ext, Arm64EnvCtx.empty, LinkPlacement.resolveTarget_atom_zero]
         exact BitVec.add_zero _))).forget

private def deser11InitMem (symAddr : SymId → BitVec 64) (dq : Dfrac) (sret x0 : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) : BufMem :=
  [.init x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
                b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21],
   .uninit sret 8,
   .uninit (sret + 8#64) 2,
   .uninit (sret + 10#64) 2,
   .uninit (sret + 12#64) 2,
   .uninit (sret + 14#64) 2,
   .uninit (sret + 16#64) 8,
   .uninit (sret + 24#64) 2,
   .uninit (sret + 26#64) 2,
   .uninit (sret + 28#64) 2,
   .uninit (sret + 30#64) 2,
   .init (symAddr 0) .discarded (leBytes64 0x0780000007e00700#64),
   .init (symAddr 1) .discarded (leBytes64 0x0007000200050008#64),
   .init (symAddr 2) .discarded (leBytes64 0xfffffffafffd0000#64)]

private def deser11FinalMem (symAddr : SymId → BitVec 64) (dq : Dfrac) (sret x0 : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) : BufMem :=
  [.init x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
                b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21],
   .init sret .full
     (leBytes16 (b0.zeroExtend 16 ||| (((b1 &&& 0x07#8).zeroExtend 16) <<< 8)) ++
      leBytes16 (((b1 >>> 3).zeroExtend 16) ||| (((b2 &&& 0x3f#8).zeroExtend 16) <<< 5)) ++
      leBytes16 (((b2 >>> 6).zeroExtend 16) ||| (b3.zeroExtend 16 <<< 2) |||
        (((b4 &&& 0x01#8).zeroExtend 16) <<< 10)) ++
      leBytes16 (((b4 >>> 1).zeroExtend 16) ||| (((b5 &&& 0x0f#8).zeroExtend 16) <<< 7))),
   .init (sret + 8#64) .full
     (leBytes16 (((b5 >>> 4).zeroExtend 16) ||| (((b6 &&& 0x7f#8).zeroExtend 16) <<< 4))),
   .init (sret + 10#64) .full
     (leBytes16 (((b6 >>> 7).zeroExtend 16) ||| (b7.zeroExtend 16 <<< 1) |||
       (((b8 &&& 0x03#8).zeroExtend 16) <<< 9))),
   .init (sret + 12#64) .full
     (leBytes16 (((b8 >>> 2).zeroExtend 16) ||| (((b9 &&& 0x1f#8).zeroExtend 16) <<< 6))),
   .init (sret + 14#64) .full
     (leBytes16 (((b9 >>> 5).zeroExtend 16) ||| (b10.zeroExtend 16 <<< 3))),
   .init (sret + 16#64) .full
     (leBytes16 (b11.zeroExtend 16 ||| (((b12 &&& 0x07#8).zeroExtend 16) <<< 8)) ++
      leBytes16 (((b12 >>> 3).zeroExtend 16) ||| (((b13 &&& 0x3f#8).zeroExtend 16) <<< 5)) ++
      leBytes16 (((b13 >>> 6).zeroExtend 16) ||| (b14.zeroExtend 16 <<< 2) |||
        (((b15 &&& 0x01#8).zeroExtend 16) <<< 10)) ++
      leBytes16 (((b15 >>> 1).zeroExtend 16) ||| (((b16 &&& 0x0f#8).zeroExtend 16) <<< 7))),
   .init (sret + 24#64) .full
     (leBytes16 (((b16 >>> 4).zeroExtend 16) ||| (((b17 &&& 0x7f#8).zeroExtend 16) <<< 4))),
   .init (sret + 26#64) .full
     (leBytes16 (((b17 >>> 7).zeroExtend 16) ||| (b18.zeroExtend 16 <<< 1) |||
       (((b19 &&& 0x03#8).zeroExtend 16) <<< 9))),
   .init (sret + 28#64) .full
     (leBytes16 (((b19 >>> 2).zeroExtend 16) ||| (((b20 &&& 0x1f#8).zeroExtend 16) <<< 6))),
   .init (sret + 30#64) .full
     (leBytes16 (((b20 >>> 5).zeroExtend 16) ||| (b21.zeroExtend 16 <<< 3))),
   .init (symAddr 0) .discarded (leBytes64 0x0780000007e00700#64),
   .init (symAddr 1) .discarded (leBytes64 0x0007000200050008#64),
   .init (symAddr 2) .discarded (leBytes64 0xfffffffafffd0000#64)]

private theorem deser11_buf_reach (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dq : Dfrac) (sret x0 x1 : BitVec 64) (hx1 : 22 ≤ x1.toNat)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    BufReaches (promoteFn mlkemV5PortDeser11_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = deser11FinalMem symAddr dq sret x0
               b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
      mlkemV5PortDeser11_l2.entry
      [.int .w64 sret, .int .w64 x0, .int .w64 x1]
      (initRegs Mem2RegPlan.empty)
      (deser11InitMem symAddr dq sret x0
        b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
      arm64BufRawSem := by
  dsimp only [deser11InitMem, deser11FinalMem]
  buf_enter; buf_pure 16; buf_branch
  · exfalso; rename_i h
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq] at h
    omega
  · buf_enter; buf_pure 16; buf_branch
    · exfalso; rename_i h
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq] at h
      omega
    · buf_enter
      have hBnd : ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
                    b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] : List (BitVec 8)).length ≤ 2 ^ 64 := by
        simp
      repeat (first
        | buf_pure 4
        | (refine buf_step_raw_s32ToV128 rfl ?_)
        | (refine buf_step_raw_s64ToV128 rfl ?_)
        | (refine buf_step_raw_v128ToS64 rfl ?_)
        | (refine buf_step_isaRaw_orr16b rfl ?_)
        | (refine buf_step_isaRaw_ushll8h_0 rfl ?_)
        | (refine buf_step_raw_and8b rfl ?_)
        | (refine buf_step_raw_orr8b rfl ?_)
        | (refine buf_step_raw_ushl4h rfl ?_)
        | (refine buf_step_raw_ext2 rfl ?_)
        | (refine buf_step_raw_insH2Gpr rfl ?_)
        | (refine buf_step_raw_insH3Gpr rfl ?_)
        | (refine buf_step_raw_insH2Elem rfl ?_)
        | (refine buf_step_raw_bic4hFF rfl ?_)
        | (refine buf_load_x0_w8 rfl rfl hBnd (by simp) rfl ?_)
        | (refine buf_load_x0_w32_off rfl rfl hBnd (by simp) ?_)
        | (refine buf_load_x0_w32_zero rfl rfl hBnd (by simp) ?_)
        | (refine buf_load_ro64 11 rfl rfl ?_)
        | (refine buf_load_ro64 12 rfl rfl ?_)
        | (refine buf_load_ro64 13 rfl rfl ?_)
        | (buf_store 2; (focus with_reducible exact bufCell_write_uninit_w16 _ _); dsimp only [List.cons_append, List.nil_append])
        | (buf_store 7; (focus with_reducible exact bufCell_write_uninit_w16 _ _); dsimp only [List.cons_append, List.nil_append])
        | (buf_store 8; (focus with_reducible exact bufCell_write_uninit_w16 _ _); dsimp only [List.cons_append, List.nil_append])
        | (buf_store 5; (focus with_reducible exact bufCell_write_uninit_w16 _ _); dsimp only [List.cons_append, List.nil_append])
        | (buf_store 3; (focus with_reducible exact bufCell_write_uninit_w16 _ _); dsimp only [List.cons_append, List.nil_append])
        | (buf_store 4; (focus with_reducible exact bufCell_write_uninit_w16 _ _); dsimp only [List.cons_append, List.nil_append])
        | (buf_store 9; (focus with_reducible exact bufCell_write_uninit_w16 _ _); dsimp only [List.cons_append, List.nil_append])
        | (buf_store 6; (focus with_reducible exact bufCell_write_uninit_w64 _ _); dsimp only [List.cons_append, List.nil_append])
        | (buf_store 1; (focus with_reducible exact bufCell_write_uninit_w64 _ _); dsimp only [List.cons_append, List.nil_append])
        | (buf_store 10; (focus with_reducible exact bufCell_write_uninit_w16 _ _); dsimp only [List.cons_append, List.nil_append])
        | buf_br
        | buf_enter
        | buf_ret)
      refine ⟨⟨[], rfl⟩, ?_⟩
      simp only [Val.encodeLE, Val.asInt, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ,
        deser11_scalar_ins _ _ 4 7 4 0x7f#8 (Or.inl ⟨rfl, rfl, rfl, rfl⟩),
        deser11_scalar_ins _ _ 6 5 2 0x1f#8 (Or.inr ⟨rfl, rfl, rfl, rfl⟩),
        deser11_scalar_triple, deser11_scalar_pair]
      have hw0 : word32OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
          b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] 0 = b3 ++ b2 ++ b1 ++ b0 := by
        simp [word32OfBytesLE]
      have hw11 : word32OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
          b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] 11 = b14 ++ b13 ++ b12 ++ b11 := by
        simp [word32OfBytesLE]
      rw [hw0, hw11]
      rw [deser11_simd_pack4 b0 b1 b2 b3 b4 b5 _ _ (ushll4_lane16 b0 b1 b2 b3)
        (fun k hk => by
          rw [ext2_lane16 _ _ k hk, ushll4_lane16 b0 b1 b2 b3 (k + 1) (by omega)]
          rcases k with _ | _ | _ | _ <;> rfl)]
      rw [deser11_simd_pack4 b11 b12 b13 b14 b15 b16 _ _ (ushll4_lane16 b11 b12 b13 b14)
        (fun k hk => by
          rw [ext2_lane16 _ _ k hk, ushll4_lane16 b11 b12 b13 b14 (k + 1) (by omega)]
          rcases k with _ | _ | _ | _ <;> rfl)]

theorem deserialize11_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom.id)
      (Deserialize11Ctx pl)
      (deserialize11Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21) := by
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 2)
    (deser11Linked onExit pl) rfl (Nat.le_refl 16)
    (preFn := fun sret xs => match xs with
      | [x0, x1] =>
          ⌜22 ≤ x1.toNat⌝ ∗
          ptsTo x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
            b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
          ptsToUninit sret 32
      | _ => ⌜False⌝)
    (postFn := fun sret xs => match xs with
      | [x0, _] =>
          ptsTo x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
            b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
          ptsTo sret .full
            (deserialize11Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
              b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    ?_ (by rfl) (by omega)
  intro sret xs hlen
  match xs, hlen with
  | [x0, x1], _ =>
    dsimp only [List.map]
    refine Entails.trans (by rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; exact Entails.rfl) ?_
    refine AtomSep.pure_sepConj_elim_left fun hx1 => ?_
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (roData_deser11 pl)) ?_
    rw [ptsToUninit_32_split_deser11 sret]
    refine Entails.trans ?_
      (wpProgCall_of_bufReaches_noKept (A := arm64V4Arch) (raw := arm64BufRawSem)
        (rets := [])
        (m₀ := deser11InitMem (deser11Ext pl).symAddr dq sret x0
                 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
        (m₁ := deser11FinalMem (deser11Ext pl).symAddr dq sret x0
                 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
        (F := emp)
        Mem2RegPlan.empty rfl rfl (checkMem2Reg_empty _) rfl
        (fun ab _ => deser11_buf_reach (deser11Ext pl).symAddr ab dq sret x0 x1 hx1
          b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
        ?_)
    · simp only [deser11InitMem, arm64V4Arch_logic_sepConj,
        interpBufMem_arm64_init, interpBufMem_arm64_uninit, interpBufMem_arm64_nil,
        ptsToU64, deser11Ext, Arm64EnvCtx.empty]
      sep_perm
    · simp only [deser11FinalMem, arm64V4Arch_logic_sepConj,
        interpBufMem_arm64_init, interpBufMem_arm64_nil, matchGprList,
        deserialize11Out, deserialize11Half]
      refine Entails.trans ?_
        (AtomSep.sepConj_mono Entails.rfl
          (ptsTo_32_merge_deser11 sret _ _ _ _ _ _ _ _ _ _ (by simp [leBytes16]) (by simp [leBytes16])))
      sep_cancel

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
