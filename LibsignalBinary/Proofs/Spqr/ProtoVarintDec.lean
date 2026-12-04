/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrDecodeVarintDecomp
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase

/-!
# SPQR v1.6.0 `prost::encoding::varint::decode_varint` Contract (`ProtoVarintDec`)

Proves `prost_decode_varint_of_code` and `prost_decode_varint_atom_ok` (`0-sorry`) for
`decodeVarintAtom` via `ProofLib.VDec` (`GeneratedLean.VDec.SpqrDecodeVarintDecomp`), delegating
the slow fallback to `LibsignalBinary.Proofs.Spqr.Varint` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintDec

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails Reaches emp ptsTo ptsToU64
  ptsToUninit sepExists sepExists_intro sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_intro_left bupd_frame_r
  ptsTo_uninit_of_full ptsTo_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (DecodeErr decodeVarint decodeVarintAux)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open GeneratedLean.VDec.SpqrDecodeVarintDecomp (spqrDecodeVarintMachCFG spqrDecodeVarintHints
  spqrDecodeVarintIR spqrDecodeVarint_decompiled spqrDecodeVarint_all64
  spqrDecodeVarint_ir_0 spqrDecodeVarint_ir_1 spqrDecodeVarint_ir_2 spqrDecodeVarint_ir_3
  spqrDecodeVarint_ir_4 spqrDecodeVarint_ir_5 spqrDecodeVarint_ir_6 spqrDecodeVarint_ir_7
  spqrDecodeVarint_ir_8 spqrDecodeVarint_ir_9 spqrDecodeVarint_ir_10 spqrDecodeVarint_ir_11
  spqrDecodeVarint_ir_12 spqrDecodeVarint_ir_13 spqrDecodeVarint_ir_14 spqrDecodeVarint_ir_15
  spqrDecodeVarint_ir_16 spqrDecodeVarint_ir_17 spqrDecodeVarint_ir_18 spqrDecodeVarint_ir_19
  spqrDecodeVarint_ir_20 spqrDecodeVarint_ir_21 spqrDecodeVarint_ir_22 spqrDecodeVarint_ir_23
  spqrDecodeVarint_ir_24 spqrDecodeVarint_ir_25 spqrDecodeVarint_ir_26 spqrDecodeVarint_ir_27
  spqrDecodeVarint_ir_28 spqrDecodeVarint_ir_29 spqrDecodeVarint_ir_30 spqrDecodeVarint_ir_31
  spqrDecodeVarint_ir_32)
open LibsignalBinary.Proofs.Spqr.Defs (extProstDecodeErrorFromSym)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn
  prostDecodeVarintSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (decodeVarintAtom ProtoEncodePlacement
  ProtoVarintCodeCtx veneer_none_of_all prostDecodeErrOwn_of_inner_zero)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase (ErrFromHyp bv64_ofNat_sub
  cursor_advance_bound prostKindNonOwning_of_word ptsToU64_pair_eq decodeVarintAux_ok_drop)
open LibsignalBinary.Proofs.Spqr.Varint (spqrDecodeVarintSlowSym invalidVarintKindWord
  decodeVarintSlowAtom SliceRefOwn prostErrFromCallSpec DecodeVarintSlowPost decodeVarintSlowSpec
  protoDecodeVarint_ok_iff_varintSlow decode_varint_slow_sym_ok)
open LibsignalBinary.Proofs.Wire.Prost (ProstDecodeErrorInnerOwn prostDecodeErrorFromSpec)
open VDec.IR (AllocaId CalleeEnv IRFnOk IRReaches Op Val wpOps wpOps_call1 wpOps_call2
  allocasUninit envGet)
open VDec.Lift (abiCallSpec calleeEnvOfList calleeAbiEnv_2 calleeEntryOk_abi irFnOk_abi1
  liftFnAtom_abi_sound_withMaxCalleeStack sepPure_frame_intro)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)

/-! ## 1. Pure Byte-Payload & Fast-Cascade BitVector Lemmas -/

private def bytePayload (b : BitVec 8) : Nat := (b &&& 0x7f#8).toNat
private theorem bytePayload_eq_mod (b : BitVec 8) : bytePayload b = b.toNat % 128 :=
  Nat.and_two_pow_sub_one_eq_mod b.toNat 7
private theorem bytePayload_lt (b : BitVec 8) : bytePayload b < 128 := by rw [bytePayload_eq_mod]; omega

private theorem byte_bit7_false {b : BitVec 8} (hf : b.getLsbD 7 = false) :
    b.toNat = bytePayload b ∧ b < 0x80#8 := by
  have hlt := b.isLt; have htb : b.toNat.testBit 7 = false := hf
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb; rw [bytePayload_eq_mod]
  exact ⟨by omega, BitVec.lt_def.mpr (by change b.toNat < 128; omega)⟩

private theorem byte_bit7_true {b : BitVec 8} (ht : b.getLsbD 7 = true) :
    b.toNat = bytePayload b + 128 ∧ ¬ (b < 0x80#8) := by
  have hlt := b.isLt; have htb : b.toNat.testBit 7 = true := ht
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb; rw [bytePayload_eq_mod]
  exact ⟨by omega, fun h => by have := BitVec.lt_def.mp h; change b.toNat < 128 at this; omega⟩

private theorem bv64_or_shift_eq {acc s : Nat} (b : BitVec 8) (hacc : acc < 2 ^ s) :
    BitVec.ofNat 64 acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< s) =
      BitVec.ofNat 64 (acc + bytePayload b * 2 ^ s) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hze : ((b &&& 0x7f#8).zeroExtend 64).toNat = bytePayload b := BitVec.toNat_setWidth_of_le (by omega)
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases his : i < s
  · simp only [his, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
      BitVec.getLsbD_ofNat, hi, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ s = 2 ^ i * 2 ^ (s - i) := by rw [← Nat.pow_add]; congr 1; omega
    obtain ⟨d, hd⟩ : ∃ d, s - i = d + 1 := ⟨s - i - 1, by omega⟩
    have hrew : acc + bytePayload b * 2 ^ s = acc + (2 * (bytePayload b * 2 ^ d)) * 2 ^ i := by
      rw [hpow, hd, Nat.pow_succ]; ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
  · simp only [his, decide_false, Bool.not_false, Bool.true_and]
    have hacc_b : (BitVec.ofNat 64 acc).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : s ≤ i)
      rw [Nat.div_eq_of_lt (by omega)]; simp
    rw [hacc_b, Bool.false_or,
      show ((b &&& 0x7f#8).zeroExtend 64).getLsbD (i - s) = (bytePayload b).testBit (i - s) by rw [← hze]; rfl]
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ s * 2 ^ (i - s) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt hacc, Nat.zero_add]

private theorem decAux_step_true {k acc : Nat} {bs : List (BitVec 8)}
    (hk : k < 9) (hlen : k < bs.length) (hacc : acc < 2 ^ (k * 7)) (ht : bs[k].getLsbD 7 = true) :
    decodeVarintAux (10 - k) k (BitVec.ofNat 64 acc) (bs.drop k) =
      decodeVarintAux (10 - (k + 1)) (k + 1)
        (BitVec.ofNat 64 (acc + bytePayload bs[k] * 2 ^ (k * 7))) (bs.drop (k + 1)) := by
  obtain ⟨f, hf⟩ : ∃ f, 10 - k = f + 1 := ⟨9 - k, by omega⟩
  rw [List.drop_eq_getElem_cons hlen, hf, show 10 - (k + 1) = f by omega]
  simp only [decodeVarintAux, beq_false_of_ne (by omega : k ≠ 9), Bool.false_eq_true, ↓reduceIte,
    (byte_bit7_true ht).2, bv64_or_shift_eq _ hacc]

private theorem decAux_step_false {k acc : Nat} {bs : List (BitVec 8)}
    (hk : k < 9) (hlen : k < bs.length) (hacc : acc < 2 ^ (k * 7)) (hf : bs[k].getLsbD 7 = false) :
    decodeVarintAux (10 - k) k (BitVec.ofNat 64 acc) (bs.drop k) =
      .ok (BitVec.ofNat 64 (acc + bytePayload bs[k] * 2 ^ (k * 7)), bs.drop (k + 1)) := by
  obtain ⟨f, hfl⟩ : ∃ f, 10 - k = f + 1 := ⟨9 - k, by omega⟩
  rw [List.drop_eq_getElem_cons hlen, hfl]
  simp only [decodeVarintAux, beq_false_of_ne (by omega : k ≠ 9), Bool.false_eq_true, ↓reduceIte,
    (byte_bit7_false hf).2, bv64_or_shift_eq _ hacc]

private theorem decAux_9_ok {acc : Nat} {bs : List (BitVec 8)}
    (hlen : 9 < bs.length) (hacc : acc < 2 ^ 63) (hle1 : bs[9].toNat ≤ 1) :
    decodeVarintAux 1 9 (BitVec.ofNat 64 acc) (bs.drop 9) =
        .ok (BitVec.ofNat 64 (acc + bs[9].toNat * 2 ^ 63), bs.drop 10) ∧
      (BitVec.ofNat 64 acc ||| (bs[9].zeroExtend 64 <<< 63)) =
        BitVec.ofNat 64 (acc + bs[9].toNat * 2 ^ 63) := by
  have hnge : ¬ (bs[9] ≥ 0x02#8) := fun h => by have := BitVec.le_def.mp h; change 2 ≤ bs[9].toNat at this; omega
  have hbp : bytePayload bs[9] = bs[9].toNat := by rw [bytePayload_eq_mod]; omega
  have hmask : (bs[9] &&& 0x7f#8) = bs[9] := BitVec.eq_of_toNat_eq hbp
  refine ⟨?_, ?_⟩
  · rw [List.drop_eq_getElem_cons hlen]; simp only [decodeVarintAux, beq_self_eq_true, ↓reduceIte, hnge]
    rw [bv64_or_shift_eq _ hacc, hbp]
  · conv => lhs; arg 2; arg 1; rw [← hmask]
    rw [bv64_or_shift_eq _ hacc, hbp]

private theorem protoDecodeVarint_err_of_varintSlow_none {bs : List (BitVec 8)}
    (hnone : varintSlow bs = none) : ∃ err, decodeVarint bs = .error err := by
  cases hdec : decodeVarint bs with
  | error err => exact ⟨err, rfl⟩
  | ok p =>
    obtain ⟨val, rest⟩ := p; obtain ⟨k, hk1, hkle, rfl⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hdec
    have hsome := (protoDecodeVarint_ok_iff_varintSlow bs val k).mpr ⟨hk1, hkle, hdec⟩
    rw [hnone] at hsome; cases hsome

private theorem sext64_bit63 : ∀ b : BitVec 8, (b.signExtend 64).getLsbD 63 = b.getLsbD 7 := by decide
private theorem sext32_ze64_bit31 : ∀ b : BitVec 8, ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by decide
private theorem sext32_and_ff : ∀ b : BitVec 8, (b.signExtend 32 &&& 0xff#32) = b.zeroExtend 32 := by decide
private theorem sext64_trunc32_zext8 : ∀ b : BitVec 8,
    (((b.signExtend 64).truncate 32).truncate 8).zeroExtend 32 = b.zeroExtend 32 := by decide
private theorem sext64_trunc32_and_7f : ∀ b : BitVec 8,
    (((b.signExtend 64).truncate 32) &&& 0x7f#32).zeroExtend 64 = BitVec.ofNat 64 (bytePayload b) := by decide
private theorem sext64_of_bit7_false : ∀ b : BitVec 8,
    b.getLsbD 7 = false → b.signExtend 64 = BitVec.ofNat 64 (bytePayload b) := by decide
private theorem zext32_zext64_eq : ∀ b : BitVec 8, (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by decide

private theorem fast32_s1 (bPrev bCur : BitVec 8) (hp : bPrev.getLsbD 7 = true) :
    (((bCur.zeroExtend 32) <<< 7) + bPrev.zeroExtend 32 - 0x80#32).toNat =
      bytePayload bPrev + bCur.toNat * 128 := by
  have hp_n := (byte_bit7_true hp).1; have hbp := bytePayload_lt bPrev; have hbc := bCur.isLt
  have hze_c : (bCur.zeroExtend 32).toNat = bCur.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have hze_p : (bPrev.zeroExtend 32).toNat = bPrev.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have hsum : (((bCur.zeroExtend 32) <<< 7) + bPrev.zeroExtend 32).toNat = bCur.toNat * 128 + bPrev.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hze_c, hze_p,
      Nat.mod_eq_of_lt (by omega : bCur.toNat * 2 ^ 7 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : bCur.toNat * 2 ^ 7 + bPrev.toNat < 2 ^ 32)]; rfl
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsum]; change 128 ≤ _; omega)), hsum]; change _ - 128 = _; omega

private theorem fast32_step {w : BitVec 32} {acc s : Nat} (bCur : BitVec 8)
    (hs : s = 14 ∨ s = 21) (hacc : acc < 2 ^ s) (hw : w.toNat = acc + 2 ^ s) :
    (w + (bCur.zeroExtend 32 <<< s) - BitVec.ofNat 32 (2 ^ s)).toNat = acc + bCur.toNat * 2 ^ s := by
  have hbc := bCur.isLt; have hze : (bCur.zeroExtend 32).toNat = bCur.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have h2s : 2 ^ s < 2 ^ 32 := by rcases hs with rfl | rfl <;> omega
  have hsum : (w + (bCur.zeroExtend 32 <<< s)).toNat = acc + 2 ^ s + bCur.toNat * 2 ^ s := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hw, hze,
      Nat.mod_eq_of_lt (by rcases hs with rfl | rfl <;> omega),
      Nat.mod_eq_of_lt (by rcases hs with rfl | rfl <;> omega)]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2s, hsum]; omega)),
    hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2s]; omega

private theorem fast32_s4 {w : BitVec 32} {acc : Nat}
    (hacc : acc < 2 ^ 28) (hw : w.toNat = acc + 268435456) :
    (w >>> 28) ≠ 0#32 ∧ (w + 0xf0000000#32).toNat = acc := by
  refine ⟨fun hz => ?_, ?_⟩
  · have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw] at ht; change (acc + 268435456) / 268435456 = 0 at ht; omega
  · rw [BitVec.toNat_add, hw, show (0xf0000000#32).toNat = 4026531840 from rfl,
      show acc + 268435456 + 4026531840 = acc + 2 ^ 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem ze64_of_toNat32 {w : BitVec 32} {n : Nat} (hw : w.toNat = n) :
    w.zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw]

private theorem bv64_add_shl {lo hi s : Nat} (hfit : lo + hi * 2 ^ s < 2 ^ 64) :
    BitVec.ofNat 64 lo + (BitVec.ofNat 64 hi <<< s) = BitVec.ofNat 64 (lo + hi * 2 ^ s) := by
  have hhi_sh : hi * 2 ^ s < 2 ^ 64 := by omega
  have hhi := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right hi (Nat.two_pow_pos s)) hhi_sh
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : lo < 2 ^ 64), Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hhi_sh, Nat.mod_eq_of_lt hfit]

private theorem bv64_add_neg1 (p : BitVec 64) {n : Nat} (hpos : 0 < n) (hn : n < 2 ^ 64) :
    p + BitVec.ofNat 64 n + 0xffffffffffffffff#64 = p + BitVec.ofNat 64 (n - 1) := by
  have h1 : (0xffffffffffffffff#64 : BitVec 64) = -BitVec.ofNat 64 1 := rfl
  rw [BitVec.add_assoc, h1, ← BitVec.sub_eq_add_neg, bv64_ofNat_sub hpos hn]

/-! ## 2. Slice Byte-Load Combinator & Callee Environment -/

private theorem ptsTo_focus_byte_eq (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hoff : off < bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]] ∗
        (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 1)) dq (bs.drop (off + 1)))) := by
  have hsplit : bs = bs.take off ++ [bs[off]] ++ bs.drop (off + 1) := by
    have h1 := (List.take_append_drop off bs).symm; rw [List.drop_eq_getElem_cons hoff] at h1; simp
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen2 : (bs.take off ++ [bs[off]]).length = off + 1 := by rw [List.length_append, hlen1]; rfl
  conv => lhs; rw [hsplit]
  rw [ptsTo_append (by rw [hlen2, List.length_drop]; omega), hlen2,
    ptsTo_append (by rw [hlen1]; simp; omega), hlen1]; sep_perm

private theorem wpOps_load8_byte_dq {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {signed out64 : Bool} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {P R : SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hoff : off < bs.length) (hbs : bs.length ≤ 2 ^ 64)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off) (hent : P ⊢ ptsTo base dq bs ∗ R)
    (hnext : wpOps callees ab rest (VDec.IR.decodeLoadVal .B8 signed out64 [bs[off]] :: env)
      (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.load .B8 signed out64 addrIdx :: rest) env P k := by
  have hbi := ptsTo_focus_byte_eq base dq bs off hoff hbs
  refine wpOps.conseq hent (wpOps.step ?_ (fun _ _ h => h))
  refine ⟨dq, [bs[off]], (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 1)) dq (bs.drop (off + 1))) ∗ R,
    rfl, by rw [haddr, hbi]; sep_perm, wpOps.conseq (by rw [haddr, hbi]; sep_perm) hnext⟩

private abbrev errOutPred (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : List (BitVec 8) → BitVec 64 → SepProp :=
  fun kb ep => ProstDecodeErrorInnerOwn block ep kb 0 [] ∗ heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)

private def prostErrFromUninitPadSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (pa sa sn : Nat) : AbiSpec where
  stackNeed := 32 + sn
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
    ptsToU64 kindPtr .full invalidVarintKindWord ∗ ptsToUninit (kindPtr + 8#64) 40 ∗ heap pa sa
  post := fun _ rb' =>
    |==> (ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block rb'.x0 0 ∗
      heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))

private theorem prostErrFromUninitPad_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (pa sa sn : Nat) (herr_from : ErrFromHyp onExit pl ctx heap block sn) :
    AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
      (prostErrFromUninitPadSpec heap block kindPtr pa sa sn) := by
  intro rb cap hsp hcap; dsimp only [prostErrFromUninitPadSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
      (ptsToUninit (kindPtr + 8#64) 40 ∗ (ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp cap ∗
        ptsToU64 kindPtr .full invalidVarintKindWord ∗ heap pa sa)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, h48, hpa, hsa⟩ =>
      Reaches.materialize_uninit (kindPtr + 8#64) 40 fun padBs hpad_len => ?_)
  have hmerge48 : (ptsTo kindPtr .full (leBytes64 invalidVarintKindWord) ∗ ptsTo (kindPtr + 8#64) .full padBs) =
      ptsTo kindPtr .full (leBytes64 invalidVarintKindWord ++ padBs) := by
    have hl8 : (leBytes64 invalidVarintKindWord).length = 8 := by simp [leBytes64]
    rw [ptsTo_append (by rw [hl8, hpad_len]; omega), hl8]
  have hlen48 : (leBytes64 invalidVarintKindWord ++ padBs).length = 48 := by rw [List.length_append, hpad_len]; rfl
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (Carbon.sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    (Reaches.mono_pre ?_ (herr_from kindPtr (leBytes64 invalidVarintKindWord ++ padBs) pa sa rb cap hsp hcap))
  · dsimp only [prostDecodeErrorFromSpec]
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full kindPtr _) (sepConj_mono_left _
      (prostDecodeErrOwn_of_inner_zero block rb'.x0 _ (prostKindNonOwning_of_word padBs (k := 1) (by omega) rfl)))) ?_
    rw [hlen48]; exact bupd_frame_r _ _
  · dsimp only [prostDecodeErrorFromSpec]
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp cap ∗
      ((ptsTo kindPtr .full (leBytes64 invalidVarintKindWord) ∗ ptsTo (kindPtr + 8#64) .full padBs) ∗ heap pa sa)) ?_
    rw [hmerge48]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, h48, hlen48, hpa, hsa⟩ Entails.rfl)))

private def decodeVarintCallees (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa allocStackNeed : Nat) : CalleeEnv :=
  calleeEnvOfList pl spqrDecodeVarintMachCFG.symSigs [
    fun s => s = abiCallSpec 2 2 (decodeVarintSlowSpec bufPtrPtr slicePtr dataPtr .full dq bs
      (32 + allocStackNeed) (heap pa sa) (errOutPred heap block pa sa)),
    fun s => ∃ kindPtr, s = abiCallSpec 1 1 (prostErrFromUninitPadSpec heap block kindPtr pa sa allocStackNeed)]

private theorem decodeVarintAtom_reloc_offs :
    ∀ r ∈ decodeVarintAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (r.target = .sym spqrDecodeVarintSlowSym false ∨ r.target = .sym extProstDecodeErrorFromSym false) →
      r.offset = 0x1c8 ∨ r.offset = 0x1e0 := by decide

private theorem decodeVarintCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa sn : Nat)
    (hven1c8 : pl.veneerAt decodeVarintAtom.id 0x1c8 = none)
    (hven1e0 : pl.veneerAt decodeVarintAtom.id 0x1e0 = none)
    (hslow : AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx
      (decodeVarintSlowSpec bufPtrPtr slicePtr dataPtr .full dq bs (32 + sn) (heap pa sa) (errOutPred heap block pa sa)))
    (herr_from : ErrFromHyp onExit pl ctx heap block sn) :
    VDec.Lift.CalleeAbiEnv onExit decodeVarintAtom pl ctx (96 + sn) spqrDecodeVarintMachCFG.symSigs
      (decodeVarintCallees pl heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn) := by
  have hnoVen : ∀ (sym : String), (sym = spqrDecodeVarintSlowSym ∨ sym = extProstDecodeErrorFromSym) →
      ∀ r ∈ decodeVarintAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym sym false →
        pl.veneerAt decodeVarintAtom.id r.offset = none := by
    intro sym hsym r hr hk ht
    have ht' : r.target = .sym spqrDecodeVarintSlowSym false ∨ r.target = .sym extProstDecodeErrorFromSym false := by
      rcases hsym with rfl | rfl <;> [exact Or.inl ht; exact Or.inr ht]
    rcases decodeVarintAtom_reloc_offs r hr hk ht' with h | h <;> rw [h] <;> assumption
  refine calleeAbiEnv_2 ?_ ?_
  · refine calleeEntryOk_abi (symName := spqrDecodeVarintSlowSym) rfl (hnoVen _ (Or.inl rfl)) ?_
    rintro _ rfl; exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [decodeVarintSlowSpec]; omega, hslow⟩
  · refine calleeEntryOk_abi (symName := extProstDecodeErrorFromSym) rfl (hnoVen _ (Or.inr rfl)) ?_
    rintro _ ⟨kindPtr, rfl⟩
    exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [prostErrFromUninitPadSpec]; omega,
      prostErrFromUninitPad_ok heap block kindPtr pa sa sn herr_from⟩

/-! ## 3. Shared IR Epilogues (`blk 30`, `blk 31`, `blk 32`) & Fast Cascade (`IRFnOk`) -/

private theorem mod32_14 : 14 % 32 = 14 := rfl
private theorem mod32_21 : 21 % 32 = 21 := rfl
private theorem mod32_28 : 28 % 32 = 28 := rfl
private theorem mod64_28 : 28 % 64 = 28 := rfl
private theorem mod64_63 : 63 % 64 = 63 := rfl

local macro "ir_blk" : tactic =>
  `(tactic| (
    refine IRReaches.step rfl ?_
    dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, List.append,
      spqrDecodeVarint_ir_0, spqrDecodeVarint_ir_1, spqrDecodeVarint_ir_2, spqrDecodeVarint_ir_3,
      spqrDecodeVarint_ir_4, spqrDecodeVarint_ir_5, spqrDecodeVarint_ir_6, spqrDecodeVarint_ir_7,
      spqrDecodeVarint_ir_8, spqrDecodeVarint_ir_9, spqrDecodeVarint_ir_10, spqrDecodeVarint_ir_11,
      spqrDecodeVarint_ir_12, spqrDecodeVarint_ir_13, spqrDecodeVarint_ir_14, spqrDecodeVarint_ir_15,
      spqrDecodeVarint_ir_16, spqrDecodeVarint_ir_17, spqrDecodeVarint_ir_18, spqrDecodeVarint_ir_19,
      spqrDecodeVarint_ir_20, spqrDecodeVarint_ir_21, spqrDecodeVarint_ir_22, spqrDecodeVarint_ir_23,
      spqrDecodeVarint_ir_24, spqrDecodeVarint_ir_25, spqrDecodeVarint_ir_26, spqrDecodeVarint_ir_27,
      spqrDecodeVarint_ir_28, spqrDecodeVarint_ir_29, spqrDecodeVarint_ir_30, spqrDecodeVarint_ir_31,
      spqrDecodeVarint_ir_32]
    ir_pure
    repeat (first | rw [mod32_14] | rw [mod32_21] | rw [mod32_28] | rw [mod64_28] | rw [mod64_63])))

set_option hygiene false in
local macro "ir_load8" hoff:term "," haddr:term : tactic =>
  `(tactic| (
    refine wpOps_load8_byte_dq (base := dataPtr) (dq := dq) (bs := bs) $hoff hbs_le $haddr (by ir_pull_frame) ?_
    dsimp only [VDec.IR.decodeLoadVal, List.headD]; ir_pure
    repeat (first | rw [mod32_14] | rw [mod32_21] | rw [mod32_28] | rw [mod64_28] | rw [mod64_63])))

private abbrev DecIRPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rv => VDec.Lift.abiCallPost
    (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
      pa sa (mallocPhysCost 72) (mallocSlotsCost 72) (160 + sn))
    [.i64 bufPtrPtr] 2 rv ∗ allocasUninit ab spqrDecodeVarintIR.allocas 0

private abbrev DecState (heap : Nat → Nat → SepProp) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗
  heap pa sa ∗ ptsToUninit (ab 0) 48

private theorem ok_post_finish {heap : Nat → Nat → SepProp}
    {bufPtrPtr slicePtr dataPtr val : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {pa sa m : Nat}
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hm_le : m ≤ bs.length) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 m) ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (bs.length - m)) ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    ⌜(0#64 : BitVec 64) = 0#64 ∧ val = val⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - (bs.drop m).length)) (bs.drop m) ∗
    ptsTo dataPtr dq bs ∗ heap pa sa := by
  have hdl : (bs.drop m).length = bs.length - m := List.length_drop
  have hm_eq : bs.length - (bs.drop m).length = m := by rw [hdl]; omega
  have hcur : (dataPtr + BitVec.ofNat 64 m).toNat + (bs.drop m).length ≤ 2 ^ 64 := by
    rw [hdl]; exact cursor_advance_bound hbnd.2.2 hm_le
  dsimp only [ProstBufCursorOwn]; rw [hm_eq, hdl]
  refine pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 m) ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (bs.length - m))) ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ?_)
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hbnd.1, hbnd.2.1, hdl ▸ hcur⟩ Entails.rfl)

private theorem err_post_finish {block : BitVec 64 → Nat → SepProp} {heap : Nat → Nat → SepProp}
    {bufPtrPtr slicePtr dataPtr errPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {pa sa : Nat} {ab : AllocaId → BitVec 64} :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block errPtr 0 ∗ heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗
      ptsToUninit (ab 0) 48) ⊢
    (sepExists fun physAfter => sepExists fun slotsAfter =>
      ⌜(1#64 : BitVec 64) = 1#64 ∧ pa - mallocPhysCost 72 ≤ physAfter ∧ sa - mallocSlotsCost 72 ≤ slotsAfter⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block errPtr 0 ∗ heap physAfter slotsAfter) ∗ (ptsToUninit (ab 0) 48 ∗ emp) := by
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block errPtr 0 ∗ heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) ∗
    (ptsToUninit (ab 0) 48 ∗ emp)) (sepConj_mono_left _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
  refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
  exact pure_sepConj_intro_left ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl

private theorem dec_ok_blk30 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bufPtrPtr slicePtr dataPtr val : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {pa sa sn m : Nat} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp} (hbs_lt : bs.length < 2 ^ 64)
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hm_le : m ≤ bs.length) (hdec : decodeVarint bs = .ok (val, bs.drop m)) :
    IRReaches spqrDecodeVarintIR (decodeVarintCallees pl heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn) ab
      (DecIRPost heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn ab)
      30 [.i64 dataPtr, .i64 (BitVec.ofNat 64 m), .i64 (BitVec.ofNat 64 bs.length), .i64 slicePtr, .i64 val]
      (DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab) (tailPost := tailPost) := by
  unfold DecState; ir_blk; ir_steps; ir_ret
  dsimp only [DecIRPost, VDec.Lift.abiCallPost, prostDecodeVarintSpec, spqrDecodeVarintIR, allocasUninit]
  rw [hdec, bv64_ofNat_sub hm_le hbs_lt]
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ (ok_post_finish (val := val) hbnd hm_le))

private theorem dec_err_blk31 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {err : DecodeErr} {pa sa sn : Nat} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa) (hdec : decodeVarint bs = .error err) :
    IRReaches spqrDecodeVarintIR (decodeVarintCallees pl heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn) ab
      (DecIRPost heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn ab)
      31 [] (DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab) (tailPost := tailPost) := by
  unfold DecState
  refine IRReaches.conseq (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ heap pa sa)) ?_
  refine IRReaches.ptsToUninit_va_bound (by decide : 0 < 48) fun hab_va => ?_
  have hab48 : (ab 0).toNat + 48 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  rw [show (48 : Nat) = 8 + 40 from rfl, Carbon.ptsToUninit_add (by omega)]
  ir_blk; refine VDec.IR.wpOps_store64_uninit (by ir_pull_frame) ?_; ir_pure
  refine wpOps_call1 (spec := abiCallSpec 1 1 (prostErrFromUninitPadSpec heap block (ab 0) pa sa sn))
    (R := ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs) ?_ ?_ fun errPtr => ?_
  · dsimp [decodeVarintCallees, VDec.Lift.calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨ab 0, rfl⟩
  · ir_abi_simp; dsimp only [prostErrFromUninitPadSpec]
    exact sepPure_frame_intro ⟨rfl, hab48, hbudget.1, hbudget.2⟩ (by sep_perm)
  · ir_abi_simp; dsimp only [prostErrFromUninitPadSpec]; ir_bupd
    have hforget : (ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
        |==> ptsToUninit slicePtr 16 := by
      rw [← ptsToU64_pair_eq]; have hl : (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)).length = 16 := by simp [leBytes64]
      rw [← hl]; exact ptsTo_uninit_of_full slicePtr _
    ir_conseq (|==> (ptsToUninit slicePtr 16 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block errPtr 0 ∗ heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗ ptsToUninit (ab 0) 48))
    · exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hforget) (bupd_frame_r _ _))
    ir_bupd; ir_pure; ir_ret
    dsimp only [DecIRPost, VDec.Lift.abiCallPost, prostDecodeVarintSpec, spqrDecodeVarintIR, allocasUninit]
    rw [hdec]; exact Entails.trans (by sep_perm) err_post_finish

private theorem dec_slow_blk32 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bufPtrPtr slicePtr dataPtr x1v : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {pa sa sn : Nat} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp} (hbs_lt : bs.length < 2 ^ 64)
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    IRReaches spqrDecodeVarintIR (decodeVarintCallees pl heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn) ab
      (DecIRPost heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn ab)
      32 [.i64 bufPtrPtr, .i64 x1v] (DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab) (tailPost := tailPost) := by
  unfold DecState; ir_blk
  refine wpOps_call2 (spec := abiCallSpec 2 2 (decodeVarintSlowSpec bufPtrPtr slicePtr dataPtr .full dq bs
      (32 + sn) (heap pa sa) (errOutPred heap block pa sa))) (R := ptsToUninit (ab 0) 48)
    (by dsimp [decodeVarintCallees, VDec.Lift.calleeEnvOfList, VDec.Lift.calleePredAt]) ?_ fun r0 r1 => ?_
  · ir_abi_simp; dsimp only [decodeVarintSlowSpec, SliceRefOwn]
    exact sepPure_frame_intro ⟨rfl, hbs_lt, hbnd.2.2⟩ (by sep_perm)
  · ir_abi_simp; dsimp only [decodeVarintSlowSpec, DecodeVarintSlowPost, SliceRefOwn, errOutPred]
    cases hvs : varintSlow bs with
    | some p =>
      obtain ⟨val, k⟩ := p; obtain ⟨_, hkle, hdec_ok⟩ := (protoDecodeVarint_ok_iff_varintSlow bs val k).mp hvs
      dsimp only; ir_pure_left hr; rcases hr with ⟨rfl, rfl⟩; ir_pure; ir_ret
      dsimp only [DecIRPost, VDec.Lift.abiCallPost, prostDecodeVarintSpec, spqrDecodeVarintIR, allocasUninit]
      rw [hdec_ok]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (ok_post_finish (val := r1) hbnd hkle))
    | none =>
      obtain ⟨err, hdec_err⟩ := protoDecodeVarint_err_of_varintSlow_none hvs; dsimp only
      ir_conseq (∃ₛ padBs : List (BitVec 8), ⌜r0 = 1#64 ∧ padBs.length = 40⌝ ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (min 10 bs.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (bs.length - min 10 bs.length)) ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrorInnerOwn block r1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
        heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗ ptsToUninit (ab 0) 48)
      · simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
        exact Carbon.sepExists_mono fun _ => by sep_perm
      ir_exists padBs; ir_pure_left hr; rcases hr with ⟨rfl, _⟩
      have hforget : (ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (min 10 bs.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (bs.length - min 10 bs.length))) ⊢ |==> ptsToUninit slicePtr 16 := by
        rw [← ptsToU64_pair_eq]
        have hl : (leBytes64 (dataPtr + BitVec.ofNat 64 (min 10 bs.length)) ++
            leBytes64 (BitVec.ofNat 64 (bs.length - min 10 bs.length))).length = 16 := by simp [leBytes64]
        rw [← hl]; exact ptsTo_uninit_of_full slicePtr _
      ir_conseq (|==> (ptsToUninit slicePtr 16 ∗ ProstDecodeErrOwn block r1 0 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsTo dataPtr dq bs ∗ heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗ ptsToUninit (ab 0) 48))
      · refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hforget (sepConj_mono_left _
          (prostDecodeErrOwn_of_inner_zero block r1 _ (prostKindNonOwning_of_word padBs (k := 1) (by omega) rfl))))
          (bupd_frame_r _ _))
      ir_bupd; ir_pure; ir_ret
      dsimp only [DecIRPost, VDec.Lift.abiCallPost, prostDecodeVarintSpec, spqrDecodeVarintIR, allocasUninit]
      rw [hdec_err]; exact Entails.trans (by sep_perm) err_post_finish

private theorem fast_next_lt {bs : List (BitVec 8)} {k : Nat} (hk9 : k < 9) (hk : k < bs.length)
    (ht : bs[k].getLsbD 7 = true)
    (hfast : 10 < bs.length ∨ ∀ h : bs.length - 1 < bs.length, bs[bs.length - 1].getLsbD 7 = false) :
    k + 1 < bs.length := by
  rcases hfast with h10 | hlast
  · omega
  · by_contra hge; have heq : k = bs.length - 1 := by omega
    have hf := hlast (by omega); subst heq; rw [ht] at hf; cases hf

set_option hygiene false in
local macro "fast32_cc_dead" cst:term "," valNat:term : tactic =>
  `(tactic| (
    ir_blk; ir_branch_bv hcc
    · exfalso; try ir_bv at hcc
      have h_cst_val : ($cst : BitVec 32).toNat = $valNat := by decide
      have := of_decide_eq_true hcc; omega))

private theorem dec_fast_blk16 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {pa sa sn acc4 : Nat} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp} (hbs_lt : bs.length < 2 ^ 64)
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (h4 : 4 < bs.length) (hb4 : bs[4].getLsbD 7 = true) (hacc4 : acc4 < 2 ^ 28)
    (hdec4 : decodeVarint bs = decodeVarintAux 5 5 (BitVec.ofNat 64 (acc4 + bytePayload bs[4] * 2 ^ 28)) (bs.drop 5))
    (hfast : 10 < bs.length ∨ ∀ h : bs.length - 1 < bs.length, bs[bs.length - 1].getLsbD 7 = false) :
    IRReaches spqrDecodeVarintIR (decodeVarintCallees pl heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn) ab
      (DecIRPost heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn ab)
      16 [.i64 dataPtr, .i64 ((bs[4].zeroExtend 32).zeroExtend 64), .i64 (BitVec.ofNat 64 acc4),
          .i64 (BitVec.ofNat 64 bs.length), .i64 slicePtr]
      (DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab) (tailPost := tailPost) := by
  have hbs_le : bs.length ≤ 2 ^ 64 := Nat.le_of_lt hbs_lt; have hp4 := bytePayload_lt bs[4]
  have h5 : 5 < bs.length := fast_next_lt (by omega) h4 hb4 hfast
  unfold DecState; ir_blk; ir_load8 h5, rfl; ir_bv; rw [sext32_and_ff]
  set w5 : BitVec 32 := bs[4].zeroExtend 32 + (bs[5].zeroExtend 32 <<< 7) - 0x80#32
  have hw5 : w5.toNat = bytePayload bs[4] + bs[5].toNat * 128 := by
    rw [show w5 = (bs[5].zeroExtend 32 <<< 7) + bs[4].zeroExtend 32 - 0x80#32 by rw [BitVec.add_comm]]; exact fast32_s1 bs[4] bs[5] hb4
  ir_branch hbr5
  · have hb5 : bs[5].getLsbD 7 = true := by rwa [sext32_ze64_bit31] at hbr5
    have hp5 := bytePayload_lt bs[5]; set m2 := bytePayload bs[4] + bytePayload bs[5] * 128
    have hdec5 : decodeVarint bs = decodeVarintAux 4 6 (BitVec.ofNat 64 (acc4 + m2 * 2 ^ 28)) (bs.drop 6) := by
      rw [hdec4, decAux_step_true (k := 5) (by omega) h5 (by omega) hb5, show acc4 + bytePayload bs[4] * 2 ^ 28 + bytePayload bs[5] * 2 ^ (5 * 7) = acc4 + m2 * 2 ^ 28 by dsimp [m2]; omega]
    have hw5' : w5.toNat = m2 + 2 ^ 14 := by have := (byte_bit7_true hb5).1; omega
    fast32_cc_dead 0x4000#32, 16384
    have h6 : 6 < bs.length := fast_next_lt (by omega) h5 hb5 hfast
    ir_blk; ir_load8 h6, rfl; ir_bv; rw [sext32_and_ff]
    set w6 : BitVec 32 := w5 + (bs[6].zeroExtend 32 <<< 14) - 0x4000#32
    have hw6 : w6.toNat = m2 + bs[6].toNat * 2 ^ 14 := fast32_step bs[6] (Or.inl rfl) (by omega) hw5'
    ir_branch hbr6
    · have hb6 : bs[6].getLsbD 7 = true := by rwa [sext32_ze64_bit31] at hbr6
      have hp6 := bytePayload_lt bs[6]; set m3 := m2 + bytePayload bs[6] * 2 ^ 14
      have hdec6 : decodeVarint bs = decodeVarintAux 3 7 (BitVec.ofNat 64 (acc4 + m3 * 2 ^ 28)) (bs.drop 7) := by
        rw [hdec5, decAux_step_true (k := 6) (by omega) h6 (by omega) hb6, show acc4 + m2 * 2 ^ 28 + bytePayload bs[6] * 2 ^ (6 * 7) = acc4 + m3 * 2 ^ 28 by dsimp [m3]; omega]
      have hw6' : w6.toNat = m3 + 2 ^ 21 := by have := (byte_bit7_true hb6).1; omega
      fast32_cc_dead 0x200000#32, 2097152
      have h7 : 7 < bs.length := fast_next_lt (by omega) h6 hb6 hfast
      ir_blk; ir_load8 h7, rfl; ir_bv; rw [sext32_and_ff]
      set w7 : BitVec 32 := w6 + (bs[7].zeroExtend 32 <<< 21) - 0x200000#32
      have hw7 : w7.toNat = m3 + bs[7].toNat * 2 ^ 21 := fast32_step bs[7] (Or.inr rfl) (by omega) hw6'
      ir_branch hbr7
      · have hb7 : bs[7].getLsbD 7 = true := by rwa [sext32_ze64_bit31] at hbr7
        have hp7 := bytePayload_lt bs[7]; set m4 := m3 + bytePayload bs[7] * 2 ^ 21; set acc8 := acc4 + m4 * 2 ^ 28
        have hdec7 : decodeVarint bs = decodeVarintAux 2 8 (BitVec.ofNat 64 acc8) (bs.drop 8) := by
          rw [hdec6, decAux_step_true (k := 7) (by omega) h7 (by omega) hb7, show acc4 + m3 * 2 ^ 28 + bytePayload bs[7] * 2 ^ (7 * 7) = acc8 by dsimp [acc8, m4]; omega]
        have ⟨hne28_7, hmid_nat⟩ := fast32_s4 (w := w7) (acc := m4) (by omega) (by have := (byte_bit7_true hb7).1; omega)
        ir_blk; ir_branch hze7
        · exfalso; ir_bv at hze7; exact hne28_7 (beq_iff_eq.mp hze7)
        have h8 : 8 < bs.length := fast_next_lt (by omega) h7 hb7 hfast
        ir_blk; ir_load8 h8, rfl; ir_bv
        have hlo56_eq : BitVec.ofNat 64 acc4 + ((w7 + 0xf0000000#32).zeroExtend 64 <<< 28) = BitVec.ofNat 64 acc8 := by
          rw [ze64_of_toNat32 hmid_nat]; exact bv64_add_shl (by omega)
        ir_branch hbr8
        · have hb8 : bs[8].getLsbD 7 = true := by rwa [sext64_bit63] at hbr8
          have hp8 := bytePayload_lt bs[8]; set acc9 := acc8 + bytePayload bs[8] * 2 ^ 56
          have hdec8 : decodeVarint bs = decodeVarintAux 1 9 (BitVec.ofNat 64 acc9) (bs.drop 9) := by
            rw [hdec7]; exact decAux_step_true (k := 8) (by omega) h8 (by omega) hb8
          have h9 : 9 < bs.length := fast_next_lt (by omega) h8 hb8 hfast
          ir_blk; ir_load8 h9, rfl; ir_branch_bv hhi9
          · have hge2 : 2 ≤ bs[9].toNat := by
              have h := of_decide_eq_true hhi9; rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at h; omega
            have herr9 : decodeVarintAux 1 9 (BitVec.ofNat 64 acc9) (bs.drop 9) = .error .invalidVarint := by
              rw [List.drop_eq_getElem_cons h9]; simp [decodeVarintAux, BitVec.le_def.mpr (by change 2 ≤ bs[9].toNat; exact hge2 : bs[9] ≥ 0x02#8)]
            exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_err_blk31 hbudget (hdec8.trans herr9))
          · have hle1 : bs[9].toNat ≤ 1 := by
              have h := of_decide_eq_false hhi9; rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at h; omega
            have ⟨hdec9, hor9⟩ := decAux_9_ok h9 (acc := acc9) (by omega) hle1
            ir_blk; rw [sext64_trunc32_and_7f, hlo56_eq, bv64_add_shl (by omega), zext32_zext64_eq, hor9]
            ir_branch_bv hcc9
            · exfalso; have h := of_decide_eq_true hcc9
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega
            ir_blk; ir_bv; exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_ok_blk30 (m := 10) hbs_lt hbnd (by omega) (hdec8.trans hdec9))
        · have hb8 : bs[8].getLsbD 7 = false := by rwa [sext64_bit63] at hbr8
          have hp8 := bytePayload_lt bs[8]
          have hdec8 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc8 + bytePayload bs[8] * 2 ^ 56), bs.drop 9) := by
            rw [hdec7]; exact decAux_step_false (k := 8) (by omega) h8 (by omega) hb8
          ir_blk; ir_bv; rw [hlo56_eq, sext64_of_bit7_false _ hb8, bv64_add_shl (by omega)]
          exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_ok_blk30 (m := 9) hbs_lt hbnd (by omega) hdec8)
      · have hb7 : bs[7].getLsbD 7 = false := by rwa [sext32_ze64_bit31] at hbr7
        have hp7 := bytePayload_lt bs[7]
        have hdec7 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc4 + (m3 + bytePayload bs[7] * 2 ^ 21) * 2 ^ 28), bs.drop 8) := by
          rw [hdec6, decAux_step_false (k := 7) (by omega) h7 (by omega) hb7, show acc4 + m3 * 2 ^ 28 + bytePayload bs[7] * 2 ^ (7 * 7) = acc4 + (m3 + bytePayload bs[7] * 2 ^ 21) * 2 ^ 28 by omega]
        ir_blk; ir_bv; rw [ze64_of_toNat32 (by rw [hw7, (byte_bit7_false hb7).1]), bv64_add_shl (by omega)]
        exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_ok_blk30 (m := 8) hbs_lt hbnd (by omega) hdec7)
    · have hb6 : bs[6].getLsbD 7 = false := by rwa [sext32_ze64_bit31] at hbr6
      have hp6 := bytePayload_lt bs[6]
      have hdec6 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc4 + (m2 + bytePayload bs[6] * 2 ^ 14) * 2 ^ 28), bs.drop 7) := by
        rw [hdec5, decAux_step_false (k := 6) (by omega) h6 (by omega) hb6, show acc4 + m2 * 2 ^ 28 + bytePayload bs[6] * 2 ^ (6 * 7) = acc4 + (m2 + bytePayload bs[6] * 2 ^ 14) * 2 ^ 28 by omega]
      ir_blk; ir_bv; rw [ze64_of_toNat32 (by rw [hw6, (byte_bit7_false hb6).1]), bv64_add_shl (by omega)]
      exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_ok_blk30 (m := 7) hbs_lt hbnd (by omega) hdec6)
  · have hb5 : bs[5].getLsbD 7 = false := by rwa [sext32_ze64_bit31] at hbr5
    have hp5 := bytePayload_lt bs[5]
    have hdec5 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc4 + (bytePayload bs[4] + bytePayload bs[5] * 128) * 2 ^ 28), bs.drop 6) := by
      rw [hdec4, decAux_step_false (k := 5) (by omega) h5 (by omega) hb5, show acc4 + bytePayload bs[4] * 2 ^ 28 + bytePayload bs[5] * 2 ^ (5 * 7) = acc4 + (bytePayload bs[4] + bytePayload bs[5] * 128) * 2 ^ 28 by omega]
    ir_blk; ir_bv; rw [ze64_of_toNat32 (by rw [hw5, (byte_bit7_false hb5).1]), bv64_add_shl (by omega)]
    exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_ok_blk30 (m := 6) hbs_lt hbnd (by omega) hdec5)

private theorem dec_fast_blk5 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {pa sa sn : Nat} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp} (hbs_lt : bs.length < 2 ^ 64)
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (h0 : 0 < bs.length) (hb0 : bs[0].getLsbD 7 = true)
    (hfast : 10 < bs.length ∨ ∀ h : bs.length - 1 < bs.length, bs[bs.length - 1].getLsbD 7 = false) :
    IRReaches spqrDecodeVarintIR (decodeVarintCallees pl heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn) ab
      (DecIRPost heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn ab)
      5 [.i64 dataPtr, .i64 (bs[0].signExtend 64), .i64 (BitVec.ofNat 64 bs.length), .i64 slicePtr]
      (DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab) (tailPost := tailPost) := by
  have hbs_le : bs.length ≤ 2 ^ 64 := Nat.le_of_lt hbs_lt; have hp0 := bytePayload_lt bs[0]
  have hdec0 : decodeVarint bs = decodeVarintAux 9 1 (BitVec.ofNat 64 (bytePayload bs[0])) (bs.drop 1) := by
    simpa [decodeVarint] using decAux_step_true (k := 0) (acc := 0) (bs := bs) (by omega) h0 (by omega) hb0
  have h1 : 1 < bs.length := fast_next_lt (by omega) h0 hb0 hfast
  unfold DecState; ir_blk; ir_load8 h1, rfl; rw [sext32_and_ff, sext64_trunc32_zext8]
  set w1 : BitVec 32 := (bs[1].zeroExtend 32 <<< 7) + bs[0].zeroExtend 32 - 0x80#32
  have hw1 : w1.toNat = bytePayload bs[0] + bs[1].toNat * 128 := fast32_s1 bs[0] bs[1] hb0
  ir_branch hbr1
  · have hb1 : bs[1].getLsbD 7 = true := by rwa [sext32_ze64_bit31] at hbr1
    have hp1 := bytePayload_lt bs[1]; set acc2 := bytePayload bs[0] + bytePayload bs[1] * 128
    have hdec1 : decodeVarint bs = decodeVarintAux 8 2 (BitVec.ofNat 64 acc2) (bs.drop 2) := by
      rw [hdec0]; exact decAux_step_true (k := 1) (by omega) h1 (by omega) hb1
    have hw1' : w1.toNat = acc2 + 2 ^ 14 := by have := (byte_bit7_true hb1).1; omega
    fast32_cc_dead 0x4000#32, 16384
    have h2 : 2 < bs.length := fast_next_lt (by omega) h1 hb1 hfast
    ir_blk; ir_load8 h2, rfl; ir_bv; rw [sext32_and_ff]
    set w2 : BitVec 32 := w1 + (bs[2].zeroExtend 32 <<< 14) - 0x4000#32
    have hw2 : w2.toNat = acc2 + bs[2].toNat * 2 ^ 14 := fast32_step bs[2] (Or.inl rfl) (by omega) hw1'
    ir_branch hbr2
    · have hb2 : bs[2].getLsbD 7 = true := by rwa [sext32_ze64_bit31] at hbr2
      have hp2 := bytePayload_lt bs[2]; set acc3 := acc2 + bytePayload bs[2] * 2 ^ 14
      have hdec2 : decodeVarint bs = decodeVarintAux 7 3 (BitVec.ofNat 64 acc3) (bs.drop 3) := by
        rw [hdec1]; exact decAux_step_true (k := 2) (by omega) h2 (by omega) hb2
      have hw2' : w2.toNat = acc3 + 2 ^ 21 := by have := (byte_bit7_true hb2).1; omega
      fast32_cc_dead 0x200000#32, 2097152
      have h3 : 3 < bs.length := fast_next_lt (by omega) h2 hb2 hfast
      ir_blk; ir_load8 h3, rfl; ir_bv; rw [sext32_and_ff]
      set w3 : BitVec 32 := w2 + (bs[3].zeroExtend 32 <<< 21) - 0x200000#32
      have hw3 : w3.toNat = acc3 + bs[3].toNat * 2 ^ 21 := fast32_step bs[3] (Or.inr rfl) (by omega) hw2'
      ir_branch hbr3
      · have hb3 : bs[3].getLsbD 7 = true := by rwa [sext32_ze64_bit31] at hbr3
        have hp3 := bytePayload_lt bs[3]; set acc4 := acc3 + bytePayload bs[3] * 2 ^ 21
        have hdec3 : decodeVarint bs = decodeVarintAux 6 4 (BitVec.ofNat 64 acc4) (bs.drop 4) := by
          rw [hdec2]; exact decAux_step_true (k := 3) (by omega) h3 (by omega) hb3
        have ⟨hne28, hlo28_nat⟩ := fast32_s4 (w := w3) (acc := acc4) (by omega) (by have := (byte_bit7_true hb3).1; omega)
        ir_blk; ir_branch hze3
        · exfalso; ir_bv at hze3; exact hne28 (beq_iff_eq.mp hze3)
        have h4 : 4 < bs.length := fast_next_lt (by omega) h3 hb3 hfast
        ir_blk; ir_load8 h4, rfl; ir_bv; rw [sext32_and_ff]
        have hlo28_eq : (w3 + 0xf0000000#32).zeroExtend 64 = BitVec.ofNat 64 acc4 := ze64_of_toNat32 hlo28_nat
        ir_branch hbr4
        · have hb4 : bs[4].getLsbD 7 = true := by rwa [sext32_ze64_bit31] at hbr4
          have hdec4 : decodeVarint bs = decodeVarintAux 5 5 (BitVec.ofNat 64 (acc4 + bytePayload bs[4] * 2 ^ 28)) (bs.drop 5) := by
            rw [hdec3]; exact decAux_step_true (k := 4) (by omega) h4 (by omega) hb4
          rw [hlo28_eq]
          exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_fast_blk16 hbs_lt hbnd hbudget h4 hb4 (by omega) hdec4 hfast)
        · have hb4 : bs[4].getLsbD 7 = false := by rwa [sext32_ze64_bit31] at hbr4
          have hp4 := bytePayload_lt bs[4]
          have hdec4 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc4 + bytePayload bs[4] * 2 ^ 28), bs.drop 5) := by
            rw [hdec3]; exact decAux_step_false (k := 4) (by omega) h4 (by omega) hb4
          have hb4_eq : (bs[4].zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 (bytePayload bs[4]) := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega), (byte_bit7_false hb4).1, BitVec.toNat_ofNat]; omega
          ir_blk; ir_bv; rw [hlo28_eq, hb4_eq, bv64_add_shl (by omega)]
          exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_ok_blk30 (m := 5) hbs_lt hbnd (by omega) hdec4)
      · have hb3 : bs[3].getLsbD 7 = false := by rwa [sext32_ze64_bit31] at hbr3
        have hdec3 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc3 + bytePayload bs[3] * 2 ^ 21), bs.drop 4) := by
          rw [hdec2]; exact decAux_step_false (k := 3) (by omega) h3 (by omega) hb3
        ir_blk; ir_bv; rw [ze64_of_toNat32 (by rw [hw3, (byte_bit7_false hb3).1])]
        exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_ok_blk30 (m := 4) hbs_lt hbnd (by omega) hdec3)
    · have hb2 : bs[2].getLsbD 7 = false := by rwa [sext32_ze64_bit31] at hbr2
      have hdec2 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc2 + bytePayload bs[2] * 2 ^ 14), bs.drop 3) := by
        rw [hdec1]; exact decAux_step_false (k := 2) (by omega) h2 (by omega) hb2
      ir_blk; ir_bv; rw [ze64_of_toNat32 (by rw [hw2, (byte_bit7_false hb2).1])]
      exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_ok_blk30 (m := 3) hbs_lt hbnd (by omega) hdec2)
  · have hb1 : bs[1].getLsbD 7 = false := by rwa [sext32_ze64_bit31] at hbr1
    have hdec1 : decodeVarint bs = .ok (BitVec.ofNat 64 (bytePayload bs[0] + bytePayload bs[1] * 128), bs.drop 2) := by
      rw [hdec0]; exact decAux_step_false (k := 1) (by omega) h1 (by omega) hb1
    ir_blk; ir_bv; rw [ze64_of_toNat32 (by rw [hw1, (byte_bit7_false hb1).1])]
    exact IRReaches.conseq (by unfold DecState; sep_perm) (dec_ok_blk30 (m := 2) hbs_lt hbnd (by omega) hdec1)

private theorem decode_varint_ir_ok (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) (hbs_lt : bs.length < 2 ^ 64) :
    IRFnOk spqrDecodeVarintIR (decodeVarintCallees pl heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn)
      (abiCallSpec 1 2 (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
        pa sa (mallocPhysCost 72) (mallocSlotsCost 72) (160 + sn))) := by
  apply irFnOk_abi1; intro ab a0
  rw [show spqrDecodeVarintIR.allocas = [48] from rfl]
  dsimp only [prostDecodeVarintSpec, ProstBufCursorOwn, allocasUninit]
  refine IRReaches.conseq (by unfold DecState; rw [Carbon.sepConj_emp]; sep_perm : _ ⊢
    ⌜a0 = bufPtrPtr ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
    (⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab)) ?_
  refine IRReaches.pure_left fun ⟨rfl, hpa, hsa⟩ => IRReaches.pure_left fun hbnd => ?_
  have hbs_le : bs.length ≤ 2 ^ 64 := Nat.le_of_lt hbs_lt
  unfold DecState; ir_blk; ir_steps; ir_branch hlen0
  · have hnil : bs = [] := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hlen0); rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht
      exact List.eq_nil_of_length_eq_zero ht
    subst hnil
    exact (by
      refine IRReaches.conseq ?_ (dec_err_blk31 ⟨hpa, hsa⟩ (show decodeVarint [] = .error .bufferUnderflow from rfl))
      unfold DecState; sep_perm)
  · have hpos : 0 < bs.length := by by_contra h0; have hz : bs.length = 0 := (by omega); simp [hz] at hlen0
    ir_blk; ir_steps; ir_load8 hpos, (by simp); ir_branch hb0_br
    · have hb0 : bs[0].getLsbD 7 = true := by rwa [sext64_bit63] at hb0_br
      ir_blk; ir_branch_bv hgt10
      · have h10 : 10 < bs.length := by
          have h := of_decide_eq_true hgt10; rw [show (10#64 : BitVec 64).toNat = 10 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at h; exact h
        refine IRReaches.conseq ?_ (dec_fast_blk5 hbs_lt hbnd ⟨hpa, hsa⟩ hpos hb0 (Or.inl h10))
        unfold DecState; sep_perm
      · have hlast_idx : bs.length - 1 < bs.length := by omega
        ir_blk; ir_load8 hlast_idx, (bv64_add_neg1 dataPtr hpos hbs_lt); ir_branch hlast_br
        · refine IRReaches.conseq ?_ (dec_slow_blk32 hbs_lt hbnd)
          unfold DecState; sep_perm
        · have hlast_f : bs[bs.length - 1].getLsbD 7 = false := by rwa [sext32_ze64_bit31] at hlast_br
          refine IRReaches.conseq ?_ (dec_fast_blk5 hbs_lt hbnd ⟨hpa, hsa⟩ hpos hb0 (Or.inr fun _ => hlast_f))
          unfold DecState; sep_perm
    · have hb0 : bs[0].getLsbD 7 = false := by rwa [sext64_bit63] at hb0_br
      have hdec_ok : decodeVarint bs = .ok (BitVec.ofNat 64 (bytePayload bs[0]), bs.drop 1) := by
        simpa [decodeVarint] using decAux_step_false (k := 0) (acc := 0) (bs := bs) (by omega) hpos (by omega) hb0
      ir_blk; ir_steps; ir_ret
      dsimp only [DecIRPost, VDec.Lift.abiCallPost, prostDecodeVarintSpec, spqrDecodeVarintIR, allocasUninit]
      rw [hdec_ok, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_sub hpos hbs_lt,
        sext64_of_bit7_false _ hb0]
      exact Entails.trans (by sep_perm) (ok_post_finish (val := BitVec.ofNat 64 (bytePayload bs[0])) (m := 1) hbnd hpos)

/-! ## 4. Exported `AbiCallOk` Theorems -/

private theorem spqrDecodeVarint_frameSize : spqrDecodeVarintHints.layout.frameSize = 64 := rfl

/-- Single-atom `0-sorry` `AbiCallOk` contract for `prost::encoding::varint::decode_varint::<&[u8]>`
taking only `decodeVarintAtom`'s `CodeAtomLoaded`, its two call-site veneer checks (`0x1c8`, `0x1e0`),
and direct `AbiCallOk` callee contracts for `decode_varint_slow` and `DecodeError::from`. -/
theorem prost_decode_varint_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) (hbs_lt : bs.length < 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded decodeVarintAtom pl)
    (hven1c8 : pl.veneerAt decodeVarintAtom.id 0x1c8 = none)
    (hven1e0 : pl.veneerAt decodeVarintAtom.id 0x1e0 = none)
    (hslow : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail →
      AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx
        (decodeVarintSlowSpec bufPtrPtr slicePtr dataPtr .full dq bs (32 + allocStackNeed)
          (heap physAvail slotsAvail)
          (fun kb ep => ProstDecodeErrorInnerOwn block ep kb 0 [] ∗
            heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))))
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72) (160 + allocStackNeed)) := by
  by_cases hbudget : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail
  · exact liftFnAtom_abi_sound_withMaxCalleeStack
      decodeVarintAtom spqrDecodeVarintMachCFG spqrDecodeVarintHints spqrDecodeVarintIR
      (decodeVarintCallees pl heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail allocStackNeed)
      (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72) (160 + allocStackNeed))
      1 2 (96 + allocStackNeed) hcode spqrDecodeVarint_decompiled spqrDecodeVarint_all64
      rfl rfl rfl (by rw [spqrDecodeVarint_frameSize]; dsimp only [prostDecodeVarintSpec]; omega)
      ⟨fun _ => rfl, fun _ _ => rfl⟩
      (decodeVarintCallees_ok heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail allocStackNeed
        hven1c8 hven1e0 (hslow hbudget) herr_from)
      (decode_varint_ir_ok pl heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail allocStackNeed hbs_lt)
  · intro rb cap _ _; dsimp only [prostDecodeVarintSpec]
    exact Reaches.mono_pre
      (P' := ⌜rb.x0 = bufPtrPtr ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
        (ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp cap ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail))
      (by sep_perm) (Reaches.pure_left fun ⟨_, hpa, hsa⟩ => absurd ⟨hpa, hsa⟩ hbudget)

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::varint::decode_varint::<&[u8]>`. -/
theorem prost_decode_varint_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hbs_lt : bs.length < 2 ^ 64) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72) (160 + allocStackNeed)) := by
  have hcode : ctx ⊢ CodeAtomLoaded decodeVarintAtom pl :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))
  have hcode_slow : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl := Entails.trans hctx (sepConj_elim_left _ _)
  refine prost_decode_varint_of_code heap block bufPtrPtr slicePtr dataPtr dq bs
    physAvail slotsAvail allocStackNeed hbs_lt hcode
    (veneer_none_of_all hpl.ven_decode_varint) (veneer_none_of_all hpl.ven_decode_varint) (fun hbudget => ?_) herr_from
  refine decode_varint_slow_sym_ok bufPtrPtr slicePtr dataPtr .full dq bs (32 + allocStackNeed)
    (heap physAvail slotsAvail) (errOutPred heap block physAvail slotsAvail)
    hpl.sym_decode_varint_slow hcode_slow hpl.ven_varint_slow fun kindPtr kindBytes => ?_
  change AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx _
  refine AbiCallOk.conseq (spec := prostDecodeErrorFromSpec heap block kindPtr .full kindBytes physAvail slotsAvail allocStackNeed)
    (Nat.le_refl _) (fun rbCall => ?_) (fun _ _ => Entails.rfl) (herr_from kindPtr kindBytes physAvail slotsAvail)
  dsimp only [prostErrFromCallSpec, prostDecodeErrorFromSpec]
  have hp : (rbCall.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48) =
      (rbCall.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
        mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail) :=
    propext ⟨fun ⟨h0, h48, hl⟩ => ⟨h0, h48, hl, hbudget.1, hbudget.2⟩, fun ⟨h0, h48, hl, _, _⟩ => ⟨h0, h48, hl⟩⟩
  rw [hp]; exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.ProtoVarintDec
