/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DecodeVarintDecomp
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `prost::encoding::varint::decode_varint` Contract (`ProtoVarintDec`)

Proves `prost_decode_varint_of_code` and `prost_decode_varint_atom_ok` (`0-sorry`) for
`decodeVarintAtom` via ProofLib V5 (`ProofLib.Arm64.V5`, Tier 0 `MidProg` / `wpBlockTerm`)
against `GeneratedLean.VDec.SpqrV5DecodeVarintDecomp`, delegating the slow fallback to
`LibsignalBinary.Proofs.Spqr.Varint`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintDec
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails Reaches emp ptsTo ptsToU64
  ptsToUninit sepExists sepExists_intro sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_intro_left bupd_frame_r
  ptsTo_uninit_of_full ptsTo_append)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (DecodeErr decodeVarint decodeVarintAux)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open GeneratedLean.VDec.SpqrV5DecodeVarintDecomp (spqrDecodeVarint_ccTable
  spqrDecodeVarint_hints spqrDecodeVarint_l1)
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
open ProofLib.V4 (AllocaId Val V4Fn V4Block Op Term CallConv CallConvId SymId wpOps wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64Loc Arm64AtomHints Arm64AtomBlockHint Arm64AtomCalleeDesc
  Arm64EnvCtx AtomLiveVeneersLoaded isLiveAtomOffset checkArm64Atom fnUsesTlsBase
  atomLiveVeneersLoaded_of_relocs arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  arm64V4Arch)
open ProofLib.Core.V5 (MidBlockCtx midAllocaRes)
open ProofLib.Arm64.V5 (Arm64ExtCallee aapcs64GprVals matchGprList abiCallOk_of_midFn_ext)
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

private theorem sext64_bit63_ne : ∀ b : BitVec 8,
    ((b.signExtend 64 &&& 9223372036854775808#64) != 0#64) = b.getLsbD 7 := by decide +kernel
private theorem sext32_ze64_bit31_ne : ∀ b : BitVec 8,
    (((b.signExtend 32).zeroExtend 64 &&& 2147483648#64) != 0#64) = b.getLsbD 7 := by decide +kernel
private theorem sext32_and_ff : ∀ b : BitVec 8, (b.signExtend 32 &&& 0xff#32) = b.zeroExtend 32 := by
  decide +kernel
private theorem sext64_trunc8_zext32 : ∀ b : BitVec 8,
    ((b.signExtend 64).truncate 8).zeroExtend 32 = b.zeroExtend 32 := by decide +kernel
private theorem sext64_trunc32_and_7f : ∀ b : BitVec 8,
    (((b.signExtend 64).truncate 32) &&& 0x7f#32).zeroExtend 64 = BitVec.ofNat 64 (bytePayload b) := by
  decide +kernel
private theorem sext64_of_bit7_false : ∀ b : BitVec 8,
    b.getLsbD 7 = false → b.signExtend 64 = BitVec.ofNat 64 (bytePayload b) := by decide +kernel

private theorem not_ule32_false {w : BitVec 32} {c : BitVec 32} (h : c.toNat ≤ w.toNat) :
    (!BitVec.ule c w) = false := by
  simp only [BitVec.ule, Bool.not_eq_false']; exact decide_eq_true h

private theorem bv64_gt_true {x c : BitVec 64} (hgt : c.toNat < x.toNat) :
    (BitVec.ule c x && !(x - c == 0#64)) = true := by
  simp only [BitVec.ule, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨decide_eq_true (by omega), beq_false_of_ne fun heq => ?_⟩
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] at ht
  change x.toNat - c.toNat = 0 at ht; omega

private theorem bv64_gt_false {x c : BitVec 64} (hle : x.toNat ≤ c.toNat) :
    (BitVec.ule c x && !(x - c == 0#64)) = false := by
  simp only [BitVec.ule, Bool.and_eq_false_iff, Bool.not_eq_false']
  by_cases hlt : x.toNat < c.toNat
  · exact Or.inl (decide_eq_false (by omega))
  · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]; change x.toNat - c.toNat = 0; omega)))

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

private theorem fast_next_lt {bs : List (BitVec 8)} {k : Nat} (hk9 : k < 9) (hk : k < bs.length)
    (ht : bs[k].getLsbD 7 = true)
    (hfast : 10 < bs.length ∨ ∀ h : bs.length - 1 < bs.length, bs[bs.length - 1].getLsbD 7 = false) :
    k + 1 < bs.length := by
  rcases hfast with h10 | hlast
  · omega
  · by_contra hge; have heq : k = bs.length - 1 := by omega
    have hf := hlast (by omega); subst heq; rw [ht] at hf; cases hf

/-! ## 2. Live-Block V5 Certificate (`blocks 33..39` Dead) & Callee Adapters -/

private def spqrDecodeVarint_hintsDead : Arm64AtomHints :=
  { spqrDecodeVarint_hints with
    callees := spqrDecodeVarint_hints.callees.take 2
    syms := []
    blocks := spqrDecodeVarint_hints.blocks.map fun b =>
      if b.off ≥ 0x1f0 then { b with dead := true } else b }

private def spqrDecodeVarint_l1Dead : V4Fn :=
  { spqrDecodeVarint_l1 with
    blocks := spqrDecodeVarint_l1.blocks.take 33 ++
      (spqrDecodeVarint_l1.blocks.drop 33).map fun b => { b with ops := [], term := .unreachable } }

private theorem spqrDecodeVarint_dead_atom_ok :
    checkArm64Atom decodeVarintAtom spqrDecodeVarint_ccTable
      spqrDecodeVarint_hintsDead spqrDecodeVarint_l1Dead = true := by
  decide +kernel

private theorem spqrDecodeVarint_dead_noTls :
    fnUsesTlsBase spqrDecodeVarint_l1Dead = false := by
  decide +kernel

private theorem decodeVarintAtom_live_reloc_offs :
    decodeVarintAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if spqrDecodeVarint_hintsDead.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          r.offset == 0x1c8 || r.offset == 0x1e0
        else true
      else true) = true := by
  decide +kernel

private theorem decodeVarintAtom_liveVeneers {pl : LinkPlacement} {ctx : SepProp}
    (hven1c8 : pl.veneerAt decodeVarintAtom.id 0x1c8 = none)
    (hven1e0 : pl.veneerAt decodeVarintAtom.id 0x1e0 = none) :
    ctx ⊢ AtomLiveVeneersLoaded decodeVarintAtom spqrDecodeVarint_hintsDead pl := by
  refine Entails.trans (Entails.trans (Entails.of_eq (AtomSep.sepConj_emp ctx).symm)
    (sepConj_elim_right ctx emp)) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
  have hall := List.all_eq_true.mp decodeVarintAtom_live_reloc_offs r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  obtain ⟨b, hb, hdead, hlo, hhi⟩ := hlive
  have hany : spqrDecodeVarint_hintsDead.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hdead, hlo, hhi]⟩
  simp only [hk, hany, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall with h | h <;> rw [h] <;> assumption

private abbrev errOutPred (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : List (BitVec 8) → BitVec 64 → SepProp :=
  fun kb ep => ProstDecodeErrorInnerOwn block ep kb 0 [] ∗ heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)

private def prostErrFromAnyPtrSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa sn : Nat) : AbiSpec where
  stackNeed := 32 + sn
  pre := fun rb =>
    ⌜rb.x0.toNat + 48 ≤ 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
    ptsToU64 rb.x0 .full invalidVarintKindWord ∗ ptsToUninit (rb.x0 + 8#64) 40 ∗ heap pa sa
  post := fun rb rb' =>
    |==> (ptsToUninit rb.x0 48 ∗ ProstDecodeErrOwn block rb'.x0 0 ∗
      heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))

private theorem prostErrFromAnyPtr_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa sn : Nat) (herr_from : ErrFromHyp onExit pl ctx heap block sn) :
    AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
      (prostErrFromAnyPtrSpec heap block pa sa sn) := by
  intro rb cap hsp hcap; dsimp only [prostErrFromAnyPtrSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb.x0.toNat + 48 ≤ 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
      (ptsToUninit (rb.x0 + 8#64) 40 ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
        ptsToU64 rb.x0 .full invalidVarintKindWord ∗ heap pa sa)))
    (by sep_perm) (Reaches.pure_left fun ⟨h48, hpa, hsa⟩ =>
      Reaches.materialize_uninit (rb.x0 + 8#64) 40 fun padBs hpad_len => ?_)
  have hmerge48 : (ptsTo rb.x0 .full (leBytes64 invalidVarintKindWord) ∗ ptsTo (rb.x0 + 8#64) .full padBs) =
      ptsTo rb.x0 .full (leBytes64 invalidVarintKindWord ++ padBs) := by
    have hl8 : (leBytes64 invalidVarintKindWord).length = 8 := by simp [leBytes64]
    rw [ptsTo_append (by rw [hl8, hpad_len]; omega), hl8]
  have hlen48 : (leBytes64 invalidVarintKindWord ++ padBs).length = 48 := by rw [List.length_append, hpad_len]; rfl
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    (Reaches.mono_pre ?_ (herr_from rb.x0 (leBytes64 invalidVarintKindWord ++ padBs) pa sa rb cap hsp hcap))
  · dsimp only [prostDecodeErrorFromSpec]
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full rb.x0 _) (sepConj_mono_left _
      (prostDecodeErrOwn_of_inner_zero block rb'.x0 _ (prostKindNonOwning_of_word padBs (k := 1) (by omega) rfl)))) ?_
    rw [hlen48]; exact bupd_frame_r _ _
  · dsimp only [prostDecodeErrorFromSpec]
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
      ((ptsTo rb.x0 .full (leBytes64 invalidVarintKindWord) ∗ ptsTo (rb.x0 + 8#64) .full padBs) ∗ heap pa sa)) ?_
    rw [hmerge48]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨rfl, h48, hlen48, hpa, hsa⟩ Entails.rfl)))

/-! ## 3. Shared V5 Postcondition & Epilogue Lemmas -/

private abbrev DecState (heap : Nat → Nat → SepProp) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗
  heap pa sa ∗ midAllocaRes arm64V4Arch.logic spqrDecodeVarint_l1Dead.allocas ab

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
    {pa sa : Nat} :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block errPtr 0 ∗ heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) ⊢
    sepExists fun physAfter => sepExists fun slotsAfter =>
      ⌜(1#64 : BitVec 64) = 1#64 ∧ pa - mallocPhysCost 72 ≤ physAfter ∧ sa - mallocSlotsCost 72 ≤ slotsAfter⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block errPtr 0 ∗ heap physAfter slotsAfter := by
  refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
  refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
  exact pure_sepConj_intro_left ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩ (by sep_perm)

private def mkCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat)
    (hslow : AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx
      (decodeVarintSlowSpec bufPtrPtr slicePtr dataPtr .full dq bs (32 + sn)
        (heap pa sa) (errOutPred heap block pa sa)))
    (herr_from : ErrFromHyp onExit pl ctx heap block sn) :
    List (Arm64ExtCallee onExit ctx spqrDecodeVarint_ccTable .sysv) :=
  [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr extProstDecodeErrorFromSym)
      (fun xs => match xs with
        | [kindPtr] =>
            ⌜kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
            ptsToU64 kindPtr .full invalidVarintKindWord ∗ ptsToUninit (kindPtr + 8#64) 40 ∗ heap pa sa
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [kindPtr], [errPtr] =>
            |==> (ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block errPtr 0 ∗
              heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))
        | _, _ => ⌜False⌝)
      (fun rb => by dsimp only [aapcs64GprVals, prostErrFromAnyPtrSpec]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [aapcs64GprVals, prostErrFromAnyPtrSpec]; exact Entails.rfl)
      (prostErrFromAnyPtr_ok heap block pa sa sn herr_from),
    Arm64ExtCallee.ofAbiCallOk 1 2 2 2 (pl.symAddr spqrDecodeVarintSlowSym)
      (fun xs => match xs with
        | [x0, _] =>
            ⌜x0 = bufPtrPtr ∧ bs.length < 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsTo dataPtr dq bs ∗ heap pa sa
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0, r1] =>
            match varintSlow bs with
            | some (val, k) =>
                ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
                ptsToU64 bufPtrPtr .full slicePtr ∗
                ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 k) ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (bs.length - k)) ∗
                ptsTo dataPtr dq bs ∗ heap pa sa
            | none =>
                ptsToU64 bufPtrPtr .full slicePtr ∗
                ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (min 10 bs.length)) ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (bs.length - min 10 bs.length)) ∗
                ptsTo dataPtr dq bs ∗
                sepExists fun padBs : List (BitVec 8) =>
                  ⌜r0 = 1#64 ∧ padBs.length = 40⌝ ∗
                  errOutPred heap block pa sa (leBytes64 invalidVarintKindWord ++ padBs) r1
        | _ => ⌜False⌝)
      (fun rb => by
        change (⌜rb.x0 = bufPtrPtr ∧ bs.length < 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo dataPtr dq bs ∗ heap pa sa) ⊢ _
        dsimp only [decodeVarintSlowSpec, SliceRefOwn]; sep_perm)
      (fun rb rb' => by
        dsimp only [decodeVarintSlowSpec, DecodeVarintSlowPost, SliceRefOwn]
        change (match varintSlow bs with | some (val, k) => _ | none => _) ⊢
          (match varintSlow bs with | some (val, k) => _ | none => _)
        cases varintSlow bs <;> (dsimp only; sep_perm))
      hslow ]

private abbrev decPostFn (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa : Nat) : List (BitVec 64) → SepProp :=
  fun rs => match rs with
    | [r0, r1] =>
        match decodeVarint bs with
        | .ok (val, rest) =>
            ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
            ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ =>
            sepExists fun physAfter => sepExists fun slotsAfter =>
              ⌜r0 = 1#64 ∧ pa - mallocPhysCost 72 ≤ physAfter ∧
                sa - mallocSlotsCost 72 ≤ slotsAfter⌝ ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r1 0 ∗
              heap physAfter slotsAfter
    | _ => ⌜False⌝

private abbrev decCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat)
    (hslow : AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx
      (decodeVarintSlowSpec bufPtrPtr slicePtr dataPtr .full dq bs (32 + sn)
        (heap pa sa) (errOutPred heap block pa sa)))
    (herr_from : ErrFromHyp onExit pl ctx heap block sn)
    (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := Arm64ExtCallee.progOf 2 0 spqrDecodeVarint_l1Dead
    (ProofLib.Arm64.V4.FrameChunksAbLayout spqrDecodeVarint_hintsDead.frameSize
      spqrDecodeVarint_hintsDead.chunks)
  ext := Arm64ExtCallee.envCtxOf 2 (pl.atomAddr decodeVarintAtom.id)
    (mkCallees heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn hslow herr_from)
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := spqrDecodeVarint_l1Dead
  ab := ab
  post := fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic spqrDecodeVarint_l1Dead.allocas ab ∗
      matchGprList 2 rets (decPostFn heap block bufPtrPtr slicePtr dataPtr dq bs pa sa))

private theorem ptsToU64_pair_forget (slicePtr a b : BitVec 64) :
    (ptsToU64 slicePtr .full a ∗ ptsToU64 (slicePtr + 8#64) .full b) ⊢
      |==> ptsToUninit slicePtr 16 := by
  rw [← ptsToU64_pair_eq]
  have hl : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  rw [← hl]; exact ptsTo_uninit_of_full slicePtr _

section BlockProofs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  {bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
  {pa sa sn : Nat}
  {hslow : AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx
    (decodeVarintSlowSpec bufPtrPtr slicePtr dataPtr .full dq bs (32 + sn)
      (heap pa sa) (errOutPred heap block pa sa))}
  {herr_from : ErrFromHyp onExit pl ctx heap block sn}
  {ab : AllocaId → BitVec 64}

private theorem dec_ok_blk30 {val : BitVec 64} {m : Nat} (hbs_lt : bs.length < 2 ^ 64)
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hm_le : m ≤ bs.length) (hdec : decodeVarint bs = .ok (val, bs.drop m)) :
    DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab ⊢
      (decCtx heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn hslow herr_from ab).wpBlk 30
        [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 val,
         .int .w64 dataPtr, .int .w64 (BitVec.ofNat 64 m)] := by
  unfold DecState; prog_steps_block
  dsimp only [decCtx, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; prog_reclaim
  dsimp only [matchGprList, decPostFn]; rw [hdec, bv64_ofNat_sub hm_le hbs_lt]; dsimp only
  refine Entails.trans ?_ (ok_post_finish (val := val) hbnd hm_le)
  dsimp only [ptsToU64]; sep_perm

private theorem dec_err_blk31 {err : DecodeErr}
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa) (hdec : decodeVarint bs = .error err) :
    DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab ⊢
      (decCtx heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn hslow herr_from ab).wpBlk 31 [] := by
  unfold DecState; prog_alloca_split (ab 0) into [8, 40]; prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
    (ptsTo (ab 0) .full (leBytes64 9223372036854775809#64) ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ heap pa sa))
    (AtomSep.pure_sepConj_elim_left fun hAb48 => ?_)
  have hkindEq : ptsTo (ab 0) .full (leBytes64 9223372036854775809#64) =
      ptsToU64 (ab 0) .full invalidVarintKindWord := rfl
  rw [hkindEq]; prog_ext_call! => errPtr; prog_steps_block
  refine AtomSep.goal_bupd_trans _ _ _ (bupd_frame_r _ _) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ∗
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block errPtr 0 ∗ heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗
      ptsToUninit (ab 0) 48)) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsToU64_pair_forget slicePtr dataPtr (BitVec.ofNat 64 bs.length))) ?_
  refine Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  dsimp only [matchGprList, decPostFn, midAllocaRes, ProofLib.Core.V5.midAllocaResAux,
    spqrDecodeVarint_l1Dead, spqrDecodeVarint_l1, arm64V4Arch, ProofLib.V4.V4Arch.logic]
  rw [hdec]; dsimp only
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0) 48 ∗ emp) ∗
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block errPtr 0 ∗ heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))) ?_
  exact sepConj_mono (pure_sepConj_intro_left hAb48 Entails.rfl) err_post_finish

private theorem dec_slow_blk32 {x1v : BitVec 64} (hbs_lt : bs.length < 2 ^ 64)
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab ⊢
      (decCtx heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn hslow herr_from ab).wpBlk 32
        [.int .w64 bufPtrPtr, .int .w64 x1v] := by
  unfold DecState; prog_steps_block
  prog_ext_call! => (r0, r1)
  · exact ⟨rfl, hbs_lt, hbnd.2.2⟩
  prog_steps_block; dsimp only [decCtx, matchGprList, decPostFn, errOutPred]
  cases hvs : varintSlow bs with
  | some p =>
    obtain ⟨val, k⟩ := p
    obtain ⟨_, hkle, hdec_ok⟩ := (protoDecodeVarint_ok_iff_varintSlow bs val k).mp hvs
    rw [hdec_ok]; dsimp only
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
      ((ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 k) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (bs.length - k)) ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ∗
        midAllocaRes arm64V4Arch.logic spqrDecodeVarint_l1Dead.allocas ab))
      (AtomSep.pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_)
    subst hr0 hr1; refine Entails.trans ?_ (AtomSep.bupd_intro _)
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (ok_post_finish (val := r1) hbnd hkle))
  | none =>
    obtain ⟨err, hdec_err⟩ := protoDecodeVarint_err_of_varintSlow_none hvs
    rw [hdec_err]; dsimp only
    refine Entails.trans
      (Q := sepExists fun padBs : List (BitVec 8) => ⌜r0 = 1#64 ∧ padBs.length = 40⌝ ∗
        ((ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (min 10 bs.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (bs.length - min 10 bs.length))) ∗
        ProstDecodeErrorInnerOwn block r1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsTo dataPtr dq bs ∗
        heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗
        midAllocaRes arm64V4Arch.logic spqrDecodeVarint_l1Dead.allocas ab))
      (by simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
          exact AtomSep.sepExists_mono fun padBs => by sep_perm)
      (AtomSep.sepExists_elim fun padBs => AtomSep.pure_sepConj_elim_left fun ⟨hr0, _⟩ => ?_)
    subst hr0
    refine Entails.trans (sepConj_mono (ptsToU64_pair_forget slicePtr _ _)
      (sepConj_mono_left _ (prostDecodeErrOwn_of_inner_zero block r1 _
        (prostKindNonOwning_of_word padBs (k := 1) (by omega) rfl)))) ?_
    refine Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ err_post_finish)

private theorem dec_fast_blk16 {w3val : BitVec 64} {acc4 : Nat} (hbs_lt : bs.length < 2 ^ 64)
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (h4 : 4 < bs.length) (hb4 : bs[4].getLsbD 7 = true) (hacc4 : acc4 < 2 ^ 28)
    (hdec4 : decodeVarint bs = decodeVarintAux 5 5 (BitVec.ofNat 64 (acc4 + bytePayload bs[4] * 2 ^ 28)) (bs.drop 5))
    (hfast : 10 < bs.length ∨ ∀ h : bs.length - 1 < bs.length, bs[bs.length - 1].getLsbD 7 = false) :
    DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab ⊢
      (decCtx heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn hslow herr_from ab).wpBlk 16
        [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 w3val,
         .int .w64 dataPtr, .int .w64 (BitVec.ofNat 64 acc4),
         .int .w64 ((bs[4].zeroExtend 32).zeroExtend 64)] := by
  have hp4 := bytePayload_lt bs[4]; have h5 : 5 < bs.length := fast_next_lt (by omega) h4 hb4 hfast
  unfold DecState; prog_steps_block; rw [sext32_ze64_bit31_ne]; simp only [sext32_and_ff]
  set w5 : BitVec 32 := bs[4].zeroExtend 32 + (bs[5].zeroExtend 32 <<< 7) - 128#32
  have hw5 : w5.toNat = bytePayload bs[4] + bs[5].toNat * 128 := by
    rw [show w5 = (bs[5].zeroExtend 32 <<< 7) + bs[4].zeroExtend 32 - 0x80#32 by rw [BitVec.add_comm]]
    exact fast32_s1 bs[4] bs[5] hb4
  cases hb5 : bs[5].getLsbD 7
  · simp only [Bool.false_eq_true, ↓reduceIte]; have hp5 := bytePayload_lt bs[5]
    have hdec5 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc4 + (bytePayload bs[4] + bytePayload bs[5] * 128) * 2 ^ 28), bs.drop 6) := by
      rw [hdec4, decAux_step_false (k := 5) (by omega) h5 (by omega) hb5,
        show acc4 + bytePayload bs[4] * 2 ^ 28 + bytePayload bs[5] * 2 ^ (5 * 7) = acc4 + (bytePayload bs[4] + bytePayload bs[5] * 128) * 2 ^ 28 by omega]
    prog_steps_block; rw [ze64_of_toNat32 (by rw [hw5, (byte_bit7_false hb5).1]), bv64_add_shl (by omega)]
    exact dec_ok_blk30 (m := 6) hbs_lt hbnd (by omega) hdec5
  · simp only [↓reduceIte]; have hp5 := bytePayload_lt bs[5]; set m2 := bytePayload bs[4] + bytePayload bs[5] * 128
    have hdec5 : decodeVarint bs = decodeVarintAux 4 6 (BitVec.ofNat 64 (acc4 + m2 * 2 ^ 28)) (bs.drop 6) := by
      rw [hdec4, decAux_step_true (k := 5) (by omega) h5 (by omega) hb5,
        show acc4 + bytePayload bs[4] * 2 ^ 28 + bytePayload bs[5] * 2 ^ (5 * 7) = acc4 + m2 * 2 ^ 28 by dsimp [m2]; omega]
    have hw5' : w5.toNat = m2 + 2 ^ 14 := by have := (byte_bit7_true hb5).1; omega
    prog_steps_block; prog_branch_false by exact not_ule32_false (by change 16384 ≤ w5.toNat; omega)
    have h6 : 6 < bs.length := fast_next_lt (by omega) h5 hb5 hfast
    prog_steps_block; rw [sext32_ze64_bit31_ne]; simp only [sext32_and_ff]
    set w6 : BitVec 32 := w5 + (bs[6].zeroExtend 32 <<< 14) - 16384#32
    have hw6 : w6.toNat = m2 + bs[6].toNat * 2 ^ 14 := fast32_step bs[6] (Or.inl rfl) (by omega) hw5'
    cases hb6 : bs[6].getLsbD 7
    · simp only [Bool.false_eq_true, ↓reduceIte]; have hp6 := bytePayload_lt bs[6]
      have hdec6 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc4 + (m2 + bytePayload bs[6] * 2 ^ 14) * 2 ^ 28), bs.drop 7) := by
        rw [hdec5, decAux_step_false (k := 6) (by omega) h6 (by omega) hb6,
          show acc4 + m2 * 2 ^ 28 + bytePayload bs[6] * 2 ^ (6 * 7) = acc4 + (m2 + bytePayload bs[6] * 2 ^ 14) * 2 ^ 28 by omega]
      prog_steps_block; rw [ze64_of_toNat32 (by rw [hw6, (byte_bit7_false hb6).1]), bv64_add_shl (by omega)]
      exact dec_ok_blk30 (m := 7) hbs_lt hbnd (by omega) hdec6
    · simp only [↓reduceIte]; have hp6 := bytePayload_lt bs[6]; set m3 := m2 + bytePayload bs[6] * 2 ^ 14
      have hdec6 : decodeVarint bs = decodeVarintAux 3 7 (BitVec.ofNat 64 (acc4 + m3 * 2 ^ 28)) (bs.drop 7) := by
        rw [hdec5, decAux_step_true (k := 6) (by omega) h6 (by omega) hb6,
          show acc4 + m2 * 2 ^ 28 + bytePayload bs[6] * 2 ^ (6 * 7) = acc4 + m3 * 2 ^ 28 by dsimp [m3]; omega]
      have hw6' : w6.toNat = m3 + 2 ^ 21 := by have := (byte_bit7_true hb6).1; omega
      prog_steps_block; prog_branch_false by exact not_ule32_false (by change 2097152 ≤ w6.toNat; omega)
      have h7 : 7 < bs.length := fast_next_lt (by omega) h6 hb6 hfast
      prog_steps_block; rw [sext32_ze64_bit31_ne]; simp only [sext32_and_ff]
      set w7 : BitVec 32 := w6 + (bs[7].zeroExtend 32 <<< 21) - 2097152#32
      have hw7 : w7.toNat = m3 + bs[7].toNat * 2 ^ 21 := fast32_step bs[7] (Or.inr rfl) (by omega) hw6'
      cases hb7 : bs[7].getLsbD 7
      · simp only [Bool.false_eq_true, ↓reduceIte]; have hp7 := bytePayload_lt bs[7]
        have hdec7 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc4 + (m3 + bytePayload bs[7] * 2 ^ 21) * 2 ^ 28), bs.drop 8) := by
          rw [hdec6, decAux_step_false (k := 7) (by omega) h7 (by omega) hb7,
            show acc4 + m3 * 2 ^ 28 + bytePayload bs[7] * 2 ^ (7 * 7) = acc4 + (m3 + bytePayload bs[7] * 2 ^ 21) * 2 ^ 28 by omega]
        prog_steps_block; rw [ze64_of_toNat32 (by rw [hw7, (byte_bit7_false hb7).1]), bv64_add_shl (by omega)]
        exact dec_ok_blk30 (m := 8) hbs_lt hbnd (by omega) hdec7
      · simp only [↓reduceIte]; have hp7 := bytePayload_lt bs[7]; set m4 := m3 + bytePayload bs[7] * 2 ^ 21; set acc8 := acc4 + m4 * 2 ^ 28
        have hdec7 : decodeVarint bs = decodeVarintAux 2 8 (BitVec.ofNat 64 acc8) (bs.drop 8) := by
          rw [hdec6, decAux_step_true (k := 7) (by omega) h7 (by omega) hb7,
            show acc4 + m3 * 2 ^ 28 + bytePayload bs[7] * 2 ^ (7 * 7) = acc8 by dsimp [acc8, m4]; omega]
        have ⟨hne28_7, hmid_nat⟩ := fast32_s4 (w := w7) (acc := m4) (by omega) (by have := (byte_bit7_true hb7).1; omega)
        prog_steps_block; prog_branch_false by exact beq_false_of_ne hne28_7
        have h8 : 8 < bs.length := fast_next_lt (by omega) h7 hb7 hfast
        prog_steps_block; rw [sext64_bit63_ne]
        have hlo56_eq : BitVec.ofNat 64 acc4 + ((w7 + 4026531840#32).zeroExtend 64 <<< 28) = BitVec.ofNat 64 acc8 := by
          rw [ze64_of_toNat32 hmid_nat]; exact bv64_add_shl (by omega)
        cases hb8 : bs[8].getLsbD 7
        · simp only [Bool.false_eq_true, ↓reduceIte]; have hp8 := bytePayload_lt bs[8]
          have hdec8 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc8 + bytePayload bs[8] * 2 ^ 56), bs.drop 9) := by
            rw [hdec7]; exact decAux_step_false (k := 8) (by omega) h8 (by omega) hb8
          prog_steps_block; rw [hlo56_eq, sext64_of_bit7_false _ hb8, bv64_add_shl (by omega)]
          exact dec_ok_blk30 (m := 9) hbs_lt hbnd (by omega) hdec8
        · simp only [↓reduceIte]; have hp8 := bytePayload_lt bs[8]; set acc9 := acc8 + bytePayload bs[8] * 2 ^ 56
          have hdec8 : decodeVarint bs = decodeVarintAux 1 9 (BitVec.ofNat 64 acc9) (bs.drop 9) := by
            rw [hdec7]; exact decAux_step_true (k := 8) (by omega) h8 (by omega) hb8
          have h9 : 9 < bs.length := fast_next_lt (by omega) h8 hb8 hfast
          prog_steps_block
          have hze9 : (bs[9].zeroExtend 64).toNat = bs[9].toNat := BitVec.toNat_setWidth_of_le (by omega)
          by_cases hgt1 : 1 < bs[9].toNat
          · prog_branch_true by exact bv64_gt_true (by rw [hze9]; change 1 < _; omega)
            have herr9 : decodeVarintAux 1 9 (BitVec.ofNat 64 acc9) (bs.drop 9) = .error .invalidVarint := by
              rw [List.drop_eq_getElem_cons h9]
              simp [decodeVarintAux, BitVec.le_def.mpr (by change 2 ≤ bs[9].toNat; omega : bs[9] ≥ 0x02#8)]
            exact dec_err_blk31 hbudget (hdec8.trans herr9)
          · have hle1 : bs[9].toNat ≤ 1 := by omega
            prog_branch_false by exact bv64_gt_false (by rw [hze9]; change _ ≤ 1; omega)
            have ⟨hdec9, hor9⟩ := decAux_9_ok h9 (acc := acc9) (by omega) hle1
            prog_steps_block; rw [sext64_trunc32_and_7f, hlo56_eq, bv64_add_shl (by omega), hor9]
            prog_branch_false by
              simp only [BitVec.ule, Bool.not_eq_false']
              exact decide_eq_true (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                omega)
            prog_steps_block; exact dec_ok_blk30 (m := 10) hbs_lt hbnd (by omega) (hdec8.trans hdec9)

private theorem dec_fast_blk5 (hbs_lt : bs.length < 2 ^ 64)
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (h0 : 0 < bs.length) (hb0 : bs[0].getLsbD 7 = true)
    (hfast : 10 < bs.length ∨ ∀ h : bs.length - 1 < bs.length, bs[bs.length - 1].getLsbD 7 = false) :
    DecState heap bufPtrPtr slicePtr dataPtr dq bs pa sa ab ⊢
      (decCtx heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn hslow herr_from ab).wpBlk 5
        [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (bs[0].signExtend 64), .int .w64 dataPtr] := by
  have hp0 := bytePayload_lt bs[0]
  have hdec0 : decodeVarint bs = decodeVarintAux 9 1 (BitVec.ofNat 64 (bytePayload bs[0])) (bs.drop 1) := by
    simpa [decodeVarint] using decAux_step_true (k := 0) (acc := 0) (bs := bs) (by omega) h0 (by omega) hb0
  have h1 : 1 < bs.length := fast_next_lt (by omega) h0 hb0 hfast
  unfold DecState; prog_steps_block; rw [sext32_ze64_bit31_ne]; simp only [sext32_and_ff, sext64_trunc8_zext32]
  set w1 : BitVec 32 := (bs[1].zeroExtend 32 <<< 7) + bs[0].zeroExtend 32 - 128#32
  have hw1 : w1.toNat = bytePayload bs[0] + bs[1].toNat * 128 := fast32_s1 bs[0] bs[1] hb0
  cases hb1 : bs[1].getLsbD 7
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hdec1 : decodeVarint bs = .ok (BitVec.ofNat 64 (bytePayload bs[0] + bytePayload bs[1] * 128), bs.drop 2) := by
      rw [hdec0]; exact decAux_step_false (k := 1) (by omega) h1 (by omega) hb1
    prog_steps_block; rw [ze64_of_toNat32 (by rw [hw1, (byte_bit7_false hb1).1])]
    exact dec_ok_blk30 (m := 2) hbs_lt hbnd (by omega) hdec1
  · simp only [↓reduceIte]; have hp1 := bytePayload_lt bs[1]; set acc2 := bytePayload bs[0] + bytePayload bs[1] * 128
    have hdec1 : decodeVarint bs = decodeVarintAux 8 2 (BitVec.ofNat 64 acc2) (bs.drop 2) := by
      rw [hdec0]; exact decAux_step_true (k := 1) (by omega) h1 (by omega) hb1
    have hw1' : w1.toNat = acc2 + 2 ^ 14 := by have := (byte_bit7_true hb1).1; omega
    prog_steps_block; prog_branch_false by exact not_ule32_false (by change 16384 ≤ w1.toNat; omega)
    have h2 : 2 < bs.length := fast_next_lt (by omega) h1 hb1 hfast
    prog_steps_block; rw [sext32_ze64_bit31_ne]; simp only [sext32_and_ff]
    set w2 : BitVec 32 := w1 + (bs[2].zeroExtend 32 <<< 14) - 16384#32
    have hw2 : w2.toNat = acc2 + bs[2].toNat * 2 ^ 14 := fast32_step bs[2] (Or.inl rfl) (by omega) hw1'
    cases hb2 : bs[2].getLsbD 7
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdec2 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc2 + bytePayload bs[2] * 2 ^ 14), bs.drop 3) := by
        rw [hdec1]; exact decAux_step_false (k := 2) (by omega) h2 (by omega) hb2
      prog_steps_block; rw [ze64_of_toNat32 (by rw [hw2, (byte_bit7_false hb2).1])]
      exact dec_ok_blk30 (m := 3) hbs_lt hbnd (by omega) hdec2
    · simp only [↓reduceIte]; have hp2 := bytePayload_lt bs[2]; set acc3 := acc2 + bytePayload bs[2] * 2 ^ 14
      have hdec2 : decodeVarint bs = decodeVarintAux 7 3 (BitVec.ofNat 64 acc3) (bs.drop 3) := by
        rw [hdec1]; exact decAux_step_true (k := 2) (by omega) h2 (by omega) hb2
      have hw2' : w2.toNat = acc3 + 2 ^ 21 := by have := (byte_bit7_true hb2).1; omega
      prog_steps_block; prog_branch_false by exact not_ule32_false (by change 2097152 ≤ w2.toNat; omega)
      have h3 : 3 < bs.length := fast_next_lt (by omega) h2 hb2 hfast
      prog_steps_block; rw [sext32_ze64_bit31_ne]; simp only [sext32_and_ff]
      set w3 : BitVec 32 := w2 + (bs[3].zeroExtend 32 <<< 21) - 2097152#32
      have hw3 : w3.toNat = acc3 + bs[3].toNat * 2 ^ 21 := fast32_step bs[3] (Or.inr rfl) (by omega) hw2'
      cases hb3 : bs[3].getLsbD 7
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hdec3 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc3 + bytePayload bs[3] * 2 ^ 21), bs.drop 4) := by
          rw [hdec2]; exact decAux_step_false (k := 3) (by omega) h3 (by omega) hb3
        prog_steps_block; rw [ze64_of_toNat32 (by rw [hw3, (byte_bit7_false hb3).1])]
        exact dec_ok_blk30 (m := 4) hbs_lt hbnd (by omega) hdec3
      · simp only [↓reduceIte]; have hp3 := bytePayload_lt bs[3]; set acc4 := acc3 + bytePayload bs[3] * 2 ^ 21
        have hdec3 : decodeVarint bs = decodeVarintAux 6 4 (BitVec.ofNat 64 acc4) (bs.drop 4) := by
          rw [hdec2]; exact decAux_step_true (k := 3) (by omega) h3 (by omega) hb3
        have ⟨hne28, hlo28_nat⟩ := fast32_s4 (w := w3) (acc := acc4) (by omega) (by have := (byte_bit7_true hb3).1; omega)
        prog_steps_block; prog_branch_false by exact beq_false_of_ne hne28
        have h4 : 4 < bs.length := fast_next_lt (by omega) h3 hb3 hfast
        prog_steps_block; rw [sext32_ze64_bit31_ne]; simp only [sext32_and_ff]
        have hlo28_eq : (w3 + 4026531840#32).zeroExtend 64 = BitVec.ofNat 64 acc4 := ze64_of_toNat32 hlo28_nat
        cases hb4 : bs[4].getLsbD 7
        · simp only [Bool.false_eq_true, ↓reduceIte]; have hp4 := bytePayload_lt bs[4]
          have hdec4 : decodeVarint bs = .ok (BitVec.ofNat 64 (acc4 + bytePayload bs[4] * 2 ^ 28), bs.drop 5) := by
            rw [hdec3]; exact decAux_step_false (k := 4) (by omega) h4 (by omega) hb4
          have hb4_eq : (bs[4].zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 (bytePayload bs[4]) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega),
              (byte_bit7_false hb4).1, BitVec.toNat_ofNat]; omega
          prog_steps_block; rw [hlo28_eq, hb4_eq, bv64_add_shl (by omega)]
          exact dec_ok_blk30 (m := 5) hbs_lt hbnd (by omega) hdec4
        · simp only [↓reduceIte]
          have hdec4 : decodeVarint bs = decodeVarintAux 5 5 (BitVec.ofNat 64 (acc4 + bytePayload bs[4] * 2 ^ 28)) (bs.drop 5) := by
            rw [hdec3]; exact decAux_step_true (k := 4) (by omega) h4 (by omega) hb4
          rw [hlo28_eq]; exact dec_fast_blk16 hbs_lt hbnd hbudget h4 hb4 (by omega) hdec4 hfast

end BlockProofs

/-! ## 4. Exported `AbiCallOk` Theorems -/

public section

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
  · refine abiCallOk_of_midFn_ext 2 0 1 2 spqrDecodeVarint_l1Dead
      (mkCallees heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail allocStackNeed
        (hslow hbudget) herr_from)
      (160 + allocStackNeed)
      (fun xs => match xs with
        | [a0] =>
            ⌜a0 = bufPtrPtr ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
            ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗
            heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun _ => decPostFn heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail)
      (fun rb => by dsimp only [aapcs64GprVals, prostDecodeVarintSpec]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [aapcs64GprVals, prostDecodeVarintSpec, decPostFn]; exact Entails.rfl)
      (fun envCtx _ _ _ hEnvCalls => by
        have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
          onExit decodeVarintAtom pl ctx spqrDecodeVarint_ccTable
          (ProofLib.Arm64.V4.aapcs64CallConv 1 2 0 0 false)
          spqrDecodeVarint_hintsDead spqrDecodeVarint_l1Dead envCtx (96 + allocStackNeed)
          (fun d => Arm64ExtCallee.stackOf 2 (160 + allocStackNeed)
            (mkCallees heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail allocStackNeed
              (hslow hbudget) herr_from) d.sym)
          (by decide +kernel) (fun _ h => h) spqrDecodeVarint_dead_noTls
          hcode (decodeVarintAtom_liveVeneers hven1c8 hven1e0) spqrDecodeVarint_dead_atom_ok
          (by
            intro d hd
            simp only [spqrDecodeVarint_hintsDead, spqrDecodeVarint_hints, List.take,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · dsimp [Arm64ExtCallee.stackOf, mkCallees, Arm64ExtCallee.ofAbiCallOk,
                prostErrFromAnyPtrSpec]; omega
            · dsimp [Arm64ExtCallee.stackOf, mkCallees, Arm64ExtCallee.ofAbiCallOk,
                decodeVarintSlowSpec]; omega)
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd
            simp only [spqrDecodeVarint_hintsDead, spqrDecodeVarint_hints, List.take,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;>
              exact ⟨rfl, rfl, by
                dsimp [Arm64ExtCallee.symAddrOf, mkCallees, Arm64ExtCallee.ofAbiCallOk,
                  extProstDecodeErrorFromSym, spqrDecodeVarintSlowSym]
                simp⟩))
        have hSt : spqrDecodeVarint_hintsDead.frameSize + (96 + allocStackNeed) = 160 + allocStackNeed := by
          dsimp [spqrDecodeVarint_hintsDead, spqrDecodeVarint_hints]; omega
        rw [hSt] at hLower
        exact hLower)
      (fun xs hLen => by
        match xs, hLen with
        | [a0], _ =>
          dsimp only [List.map]
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          prog_inline
          intro ab _
          refine Entails.trans (by unfold DecState ProstBufCursorOwn; sep_perm : _ ⊢
            ⌜a0 = bufPtrPtr ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
            (⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
              DecState heap bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab))
            (AtomSep.pure_sepConj_elim_left fun ⟨hEq, hpa, hsa⟩ =>
              AtomSep.pure_sepConj_elim_left fun hbnd => ?_)
          subst a0
          change DecState heap bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab ⊢
            (decCtx heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail allocStackNeed
              (hslow hbudget) herr_from ab).wpFn [.int .w64 bufPtrPtr]
          unfold DecState
          prog_steps_block
          by_cases h0 : bs.length = 0
          · have hnil : bs = [] := List.eq_nil_of_length_eq_zero h0
            subst hnil
            prog_branch_true by decide +kernel
            exact dec_err_blk31 ⟨hpa, hsa⟩ (show decodeVarint [] = .error .bufferUnderflow from rfl)
          · have hpos : 0 < bs.length := Nat.pos_of_ne_zero h0
            prog_branch_false by
              exact beq_false_of_ne fun heq => by
                have ht := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht
                exact h0 ht
            prog_steps_block
            rw [sext64_bit63_ne]
            cases hb0 : bs[0].getLsbD 7
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hdec_ok : decodeVarint bs = .ok (BitVec.ofNat 64 (bytePayload bs[0]), bs.drop 1) := by
                simpa [decodeVarint] using decAux_step_false (k := 0) (acc := 0) (bs := bs)
                  (by omega) hpos (by omega) hb0
              prog_steps_block
              dsimp only [decCtx, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
              prog_reclaim
              dsimp only [matchGprList, decPostFn]
              rw [hdec_ok, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                bv64_ofNat_sub hpos hbs_lt, sext64_of_bit7_false _ hb0]
              dsimp only
              refine Entails.trans ?_ (ok_post_finish (val := BitVec.ofNat 64 (bytePayload bs[0])) (m := 1) hbnd hpos)
              dsimp only [ptsToU64]; sep_perm
            · simp only [↓reduceIte]
              prog_steps_block
              by_cases h10 : 10 < bs.length
              · prog_branch_true by
                  exact bv64_gt_true (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]; omega)
                exact dec_fast_blk5 hbs_lt hbnd ⟨hpa, hsa⟩ hpos hb0 (Or.inl h10)
              · prog_branch_false by
                  exact bv64_gt_false (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]; omega)
                have hlast_idx : bs.length - 1 < bs.length := by omega
                prog_enter; prog_pure_n 3; rw [bv64_add_neg1 dataPtr hpos hbs_lt]; prog_steps_block
                rw [sext32_ze64_bit31_ne]
                cases hlast : bs[bs.length - 1].getLsbD 7
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact dec_fast_blk5 hbs_lt hbnd ⟨hpa, hsa⟩ hpos hb0 (Or.inr fun _ => hlast)
                · simp only [↓reduceIte]
                  exact dec_slow_blk32 hbs_lt hbnd)
      (hEntryCc := by decide +kernel)
      (hNodup := by dsimp only [List.map, mkCallees, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
      (hSelfNotIn := by dsimp only [List.map, mkCallees, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
  · intro rb cap _ _; dsimp only [prostDecodeVarintSpec]
    exact Reaches.mono_pre
      (P' := ⌜rb.x0 = bufPtrPtr ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
        (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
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

end

end LibsignalBinary.Proofs.Spqr.ProtoVarintDec
