/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import GeneratedLean.VDec.C25519V5MontToEdwardsDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Verification of `MontgomeryPoint::to_edwards` (`MontgomeryToEdwards`)

Proves the `0-sorry` `AbiCallOk` contract `montgomery_to_edwards_atom_ok` for
`curve25519_dalek::montgomery::MontgomeryPoint::to_edwards` in `LibsignalBinary`
via ProofLib V5 Tier-0 `MidProg` (`GeneratedLean.VDec.C25519V5MontToEdwardsDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk Entails emp ptsTo ptsToUninit ptsToU64 ptsToU128
  ptsTo_append sepConj_mono_left sepConj_mono_right sepExists_elim pure_sepConj_elim_left
  pure_sepConj_intro_left bupd_mono AbiCallOk.conseq)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 fpAdd fpSub fpNeg fpMul fpPow fpInv EdPoint recoverXEven
  decodeEdDalek natToLeBytes leBytesToNat)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (
  leBytesToNat_natToLeBytes_of_lt decodeDalekWith decodeEdDalek_eq_with decodeDalekWith_natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 mask51 bias16_0 bias16_k fe51Bytes
  fe51PtsTo ptsTo_fe51Bytes_eq length_fe51Bytes fe51ToFp fe51ToFp_lt Fe51Tight Fe51Wide fe51One
  fe51One_tight fe51ToFp_one fe51WeakReduce fe51Add fe51Add_wide_of_tight fe51Sub fe51Sub_props
  fe51Quot fe51CanonFromWeak packLimbs51ToBytes32 fe51ToBytesPure_eq_natToLeBytes fe51FromBytes
  fe51FromBytes_tight fe51ToFp_fe51FromBytes fe51MulSym fe51Pow2kSym fe51ToBytesSym
  subtleCtEq32Spec fe51ToBytesSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (optEd51PtsTo decompressSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (decodeU255 montToEdwardsPure iterFpSq
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec fe51MinusOne fe51MinusOne_tight fe51ToFp_minusOne
  roData_fe51MinusOne edwardsDecompressSym montgomeryToEdwardsCallOffsets montgomeryToEdwardsSpec)
open LibsignalBinary.Generated.Crypto (
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom)
open GeneratedLean.VDec.C25519V5MontToEdwardsDecomp (c25519MontToEdwards_cc c25519MontToEdwards_ccEntries
  c25519MontToEdwards_ccTable c25519MontToEdwards_hints c25519MontToEdwards_l2 c25519MontToEdwards_lowerSoundWith)
open ProofLib.V4 (Val W SymId CallConvId V4CallSpec bvInsertBits)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch callConvToCallSig? readCallConvArgs FrameChunksAbLayout)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked abiCallOk_seam_fnSpecAt mkV4SretSpec)

attribute [local irreducible] recoverXEven fpInv fpPow

/-! ## 1. Pure Birational, Bit-Packing, & Spatial Helpers -/

private abbrev montToEdAtom := rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
private abbrev ctEqAtom := rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev pow22501Atom := rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
private abbrev minusOneAtom := lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom
private abbrev bvPair (b0 b1 : BitVec 8) : BitVec 16 := bvInsertBits 8 8 (BitVec.zeroExtend 16 b0) (BitVec.zeroExtend 16 b1)

private theorem decodeLE_w64_slice {bs : List (BitVec 8)} {off : Nat} :
    Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 (AsmCore.word64OfBytesLE bs off) := by
  have h : ∀ k < 8, ((bs.drop off).take 8).getD k 0#8 = bs.getD (off + k) 0#8 := fun k hk => by
    simp only [List.getD, List.getElem?_take, List.getElem?_drop, hk, ↓reduceIte]
  simp only [Val.decodeLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, h 0 (by omega), h 1 (by omega),
    h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]; rfl

private theorem ushr51_zext_trunc32 (x : BitVec 64) : BitVec.zeroExtend 64 (BitVec.truncate 32 (x >>> 51)) = x >>> 51 := by bv_bits

private theorem fe51Sub_one_eq (u : Fe51) :
    (⟨(u.l0 + 36028797018963663#64 &&& 2251799813685247#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 ((u.l4 + 36028797018963952#64) >>> 51)) * 19#64,
      (u.l1 + 36028797018963952#64 &&& 2251799813685247#64) + (u.l0 + 36028797018963663#64) >>> 51,
      (u.l2 + 36028797018963952#64 &&& 2251799813685247#64) + (u.l1 + 36028797018963952#64) >>> 51,
      (u.l3 + 36028797018963952#64 &&& 2251799813685247#64) + (u.l2 + 36028797018963952#64) >>> 51,
      (u.l4 + 36028797018963952#64 &&& 2251799813685247#64) + (u.l3 + 36028797018963952#64) >>> 51⟩ : Fe51) = fe51Sub u fe51One := by
  have h0 : u.l0 + 36028797018963663#64 = (u.l0 + bias16_0) - 1#64 := by dsimp only [bias16_0]; bv_omega
  rw [ushr51_zext_trunc32, h0]; simp only [fe51Sub, fe51One, fe51WeakReduce, bias16_k, mask51, BitVec.sub_zero]

private theorem reclaim_ptsTo {P Q F : SepProp} [hE : AtomSep.IPM.ElimBupd Q] (a : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) (hp : P ⊢ ptsTo a .full bs ∗ F) (hnext : (ptsToUninit a n ∗ F) ⊢ Q) : P ⊢ Q :=
  Entails.trans hp <| Entails.trans (sepConj_mono_left _ (AtomSep.stackFrame_ptsTo_to_uninit_len hlen))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (Entails.trans (bupd_mono hnext) hE.elim_bupd))

private theorem uninit_join (p : BitVec 64) (off a b : Nat) (h : a + b ≤ 2 ^ 64) :
    (ptsToUninit (p + BitVec.ofNat 64 off) a ∗ ptsToUninit (p + BitVec.ofNat 64 (off + a)) b) =
      ptsToUninit (p + BitVec.ofNat 64 off) (a + b) := by
  simpa [BitVec.add_assoc, BitVec.ofNat_add] using (AtomSep.ptsToUninit_split (p + BitVec.ofNat 64 off) a b h).symm

private theorem elim_ex_pure {α : Type} {P : α → Prop} {Q : α → SepProp} {R F K : SepProp}
    (h : ∀ x, P x → (Q x ∗ R ∗ F) ⊢ K) : (((AtomSep.sepExists fun x => ⌜P x⌝ ∗ Q x) ∗ R) ∗ F) ⊢ K := by
  rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun x => ?_
  rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left (h x)

private theorem stack_bound {base : BitVec 64} {off sz : Nat}
    (h : base.toNat + 304 ≤ 2 ^ 64) (hsum : off + sz ≤ 304) : (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases h0 : sz = 0
  · subst h0; have := (base + BitVec.ofNat 64 off).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem uBytes_canon_eq {uBytes : List (BitVec 8)} :
    packLimbs51ToBytes32 (fe51CanonFromWeak (fe51FromBytes uBytes)) = natToLeBytes 32 (fe51ToFp (fe51FromBytes uBytes)) := by
  have hsh : ∀ b : BitVec 64, (b &&& mask51) >>> 51 = 0#64 := fun b => by simp only [mask51]; bv_bits
  have hweak : fe51WeakReduce (fe51FromBytes uBytes).l0 (fe51FromBytes uBytes).l1 (fe51FromBytes uBytes).l2
      (fe51FromBytes uBytes).l3 (fe51FromBytes uBytes).l4 = fe51FromBytes uBytes := by
    dsimp only [fe51WeakReduce, fe51FromBytes]; simp only [hsh, BitVec.and_assoc, BitVec.and_self, BitVec.zero_mul, BitVec.add_zero]
  simpa only [Field51Base.fe51ToBytesPure, Field51Base.fe51CanonLimbs, hweak] using fe51ToBytesPure_eq_natToLeBytes (fe51FromBytes_tight uBytes).toWide

private theorem ct_eq_minus_one_eq (uBytes : List (BitVec 8)) (hlen : uBytes.length = 32) :
    (natToLeBytes 32 (fe51ToFp (fe51FromBytes uBytes)) == natToLeBytes 32 (fe51ToFp fe51MinusOne)) =
      (decodeU255 uBytes % p25519 == p25519 - 1) := by
  have hu : fe51ToFp (fe51FromBytes uBytes) = decodeU255 uBytes % p25519 := by
    rw [fe51ToFp_fe51FromBytes hlen, decodeU255, List.take_of_length_le (by omega)]
  cases h : (decodeU255 uBytes % p25519 == p25519 - 1)
  · simp only [beq_eq_false_iff_ne] at h ⊢; intro heq; have hinj := congrArg leBytesToNat heq
    rw [leBytesToNat_natToLeBytes_of_lt (Nat.lt_trans (fe51ToFp_lt _) (by decide)),
      leBytesToNat_natToLeBytes_of_lt (Nat.lt_trans (fe51ToFp_lt _) (by decide)), hu, fe51ToFp_minusOne] at hinj
    exact h hinj
  · simp only [beq_iff_eq] at h ⊢; rw [hu, fe51ToFp_minusOne, h]

private theorem packSignedBytes_eq_natToLeBytes {y : Nat} (hy : y < 2 ^ 255) (sign : BitVec 8) :
    (natToLeBytes 32 y).take 31 ++ [((natToLeBytes 32 y).getD 31 0#8) ||| (sign <<< 7)] =
      natToLeBytes 32 (y + (sign.toNat % 2) * 2 ^ 255) := by
  have hlen : ∀ n, (natToLeBytes 32 n).length = 32 := fun n => by simp [natToLeBytes]
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi32 : i < 32 := by simp [hlen] at hi; exact hi
  by_cases hlt : i < 31
  · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    simp only [natToLeBytes, List.getElem_map, List.getElem_range]
    have hpow : 2 ^ 255 = 2 ^ (255 - 8 * (i + 1)) * 256 * 256 ^ i := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [show sign.toNat % 2 * 2 ^ 255 = (sign.toNat % 2 * 2 ^ (255 - 8 * (i + 1)) * 256) * 256 ^ i by
        rw [hpow, ← Nat.mul_assoc, ← Nat.mul_assoc],
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_right]
  · obtain rfl : i = 31 := by omega
    have htake : ((natToLeBytes 32 y).take 31).length = 31 := by simp [hlen]
    rw [show ((natToLeBytes 32 y).take 31 ++ [((natToLeBytes 32 y).getD 31 0#8) ||| (sign <<< 7)])[31]'(by simp [hlen]) =
        ((natToLeBytes 32 y).getD 31 0#8) ||| (sign <<< 7) by simp [List.getElem_append_right (Nat.le_of_eq htake), htake]]
    simp only [natToLeBytes, List.getD, List.getElem?_map, List.getElem?_range (by omega : 31 < 32),
      Option.map_some, Option.getD_some, List.getElem_map, List.getElem_range]
    have hpow31 : 2 ^ 255 = 128 * 256 ^ 31 := by decide
    have hlow : y / 256 ^ 31 < 128 := by rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]; omega
    rw [show (y + sign.toNat % 2 * 2 ^ 255) / 256 ^ 31 = y / 256 ^ 31 + sign.toNat % 2 * 128 by
        rw [hpow31, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))],
      Nat.mod_eq_of_lt (by omega : y / 256 ^ 31 < 256), Nat.mod_eq_of_lt (by omega : y / 256 ^ 31 + sign.toNat % 2 * 128 < 256)]
    have hbv : ∀ (a s : BitVec 8), a.toNat < 128 → a ||| (s <<< 7) = BitVec.ofNat 8 (a.toNat + s.toNat % 2 * 128) := by intro a s ha; bv_solve
    have ha : (BitVec.ofNat 8 (y / 256 ^ 31)).toNat = y / 256 ^ 31 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hbv _ sign (by omega), ha]

private def montToEdwardsWith (invFn : Nat → Nat) (recFn : Nat → Option Nat) (bs : List (BitVec 8)) (sign : Nat) : Option EdPoint :=
  let u := decodeU255 bs % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (invFn (fpAdd u 1))
    montToEdwardsPure.match_1 (fun _ => Option EdPoint) (recFn y) (fun _ => none)
      (fun xEven =>
        let x := if sign % 2 == 1 then fpNeg xEven else xEven
        some ⟨x, y⟩)

private theorem decodeEdDalek_packSigned_eq (uBytes : List (BitVec 8)) (sign : BitVec 8)
    (hne : (decodeU255 uBytes % p25519 == p25519 - 1) = false) :
    let y := fpMul (fpSub (decodeU255 uBytes % p25519) 1) (fpInv (fpAdd (decodeU255 uBytes % p25519) 1))
    decodeEdDalek ((natToLeBytes 32 y).take 31 ++ [((natToLeBytes 32 y).getD 31 0#8) ||| (sign <<< 7)]) =
      montToEdwardsPure uBytes (sign.toNat &&& 1) := by
  have hgen : ∀ (invFn : Nat → Nat) (recFn : Nat → Option Nat),
      let y := fpMul (fpSub (decodeU255 uBytes % p25519) 1) (invFn (fpAdd (decodeU255 uBytes % p25519) 1))
      decodeDalekWith recFn ((natToLeBytes 32 y).take 31 ++ [((natToLeBytes 32 y).getD 31 0#8) ||| (sign <<< 7)]) =
        montToEdwardsWith invFn recFn uBytes (sign.toNat &&& 1) := fun invFn recFn => by
    dsimp only
    have hy_p := LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field.fpMul_lt
      (fpSub (decodeU255 uBytes % p25519) 1) (invFn (fpAdd (decodeU255 uBytes % p25519) 1))
    have hy_255 : _ < 2 ^ 255 := Nat.lt_trans hy_p (by decide)
    rw [packSignedBytes_eq_natToLeBytes hy_255 sign,
      decodeDalekWith_natToLeBytes recFn _ (sign.toNat % 2) hy_p hy_255 (Nat.mod_lt _ (by decide))]
    dsimp only [montToEdwardsWith]; rw [hne]
    have hs : (sign.toNat &&& 1) % 2 = sign.toNat % 2 := by rw [Nat.and_one_is_mod, Nat.mod_mod]
    simp only [Bool.false_eq_true, ↓reduceIte, hs]
    cases recFn _ with | none => rfl | some _ => cases (sign.toNat % 2 == 1) <;> rfl
  dsimp only; rw [decodeEdDalek_eq_with]; exact hgen fpInv recoverXEven

private theorem montToEdwardsPure_of_eq_neg_one (bs : List (BitVec 8)) (sign : Nat)
    (heq : (decodeU255 bs % p25519 == p25519 - 1) = true) : montToEdwardsPure bs sign = none :=
  (fun invFn recFn => by dsimp only [montToEdwardsWith]; rw [heq]; rfl :
    ∀ invFn recFn, montToEdwardsWith invFn recFn bs sign = none) fpInv recoverXEven

private theorem ptsTo_fe51_u128_eq (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU128 p dq (fe.l1 ++ fe.l0) ∗ ptsToU128 (p + 16#64) dq (fe.l3 ++ fe.l2) ∗ ptsToU64 (p + 32#64) dq fe.l4) := by
  dsimp only [fe51Bytes, ptsToU128, ptsToU64]
  have h1 : Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4 =
      (AsmCore.leBytes128 (fe.l1 ++ fe.l0) ++ AsmCore.leBytes128 (fe.l3 ++ fe.l2)) ++ AsmCore.leBytes64 fe.l4 := by
    rw [ProofLib.Core.V5.leBytes128_append64, ProofLib.Core.V5.leBytes128_append64]; simp only [List.append_assoc]
  rw [h1, ptsTo_append (by simp), ptsTo_append (by simp)]; simp only [List.length_append, AtomSep.length_leBytes128]; rw [AtomSep.sepConj_assoc]

private theorem ptsTo_encodeLE_w8 (p : BitVec 64) (b : BitVec 8) : ptsTo p .full (Val.encodeLE .w8 (.int .w8 b)) = ptsTo p .full [b] := rfl
private theorem ptsTo_encodeLE_w16 (p : BitVec 64) (b0 b1 : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w16 (.int .w16 (bvPair b0 b1))) = (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1]) := by
  rw [show Val.encodeLE .w16 (.int .w16 (bvPair b0 b1)) = [b0] ++ [b1] by
    simp only [Val.encodeLE, Val.asInt, AsmCore.leBytes16, List.cons_append, List.nil_append,
      List.cons.injEq, and_true, bvInsertBits, ↓reduceDIte, Nat.reducePow, Nat.reduceSub]; exact ⟨by bv_bits, by bv_bits⟩,
    ptsTo_append (by simp)]; simp
private theorem ptsTo_encodeLE_w32 (p : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w32 (.int .w32 (bvInsertBits 16 16 (BitVec.zeroExtend 32 (bvPair b0 b1)) (BitVec.zeroExtend 32 (bvPair b2 b3))))) =
      (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗ ptsTo (p + 2#64) .full [b2] ∗ ptsTo (p + 3#64) .full [b3]) := by
  rw [show Val.encodeLE .w32 (.int .w32 (bvInsertBits 16 16 (BitVec.zeroExtend 32 (bvPair b0 b1)) (BitVec.zeroExtend 32 (bvPair b2 b3)))) =
      [b0] ++ ([b1] ++ ([b2] ++ [b3])) by
    simp only [Val.encodeLE, Val.asInt, AsmCore.leBytes32, List.cons_append, List.nil_append,
      List.cons.injEq, and_true, bvInsertBits, ↓reduceDIte, W.bits, Nat.reducePow, Nat.reduceSub]
    exact ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩,
    ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]; simp

private theorem trunc8_insert_3 (a1 a2 a3 b1 b2 b3 : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 (a1 &&& 63#64) ||| BitVec.truncate 32 b1 <<< 6) = BitVec.truncate 8 (bvInsertBits 6 26 (BitVec.truncate 32 a1) (BitVec.truncate 32 b1)) ∧
    BitVec.truncate 8 (BitVec.truncate 32 (a2 &&& 1#64) ||| BitVec.truncate 32 b2 <<< 1) = BitVec.truncate 8 (bvInsertBits 1 31 (BitVec.truncate 32 a2) (BitVec.truncate 32 b2)) ∧
    BitVec.truncate 8 (BitVec.truncate 32 (a3 &&& 15#64) ||| BitVec.truncate 32 b3 <<< 4) = BitVec.truncate 8 (bvInsertBits 4 28 (BitVec.truncate 32 a3) (BitVec.truncate 32 b3)) := by
  simp only [bvInsertBits, Nat.reducePow, Nat.reduceSub]; exact ⟨by bv_bits, by bv_bits, by bv_bits⟩

private def ptsToBytes (p : BitVec 64) : List (BitVec 8) → SepProp
  | [] => emp | [b] => ptsTo p .full [b] | b :: bs => ptsTo p .full [b] ∗ ptsToBytes (p + 1#64) bs
private theorem ptsToBytes_eq (p : BitVec 64) : ∀ bs, bs ≠ [] → bs.length ≤ 32 → ptsToBytes p bs = ptsTo p .full bs
  | [], h, _ => absurd rfl h
  | [_], _, _ => rfl
  | b :: b2 :: tl, _, hl => by
    dsimp only [ptsToBytes]; rw [ptsToBytes_eq (p + 1#64) (b2 :: tl) (List.cons_ne_nil _ _) (Nat.le_of_succ_le hl)]
    have h1 : b :: b2 :: tl = [b] ++ (b2 :: tl) := rfl
    rw [h1, ptsTo_append (by simp only [List.length_cons, List.length_nil] at hl ⊢; omega)]; simp

private def rawPackBytes (v0 v1 v2 v3 v4 : BitVec 64) (b31 : BitVec 8) : List (BitVec 8) :=
  let t (x : BitVec 64) := BitVec.truncate 8 x
  let ins (s w : Nat) (a b : BitVec 64) := BitVec.truncate 8 (bvInsertBits s w (BitVec.truncate 32 a) (BitVec.truncate 32 b))
  [ t v0, t (v0 >>> 8), t (v0 >>> 16), t (v0 >>> 24), t (v0 >>> 32), t (v0 >>> 40), ins 3 29 (v0 >>> 48) v1,
    t (v1 >>> 5), t (v1 >>> 13), t (v1 >>> 21), t (v1 >>> 29), t (v1 >>> 37), ins 6 26 (v1 >>> 45) v2,
    t (v2 >>> 2), t (v2 >>> 10), t (v2 >>> 18), t (v2 >>> 26), t (v2 >>> 34), t (v2 >>> 42), ins 1 31 (v2 >>> 50) v3,
    t (v3 >>> 7), t (v3 >>> 15), t (v3 >>> 23), t (v3 >>> 31), t (v3 >>> 39), ins 4 28 (v3 >>> 47) v4,
    t (v4 >>> 4), t (v4 >>> 12), t (v4 >>> 20), t (v4 >>> 28), t (v4 >>> 36), b31 ]

private theorem pack51_raw_eq (v0 v1 v2 v3 v4 : BitVec 64) :
    rawPackBytes v0 v1 v2 v3 v4 (BitVec.truncate 8 (v4 >>> 44 &&& 127#64)) =
      packLimbs51ToBytes32 ⟨v0 &&& mask51, v1 &&& mask51, v2 &&& mask51, v3 &&& mask51, v4 &&& mask51⟩ := by
  have hmask : ∀ j : Fin 64, (2251799813685247#64).getLsbD j.val = decide (j.val < 51) := by decide
  have hlow : ∀ (v : BitVec 64) (k : Nat), k ≤ 43 → BitVec.truncate 8 (v >>> k) = BitVec.truncate 8 ((v &&& mask51) >>> k) := fun v k hk => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mask51, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and, hi, decide_true, Bool.true_and, hmask ⟨k + i, by omega⟩,
      show k + i < 51 by omega, Bool.and_true]
  have hcross : ∀ (a b : BitVec 64) (s w k : Nat), 1 ≤ s → s ≤ 7 → s + w = 32 → k + s = 51 →
      BitVec.truncate 8 (bvInsertBits s w (BitVec.truncate 32 (a >>> k)) (BitVec.truncate 32 b)) =
        BitVec.truncate 8 ((a &&& mask51) >>> k ||| (b &&& mask51) <<< s) := fun a b s w k hs1 hs7 hsw hks => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mask51, BitVec.truncate, BitVec.getLsbD_setWidth, ProofLib.V4.bvInsertBits_getLsbD _ _ _ _ (by omega : i < 32),
      BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      hi, decide_true, Bool.true_and, show i < 32 by omega, show i - s < 32 by omega, show i < 64 by omega,
      hmask ⟨k + i, by omega⟩, hmask ⟨i - s, by omega⟩, show i - s < 51 by omega, Bool.and_true]
    by_cases hsi : s ≤ i <;> simp [show i < s + w by omega, hsi, show ¬(i < s) ↔ s ≤ i by omega,
      show k + i < 51 ↔ ¬(s ≤ i) by omega]
  simp only [rawPackBytes, packLimbs51ToBytes32, List.cons.injEq, and_true]; refine ⟨by simpa using hlow v0 0 (by omega), ?_⟩
  repeat (first | refine ⟨?_, ?_⟩ | exact hlow _ _ (by omega) | exact hcross _ _ _ _ _ (by omega) (by omega) rfl rfl | (simp only [mask51]; bv_bits))

private theorem ptsTo_rawPack (p : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 64) :
    ptsTo p .full (packLimbs51ToBytes32 ⟨v0 &&& mask51, v1 &&& mask51, v2 &&& mask51, v3 &&& mask51, v4 &&& mask51⟩) =
      ptsToBytes p (rawPackBytes v0 v1 v2 v3 v4 (BitVec.truncate 8 (v4 >>> 44 &&& 127#64))) := by
  rw [ptsToBytes_eq _ _ (by simp [rawPackBytes]) (by simp [rawPackBytes]), pack51_raw_eq]
private theorem ptsTo_signedPack (p : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 64) (s : BitVec 8) :
    let bs := packLimbs51ToBytes32 ⟨v0 &&& mask51, v1 &&& mask51, v2 &&& mask51, v3 &&& mask51, v4 &&& mask51⟩
    ptsTo p .full (bs.take 31 ++ [(bs.getD 31 0#8) ||| (s <<< 7)]) =
      ptsToBytes p (rawPackBytes v0 v1 v2 v3 v4 (BitVec.truncate 8 (v4 >>> 44 &&& 127#64) ||| (s <<< 7))) := by
  dsimp only; rw [ptsToBytes_eq _ _ (by simp [rawPackBytes]) (by simp [rawPackBytes]), ← pack51_raw_eq v0 v1 v2 v3 v4]; rfl

/-! ## 2. ProofLib V5 External Environment, `MidProg`, & Machine Linking -/

private abbrev sretV4 (cc n : Nat) (dst : BitVec 64) (args : List (BitVec 64)) (P : Prop) (R Q : SepProp) : V4CallSpec SepProp :=
  mkV4SretSpec cc n (fun d xs => ⌜d = dst ∧ xs = args ∧ P⌝ ∗ R) (fun _ _ => Q)
private abbrev gprV4 (cc n r : Nat) (args : List (BitVec 64)) (P : Prop) (R : SepProp) (Q : List (BitVec 64) → SepProp) : V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec cc n r (fun xs => ⌜xs = args ∧ P⌝ ∗ R) (fun _ rs => Q rs)

private def toBytesV4 (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) :=
  sretV4 1 1 dst [src] (Fe51Wide fe ∧ dst.toNat + 32 ≤ 2 ^ 64 ∧ src.toNat + 40 ≤ 2 ^ 64)
    (ptsToUninit dst 32 ∗ ptsTo src dq (fe51Bytes fe)) (ptsTo dst .full (natToLeBytes 32 (fe51ToFp fe)) ∗ ptsTo src dq (fe51Bytes fe))
private def ctEq32V4 (pA pB : BitVec 64) (dA dB : Dfrac) (bsA bsB : List (BitVec 8)) :=
  gprV4 2 2 1 [pA, pB] (bsA.length = 32 ∧ bsB.length = 32 ∧ pA.toNat + 32 ≤ 2 ^ 64 ∧ pB.toNat + 32 ≤ 2 ^ 64)
    (ptsTo pA dA bsA ∗ ptsTo pB dB bsB) (fun | [r0] => ⌜r0 = if bsA == bsB then 1#64 else 0#64⌝ ∗ ptsTo pA dA bsA ∗ ptsTo pB dB bsB | _ => ⌜False⌝)
private def pow22501V4 (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) :=
  gprV4 3 2 0 [dst, src] (Fe51Wide fe ∧ dst.toNat + 80 ≤ 2 ^ 64 ∧ src.toNat + 40 ≤ 2 ^ 64) (ptsToUninit dst 80 ∗ ptsTo src dq (fe51Bytes fe))
    (fun _ => (AtomSep.sepExists fun t19 : Fe51 => AtomSep.sepExists fun t3 : Fe51 =>
      ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧ fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧ fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ ∗
      ptsTo dst .full (fe51Bytes t19) ∗ ptsTo (dst + 40#64) .full (fe51Bytes t3)) ∗ ptsTo src dq (fe51Bytes fe))
private def pow2kV4 (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) (k : Nat) :=
  sretV4 4 2 dst [src, BitVec.ofNat 64 k] (0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧ dst.toNat + 40 ≤ 2 ^ 64 ∧ src.toNat + 40 ≤ 2 ^ 64)
    (ptsToUninit dst 40 ∗ ptsTo src dq (fe51Bytes fe))
    ((AtomSep.sepExists fun out : Fe51 => ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗ ptsTo dst .full (fe51Bytes out)) ∗ ptsTo src dq (fe51Bytes fe))
private def fe51MulV4 (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :=
  sretV4 4 2 dst [pA, pB] (Fe51Wide a ∧ Fe51Wide b ∧ dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64)
    (ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b))
    ((AtomSep.sepExists fun out : Fe51 => ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗ ptsTo dst .full (fe51Bytes out)) ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b))
private def decompressV4 (dst src : BitVec 64) (dq : Dfrac) (yBs : List (BitVec 8)) :=
  sretV4 1 1 dst [src] (yBs.length = 32 ∧ dst.toNat + 168 ≤ 2 ^ 64 ∧ src.toNat + 32 ≤ 2 ^ 64)
    (ptsToUninit dst 168 ∗ ptsTo src dq yBs) (optEd51PtsTo dst (decodeEdDalek yBs) ∗ ptsTo src dq yBs)

private def montToEdSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr minusOneAtom.id | 1 => pl.symAddr fe51ToBytesSym | 2 => pl.atomAddr ctEqAtom.id
  | 3 => pl.atomAddr pow22501Atom.id | 4 => pl.symAddr fe51Pow2kSym | 5 => pl.symAddr fe51MulSym
  | 6 => pl.symAddr edwardsDecompressSym | 7 => pl.atomAddr montToEdAtom.id | _ => 0#64
private def montToEdStackOf : SymId → Nat | 1 => 0 | 2 => 64 | 3 => 1040 | 4 => 96 | 5 => 224 | 6 => 2240 | 7 => 2640 | _ => 0
private def montToEdCalls : SymId → CallConvId → V4CallSpec SepProp → Prop
  | 1, 1, sp => ∃ dst src dq fe, sp = toBytesV4 dst src dq fe
  | 2, 2, sp => ∃ pA pB dA dB bsA bsB, sp = ctEq32V4 pA pB dA dB bsA bsB
  | 3, 3, sp => ∃ dst src dq fe, sp = pow22501V4 dst src dq fe
  | 4, 4, sp => ∃ dst src dq fe k, sp = pow2kV4 dst src dq fe k
  | 5, 4, sp => ∃ dst pA pB dA dB a b, sp = fe51MulV4 dst pA pB dA dB a b
  | 6, 1, sp => ∃ dst src dq yBs, sp = decompressV4 dst src dq yBs
  | _, _, _ => False
private def montToEdExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := montToEdSymAddr pl; calls := montToEdCalls; callsInd := fun _ _ _ => False; callConvs := c25519MontToEdwards_ccTable
private def montToEdProg : ProofLib.Core.V5.MidProg :=
  ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 7
    { fn := c25519MontToEdwards_l2, cc := 0, abPred := FrameChunksAbLayout c25519MontToEdwards_hints.frameSize c25519MontToEdwards_hints.chunks }
private theorem montToEd_relocs_mem :
    ∀ r ∈ montToEdAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ montgomeryToEdwardsCallOffsets := by decide

private theorem montToEdExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hto_bytes_ok : ∀ dst src dqIn fe, AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dqIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB, AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hpow22501_ok : ∀ dst src dqIn fe, AbiCallOk onExit (pl.atomAddr pow22501Atom.id) ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k, AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b, AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdecomp_ok : ∀ dst src dqIn yBs, AbiCallOk onExit (pl.symAddr edwardsDecompressSym) ctx (decompressSpec dst src dqIn yBs)) :
    Arm64ExtSound onExit ctx (montToEdExt pl) montToEdStackOf .sysv := by
  intro s cId c sig sp hCall hLk hSig
  dsimp only [montToEdExt, c25519MontToEdwards_ccTable, c25519MontToEdwards_ccEntries] at hLk
  match s, cId with
  | 1, 1 => rcases hCall with ⟨dst, src, dq, fe, rfl⟩; cases hLk; refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => by
      dsimp only [toBytesV4, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, readCallConvArgs, fe51ToBytesSpec]
      refine pure_sepConj_elim_left fun ⟨hd, hxs, hr⟩ => ?_; injection hxs with h0; exact pure_sepConj_intro_left ⟨hd, h0, hr⟩ (Entails.refl _)) (fun _ _ => Entails.refl _) (hto_bytes_ok dst src dq fe)
  | 2, 2 => rcases hCall with ⟨pA, pB, dA, dB, bsA, bsB, rfl⟩; cases hLk; refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => by
      dsimp only [ctEq32V4, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, readCallConvArgs, subtleCtEq32Spec]
      refine pure_sepConj_elim_left fun ⟨hxs, hr⟩ => ?_; injection hxs with h0 ht; injection ht with h1; exact pure_sepConj_intro_left ⟨h0, h1, hr⟩ (Entails.refl _)) (fun _ _ => Entails.refl _) (hct_eq_ok pA pB dA dB bsA bsB)
  | 3, 3 => rcases hCall with ⟨dst, src, dq, fe, rfl⟩; cases hLk; refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => by
      dsimp only [pow22501V4, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, readCallConvArgs, fe51Pow22501Spec]
      refine pure_sepConj_elim_left fun ⟨hxs, hr⟩ => ?_; injection hxs with h0 ht; injection ht with h1; exact pure_sepConj_intro_left ⟨h0, h1, hr⟩ (Entails.refl _)) (fun _ _ => Entails.refl _) (hpow22501_ok dst src dq fe)
  | 4, 4 => rcases hCall with ⟨dst, src, dq, fe, k, rfl⟩; cases hLk; refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => by
      dsimp only [pow2kV4, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, readCallConvArgs, fe51Pow2kSpec]
      refine pure_sepConj_elim_left fun ⟨hd, hxs, hr⟩ => ?_; injection hxs with h0 ht; injection ht with h1; have h1' : rb.x1 = BitVec.ofNat 64 k := h1
      exact pure_sepConj_intro_left ⟨hd, h0, by rw [h1']; apply BitVec.eq_of_toNat_eq; simp, hr⟩ (Entails.refl _)) (fun _ _ => Entails.refl _) (hpow2k_ok dst src dq fe k)
  | 5, 4 => rcases hCall with ⟨dst, pA, pB, dA, dB, a, b, rfl⟩; cases hLk; refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => by
      dsimp only [fe51MulV4, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, readCallConvArgs, fe51MulSpec]
      refine pure_sepConj_elim_left fun ⟨hd, hxs, hr⟩ => ?_; injection hxs with h0 ht; injection ht with h1; exact pure_sepConj_intro_left ⟨hd, h0, h1, hr⟩ (Entails.refl _)) (fun _ _ => Entails.refl _) (hmul_ok dst pA pB dA dB a b)
  | 6, 1 => rcases hCall with ⟨dst, src, dq, yBs, rfl⟩; cases hLk; refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => by
      dsimp only [decompressV4, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, readCallConvArgs, decompressSpec]
      refine pure_sepConj_elim_left fun ⟨hd, hxs, hr⟩ => ?_; injection hxs with h0; exact pure_sepConj_intro_left ⟨hd, h0, hr⟩ (Entails.refl _)) (fun _ _ => Entails.refl _) (hdecomp_ok dst src dq yBs)

private theorem montToEdProgLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded montToEdAtom pl)
    (hven : ∀ off ∈ montgomeryToEdwardsCallOffsets, pl.veneerAt montToEdAtom.id off = none)
    (hExt : Arm64ExtSound onExit ctx (montToEdExt pl) montToEdStackOf .sysv) :
    Arm64ProgLinked onExit ctx montToEdProg (montToEdExt pl) montToEdStackOf .sysv := by
  have hVenL : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded montToEdAtom pl :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp) (Entails.trans (sepConj_mono_right ctx
      (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (montToEd_relocs_mem r hr hk))) (AtomSep.sepConj_elim_right ctx _))
  refine ProofLib.Arm64.V5.arm64ProgLinked_add (ProofLib.Arm64.V5.arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hEnv => ?_
  refine c25519MontToEdwards_lowerSoundWith onExit pl ctx envCtx 2240 (fun d => montToEdStackOf d.sym) hcode hVenL (by decide) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [c25519MontToEdwards_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only at hLk hSig hCall ⊢; refine ⟨rfl, ?_⟩
      simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hEnv _ _ calleeCc sig spec hLk hSig hCall)
  · intro desc hMem
    simp only [c25519MontToEdwards_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl; rw [hSym]
    simp only [montToEdExt, montToEdSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_ofNat, BitVec.add_zero]; rfl

/-! ## 3. Tier-0 `MidProg` Verification & Public `AbiCallOk` Theorem -/

private abbrev montToEdBlkCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (outPtr uPtr : BitVec 64) (dqU : Dfrac) (uBytes : List (BitVec 8)) (sign : BitVec 8) : ProofLib.Core.V5.MidBlockCtx arm64V4Arch .erased where
  prog := montToEdProg; ext := montToEdExt pl; cfg := {}; onExit := fun o _ => onExit o; fn := c25519MontToEdwards_l2; ab := ab
  post := fun _ => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519MontToEdwards_l2.allocas ab ∗
    optEd51PtsTo outPtr (montToEdwardsPure uBytes (sign.toNat &&& 1)) ∗ ptsTo uPtr dqU uBytes)

private theorem montToEd_block4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {outPtr uPtr x1 : BitVec 64} {dqU : Dfrac} {uBytes : List (BitVec 8)} {sign : BitVec 8} {yFe : Fe51} {F : SepProp}
    (hab : (ab 0).toNat + 304 ≤ 2 ^ 64) (houtBnd : outPtr.toNat + 168 ≤ 2 ^ 64) (hsign : BitVec.truncate 8 x1 = sign)
    (heqM1 : (decodeU255 uBytes % p25519 == p25519 - 1) = false) (hyT : Fe51Tight yFe)
    (hyFp : fe51ToFp yFe = fpMul (fpSub (decodeU255 uBytes % p25519) 1) (fpInv (fpAdd (decodeU255 uBytes % p25519) 1)))
    (hReclaim : (F ∗ ptsToUninit (ab 0 + 176#64) 40) ⊢ |==> ptsToUninit (ab 0) 304) :
    let yW := fe51WeakReduce yFe.l0 yFe.l1 yFe.l2 yFe.l3 yFe.l4
    (ptsToUninit (ab 0 + 176#64) 40 ∗ ptsToUninit outPtr 168 ∗ ptsTo uPtr dqU uBytes ∗ F) ⊢
      (montToEdBlkCtx onExit pl ab outPtr uPtr dqU uBytes sign).wpBlk 4
        [.int .w64 yW.l4, .int .w64 (ab 0 + 176#64), .int .w64 yFe.l2, .int .w64 yW.l1, .int .w64 yFe.l1, .int .w64 yW.l0,
         .int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x1)), .int .w64 (ab 0 + 304#64), .int .w64 yFe.l3, .int .w64 19#64] := by
  intro yW; prog_enter; prog_steps_block 1
  obtain ⟨yq, hyq⟩ : ∃ x, fe51Quot yW = x := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ x, yW.l0 + yq * 19#64 = x := ⟨_, rfl⟩; obtain ⟨w1, hw1⟩ : ∃ x, yW.l1 + (w0 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ x, yW.l2 + (w1 >>> 51) = x := ⟨_, rfl⟩; obtain ⟨w3, hw3⟩ : ∃ x, yW.l3 + (w2 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ x, yW.l4 + (w3 >>> 51) = x := ⟨_, rfl⟩
  have hyW2 : (yFe.l2 &&& 2251799813685247#64) + yFe.l1 >>> 51 = yW.l2 := rfl
  have hyW3 : (yFe.l3 &&& 2251799813685247#64) + yFe.l2 >>> 51 = yW.l3 := rfl
  have hyqe : (yW.l4 + (yW.l3 + (yW.l2 + (yW.l1 + (yW.l0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51 = yq := by rw [← hyq]; rfl
  have hyqz : BitVec.zeroExtend 64 (BitVec.truncate 32 yq) = yq := by rw [← hyq]; exact ushr51_zext_trunc32 _
  simp only [hyW2, hyW3, hyqe, hyqz, hw0, hw1, hw2, hw3, hw4]
  prog_alloca_split (ab 0 + 176#64) into [4, 2, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps
  have ⟨hb12, hb19, hb25⟩ := trunc8_insert_3 (w1 >>> 45) (w2 >>> 50) (w3 >>> 47) w2 w3 w4
  have hb31 : BitVec.truncate 8 (BitVec.truncate 32 (w4 >>> 44 &&& 127#64) ||| BitVec.truncate 32 x1 <<< 7) =
      BitVec.truncate 8 (w4 >>> 44 &&& 127#64) ||| (sign <<< 7) := by rw [← hsign]; bv_bits
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w16, ptsTo_encodeLE_w32, BitVec.add_assoc, BitVec.reduceAdd, hb12, hb19, hb25, hb31]
  have hyPack : packLimbs51ToBytes32 ⟨w0 &&& mask51, w1 &&& mask51, w2 &&& mask51, w3 &&& mask51, w4 &&& mask51⟩ = natToLeBytes 32 (fe51ToFp yFe) := by
    rw [← hw4, ← hw3, ← hw2, ← hw1, ← hw0, ← hyq]; exact fe51ToBytesPure_eq_natToLeBytes hyT.toWide
  let signedY := (natToLeBytes 32 (fe51ToFp yFe)).take 31 ++ [((natToLeBytes 32 (fe51ToFp yFe)).getD 31 0#8) ||| (sign <<< 7)]
  refine Entails.trans (?_ : _ ⊢ ptsTo (ab 0 + 176#64) .full signedY ∗ ptsToUninit (ab 0 + 208#64) 8 ∗ ptsToUninit outPtr 168 ∗ ptsTo uPtr dqU uBytes ∗ F) ?_
  · dsimp only [signedY]; rw [← hyPack, ptsTo_signedPack]; dsimp only [ptsToBytes, rawPackBytes]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hsLen : signedY.length = 32 := by simp [signedY, natToLeBytes]
  prog_ext_call! (⟨outPtr, ab 0 + 176#64, .full, signedY, rfl⟩ : (montToEdExt pl).calls 6 1 (decompressV4 outPtr (ab 0 + 176#64) .full signedY)) => _
  · exact ⟨rfl, rfl, hsLen, houtBnd, stack_bound hab (by omega)⟩
  prog_steps
  rw [show decodeEdDalek signedY = montToEdwardsPure uBytes (sign.toNat &&& 1) by
    dsimp only [signedY]; rw [hyFp]; exact decodeEdDalek_packSigned_eq uBytes sign heqM1]
  refine reclaim_ptsTo (ab 0 + 176#64) hsLen (by sep_perm) ?_
  refine Entails.trans (by rw [← uninit_join (ab 0) 176 32 8 (by omega)]; sep_perm : _ ⊢
    (F ∗ ptsToUninit (ab 0 + 176#64) 40) ∗ (optEd51PtsTo outPtr (montToEdwardsPure uBytes (sign.toNat &&& 1)) ∗ ptsTo uPtr dqU uBytes)) ?_
  refine Entails.trans (sepConj_mono_left _ hReclaim) (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
  rw [show c25519MontToEdwards_l2.allocas = [{ size := 304, align := 16 }] from rfl]
  dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux, AtomSep.IPM.instIpmLogicAtomSep]
  exact Entails.trans (pure_sepConj_intro_left hab (Entails.refl _)) (by sep_perm)

private theorem montToEd_block3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {outPtr uPtr x1 : BitVec 64} {dqU : Dfrac} {uBytes : List (BitVec 8)} {sign : BitVec 8} {uFe : Fe51}
    (hab : (ab 0).toNat + 304 ≤ 2 ^ 64) (huLen : uBytes.length = 32) (houtBnd : outPtr.toNat + 168 ≤ 2 ^ 64)
    (hsign : BitVec.truncate 8 x1 = sign) (huFe : fe51FromBytes uBytes = uFe) (heqM1 : (decodeU255 uBytes % p25519 == p25519 - 1) = false) :
    (ptsToUninit (ab 0) 176 ∗ ptsTo (ab 0 + 176#64) .full (natToLeBytes 32 (fe51ToFp uFe)) ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
     ptsTo (ab 0 + 224#64) .full (natToLeBytes 32 (fe51ToFp fe51MinusOne)) ∗ ptsToUninit (ab 0 + 256#64) 48 ∗ ptsToUninit outPtr 168 ∗ ptsTo uPtr dqU uBytes) ⊢
      (montToEdBlkCtx onExit pl ab outPtr uPtr dqU uBytes sign).wpBlk 3
        [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x1)),
         .int .w64 uFe.l1, .int .w64 uFe.l0, .int .w64 uFe.l2, .int .w64 uFe.l3, .int .w64 uFe.l4, .int .w64 (ab 0 + 304#64)] := by
  prog_enter; prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 40, 8, 8, 8, 8, 8, 16, 16, 8, 8]; prog_steps_block
  refine reclaim_ptsTo (ab 0 + 176#64) (by simp [natToLeBytes] : (natToLeBytes 32 (fe51ToFp uFe)).length = 32) (by sep_perm) ?_
  refine reclaim_ptsTo (ab 0 + 224#64) (by simp [natToLeBytes] : (natToLeBytes 32 (fe51ToFp fe51MinusOne)).length = 32) (by sep_perm) ?_
  refine Entails.trans (?_ : _ ⊢ ptsToUninit (ab 0 + 224#64) 80 ∗ ptsTo (ab 0 + 88#64) .full (fe51Bytes (fe51Add uFe fe51One)) ∗
    ptsTo (ab 0 + 8#64) .full (fe51Bytes (fe51Sub uFe fe51One)) ∗ ptsToUninit (ab 0 + 176#64) 48 ∗ ptsToUninit (ab 0 + 48#64) 40 ∗
    ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 8 ∗ ptsToUninit (ab 0 + 168#64) 8 ∗
    ptsToUninit (ab 0) 8 ∗ ptsToUninit outPtr 168 ∗ ptsTo uPtr dqU uBytes) ?_
  · rw [← uninit_join (ab 0) 224 32 48 (by omega), ← uninit_join (ab 0) 176 32 16 (by omega), ← fe51Sub_one_eq uFe,
      ptsTo_fe51Bytes_eq (ab 0 + 8#64), ptsTo_fe51Bytes_eq (ab 0 + 88#64)]
    simp only [fe51PtsTo, ptsToU64, Val.encodeLE, fe51Add, fe51One, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have huTight : Fe51Tight uFe := by rw [← huFe]; exact fe51FromBytes_tight uBytes
  have ⟨huP1W, huP1Fp⟩ := fe51Add_wide_of_tight huTight fe51One_tight
  have ⟨huM1T, huM1Fp⟩ := fe51Sub_props huTight.toWide fe51One_tight.toWide
  prog_ext_call! (⟨ab 0 + 224#64, ab 0 + 88#64, .full, fe51Add uFe fe51One, rfl⟩ :
    (montToEdExt pl).calls 3 3 (pow22501V4 (ab 0 + 224#64) (ab 0 + 88#64) .full (fe51Add uFe fe51One))) => _
  · exact ⟨rfl, huP1W, stack_bound hab (by omega), stack_bound hab (by omega)⟩
  rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun t19 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun t3 => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨ht19T, ht3T, ht19Fp, ht3Fp⟩ => ?_
  rw [ptsTo_fe51_u128_eq (ab 0 + 224#64), ptsTo_fe51_u128_eq (ab 0 + 224#64 + 40#64)]
  simp only [ptsToU128, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split (ab 0 + 176#64) into [16, 16, 8, 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  refine Entails.trans (?_ : _ ⊢ ptsTo (ab 0 + 224#64) .full (fe51Bytes t19) ∗ ptsTo (ab 0 + 128#64) .full (fe51Bytes t19) ∗
    ptsTo (ab 0 + 176#64) .full (fe51Bytes t3) ∗ ptsTo (ab 0 + 264#64) .full (fe51Bytes t3) ∗
    ptsTo (ab 0 + 88#64) .full (fe51Bytes (fe51Add uFe fe51One)) ∗ ptsTo (ab 0 + 8#64) .full (fe51Bytes (fe51Sub uFe fe51One)) ∗
    ptsToUninit (ab 0 + 48#64) 40 ∗ ptsToUninit (ab 0 + 216#64) 8 ∗ ptsToUninit (ab 0 + 168#64) 8 ∗
    ptsToUninit (ab 0) 8 ∗ ptsToUninit outPtr 168 ∗ ptsTo uPtr dqU uBytes) ?_
  · rw [ptsTo_fe51_u128_eq (ab 0 + 128#64), ptsTo_fe51_u128_eq (ab 0 + 176#64),
      ptsTo_fe51_u128_eq (ab 0 + 224#64), ptsTo_fe51_u128_eq (ab 0 + 264#64)]
    simp only [ptsToU128, ptsToU64, Val.encodeLE, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reclaim_ptsTo (ab 0 + 224#64) (length_fe51Bytes t19) (Entails.refl _) ?_
  prog_ext_call! (⟨ab 0 + 224#64, ab 0 + 128#64, .full, t19, 5, rfl⟩ :
    (montToEdExt pl).calls 4 4 (pow2kV4 (ab 0 + 224#64) (ab 0 + 128#64) .full t19 5)) => _
  · exact ⟨rfl, rfl, by omega, by omega, ht19T.toWide, stack_bound hab (by omega), stack_bound hab (by omega)⟩
  refine elim_ex_pure fun t19_32 ⟨ht19_32T, ht19_32Fp⟩ => ?_; prog_steps_block
  prog_ext_call! (⟨ab 0 + 48#64, ab 0 + 224#64, ab 0 + 176#64, .full, .full, t19_32, t3, rfl⟩ :
    (montToEdExt pl).calls 5 4 (fe51MulV4 (ab 0 + 48#64) (ab 0 + 224#64) (ab 0 + 176#64) .full .full t19_32 t3)) => _
  · exact ⟨rfl, rfl, ht19_32T.toWide, ht3T.toWide, stack_bound hab (by omega), stack_bound hab (by omega), stack_bound hab (by omega)⟩
  refine elim_ex_pure fun invUPlus1 ⟨hinvT, hinvFp⟩ => ?_; prog_steps_block
  refine reclaim_ptsTo (ab 0 + 224#64) (length_fe51Bytes t19_32) (by sep_perm) ?_
  refine reclaim_ptsTo (ab 0 + 176#64) (length_fe51Bytes t3) (by sep_perm) ?_
  prog_ext_call! (⟨ab 0 + 224#64, ab 0 + 8#64, ab 0 + 48#64, .full, .full, fe51Sub uFe fe51One, invUPlus1, rfl⟩ :
    (montToEdExt pl).calls 5 4 (fe51MulV4 (ab 0 + 224#64) (ab 0 + 8#64) (ab 0 + 48#64) .full .full (fe51Sub uFe fe51One) invUPlus1)) => _
  · exact ⟨rfl, rfl, huM1T.toWide, hinvT.toWide, stack_bound hab (by omega), stack_bound hab (by omega), stack_bound hab (by omega)⟩
  refine elim_ex_pure fun yFe ⟨hyT, hyFp⟩ => ?_
  rw [ptsTo_fe51Bytes_eq (ab 0 + 224#64)]; simp only [fe51PtsTo, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block 12
  have hyFpFinal : fe51ToFp yFe = fpMul (fpSub (decodeU255 uBytes % p25519) 1) (fpInv (fpAdd (decodeU255 uBytes % p25519) 1)) := by
    have huFp : fe51ToFp uFe = decodeU255 uBytes % p25519 := by rw [← huFe, fe51ToFp_fe51FromBytes huLen, decodeU255, List.take_of_length_le (by omega)]
    rw [hyFp, huM1Fp, hinvFp, ht19_32Fp, ht19Fp, ht3Fp, MontgomeryDefs.fpInv_of_pow22501, huP1Fp, fe51ToFp_one, huFp]
  let F := ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (fe51Bytes (fe51Sub uFe fe51One)) ∗
    ptsTo (ab 0 + 48#64) .full (fe51Bytes invUPlus1) ∗ ptsTo (ab 0 + 88#64) .full (fe51Bytes (fe51Add uFe fe51One)) ∗
    ptsTo (ab 0 + 128#64) .full (fe51Bytes t19) ∗ ptsToUninit (ab 0 + 168#64) 8 ∗ ptsToUninit (ab 0 + 216#64) 8 ∗
    ptsTo (ab 0 + 224#64) .full (fe51Bytes yFe) ∗ ptsTo (ab 0 + 264#64) .full (fe51Bytes t3)
  rw [ushr51_zext_trunc32]
  refine Entails.trans (?_ : _ ⊢ _ ∗ _ ∗ _ ∗ F) (montToEd_block4_ok hab houtBnd hsign heqM1 hyT hyFpFinal ?_)
  · dsimp only [F]; rw [ptsTo_fe51Bytes_eq (ab 0 + 224#64)]; simp only [fe51PtsTo, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  · dsimp only [F]; have := length_fe51Bytes (fe51Sub uFe fe51One); have := length_fe51Bytes invUPlus1
    have := length_fe51Bytes (fe51Add uFe fe51One); have := length_fe51Bytes t19; have := length_fe51Bytes yFe; have := length_fe51Bytes t3; prog_reclaim

private def montToEdV4Spec (outPtr uPtr : BitVec 64) (dqU : Dfrac) (uBytes : List (BitVec 8)) (sign : BitVec 8) : V4CallSpec SepProp where
  cc := 0
  pre := fun | [.int .w64 x8, .int .w64 x0, .int .w64 x1] =>
                 ⌜x8 = outPtr ∧ x0 = uPtr ∧ x1.truncate 8 = sign ∧ uBytes.length = 32 ∧
                  outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 168 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 168 ∗ ptsTo uPtr dqU uBytes
             | _ => ⌜False⌝
  post := fun _ _ => optEd51PtsTo outPtr (montToEdwardsPure uBytes (sign.toNat &&& 1)) ∗ ptsTo uPtr dqU uBytes

/-- `0-sorry` `AbiCallOk` contract for `MontgomeryPoint::to_edwards`. -/
theorem montgomery_to_edwards_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl)
    (hven : ∀ off ∈ montgomeryToEdwardsCallOffsets,
      pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id off = none)
    (hto_bytes_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dqIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdecomp_ok : ∀ dst src dqIn yBs,
      AbiCallOk onExit (pl.symAddr edwardsDecompressSym) ctx (decompressSpec dst src dqIn yBs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id)
      ctx (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign) := by
  have hLink := montToEdProgLinked hcode hven (montToEdExtSound hto_bytes_ok hct_eq_ok hpow22501_ok hpow2k_ok hmul_ok hdecomp_ok)
  have hSig : callConvToCallSig? c25519MontToEdwards_cc 2640 .sysv = some (AtomSep.ABI.V2.CallSig.sret 2 2640 .sysv) := rfl
  have hV4 := ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_ctx (tp := 0#64) (sym := 7) (ccId := 0) (spec := montToEdV4Spec outPtr uPtr dqU uBytes sign) hLink rfl hSig ?_
  · refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.refl _) hV4
    dsimp only [montgomeryToEdwardsSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, montToEdV4Spec, readCallConvArgs, c25519MontToEdwards_cc]; exact Entails.refl _
  · intro args; dsimp only [montToEdV4Spec]; split
    · next x8 x0 x1 =>
        refine Entails.trans (sepConj_mono_left _ (Entails.trans hro (roData_fe51MinusOne pl))) ?_
        rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hroBnd⟩ => ?_
        rw [AtomSep.sepConj_comm (ptsTo _ _ _), AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx8, hx0, hsign, huLen, _, houtBnd, _⟩ => ?_
        subst hx8 hx0; prog_inline; intro ab _; prog_enter
        iterate 5 (prog_steps_block 2; simp only [decodeLE_w64_slice])
        prog_steps_block 1
        obtain ⟨uFe, huFe⟩ : ∃ x, fe51FromBytes uBytes = x := ⟨_, rfl⟩; obtain ⟨q, hq⟩ : ∃ x, fe51Quot uFe = x := ⟨_, rfl⟩
        obtain ⟨v0, hv0⟩ : ∃ x, uFe.l0 + q * 19#64 = x := ⟨_, rfl⟩; obtain ⟨v1, hv1⟩ : ∃ x, uFe.l1 + (v0 >>> 51) = x := ⟨_, rfl⟩
        obtain ⟨v2, hv2⟩ : ∃ x, uFe.l2 + (v1 >>> 51) = x := ⟨_, rfl⟩; obtain ⟨v3, hv3⟩ : ∃ x, uFe.l3 + (v2 >>> 51) = x := ⟨_, rfl⟩
        obtain ⟨v4, hv4⟩ : ∃ x, uFe.l4 + (v3 >>> 51) = x := ⟨_, rfl⟩
        have hl0 : AsmCore.word64OfBytesLE uBytes 0 &&& 2251799813685247#64 = uFe.l0 := by rw [← huFe]; rfl
        have hl1 : AsmCore.word64OfBytesLE uBytes 6 >>> 3 &&& 2251799813685247#64 = uFe.l1 := by rw [← huFe]; rfl
        have hl2 : AsmCore.word64OfBytesLE uBytes 12 >>> 6 &&& 2251799813685247#64 = uFe.l2 := by rw [← huFe]; rfl
        have hl3 : AsmCore.word64OfBytesLE uBytes 19 >>> 1 &&& 2251799813685247#64 = uFe.l3 := by rw [← huFe]; rfl
        have hl4 : AsmCore.word64OfBytesLE uBytes 24 >>> 12 &&& 2251799813685247#64 = uFe.l4 := by rw [← huFe]; rfl
        have hqe : (uFe.l4 + ((uFe.l3 + ((uFe.l2 + ((uFe.l1 + ((uFe.l0 + 19#64) >>> 51)) >>> 51)) >>> 51)) >>> 51)) >>> 51 = q := by rw [← hq]; rfl
        have hqz : BitVec.zeroExtend 64 (BitVec.truncate 32 q) = q := by rw [← hq]; exact ushr51_zext_trunc32 _
        simp only [hl0, hl1, hl2, hl3, hl4, hqe, hqz, hv0, hv1, hv2, hv3]
        prog_alloca_split (ab 0) into [176, 32, 16, 32, 48]
        prog_alloca_split (ab 0 + 176#64) into [2, 1, 1, 4, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps
        simp only [hv4, ptsTo_encodeLE_w8, ptsTo_encodeLE_w16, ptsTo_encodeLE_w32, BitVec.add_assoc, BitVec.reduceAdd]
        have huPack : packLimbs51ToBytes32 ⟨v0 &&& mask51, v1 &&& mask51, v2 &&& mask51, v3 &&& mask51, v4 &&& mask51⟩ = natToLeBytes 32 (fe51ToFp uFe) := by
          rw [← hv4, ← hv3, ← hv2, ← hv1, ← hv0, ← hq, ← huFe]; exact uBytes_canon_eq
        refine Entails.trans (?_ : _ ⊢ ⌜(ab 0).toNat + 304 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 176#64) .full (natToLeBytes 32 (fe51ToFp uFe)) ∗
          ptsToUninit x8 168 ∗ ptsTo x0 dqU uBytes ∗ ptsTo (pl.atomAddr minusOneAtom.id) .discarded (fe51Bytes fe51MinusOne) ∗
          ptsToUninit (ab 0) 176 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗ ptsToUninit (ab 0 + 224#64) 32 ∗ ptsToUninit (ab 0 + 256#64) 48) ?_
        · rw [← huPack, ptsTo_rawPack]; dsimp only [ptsToBytes, rawPackBytes]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
        refine pure_sepConj_elim_left fun hab => ?_
        prog_ext_call! (⟨ab 0 + 224#64, pl.atomAddr minusOneAtom.id, .discarded, fe51MinusOne, rfl⟩ :
          (montToEdExt pl).calls 1 1 (toBytesV4 (ab 0 + 224#64) (pl.atomAddr minusOneAtom.id) .discarded fe51MinusOne)) => _
        · exact ⟨rfl, rfl, fe51MinusOne_tight.toWide, stack_bound hab (by omega), by dsimp only [minusOneAtom]; omega⟩
        prog_steps_block
        prog_ext_call! (⟨ab 0 + 176#64, ab 0 + 224#64, .full, .full, natToLeBytes 32 (fe51ToFp uFe), natToLeBytes 32 (fe51ToFp fe51MinusOne), rfl⟩ :
          (montToEdExt pl).calls 2 2 (ctEq32V4 (ab 0 + 176#64) (ab 0 + 224#64) .full .full
            (natToLeBytes 32 (fe51ToFp uFe)) (natToLeBytes 32 (fe51ToFp fe51MinusOne)))) => r0
        · exact ⟨rfl, by simp [natToLeBytes], by simp [natToLeBytes], stack_bound hab (by omega), stack_bound hab (by omega)⟩
        refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = if (natToLeBytes 32 (fe51ToFp uFe) == natToLeBytes 32 (fe51ToFp fe51MinusOne)) then 1#64 else 0#64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hr0 => ?_
        rw [← huFe, ct_eq_minus_one_eq uBytes huLen] at hr0
        cases heqM1 : (decodeU255 uBytes % p25519 == p25519 - 1)
        · simp only [heqM1, Bool.false_eq_true, ↓reduceIte] at hr0; subst hr0; prog_steps_block 2
          exact Entails.trans (by sep_cancel) (montToEd_block3_ok hab huLen houtBnd hsign huFe heqM1)
        · simp only [heqM1, ↓reduceIte] at hr0; subst hr0; prog_steps
          rw [montToEdwardsPure_of_eq_neg_one uBytes (sign.toNat &&& 1) heqM1]; dsimp only [optEd51PtsTo, ptsToU64]
          have : (natToLeBytes 32 (fe51ToFp uFe)).length = 32 := by simp [natToLeBytes]
          have : (natToLeBytes 32 (fe51ToFp fe51MinusOne)).length = 32 := by simp [natToLeBytes]
          prog_reclaim; sep_cancel
    · exact Entails.trans (by sep_perm : (ctx ∗ ⌜False⌝) ⊢ (⌜False⌝ ∗ ctx)) (pure_sepConj_elim_left False.elim)

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards
