/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.ABI.FrameAuto
public import ProofLib.Core.Pure.Bytes
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import

import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5CoreVerifyIsCanonicalDecomp

/-!
# Relational Dalek Contracts & `PublicKey::is_canonical` Verification (`Protocol.CoreVerify1`)

Re-exports the relational `Curve25519/Top.lean` `AbiSpec`s (`[EXTDEPS-CONTRACT-FIX-4]`) and proves
`0-sorry` layout-generic `AbiCallOk` contracts for `PublicKey::is_canonical` (`P011`,
`publicKeyIsCanonicalAtom`, `59` instructions) via ProofLib V5
(`GeneratedLean.VDec.ProtoV5CoreVerifyIsCanonicalDecomp`) with the `8192`-byte `is_torsion_free`
stack budget (`[CRYPTO-STACK-FIX]`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ptsTo ptsToU64 ptsToUninit CodeAtomLoaded ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (
  p25519 edOrderL leBytesToNat natToLeBytes
  EdPoint edZero edBasepoint edAdd edNeg edSmul encodeEd fpInv recoverXEven
)
open CryptoGames.LibsignalSession (PublicKey)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  montgomeryToEdwardsSym edwardsIsTorsionFreeSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (montLiftEd)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
  publicKeyIsCanonicalSpec_frameX16 publicKeyIsCanonicalSpec_frameX30
)

export LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  MontToEdRelOutOwn montToEdRelCallSpec edIsTorsionFreeRelCallSpec
  edCompressRelCallSpec edNegRelCallSpec
)
export LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  edDsmbRelCallSpec scalarModVecCallSpec scalarWideVecCallSpec
)
export LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  montToEdRelCallSpec_frameX16 montToEdRelCallSpec_frameX30
  edIsTorsionFreeRelCallSpec_frameX16 edIsTorsionFreeRelCallSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  edCompressRelCallSpec_frameX16 edCompressRelCallSpec_frameX30
  edNegRelCallSpec_frameX16 edNegRelCallSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  edDsmbRelCallSpec_frameX16 edDsmbRelCallSpec_frameX30
  scalarModVecCallSpec_frameX16 scalarModVecCallSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  scalarWideVecCallSpec_frameX16 scalarWideVecCallSpec_frameX30
)

attribute [local irreducible] fpInv recoverXEven edSmul

/-! ## 1. Relational `curve25519-dalek` Contracts (`[EXTDEPS-CONTRACT-FIX-4]`) -/

/-- Mangled symbol for `<libsignal_core::curve::PublicKey>::is_canonical`. -/
@[expose] def publicKeyIsCanonicalSym : String :=
  "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical"

/-- Alias for `DefsSpecsHkdf.publicKeyIsCanonicalSpec` (`stackNeed := 400 + 8192`). -/
abbrev publicKeyIsCanonicalSpec8k := publicKeyIsCanonicalSpec

#derive_abi_frames publicKeyIsCanonicalSpec8k

/-! ## 2. Pure Byte & Canonicality Arithmetic (`< p25519`) -/

private theorem leBytesToNat_cons_eq (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNat (b :: bs) = b.toNat + 256 * leBytesToNat bs := by
  unfold leBytesToNat
  change leBytesToNat bs * 256 + b.toNat = b.toNat + 256 * leBytesToNat bs; omega

private theorem leBytesToNat_append_eq :
    ∀ (xs ys : List (BitVec 8)),
      leBytesToNat (xs ++ ys) = leBytesToNat xs + 256 ^ xs.length * leBytesToNat ys
  | [], _ => by simp [leBytesToNat]
  | x :: xs, ys => by
    simp only [List.cons_append, List.length_cons, leBytesToNat_cons_eq,
      leBytesToNat_append_eq xs ys, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc (256 : Nat), Nat.mul_comm 256 (256 ^ xs.length),
        Nat.mul_assoc, Nat.add_assoc]

private theorem leBytesToNat_lt_pow :
    ∀ (xs : List (BitVec 8)), leBytesToNat xs < 256 ^ xs.length
  | [] => by simp [leBytesToNat]
  | x :: xs => by
    rw [leBytesToNat_cons_eq, List.length_cons, Nat.pow_succ]
    have hx := x.isLt; have ih := leBytesToNat_lt_pow xs; omega

private theorem leBytesToNat_eq_all_ff_iff :
    ∀ (n : Nat) (xs : List (BitVec 8)), xs.length = n →
      (leBytesToNat xs = 256 ^ n - 1 ↔ xs = List.replicate n 0xff#8)
  | 0, xs, hlen => by
    have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil; simp [leBytesToNat]
  | n + 1, [], hlen => by simp at hlen
  | n + 1, x :: xs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [leBytesToNat_cons_eq, List.replicate_succ, List.cons.injEq, Nat.pow_succ]
    have hx_lt : x.toNat < 256 := x.isLt
    have hxs_lt : leBytesToNat xs < 256 ^ n := by simpa [hlen] using leBytesToNat_lt_pow xs
    have hpow_pos : 1 ≤ 256 ^ n := Nat.one_le_pow n 256 (by decide)
    constructor
    · intro heq
      exact ⟨BitVec.eq_of_toNat_eq (show x.toNat = 255 by omega),
             (leBytesToNat_eq_all_ff_iff n xs hlen).mp (by omega)⟩
    · rintro ⟨rfl, rfl⟩
      have hxs_max := (leBytesToNat_eq_all_ff_iff n (List.replicate n 0xff#8)
        List.length_replicate).mpr rfl
      change (255 : Nat) + 256 * leBytesToNat (List.replicate n 0xff#8) = 256 ^ n * 256 - 1; omega

private theorem p25519_decomp :
    p25519 = 237 + 256 * (256 ^ 30 - 1) + 256 ^ 31 * 127 := by unfold p25519; decide

private theorem bv8_forall_of_fin16 (P : BitVec 8 → Prop)
    (h : ∀ hi lo : Fin 16, P (BitVec.ofNat 8 (16 * hi.val + lo.val))) (b : BitVec 8) : P b := by
  have hlt := b.isLt
  have hb : BitVec.ofNat 8 b.toNat = b :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
  have h1 := h ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩
  dsimp only at h1; rwa [Nat.div_add_mod, hb] at h1

private theorem bv8_msb_mask_iff : ∀ b : BitVec 8,
    ((BitVec.zeroExtend 64 (BitVec.signExtend 32 b) &&& 2147483648#64) != 0#64) =
      decide (128 ≤ b.toNat) :=
  bv8_forall_of_fin16 _ (by decide)

private theorem bv8_sext32_eq_7f_iff : ∀ b : BitVec 8, b.toNat < 128 →
    (BitVec.signExtend 32 b == 127#32) = decide (b.toNat = 127) :=
  bv8_forall_of_fin16 _ (by decide)

private theorem bv8_zext32_ult_237 : ∀ b : BitVec 8,
    (BitVec.zeroExtend 32 b).ult 237#32 = decide (b.toNat < 237) :=
  bv8_forall_of_fin16 _ (by decide)

private theorem bs32_val_decomp {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytesToNat bs =
      (bs[0]'(by omega)).toNat +
      256 * leBytesToNat ((bs.drop 1).take 30) +
      256 ^ 31 * (bs[31]'(by omega)).toNat := by
  set b0 := bs[0]'(by omega)
  set mid := (bs.drop 1).take 30
  set b31 := bs[31]'(by omega)
  have hmid_len : mid.length = 30 := by simp [mid, hbs]
  have hbs_eq : bs = [b0] ++ mid ++ [b31] := by
    refine List.ext_getElem (by simp [hmid_len, hbs]) fun i hi1 hi2 => ?_
    by_cases h0 : i = 0
    · subst h0; rfl
    · by_cases h31 : i = 31
      · subst h31
        rw [List.getElem_append_right (by simp [hmid_len])]; simp [hmid_len, b31]
      · have him : i - 1 < mid.length := by omega
        have hstep : ([b0] ++ (mid ++ [b31]))[i]'(by simp [hmid_len]; omega) =
            (mid ++ [b31])[i - 1]'(by simp [hmid_len]; omega) := by
          cases i with | zero => contradiction | succ _ => rfl
        simp only [List.append_assoc] at *
        rw [List.getElem_append_left him] at hstep
        rw [hstep]; simp only [mid, List.getElem_take, List.getElem_drop]; congr 1; omega
  conv_lhs => rw [hbs_eq]
  rw [leBytesToNat_append_eq, leBytesToNat_append_eq]
  simp only [List.length_append, List.length_singleton, hmid_len, leBytesToNat_cons_eq,
    show leBytesToNat [] = 0 from rfl]; omega

private theorem canonical_ge_of_msb {bs : List (BitVec 8)} (hbs : bs.length = 32)
    (hmsb : (BitVec.zeroExtend 64 (BitVec.signExtend 32 (bs[31]'(by omega))) &&&
      2147483648#64 != 0#64) = true) :
    p25519 ≤ leBytesToNat bs := by
  rw [bv8_msb_mask_iff, decide_eq_true_eq] at hmsb
  rw [bs32_val_decomp hbs, p25519_decomp]; omega

private theorem canonical_lt_of_lo {bs : List (BitVec 8)} (hbs : bs.length = 32)
    (hmsb : ¬(BitVec.zeroExtend 64 (BitVec.signExtend 32 (bs[31]'(by omega))) &&&
      2147483648#64 != 0#64) = true)
    (hlo : (BitVec.zeroExtend 32 (bs[0]'(by omega))).ult 237#32 = true) :
    leBytesToNat bs < p25519 := by
  rw [bv8_msb_mask_iff, decide_eq_true_eq] at hmsb
  rw [bv8_zext32_ult_237, decide_eq_true_eq] at hlo
  have hmid_lt : leBytesToNat ((bs.drop 1).take 30) < 256 ^ 30 := by
    simpa [hbs] using leBytesToNat_lt_pow ((bs.drop 1).take 30)
  rw [bs32_val_decomp hbs, p25519_decomp]; omega

private theorem word64_all_ff_iff {xs : List (BitVec 8)} (h : xs.length = 8) :
    Arm64.word64OfBytesLE xs 0 = 0xffffffffffffffff#64 ↔ xs = List.replicate 8 0xff#8 := by
  constructor
  · intro hw
    have h1 := congrArg Arm64.leBytes64 hw
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := xs) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (by omega)] at h1; exact h1
  · rintro rfl; rfl

private theorem allOnes64_getLsbD :
    ∀ i : Fin 64, (0xffffffffffffffff#64).getLsbD i.val = true := by decide

private theorem bv64_and_allOnes {a b : BitVec 64} (h : a &&& b = 0xffffffffffffffff#64) :
    a = 0xffffffffffffffff#64 ∧ b = 0xffffffffffffffff#64 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have h1 := congrArg (fun x => x.getLsbD i) h
    rw [BitVec.getLsbD_and, allOnes64_getLsbD ⟨i, hi⟩, Bool.and_eq_true] at h1
    rw [allOnes64_getLsbD ⟨i, hi⟩]; exact h1.1
  · have h1 := congrArg (fun x => x.getLsbD i) h
    rw [BitVec.getLsbD_and, allOnes64_getLsbD ⟨i, hi⟩, Bool.and_eq_true] at h1
    rw [allOnes64_getLsbD ⟨i, hi⟩]; exact h1.2

private theorem mid30_all_ff_iff {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    (Arm64.word64OfBytesLE (List.take 8 (List.drop 1 bs)) 0 &&&
     Arm64.word64OfBytesLE (List.take 8 (List.drop 9 bs)) 0 &&&
     (Arm64.word64OfBytesLE (List.take 8 (List.drop 17 bs)) 0 &&&
      Arm64.word64OfBytesLE (List.take 8 (List.drop 23 bs)) 0) = 0xffffffffffffffff#64) ↔
    (bs.drop 1).take 30 = List.replicate 30 0xff#8 := by
  set w1 := Arm64.word64OfBytesLE (List.take 8 (List.drop 1 bs)) 0
  set w2 := Arm64.word64OfBytesLE (List.take 8 (List.drop 9 bs)) 0
  set w3 := Arm64.word64OfBytesLE (List.take 8 (List.drop 17 bs)) 0
  set w4 := Arm64.word64OfBytesLE (List.take 8 (List.drop 23 bs)) 0
  have hand : (w1 &&& w2 &&& (w3 &&& w4) = 0xffffffffffffffff#64) ↔
      (w1 = 0xffffffffffffffff#64 ∧ w2 = 0xffffffffffffffff#64 ∧
       w3 = 0xffffffffffffffff#64 ∧ w4 = 0xffffffffffffffff#64) := by
    constructor
    · intro h
      rcases bv64_and_allOnes h with ⟨h12, h34⟩
      rcases bv64_and_allOnes h12 with ⟨h1, h2⟩
      rcases bv64_and_allOnes h34 with ⟨h3, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]; rfl
  rw [hand]
  have hl1 : (List.take 8 (List.drop 1 bs)).length = 8 := by simp [hbs]
  have hl2 : (List.take 8 (List.drop 9 bs)).length = 8 := by simp [hbs]
  have hl3 : (List.take 8 (List.drop 17 bs)).length = 8 := by simp [hbs]
  have hl4 : (List.take 8 (List.drop 23 bs)).length = 8 := by simp [hbs]
  rw [word64_all_ff_iff hl1, word64_all_ff_iff hl2, word64_all_ff_iff hl3, word64_all_ff_iff hl4]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hi_len : ((bs.drop 1).take 30).length = 30 := by simp [hbs]
    refine List.ext_getElem (by simp [hbs]) fun i hi1 hi2 => ?_
    have hi30 : i < 30 := by rw [hi_len] at hi1; exact hi1
    simp only [List.getElem_replicate, List.getElem_take, List.getElem_drop]
    have get_slice (off : Nat) (ho : off + 8 ≤ 32)
        (hs : List.take 8 (List.drop off bs) = List.replicate 8 0xff#8)
        (k : Nat) (hk : k < 8) : bs[off + k]'(by omega) = 0xff#8 := by
      have hlen_s : (List.take 8 (List.drop off bs)).length = 8 := by simp [hbs]; omega
      have h := List.getElem_of_eq hs (hk.trans_eq hlen_s.symm)
      rw [List.getElem_replicate] at h; simpa using h
    by_cases hc1 : i < 8
    · exact get_slice 1 (by decide) h1 i hc1
    · by_cases hc2 : i < 16
      · simpa [show 9 + (i - 8) = 1 + i by omega] using get_slice 9 (by decide) h2 (i - 8) (by omega)
      · by_cases hc3 : i < 24
        · simpa [show 17 + (i - 16) = 1 + i by omega] using
            get_slice 17 (by decide) h3 (i - 16) (by omega)
        · simpa [show 23 + (i - 22) = 1 + i by omega] using
            get_slice 23 (by decide) h4 (i - 22) (by omega)
  · intro hmid
    have slice_of_mid (off : Nat) (ho1 : 1 ≤ off) (ho2 : off + 8 ≤ 31) :
        List.take 8 (List.drop off bs) = List.replicate 8 0xff#8 := by
      have hlen_s : (List.take 8 (List.drop off bs)).length = 8 := by simp [hbs]; omega
      refine List.ext_getElem (by simp [hlen_s]) fun k hk1 hk2 => ?_
      have hk8 : k < 8 := by rw [hlen_s] at hk1; exact hk1
      have hlen_m : ((bs.drop 1).take 30).length = 30 := by simp [hbs]
      have hm := List.getElem_of_eq hmid (show off - 1 + k < ((bs.drop 1).take 30).length by omega)
      rw [List.getElem_replicate] at hm
      simp only [List.getElem_take, List.getElem_drop] at hm
      simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
      simpa [show 1 + (off - 1 + k) = off + k by omega] using hm
    exact ⟨slice_of_mid 1 (by decide) (by decide), slice_of_mid 9 (by decide) (by decide),
           slice_of_mid 17 (by decide) (by decide), slice_of_mid 23 (by decide) (by decide)⟩

private theorem canonical_select_eq {bs : List (BitVec 8)} (hbs : bs.length = 32)
    (hmsb : ¬(BitVec.zeroExtend 64 (BitVec.signExtend 32 (bs[31]'(by omega))) &&&
      2147483648#64 != 0#64) = true)
    (hlo : ¬(BitVec.zeroExtend 32 (bs[0]'(by omega))).ult 237#32 = true) :
    let m :=
      (Arm64.word64OfBytesLE (List.take 8 (List.drop 1 bs)) 0 &&&
       Arm64.word64OfBytesLE (List.take 8 (List.drop 9 bs)) 0) &&&
      (Arm64.word64OfBytesLE (List.take 8 (List.drop 17 bs)) 0 &&&
       Arm64.word64OfBytesLE (List.take 8 (List.drop 23 bs)) 0)
    (if (if (BitVec.signExtend 32 (bs[31]'(by omega)) == 127#32) = true then
          (m + 1#64 == 0#64) else false) = true
     then 0#32 else 1#32) =
    (if decide (leBytesToNat bs < p25519) = true then 1#32 else 0#32) := by
  intro m
  rw [bv8_msb_mask_iff, decide_eq_true_eq] at hmsb
  rw [bv8_zext32_ult_237, decide_eq_true_eq] at hlo
  have hb0_lt : (bs[0]'(by omega)).toNat < 256 := (bs[0]'(by omega)).isLt
  have hmid_len : ((bs.drop 1).take 30).length = 30 := by simp [hbs]
  have hmid_lt : leBytesToNat ((bs.drop 1).take 30) < 256 ^ 30 := by
    simpa [hbs] using leBytesToNat_lt_pow ((bs.drop 1).take 30)
  have hcan : (leBytesToNat bs < p25519) ↔
      ¬((bs[31]'(by omega)).toNat = 127 ∧ m = 0xffffffffffffffff#64) := by
    rw [mid30_all_ff_iff hbs, ← leBytesToNat_eq_all_ff_iff 30 ((bs.drop 1).take 30) hmid_len,
        bs32_val_decomp hbs, p25519_decomp]; omega
  have hm_add : (m + 1#64 == 0#64) = decide (m = 0xffffffffffffffff#64) := by
    by_cases hm : m = 0xffffffffffffffff#64
    · rw [hm]; rfl
    · simp only [hm, decide_false, beq_eq_false_iff_ne]
      intro hc; apply hm
      have hsub := congrArg (· - 1#64) hc
      simpa [BitVec.add_sub_cancel] using hsub
  rw [bv8_sext32_eq_7f_iff (bs[31]'(by omega)) (by omega), hm_add]
  by_cases h127 : (bs[31]'(by omega)).toNat = 127
  · by_cases hm : m = 0xffffffffffffffff#64
    · have hnot : ¬(leBytesToNat bs < p25519) := fun h => (hcan.mp h) ⟨h127, hm⟩
      simp [h127, hm, hnot]
    · have hyes : leBytesToNat bs < p25519 := hcan.mpr (fun ⟨_, h⟩ => hm h)
      simp [h127, hm, hyes]
  · have hyes : leBytesToNat bs < p25519 := hcan.mpr (fun ⟨h, _⟩ => h127 h)
    simp [h127, hyes]

/-! ## 3. Frame Chunking & `ccmn` Step Helpers -/

theorem leBytes128_pair32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs := by
  have h0 : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h1 : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]
  rw [h0, h1, List.take_append_drop]

theorem readSlice_pair32 {bs : List (BitVec 8)} (off : Nat) (h : off + 32 ≤ bs.length) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 16) =
    (bs.drop off).take 32 := by
  unfold AtomSep.Pure.readSlice; exact leBytes128_pair32 (by simp; omega)

theorem readSlice_16 {bs : List (BitVec 8)} (off : Nat) (h : off + 16 ≤ bs.length) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) =
    (bs.drop off).take 16 := by
  unfold AtomSep.Pure.readSlice
  have hlen : ((bs.drop off).take 16).length = 16 := by simp; omega
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]

theorem ptsTo_merge_at (p : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (hn1 : bs1.length = n) (hbnd : p.toNat + (n + bs2.length) ≤ 2 ^ 64) :
    (ptsTo p dq bs1 ∗ ptsTo (p + BitVec.ofNat 64 n) dq bs2) = ptsTo p dq (bs1 ++ bs2) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs1) (bs2 := bs2) (by omega)
  rw [hn1] at h; exact h.symm

/-! ## 4. ProofLib V5 Linking & `PublicKey::is_canonical` Proof (`0-sorry`) -/

section V5Proof

open ProofLib.V4 (Val MemW SymId V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch aapcs64CallConv aapcs64Sret)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_seam_fnSpecAt mkV4SretSpec wpProgOps_call_ext_sret wpProgOps_call_ext_gpr1
)
open GeneratedLean.VDec.ProtoV5CoreVerifyIsCanonicalDecomp (
  protoCoreVerifyIsCanonical_cc protoCoreVerifyIsCanonical_ccTable
  protoCoreVerifyIsCanonical_hints protoCoreVerifyIsCanonical_l2
  protoCoreVerifyIsCanonical_lowerSoundWith
)

private def montV4Spec (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (uPtr sretPtr : BitVec 64) (u : List.Vector (BitVec 8) 32) : V4CallSpec SepProp :=
  mkV4SretSpec 1 2
    (fun sret xs =>
      ⌜xs = [uPtr, 0#64] ∧ sret = sretPtr ∧
        uPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 168 ≤ 2 ^ 64⌝ ∗
      ptsTo uPtr .full u.toList ∗ ptsToUninit sretPtr 168)
    (fun _ _ =>
      ptsTo uPtr .full u.toList ∗ MontToEdRelOutOwn Rep sretPtr (montLiftEd u 0#8))

private def tfV4Spec (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (ptPtr : BitVec 64) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs =>
      ⌜xs = [ptPtr] ∧ Rep pt P ∧ ptPtr.toNat % 8 = 0 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo ptPtr .full pt.toList)
    (fun _ rs =>
      ⌜match rs with
       | [r0] => BitVec.truncate 32 r0 = if (edSmul edOrderL P == edZero) = true then 1#32 else 0#32
       | _ => False⌝ ∗
      ptsTo ptPtr .full pt.toList)

private def isCanonExt (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (u : List.Vector (BitVec 8) 32) : Arm64EnvCtx :=
  { symAddr := fun s =>
      if s == 0 then pl.symAddr montgomeryToEdwardsSym
      else if s == 1 then pl.symAddr edwardsIsTorsionFreeSym
      else pl.atomAddr publicKeyIsCanonicalAtom.id
    calls := fun s c sp =>
      (s = 0 ∧ c = 1 ∧ ∃ uPtr sretPtr, sp = montV4Spec Rep uPtr sretPtr u) ∨
      (s = 1 ∧ c = 2 ∧ ∃ ptPtr pt P, sp = tfV4Spec Rep ptPtr pt P)
    callsInd := fun _ _ _ => False
    callConvs := protoCoreVerifyIsCanonical_ccTable }

private def isCanonStackOf (s : SymId) : Nat :=
  if s == 0 then 4096 else if s == 1 then 8192 else 400 + 8192

private def isCanonProg : MidProg :=
  MidProg.add MidProg.empty 2
    { fn := protoCoreVerifyIsCanonical_l2
      cc := 0
      abPred := FrameChunksAbLayout protoCoreVerifyIsCanonical_hints.frameSize
        protoCoreVerifyIsCanonical_hints.chunks }

private theorem isCanonExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (u : List.Vector (BitVec 8) 32)
    (hmont : ∀ uPtr sretPtr dqU u sign,
      AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
        (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (htf : ∀ ptPtr dqPt pt P,
      AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx
        (edIsTorsionFreeRelCallSpec Rep 8192 ptPtr dqPt pt P)) :
    Arm64ExtSound onExit ctx (isCanonExt pl Rep u) isCanonStackOf .sysv := by
  intro s cId cc sig sp hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, uPtr, sretPtr, rfl⟩ | ⟨rfl, rfl, ptPtr, pt, P, rfl⟩
  · have hccEq : cc = aapcs64Sret 2 := by
      have : protoCoreVerifyIsCanonical_ccTable.lookup 1 = some (aapcs64Sret 2) := by decide
      rw [show (isCanonExt pl Rep u).callConvs = protoCoreVerifyIsCanonical_ccTable from rfl, this] at hCc
      exact Option.some.inj hCc.symm
    subst hccEq
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (hmont uPtr sretPtr .full u 0#8)
    · dsimp only [montV4Spec, mkV4SretSpec, montToEdRelCallSpec, ProofLib.Arm64.V4.readCallConvArgs,
        aapcs64Sret, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Bridges.matchGprList,
        List.map]
      refine AtomSep.pure_sepConj_elim_left fun h => ?_
      rcases h with ⟨hxs, hsret, hu, hal, hsr⟩
      injection hxs with hx0 hxs1
      injection hxs1 with hx1 _
      change rb.x0 = uPtr at hx0; change rb.x1 = 0#64 at hx1; change rb.x8 = sretPtr at hsret
      refine AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)
      exact ⟨hx0, by rw [hx1]; rfl, by decide, hsret, hu, hal, hsr⟩
    · dsimp only [montV4Spec, mkV4SretSpec, montToEdRelCallSpec, ProofLib.Arm64.V4.readCallConvArgs,
        ProofLib.Arm64.V4.readCallConvRets, aapcs64Sret, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
        ProofLib.Arm64.V4.Bridges.matchGprList, List.map]
      exact AtomSep.Entails.refl _
  · have hccEq : cc = aapcs64CallConv 1 1 0 0 false := by
      have : protoCoreVerifyIsCanonical_ccTable.lookup 2 = some (aapcs64CallConv 1 1 0 0 false) := by decide
      rw [show (isCanonExt pl Rep u).callConvs = protoCoreVerifyIsCanonical_ccTable from rfl, this] at hCc
      exact Option.some.inj hCc.symm
    subst hccEq
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (htf ptPtr .full pt P)
    · dsimp only [tfV4Spec, mkV4GprSpec, edIsTorsionFreeRelCallSpec, ProofLib.Arm64.V4.readCallConvArgs,
        aapcs64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
        ProofLib.Arm64.V4.Bridges.matchGprList, List.map]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, hrep, hal, hbnd⟩ => ?_
      injection hxs with hx0 _
      change rb.x0 = ptPtr at hx0
      exact AtomSep.pure_sepConj_intro_left ⟨hx0, hrep, hal, hbnd⟩ (AtomSep.Entails.refl _)
    · dsimp only [tfV4Spec, mkV4GprSpec, edIsTorsionFreeRelCallSpec, ProofLib.Arm64.V4.readCallConvArgs,
        ProofLib.Arm64.V4.readCallConvRets, aapcs64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs,
        ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Bridges.matchGprList, List.map]
      exact AtomSep.Entails.refl _

private theorem isCanonLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (u : List.Vector (BitVec 8) 32)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded publicKeyIsCanonicalAtom pl)
    (hmont : ∀ uPtr sretPtr dqU u sign,
      AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
        (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (htf : ∀ ptPtr dqPt pt P,
      AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx
        (edIsTorsionFreeRelCallSpec Rep 8192 ptPtr dqPt pt P)) :
    Arm64ProgLinked onExit ctx isCanonProg (isCanonExt pl Rep u) isCanonStackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (isCanonExtSound u hmont htf))
    (cc := protoCoreVerifyIsCanonical_cc)
    (show protoCoreVerifyIsCanonical_ccTable.lookup 0 = some protoCoreVerifyIsCanonical_cc by decide) ?_
  intro envCtx hSym hInd hConv hCalls
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded publicKeyIsCanonicalAtom pl :=
    AtomSep.Entails.trans (by sep_cancel)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers publicKeyIsCanonicalAtom.id))
  refine protoCoreVerifyIsCanonical_lowerSoundWith onExit pl ctx envCtx 8192
    (fun d => isCanonStackOf d.sym) hcode hven (by decide) ?_
  intro desc calleeCc sig spec hMem hCc hSig hCall
  simp only [protoCoreVerifyIsCanonical_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · refine ⟨rfl, ?_⟩
    change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.resolveTarget (.sym montgomeryToEdwardsSym false) 0) _
    rw [show pl.resolveTarget (.sym montgomeryToEdwardsSym false) 0 = pl.symAddr montgomeryToEdwardsSym
      by simp [LinkPlacement.resolveTarget]]
    exact hCalls 0 1 calleeCc sig spec hCc hSig hCall
  · refine ⟨rfl, ?_⟩
    change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.resolveTarget (.sym edwardsIsTorsionFreeSym false) 0) _
    rw [show pl.resolveTarget (.sym edwardsIsTorsionFreeSym false) 0 = pl.symAddr edwardsIsTorsionFreeSym
      by simp [LinkPlacement.resolveTarget]]
    exact hCalls 1 2 calleeCc sig spec hCc hSig hCall

private theorem ab0_align16 {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout protoCoreVerifyIsCanonical_hints.frameSize
      protoCoreVerifyIsCanonical_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hab with ⟨entrySp, hsp, rfl⟩
  change (entrySp + 0xfffffffffffffe70#64).toNat % 16 = 0
  bv_omega

private theorem ab0_frame_bounds {a : BitVec 64} (hal : a.toNat % 16 = 0) (hbnd : a.toNat + 368 ≤ 2 ^ 64) :
    a.toNat + 32 ≤ 2 ^ 64 ∧
    (a + 40#64).toNat % 8 = 0 ∧ (a + 40#64).toNat + 168 ≤ 2 ^ 64 ∧
    (a + 40#64) + 8#64 = a + 48#64 ∧ (a + 48#64).toNat + 160 ≤ 2 ^ 64 ∧
    (a + 208#64).toNat % 8 = 0 ∧ (a + 208#64).toNat + 160 ≤ 2 ^ 64 := by
  exact ⟨by omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem ptsTo_split2_16 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo p dq bs = (ptsTo p dq (bs.take 16) ∗ ptsTo (p + 16#64) dq (bs.drop 16)) := by
  have h1 : (bs.take 16).length = 16 := by simp [hlen]
  have h2 : (bs.drop 16).length = 16 := by simp [hlen]
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16) (bs2 := bs.drop 16) (by omega)
  rw [List.take_append_drop, h1] at h; exact h

private theorem encodeLE_decodeLE_w128_slice {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 bs))) = bs := by
  have htake : List.take MemW.w128.bytes (List.drop 0 bs) = bs := by
    rw [List.drop_zero]; exact List.take_of_length_le (by simp [MemW.bytes, h])
  rw [htake]; exact ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [MemW.bytes, h])

private theorem ptsTo_split10_16_at (base : BitVec 64) (off : Nat) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 160) (hbnd : (base + BitVec.ofNat 64 off).toNat + 160 ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 off) dq bs =
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop 0).take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) dq ((bs.drop 16).take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 32)) dq ((bs.drop 32).take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 48)) dq ((bs.drop 48).take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 64)) dq ((bs.drop 64).take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 80)) dq ((bs.drop 80).take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 96)) dq ((bs.drop 96).take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 112)) dq ((bs.drop 112).take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 128)) dq ((bs.drop 128).take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 144)) dq ((bs.drop 144).take 16)) := by
  have hstep (k : Nat) (hk : k ≤ 128) :
      ptsTo (base + BitVec.ofNat 64 (off + k)) dq (bs.drop k) =
        (ptsTo (base + BitVec.ofNat 64 (off + k)) dq ((bs.drop k).take 16) ∗
         ptsTo (base + BitVec.ofNat 64 (off + (k + 16))) dq (bs.drop (k + 16))) := by
    have h1 : (bs.drop k).take 16 ++ bs.drop (k + 16) = bs.drop k := by
      rw [← List.drop_drop]; exact List.take_append_drop 16 (bs.drop k)
    have hl : ((bs.drop k).take 16).length = 16 := by simp [hlen]; omega
    have ha : (base + BitVec.ofNat 64 (off + k)) + 16#64 = base + BitVec.ofNat 64 (off + (k + 16)) := by
      rw [BitVec.add_assoc]; congr 1; rw [← Nat.add_assoc]; exact (BitVec.ofNat_add (off + k) 16).symm
    have hto : (base + BitVec.ofNat 64 (off + k)).toNat = (base + BitVec.ofNat 64 off).toNat + k := by
      have hadd : base + BitVec.ofNat 64 (off + k) = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k := by
        rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off k
      rw [hadd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h := ptsTo_append (addr := base + BitVec.ofNat 64 (off + k)) (dq := dq)
      (bs1 := (bs.drop k).take 16) (bs2 := bs.drop (k + 16)) (by simp [hlen]; omega)
    rw [h1, hl, ha] at h; exact h
  have h9 : bs.drop 144 = (bs.drop 144).take 16 := (List.take_of_length_le (by simp [hlen])).symm
  have h0 := hstep 0 (by decide)
  rw [Nat.add_zero, List.drop_zero] at h0
  rw [h0, hstep 16 (by decide), hstep 32 (by decide), hstep 48 (by decide), hstep 64 (by decide),
      hstep 80 (by decide), hstep 96 (by decide), hstep 112 (by decide), hstep 128 (by decide), ← h9]
  rfl

private theorem ptsToUninit_split10_16_at (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 160 =
      (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 48)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 64)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 80)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 96)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 112)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 128)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 144)) 16) := by
  have hstep (k rem : Nat) (hrem : 16 ≤ rem) (hrem_le : rem ≤ 160) :
      ptsToUninit (base + BitVec.ofNat 64 (off + k)) rem =
        (ptsToUninit (base + BitVec.ofNat 64 (off + k)) 16 ∗
         ptsToUninit (base + BitVec.ofNat 64 (off + (k + 16))) (rem - 16)) := by
    have ha : (base + BitVec.ofNat 64 (off + k)) + 16#64 = base + BitVec.ofNat 64 (off + (k + 16)) := by
      rw [BitVec.add_assoc]; congr 1; rw [← Nat.add_assoc]; exact (BitVec.ofNat_add (off + k) 16).symm
    have h := AtomSep.ptsToUninit_add (addr := base + BitVec.ofNat 64 (off + k)) (m := 16) (n := rem - 16)
      (by omega)
    rw [show 16 + (rem - 16) = rem by omega, ha] at h; exact h
  have h0 := hstep 0 160 (by decide) (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, hstep 16 144 (by decide) (by decide), hstep 32 128 (by decide) (by decide),
      hstep 48 112 (by decide) (by decide), hstep 64 96 (by decide) (by decide),
      hstep 80 80 (by decide) (by decide), hstep 96 64 (by decide) (by decide),
      hstep 112 48 (by decide) (by decide), hstep 128 32 (by decide) (by decide)]

private theorem isCanon_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey)
    (xs : List (BitVec 64)) (_hLen : xs.length = 1) :
    (ctx ∗ ⌜xs = [pkPtr] ∧ pkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ PublicKeyAt pkPtr dq pk) ⊢
      wpProgCall arm64V4Arch .erased isCanonProg (isCanonExt pl Rep pk.bytes) { tlsBase := 0#64 }
        (fun o _ => onExit o) 2 0 (xs.map (Val.int .w64))
        (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun rs =>
          ⌜match rs with
           | [r0] => BitVec.truncate 32 r0 =
               if publicKeyIsCanonicalPure pk = true then 1#32 else 0#32
           | _ => False⌝ ∗ PublicKeyAt pkPtr dq pk) := by
  refine AtomSep.Entails.trans
    (Q := ⌜xs = [pkPtr] ∧ pkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ PublicKeyAt pkPtr dq pk) (by sep_cancel) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, hpkBnd⟩ => ?_
  subst hxs
  dsimp only [PublicKeyAt]
  refine AtomSep.pure_sepConj_elim_left fun _hpk32 => ?_
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  prog_inline
  intro ab hab
  dsimp only [List.map]
  have habAl : (ab 0).toNat % 16 = 0 := ab0_align16 hab
  prog_alloca_split (ab 0) into [16, 16, 8, 168, 160]
  refine AtomSep.Entails.trans (by rw [AtomSep.sepConj_left_comm]; exact AtomSep.Entails.refl _) ?_
  refine AtomSep.pure_sepConj_elim_left fun habBnd => ?_
  obtain ⟨hab0_32, hab40_al, hab40_bnd, hab48_eq, hab48_bnd, hab208_al, hab208_bnd⟩ :=
    ab0_frame_bounds habAl habBnd
  have hpk16_0 : (pk.bytes.toList.take 16).length = 16 := by simp [hpk_len]
  have hpk16_1 : (pk.bytes.toList.drop 16).length = 16 := by simp [hpk_len]
  conv_lhs => rw [ptsTo_split2_16 pkPtr dq hpk_len]
  wp_erased_enter_l2
  prog_steps_block
  rw [encodeLE_decodeLE_w128_slice hpk16_0, encodeLE_decodeLE_w128_slice hpk16_1]
  have hmerge_ab0 : (ptsTo (ab 0 + 16#64) .full (pk.bytes.toList.drop 16) ∗
      ptsTo (ab 0) .full (pk.bytes.toList.take 16)) = ptsTo (ab 0) .full pk.bytes.toList := by
    rw [AtomSep.sepConj_comm, ← ptsTo_split2_16 (ab 0) .full hpk_len]
  rw [← ptsTo_split2_16 pkPtr dq hpk_len]
  have hMontExt : (isCanonExt pl Rep pk.bytes).calls 0 1 (montV4Spec Rep (ab 0) (ab 0 + 40#64) pk.bytes) :=
    Or.inl ⟨rfl, rfl, ab 0, ab 0 + 40#64, rfl⟩
  refine wpProgOps_call_ext_sret (P := isCanonProg) (ext := isCanonExt pl Rep pk.bytes)
    (F := ptsTo pkPtr dq pk.bytes.toList ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 208#64) 160)
    (sretPtr := ab 0 + 40#64) (xs := [ab 0, 0#64])
    rfl hMontExt rfl rfl ?_ ?_
  · conv_rhs => rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hab0_32, hab40_al, hab40_bnd⟩ ?_
    rw [← AtomSep.sepConj_assoc, hmerge_ab0]; sep_perm
  unfold publicKeyIsCanonicalPure
  cases hlift : montLiftEd pk.bytes 0#8 with
  | none =>
    dsimp only [MontToEdRelOutOwn, ptsToU64]
    prog_steps_block; prog_branch_true; wp_erased_enter_l2; prog_steps_block; prog_reclaim
    · simp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact AtomSep.pure_sepConj_intro_left rfl (AtomSep.pure_sepConj_intro_left hpkBnd (by sep_perm))
  | some P =>
    dsimp only [MontToEdRelOutOwn, ptsToU64]
    refine AtomSep.Entails.trans (Q := (∃ₛ v : List.Vector (BitVec 8) 160,
      ⌜Rep v P⌝ ∗ ptsTo ((ab 0 + 40#64) + 8#64) .full v.toList) ∗
      ptsTo (ab 0) .full pk.bytes.toList ∗ ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 1#64) ∗
      ptsTo pkPtr dq pk.bytes.toList ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
      ptsToUninit (ab 0 + 208#64) 160) (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun pt => ?_
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun hrep => ?_
    have hpt_len : pt.toList.length = 160 := pt.toList_length
    rw [hab48_eq]
    prog_steps_block; prog_branch_false; prog_enter
    have huninit208 := ptsToUninit_split10_16_at (ab 0) 208
    have hsplit48 := ptsTo_split10_16_at (ab 0) 48 .full hpt_len hab48_bnd
    have hsplit208 := ptsTo_split10_16_at (ab 0) 208 .full hpt_len hab208_bnd
    simp only [Nat.reduceAdd] at huninit208 hsplit48 hsplit208
    rw [huninit208, hsplit48]
    have hpt16_0 : ((pt.toList.drop 0).take 16).length = 16 := by simp [hpt_len]
    have hpt16_1 : ((pt.toList.drop 16).take 16).length = 16 := by simp [hpt_len]
    have hpt16_2 : ((pt.toList.drop 32).take 16).length = 16 := by simp [hpt_len]
    have hpt16_3 : ((pt.toList.drop 48).take 16).length = 16 := by simp [hpt_len]
    have hpt16_4 : ((pt.toList.drop 64).take 16).length = 16 := by simp [hpt_len]
    have hpt16_5 : ((pt.toList.drop 80).take 16).length = 16 := by simp [hpt_len]
    have hpt16_6 : ((pt.toList.drop 96).take 16).length = 16 := by simp [hpt_len]
    have hpt16_7 : ((pt.toList.drop 112).take 16).length = 16 := by simp [hpt_len]
    have hpt16_8 : ((pt.toList.drop 128).take 16).length = 16 := by simp [hpt_len]
    have hpt16_9 : ((pt.toList.drop 144).take 16).length = 16 := by simp [hpt_len]
    prog_steps_block
    rw [encodeLE_decodeLE_w128_slice hpt16_0, encodeLE_decodeLE_w128_slice hpt16_1,
        encodeLE_decodeLE_w128_slice hpt16_2, encodeLE_decodeLE_w128_slice hpt16_3,
        encodeLE_decodeLE_w128_slice hpt16_4, encodeLE_decodeLE_w128_slice hpt16_5,
        encodeLE_decodeLE_w128_slice hpt16_6, encodeLE_decodeLE_w128_slice hpt16_7,
        encodeLE_decodeLE_w128_slice hpt16_8, encodeLE_decodeLE_w128_slice hpt16_9,
        ← hsplit48]
    have hTfExt : (isCanonExt pl Rep pk.bytes).calls 1 2 (tfV4Spec Rep (ab 0 + 208#64) pt P) :=
      Or.inr ⟨rfl, rfl, ab 0 + 208#64, pt, P, rfl⟩
    refine wpProgOps_call_ext_gpr1 (P := isCanonProg) (ext := isCanonExt pl Rep pk.bytes)
      (F := ptsTo (ab 0 + 48#64) .full pt.toList ∗
        ptsTo (ab 0) .full pk.bytes.toList ∗ ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 1#64) ∗
        ptsTo pkPtr dq pk.bytes.toList ∗ ptsToUninit (ab 0 + 32#64) 8)
      (xs := [ab 0 + 208#64])
      rfl hTfExt rfl rfl ?_ ?_
    · conv_rhs => rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_intro_left ⟨rfl, hrep, hab208_al, hab208_bnd⟩ ?_
      rw [hsplit208]; sep_perm
    intro r0
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun htf_ret => ?_
    dsimp only at htf_ret
    prog_steps_block
    by_cases hed : (edSmul edOrderL P == edZero) = true
    · simp only [hed, ↓reduceIte] at htf_ret
      have hne0 : (BitVec.truncate 32 r0 == 0#32) = false := by rw [htf_ret]; rfl
      prog_branch_false
      wp_erased_enter_l2
      prog_steps_block
      prog_branch
      · rename_i hmsb
        wp_erased_enter_l2
        prog_steps_block
        prog_reclaim
        · simp only [ProofLib.Arm64.V4.Bridges.matchGprList, hed, Bool.true_and]
          refine AtomSep.pure_sepConj_intro_left ?_ (AtomSep.pure_sepConj_intro_left hpkBnd (by sep_perm))
          have hge : p25519 ≤ leBytesToNat pk.bytes.toList := canonical_ge_of_msb hpk_len hmsb
          have hnot : ¬(leBytesToNat pk.bytes.toList < p25519) := by omega
          simp [hnot]
      · rename_i hmsb
        wp_erased_enter_l2
        prog_steps_block
        prog_branch
        · rename_i hlo
          wp_erased_enter_l2
          prog_steps_block
          prog_reclaim
          · simp only [ProofLib.Arm64.V4.Bridges.matchGprList, hed, Bool.true_and]
            refine AtomSep.pure_sepConj_intro_left ?_ (AtomSep.pure_sepConj_intro_left hpkBnd (by sep_perm))
            have hlt : leBytesToNat pk.bytes.toList < p25519 := canonical_lt_of_lo hpk_len hmsb hlo
            simp [hlt]
        · rename_i hlo
          wp_erased_enter_l2
          prog_steps 8
          simp only [ProofLib.V4.Val.decodeLE, MemW.bytes]
          set w1 := AsmCore.word64OfBytesLE (List.take 8 (List.drop 1 pk.bytes.toList)) 0
          set w2 := AsmCore.word64OfBytesLE (List.take 8 (List.drop 9 pk.bytes.toList)) 0
          set w3 := AsmCore.word64OfBytesLE (List.take 8 (List.drop 17 pk.bytes.toList)) 0
          set w4 := AsmCore.word64OfBytesLE (List.take 8 (List.drop 23 pk.bytes.toList)) 0
          prog_steps_block
          wp_erased_enter_l2
          prog_steps_block
          prog_reclaim
          · dsimp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred,
              ProofLib.V4.Val.asInt, ProofLib.V4.Val.asBool, ProofLib.V4.Val.ty, ProofLib.V4.argAt,
              ProofLib.V4.W.bits, ProofLib.Arm64.V4.Bridges.matchGprList]
            simp only [hed, Bool.true_and]
            refine AtomSep.pure_sepConj_intro_left ?_ (AtomSep.pure_sepConj_intro_left hpkBnd (by sep_perm))
            have hsel := canonical_select_eq hpk_len hmsb hlo
            dsimp only at hsel
            rw [← hsel]
            cases (BitVec.signExtend 32 (pk.bytes.toList[31]'(by omega)) == 127#32) <;>
              cases ((w1 &&& w2 &&& (w3 &&& w4)) + 1#64 == 0#64) <;> rfl
    · have hedF : (edSmul edOrderL P == edZero) = false := Bool.eq_false_iff.mpr hed
      simp only [hedF, Bool.false_eq_true, ↓reduceIte] at htf_ret
      prog_branch_true
      wp_erased_enter_l2
      prog_steps_block
      prog_reclaim
      · simp only [ProofLib.Arm64.V4.Bridges.matchGprList, hedF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact AtomSep.pure_sepConj_intro_left htf_ret (AtomSep.pure_sepConj_intro_left hpkBnd (by sep_perm))

end V5Proof

/-- `publicKeyIsCanonicalAtom` (`PublicKey::is_canonical`) satisfies `publicKeyIsCanonicalSpec8k`
(`0-sorry`). -/
theorem public_key_is_canonical_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded publicKeyIsCanonicalAtom pl)
    (hmont : ∀ uPtr sretPtr dqU u sign,
      AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
        (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (htf : ∀ ptPtr dqPt pt P,
      AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx
        (edIsTorsionFreeRelCallSpec Rep 8192 ptPtr dqPt pt P)) :
    AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
      (publicKeyIsCanonicalSpec8k pkPtr dq pk) := by
  exact ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_gpr
    (isCanonLinked pk.bytes hpl hcode hmont htf)
    (show GeneratedLean.VDec.ProtoV5CoreVerifyIsCanonicalDecomp.protoCoreVerifyIsCanonical_ccTable.lookup 0 =
      some (ProofLib.Arm64.V4.aapcs64CallConv 1 1 0 0 false) by decide)
    (Nat.le_refl _)
    (fun xs => ⌜xs = [pkPtr] ∧ pkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ PublicKeyAt pkPtr dq pk)
    (fun _ rs =>
      ⌜match rs with
       | [r0] => BitVec.truncate 32 r0 =
           if publicKeyIsCanonicalPure pk = true then 1#32 else 0#32
       | _ => False⌝ ∗ PublicKeyAt pkPtr dq pk)
    (fun rb => by
      dsimp only [publicKeyIsCanonicalSpec8k, publicKeyIsCanonicalSpec, ProofLib.Arm64.V5.aapcs64GprVals]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hbnd⟩ => ?_
      exact AtomSep.pure_sepConj_intro_left ⟨by simp [hx0], hbnd⟩ (AtomSep.Entails.refl _))
    (fun rb rb' => by
      dsimp only [publicKeyIsCanonicalSpec8k, publicKeyIsCanonicalSpec, ProofLib.Arm64.V5.aapcs64GprVals]
      exact AtomSep.Entails.refl _)
    (fun xs hLen => isCanon_wp pkPtr dq pk xs hLen)

/-- Symbol-addressed wrapper for `PublicKey::is_canonical` at `pl.symAddr publicKeyIsCanonicalSym`
(`hplCanon.sym_22`). -/
theorem public_key_is_canonical_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hcanon : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hmont : ∀ uPtr sretPtr dqU u sign,
      AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
        (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (htf : ∀ ptPtr dqPt pt P,
      AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx
        (edIsTorsionFreeRelCallSpec Rep 8192 ptPtr dqPt pt P)) :
    AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
      (publicKeyIsCanonicalSpec8k pkPtr dq pk) := by
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyIsCanonicalAtom pl :=
    Entails.trans hcanon (by unfold ProtocolPqxdhCanonCtx; sep_cancel)
  rw [show pl.symAddr publicKeyIsCanonicalSym = _ from hplCanon.sym_22]
  exact public_key_is_canonical_atom_ok pkPtr dq pk hpl hcode hmont htf

end LibsignalBinary.Proofs.Protocol.CoreVerify1
