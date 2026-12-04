/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import

/-!
# Relational Dalek Contracts & `PublicKey::is_canonical` Verification (`Protocol.CoreVerify1`)

Defines the relational `Curve25519/Top.lean` `AbiSpec`s (`[EXTDEPS-CONTRACT-FIX-4]`) and proves
`0-sorry` layout-generic `AbiCallOk` contracts for `PublicKey::is_canonical` (`P011`,
`publicKeyIsCanonicalAtom`, `59` instructions) with the `8192`-byte `is_torsion_free` stack budget
(`[CRYPTO-STACK-FIX]`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  regsOwn ptsTo ptsToU64 ptsToUninit CodeAtomLoaded
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (
  p25519 edOrderL leBytesToNat natToLeBytes
  EdPoint edZero edBasepoint edAdd edNeg edSmul encodeEd fpInv recoverXEven
)
open CryptoGames.LibsignalSession (PublicKey)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx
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

@[simp] theorem publicKeyIsCanonicalSpec8k_frameX16 (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) :
    (publicKeyIsCanonicalSpec8k pkPtr dq pk).FrameX16 :=
  publicKeyIsCanonicalSpec_frameX16 pkPtr dq pk

@[simp] theorem publicKeyIsCanonicalSpec8k_frameX30 (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) :
    (publicKeyIsCanonicalSpec8k pkPtr dq pk).FrameX30 :=
  publicKeyIsCanonicalSpec_frameX30 pkPtr dq pk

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

private theorem bv8_getLsbD7_aux : ∀ hi lo : Fin 16,
    (BitVec.ofNat 8 (16 * hi.val + lo.val)).getLsbD 7 =
      decide (128 ≤ 16 * hi.val + lo.val) := by decide

private theorem bv8_getLsbD7_iff (b : BitVec 8) :
    b.getLsbD 7 = decide (128 ≤ b.toNat) := by
  have hlt := b.isLt
  have hb : BitVec.ofNat 8 b.toNat = b :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
  have h1 := bv8_getLsbD7_aux ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩
  dsimp only at h1; rw [Nat.div_add_mod, hb] at h1; exact h1

private theorem bv8_sext32_eq_7f_aux : ∀ hi lo : Fin 16,
    (16 * hi.val + lo.val < 128) →
      (BitVec.signExtend 32 (BitVec.ofNat 8 (16 * hi.val + lo.val)) == 127#32) =
        decide (16 * hi.val + lo.val = 127) := by decide

private theorem bv8_sext32_eq_7f_iff (b : BitVec 8) (h : b.toNat < 128) :
    (BitVec.signExtend 32 b = 127#32) ↔ b.toNat = 127 := by
  have hlt := b.isLt
  have hb : BitVec.ofNat 8 b.toNat = b :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
  have h1 := bv8_sext32_eq_7f_aux ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩
    (by rw [Nat.div_add_mod]; exact h)
  dsimp only at h1; rw [Nat.div_add_mod, hb] at h1
  rw [← beq_iff_eq, h1, decide_eq_true_iff]

private theorem bv8_zext32_lt_237_aux : ∀ hi lo : Fin 16,
    decide (BitVec.zeroExtend 32 (BitVec.ofNat 8 (16 * hi.val + lo.val)) < 237#32) =
      decide (16 * hi.val + lo.val < 237) := by decide

private theorem bv8_zext32_lt_237 (b : BitVec 8) :
    decide (BitVec.zeroExtend 32 b < BitVec.truncate 32 237#64) = decide (b.toNat < 237) := by
  have hlt := b.isLt
  have hb : BitVec.ofNat 8 b.toNat = b :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
  have h1 := bv8_zext32_lt_237_aux ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩
  dsimp only at h1; rw [Nat.div_add_mod, hb] at h1; exact h1

private theorem bs32_val_decomp {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytesToNat bs =
      ((Carbon.Pure.readSlice bs 0 1).getD 0 0#8).toNat +
      256 * leBytesToNat ((bs.drop 1).take 30) +
      256 ^ 31 * ((Carbon.Pure.readSlice bs 31 1).getD 0 0#8).toNat := by
  set b0 := (Carbon.Pure.readSlice bs 0 1).getD 0 0#8
  set mid := (bs.drop 1).take 30
  set b31 := (Carbon.Pure.readSlice bs 31 1).getD 0 0#8
  have hmid_len : mid.length = 30 := by simp [mid, hbs]
  have hbs_eq : bs = [b0] ++ mid ++ [b31] := by
    refine List.ext_getElem (by simp [hmid_len, hbs]) fun i hi1 hi2 => ?_
    by_cases h0 : i = 0
    · subst h0
      have h0r : ([b0] ++ mid ++ [b31])[0]'hi2 = b0 := rfl
      rw [h0r]
      simp [b0, Carbon.Pure.readSlice, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [hbs] : 0 < (bs.take 1).length)]
    · by_cases h31 : i = 31
      · subst h31
        have hm : ([b0] ++ mid ++ [b31])[31]'(by simp [hmid_len]) = b31 := by
          rw [List.getElem_append_right (by simp [hmid_len])]; simp [hmid_len]
        rw [hm]
        simp [b31, Carbon.Pure.readSlice, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [hbs] : 0 < ((bs.drop 31).take 1).length)]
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
    (hmsb : ((Carbon.Pure.readSlice bs 31 1).getD 0 0#8).getLsbD 7 = true) :
    p25519 ≤ leBytesToNat bs := by
  rw [bv8_getLsbD7_iff, decide_eq_true_eq] at hmsb
  rw [bs32_val_decomp hbs, p25519_decomp]; omega

private theorem canonical_lt_of_lo {bs : List (BitVec 8)} (hbs : bs.length = 32)
    (hmsb : ((Carbon.Pure.readSlice bs 31 1).getD 0 0#8).getLsbD 7 = false)
    (hlo : decide (BitVec.zeroExtend 32 ((Carbon.Pure.readSlice bs 0 1).getD 0 0#8) <
      BitVec.truncate 32 237#64) = true) :
    leBytesToNat bs < p25519 := by
  rw [bv8_getLsbD7_iff, decide_eq_false_iff_not] at hmsb
  rw [bv8_zext32_lt_237, decide_eq_true_eq] at hlo
  have hmid_lt : leBytesToNat ((bs.drop 1).take 30) < 256 ^ 30 := by
    simpa [hbs] using leBytesToNat_lt_pow ((bs.drop 1).take 30)
  rw [bs32_val_decomp hbs, p25519_decomp]; omega

private theorem word64_all_ff_iff {xs : List (BitVec 8)} (h : xs.length = 8) :
    Arm64.word64OfBytesLE xs 0 = 0xffffffffffffffff#64 ↔ xs = List.replicate 8 0xff#8 := by
  constructor
  · intro hw
    have h1 := congrArg Arm64.leBytes64 hw
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := xs) (off := 0) (by omega),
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
    (Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 1 8) 0 &&&
     Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 9 8) 0 &&&
     (Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 17 8) 0 &&&
      Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 23 8) 0) = 0xffffffffffffffff#64) ↔
    (bs.drop 1).take 30 = List.replicate 30 0xff#8 := by
  set w1 := Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 1 8) 0
  set w2 := Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 9 8) 0
  set w3 := Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 17 8) 0
  set w4 := Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 23 8) 0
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
  have hl1 : (Carbon.Pure.readSlice bs 1 8).length = 8 := by simp [Carbon.Pure.readSlice, hbs]
  have hl2 : (Carbon.Pure.readSlice bs 9 8).length = 8 := by simp [Carbon.Pure.readSlice, hbs]
  have hl3 : (Carbon.Pure.readSlice bs 17 8).length = 8 := by simp [Carbon.Pure.readSlice, hbs]
  have hl4 : (Carbon.Pure.readSlice bs 23 8).length = 8 := by simp [Carbon.Pure.readSlice, hbs]
  rw [word64_all_ff_iff hl1, word64_all_ff_iff hl2, word64_all_ff_iff hl3, word64_all_ff_iff hl4]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hi_len : ((bs.drop 1).take 30).length = 30 := by simp [hbs]
    refine List.ext_getElem (by simp [hbs]) fun i hi1 hi2 => ?_
    have hi30 : i < 30 := by rw [hi_len] at hi1; exact hi1
    simp only [List.getElem_replicate, List.getElem_take, List.getElem_drop]
    have get_slice (off : Nat) (ho : off + 8 ≤ 32)
        (hs : Carbon.Pure.readSlice bs off 8 = List.replicate 8 0xff#8)
        (k : Nat) (hk : k < 8) : bs[off + k]'(by omega) = 0xff#8 := by
      have hlen_s : (Carbon.Pure.readSlice bs off 8).length = 8 := by
        simp [Carbon.Pure.readSlice, hbs]; omega
      have h := List.getElem_of_eq hs (hk.trans_eq hlen_s.symm)
      rw [List.getElem_replicate] at h
      simpa [Carbon.Pure.readSlice] using h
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
        Carbon.Pure.readSlice bs off 8 = List.replicate 8 0xff#8 := by
      have hlen_s : (Carbon.Pure.readSlice bs off 8).length = 8 := by
        simp [Carbon.Pure.readSlice, hbs]; omega
      refine List.ext_getElem (by simp [hlen_s]) fun k hk1 hk2 => ?_
      have hk8 : k < 8 := by rw [hlen_s] at hk1; exact hk1
      have hlen_m : ((bs.drop 1).take 30).length = 30 := by simp [hbs]
      have hm := List.getElem_of_eq hmid (show off - 1 + k < ((bs.drop 1).take 30).length by omega)
      rw [List.getElem_replicate] at hm
      simp only [List.getElem_take, List.getElem_drop] at hm
      simp only [Carbon.Pure.readSlice, List.getElem_take, List.getElem_drop,
        List.getElem_replicate]
      simpa [show 1 + (off - 1 + k) = off + k by omega] using hm
    exact ⟨slice_of_mid 1 (by decide) (by decide), slice_of_mid 9 (by decide) (by decide),
           slice_of_mid 17 (by decide) (by decide), slice_of_mid 23 (by decide) (by decide)⟩

private theorem canonical_iff_not_top {bs : List (BitVec 8)} (hbs : bs.length = 32)
    (hmsb : ((Carbon.Pure.readSlice bs 31 1).getD 0 0#8).getLsbD 7 = false)
    (hlo : decide (BitVec.zeroExtend 32 ((Carbon.Pure.readSlice bs 0 1).getD 0 0#8) <
      BitVec.truncate 32 237#64) = false) :
    (leBytesToNat bs < p25519) ↔
      ¬(((Carbon.Pure.readSlice bs 31 1).getD 0 0#8).toNat = 127 ∧
        (Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 1 8) 0 &&&
         Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 9 8) 0 &&&
         (Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 17 8) 0 &&&
          Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 23 8) 0) = 0xffffffffffffffff#64)) := by
  rw [bv8_getLsbD7_iff, decide_eq_false_iff_not] at hmsb
  rw [bv8_zext32_lt_237, decide_eq_false_iff_not] at hlo
  have hb0_lt : ((Carbon.Pure.readSlice bs 0 1).getD 0 0#8).toNat < 256 :=
    ((Carbon.Pure.readSlice bs 0 1).getD 0 0#8).isLt
  have hmid_len : ((bs.drop 1).take 30).length = 30 := by simp [hbs]
  have hmid_lt : leBytesToNat ((bs.drop 1).take 30) < 256 ^ 30 := by
    simpa [hbs] using leBytesToNat_lt_pow ((bs.drop 1).take 30)
  rw [mid30_all_ff_iff hbs, ← leBytesToNat_eq_all_ff_iff 30 ((bs.drop 1).take 30) hmid_len,
      bs32_val_decomp hbs, p25519_decomp]; omega

/-! ## 3. Frame Chunking & `ccmn` Step Helpers -/

theorem leBytes128_pair32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs := by
  have h0 : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) = bs.take 16 := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h1 : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]
  rw [h0, h1, List.take_append_drop]

theorem readSlice_pair32 {bs : List (BitVec 8)} (off : Nat) (h : off + 32 ≤ bs.length) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 16) =
    (bs.drop off).take 32 := by
  unfold Carbon.Pure.readSlice; exact leBytes128_pair32 (by simp; omega)

theorem readSlice_16 {bs : List (BitVec 8)} (off : Nat) (h : off + 16 ≤ bs.length) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs off 16) 0) =
    (bs.drop off).take 16 := by
  unfold Carbon.Pure.readSlice
  have hlen : ((bs.drop off).take 16).length = 16 := by simp; omega
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]

theorem ptsTo_merge_at (p : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (hn1 : bs1.length = n) (hbnd : p.toNat + (n + bs2.length) ≤ 2 ^ 64) :
    (ptsTo p dq bs1 ∗ ptsTo (p + BitVec.ofNat 64 n) dq bs2) = ptsTo p dq (bs1 ++ bs2) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs1) (bs2 := bs2) (by omega)
  rw [hn1] at h; exact h.symm

private theorem merge_160_readSlice (base : BitVec 64) {bs : List (BitVec 8)}
    (hbnd : (base + 208#64).toNat + 160 ≤ 2 ^ 64) (hlen : bs.length = 160) :
    (ptsTo (base + 208#64) .full
        (Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0) ++
         Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16)) ∗
     ptsTo (base + 240#64) .full
        (Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 0) ++
         Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 16)) ∗
     ptsTo (base + 272#64) .full
        (Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 64 16) 0) ++
         Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 80 16) 0)) ∗
     ptsTo (base + 304#64) .full
        (Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 96 16) 0) ++
         Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 112 16) 0)) ∗
     ptsTo (base + 336#64) .full
        (Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 128 16) 0) ++
         Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice bs 144 16) 0))) =
    ptsTo (base + 208#64) .full bs := by
  rw [readSlice_pair32 0 (by omega), readSlice_pair32 32 (by omega),
      readSlice_16 64 (by omega), readSlice_16 80 (by omega),
      readSlice_16 96 (by omega), readSlice_16 112 (by omega),
      readSlice_16 128 (by omega), readSlice_16 144 (by omega)]
  have hp16 (off : Nat) (ho : off + 32 ≤ 160) :
      (bs.drop off).take 16 ++ (bs.drop (off + 16)).take 16 = (bs.drop off).take 32 := by
    have htd := List.take_append_drop 16 ((bs.drop off).take 32)
    have ht1 : ((bs.drop off).take 32).take 16 = (bs.drop off).take 16 := List.take_take
    have hd1 : ((bs.drop off).take 32).drop 16 = (bs.drop (off + 16)).take 16 := by
      rw [List.drop_take, List.drop_drop]
    rw [← ht1, ← hd1, htd]
  rw [hp16 64 (by decide), hp16 96 (by decide), hp16 128 (by decide)]
  have ha1 : base + 240#64 = (base + 208#64) + 32#64 := by bv_omega
  have ha2 : base + 272#64 = (base + 208#64) + 64#64 := by bv_omega
  have ha3 : base + 304#64 = (base + 208#64) + 96#64 := by bv_omega
  have ha4 : base + 336#64 = (base + 208#64) + 128#64 := by bv_omega
  rw [ha1, ha2, ha3, ha4]
  set p := base + 208#64
  have hl0 : ((bs.drop 0).take 32).length = 32 := by simp [hlen]
  have hl1 : ((bs.drop 32).take 32).length = 32 := by simp [hlen]
  have hl2 : ((bs.drop 64).take 32).length = 32 := by simp [hlen]
  have hl3 : ((bs.drop 96).take 32).length = 32 := by simp [hlen]
  have hl4 : ((bs.drop 128).take 32).length = 32 := by simp [hlen]
  have hm1 := ptsTo_merge_at p .full ((bs.drop 0).take 32) ((bs.drop 32).take 32) 32 hl0
    (by rw [hl1]; omega)
  have hm2 := ptsTo_merge_at p .full ((bs.drop 0).take 32 ++ (bs.drop 32).take 32)
    ((bs.drop 64).take 32) 64 (by rw [List.length_append, hl0, hl1]) (by rw [hl2]; omega)
  have hm3 := ptsTo_merge_at p .full
    (((bs.drop 0).take 32 ++ (bs.drop 32).take 32) ++ (bs.drop 64).take 32)
    ((bs.drop 96).take 32) 96
    (by rw [List.length_append, List.length_append, hl0, hl1, hl2]) (by rw [hl3]; omega)
  have hm4 := ptsTo_merge_at p .full
    ((((bs.drop 0).take 32 ++ (bs.drop 32).take 32) ++ (bs.drop 64).take 32) ++
      (bs.drop 96).take 32)
    ((bs.drop 128).take 32) 128
    (by rw [List.length_append, List.length_append, List.length_append, hl0, hl1, hl2, hl3])
    (by rw [hl4]; omega)
  have hbs_cat : ((((bs.drop 0).take 32 ++ (bs.drop 32).take 32) ++ (bs.drop 64).take 32) ++
      (bs.drop 96).take 32) ++ (bs.drop 128).take 32 = bs := by
    have hcat1 : (bs.drop 0).take 32 ++ (bs.drop 32).take 32 = bs.take 64 := by
      have htd := List.take_append_drop 32 (bs.take 64)
      have ht : (bs.take 64).take 32 = bs.take 32 := List.take_take
      have hd : (bs.take 64).drop 32 = (bs.drop 32).take 32 := by rw [List.drop_take]
      rw [List.drop_zero, ← ht, ← hd, htd]
    have hcat2 : bs.take 64 ++ (bs.drop 64).take 32 = bs.take 96 := by
      have htd := List.take_append_drop 64 (bs.take 96)
      have ht : (bs.take 96).take 64 = bs.take 64 := List.take_take
      have hd : (bs.take 96).drop 64 = (bs.drop 64).take 32 := by rw [List.drop_take]
      rw [← ht, ← hd, htd]
    have hcat3 : bs.take 96 ++ (bs.drop 96).take 32 = bs.take 128 := by
      have htd := List.take_append_drop 96 (bs.take 128)
      have ht : (bs.take 128).take 96 = bs.take 96 := List.take_take
      have hd : (bs.take 128).drop 96 = (bs.drop 96).take 32 := by rw [List.drop_take]
      rw [← ht, ← hd, htd]
    have hcat4 : bs.take 128 ++ (bs.drop 128).take 32 = bs := by
      have hrem : (bs.drop 128).take 32 = bs.drop 128 := List.take_of_length_le (by simp [hlen])
      rw [hrem, List.take_append_drop]
    rw [hcat1, hcat2, hcat3, hcat4]
  rw [← Carbon.sepConj_assoc, ← Carbon.sepConj_assoc, ← Carbon.sepConj_assoc,
      hm1, hm2, hm3, hm4, hbs_cat]

private theorem eval_ccmn_x9_1 (pc : BitVec 64) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.condCompareImm .W64 false (.gpr 9#5) 1#5 0#4 .EQ) rb =
      some (pc + 4#64, { rb with pstate :=
        (if ConditionHolds .EQ rb.pstate = true then
          Carbon.addPState rb.x9 1#64
        else PState.ofBits4 0#4) }) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalCondComparePure]
  cases ConditionHolds .EQ rb.pstate <;>
    simp [Carbon.evalAddSubNoCarry, Carbon.applyOptPState,
          MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.setPState]

set_option maxRecDepth 20000 in
private theorem step_is_canonical_ccmn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded publicKeyIsCanonicalAtom pl)
    (hperm : P ⊢ ctx ∗ regsOwn rb ∗ R)
    (hcont : Reaches onExit (pl.atomAddr publicKeyIsCanonicalAtom.id + 176#64)
      (ctx ∗ regsOwn { rb with pstate :=
        (if ConditionHolds .EQ rb.pstate = true then
          Carbon.addPState rb.x9 1#64
        else PState.ofBits4 0#4) } ∗ R)
      post) :
    Reaches onExit (pl.atomAddr publicKeyIsCanonicalAtom.id + 172#64) P post := by
  have hw : Arm64.word32OfBytesLE publicKeyIsCanonicalAtom.bytes 172 = 0xba410920#32 := rfl
  refine Reaches.mono_pre hperm
    (Carbon.step_atom_pure_noReloc (off := 172)
      (inst := .condCompareImm .W64 false (.gpr 9#5) 1#5 0#4 .EQ)
      hcode rfl (Nat.le_of_ble_eq_true rfl) rfl rfl (hw ▸ (by decide))
      (eval_ccmn_x9_1 _ _) ?_)
  have hpc : (pl.atomAddr publicKeyIsCanonicalAtom.id + BitVec.ofNat 64 172) + 4#64 =
      pl.atomAddr publicKeyIsCanonicalAtom.id + 176#64 := by
    rw [BitVec.add_assoc]; rfl
  rwa [hpc]

private theorem ccmn_cset_eq_canonical {bs : List (BitVec 8)} (hbs : bs.length = 32)
    (hmsb : ((Carbon.Pure.readSlice bs 31 1).getD 0 0#8).getLsbD 7 = false)
    (hlo : decide (BitVec.zeroExtend 32 ((Carbon.Pure.readSlice bs 0 1).getD 0 0#8) <
      BitVec.truncate 32 237#64) = false) :
    BitVec.setWidth 32
      (if ConditionHolds .EQ
            (if BitVec.signExtend 32 ((Carbon.Pure.readSlice bs 31 1)[0]?.getD 0#8) = 127#32 then
              Carbon.addPState
                (Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 1 8) 0 &&&
                 Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 9 8) 0 &&&
                 (Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 17 8) 0 &&&
                  Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 23 8) 0))
                1#64
            else PState.ofBits4 0#4) = true then
        0#64
      else 1#64) =
    (if leBytesToNat bs < p25519 then 1#32 else 0#32) := by
  have hb31_eq : (Carbon.Pure.readSlice bs 31 1)[0]?.getD 0#8 =
      (Carbon.Pure.readSlice bs 31 1).getD 0 0#8 := List.getD_eq_getElem?_getD.symm
  rw [hb31_eq]
  set b31 := (Carbon.Pure.readSlice bs 31 1).getD 0 0#8
  have hb31_lt : b31.toNat < 128 := by
    rw [bv8_getLsbD7_iff, decide_eq_false_iff_not] at hmsb; omega
  set m := Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 1 8) 0 &&&
           Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 9 8) 0 &&&
           (Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 17 8) 0 &&&
            Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs 23 8) 0)
  have hm_add : ConditionHolds .EQ (Carbon.addPState m 1#64) =
      decide (m = 0xffffffffffffffff#64) := by
    rw [Carbon.conditionHolds_EQ_addPState]
    by_cases hm : m = 0xffffffffffffffff#64
    · rw [hm]; rfl
    · simp only [hm, decide_false, beq_eq_false_iff_ne]
      intro hc; apply hm
      have hsub := congrArg (· - 1#64) hc
      simpa [BitVec.add_sub_cancel] using hsub
  have hp0 : ConditionHolds .EQ (PState.ofBits4 0#4) = false := rfl
  have hcan := canonical_iff_not_top hbs hmsb hlo
  change (leBytesToNat bs < p25519) ↔ ¬(b31.toNat = 127 ∧ m = 0xffffffffffffffff#64) at hcan
  by_cases hsext : BitVec.signExtend 32 b31 = 127#32
  · have h127 : b31.toNat = 127 := (bv8_sext32_eq_7f_iff b31 hb31_lt).mp hsext
    simp only [hsext, ↓reduceIte, hm_add]
    by_cases hm : m = 0xffffffffffffffff#64
    · have hnot : ¬(leBytesToNat bs < p25519) := fun h => (hcan.mp h) ⟨h127, hm⟩
      simp [hm, hnot]
    · have hyes : leBytesToNat bs < p25519 := hcan.mpr (fun ⟨_, h⟩ => hm h)
      simp [hm, hyes]
  · have h127 : b31.toNat ≠ 127 := fun h => hsext ((bv8_sext32_eq_7f_iff b31 hb31_lt).mpr h)
    have hyes : leBytesToNat bs < p25519 := hcan.mpr (fun ⟨h, _⟩ => h127 h)
    simp only [hsext, ↓reduceIte, hp0, Bool.false_eq_true, hyes]
    rfl

/-! ## 4. `PublicKey::is_canonical` Machine Contracts (`0-sorry`) -/

set_option maxHeartbeats 400000 in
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
  have v28 := hpl.no_veneers publicKeyIsCanonicalAtom.id 0x28
  have v70 := hpl.no_veneers publicKeyIsCanonicalAtom.id 0x70
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [publicKeyIsCanonicalSpec8k, publicKeyIsCanonicalSpec, PublicKeyAt]
  sym_open_inv as ⟨hx0, hpk32, _hpk32'⟩
  subst hx0
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  sym_stack_alloc 400
  have h400 : 400 ≤ rb.sp.toNat := by omega
  have hsp_lt := rb.sp.isLt
  stack_frame split (rb.sp - 400#64) [32, 8, 168, 32, 32, 32, 32, 32, 16, 16]
  sym_steps
  rw [leBytes128_pair32 hpk_len]
  have h40_al : ((rb.sp - 400#64) + 40#64).toNat % 8 = 0 := by bv_omega
  have h40_bnd : ((rb.sp - 400#64) + 40#64).toNat + 168 ≤ 2 ^ 64 := by bv_omega
  have hu_bnd : (rb.sp - 400#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  sym_call (hmont (rb.sp - 400#64) ((rb.sp - 400#64) + 40#64) .full pk.bytes 0#8)
  unfold publicKeyIsCanonicalPure
  cases hlift : montLiftEd pk.bytes 0#8 with
  | none =>
    dsimp only [MontToEdRelOutOwn]
    sym_steps
    have hu0 := ptsTo_uninit_of_full (rb.sp - 400#64) pk.bytes.toList
    rw [hpk_len] at hu0
    have hu40 := ptsTo_uninit_of_full ((rb.sp - 400#64) + 40#64) (Arm64.leBytes64 0#64)
    have hle64_len : (Arm64.leBytes64 0#64).length = 8 := rfl
    rw [hle64_len] at hu40
    unfold ptsToU64
    sep_rw [hu0]; sep_rw [hu40]
    have hm168 : (ptsToUninit ((rb.sp - 400#64) + 40#64) 8 ∗
        ptsToUninit (((rb.sp - 400#64) + 40#64) + 8#64) 160) =
        ptsToUninit ((rb.sp - 400#64) + 40#64) 168 := by
      rw [← ptsToUninit_add (addr := (rb.sp - 400#64) + 40#64) (m := 8) (n := 160) (by decide)]
    sep_rw [Entails.of_eq hm168]
    stack_frame join (rb.sp - 400#64)
    sym_stack_free
    sym_ret
  | some P =>
    dsimp only [MontToEdRelOutOwn, ptsToU64]
    sym_open_inv as ⟨pt, hrep⟩
    have hpt_len : pt.toList.length = 160 := pt.toList_length
    sym_steps
    have h208_al : ((rb.sp - 400#64) + 208#64).toNat % 8 = 0 := by bv_omega
    have h208_bnd : ((rb.sp - 400#64) + 208#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
    have hx0_208 : rb.sp - 400#64 + 368#64 - 160#64 = (rb.sp - 400#64) + 208#64 := by bv_omega
    rw [hx0_208]
    sep_rw [Entails.of_eq (merge_160_readSlice (rb.sp - 400#64) h208_bnd hpt_len)]
    sym_call (htf ((rb.sp - 400#64) + 208#64) .full pt P)
    sym_open_inv as ⟨htf_ret⟩
    have hu0 := ptsTo_uninit_of_full (rb.sp - 400#64) pk.bytes.toList
    rw [hpk_len] at hu0
    have hu40 := ptsTo_uninit_of_full ((rb.sp - 400#64) + 40#64) (Arm64.leBytes64 1#64)
    have hle64_len : (Arm64.leBytes64 1#64).length = 8 := rfl
    rw [hle64_len] at hu40
    have hu48 := ptsTo_uninit_of_full (((rb.sp - 400#64) + 40#64) + 8#64) pt.toList
    rw [hpt_len] at hu48
    have hu208 := ptsTo_uninit_of_full ((rb.sp - 400#64) + 208#64) pt.toList
    rw [hpt_len] at hu208
    have hm168 : (ptsToUninit ((rb.sp - 400#64) + 40#64) 8 ∗
        ptsToUninit (((rb.sp - 400#64) + 40#64) + 8#64) 160) =
        ptsToUninit ((rb.sp - 400#64) + 40#64) 168 := by
      rw [← ptsToUninit_add (addr := (rb.sp - 400#64) + 40#64) (m := 8) (n := 160) (by decide)]
    sym_branch hbr_tf
    · have hed_f : edSmul edOrderL P ≠ edZero := by
        intro heq
        have hb : (edSmul edOrderL P == edZero) = true := beq_iff_eq.mpr heq
        rw [hb] at htf_ret; simp [htf_ret] at hbr_tf
      have hx0_z : BitVec.setWidth 32 rb_ret.x0 = 0#32 := by simpa [beq_iff_eq] using hbr_tf
      sym_steps
      sep_rw [hu0]; sep_rw [hu40]; sep_rw [hu48]; sep_rw [hu208]
      sep_rw [Entails.of_eq hm168]
      stack_frame join (rb.sp - 400#64)
      sym_stack_free
      sym_ret
      simp [hx0_z, hed_f]
    · have hed_t : edSmul edOrderL P = edZero := by
        by_contra hne
        have hb : (edSmul edOrderL P == edZero) = false := beq_eq_false_iff_ne.mpr hne
        rw [hb] at htf_ret; simp [htf_ret] at hbr_tf
      sym_steps
      sym_branch hbr_msb
      · sym_steps
        sep_rw [hu0]; sep_rw [hu40]; sep_rw [hu48]; sep_rw [hu208]
        sep_rw [Entails.of_eq hm168]
        stack_frame join (rb.sp - 400#64)
        sym_stack_free
        sym_ret
        exact fun _ => canonical_ge_of_msb hpk_len hbr_msb
      · sym_steps
        sym_branch hbr_lo
        · sym_steps
          sep_rw [hu0]; sep_rw [hu40]; sep_rw [hu48]; sep_rw [hu208]
          sep_rw [Entails.of_eq hm168]
          stack_frame join (rb.sp - 400#64)
          sym_stack_free
          sym_ret
          exact ⟨hed_t, canonical_lt_of_lo hpk_len hbr_msb hbr_lo⟩
        · sym_steps
          refine step_is_canonical_ccmn hcode (by sep_cancel; exact Entails.rfl) ?_; rw [Carbon.conditionHolds_EQ_subPState]
          sym_steps
          sep_rw [hu0]; sep_rw [hu40]; sep_rw [hu48]; sep_rw [hu208]
          sep_rw [Entails.of_eq hm168]
          stack_frame join (rb.sp - 400#64)
          sym_stack_free
          sym_ret
          simp only [hed_t, true_and]
          exact ccmn_cset_eq_canonical hpk_len hbr_msb hbr_lo

/-- Symbol-addressed wrapper for `PublicKey::is_canonical` at `pl.symAddr publicKeyIsCanonicalSym`
(`hpl.sym_22`). -/
theorem public_key_is_canonical_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmont : ∀ uPtr sretPtr dqU u sign,
      AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
        (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (htf : ∀ ptPtr dqPt pt P,
      AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx
        (edIsTorsionFreeRelCallSpec Rep 8192 ptPtr dqPt pt P)) :
    AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
      (publicKeyIsCanonicalSpec8k pkPtr dq pk) := by
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyIsCanonicalAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  rw [show pl.symAddr publicKeyIsCanonicalSym = _ from hpl.sym_22]
  exact public_key_is_canonical_atom_ok pkPtr dq pk hpl hcode hmont htf

end LibsignalBinary.Proofs.Protocol.CoreVerify1
