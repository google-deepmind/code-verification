/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.CryptoGames.RealParams
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhCorrectModel
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
public import BugInjection.Proofs.Computational.Tier1a.CryptoFast
public import BugInjection.Proofs.Computational.Tier1a.KyberFacts
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Fast Certified `PEParams` & `modelPrims` Evaluator (`FastPEParams`)

Pure `Symbolic`-free forced-`Nat` evaluators for:
1. SHA-256 compression (`sha256CompressFast = sha256Compress`),
2. SHA-512 compression (`sha512CompressFast = sha512CompressState`),
3. Ed25519 curve arithmetic & `montLiftEd` (`edSmulFast`, `edAddFast`,
   `montLiftEdFast`),
combined with `CryptoFast.x25519RefFast` / `x25519PubFast`, `kyberEncapsHybrid`,
`kyberDecapsHybrid`, and `mlkem768Hybrid` into `fastPEParams = realPEParams` and
`fastModelPrims X fastPEParams = modelPrims X realPEParams`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.FastPEParams

open BugInjection.Proofs.Computational.Tier1a.CryptoFast (
  fpInvFast modPowLoopFast x25519PubFast x25519PubFast_eq x25519RefFast
  x25519RefFast_eq
)
open CryptoGames.HMAC (ShaState)
open CryptoGames.SHA512 (
  beU64OfBytes sha512BigSigma0 sha512BigSigma1 sha512Ch sha512CompressBlock
  sha512CompressState sha512K sha512Maj sha512Round sha512Schedule
  sha512SmallSigma0 sha512SmallSigma1
)
open CryptoVerification.E2E (
  PEParams PqxdhPrims Sha512State UnreachedPqxdhPrimitives blockLevelPrims
  modelPrims u8Vec
)
open CryptoVerification.LibsignalSpqrV1 (sha256Compress)
open CryptoVerification.SignalSession (realCrypto realPEParams realPqxdhPrims)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (
  sha256CompressBlock_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref (
  beU32OfBytes sha256BigSigma0 sha256BigSigma1 sha256Ch sha256CompressBlock
  sha256K sha256Maj sha256Round sha256Schedule sha256SmallSigma0
  sha256SmallSigma1
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge (
  sha256CompressState_eq_spqrSha256Compress
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  add64Fast add64Fast_eq and64Fast and64Fast_eq forceListBV64 forceListBV64_eq
  not64Fast not64Fast_eq rotr64Fast rotr64Fast_eq shr64Fast shr64Fast_eq
  withForcedBV64 withForcedBV64_eq withForcedNat withForcedNat_eq xor64Fast
  xor64Fast_eq
)
open BugInjection.Proofs.Computational.Tier1a.KyberFacts (
  kyberDecapsHybrid kyberDecapsHybrid_eq kyberEncapsHybrid kyberEncapsHybrid_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (
  mlkem768Hybrid mlkem768Hybrid_eq
)
open VerifiedLibraries.Common (
  EdExtPoint EdPoint edAdd edBasepoint edD edD2 edExtAdd edExtOfAffine
  edExtSmulLoop edExtToAffine edExtZero edOrderL edSmul edZero fpAdd fpInv
  fpMul fpNeg fpPow fpSq fpSub leBytesToNat modPow modPowLoop p25519
  recoverXEven sqrtM1
)

/-! ## 1. CPS-`Nat` Forced SHA-256 Compression -/

def rotr32N (a p q : Nat) : Nat :=
  Nat.add (Nat.div a p) (Nat.mul (Nat.mod a p) q)

def s256SmallS0N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 128 33554432) (rotr32N x 262144 16384))
    (Nat.shiftRight x 3)

def s256SmallS1N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 131072 32768) (rotr32N x 524288 8192))
    (Nat.shiftRight x 10)

def s256BigS0N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 4 1073741824) (rotr32N x 8192 524288))
    (rotr32N x 4194304 1024)

def s256BigS1N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 64 67108864) (rotr32N x 2048 2097152))
    (rotr32N x 33554432 128)

def s256ChN (x y z : Nat) : Nat :=
  Nat.xor (Nat.land x y) (Nat.land (Nat.sub 4294967295 x) z)

def s256MajN (x y z : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.land x y) (Nat.land x z)) (Nat.land y z)

def sha256KNats : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def parseW16Loop : Nat → List (BitVec 8) → List Nat → Option (List Nat)
  | 0, [], acc => some acc
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest, acc =>
    withForcedNat
      (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul b0.toNat 256)
        b1.toNat) 256) b2.toNat) 256) b3.toNat)
      fun w => parseW16Loop n rest (w :: acc)
  | _, _, _ => none

def sha256SchedLoop : Nat → List Nat → List Nat
  | 0, ws => ws
  | n + 1,
      ws@(_ :: w2 :: _ :: _ :: _ :: _ :: w7 :: _ :: _ :: _ :: _ :: _ :: _ ::
        _ :: w15 :: w16 :: _) =>
    withForcedNat
      (Nat.mod
        (Nat.add (Nat.add (Nat.add w16 (s256SmallS0N w15)) w7)
          (s256SmallS1N w2))
        4294967296)
      fun wn => sha256SchedLoop n (wn :: ws)
  | _ + 1, ws => ws

def sha256RoundsN {α : Type} :
    List Nat → List Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) → α
  | [], _, a, b, c, d, e, f, g, h, cont => cont a b c d e f g h
  | _, [], a, b, c, d, e, f, g, h, cont => cont a b c d e f g h
  | k :: ks, w :: ws, a, b, c, d, e, f, g, h, cont =>
    withForcedNat
      (Nat.mod
        (Nat.add (Nat.add (Nat.add (Nat.add h (s256BigS1N e))
          (s256ChN e f g)) k) w)
        4294967296)
      fun t1 =>
    let t2 := Nat.mod (Nat.add (s256BigS0N a) (s256MajN a b c)) 4294967296
    withForcedNat (Nat.mod (Nat.add t1 t2) 4294967296) fun a' =>
    withForcedNat (Nat.mod (Nat.add d t1) 4294967296) fun e' =>
    sha256RoundsN ks ws a' a b c e' e f g cont

def sha256CompressBlockFast (st : List (BitVec 32)) (block : List (BitVec 8)) :
    List (BitVec 32) :=
  match st with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    match parseW16Loop 16 block [] with
    | some ws16Rev =>
      withForcedNat b0.toNat fun h0 =>
      withForcedNat b1.toNat fun h1 =>
      withForcedNat b2.toNat fun h2 =>
      withForcedNat b3.toNat fun h3 =>
      withForcedNat b4.toNat fun h4 =>
      withForcedNat b5.toNat fun h5 =>
      withForcedNat b6.toNat fun h6 =>
      withForcedNat b7.toNat fun h7 =>
      let ws := (sha256SchedLoop 48 ws16Rev).reverse
      sha256RoundsN sha256KNats ws h0 h1 h2 h3 h4 h5 h6 h7
        fun a b c d e f g h =>
      withForcedNat (Nat.mod (Nat.add h0 a) 4294967296) fun r0 =>
      withForcedNat (Nat.mod (Nat.add h1 b) 4294967296) fun r1 =>
      withForcedNat (Nat.mod (Nat.add h2 c) 4294967296) fun r2 =>
      withForcedNat (Nat.mod (Nat.add h3 d) 4294967296) fun r3 =>
      withForcedNat (Nat.mod (Nat.add h4 e) 4294967296) fun r4 =>
      withForcedNat (Nat.mod (Nat.add h5 f) 4294967296) fun r5 =>
      withForcedNat (Nat.mod (Nat.add h6 g) 4294967296) fun r6 =>
      withForcedNat (Nat.mod (Nat.add h7 h) 4294967296) fun r7 =>
      [BitVec.ofNat 32 r0, BitVec.ofNat 32 r1, BitVec.ofNat 32 r2,
       BitVec.ofNat 32 r3, BitVec.ofNat 32 r4, BitVec.ofNat 32 r5,
       BitVec.ofNat 32 r6, BitVec.ofNat 32 r7]
    | none => sha256CompressBlock st block
  | _ => sha256CompressBlock st block

private theorem rotr32N_eq (x : BitVec 32) (s : Nat) (hs : 0 < s ∧ s < 32) :
    rotr32N x.toNat (2 ^ s) (2 ^ (32 - s)) = (x.rotateRight s).toNat := by
  unfold rotr32N
  change x.toNat / 2 ^ s + x.toNat % 2 ^ s * 2 ^ (32 - s) =
    (x.rotateRight s).toNat
  have hmod : s % 32 = s := Nat.mod_eq_of_lt hs.2
  rw [BitVec.toNat_rotateRight, hmod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hpow : (2 : Nat) ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hs.2)]
  have h1 : x.toNat / 2 ^ s < 2 ^ (32 - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← hpow]
    exact x.isLt
  have hlt : x.toNat / 2 ^ s + x.toNat % 2 ^ s * 2 ^ (32 - s) < 2 ^ 32 := by
    have h2 := Nat.le_sub_one_of_lt (Nat.mod_lt x.toNat (Nat.two_pow_pos s))
    calc x.toNat / 2 ^ s + x.toNat % 2 ^ s * 2 ^ (32 - s)
      _ < 2 ^ (32 - s) + (2 ^ s - 1) * 2 ^ (32 - s) :=
        Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
      _ = (1 + (2 ^ s - 1)) * 2 ^ (32 - s) := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 ^ s * 2 ^ (32 - s) := by
        rw [Nat.add_sub_cancel' (Nat.two_pow_pos s)]
      _ = 2 ^ 32 := hpow.symm
  have hm2 :
      (x.toNat * 2 ^ (32 - s)) % 2 ^ 32 = x.toNat % 2 ^ s * 2 ^ (32 - s) := by
    have hdiv : x.toNat = 2 ^ s * (x.toNat / 2 ^ s) + x.toNat % 2 ^ s :=
      (Nat.div_add_mod _ _).symm
    conv_lhs =>
      rw [hdiv, Nat.add_mul, Nat.mul_right_comm (2 ^ s), ← hpow,
        Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
  rw [hm2]
  have hdisj : (x.toNat / 2 ^ s) &&& (x.toNat % 2 ^ s * 2 ^ (32 - s)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 32 - s
    · have hlow : (x.toNat % 2 ^ s * 2 ^ (32 - s)).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [Nat.not_le_of_lt hi]
      rw [hlow, Bool.and_false]
    · have hlti : x.toNat / 2 ^ s < 2 ^ i :=
        Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlti, Bool.false_and]
  have ha : x.toNat / 2 ^ s < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  have hb : x.toNat % 2 ^ s * 2 ^ (32 - s) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
  have hand0 :
      (BitVec.ofNat 32 (x.toNat / 2 ^ s) &&&
        BitVec.ofNat 32 (x.toNat % 2 ^ s * 2 ^ (32 - s))) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hdisj]
    rfl
  have h := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hand0)
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt] at h
  exact h

private theorem not32N_eq (x : BitVec 32) :
    4294967295 - x.toNat = (~~~x).toNat := by
  have h : BitVec.ofNat 32 (4294967295 - x.toNat) = ~~~x := by bv_omega
  have hlt : 4294967295 - x.toNat < 2 ^ 32 := by omega
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  exact ht

private theorem s256SmallS0N_eq (x : BitVec 32) :
    s256SmallS0N x.toNat = (sha256SmallSigma0 x).toNat := by
  unfold s256SmallS0N sha256SmallSigma0
  have r7 := rotr32N_eq x 7 (by decide)
  have r18 := rotr32N_eq x 18 (by decide)
  change (rotr32N x.toNat (2 ^ 7) (2 ^ (32 - 7)) ^^^
    rotr32N x.toNat (2 ^ 18) (2 ^ (32 - 18))) ^^^ (x.toNat >>> 3) = _
  rw [r7, r18, ← BitVec.toNat_ushiftRight, ← BitVec.toNat_xor,
    ← BitVec.toNat_xor]

private theorem s256SmallS1N_eq (x : BitVec 32) :
    s256SmallS1N x.toNat = (sha256SmallSigma1 x).toNat := by
  unfold s256SmallS1N sha256SmallSigma1
  have r17 := rotr32N_eq x 17 (by decide)
  have r19 := rotr32N_eq x 19 (by decide)
  change (rotr32N x.toNat (2 ^ 17) (2 ^ (32 - 17)) ^^^
    rotr32N x.toNat (2 ^ 19) (2 ^ (32 - 19))) ^^^ (x.toNat >>> 10) = _
  rw [r17, r19, ← BitVec.toNat_ushiftRight, ← BitVec.toNat_xor,
    ← BitVec.toNat_xor]

private theorem s256BigS0N_eq (x : BitVec 32) :
    s256BigS0N x.toNat = (sha256BigSigma0 x).toNat := by
  unfold s256BigS0N sha256BigSigma0
  have r2 := rotr32N_eq x 2 (by decide)
  have r13 := rotr32N_eq x 13 (by decide)
  have r22 := rotr32N_eq x 22 (by decide)
  change (rotr32N x.toNat (2 ^ 2) (2 ^ (32 - 2)) ^^^
    rotr32N x.toNat (2 ^ 13) (2 ^ (32 - 13))) ^^^
    rotr32N x.toNat (2 ^ 22) (2 ^ (32 - 22)) = _
  rw [r2, r13, r22, ← BitVec.toNat_xor, ← BitVec.toNat_xor]

private theorem s256BigS1N_eq (x : BitVec 32) :
    s256BigS1N x.toNat = (sha256BigSigma1 x).toNat := by
  unfold s256BigS1N sha256BigSigma1
  have r6 := rotr32N_eq x 6 (by decide)
  have r11 := rotr32N_eq x 11 (by decide)
  have r25 := rotr32N_eq x 25 (by decide)
  change (rotr32N x.toNat (2 ^ 6) (2 ^ (32 - 6)) ^^^
    rotr32N x.toNat (2 ^ 11) (2 ^ (32 - 11))) ^^^
    rotr32N x.toNat (2 ^ 25) (2 ^ (32 - 25)) = _
  rw [r6, r11, r25, ← BitVec.toNat_xor, ← BitVec.toNat_xor]

private theorem s256ChN_eq (x y z : BitVec 32) :
    s256ChN x.toNat y.toNat z.toNat = (sha256Ch x y z).toNat := by
  unfold s256ChN sha256Ch
  change (x.toNat &&& y.toNat) ^^^ ((4294967295 - x.toNat) &&& z.toNat) = _
  rw [not32N_eq, ← BitVec.toNat_and, ← BitVec.toNat_and, ← BitVec.toNat_xor]

private theorem s256MajN_eq (x y z : BitVec 32) :
    s256MajN x.toNat y.toNat z.toNat = (sha256Maj x y z).toNat := by
  unfold s256MajN sha256Maj
  change ((x.toNat &&& y.toNat) ^^^ (x.toNat &&& z.toNat)) ^^^
    (y.toNat &&& z.toNat) = _
  rw [← BitVec.toNat_and, ← BitVec.toNat_and, ← BitVec.toNat_and,
    ← BitVec.toNat_xor, ← BitVec.toNat_xor]

private theorem beU32_4bytes (b0 b1 b2 b3 : BitVec 8) :
    (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) =
      (beU32OfBytes [b0, b1, b2, b3]).toNat := by
  have step (acc : BitVec 32) (b : BitVec 8) (hacc : acc.toNat < 2 ^ 24) :
      (acc <<< 8 ||| b.zeroExtend 32).toNat = acc.toNat * 256 + b.toNat := by
    have hsh : (acc <<< 8).toNat = acc.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hze : (b.zeroExtend 32).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
    have hand : ((acc <<< 8) &&& b.zeroExtend 32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hsh, hze]
      change _ = 0
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < 8
      · have h1 : (acc.toNat * 256).testBit i = false := by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftLeft_eq,
            Nat.testBit_shiftLeft]
          simp [Nat.not_le_of_lt hi]
        rw [h1, Bool.false_and]
      · have hlt : b.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le b.isLt
            (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, hze]
    exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
  unfold beU32OfBytes
  simp only [List.foldl_cons, List.foldl_nil]
  have hz : (0#32).toNat = 0 := rfl
  let a0 := 0#32
  let a1 := a0 <<< 8 ||| b0.zeroExtend 32
  let a2 := a1 <<< 8 ||| b1.zeroExtend 32
  let a3 := a2 <<< 8 ||| b2.zeroExtend 32
  have h0 := b0.isLt; have h1 := b1.isLt
  have h2 := b2.isLt; have h3 := b3.isLt
  have s0 := step a0 b0 (by decide)
  have s1 := step a1 b1 (by rw [s0, hz]; omega)
  have s2 := step a2 b2 (by rw [s1, s0, hz]; omega)
  have s3 := step a3 b3 (by rw [s2, s1, s0, hz]; omega)
  rw [s3, s2, s1, s0, hz]
  omega

private theorem parseW16Loop_spec :
    ∀ (n : Nat) (bs : List (BitVec 8)) (acc : List Nat) (res : List Nat),
      parseW16Loop n bs acc = some res →
      res =
        (((List.range n).map fun i =>
            beU32OfBytes ((bs.drop (4 * i)).take 4)).map BitVec.toNat).reverse ++
          acc
  | 0, [], acc, res, h => by
    simp only [parseW16Loop, Option.some.injEq] at h
    subst h; simp
  | 0, _ :: _, _, _, h => by cases h
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest, acc, res, h => by
    unfold parseW16Loop at h
    rw [withForcedNat_eq] at h
    have ih := parseW16Loop_spec n rest _ res h
    rw [ih]
    have hw :
        Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul b0.toNat 256)
          b1.toNat) 256) b2.toNat) 256) b3.toNat =
          (beU32OfBytes [b0, b1, b2, b3]).toNat := beU32_4bytes b0 b1 b2 b3
    rw [hw]
    have hrange : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange]
    simp only [List.map_cons, List.map_map, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    have h0 :
        ((b0 :: b1 :: b2 :: b3 :: rest).drop (4 * 0)).take 4 =
          [b0, b1, b2, b3] := rfl
    rw [h0]
    congr 2
  | _ + 1, [], _, _, h => by cases h
  | _ + 1, [_], _, _, h => by cases h
  | _ + 1, [_, _], _, _, h => by cases h
  | _ + 1, [_, _, _], _, _, h => by cases h

private theorem list_len16_destr {α : Type} :
    ∀ (l : List α), l.length = 16 →
      ∃ u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15,
        l = [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13,
          u14, u15] := by
  intro l h
  rcases l with _ | ⟨u0, l⟩; · simp at h
  rcases l with _ | ⟨u1, l⟩; · simp at h
  rcases l with _ | ⟨u2, l⟩; · simp at h
  rcases l with _ | ⟨u3, l⟩; · simp at h
  rcases l with _ | ⟨u4, l⟩; · simp at h
  rcases l with _ | ⟨u5, l⟩; · simp at h
  rcases l with _ | ⟨u6, l⟩; · simp at h
  rcases l with _ | ⟨u7, l⟩; · simp at h
  rcases l with _ | ⟨u8, l⟩; · simp at h
  rcases l with _ | ⟨u9, l⟩; · simp at h
  rcases l with _ | ⟨u10, l⟩; · simp at h
  rcases l with _ | ⟨u11, l⟩; · simp at h
  rcases l with _ | ⟨u12, l⟩; · simp at h
  rcases l with _ | ⟨u13, l⟩; · simp at h
  rcases l with _ | ⟨u14, l⟩; · simp at h
  rcases l with _ | ⟨u15, l⟩; · simp at h
  rcases l with _ | ⟨_, _⟩
  · exact ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14,
      u15, rfl⟩
  · simp at h

private theorem sha256SchedLoop_spec :
    ∀ (m k : Nat) (ws : List (BitVec 32)),
      ws.length = 16 + k →
      sha256SchedLoop m (ws.map BitVec.toNat).reverse =
        (((List.range' k m).foldl (fun acc i =>
          let w16_back := acc.getD i 0#32
          let w15_back := acc.getD (i + 1) 0#32
          let w7_back  := acc.getD (i + 9) 0#32
          let w2_back  := acc.getD (i + 14) 0#32
          acc ++
            [w16_back + sha256SmallSigma0 w15_back + w7_back +
              sha256SmallSigma1 w2_back]) ws).map BitVec.toNat).reverse
  | 0, _, _, _ => rfl
  | m + 1, k, ws, hlen => by
    have hdropLen : (ws.drop k).length = 16 := by simp [hlen]
    rcases list_len16_destr (ws.drop k) hdropLen with
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15,
        hdrop⟩
    have hsplit : ws = ws.take k ++
        [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14,
          u15] := by
      rw [← hdrop, List.take_append_drop]
    have htakeLen : (ws.take k).length = k := by simp [hlen]
    have hget : ∀ j (u : BitVec 32),
        ([u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14,
          u15].getD j 0#32) = u →
        ws.getD (k + j) 0#32 = u := by
      intro j u hu
      conv_lhs => rw [hsplit]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), htakeLen, Nat.add_sub_cancel_left]
      simpa only [List.getD_eq_getElem?_getD] using hu
    have g0 : ws.getD k 0#32 = u0 := by simpa using hget 0 u0 rfl
    have g1 : ws.getD (k + 1) 0#32 = u1 := hget 1 u1 rfl
    have g9 : ws.getD (k + 9) 0#32 = u9 := hget 9 u9 rfl
    have g14 : ws.getD (k + 14) 0#32 = u14 := hget 14 u14 rfl
    have hrev :
        (ws.map BitVec.toNat).reverse =
          u15.toNat :: u14.toNat :: u13.toNat :: u12.toNat :: u11.toNat ::
          u10.toNat :: u9.toNat :: u8.toNat :: u7.toNat :: u6.toNat ::
          u5.toNat :: u4.toNat :: u3.toNat :: u2.toNat :: u1.toNat ::
          u0.toNat :: ((ws.take k).map BitVec.toNat).reverse := by
      conv_lhs => rw [hsplit]
      simp [List.map_append, List.reverse_append]
    let next : BitVec 32 :=
      u0 + sha256SmallSigma0 u1 + u9 + sha256SmallSigma1 u14
    have hnext :
        Nat.mod
          (Nat.add (Nat.add (Nat.add u0.toNat (s256SmallS0N u1.toNat))
            u9.toNat) (s256SmallS1N u14.toNat))
          4294967296 = next.toNat := by
      rw [s256SmallS0N_eq, s256SmallS1N_eq]
      change ((u0.toNat + (sha256SmallSigma0 u1).toNat + u9.toNat +
        (sha256SmallSigma1 u14).toNat) % 2 ^ 32) = next.toNat
      simp only [next, BitVec.toNat_add, Nat.mod_add_mod]
    have hstep :
        sha256SchedLoop (m + 1) (ws.map BitVec.toNat).reverse =
          sha256SchedLoop m (((ws ++ [next]).map BitVec.toNat).reverse) := by
      conv_lhs => rw [hrev]; unfold sha256SchedLoop
      rw [withForcedNat_eq, hnext, ← hrev]
      simp [List.map_append, List.reverse_append]
    rw [hstep, sha256SchedLoop_spec m (k + 1) (ws ++ [next]) (by simp [hlen]; omega)]
    simp only [List.range'_succ, List.foldl_cons, g0, g1, g9, g14, next]

private theorem sha256KNats_eq :
    sha256KNats = sha256K.map BitVec.toNat := by decide

private theorem sha256RoundsN_spec :
    ∀ (m i : Nat) (ks ws : List (BitVec 32))
      (a b c d e f g h : BitVec 32)
      {α : Type} (cont : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α),
      ks.length = i + m → ws.length = i + m →
      sha256RoundsN ((ks.drop i).map BitVec.toNat) ((ws.drop i).map BitVec.toNat)
        a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat cont =
      match (List.range' i m).foldl (fun cur j =>
          sha256Round cur (ks.getD j 0#32) (ws.getD j 0#32))
          [a, b, c, d, e, f, g, h] with
      | [a', b', c', d', e', f', g', h'] =>
        cont a'.toNat b'.toNat c'.toNat d'.toNat e'.toNat f'.toNat g'.toNat
          h'.toNat
      | _ => cont 0 0 0 0 0 0 0 0
  | 0, i, ks, ws, a, b, c, d, e, f, g, h, _, cont, hk, hw => by
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    rfl
  | m + 1, i, ks, ws, a, b, c, d, e, f, g, h, _, cont, hk, hw => by
    have hik : i < ks.length := by omega
    have hiw : i < ws.length := by omega
    have hdk : ks.drop i = ks[i] :: ks.drop (i + 1) :=
      List.drop_eq_getElem_cons hik
    have hdw : ws.drop i = ws[i] :: ws.drop (i + 1) :=
      List.drop_eq_getElem_cons hiw
    have hgk : ks.getD i 0#32 = ks[i] := by
      simp [List.getD_eq_getElem?_getD, hik]
    have hgw : ws.getD i 0#32 = ws[i] := by
      simp [List.getD_eq_getElem?_getD, hiw]
    rw [hdk, hdw, List.map_cons, List.map_cons]
    unfold sha256RoundsN
    rw [withForcedNat_eq, withForcedNat_eq, withForcedNat_eq]
    let t1 : BitVec 32 :=
      h + sha256BigSigma1 e + sha256Ch e f g + ks[i] + ws[i]
    let t2 : BitVec 32 := sha256BigSigma0 a + sha256Maj a b c
    let a' : BitVec 32 := t1 + t2
    let e' : BitVec 32 := d + t1
    have ht1 :
        Nat.mod
          (Nat.add (Nat.add (Nat.add (Nat.add h.toNat (s256BigS1N e.toNat))
            (s256ChN e.toNat f.toNat g.toNat)) ks[i].toNat) ws[i].toNat)
          4294967296 = t1.toNat := by
      rw [s256BigS1N_eq, s256ChN_eq]
      change ((h.toNat + (sha256BigSigma1 e).toNat + (sha256Ch e f g).toNat +
        ks[i].toNat + ws[i].toNat) % 2 ^ 32) = t1.toNat
      simp only [t1, BitVec.toNat_add, Nat.mod_add_mod]
    have ht2 :
        Nat.mod (Nat.add (s256BigS0N a.toNat) (s256MajN a.toNat b.toNat c.toNat))
          4294967296 = t2.toNat := by
      rw [s256BigS0N_eq, s256MajN_eq]
      change (((sha256BigSigma0 a).toNat + (sha256Maj a b c).toNat) % 2 ^ 32) =
        t2.toNat
      simp only [t2, BitVec.toNat_add]
    have ha' : Nat.mod (Nat.add t1.toNat t2.toNat) 4294967296 = a'.toNat := by
      simp only [a', BitVec.toNat_add]; rfl
    have he' : Nat.mod (Nat.add d.toNat t1.toNat) 4294967296 = e'.toNat := by
      simp only [e', BitVec.toNat_add]; rfl
    rw [ht1, ht2, ha', he']
    rw [sha256RoundsN_spec m (i + 1) ks ws a' a b c e' e f g cont
      (by omega) (by omega)]
    simp only [List.range'_succ, List.foldl_cons, hgk, hgw]
    have hr :
        sha256Round [a, b, c, d, e, f, g, h] ks[i] ws[i] =
          [a', a, b, c, e', e, f, g] := rfl
    rw [hr]

private theorem sha256Round_len8 (st : List (BitVec 32)) (k w : BitVec 32) :
    (sha256Round st k w).length = 8 := rfl

private theorem foldl_sha256Round_len8 (ks ws : List (BitVec 32))
    (js : List Nat) (st : List (BitVec 32)) (hst : st.length = 8) :
    (js.foldl (fun cur j => sha256Round cur (ks.getD j 0#32) (ws.getD j 0#32))
      st).length = 8 := by
  induction js generalizing st with
  | nil => exact hst
  | cons j js ih => exact ih _ rfl

private theorem list_len8_destr {α : Type} (l : List α) (h : l.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, l = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rcases l with _ | ⟨x0, l⟩; · simp at h
  rcases l with _ | ⟨x1, l⟩; · simp at h
  rcases l with _ | ⟨x2, l⟩; · simp at h
  rcases l with _ | ⟨x3, l⟩; · simp at h
  rcases l with _ | ⟨x4, l⟩; · simp at h
  rcases l with _ | ⟨x5, l⟩; · simp at h
  rcases l with _ | ⟨x6, l⟩; · simp at h
  rcases l with _ | ⟨x7, l⟩; · simp at h
  rcases l with _ | ⟨_, _⟩
  · exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
  · simp at h

private theorem bv32_add_mod_ofNat (x y : BitVec 32) :
    BitVec.ofNat 32 (Nat.mod (Nat.add x.toNat y.toNat) 4294967296) = x + y := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 32 ((x.toNat + y.toNat) % 2 ^ 32)).toNat = (x + y).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_add]

private theorem sha256CompressBlockFast_eq (st : List (BitVec 32))
    (block : List (BitVec 8)) :
    sha256CompressBlockFast st block = sha256CompressBlock st block := by
  unfold sha256CompressBlockFast
  cases st with
  | nil => rfl
  | cons b0 st1 =>
    cases st1 with
    | nil => rfl
    | cons b1 st2 =>
      cases st2 with
      | nil => rfl
      | cons b2 st3 =>
        cases st3 with
        | nil => rfl
        | cons b3 st4 =>
          cases st4 with
          | nil => rfl
          | cons b4 st5 =>
            cases st5 with
            | nil => rfl
            | cons b5 st6 =>
              cases st6 with
              | nil => rfl
              | cons b6 st7 =>
                cases st7 with
                | nil => rfl
                | cons b7 st8 =>
                  cases st8 with
                  | cons _ _ => rfl
                  | nil =>
                    cases hp : parseW16Loop 16 block [] with
                    | none => rfl
                    | some ws16Rev =>
                      simp only [withForcedNat_eq]
                      let w16 := (List.range 16).map fun i =>
                        beU32OfBytes ((block.drop (4 * i)).take 4)
                      have hw16Len : w16.length = 16 := by simp [w16]
                      have hws16 : ws16Rev = (w16.map BitVec.toNat).reverse := by
                        simpa [w16] using parseW16Loop_spec 16 block [] ws16Rev hp
                      have hsched :
                          (sha256SchedLoop 48 ws16Rev).reverse =
                            (sha256Schedule w16).map BitVec.toNat := by
                        rw [hws16, sha256SchedLoop_spec 48 0 w16 hw16Len,
                          List.reverse_reverse]
                        rfl
                      have hwsLen : (sha256Schedule w16).length = 64 := by
                        unfold sha256Schedule
                        have htake : (w16.take 16).length = 16 := by
                          rw [List.length_take, hw16Len]; decide
                        have hfold : ∀ (l : List Nat) (acc : List (BitVec 32)),
                            (l.foldl (fun ws i =>
                              let w16_back := ws.getD i 0#32
                              let w15_back := ws.getD (i + 1) 0#32
                              let w7_back  := ws.getD (i + 9) 0#32
                              let w2_back  := ws.getD (i + 14) 0#32
                              ws ++ [w16_back + sha256SmallSigma0 w15_back +
                                w7_back + sha256SmallSigma1 w2_back]) acc).length =
                              acc.length + l.length := by
                          intro l; induction l with
                          | nil => intro acc; simp
                          | cons _ tl ih =>
                            intro acc; rw [List.foldl_cons, ih]; simp; omega
                        rw [hfold, htake]; decide
                      have hkLen : sha256K.length = 64 := by decide
                      rw [hsched, sha256KNats_eq]
                      have hrounds := sha256RoundsN_spec 64 0 sha256K
                        (sha256Schedule w16) b0 b1 b2 b3 b4 b5 b6 b7
                        (fun a b c d e f g h =>
                          [BitVec.ofNat 32 (Nat.mod (Nat.add b0.toNat a) 4294967296),
                           BitVec.ofNat 32 (Nat.mod (Nat.add b1.toNat b) 4294967296),
                           BitVec.ofNat 32 (Nat.mod (Nat.add b2.toNat c) 4294967296),
                           BitVec.ofNat 32 (Nat.mod (Nat.add b3.toNat d) 4294967296),
                           BitVec.ofNat 32 (Nat.mod (Nat.add b4.toNat e) 4294967296),
                           BitVec.ofNat 32 (Nat.mod (Nat.add b5.toNat f) 4294967296),
                           BitVec.ofNat 32 (Nat.mod (Nat.add b6.toNat g) 4294967296),
                           BitVec.ofNat 32 (Nat.mod (Nat.add b7.toNat h) 4294967296)])
                        hkLen hwsLen
                      simp only [List.drop_zero] at hrounds
                      rw [hrounds]
                      let final := (List.range 64).foldl (fun cur i =>
                        sha256Round cur (sha256K.getD i 0#32)
                          ((sha256Schedule w16).getD i 0#32))
                        [b0, b1, b2, b3, b4, b5, b6, b7]
                      have hfinLen : final.length = 8 :=
                        foldl_sha256Round_len8 _ _ _ _ rfl
                      rcases list_len8_destr final hfinLen with
                        ⟨r0, r1, r2, r3, r4, r5, r6, r7, hfin⟩
                      have hrange64 : List.range' 0 64 = List.range 64 := rfl
                      unfold sha256CompressBlock
                      rw [hrange64]
                      change _ = (List.range 8).map fun i =>
                        [b0, b1, b2, b3, b4, b5, b6, b7].getD i 0#32 +
                          final.getD i 0#32
                      have hfin' :
                          (List.range 64).foldl (fun cur j =>
                            sha256Round cur (sha256K.getD j 0#32)
                              ((sha256Schedule w16).getD j 0#32))
                            [b0, b1, b2, b3, b4, b5, b6, b7] =
                            [r0, r1, r2, r3, r4, r5, r6, r7] := hfin
                      rw [hfin', hfin]
                      simp only [bv32_add_mod_ofNat]
                      rfl

def sha256CompressFast (st : ShaState) (block : List (BitVec 8)) : ShaState :=
  ⟨sha256CompressBlockFast st.toList block,
    by rw [sha256CompressBlockFast_eq]; exact sha256CompressBlock_length _ _⟩

theorem sha256CompressFast_eq : sha256CompressFast = sha256Compress := by
  rw [← sha256CompressState_eq_spqrSha256Compress]
  funext st block
  apply List.Vector.eq
  exact sha256CompressBlockFast_eq st.toList block

/-! ## 2. Forced-`BitVec 64` SHA-512 Compression -/

def beU64Fast (bs : List (BitVec 8)) : BitVec 64 :=
  match bs with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    withForcedNat
      (((((((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) *
          256 + b4.toNat) * 256 + b5.toNat) * 256 + b6.toNat) * 256 + b7.toNat)
      (BitVec.ofNat 64)
  | _ => beU64OfBytes bs

private theorem beU64Fast_eq (bs : List (BitVec 8)) :
    beU64Fast bs = beU64OfBytes bs := by
  have step (acc : BitVec 64) (b : BitVec 8) (hacc : acc.toNat < 2 ^ 56) :
      (acc <<< 8 ||| b.zeroExtend 64).toNat = acc.toNat * 256 + b.toNat := by
    have hsh : (acc <<< 8).toNat = acc.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hze : (b.zeroExtend 64).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
    have hand : ((acc <<< 8) &&& b.zeroExtend 64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hsh, hze]
      change _ = 0
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < 8
      · have h1 : (acc.toNat * 256).testBit i = false := by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftLeft_eq,
            Nat.testBit_shiftLeft]
          simp [Nat.not_le_of_lt hi]
        rw [h1, Bool.false_and]
      · have hlt : b.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, hze]
    exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
  unfold beU64Fast
  split
  · next b0 b1 b2 b3 b4 b5 b6 b7 =>
    rw [withForcedNat_eq]
    apply BitVec.eq_of_toNat_eq
    unfold beU64OfBytes
    simp only [List.foldl_cons, List.foldl_nil]
    have hz : (0#64).toNat = 0 := rfl
    let a0 := 0#64
    let a1 := a0 <<< 8 ||| b0.zeroExtend 64
    let a2 := a1 <<< 8 ||| b1.zeroExtend 64
    let a3 := a2 <<< 8 ||| b2.zeroExtend 64
    let a4 := a3 <<< 8 ||| b3.zeroExtend 64
    let a5 := a4 <<< 8 ||| b4.zeroExtend 64
    let a6 := a5 <<< 8 ||| b5.zeroExtend 64
    let a7 := a6 <<< 8 ||| b6.zeroExtend 64
    have h0 := b0.isLt; have h1 := b1.isLt
    have h2 := b2.isLt; have h3 := b3.isLt
    have h4 := b4.isLt; have h5 := b5.isLt
    have h6 := b6.isLt; have h7 := b7.isLt
    have s0 := step a0 b0 (by decide)
    have s1 := step a1 b1 (by rw [s0, hz]; omega)
    have s2 := step a2 b2 (by rw [s1, s0, hz]; omega)
    have s3 := step a3 b3 (by rw [s2, s1, s0, hz]; omega)
    have s4 := step a4 b4 (by rw [s3, s2, s1, s0, hz]; omega)
    have s5 := step a5 b5 (by rw [s4, s3, s2, s1, s0, hz]; omega)
    have s6 := step a6 b6 (by rw [s5, s4, s3, s2, s1, s0, hz]; omega)
    have s7 := step a7 b7 (by rw [s6, s5, s4, s3, s2, s1, s0, hz]; omega)
    change (BitVec.ofNat 64 _).toNat = (a7 <<< 8 ||| b7.zeroExtend 64).toNat
    rw [BitVec.toNat_ofNat, s7, s6, s5, s4, s3, s2, s1, s0, hz]
    have hlt :
        (((((((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) *
          256 + b4.toNat) * 256 + b5.toNat) * 256 + b6.toNat) * 256 + b7.toNat) <
          2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · rfl

def smallSigma0Fast (x : BitVec 64) : BitVec 64 :=
  xor64Fast (xor64Fast (rotr64Fast x 1) (rotr64Fast x 8)) (shr64Fast x 7)

def smallSigma1Fast (x : BitVec 64) : BitVec 64 :=
  xor64Fast (xor64Fast (rotr64Fast x 19) (rotr64Fast x 61)) (shr64Fast x 6)

def bigSigma0Fast (x : BitVec 64) : BitVec 64 :=
  xor64Fast (xor64Fast (rotr64Fast x 28) (rotr64Fast x 34)) (rotr64Fast x 39)

def bigSigma1Fast (x : BitVec 64) : BitVec 64 :=
  xor64Fast (xor64Fast (rotr64Fast x 14) (rotr64Fast x 18)) (rotr64Fast x 41)

def chFast (x y z : BitVec 64) : BitVec 64 :=
  xor64Fast (and64Fast x y) (and64Fast (not64Fast x) z)

def majFast (x y z : BitVec 64) : BitVec 64 :=
  xor64Fast (xor64Fast (and64Fast x y) (and64Fast x z)) (and64Fast y z)

def sha512ScheduleFast (w16 : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 64).foldl (fun ws i =>
    withForcedBV64
      (add64Fast
        (add64Fast
          (add64Fast (ws.getD i 0#64) (smallSigma0Fast (ws.getD (i + 1) 0#64)))
          (ws.getD (i + 9) 0#64))
        (smallSigma1Fast (ws.getD (i + 14) 0#64)))
      fun next => ws ++ [next])
    (forceListBV64 (w16.take 16) id)

def sha512RoundFast (st : List (BitVec 64)) (k w : BitVec 64) :
    List (BitVec 64) :=
  let a := st.getD 0 0#64; let b := st.getD 1 0#64
  let c := st.getD 2 0#64; let d := st.getD 3 0#64
  let e := st.getD 4 0#64; let f := st.getD 5 0#64
  let g := st.getD 6 0#64; let h := st.getD 7 0#64
  withForcedBV64
    (add64Fast
      (add64Fast (add64Fast (add64Fast h (bigSigma1Fast e)) (chFast e f g)) k) w)
    fun t1 =>
  let t2 := add64Fast (bigSigma0Fast a) (majFast a b c)
  withForcedBV64 (add64Fast t1 t2) fun a' =>
  withForcedBV64 (add64Fast d t1) fun e' => [a', a, b, c, e', e, f, g]

def sha512CompressBlockFast (st : List (BitVec 64)) (block : List (BitVec 8)) :
    List (BitVec 64) :=
  forceListBV64 st fun st0 =>
  forceListBV64
    (sha512ScheduleFast
      ((List.range 16).map fun i => beU64Fast ((block.drop (8 * i)).take 8)))
    fun ws =>
  forceListBV64
    ((List.range 80).foldl (fun cur i =>
      sha512RoundFast cur (withForcedBV64 (sha512K.getD i 0#64) id)
        (ws.getD i 0#64)) st0)
    fun final =>
  forceListBV64
    ((List.range 8).map fun i => add64Fast (st0.getD i 0#64) (final.getD i 0#64))
    id

private theorem sha512CompressBlockFast_eq (st : List (BitVec 64))
    (block : List (BitVec 8)) :
    sha512CompressBlockFast st block = sha512CompressBlock st block := by
  have hs0 : smallSigma0Fast = sha512SmallSigma0 := by
    funext x; unfold smallSigma0Fast sha512SmallSigma0
    simp only [xor64Fast_eq, shr64Fast_eq, rotr64Fast_eq x 1 (by decide),
      rotr64Fast_eq x 8 (by decide)]
  have hs1 : smallSigma1Fast = sha512SmallSigma1 := by
    funext x; unfold smallSigma1Fast sha512SmallSigma1
    simp only [xor64Fast_eq, shr64Fast_eq, rotr64Fast_eq x 19 (by decide),
      rotr64Fast_eq x 61 (by decide)]
  have hb0 : bigSigma0Fast = sha512BigSigma0 := by
    funext x; unfold bigSigma0Fast sha512BigSigma0
    simp only [xor64Fast_eq, rotr64Fast_eq x 28 (by decide),
      rotr64Fast_eq x 34 (by decide), rotr64Fast_eq x 39 (by decide)]
  have hb1 : bigSigma1Fast = sha512BigSigma1 := by
    funext x; unfold bigSigma1Fast sha512BigSigma1
    simp only [xor64Fast_eq, rotr64Fast_eq x 14 (by decide),
      rotr64Fast_eq x 18 (by decide), rotr64Fast_eq x 41 (by decide)]
  have hch : chFast = sha512Ch := by
    funext x y z; unfold chFast sha512Ch
    simp only [xor64Fast_eq, and64Fast_eq, not64Fast_eq]
  have hmaj : majFast = sha512Maj := by
    funext x y z; unfold majFast sha512Maj
    simp only [xor64Fast_eq, and64Fast_eq]
  have hsched : ∀ w16, sha512ScheduleFast w16 = sha512Schedule w16 := by
    intro w16; unfold sha512ScheduleFast sha512Schedule
    simp only [withForcedBV64_eq, forceListBV64_eq, id_eq, add64Fast_eq, hs0,
      hs1]
  have hround : sha512RoundFast = sha512Round := by
    funext cur k w; unfold sha512RoundFast sha512Round
    simp only [withForcedBV64_eq, add64Fast_eq, hb0, hb1, hch, hmaj]
  unfold sha512CompressBlockFast sha512CompressBlock
  simp only [withForcedBV64_eq, forceListBV64_eq, id_eq, add64Fast_eq,
    beU64Fast_eq, hsched, hround]

def sha512CompressFast (st : Sha512State) (block : List (BitVec 8)) :
    Sha512State :=
  ⟨sha512CompressBlockFast st.toList block,
    by simp [sha512CompressBlockFast, forceListBV64_eq]⟩

theorem sha512CompressFast_eq : sha512CompressFast = sha512CompressState := by
  funext st block
  apply List.Vector.eq
  exact sha512CompressBlockFast_eq st.toList block

/-! ## 3. Forced-`Nat` Ed25519 Arithmetic & `fastModelPrims` -/

private theorem modPowLoopFast_eq_ref :
    ∀ (fuel base exp m acc : Nat),
      modPowLoopFast fuel base exp m acc = modPowLoop fuel base exp m acc
  | 0, _, _, _, _ => rfl
  | fuel + 1, base, exp, m, acc => by
    simp only [modPowLoopFast, modPowLoop]
    split
    · rfl
    · simp only [CryptoFast.withForcedNat_eq, modPowLoopFast_eq_ref fuel]

def fpPowFast (a e : Nat) : Nat :=
  modPowLoopFast 256 (a % p25519) e p25519 1

private theorem fpPowFast_eq (a e : Nat) : fpPowFast a e = fpPow a e :=
  modPowLoopFast_eq_ref 256 (a % p25519) e p25519 1

private theorem fpInvFast_eq_ref (a : Nat) : fpInvFast a = fpInv a :=
  modPowLoopFast_eq_ref 256 (a % p25519) (p25519 - 2) p25519 1

def recoverXEvenFast (y : Nat) : Option Nat :=
  withForcedNat (fpSq y) fun y2 =>
  withForcedNat (fpSub y2 1) fun u =>
  withForcedNat (fpAdd (fpMul edD y2) 1) fun v =>
  withForcedNat (fpMul (fpSq v) v) fun v3 =>
  withForcedNat (fpMul (fpSq v3) v) fun v7 =>
  withForcedNat (fpMul (fpMul u v3) (fpPowFast (fpMul u v7) ((p25519 - 5) / 8)))
    fun r0 =>
  withForcedNat (fpMul v (fpSq r0)) fun check =>
  if check == u then
    some (if r0 % 2 == 1 then fpNeg r0 else r0)
  else if check == fpNeg u then
    withForcedNat (fpMul r0 sqrtM1) fun r1 =>
    some (if r1 % 2 == 1 then fpNeg r1 else r1)
  else none

private theorem recoverXEvenFast_eq (y : Nat) :
    recoverXEvenFast y = recoverXEven y := by
  unfold recoverXEvenFast recoverXEven
  simp only [withForcedNat_eq, fpPowFast_eq]

def montLiftEdFast (uBytes : List (BitVec 8)) (sign : BitVec 8) :
    Option EdPoint :=
  withForcedNat ((leBytesToNat (uBytes.take 32) % (2 ^ 255)) % p25519) fun u =>
  if u == p25519 - 1 then none
  else
    withForcedNat (fpMul (fpSub u 1) (fpInvFast (fpAdd u 1))) fun y =>
    (recoverXEvenFast y).map fun xEven =>
      ⟨if (sign &&& 1#8) == 1#8 then fpNeg xEven else xEven, y⟩

theorem montLiftEdFast_eq (uBytes : List (BitVec 8)) (sign : BitVec 8) :
    montLiftEdFast uBytes sign = SignalPqxdh.montLiftEd uBytes sign := by
  unfold montLiftEdFast SignalPqxdh.montLiftEd
  simp only [withForcedNat_eq, fpInvFast_eq_ref, recoverXEvenFast_eq]

def edExtAddFast (P Q : EdExtPoint) : EdExtPoint :=
  withForcedNat (fpMul (fpSub P.Y P.X) (fpSub Q.Y Q.X)) fun A =>
  withForcedNat (fpMul (fpAdd P.Y P.X) (fpAdd Q.Y Q.X)) fun B =>
  withForcedNat (fpMul P.T (fpMul edD2 Q.T)) fun C =>
  withForcedNat (fpMul P.Z (fpAdd Q.Z Q.Z)) fun D =>
  withForcedNat (fpSub B A) fun E =>
  withForcedNat (fpSub D C) fun F =>
  withForcedNat (fpAdd D C) fun G =>
  withForcedNat (fpAdd B A) fun H =>
  withForcedNat (fpMul E F) fun X =>
  withForcedNat (fpMul G H) fun Y =>
  withForcedNat (fpMul F G) fun Z =>
  withForcedNat (fpMul E H) fun T =>
  ⟨X, Y, Z, T⟩

private theorem edExtAddFast_eq (P Q : EdExtPoint) :
    edExtAddFast P Q = edExtAdd P Q := by
  unfold edExtAddFast edExtAdd
  simp only [withForcedNat_eq]

def edExtSmulLoopFast :
    Nat → Nat → EdExtPoint → EdExtPoint → EdExtPoint
  | 0, _, _, acc => acc
  | fuel + 1, n, P, acc =>
    if n == 0 then acc
    else
      let acc' := if n % 2 == 1 then edExtAddFast acc P else acc
      withForcedNat (n / 2) fun n' =>
      let P' := edExtAddFast P P
      edExtSmulLoopFast fuel n' P' acc'

private theorem edExtSmulLoopFast_eq :
    ∀ (fuel n : Nat) (P acc : EdExtPoint),
      edExtSmulLoopFast fuel n P acc = edExtSmulLoop fuel n P acc
  | 0, _, _, _ => rfl
  | fuel + 1, n, P, acc => by
    simp only [edExtSmulLoopFast, edExtSmulLoop]
    split
    · rfl
    · simp only [withForcedNat_eq, edExtAddFast_eq, edExtSmulLoopFast_eq fuel]

def edSmulFast (n : Nat) (P : EdPoint) : EdPoint :=
  let ext := edExtSmulLoopFast 256 n (edExtOfAffine P) edExtZero
  withForcedNat (fpInvFast ext.Z) fun zInv =>
  withForcedNat (fpMul ext.X zInv) fun x =>
  withForcedNat (fpMul ext.Y zInv) fun y =>
  ⟨x, y⟩

theorem edSmulFast_eq (n : Nat) (P : EdPoint) :
    edSmulFast n P = edSmul n P := by
  unfold edSmulFast edSmul edExtToAffine
  simp only [withForcedNat_eq, edExtSmulLoopFast_eq, fpInvFast_eq_ref]

def edAddFast (P Q : EdPoint) : EdPoint :=
  withForcedNat (fpMul P.x Q.y) fun x1y2 =>
  withForcedNat (fpMul P.y Q.x) fun y1x2 =>
  withForcedNat (fpMul P.y Q.y) fun y1y2 =>
  withForcedNat (fpMul P.x Q.x) fun x1x2 =>
  withForcedNat (fpMul edD (fpMul x1x2 y1y2)) fun dxxyy =>
  withForcedNat (fpMul (fpAdd x1y2 y1x2) (fpInvFast (fpAdd 1 dxxyy))) fun x3 =>
  withForcedNat (fpMul (fpAdd y1y2 x1x2) (fpInvFast (fpSub 1 dxxyy))) fun y3 =>
  ⟨x3, y3⟩

theorem edAddFast_eq (P Q : EdPoint) : edAddFast P Q = edAdd P Q := by
  unfold edAddFast edAdd
  simp only [withForcedNat_eq, fpInvFast_eq_ref]

def fastBlockLevelPrims (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    SignalPqxdh.Primitives :=
  { blockLevelPrims X W with
    montToEd := fun u s => montLiftEdFast (u8Vec 32 u).toList s.toBitVec
    isTorsionFree := fun P => edSmulFast edOrderL P == edZero
    doubleScalarMulBasepoint := fun h A s =>
      edAddFast
        (edSmulFast (leBytesToNat (u8Vec 32 h).toList) A)
        (edSmulFast (leBytesToNat (u8Vec 32 s).toList) edBasepoint) }

theorem fastBlockLevelPrims_eq (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    fastBlockLevelPrims X W = blockLevelPrims X W := by
  unfold fastBlockLevelPrims
  cases h : blockLevelPrims X W
  have h1 : (fun u (s : UInt8) => montLiftEdFast (u8Vec 32 u).toList s.toBitVec) =
      (fun u (s : UInt8) => SignalPqxdh.montLiftEd (u8Vec 32 u).toList s.toBitVec) := by
    funext u s; exact montLiftEdFast_eq _ _
  have h2 : (fun P => edSmulFast edOrderL P == edZero) =
      (fun P => edSmul edOrderL P == edZero) := by
    funext P; rw [edSmulFast_eq]
  have h3 : (fun h A s =>
      edAddFast (edSmulFast (leBytesToNat (u8Vec 32 h).toList) A)
        (edSmulFast (leBytesToNat (u8Vec 32 s).toList) edBasepoint)) =
      (fun h A s =>
        edAdd (edSmul (leBytesToNat (u8Vec 32 h).toList) A)
          (edSmul (leBytesToNat (u8Vec 32 s).toList) edBasepoint)) := by
    funext h A s; rw [edAddFast_eq, edSmulFast_eq, edSmulFast_eq]
  have hEq : blockLevelPrims X W =
      { blockLevelPrims X W with
        montToEd := fun u s =>
          SignalPqxdh.montLiftEd (u8Vec 32 u).toList s.toBitVec
        isTorsionFree := fun P => edSmul edOrderL P == edZero
        doubleScalarMulBasepoint := fun h A s =>
          edAdd (edSmul (leBytesToNat (u8Vec 32 h).toList) A)
            (edSmul (leBytesToNat (u8Vec 32 s).toList) edBasepoint) } := rfl
  rw [h1, h2, h3, ← h]
  exact hEq.symm

private theorem byteArray_toList_loop_eq (data : Array UInt8) :
    ∀ (i : Nat) (acc : List UInt8), i ≤ data.size →
      ByteArray.toList.loop ⟨data⟩ i acc = acc.reverse ++ data.toList.drop i := by
  intro i
  induction hrem : data.size - i generalizing i with
  | zero =>
    intro acc hi
    have heq : i = data.size := by omega
    subst heq
    rw [ByteArray.toList.loop.eq_1]
    have hns : ¬ (data.size < (⟨data⟩ : ByteArray).size) := by
      change ¬ (data.size < data.size); omega
    simp only [hns, ↓reduceIte]
    rw [List.drop_of_length_le (by simp), List.append_nil]
  | succ _ ih =>
    intro acc hi
    have hlt : i < data.size := by omega
    have hlts : i < (⟨data⟩ : ByteArray).size := hlt
    rw [ByteArray.toList.loop.eq_1]
    simp only [hlts, ↓reduceIte]
    rw [ih (i + 1) (by omega) ((⟨data⟩ : ByteArray).get! i :: acc) (by omega)]
    have hget :
        (⟨data⟩ : ByteArray).get! i = data.toList[i]'(by simpa using hlt) := by
      change data[i]! = data.toList[i]'(by simpa using hlt)
      simp [getElem!_pos data i hlt]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
      ← List.drop_eq_getElem_cons (by simpa using hlt)]

private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  rcases bs with ⟨data⟩
  rw [ByteArray.toList.eq_1, byteArray_toList_loop_eq data 0 [] (Nat.zero_le _)]
  simp

private theorem toUTF8_eq_flatMap (s : String) :
    s.toUTF8.toList = s.toList.flatMap String.utf8EncodeChar := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  have h1 : (s.toList.flatMap String.utf8EncodeChar).toByteArray =
      ⟨(s.toList.flatMap String.utf8EncodeChar).toArray⟩ := by
    ext1; exact List.data_toByteArray
  rw [byteArray_toList_eq_data_toList, h1]

def infoPqxdhFast : List UInt8 :=
  "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toList.map
    (fun c => UInt8.ofNat c.toNat)

def infoRatchetFast : List UInt8 :=
  "WhisperRatchet".toList.map (fun c => UInt8.ofNat c.toNat)

def infoMsgKeysFast : List UInt8 :=
  "WhisperMessageKeys".toList.map (fun c => UInt8.ofNat c.toNat)

theorem infoPqxdhFast_eq : infoPqxdhFast = SignalPqxdh.INFO_PQXDH := by
  unfold infoPqxdhFast SignalPqxdh.INFO_PQXDH
  rw [toUTF8_eq_flatMap]; rfl

theorem infoRatchetFast_eq : infoRatchetFast = SignalPqxdh.INFO_RATCHET := by
  unfold infoRatchetFast SignalPqxdh.INFO_RATCHET
  rw [toUTF8_eq_flatMap]; rfl

theorem infoMsgKeysFast_eq : infoMsgKeysFast = SignalPqxdh.INFO_MSG_KEYS := by
  unfold infoMsgKeysFast SignalPqxdh.INFO_MSG_KEYS
  rw [toUTF8_eq_flatMap]; rfl

def hkdfDerive96Fast (P : SignalPqxdh.Primitives)
    (secrets : SignalPqxdh.Bytes) : SignalPqxdh.DRKey :=
  SignalPqxdh.hkdfExpand96Ref P (SignalPqxdh.hkdfExtractRef P none secrets)
    infoPqxdhFast

def rootCreateChainFast (P : SignalPqxdh.Primitives)
    (rk dhRatchet : SignalPqxdh.Bytes) :
    SignalPqxdh.Bytes × SignalPqxdh.Bytes :=
  let prk := SignalPqxdh.hkdfExtractRef P (some rk) dhRatchet
  let t1 := SignalPqxdh.hmacSha256Ref P prk (infoRatchetFast ++ [0x01])
  let t2 := SignalPqxdh.hmacSha256Ref P prk (t1 ++ infoRatchetFast ++ [0x02])
  (t1, t2)

def deriveMsgKeysFast (P : SignalPqxdh.Primitives)
    (mkSeed : SignalPqxdh.Bytes) (spqrSalt? : Option SignalPqxdh.Bytes) :
    SignalPqxdh.MessageKeys :=
  let prk := SignalPqxdh.hkdfExtractRef P spqrSalt? mkSeed
  let t1 := SignalPqxdh.hmacSha256Ref P prk (infoMsgKeysFast ++ [0x01])
  let t2 := SignalPqxdh.hmacSha256Ref P prk (t1 ++ infoMsgKeysFast ++ [0x02])
  let t3 := SignalPqxdh.hmacSha256Ref P prk (t2 ++ infoMsgKeysFast ++ [0x03])
  { cipherKey := t1, macKey := t2, iv := t3.take 16 }

theorem hkdfDerive96Fast_eq (P : SignalPqxdh.Primitives) :
    hkdfDerive96Fast P = SignalPqxdh.hkdfDerive96Ref P := by
  funext s; unfold hkdfDerive96Fast SignalPqxdh.hkdfDerive96Ref
  rw [infoPqxdhFast_eq]

theorem rootCreateChainFast_eq (P : SignalPqxdh.Primitives) :
    rootCreateChainFast P = SignalPqxdh.rootCreateChainRef P := by
  funext rk dh; unfold rootCreateChainFast SignalPqxdh.rootCreateChainRef
  rw [infoRatchetFast_eq]

theorem deriveMsgKeysFast_eq (P : SignalPqxdh.Primitives) :
    deriveMsgKeysFast P = SignalPqxdh.deriveMsgKeysRef P := by
  funext mk sp; unfold deriveMsgKeysFast SignalPqxdh.deriveMsgKeysRef
  rw [infoMsgKeysFast_eq]

def fastModelPrims (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    SignalPqxdh.Primitives :=
  let B := fastBlockLevelPrims X W
  let B1 : SignalPqxdh.Primitives := { B with sha512 := SignalPqxdh.sha512Ref B }
  { B1 with
    sigVerify := SignalPqxdh.xeddsaVerifyRef B1
    isCanonical := SignalPqxdh.isCanonicalRef B1
    hkdfDerive96 := hkdfDerive96Fast B1
    rootCreateChain := rootCreateChainFast B1
    chainKdfSeed := SignalPqxdh.chainKdfSeedRef B1
    chainKdfNext := SignalPqxdh.chainKdfNextRef B1
    deriveMsgKeys := deriveMsgKeysFast B1
    aeadEnc := SignalPqxdh.aes256CbcHmacEncRef B1
    aeadDec := SignalPqxdh.aes256CbcHmacDecRef B1 }

theorem fastModelPrims_eq (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    fastModelPrims X W = modelPrims X W := by
  simp only [fastModelPrims, modelPrims, fastBlockLevelPrims_eq,
    hkdfDerive96Fast_eq, rootCreateChainFast_eq, deriveMsgKeysFast_eq]

def partyAddrABytes : List (BitVec 8) := [
  0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8,
  0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8 ]

def partyAddrBBytes : List (BitVec 8) := [
  0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8,
  0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8 ]

def partyAddrsAB : Option (List (BitVec 8)) :=
  some (partyAddrABytes ++ partyAddrBBytes)

def partyAddrsBA : Option (List (BitVec 8)) :=
  some (partyAddrBBytes ++ partyAddrABytes)

theorem serializedPartyAddresses_AB_eq :
    CryptoVerification.E2E.serializedPartyAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B =
      partyAddrsAB := by
  unfold CryptoVerification.E2E.serializedPartyAddresses
    CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
    CryptoVerification.LibsignalTripleRatchetRepr.utf8
  rw [toUTF8_eq_flatMap, toUTF8_eq_flatMap,
    CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
  decide +kernel

theorem serializedPartyAddresses_BA_eq :
    CryptoVerification.E2E.serializedPartyAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A =
      partyAddrsBA := by
  unfold CryptoVerification.E2E.serializedPartyAddresses
    CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
    CryptoVerification.LibsignalTripleRatchetRepr.utf8
  rw [toUTF8_eq_flatMap, toUTF8_eq_flatMap,
    CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
  decide +kernel

def fastSendAddrs : CryptoGames.Party → Option (List (BitVec 8))
  | .A => partyAddrsAB
  | .B => partyAddrsBA

def fastExpectedAddrs : CryptoGames.Party → Option (List (BitVec 8))
  | .A => partyAddrsBA
  | .B => partyAddrsAB

theorem fastSendAddrs_eq (W : PEParams) (P : CryptoGames.Party) :
    fastSendAddrs P =
      (CryptoVerification.E2E.pqxdhSessionParams W).sendAddrs P := by
  cases P <;>
    simp only [fastSendAddrs, CryptoVerification.E2E.pqxdhSessionParams,
      serializedPartyAddresses_AB_eq, serializedPartyAddresses_BA_eq] <;>
    rfl

theorem fastExpectedAddrs_eq (W : PEParams) (P : CryptoGames.Party) :
    fastExpectedAddrs P =
      (CryptoVerification.E2E.pqxdhSessionParams W).expectedAddrs P := by
  cases P <;>
    simp only [fastExpectedAddrs, CryptoVerification.E2E.pqxdhSessionParams,
      serializedPartyAddresses_AB_eq, serializedPartyAddresses_BA_eq] <;>
    rfl

/-! ## 4. Certified `fastPEParams = realPEParams` -/

def fastCryptoFull : CryptoGames.LibsignalSession.Crypto where
  F := sha256CompressFast
  E := CryptoGames.AES256.aes256Enc
  D := CryptoGames.AES256.aes256Dec
  X := x25519RefFast
  pubKey := x25519PubFast

theorem fastCryptoFull_eq_realCrypto : fastCryptoFull = realCrypto := by
  unfold fastCryptoFull realCrypto
  rw [sha256CompressFast_eq, x25519RefFast_eq, x25519PubFast_eq]

noncomputable def fastPqxdhPrims : PqxdhPrims where
  F512 := sha512CompressFast
  encaps := kyberEncapsHybrid
  decaps := kyberDecapsHybrid
  K := mlkem768Hybrid

theorem fastPqxdhPrims_eq_realPqxdhPrims : fastPqxdhPrims = realPqxdhPrims := by
  unfold fastPqxdhPrims realPqxdhPrims
  rw [sha512CompressFast_eq, kyberEncapsHybrid_eq, kyberDecapsHybrid_eq,
    mlkem768Hybrid_eq]

noncomputable def fastPEParams : PEParams := ⟨fastCryptoFull, fastPqxdhPrims⟩

theorem fastPEParams_eq_realPEParams : fastPEParams = realPEParams := by
  unfold fastPEParams realPEParams
  rw [fastCryptoFull_eq_realCrypto, fastPqxdhPrims_eq_realPqxdhPrims]

theorem fastModelPrims_eq_real (X : UnreachedPqxdhPrimitives) :
    fastModelPrims X fastPEParams = modelPrims X realPEParams := by
  rw [fastModelPrims_eq, fastPEParams_eq_realPEParams]

end BugInjection.Proofs.Computational.Tier1a.FastPEParams
