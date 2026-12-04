/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge

/-!
# Pure-`Nat` SHA-256 / HMAC / HKDF Evaluators for `-M 4096` Kernel Reduction (`RealShaNat.lean`)

Operates purely on forced GMP `Nat` values (`withForcedNat`) without constructing intermediate
`BitVec 32` (`Fin 4294967296`) proof terms or 1024-bit nibble tables inside the Lean kernel, and
proves exact equality with `hmacSha256Fast` / `ByteSpecs.hmacWith sha256CompressFast`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealShaNat

open CryptoGames.HMAC (chunks64 sha256IV sha256Pad sha256With toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open DY.Libsignal (HwBytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref
  (beBytesOfU32 beU32OfBytes sha256BigSigma0 sha256BigSigma1 sha256Ch sha256CompressBlock sha256K
   sha256Maj sha256Round sha256Schedule sha256SmallSigma0 sha256SmallSigma1)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math
  (chunks64_eq_map_range foldl_sha256CompressState_toList sha256CompressState
   toBEBytes_4_eq_beBytesOfU32)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
  (sha256CompressState_eq_spqrSha256Compress)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (forceListBV8 forceListBV8_eq withForcedNat withForcedNat_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast sha256CompressFast_eq_spqr)

def add32N (x y : Nat) : Nat :=
  withForcedNat (Nat.mod (Nat.add x y) 4294967296) id

def rotr32N (x s : Nat) : Nat :=
  let p := Nat.pow 2 s
  withForcedNat (Nat.add (Nat.div x p) (Nat.mul (Nat.mod x p) (Nat.pow 2 (Nat.sub 32 s)))) id

def sSig0N (x : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (rotr32N x 7) (rotr32N x 18)) (Nat.shiftRight x 3)) id
def sSig1N (x : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (rotr32N x 17) (rotr32N x 19)) (Nat.shiftRight x 10)) id
def bSig0N (x : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (rotr32N x 2) (rotr32N x 13)) (rotr32N x 22)) id
def bSig1N (x : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (rotr32N x 6) (rotr32N x 11)) (rotr32N x 25)) id
def chN (x y z : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.land x y) (Nat.land (Nat.sub 4294967295 x) z)) id
def majN (x y z : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (Nat.land x y) (Nat.land x z)) (Nat.land y z)) id

def sha256KNat : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private theorem sha256KNat_eq : sha256KNat = sha256K.map BitVec.toNat := rfl

def beU32Nat : List (BitVec 8) → Nat
  | [b0, b1, b2, b3] =>
    withForcedNat
      (Nat.add (Nat.mul b0.toNat 16777216)
        (Nat.add (Nat.mul b1.toNat 65536) (Nat.add (Nat.mul b2.toNat 256) b3.toNat))) id
  | bs => (beU32OfBytes bs).toNat

def sha256ScheduleNat (w16 : List Nat) : List Nat :=
  (List.range 48).foldl (fun ws i =>
    withForcedNat (add32N (add32N (add32N (ws.getD i 0) (sSig0N (ws.getD (i + 1) 0)))
      (ws.getD (i + 9) 0)) (sSig1N (ws.getD (i + 14) 0))) fun next =>
    ws ++ [next]) (w16.take 16)

def sha256RoundNat (st : List Nat) (k w : Nat) : List Nat :=
  let a := st.getD 0 0; let b := st.getD 1 0; let c := st.getD 2 0; let d := st.getD 3 0
  let e := st.getD 4 0; let f := st.getD 5 0; let g := st.getD 6 0; let h := st.getD 7 0
  let t1 := add32N (add32N (add32N (add32N h (bSig1N e)) (chN e f g)) k) w
  let t2 := add32N (bSig0N a) (majN a b c)
  withForcedNat (add32N t1 t2) fun a' =>
  withForcedNat (add32N d t1) fun e' =>
  [a', a, b, c, e', e, f, g]

def sha256BlockNat (st : List Nat) (block : List (BitVec 8)) : List Nat :=
  let w16 := (List.range 16).map fun i => beU32Nat ((block.drop (4 * i)).take 4)
  let ws := sha256ScheduleNat w16
  let st' := (List.range 64).foldl (fun cur i =>
    sha256RoundNat cur (sha256KNat.getD i 0) (ws.getD i 0)) st
  (List.range 8).map fun i => add32N (st.getD i 0) (st'.getD i 0)

def beBytes4Nat (w : Nat) : HwBytes :=
  [BitVec.ofNat 8 (Nat.div w 16777216),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 65536) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 256) 256),
   BitVec.ofNat 8 (Nat.mod w 256)]

def beBytes8Fast (n : Nat) : HwBytes :=
  let w := Nat.mod n 18446744073709551616
  [BitVec.ofNat 8 (Nat.div w 72057594037927936),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 281474976710656) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 1099511627776) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 4294967296) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 16777216) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 65536) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 256) 256),
   BitVec.ofNat 8 (Nat.mod w 256)]

def chunks64Fast (bs : HwBytes) : List HwBytes :=
  (List.range (bs.length / 64)).map fun i => (bs.drop (64 * i)).take 64

def xorByteFast (x c : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (Nat.xor x.toNat c.toNat)

def sha256PureFast (m : HwBytes) : HwBytes :=
  let pad := m ++ [0x80#8] ++ List.replicate ((119 - m.length % 64) % 64) 0#8 ++
    beBytes8Fast (8 * m.length)
  let st := (chunks64Fast pad).foldl sha256BlockNat
    [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  st.flatMap beBytes4Nat

def hmacPureFast (k m : HwBytes) : HwBytes :=
  forceListBV8 k fun k =>
  forceListBV8 m fun m =>
  let k' := if Nat.blt 64 k.length then sha256PureFast k else k
  let k0 := k' ++ List.replicate (64 - k'.length) 0#8
  forceListBV8 (sha256PureFast (k0.map (xorByteFast · 0x36#8) ++ m)) fun inner =>
  forceListBV8 (sha256PureFast (k0.map (xorByteFast · 0x5c#8) ++ inner)) id

def hkdfBlock1PureFast (prk info : HwBytes) : HwBytes :=
  hmacPureFast prk (info ++ [1#8])

def hkdfBlock2PureFast (prk info : HwBytes) : HwBytes :=
  forceListBV8 (hmacPureFast prk (info ++ [1#8])) fun t1 =>
  hmacPureFast prk (t1 ++ (info ++ [2#8]))

private theorem add32N_eq_toNat (x y : BitVec 32) :
    add32N x.toNat y.toNat = (x + y).toNat := by
  unfold add32N; rw [withForcedNat_eq, id_eq, BitVec.toNat_add]; rfl

private theorem rotr32N_eq_toNat (x : BitVec 32) (s : Nat) (hs : 0 < s ∧ s < 32) :
    rotr32N x.toNat s = (x.rotateRight s).toNat := by
  unfold rotr32N; rw [withForcedNat_eq, id_eq]
  change x.toNat / 2 ^ s + (x.toNat % 2 ^ s) * 2 ^ (32 - s) = (x.rotateRight s).toNat
  have hmod : s % 32 = s := Nat.mod_eq_of_lt hs.2
  rw [BitVec.toNat_rotateRight, hmod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hpow : (2 : Nat) ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hs.2)]
  have h1 : x.toNat / 2 ^ s < 2 ^ (32 - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← hpow]; exact x.isLt
  have hlt : x.toNat / 2 ^ s + (x.toNat % 2 ^ s) * 2 ^ (32 - s) < 2 ^ 32 := by
    have h2 := Nat.le_sub_one_of_lt (Nat.mod_lt x.toNat (Nat.two_pow_pos s))
    calc x.toNat / 2 ^ s + (x.toNat % 2 ^ s) * 2 ^ (32 - s)
      _ < 2 ^ (32 - s) + (2 ^ s - 1) * 2 ^ (32 - s) :=
          Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
      _ = (1 + (2 ^ s - 1)) * 2 ^ (32 - s) := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 ^ s * 2 ^ (32 - s) := by rw [Nat.add_sub_cancel' (Nat.two_pow_pos s)]
      _ = 2 ^ 32 := hpow.symm
  have hm2 : (x.toNat * 2 ^ (32 - s)) % 2 ^ 32 = (x.toNat % 2 ^ s) * 2 ^ (32 - s) := by
    have hdiv : x.toNat = 2 ^ s * (x.toNat / 2 ^ s) + x.toNat % 2 ^ s := (Nat.div_add_mod _ _).symm
    conv_lhs => rw [hdiv, Nat.add_mul, Nat.mul_right_comm (2 ^ s), ← hpow, Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
  rw [hm2]
  have hdisj : (x.toNat / 2 ^ s) &&& ((x.toNat % 2 ^ s) * 2 ^ (32 - s)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 32 - s
    · have hlow : ((x.toNat % 2 ^ s) * 2 ^ (32 - s)).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [Nat.not_le_of_lt hi]
      rw [hlow, Bool.and_false]
    · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))), Bool.false_and]
  have ha_lt : x.toNat / 2 ^ s < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  have hb_lt : (x.toNat % 2 ^ s) * 2 ^ (32 - s) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
  have hand0 : (BitVec.ofNat 32 (x.toNat / 2 ^ s) &&&
      BitVec.ofNat 32 ((x.toNat % 2 ^ s) * 2 ^ (32 - s))) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt, hdisj]; rfl
  have h := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hand0)
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt hlt] at h
  exact h

private theorem sSig0N_eq (x : BitVec 32) : sSig0N x.toNat = (sha256SmallSigma0 x).toNat := by
  unfold sSig0N sha256SmallSigma0
  rw [withForcedNat_eq, id_eq, rotr32N_eq_toNat x 7 (by decide), rotr32N_eq_toNat x 18 (by decide)]
  simp [BitVec.toNat_xor, BitVec.toNat_ushiftRight]

private theorem sSig1N_eq (x : BitVec 32) : sSig1N x.toNat = (sha256SmallSigma1 x).toNat := by
  unfold sSig1N sha256SmallSigma1
  rw [withForcedNat_eq, id_eq, rotr32N_eq_toNat x 17 (by decide), rotr32N_eq_toNat x 19 (by decide)]
  simp [BitVec.toNat_xor, BitVec.toNat_ushiftRight]

private theorem bSig0N_eq (x : BitVec 32) : bSig0N x.toNat = (sha256BigSigma0 x).toNat := by
  unfold bSig0N sha256BigSigma0
  rw [withForcedNat_eq, id_eq, rotr32N_eq_toNat x 2 (by decide), rotr32N_eq_toNat x 13 (by decide),
      rotr32N_eq_toNat x 22 (by decide)]
  simp [BitVec.toNat_xor]

private theorem bSig1N_eq (x : BitVec 32) : bSig1N x.toNat = (sha256BigSigma1 x).toNat := by
  unfold bSig1N sha256BigSigma1
  rw [withForcedNat_eq, id_eq, rotr32N_eq_toNat x 6 (by decide), rotr32N_eq_toNat x 11 (by decide),
      rotr32N_eq_toNat x 25 (by decide)]
  simp [BitVec.toNat_xor]

private theorem chN_eq (x y z : BitVec 32) :
    chN x.toNat y.toNat z.toNat = (sha256Ch x y z).toNat := by
  unfold chN sha256Ch
  rw [withForcedNat_eq, id_eq]
  change (x.toNat &&& y.toNat) ^^^ ((4294967295 - x.toNat) &&& z.toNat) = (x &&& y ^^^ ~~~x &&& z).toNat
  have hnot : 4294967295 - x.toNat = (~~~x).toNat := by rw [BitVec.toNat_not]
  rw [hnot]; simp [BitVec.toNat_xor, BitVec.toNat_and]

private theorem majN_eq (x y z : BitVec 32) :
    majN x.toNat y.toNat z.toNat = (sha256Maj x y z).toNat := by
  unfold majN sha256Maj; rw [withForcedNat_eq, id_eq]; simp [BitVec.toNat_xor, BitVec.toNat_and]

private theorem beU32Nat_eq (bs : List (BitVec 8)) :
    beU32Nat bs = (beU32OfBytes bs).toNat := by
  have step (acc : BitVec 32) (b : BitVec 8) (hacc : acc.toNat < 2 ^ 24) :
      (acc <<< 8 ||| b.zeroExtend 32).toNat = acc.toNat * 256 + b.toNat := by
    have hsh : (acc <<< 8).toNat = acc.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hze : (b.zeroExtend 32).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
    have hand : ((acc <<< 8) &&& b.zeroExtend 32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, hsh, hze]; change _ = 0
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]; by_cases hi : i < 8
      · have h1 : (acc.toNat * 256).testBit i = false := by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          simp [Nat.not_le_of_lt hi]
        rw [h1, Bool.false_and]
      · rw [Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))), Bool.and_false]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, hze]
    exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
  unfold beU32Nat; split
  · next b0 b1 b2 b3 =>
    rw [withForcedNat_eq, id_eq]
    change b0.toNat * 16777216 + (b1.toNat * 65536 + (b2.toNat * 256 + b3.toNat)) =
      (beU32OfBytes [b0, b1, b2, b3]).toNat
    unfold beU32OfBytes; simp only [List.foldl_cons, List.foldl_nil]
    have hz : (0#32).toNat = 0 := rfl
    have s0 := step 0#32 b0 (by decide)
    have s1 := step (0#32 <<< 8 ||| b0.zeroExtend 32) b1 (by rw [s0, hz]; have := b0.isLt; omega)
    have s2 := step ((0#32 <<< 8 ||| b0.zeroExtend 32) <<< 8 ||| b1.zeroExtend 32) b2
      (by rw [s1, s0, hz]; have := b0.isLt; have := b1.isLt; omega)
    have s3 := step (((0#32 <<< 8 ||| b0.zeroExtend 32) <<< 8 ||| b1.zeroExtend 32) <<< 8 ||| b2.zeroExtend 32) b3
      (by rw [s2, s1, s0, hz]; have := b0.isLt; have := b1.isLt; have := b2.isLt; omega)
    rw [s3, s2, s1, s0, hz]; omega
  · rfl

private theorem getD_map_toNat (xs : List (BitVec 32)) (i : Nat) :
    (xs.map BitVec.toNat).getD i 0 = (xs.getD i 0#32).toNat := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem sha256ScheduleNat_eq (w16 : List (BitVec 32)) :
    sha256ScheduleNat (w16.map BitVec.toNat) = (sha256Schedule w16).map BitVec.toNat := by
  unfold sha256ScheduleNat sha256Schedule
  rw [← List.map_take]
  generalize w16.take 16 = init
  suffices ∀ (idxs : List Nat) (acc : List (BitVec 32)),
      idxs.foldl (fun ws i =>
        withForcedNat (add32N (add32N (add32N (ws.getD i 0) (sSig0N (ws.getD (i + 1) 0)))
          (ws.getD (i + 9) 0)) (sSig1N (ws.getD (i + 14) 0))) fun next =>
        ws ++ [next]) (acc.map BitVec.toNat) =
      (idxs.foldl (fun ws i =>
        ws ++ [ws.getD i 0#32 + sha256SmallSigma0 (ws.getD (i + 1) 0#32) +
          ws.getD (i + 9) 0#32 + sha256SmallSigma1 (ws.getD (i + 14) 0#32)]) acc).map
        BitVec.toNat from this (List.range 48) init
  intro idxs
  induction idxs with
  | nil => intro _; rfl
  | cons i idxs ih =>
    intro acc
    rw [List.foldl_cons, List.foldl_cons]
    rw [withForcedNat_eq, getD_map_toNat, getD_map_toNat, getD_map_toNat, getD_map_toNat,
        sSig0N_eq, sSig1N_eq, add32N_eq_toNat, add32N_eq_toNat, add32N_eq_toNat]
    have happ := ih (acc ++ [acc.getD i 0#32 + sha256SmallSigma0 (acc.getD (i + 1) 0#32) +
        acc.getD (i + 9) 0#32 + sha256SmallSigma1 (acc.getD (i + 14) 0#32)])
    rw [List.map_append, List.map_singleton] at happ
    exact happ

private theorem sha256RoundNat_eq (st : List (BitVec 32)) (k w : BitVec 32) :
    sha256RoundNat (st.map BitVec.toNat) k.toNat w.toNat =
      (sha256Round st k w).map BitVec.toNat := by
  unfold sha256RoundNat sha256Round
  simp only [withForcedNat_eq, getD_map_toNat, bSig1N_eq, chN_eq, bSig0N_eq, majN_eq,
    add32N_eq_toNat, List.map_cons, List.map_nil]

theorem sha256BlockNat_eq (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256BlockNat (st.map BitVec.toNat) block =
      (sha256CompressBlock st block).map BitVec.toNat := by
  unfold sha256BlockNat sha256CompressBlock
  dsimp only
  have hw16 : ((List.range 16).map fun i => beU32Nat ((block.drop (4 * i)).take 4)) =
      ((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)).map BitVec.toNat := by
    rw [List.map_map]; congr 1; funext i; exact beU32Nat_eq _
  rw [hw16, sha256ScheduleNat_eq]
  generalize sha256Schedule ((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)) = ws
  have hfold : ∀ (idxs : List Nat) (cur : List (BitVec 32)),
      idxs.foldl (fun c i => sha256RoundNat c (sha256KNat.getD i 0)
        ((ws.map BitVec.toNat).getD i 0)) (cur.map BitVec.toNat) =
      (idxs.foldl (fun c i => sha256Round c (sha256K.getD i 0#32) (ws.getD i 0#32)) cur).map
        BitVec.toNat := by
    intro idxs
    induction idxs with
    | nil => intro _; rfl
    | cons i idxs ih =>
      intro cur
      rw [List.foldl_cons, List.foldl_cons, sha256KNat_eq]
      rw [getD_map_toNat, getD_map_toNat, sha256RoundNat_eq]
      exact ih _
  rw [hfold]
  generalize (List.range 64).foldl (fun c i => sha256Round c (sha256K.getD i 0#32) (ws.getD i 0#32)) st = st'
  rw [List.map_map]
  congr 1; funext i
  simp only [Function.comp_apply, getD_map_toNat, add32N_eq_toNat]

private theorem beBytes4Nat_eq (w : BitVec 32) :
    beBytes4Nat w.toNat = toBEBytes 4 w := by
  rw [toBEBytes_4_eq_beBytesOfU32]
  unfold beBytes4Nat beBytesOfU32
  change [BitVec.ofNat 8 (w.toNat / 16777216),
          BitVec.ofNat 8 (w.toNat / 65536 % 256),
          BitVec.ofNat 8 (w.toNat / 256 % 256),
          BitVec.ofNat 8 (w.toNat % 256)] =
    [(w >>> 24).truncate 8, (w >>> 16).truncate 8, (w >>> 8).truncate 8, (w >>> 0).truncate 8]
  have h1 : BitVec.ofNat 8 (w.toNat / 16777216) = (w >>> 24).truncate 8 := by
    apply BitVec.eq_of_toNat_eq; have := w.isLt
    simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : BitVec.ofNat 8 (w.toNat / 65536 % 256) = (w >>> 16).truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h3 : BitVec.ofNat 8 (w.toNat / 256 % 256) = (w >>> 8).truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h4 : BitVec.ofNat 8 (w.toNat % 256) = (w >>> 0).truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [h1, h2, h3, h4]

private theorem beBytes8Fast_eq (n : Nat) :
    beBytes8Fast n = toBEBytes 8 (BitVec.ofNat 64 n) := by
  unfold beBytes8Fast toBEBytes
  dsimp only
  change [BitVec.ofNat 8 ((n % 18446744073709551616) / 72057594037927936),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 281474976710656 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 1099511627776 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 4294967296 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 16777216 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 65536 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 256 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) % 256)] =
    List.ofFn fun j : Fin 8 => (BitVec.ofNat 64 n).extractLsb' (8 * (8 - 1 - j.val)) 8
  have hw : n % 18446744073709551616 = (BitVec.ofNat 64 n).toNat := by
    simp [BitVec.toNat_ofNat]
  rw [hw]
  generalize (BitVec.ofNat 64 n) = x
  change [BitVec.ofNat 8 (x.toNat / 72057594037927936),
          BitVec.ofNat 8 (x.toNat / 281474976710656 % 256),
          BitVec.ofNat 8 (x.toNat / 1099511627776 % 256),
          BitVec.ofNat 8 (x.toNat / 4294967296 % 256),
          BitVec.ofNat 8 (x.toNat / 16777216 % 256),
          BitVec.ofNat 8 (x.toNat / 65536 % 256),
          BitVec.ofNat 8 (x.toNat / 256 % 256),
          BitVec.ofNat 8 (x.toNat % 256)] =
    [x.extractLsb' 56 8, x.extractLsb' 48 8, x.extractLsb' 40 8, x.extractLsb' 32 8,
     x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8]
  have hex : ∀ (s : Nat), x.extractLsb' s 8 = BitVec.ofNat 8 ((x.toNat / 2 ^ s) % 256) := by
    intro s
    have htr : x.extractLsb' s 8 = (x >>> s).truncate 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [htr]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hex 56, hex 48, hex 40, hex 32, hex 24, hex 16, hex 8, hex 0]
  have h56 : (x.toNat / 72057594037927936) % 256 = x.toNat / 72057594037927936 :=
    Nat.mod_eq_of_lt (by have := x.isLt; omega)
  simp only [Nat.pow_zero, Nat.div_one]
  congr 2
  exact h56.symm

theorem sha256PureFast_eq (m : HwBytes) :
    sha256PureFast m = sha256With sha256CompressFast m := by
  have hF : sha256CompressFast = sha256CompressState :=
    sha256CompressFast_eq_spqr.trans sha256CompressState_eq_spqrSha256Compress.symm
  rw [hF]
  unfold sha256PureFast sha256With sha256Pad chunks64Fast
  dsimp only
  rw [beBytes8Fast_eq, ← chunks64_eq_map_range, foldl_sha256CompressState_toList]
  have hiv : ([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
               0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19] : List Nat) =
      sha256IV.toList.map BitVec.toNat := rfl
  rw [hiv]
  generalize chunks64 (m ++ [0x80#8] ++ List.replicate ((119 - m.length % 64) % 64) 0#8 ++
    toBEBytes 8 (BitVec.ofNat 64 (8 * m.length))) = blocks
  have hfold : ∀ (bs : List HwBytes) (st : List (BitVec 32)),
      bs.foldl sha256BlockNat (st.map BitVec.toNat) =
        (bs.foldl sha256CompressBlock st).map BitVec.toNat := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro st; simp only [List.foldl_cons, sha256BlockNat_eq]; exact ih _
  rw [hfold, List.flatMap_map]
  congr 1; funext w; exact beBytes4Nat_eq w

private theorem xorByteFast_eq (x c : BitVec 8) : xorByteFast x c = x ^^^ c := by
  apply BitVec.eq_of_toNat_eq
  unfold xorByteFast
  change (x.toNat ^^^ c.toNat) % 256 = (x ^^^ c).toNat
  rw [← BitVec.toNat_xor, Nat.mod_eq_of_lt (x ^^^ c).isLt]

theorem byteSpecs_hmacWith_eq (F : ShaCompress) (k m : HwBytes) :
    CryptoGames.HMAC.hmacWith F k m = ByteSpecs.hmacWith F k m := by
  unfold CryptoGames.HMAC.hmacWith ByteSpecs.hmacWith
    CryptoGames.HMAC.sha256With ByteSpecs.sha256With
    CryptoGames.HMAC.sha256Pad ByteSpecs.sha256Pad
    CryptoGames.HMAC.chunks64 ByteSpecs.chunks64
    CryptoGames.HMAC.sha256IV ByteSpecs.sha256IV
    CryptoGames.HMAC.toBEBytes ByteSpecs.toBEBytes
  rfl

theorem hmacPureFast_eq (k m : HwBytes) :
    hmacPureFast k m = hmacSha256Fast k m := by
  unfold hmacPureFast hmacSha256Fast
  simp only [forceListBV8_eq, id_eq, ← byteSpecs_hmacWith_eq]
  unfold CryptoGames.HMAC.hmacWith
  simp only [sha256PureFast_eq]
  have hxor36 : (fun b => xorByteFast b 0x36#8) = (· ^^^ 0x36#8) := by
    funext b; exact xorByteFast_eq b 0x36#8
  have hxor5c : (fun b => xorByteFast b 0x5c#8) = (· ^^^ 0x5c#8) := by
    funext b; exact xorByteFast_eq b 0x5c#8
  rw [hxor36, hxor5c]
  by_cases hlt : 64 < k.length
  · have hb : Nat.blt 64 k.length = true := Nat.blt_eq.mpr hlt
    simp only [hb, hlt, ↓reduceIte]; rfl
  · have hb : Nat.blt 64 k.length = false := Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    simp only [hb, hlt, Bool.false_eq_true, ↓reduceIte]; rfl

theorem hmacPureFast_eq_byteSpecs (k m : HwBytes) :
    hmacPureFast k m = ByteSpecs.hmacWith sha256CompressFast k m := by
  rw [hmacPureFast_eq]
  unfold hmacSha256Fast
  simp [forceListBV8_eq]

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealShaNat
