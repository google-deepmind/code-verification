/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
public import LibsignalBinary.Specifications.CryptoGames.RealParams
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge

/-!
# Fast Kernel-Reducible SHA-256, HMAC, and HKDF (`SynPqxdh.Sha256Fast`)

Image-free, `Symbolic`-free pure-`Nat` strict SHA-256 compression (`sha256CompressFast`),
`sha256WithFast`, `hmacWithFast`, and `hkdfFast`, proven equal to `realCrypto.F` and
`CryptoGames.HKDF.hkdf realCrypto.F` for ~95ms/block `rfl_kernel` evaluation.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynPqxdh.Sha256Fast

open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (sha256Compress)
open CryptoVerification.SignalSession (realCrypto)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressBlock_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref (
  beU32OfBytes sha256BigSigma0 sha256BigSigma1 sha256Ch sha256CompressBlock sha256K sha256Maj
  sha256Round sha256Schedule sha256SmallSigma0 sha256SmallSigma1
)

/-! ## 1. Strictness Combinators -/

@[expose] def withForcedNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  @Nat.casesOn (fun _ => α) n (k 0) (fun m => k (Nat.add m 1))

theorem withForcedNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    withForcedNat n k = k n := by
  cases n <;> rfl

@[expose] def withForcedBV8 {α : Type} (b : BitVec 8) (k : BitVec 8 → α) : α :=
  withForcedNat b.toNat fun n => k (BitVec.ofNat 8 n)

theorem withForcedBV8_eq {α : Type} (b : BitVec 8) (k : BitVec 8 → α) :
    withForcedBV8 b k = k b := by
  unfold withForcedBV8; rw [withForcedNat_eq]
  rw [show BitVec.ofNat 8 b.toNat = b from
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt])]

@[expose] def withForcedBV32 {α : Type} (x : BitVec 32) (k : BitVec 32 → α) : α :=
  withForcedNat x.toNat fun n => k (BitVec.ofNat 32 n)

theorem withForcedBV32_eq {α : Type} (x : BitVec 32) (k : BitVec 32 → α) :
    withForcedBV32 x k = k x := by
  unfold withForcedBV32; rw [withForcedNat_eq]
  rw [show BitVec.ofNat 32 x.toNat = x from
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])]

@[expose] def withForcedBV128 {α : Type} (x : BitVec 128) (k : BitVec 128 → α) : α :=
  withForcedNat x.toNat fun n => k (BitVec.ofNat 128 n)

theorem withForcedBV128_eq {α : Type} (x : BitVec 128) (k : BitVec 128 → α) :
    withForcedBV128 x k = k x := by
  unfold withForcedBV128; rw [withForcedNat_eq]
  rw [show BitVec.ofNat 128 x.toNat = x from
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])]

@[expose] def withForcedBV256 {α : Type} (x : BitVec 256) (k : BitVec 256 → α) : α :=
  withForcedNat x.toNat fun n => k (BitVec.ofNat 256 n)

theorem withForcedBV256_eq {α : Type} (x : BitVec 256) (k : BitVec 256 → α) :
    withForcedBV256 x k = k x := by
  unfold withForcedBV256; rw [withForcedNat_eq]
  rw [show BitVec.ofNat 256 x.toNat = x from
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])]

@[expose] def withForcedBytes {α : Type} : List (BitVec 8) → (List (BitVec 8) → α) → α
  | [], k => k []
  | b :: bs, k => withForcedBV8 b fun b' => withForcedBytes bs fun bs' => k (b' :: bs')

theorem withForcedBytes_eq {α : Type} (bs : List (BitVec 8)) (k : List (BitVec 8) → α) :
    withForcedBytes bs k = k bs := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih => unfold withForcedBytes; rw [withForcedBV8_eq, ih]

/-! ## 2. Kernel-Native `Nat` SHA-256 Compression -/

@[expose] def M32 : Nat := 4294967296

@[expose] def rotr32N (a s : Nat) : Nat :=
  Nat.lor (Nat.shiftRight a s) (Nat.mod (Nat.shiftLeft a (Nat.sub 32 s)) M32)

@[expose] def s0N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 7) (rotr32N x 18)) (Nat.shiftRight x 3)

@[expose] def s1N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 17) (rotr32N x 19)) (Nat.shiftRight x 10)

@[expose] def b0N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 2) (rotr32N x 13)) (rotr32N x 22)

@[expose] def b1N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 6) (rotr32N x 11)) (rotr32N x 25)

@[expose] def chN (x y z : Nat) : Nat :=
  Nat.xor (Nat.land x y) (Nat.land (Nat.sub 4294967295 x) z)

@[expose] def majN (x y z : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.land x y) (Nat.land x z)) (Nat.land y z)

@[expose] def beU32Nat (bs : List (BitVec 8)) : Nat :=
  match bs with
  | [b0, b1, b2, b3] =>
    Nat.add (Nat.add (Nat.add (Nat.mul b0.toNat 16777216) (Nat.mul b1.toNat 65536))
      (Nat.mul b2.toNat 256)) b3.toNat
  | _ => (beU32OfBytes bs).toNat

@[expose] def sha256KNat : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[expose] def schedNat : Nat → List Nat → List Nat
  | 0, revWs => revWs.reverse
  | n + 1, revWs =>
    match revWs with
    | w15 :: w14 :: w13 :: w12 :: w11 :: w10 :: w9 :: w8 ::
      w7 :: w6 :: w5 :: w4 :: w3 :: w2 :: w1 :: w0 :: rest =>
      withForcedNat (Nat.mod (Nat.add (Nat.add (Nat.add w0 (s0N w1)) w9) (s1N w14)) M32) fun next =>
        schedNat n (next :: w15 :: w14 :: w13 :: w12 :: w11 :: w10 :: w9 :: w8 ::
          w7 :: w6 :: w5 :: w4 :: w3 :: w2 :: w1 :: w0 :: rest)
    | _ => revWs.reverse

@[expose] def loopNat (a b c d e f g h : Nat) : List Nat → List Nat → List Nat
  | k :: ks, w :: ws =>
    withForcedNat (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add h (b1N e)) (chN e f g)) k) w) M32)
      fun t1 =>
    withForcedNat (Nat.mod (Nat.add t1 (Nat.add (b0N a) (majN a b c))) M32) fun a' =>
    withForcedNat (Nat.mod (Nat.add d t1) M32) fun e' =>
      loopNat a' a b c e' e f g ks ws
  | _, _ => [a, b, c, d, e, f, g, h]

@[expose] def sha256CompressBlockFast (st : List (BitVec 32)) (block : List (BitVec 8)) :
    List (BitVec 32) :=
  match st with
  | [a0, b0, c0, d0, e0, f0, g0, h0] =>
    withForcedNat a0.toNat fun na0 => withForcedNat b0.toNat fun nb0 =>
    withForcedNat c0.toNat fun nc0 => withForcedNat d0.toNat fun nd0 =>
    withForcedNat e0.toNat fun ne0 => withForcedNat f0.toNat fun nf0 =>
    withForcedNat g0.toNat fun ng0 => withForcedNat h0.toNat fun nh0 =>
    let w16 := (List.range 16).map fun i => beU32Nat ((block.drop (4 * i)).take 4)
    let ws := schedNat 48 w16.reverse
    match loopNat na0 nb0 nc0 nd0 ne0 nf0 ng0 nh0 sha256KNat ws with
    | [a1, b1, c1, d1, e1, f1, g1, h1] =>
      [BitVec.ofNat 32 (Nat.add na0 a1), BitVec.ofNat 32 (Nat.add nb0 b1),
       BitVec.ofNat 32 (Nat.add nc0 c1), BitVec.ofNat 32 (Nat.add nd0 d1),
       BitVec.ofNat 32 (Nat.add ne0 e1), BitVec.ofNat 32 (Nat.add nf0 f1),
       BitVec.ofNat 32 (Nat.add ng0 g1), BitVec.ofNat 32 (Nat.add nh0 h1)]
    | _ => sha256CompressBlock st block
  | _ => sha256CompressBlock st block

private theorem rotr32N_eq (x : BitVec 32) (s : Nat) (hs : 0 < s ∧ s < 32) :
    rotr32N x.toNat s = (x.rotateRight s).toNat := by
  unfold rotr32N M32
  rw [BitVec.toNat_rotateRight, Nat.mod_eq_of_lt hs.2]; rfl

private theorem not_toNat_eq (x : BitVec 32) : Nat.sub 4294967295 x.toNat = (~~~x).toNat := by
  change 4294967295 - x.toNat = (~~~x).toNat; bv_omega

private theorem s0N_eq (x : BitVec 32) : s0N x.toNat = (sha256SmallSigma0 x).toNat := by
  unfold s0N sha256SmallSigma0
  rw [rotr32N_eq x 7 (by decide), rotr32N_eq x 18 (by decide)]
  simp only [BitVec.toNat_xor, BitVec.toNat_ushiftRight]; rfl

private theorem s1N_eq (x : BitVec 32) : s1N x.toNat = (sha256SmallSigma1 x).toNat := by
  unfold s1N sha256SmallSigma1
  rw [rotr32N_eq x 17 (by decide), rotr32N_eq x 19 (by decide)]
  simp only [BitVec.toNat_xor, BitVec.toNat_ushiftRight]; rfl

private theorem b0N_eq (x : BitVec 32) : b0N x.toNat = (sha256BigSigma0 x).toNat := by
  unfold b0N sha256BigSigma0
  rw [rotr32N_eq x 2 (by decide), rotr32N_eq x 13 (by decide), rotr32N_eq x 22 (by decide)]
  simp only [BitVec.toNat_xor]; rfl

private theorem b1N_eq (x : BitVec 32) : b1N x.toNat = (sha256BigSigma1 x).toNat := by
  unfold b1N sha256BigSigma1
  rw [rotr32N_eq x 6 (by decide), rotr32N_eq x 11 (by decide), rotr32N_eq x 25 (by decide)]
  simp only [BitVec.toNat_xor]; rfl

private theorem chN_eq (x y z : BitVec 32) :
    chN x.toNat y.toNat z.toNat = (sha256Ch x y z).toNat := by
  unfold chN sha256Ch
  rw [not_toNat_eq]
  simp only [BitVec.toNat_xor, BitVec.toNat_and]; rfl

private theorem majN_eq (x y z : BitVec 32) :
    majN x.toNat y.toNat z.toNat = (sha256Maj x y z).toNat := by
  unfold majN sha256Maj
  simp only [BitVec.toNat_xor, BitVec.toNat_and]; rfl

private theorem beU32Nat_eq (bs : List (BitVec 8)) : beU32Nat bs = (beU32OfBytes bs).toNat := by
  have step (acc : BitVec 32) (b : BitVec 8) (hacc : acc.toNat < 2 ^ 24) :
      (acc <<< 8 ||| b.zeroExtend 32).toNat = acc.toNat * 256 + b.toNat := by
    have hsh : (acc <<< 8).toNat = acc.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hze : (b.zeroExtend 32).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
    have hand : ((acc <<< 8) &&& b.zeroExtend 32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, hsh, hze]; change _ = 0
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < 8
      · have h1 : (acc.toNat * 256).testBit i = false := by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          simp [Nat.not_le_of_lt hi]
        rw [h1, Bool.false_and]
      · rw [Nat.testBit_lt_two_pow
              (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))),
            Bool.and_false]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, hze]
    exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
  unfold beU32Nat; split
  · next b0 b1 b2 b3 =>
    unfold beU32OfBytes; simp only [List.foldl_cons, List.foldl_nil]
    have hz : (0#32).toNat = 0 := rfl
    have s0 := step 0#32 b0 (by decide)
    have s1 := step (0#32 <<< 8 ||| b0.zeroExtend 32) b1 (by rw [s0, hz]; have := b0.isLt; omega)
    have s2 := step ((0#32 <<< 8 ||| b0.zeroExtend 32) <<< 8 ||| b1.zeroExtend 32) b2
      (by rw [s1, s0, hz]; have := b0.isLt; have := b1.isLt; omega)
    have s3 := step (((0#32 <<< 8 ||| b0.zeroExtend 32) <<< 8 ||| b1.zeroExtend 32) <<< 8 |||
        b2.zeroExtend 32) b3
      (by rw [s2, s1, s0, hz]; have := b0.isLt; have := b1.isLt; have := b2.isLt; omega)
    rw [s3, s2, s1, s0, hz]
    change b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat = _; omega
  · rfl

private theorem sha256KNat_eq : sha256KNat = sha256K.map BitVec.toNat := by decide

private theorem list_split16 : ∀ (xs : List (BitVec 32)), 16 ≤ xs.length →
    ∃ w15 w14 w13 w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 rest,
      xs = w15 :: w14 :: w13 :: w12 :: w11 :: w10 :: w9 :: w8 ::
        w7 :: w6 :: w5 :: w4 :: w3 :: w2 :: w1 :: w0 :: rest
  | w15 :: w14 :: w13 :: w12 :: w11 :: w10 :: w9 :: w8 ::
    w7 :: w6 :: w5 :: w4 :: w3 :: w2 :: w1 :: w0 :: rest, _ =>
    ⟨w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0, rest, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], h => by simp at h

private theorem schedNat_eq :
    ∀ (n : Nat) (acc : List (BitVec 32)), 16 ≤ acc.length →
      schedNat n (acc.reverse.map BitVec.toNat) =
        ((List.range' (acc.length - 16) n).foldl (fun ws i =>
          ws ++ [ws.getD i 0#32 + sha256SmallSigma0 (ws.getD (i + 1) 0#32) +
            ws.getD (i + 9) 0#32 + sha256SmallSigma1 (ws.getD (i + 14) 0#32)])
          acc).map BitVec.toNat
  | 0, acc, _ => by
    unfold schedNat
    rw [List.range'_zero, List.foldl_nil, ← List.map_reverse, List.reverse_reverse]
  | n + 1, acc, hlen => by
    have hrev_len : 16 ≤ acc.reverse.length := by simp [hlen]
    obtain ⟨w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0, rest, hrev⟩ :=
      list_split16 acc.reverse hrev_len
    have hacc : acc = rest.reverse ++ [w0, w1, w2, w3, w4, w5, w6, w7,
        w8, w9, w10, w11, w12, w13, w14, w15] := by
      have := congrArg List.reverse hrev
      simpa using this
    have hm : acc.length - 16 = rest.reverse.length := by rw [hacc]; simp
    have hget (j : Nat) (hj : j < 16) :
        acc.getD (acc.length - 16 + j) 0#32 =
          [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15].getD j 0#32 := by
      rw [hm, hacc]; simp only [List.getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have hg0 : acc.getD (acc.length - 16) 0#32 = w0 := by simpa using hget 0 (by decide)
    have hg1 : acc.getD (acc.length - 16 + 1) 0#32 = w1 := hget 1 (by decide)
    have hg9 : acc.getD (acc.length - 16 + 9) 0#32 = w9 := hget 9 (by decide)
    have hg14 : acc.getD (acc.length - 16 + 14) 0#32 = w14 := hget 14 (by decide)
    let nextBV : BitVec 32 := w0 + sha256SmallSigma0 w1 + w9 + sha256SmallSigma1 w14
    have hnext : Nat.mod (Nat.add (Nat.add (Nat.add w0.toNat (s0N w1.toNat)) w9.toNat)
        (s1N w14.toNat)) M32 = nextBV.toNat := by
      rw [s0N_eq, s1N_eq]; dsimp only [nextBV, M32]
      simp only [BitVec.toNat_add]
      change (w0.toNat + (sha256SmallSigma0 w1).toNat + w9.toNat + (sha256SmallSigma1 w14).toNat) %
        2 ^ 32 = _
      rw [Nat.add_mod, Nat.add_mod (_ % _), Nat.add_mod (_ % _), Nat.mod_mod, Nat.mod_mod]
      simp [Nat.add_mod]
    unfold schedNat; rw [hrev]
    simp only [List.map_cons, withForcedNat_eq, hnext]
    have hrev_next : nextBV.toNat :: w15.toNat :: w14.toNat :: w13.toNat :: w12.toNat ::
        w11.toNat :: w10.toNat :: w9.toNat :: w8.toNat :: w7.toNat :: w6.toNat :: w5.toNat ::
        w4.toNat :: w3.toNat :: w2.toNat :: w1.toNat :: w0.toNat :: rest.map BitVec.toNat =
        (acc ++ [nextBV]).reverse.map BitVec.toNat := by
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hrev]; rfl
    rw [hrev_next, schedNat_eq n (acc ++ [nextBV]) (by simp; omega)]
    rw [List.range'_succ, List.foldl_cons, hg0, hg1, hg9, hg14]
    have hl1 : (acc ++ [nextBV]).length - 16 = acc.length - 16 + 1 := by simp; omega
    rw [hl1]

private theorem loopNat_eq :
    ∀ (ks ws : List (BitVec 32)) (a b c d e f g h : BitVec 32), ks.length = ws.length →
      loopNat a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
        (ks.map BitVec.toNat) (ws.map BitVec.toNat) =
        ((List.range ks.length).foldl
          (fun cur i => sha256Round cur (ks.getD i 0#32) (ws.getD i 0#32))
          [a, b, c, d, e, f, g, h]).map BitVec.toNat
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | k :: ks, w :: ws, a, b, c, d, e, f, g, h, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, loopNat, withForcedNat_eq]
    let t1 : BitVec 32 := h + sha256BigSigma1 e + sha256Ch e f g + k + w
    let t2 : BitVec 32 := sha256BigSigma0 a + sha256Maj a b c
    let a' : BitVec 32 := t1 + t2
    let e' : BitVec 32 := d + t1
    have ht1 : Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add h.toNat (b1N e.toNat))
        (chN e.toNat f.toNat g.toNat)) k.toNat) w.toNat) M32 = t1.toNat := by
      rw [b1N_eq, chN_eq]; dsimp only [t1, M32]
      simp only [BitVec.toNat_add]
      change (h.toNat + (sha256BigSigma1 e).toNat + (sha256Ch e f g).toNat + k.toNat + w.toNat) %
        2 ^ 32 = _
      simp [Nat.add_mod]
    have ha' : Nat.mod (Nat.add t1.toNat (Nat.add (b0N a.toNat) (majN a.toNat b.toNat c.toNat)))
        M32 = a'.toNat := by
      rw [b0N_eq, majN_eq]; dsimp only [a', t2, M32]
      simp only [BitVec.toNat_add]
      change (t1.toNat + ((sha256BigSigma0 a).toNat + (sha256Maj a b c).toNat)) % 2 ^ 32 = _
      simp [Nat.add_mod]
    have he' : Nat.mod (Nat.add d.toNat t1.toNat) M32 = e'.toNat := by
      dsimp only [e', M32]; rw [BitVec.toNat_add]; rfl
    rw [ht1, ha', he', loopNat_eq ks ws a' a b c e' e f g hlen]
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    rfl
  | [], _ :: _, _, _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, h => by simp at h

theorem sha256CompressBlockFast_eq (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256CompressBlockFast st block = sha256CompressBlock st block := by
  unfold sha256CompressBlockFast
  split
  · next a0 b0 c0 d0 e0 f0 g0 h0 =>
    simp only [withForcedNat_eq]
    unfold sha256CompressBlock; dsimp only
    have hw16 : ((List.range 16).map fun i => beU32Nat ((block.drop (4 * i)).take 4)).reverse =
        (((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)).reverse).map
          BitVec.toNat := by
      rw [List.map_reverse]; congr 1
      simp only [List.map_map, Function.comp_def, beU32Nat_eq]
    rw [hw16]
    have hw16_len : ((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)).length =
        16 := by simp
    generalize ((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)) = w16bv
      at hw16_len ⊢
    have hws_eq : schedNat 48 (w16bv.reverse.map BitVec.toNat) =
        (sha256Schedule w16bv).map BitVec.toNat := by
      rw [schedNat_eq 48 w16bv (by omega)]
      unfold sha256Schedule
      rw [List.take_of_length_le (by omega), hw16_len, Nat.sub_self,
          show List.range' 0 48 = List.range 48 from rfl]
    have hws_len : (sha256Schedule w16bv).length = 64 := by
      have step : ∀ (xs : List Nat) (acc : List (BitVec 32)),
          (xs.foldl (fun ws i =>
            ws ++ [ws.getD i 0#32 + sha256SmallSigma0 (ws.getD (i + 1) 0#32) +
              ws.getD (i + 9) 0#32 + sha256SmallSigma1 (ws.getD (i + 14) 0#32)])
            acc).length = acc.length + xs.length := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons x xs ih => intro acc; rw [List.foldl_cons, ih]; simp; omega
      unfold sha256Schedule; rw [step]; simp [hw16_len]
    have hloop := loopNat_eq sha256K (sha256Schedule w16bv) a0 b0 c0 d0 e0 f0 g0 h0
      (by rw [hws_len]; rfl)
    have hk64 : sha256K.length = 64 := rfl
    rw [hws_eq, sha256KNat_eq, hloop, hk64]
    have hfin_len : ((List.range 64).foldl
      (fun cur i => sha256Round cur (sha256K.getD i 0#32) ((sha256Schedule w16bv).getD i 0#32))
      [a0, b0, c0, d0, e0, f0, g0, h0]).length = 8 := by
      have step : ∀ (xs : List Nat) (acc : List (BitVec 32)), acc.length = 8 →
          (xs.foldl (fun cur i =>
            sha256Round cur (sha256K.getD i 0#32) ((sha256Schedule w16bv).getD i 0#32))
            acc).length = 8 := by
        intro xs; induction xs with
        | nil => intro acc ha; exact ha
        | cons x xs ih =>
          intro acc _; rw [List.foldl_cons]; apply ih; unfold sha256Round; rfl
      exact step _ _ rfl
    generalize ((List.range 64).foldl
      (fun cur i => sha256Round cur (sha256K.getD i 0#32) ((sha256Schedule w16bv).getD i 0#32))
      [a0, b0, c0, d0, e0, f0, g0, h0]) = final at hfin_len ⊢
    rcases final with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6,
      _ | ⟨f7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hfin_len
    have hadd (x y : BitVec 32) : BitVec.ofNat 32 (Nat.add x.toNat y.toNat) = x + y :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_add]; rfl)
    simp only [List.map, hadd]; rfl
  · rfl

/-- Fast kernel-reducible SHA-256 compression function equal to `realCrypto.F`. -/
@[expose] def sha256CompressFast (st : ShaState) (block : List (BitVec 8)) : ShaState :=
  ⟨sha256CompressBlockFast st.toList block, by
    rw [sha256CompressBlockFast_eq]; exact sha256CompressBlock_length st.toList block⟩

theorem sha256CompressFast_eq : sha256CompressFast = sha256Compress := by
  rw [← LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge.sha256CompressState_eq_spqrSha256Compress]
  funext st block; apply List.Vector.eq; exact sha256CompressBlockFast_eq st.toList block

theorem sha256CompressFast_eq_realCryptoF : sha256CompressFast = realCrypto.F :=
  sha256CompressFast_eq

/-! ## 3. Forced-Evaluation `sha256WithFast`, `hmacWithFast`, and `hkdfFast` -/

@[expose] def sha256WithFast (m : List (BitVec 8)) : List (BitVec 8) :=
  withForcedBytes m fun m =>
    let padded := ByteSpecs.sha256Pad m
    let st := (ByteSpecs.chunks64 padded).foldl sha256CompressFast ByteSpecs.sha256IV
    withForcedBytes (st.toList.flatMap (ByteSpecs.toBEBytes 4)) id

theorem sha256WithFast_eq (m : List (BitVec 8)) :
    sha256WithFast m = ByteSpecs.sha256With realCrypto.F m := by
  unfold sha256WithFast ByteSpecs.sha256With
  rw [withForcedBytes_eq, withForcedBytes_eq, sha256CompressFast_eq_realCryptoF]; rfl

@[expose] def hmacWithFast (k m : List (BitVec 8)) : List (BitVec 8) :=
  withForcedBytes k fun k =>
  withForcedBytes m fun m =>
    let k' := if 64 < k.length then sha256WithFast k else k
    withForcedBytes (k' ++ List.replicate (64 - k'.length) 0) fun k0 =>
      withForcedBytes (sha256WithFast (k0.map (· ^^^ 0x36) ++ m)) fun inner =>
        sha256WithFast (k0.map (· ^^^ 0x5c) ++ inner)

theorem hmacWithFast_eq (k m : List (BitVec 8)) :
    hmacWithFast k m = ByteSpecs.hmacWith realCrypto.F k m := by
  unfold hmacWithFast ByteSpecs.hmacWith
  simp only [withForcedBytes_eq, sha256WithFast_eq]

@[expose] def hkdfBlocksLoop (prk info : List (BitVec 8)) :
    Nat → Nat → List (BitVec 8) → List (List (BitVec 8)) → List (List (BitVec 8))
  | 0, _, _, acc => acc
  | rem + 1, idx, prev, acc =>
    withForcedBytes (hmacWithFast prk (prev ++ info ++ [BitVec.ofNat 8 idx])) fun cur =>
      hkdfBlocksLoop prk info rem (idx + 1) cur (acc ++ [cur])

private theorem hkdfBlocksLoop_eq (prk info : List (BitVec 8)) :
    ∀ (rem n : Nat),
      let ts := CryptoGames.HKDF.hkdfBlocks realCrypto.F prk info n
      hkdfBlocksLoop prk info rem (n + 1) (ts.getLastD []) ts =
        CryptoGames.HKDF.hkdfBlocks realCrypto.F prk info (n + rem)
  | 0, _ => rfl
  | rem + 1, n => by
    dsimp only [hkdfBlocksLoop]
    rw [withForcedBytes_eq, hmacWithFast_eq]
    have hstep : CryptoGames.HKDF.hkdfBlocks realCrypto.F prk info (n + 1) =
        CryptoGames.HKDF.hkdfBlocks realCrypto.F prk info n ++
          [ByteSpecs.hmacWith realCrypto.F prk
            ((CryptoGames.HKDF.hkdfBlocks realCrypto.F prk info n).getLastD [] ++
              info ++ [BitVec.ofNat 8 (n + 1)])] := rfl
    have hlast : (CryptoGames.HKDF.hkdfBlocks realCrypto.F prk info (n + 1)).getLastD [] =
        ByteSpecs.hmacWith realCrypto.F prk
          ((CryptoGames.HKDF.hkdfBlocks realCrypto.F prk info n).getLastD [] ++
            info ++ [BitVec.ofNat 8 (n + 1)]) := by
      rw [hstep, List.getLastD_concat]
    rw [← hstep, ← hlast, hkdfBlocksLoop_eq prk info rem (n + 1),
        show n + 1 + rem = n + (rem + 1) by omega]

@[expose] def hkdfFast (salt : CryptoGames.HKDF.Salt) (ikm info : List (BitVec 8)) (L : Nat) :
    List (BitVec 8) :=
  withForcedBytes (hmacWithFast ((salt.map List.Vector.toList).getD (List.replicate 32 0)) ikm)
    fun prk =>
      ((hkdfBlocksLoop prk info ((L + 31) / 32) 1 [] []).flatten).take L

theorem hkdfFast_eq (salt : CryptoGames.HKDF.Salt) (ikm info : List (BitVec 8)) (L : Nat) :
    hkdfFast salt ikm info L = CryptoGames.HKDF.hkdf realCrypto.F salt ikm info L := by
  unfold hkdfFast CryptoGames.HKDF.hkdf CryptoGames.HKDF.hkdfExpand CryptoGames.HKDF.hkdfExtract
  rw [withForcedBytes_eq, hmacWithFast_eq]
  have h0 := hkdfBlocksLoop_eq
    (ByteSpecs.hmacWith realCrypto.F ((salt.map List.Vector.toList).getD (List.replicate 32 0)) ikm)
    info ((L + 31) / 32) 0
  dsimp only [CryptoGames.HKDF.hkdfBlocks, List.getLastD, Nat.zero_add] at h0
  rw [h0, Nat.zero_add]

end BugInjection.Proofs.Computational.SynPqxdh.Sha256Fast
