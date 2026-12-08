/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.Aes256

/-!
# Fast Kernel-Reducible AES-256 Encryption (`Aes256Fast`)

Provides an unrolled, list-free `aes256EncFast` matching `CryptoGames.AES256.aes256Enc`
(`aes256EncFast_eq : aes256EncFast = aes256Enc`), eliminating `Fin.foldl`, `List.ofFn`,
`Array`/`Vector` indexing, and 8-bit `gfMul` loops so `rfl_kernel` evaluates AES-256-CBC
ciphertexts in milliseconds.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynPqxdh.Aes256Fast

open CryptoGames.AES256
  (State Word sbox xtime gfMul subBytes shiftRows mixColumn mixColumns
   addRoundKey rotWord subWord xorWord rcon expandKey256 roundKey
   aes256Cipher aes256Enc)
open CryptoGames.CBC (AesKey Block blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)

def row16 (c : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    BitVec 8 :=
  match c with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
  | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
  | 8 => b8 | 9 => b9 | 10 => b10 | 11 => b11
  | 12 => b12 | 13 => b13 | 14 => b14 | _ => b15

/-- Kernel-fast AES forward S-box via 2-level `Nat` match (no `Vector`/`Array` indexing). -/
def sboxFast (b : BitVec 8) : BitVec 8 :=
  let c := b.toNat % 16
  match b.toNat / 16 with
  | 0 => row16 c 0x63#8 0x7c#8 0x77#8 0x7b#8 0xf2#8 0x6b#8 0x6f#8 0xc5#8
                 0x30#8 0x01#8 0x67#8 0x2b#8 0xfe#8 0xd7#8 0xab#8 0x76#8
  | 1 => row16 c 0xca#8 0x82#8 0xc9#8 0x7d#8 0xfa#8 0x59#8 0x47#8 0xf0#8
                 0xad#8 0xd4#8 0xa2#8 0xaf#8 0x9c#8 0xa4#8 0x72#8 0xc0#8
  | 2 => row16 c 0xb7#8 0xfd#8 0x93#8 0x26#8 0x36#8 0x3f#8 0xf7#8 0xcc#8
                 0x34#8 0xa5#8 0xe5#8 0xf1#8 0x71#8 0xd8#8 0x31#8 0x15#8
  | 3 => row16 c 0x04#8 0xc7#8 0x23#8 0xc3#8 0x18#8 0x96#8 0x05#8 0x9a#8
                 0x07#8 0x12#8 0x80#8 0xe2#8 0xeb#8 0x27#8 0xb2#8 0x75#8
  | 4 => row16 c 0x09#8 0x83#8 0x2c#8 0x1a#8 0x1b#8 0x6e#8 0x5a#8 0xa0#8
                 0x52#8 0x3b#8 0xd6#8 0xb3#8 0x29#8 0xe3#8 0x2f#8 0x84#8
  | 5 => row16 c 0x53#8 0xd1#8 0x00#8 0xed#8 0x20#8 0xfc#8 0xb1#8 0x5b#8
                 0x6a#8 0xcb#8 0xbe#8 0x39#8 0x4a#8 0x4c#8 0x58#8 0xcf#8
  | 6 => row16 c 0xd0#8 0xef#8 0xaa#8 0xfb#8 0x43#8 0x4d#8 0x33#8 0x85#8
                 0x45#8 0xf9#8 0x02#8 0x7f#8 0x50#8 0x3c#8 0x9f#8 0xa8#8
  | 7 => row16 c 0x51#8 0xa3#8 0x40#8 0x8f#8 0x92#8 0x9d#8 0x38#8 0xf5#8
                 0xbc#8 0xb6#8 0xda#8 0x21#8 0x10#8 0xff#8 0xf3#8 0xd2#8
  | 8 => row16 c 0xcd#8 0x0c#8 0x13#8 0xec#8 0x5f#8 0x97#8 0x44#8 0x17#8
                 0xc4#8 0xa7#8 0x7e#8 0x3d#8 0x64#8 0x5d#8 0x19#8 0x73#8
  | 9 => row16 c 0x60#8 0x81#8 0x4f#8 0xdc#8 0x22#8 0x2a#8 0x90#8 0x88#8
                 0x46#8 0xee#8 0xb8#8 0x14#8 0xde#8 0x5e#8 0x0b#8 0xdb#8
  | 10 => row16 c 0xe0#8 0x32#8 0x3a#8 0x0a#8 0x49#8 0x06#8 0x24#8 0x5c#8
                  0xc2#8 0xd3#8 0xac#8 0x62#8 0x91#8 0x95#8 0xe4#8 0x79#8
  | 11 => row16 c 0xe7#8 0xc8#8 0x37#8 0x6d#8 0x8d#8 0xd5#8 0x4e#8 0xa9#8
                  0x6c#8 0x56#8 0xf4#8 0xea#8 0x65#8 0x7a#8 0xae#8 0x08#8
  | 12 => row16 c 0xba#8 0x78#8 0x25#8 0x2e#8 0x1c#8 0xa6#8 0xb4#8 0xc6#8
                  0xe8#8 0xdd#8 0x74#8 0x1f#8 0x4b#8 0xbd#8 0x8b#8 0x8a#8
  | 13 => row16 c 0x70#8 0x3e#8 0xb5#8 0x66#8 0x48#8 0x03#8 0xf6#8 0x0e#8
                  0x61#8 0x35#8 0x57#8 0xb9#8 0x86#8 0xc1#8 0x1d#8 0x9e#8
  | 14 => row16 c 0xe1#8 0xf8#8 0x98#8 0x11#8 0x69#8 0xd9#8 0x8e#8 0x94#8
                  0x9b#8 0x1e#8 0x87#8 0xe9#8 0xce#8 0x55#8 0x28#8 0xdf#8
  | _ => row16 c 0x8c#8 0xa1#8 0x89#8 0x0d#8 0xbf#8 0xe6#8 0x42#8 0x68#8
                 0x41#8 0x99#8 0x2d#8 0x0f#8 0xb0#8 0x54#8 0xbb#8 0x16#8

private theorem sboxFast_eq_sbox (b : BitVec 8) : sboxFast b = sbox b := by
  revert b; decide

private theorem gfMul_02 (b : BitVec 8) : gfMul 0x02#8 b = xtime b := by
  revert b; decide

private theorem gfMul_03 (b : BitVec 8) : gfMul 0x03#8 b = xtime b ^^^ b := by
  revert b; decide

structure W4 where
  b0 : BitVec 8
  b1 : BitVec 8
  b2 : BitVec 8
  b3 : BitVec 8

structure B16 where
  c0 : W4
  c1 : W4
  c2 : W4
  c3 : W4

def W4.toList (w : W4) : Word := [w.b0, w.b1, w.b2, w.b3]

def B16.toList (s : B16) : State :=
  [s.c0.b0, s.c0.b1, s.c0.b2, s.c0.b3,
   s.c1.b0, s.c1.b1, s.c1.b2, s.c1.b3,
   s.c2.b0, s.c2.b1, s.c2.b2, s.c2.b3,
   s.c3.b0, s.c3.b1, s.c3.b2, s.c3.b3]

def B16.toWords (s : B16) : List Word :=
  [s.c0.toList, s.c1.toList, s.c2.toList, s.c3.toList]

def w4Of (xs : List (BitVec 8)) (off : Nat) : W4 :=
  ⟨xs.getD off 0#8, xs.getD (off + 1) 0#8, xs.getD (off + 2) 0#8, xs.getD (off + 3) 0#8⟩

def b16Of (xs : List (BitVec 8)) (off : Nat) : B16 :=
  ⟨w4Of xs off, w4Of xs (off + 4), w4Of xs (off + 8), w4Of xs (off + 12)⟩

def xorW4 (u v : W4) : W4 :=
  ⟨u.b0 ^^^ v.b0, u.b1 ^^^ v.b1, u.b2 ^^^ v.b2, u.b3 ^^^ v.b3⟩

def rotW4 (w : W4) : W4 := ⟨w.b1, w.b2, w.b3, w.b0⟩

def subW4 (sb : BitVec 8 → BitVec 8) (w : W4) : W4 :=
  ⟨sb w.b0, sb w.b1, sb w.b2, sb w.b3⟩

def xorRconW4 (rc : BitVec 8) (w : W4) : W4 :=
  ⟨w.b0 ^^^ rc, w.b1 ^^^ 0#8, w.b2 ^^^ 0#8, w.b3 ^^^ 0#8⟩

def stepBlock4 (sb : BitVec 8 → BitVec 8) (rc : BitVec 8) (a b : B16) : B16 :=
  let u0 := xorW4 a.c0 (xorRconW4 rc (subW4 sb (rotW4 b.c3)))
  let u1 := xorW4 a.c1 u0
  let u2 := xorW4 a.c2 u1
  let u3 := xorW4 a.c3 u2
  ⟨u0, u1, u2, u3⟩

def stepBlock8 (sb : BitVec 8 → BitVec 8) (rc : BitVec 8) (a b : B16) : B16 × B16 :=
  let u := stepBlock4 sb rc a b
  let v0 := xorW4 b.c0 (subW4 sb u.c3)
  let v1 := xorW4 b.c1 v0
  let v2 := xorW4 b.c2 v1
  let v3 := xorW4 b.c3 v2
  (u, ⟨v0, v1, v2, v3⟩)

def addRkF (s rk : B16) : B16 :=
  ⟨xorW4 s.c0 rk.c0, xorW4 s.c1 rk.c1, xorW4 s.c2 rk.c2, xorW4 s.c3 rk.c3⟩

def subShiftF (sb : BitVec 8 → BitVec 8) (s : B16) : B16 :=
  ⟨⟨sb s.c0.b0, sb s.c1.b1, sb s.c2.b2, sb s.c3.b3⟩,
   ⟨sb s.c1.b0, sb s.c2.b1, sb s.c3.b2, sb s.c0.b3⟩,
   ⟨sb s.c2.b0, sb s.c3.b1, sb s.c0.b2, sb s.c1.b3⟩,
   ⟨sb s.c3.b0, sb s.c0.b1, sb s.c1.b2, sb s.c2.b3⟩⟩

def mixW4 (w : W4) : W4 :=
  let x0 := xtime w.b0; let x1 := xtime w.b1
  let x2 := xtime w.b2; let x3 := xtime w.b3
  ⟨x0 ^^^ (x1 ^^^ w.b1) ^^^ w.b2 ^^^ w.b3,
   w.b0 ^^^ x1 ^^^ (x2 ^^^ w.b2) ^^^ w.b3,
   w.b0 ^^^ w.b1 ^^^ x2 ^^^ (x3 ^^^ w.b3),
   (x0 ^^^ w.b0) ^^^ w.b1 ^^^ w.b2 ^^^ x3⟩

def roundF (sb : BitVec 8 → BitVec 8) (s rk : B16) : B16 :=
  let t := subShiftF sb s
  addRkF ⟨mixW4 t.c0, mixW4 t.c1, mixW4 t.c2, mixW4 t.c3⟩ rk

def aes256CipherFastWith (sb : BitVec 8 → BitVec 8) (key input : List (BitVec 8)) : State :=
  let rk0 := b16Of key 0
  let rk1 := b16Of key 16
  let p23 := stepBlock8 sb 0x01#8 rk0 rk1
  let p45 := stepBlock8 sb 0x02#8 p23.1 p23.2
  let p67 := stepBlock8 sb 0x04#8 p45.1 p45.2
  let p89 := stepBlock8 sb 0x08#8 p67.1 p67.2
  let p1011 := stepBlock8 sb 0x10#8 p89.1 p89.2
  let p1213 := stepBlock8 sb 0x20#8 p1011.1 p1011.2
  let rk14 := stepBlock4 sb 0x40#8 p1213.1 p1213.2
  let s0 := addRkF (b16Of input 0) rk0
  let s1 := roundF sb s0 rk1
  let s2 := roundF sb s1 p23.1
  let s3 := roundF sb s2 p23.2
  let s4 := roundF sb s3 p45.1
  let s5 := roundF sb s4 p45.2
  let s6 := roundF sb s5 p67.1
  let s7 := roundF sb s6 p67.2
  let s8 := roundF sb s7 p89.1
  let s9 := roundF sb s8 p89.2
  let s10 := roundF sb s9 p1011.1
  let s11 := roundF sb s10 p1011.2
  let s12 := roundF sb s11 p1213.1
  let s13 := roundF sb s12 p1213.2
  (addRkF (subShiftF sb s13) rk14).toList

/-- Kernel-fast AES-256 single-block encryption (`aes256EncFast = aes256Enc`). -/
def aes256EncFast (k : AesKey) (b : Block) : Block :=
  bytesToBlock (aes256CipherFastWith sboxFast (keyToBytes32 k) (blockToBytesLE b))

private theorem addRoundKey_b16 (s rk : B16) :
    addRoundKey s.toList rk.toList = (addRkF s rk).toList := rfl

private theorem shiftRows_subBytes_b16 (s : B16) :
    shiftRows (subBytes s.toList) = (subShiftF sbox s).toList := rfl

private theorem mixColumns_b16 (s : B16) :
    mixColumns s.toList = (B16.mk (mixW4 s.c0) (mixW4 s.c1) (mixW4 s.c2) (mixW4 s.c3)).toList := by
  simp only [mixColumns, mixColumn, B16.toList, mixW4, gfMul_02, gfMul_03]; rfl

private theorem round_b16 (s rk : B16) :
    addRoundKey (mixColumns (shiftRows (subBytes s.toList))) rk.toList =
      (roundF sbox s rk).toList := by
  rw [shiftRows_subBytes_b16, mixColumns_b16, addRoundKey_b16]; rfl

private theorem addRoundKey_input_b16 (input : List (BitVec 8)) (rk : B16) :
    addRoundKey input rk.toList = (addRkF (b16Of input 0) rk).toList := rfl

private def ekStep (w : List Word) (k : Fin 52) : List Word :=
  let i := 8 + k.val
  let temp := w.getD (i - 1) []
  let temp :=
    if i % 8 = 0 then
      xorWord (subWord (rotWord temp)) [rcon.getD (i / 8 - 1) 0#8, 0#8, 0#8, 0#8]
    else if i % 8 = 4 then
      subWord temp
    else
      temp
  w ++ [xorWord (w.getD (i - 8) []) temp]

private theorem getD_append_right {α : Type} (xs ys : List α) (n : Nat) (d : α)
    (h : xs.length ≤ n) : (xs ++ ys).getD n d = ys.getD (n - xs.length) d := by
  simp only [List.getD, List.getElem?_append_right h]

private theorem ekStep_m0 (p : List Word) (a b : B16) (m : Nat) (hp : p.length = 8 * m)
    (hm : 8 * m < 52) :
    let u := stepBlock4 sbox (rcon.getD m 0#8) a b
    ekStep (ekStep (ekStep (ekStep (p ++ a.toWords ++ b.toWords)
      ⟨8 * m, hm⟩) ⟨8 * m + 1, by omega⟩) ⟨8 * m + 2, by omega⟩) ⟨8 * m + 3, by omega⟩ =
      p ++ a.toWords ++ b.toWords ++ u.toWords := by
  dsimp only [ekStep, stepBlock4, B16.toWords]
  have h1 : (8 + 8 * m) % 8 = 0 := by omega
  have h2 : (8 + (8 * m + 1)) % 8 = 1 := by omega
  have h3 : (8 + (8 * m + 2)) % 8 = 2 := by omega
  have h4 : (8 + (8 * m + 3)) % 8 = 3 := by omega
  have hd : (8 + 8 * m) / 8 - 1 = m := by omega
  simp only [h1, h2, h3, h4, hd, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 4 by decide,
    show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 4 by decide,
    show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 4 by decide, List.append_assoc]
  rw [getD_append_right p _ _ _ (by omega), getD_append_right p _ _ _ (by omega)]
  simp only [hp, show 8 + 8 * m - 1 - 8 * m = 7 by omega, show 8 + 8 * m - 8 - 8 * m = 0 by omega]
  rw [getD_append_right p _ _ _ (by omega), getD_append_right p _ _ _ (by omega)]
  simp only [hp, show 8 + (8 * m + 1) - 1 - 8 * m = 8 by omega,
    show 8 + (8 * m + 1) - 8 - 8 * m = 1 by omega]
  rw [getD_append_right p _ _ _ (by omega), getD_append_right p _ _ _ (by omega)]
  simp only [hp, show 8 + (8 * m + 2) - 1 - 8 * m = 9 by omega,
    show 8 + (8 * m + 2) - 8 - 8 * m = 2 by omega]
  rw [getD_append_right p _ _ _ (by omega), getD_append_right p _ _ _ (by omega)]
  simp only [hp, show 8 + (8 * m + 3) - 1 - 8 * m = 10 by omega,
    show 8 + (8 * m + 3) - 8 - 8 * m = 3 by omega]
  rfl

private theorem ekStep_m4 (p : List Word) (a b : B16) (m : Nat) (hp : p.length = 8 * m)
    (hm : 8 * m + 7 < 52) :
    let (u, v) := stepBlock8 sbox (rcon.getD m 0#8) a b
    ekStep (ekStep (ekStep (ekStep (p ++ a.toWords ++ b.toWords ++ u.toWords)
      ⟨8 * m + 4, by omega⟩) ⟨8 * m + 5, by omega⟩) ⟨8 * m + 6, by omega⟩)
      ⟨8 * m + 7, hm⟩ =
      p ++ a.toWords ++ b.toWords ++ u.toWords ++ v.toWords := by
  dsimp only [ekStep, stepBlock8, B16.toWords]
  have h1 : (8 + (8 * m + 4)) % 8 = 4 := by omega
  have h2 : (8 + (8 * m + 5)) % 8 = 5 := by omega
  have h3 : (8 + (8 * m + 6)) % 8 = 6 := by omega
  have h4 : (8 + (8 * m + 7)) % 8 = 7 := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte,
    show (4 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 4 by decide,
    show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 4 by decide,
    show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 4 by decide, List.append_assoc]
  rw [getD_append_right p _ _ _ (by omega), getD_append_right p _ _ _ (by omega)]
  simp only [hp, show 8 + (8 * m + 4) - 1 - 8 * m = 11 by omega,
    show 8 + (8 * m + 4) - 8 - 8 * m = 4 by omega]
  rw [getD_append_right p _ _ _ (by omega), getD_append_right p _ _ _ (by omega)]
  simp only [hp, show 8 + (8 * m + 5) - 1 - 8 * m = 12 by omega,
    show 8 + (8 * m + 5) - 8 - 8 * m = 5 by omega]
  rw [getD_append_right p _ _ _ (by omega), getD_append_right p _ _ _ (by omega)]
  simp only [hp, show 8 + (8 * m + 6) - 1 - 8 * m = 13 by omega,
    show 8 + (8 * m + 6) - 8 - 8 * m = 6 by omega]
  rw [getD_append_right p _ _ _ (by omega), getD_append_right p _ _ _ (by omega)]
  simp only [hp, show 8 + (8 * m + 7) - 1 - 8 * m = 14 by omega,
    show 8 + (8 * m + 7) - 8 - 8 * m = 7 by omega]
  rfl

private def foldN (n : Nat) (acc : List Word) : List Word :=
  Fin.foldl n (fun w (k : Fin n) => if h : k.val < 52 then ekStep w ⟨k.val, h⟩ else w) acc

private theorem foldN_succ (n : Nat) (hn : n < 52) (acc : List Word) :
    foldN (n + 1) acc = ekStep (foldN n acc) ⟨n, hn⟩ := by
  unfold foldN; rw [Fin.foldl_succ_last]; simp only [Fin.val_last, hn, ↓reduceDIte]; rfl

private theorem foldN_step8 (m : Nat) (hm : 8 * m + 7 < 52) (acc : List Word) :
    foldN (8 * (m + 1)) acc =
      ekStep (ekStep (ekStep (ekStep (ekStep (ekStep (ekStep (ekStep
        (foldN (8 * m) acc)
        ⟨8 * m, by omega⟩) ⟨8 * m + 1, by omega⟩) ⟨8 * m + 2, by omega⟩)
        ⟨8 * m + 3, by omega⟩) ⟨8 * m + 4, by omega⟩) ⟨8 * m + 5, by omega⟩)
        ⟨8 * m + 6, by omega⟩) ⟨8 * m + 7, hm⟩ := by
  rw [show 8 * (m + 1) = (8 * m + 7) + 1 by omega, foldN_succ _ hm,
      foldN_succ (8 * m + 6) (by omega), foldN_succ (8 * m + 5) (by omega),
      foldN_succ (8 * m + 4) (by omega), foldN_succ (8 * m + 3) (by omega),
      foldN_succ (8 * m + 2) (by omega), foldN_succ (8 * m + 1) (by omega),
      foldN_succ (8 * m) (by omega)]

private theorem foldN_52 (acc : List Word) :
    foldN 52 acc =
      ekStep (ekStep (ekStep (ekStep (foldN 48 acc)
        ⟨48, by omega⟩) ⟨49, by omega⟩) ⟨50, by omega⟩) ⟨51, by omega⟩ := by
  rw [foldN_succ 51 (by omega), foldN_succ 50 (by omega),
      foldN_succ 49 (by omega), foldN_succ 48 (by omega)]

private theorem roundKey_b16 (p s : List Word) (rk : B16) (r : Nat) (hp : p.length = 4 * r) :
    roundKey (p ++ rk.toWords ++ s) r = rk.toList := by
  unfold roundKey
  simp only [List.append_assoc]
  have hg (j : Nat) (hj : j < 4) :
      (p ++ (rk.toWords ++ s)).getD (4 * r + j) [] = rk.toWords.getD j [] := by
    rw [getD_append_right p _ _ _ (by omega), hp, show 4 * r + j - 4 * r = j by omega]
    cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j with
        | zero => rfl
        | succ j => cases j with
          | zero => rfl
          | succ _ => omega
  have h16 : ∀ i : Fin 16, ((p ++ (rk.toWords ++ s)).getD (4 * r + i.val / 4) []).getD
      (i.val % 4) 0#8 = (rk.toWords.getD (i.val / 4) []).getD (i.val % 4) 0#8 := fun i => by
    rw [hg (i.val / 4) (by omega)]
  simp only [h16]; rfl

private theorem cipher_from_rks (w : List Word) (input : List (BitVec 8))
    (rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 : B16)
    (hw : w = rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++
      rk4.toWords ++ rk5.toWords ++ rk6.toWords ++ rk7.toWords ++
      rk8.toWords ++ rk9.toWords ++ rk10.toWords ++ rk11.toWords ++
      rk12.toWords ++ rk13.toWords ++ rk14.toWords) :
    let s0 := addRkF (b16Of input 0) rk0
    let s1 := roundF sbox s0 rk1
    let s2 := roundF sbox s1 rk2
    let s3 := roundF sbox s2 rk3
    let s4 := roundF sbox s3 rk4
    let s5 := roundF sbox s4 rk5
    let s6 := roundF sbox s5 rk6
    let s7 := roundF sbox s6 rk7
    let s8 := roundF sbox s7 rk8
    let s9 := roundF sbox s8 rk9
    let s10 := roundF sbox s9 rk10
    let s11 := roundF sbox s10 rk11
    let s12 := roundF sbox s11 rk12
    let s13 := roundF sbox s12 rk13
    (addRkF (subShiftF sbox s13) rk14).toList =
      let s0 := addRoundKey input (roundKey w 0)
      let s13 := Fin.foldl 13 (fun s (r : Fin 13) =>
        addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w (r.val + 1))) s0
      addRoundKey (shiftRows (subBytes s13)) (roundKey w 14) := by
  have hlen4 (x : B16) : x.toWords.length = 4 := rfl
  have hrk (r : Nat) (p s : List Word) (rk : B16) (hp : p.length = 4 * r)
      (h : w = p ++ rk.toWords ++ s) : roundKey w r = rk.toList := by
    rw [h]; exact roundKey_b16 p s rk r hp
  have hr0 : roundKey w 0 = rk0.toList :=
    hrk 0 [] _ rk0 rfl (by rw [hw]; simp only [List.nil_append, List.append_assoc]; rfl)
  have hr1 : roundKey w 1 = rk1.toList :=
    hrk 1 rk0.toWords _ rk1 (hlen4 _) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr2 : roundKey w 2 = rk2.toList :=
    hrk 2 (rk0.toWords ++ rk1.toWords) _ rk2
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr3 : roundKey w 3 = rk3.toList :=
    hrk 3 (rk0.toWords ++ rk1.toWords ++ rk2.toWords) _ rk3
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr4 : roundKey w 4 = rk4.toList :=
    hrk 4 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords) _ rk4
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr5 : roundKey w 5 = rk5.toList :=
    hrk 5 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords) _ rk5
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr6 : roundKey w 6 = rk6.toList :=
    hrk 6 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords ++
      rk5.toWords) _ rk6
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr7 : roundKey w 7 = rk7.toList :=
    hrk 7 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords ++
      rk5.toWords ++ rk6.toWords) _ rk7
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr8 : roundKey w 8 = rk8.toList :=
    hrk 8 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords ++
      rk5.toWords ++ rk6.toWords ++ rk7.toWords) _ rk8
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr9 : roundKey w 9 = rk9.toList :=
    hrk 9 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords ++
      rk5.toWords ++ rk6.toWords ++ rk7.toWords ++ rk8.toWords) _ rk9
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr10 : roundKey w 10 = rk10.toList :=
    hrk 10 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords ++
      rk5.toWords ++ rk6.toWords ++ rk7.toWords ++ rk8.toWords ++ rk9.toWords) _ rk10
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr11 : roundKey w 11 = rk11.toList :=
    hrk 11 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords ++
      rk5.toWords ++ rk6.toWords ++ rk7.toWords ++ rk8.toWords ++ rk9.toWords ++
      rk10.toWords) _ rk11
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr12 : roundKey w 12 = rk12.toList :=
    hrk 12 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords ++
      rk5.toWords ++ rk6.toWords ++ rk7.toWords ++ rk8.toWords ++ rk9.toWords ++
      rk10.toWords ++ rk11.toWords) _ rk12
      (by simp only [List.length_append, hlen4]) (by rw [hw]; simp only [List.append_assoc]; rfl)
  have hr13 : roundKey w 13 = rk13.toList :=
    hrk 13 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords ++
      rk5.toWords ++ rk6.toWords ++ rk7.toWords ++ rk8.toWords ++ rk9.toWords ++
      rk10.toWords ++ rk11.toWords ++ rk12.toWords) rk14.toWords rk13
      (by simp only [List.length_append, hlen4]) hw
  have hr14 : roundKey w 14 = rk14.toList :=
    hrk 14 (rk0.toWords ++ rk1.toWords ++ rk2.toWords ++ rk3.toWords ++ rk4.toWords ++
      rk5.toWords ++ rk6.toWords ++ rk7.toWords ++ rk8.toWords ++ rk9.toWords ++
      rk10.toWords ++ rk11.toWords ++ rk12.toWords ++ rk13.toWords) [] rk14
      (by simp only [List.length_append, hlen4])
      (by rw [hw]; simp only [List.append_nil, List.append_assoc])
  dsimp only
  simp only [Fin.foldl_succ, Fin.foldl_zero, Fin.val_zero, Fin.val_succ]
  rw [hr0, addRoundKey_input_b16,
      hr1, round_b16, hr2, round_b16, hr3, round_b16, hr4, round_b16, hr5, round_b16,
      hr6, round_b16, hr7, round_b16, hr8, round_b16, hr9, round_b16, hr10, round_b16,
      hr11, round_b16, hr12, round_b16, hr13, round_b16,
      hr14, shiftRows_subBytes_b16, addRoundKey_b16]

private theorem expand_b16 (rk0 rk1 : B16)
    (p23 p45 p67 p89 p1011 p1213 : B16 × B16) (rk14 : B16)
    (hp23 : stepBlock8 sbox 0x01#8 rk0 rk1 = p23)
    (hp45 : stepBlock8 sbox 0x02#8 p23.1 p23.2 = p45)
    (hp67 : stepBlock8 sbox 0x04#8 p45.1 p45.2 = p67)
    (hp89 : stepBlock8 sbox 0x08#8 p67.1 p67.2 = p89)
    (hp1011 : stepBlock8 sbox 0x10#8 p89.1 p89.2 = p1011)
    (hp1213 : stepBlock8 sbox 0x20#8 p1011.1 p1011.2 = p1213)
    (hrk14 : stepBlock4 sbox 0x40#8 p1213.1 p1213.2 = rk14) :
    foldN 52 ([] ++ rk0.toWords ++ rk1.toWords) =
      rk0.toWords ++ rk1.toWords ++ p23.1.toWords ++ p23.2.toWords ++
      p45.1.toWords ++ p45.2.toWords ++ p67.1.toWords ++ p67.2.toWords ++
      p89.1.toWords ++ p89.2.toWords ++ p1011.1.toWords ++ p1011.2.toWords ++
      p1213.1.toWords ++ p1213.2.toWords ++ rk14.toWords := by
  have hlen4 (x : B16) : x.toWords.length = 4 := rfl
  let w0 := [] ++ rk0.toWords ++ rk1.toWords
  have h8 : foldN 8 w0 = w0 ++ p23.1.toWords ++ p23.2.toWords := by
    rw [show (8 : Nat) = 8 * (0 + 1) by omega, foldN_step8 0 (by omega)]
    have hf0 : foldN (8 * 0) w0 = [] ++ rk0.toWords ++ rk1.toWords := rfl
    rw [hf0, ekStep_m0 [] rk0 rk1 0 rfl (by omega), ekStep_m4 [] rk0 rk1 0 rfl (by omega)]
    change w0 ++ (stepBlock8 sbox 0x01#8 rk0 rk1).1.toWords ++
      (stepBlock8 sbox 0x01#8 rk0 rk1).2.toWords = _
    rw [hp23]
  have h16 : foldN 16 w0 =
      w0 ++ p23.1.toWords ++ p23.2.toWords ++ p45.1.toWords ++ p45.2.toWords := by
    rw [show (16 : Nat) = 8 * (1 + 1) by omega, foldN_step8 1 (by omega),
        show foldN (8 * 1) w0 = foldN 8 w0 from rfl, h8,
        ekStep_m0 w0 p23.1 p23.2 1 (by simp only [w0, List.length_append, List.length_nil, hlen4])
          (by omega),
        ekStep_m4 w0 p23.1 p23.2 1 (by simp only [w0, List.length_append, List.length_nil, hlen4])
          (by omega)]
    change _ ++ (stepBlock8 sbox 0x02#8 p23.1 p23.2).1.toWords ++
      (stepBlock8 sbox 0x02#8 p23.1 p23.2).2.toWords = _
    rw [hp45]
  have h24 : foldN 24 w0 =
      w0 ++ p23.1.toWords ++ p23.2.toWords ++ p45.1.toWords ++ p45.2.toWords ++
      p67.1.toWords ++ p67.2.toWords := by
    rw [show (24 : Nat) = 8 * (2 + 1) by omega, foldN_step8 2 (by omega),
        show foldN (8 * 2) w0 = foldN 16 w0 from rfl, h16,
        ekStep_m0 (w0 ++ p23.1.toWords ++ p23.2.toWords) p45.1 p45.2 2
          (by simp only [w0, List.length_append, List.length_nil, hlen4]) (by omega),
        ekStep_m4 (w0 ++ p23.1.toWords ++ p23.2.toWords) p45.1 p45.2 2
          (by simp only [w0, List.length_append, List.length_nil, hlen4]) (by omega)]
    change _ ++ (stepBlock8 sbox 0x04#8 p45.1 p45.2).1.toWords ++
      (stepBlock8 sbox 0x04#8 p45.1 p45.2).2.toWords = _
    rw [hp67]
  have h32 : foldN 32 w0 =
      w0 ++ p23.1.toWords ++ p23.2.toWords ++ p45.1.toWords ++ p45.2.toWords ++
      p67.1.toWords ++ p67.2.toWords ++ p89.1.toWords ++ p89.2.toWords := by
    rw [show (32 : Nat) = 8 * (3 + 1) by omega, foldN_step8 3 (by omega),
        show foldN (8 * 3) w0 = foldN 24 w0 from rfl, h24,
        ekStep_m0 (w0 ++ p23.1.toWords ++ p23.2.toWords ++ p45.1.toWords ++ p45.2.toWords)
          p67.1 p67.2 3
          (by simp only [w0, List.length_append, List.length_nil, hlen4]) (by omega),
        ekStep_m4 (w0 ++ p23.1.toWords ++ p23.2.toWords ++ p45.1.toWords ++ p45.2.toWords)
          p67.1 p67.2 3
          (by simp only [w0, List.length_append, List.length_nil, hlen4]) (by omega)]
    change _ ++ (stepBlock8 sbox 0x08#8 p67.1 p67.2).1.toWords ++
      (stepBlock8 sbox 0x08#8 p67.1 p67.2).2.toWords = _
    rw [hp89]
  have h40 : foldN 40 w0 =
      w0 ++ p23.1.toWords ++ p23.2.toWords ++ p45.1.toWords ++ p45.2.toWords ++
      p67.1.toWords ++ p67.2.toWords ++ p89.1.toWords ++ p89.2.toWords ++
      p1011.1.toWords ++ p1011.2.toWords := by
    rw [show (40 : Nat) = 8 * (4 + 1) by omega, foldN_step8 4 (by omega),
        show foldN (8 * 4) w0 = foldN 32 w0 from rfl, h32,
        ekStep_m0 (_ ++ p67.1.toWords ++ p67.2.toWords) p89.1 p89.2 4
          (by simp only [w0, List.length_append, List.length_nil, hlen4]) (by omega),
        ekStep_m4 (_ ++ p67.1.toWords ++ p67.2.toWords) p89.1 p89.2 4
          (by simp only [w0, List.length_append, List.length_nil, hlen4]) (by omega)]
    change _ ++ (stepBlock8 sbox 0x10#8 p89.1 p89.2).1.toWords ++
      (stepBlock8 sbox 0x10#8 p89.1 p89.2).2.toWords = _
    rw [hp1011]
  have h48 : foldN 48 w0 =
      w0 ++ p23.1.toWords ++ p23.2.toWords ++ p45.1.toWords ++ p45.2.toWords ++
      p67.1.toWords ++ p67.2.toWords ++ p89.1.toWords ++ p89.2.toWords ++
      p1011.1.toWords ++ p1011.2.toWords ++ p1213.1.toWords ++ p1213.2.toWords := by
    rw [show (48 : Nat) = 8 * (5 + 1) by omega, foldN_step8 5 (by omega),
        show foldN (8 * 5) w0 = foldN 40 w0 from rfl, h40,
        ekStep_m0 (_ ++ p89.1.toWords ++ p89.2.toWords) p1011.1 p1011.2 5
          (by simp only [w0, List.length_append, List.length_nil, hlen4]) (by omega),
        ekStep_m4 (_ ++ p89.1.toWords ++ p89.2.toWords) p1011.1 p1011.2 5
          (by simp only [w0, List.length_append, List.length_nil, hlen4]) (by omega)]
    change _ ++ (stepBlock8 sbox 0x20#8 p1011.1 p1011.2).1.toWords ++
      (stepBlock8 sbox 0x20#8 p1011.1 p1011.2).2.toWords = _
    rw [hp1213]
  rw [foldN_52, h48,
      ekStep_m0 (_ ++ p1011.1.toWords ++ p1011.2.toWords) p1213.1 p1213.2 6
        (by simp only [w0, List.length_append, List.length_nil, hlen4]) (by omega)]
  change _ ++ (stepBlock4 sbox 0x40#8 p1213.1 p1213.2).toWords = _
  rw [hrk14]; simp only [w0, List.nil_append]

private theorem aes256CipherFastWith_sbox (key input : List (BitVec 8)) :
    aes256CipherFastWith sbox key input = aes256Cipher key input := by
  have hinit : (List.ofFn fun i : Fin 8 =>
      [key.getD (4 * i.val) 0#8, key.getD (4 * i.val + 1) 0#8,
       key.getD (4 * i.val + 2) 0#8, key.getD (4 * i.val + 3) 0#8]) =
      [] ++ (b16Of key 0).toWords ++ (b16Of key 16).toWords := rfl
  have hfn : (fun w (k : Fin 52) =>
      let i := 8 + k.val
      let temp := w.getD (i - 1) []
      let temp :=
        if i % 8 = 0 then
          xorWord (subWord (rotWord temp)) [rcon.getD (i / 8 - 1) 0#8, 0#8, 0#8, 0#8]
        else if i % 8 = 4 then
          subWord temp
        else
          temp
      w ++ [xorWord (w.getD (i - 8) []) temp]) =
      (fun w (k : Fin 52) => if h : k.val < 52 then ekStep w ⟨k.val, h⟩ else w) := by
    funext w k; simp only [k.isLt, ↓reduceDIte]; rfl
  have hw0 : expandKey256 key =
      foldN 52 ([] ++ (b16Of key 0).toWords ++ (b16Of key 16).toWords) := by
    unfold expandKey256 foldN; dsimp only; rw [hinit, hfn]
  let rk0 := b16Of key 0
  let rk1 := b16Of key 16
  let p23 := stepBlock8 sbox 0x01#8 rk0 rk1
  let p45 := stepBlock8 sbox 0x02#8 p23.1 p23.2
  let p67 := stepBlock8 sbox 0x04#8 p45.1 p45.2
  let p89 := stepBlock8 sbox 0x08#8 p67.1 p67.2
  let p1011 := stepBlock8 sbox 0x10#8 p89.1 p89.2
  let p1213 := stepBlock8 sbox 0x20#8 p1011.1 p1011.2
  let rk14 := stepBlock4 sbox 0x40#8 p1213.1 p1213.2
  have hexp := hw0.trans (expand_b16 rk0 rk1 p23 p45 p67 p89 p1011 p1213 rk14
    rfl rfl rfl rfl rfl rfl rfl)
  exact cipher_from_rks (expandKey256 key) input rk0 rk1 p23.1 p23.2 p45.1 p45.2 p67.1 p67.2
    p89.1 p89.2 p1011.1 p1011.2 p1213.1 p1213.2 rk14 hexp

/-- `aes256EncFast` is extensionally equal to `CryptoGames.AES256.aes256Enc`. -/
theorem aes256EncFast_eq : aes256EncFast = aes256Enc := by
  funext k b
  unfold aes256EncFast aes256Enc
  rw [show sboxFast = sbox from funext sboxFast_eq_sbox, aes256CipherFastWith_sbox]

end BugInjection.Proofs.Computational.SynPqxdh.Aes256Fast
