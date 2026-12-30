/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import LibsignalBinary.Proofs.Crypto.Spec
public import GeneratedLean.LibsignalCliBinPlacement -- proof-setup: allow-public-import
import ProofLib.Core.Process.FastElfCore
import ProofLib.Core.Process.FastPlacementCore
meta import Lean

/-!
# Concrete `cliElfBytes` `.symtab` + `.strtab` Certificate (`LibsignalBinary.Proofs.CliElfSymtab`)

Discharges `fastCheckSampleNttSymtab cliElfBytes 1523448 0x124590 libsignalCliBinPl = true` in an
isolated `CliElfLib` leaf module (`parallel` with `CliElfCarve`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.CliElfSymtab

open CryptoVerification.SignalSession (cliElfBytes)
open LibsignalBinary.Generated (libsignalCliBinPl)
open LibsignalBinary.Proofs.Crypto.Spec (
  SymTrie headU64B collectFuncSyms fastStartsWith updateCountsForBucket walkSortedStrtab
  asciiNulBytes fastCheckSampleNttSymtab
  kyberEncapsSym kyberDecapsSym mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym kyberKeyGenSym
)

private theorem sym_kyberEncaps : libsignalCliBinPl.symAddr kyberEncapsSym = 0x2d95bc#64 := by
  fast_pl
private theorem sym_kyberDecaps : libsignalCliBinPl.symAddr kyberDecapsSym = 0x2d95ac#64 := by
  fast_pl
private theorem sym_mlkemFromSeed : libsignalCliBinPl.symAddr mlkemFromSeedSym = 0x2d5588#64 := by
  fast_pl
private theorem sym_mlkemEncaps1 : libsignalCliBinPl.symAddr mlkemEncaps1Sym = 0x2d61c4#64 := by
  fast_pl
private theorem sym_mlkemDecaps : libsignalCliBinPl.symAddr mlkemDecapsSym = 0x2d9598#64 := by
  fast_pl
private theorem sym_kyberKeyGen : libsignalCliBinPl.symAddr kyberKeyGenSym = 0x2d95cc#64 := by
  fast_pl

/-! ## 1. Zero-Unpack `ChunkTree` Decomposition of `FileBytes` -/

private inductive ChunkTree where
  | u8    (v : Nat)
  | u16   (v : Nat)
  | u32   (v : Nat)
  | u64   (v : Nat)
  | u128  (v : Nat)
  | u256  (v : Nat)
  | u512  (v : Nat)
  | u1024 (v : Nat)
  | u2048 (v : Nat)
  | u4096 (v : Nat)
  | node  (len : Nat) (l r : ChunkTree)

private def ChunkTree.len : ChunkTree → Nat
  | .u8 _ => 8
  | .u16 _ => 16
  | .u32 _ => 32
  | .u64 _ => 64
  | .u128 _ => 128
  | .u256 _ => 256
  | .u512 _ => 512
  | .u1024 _ => 1024
  | .u2048 _ => 2048
  | .u4096 _ => 4096
  | .node len _ _ => len

private def ChunkTree.valid : ChunkTree → Bool
  | .node len l r => Nat.beq len (l.len + r.len) && l.valid && r.valid
  | _ => true

private def ChunkTree.eval : ChunkTree → List (BitVec 8) → List (BitVec 8)
  | .u8 v, tail    => AsmCore.Process.FileBytes.unpack8 v tail
  | .u16 v, tail   => AsmCore.Process.FileBytes.unpack16 v tail
  | .u32 v, tail   => AsmCore.Process.FileBytes.unpack32 v tail
  | .u64 v, tail   => AsmCore.Process.FileBytes.unpack64 v tail
  | .u128 v, tail  => AsmCore.Process.FileBytes.unpack128 v tail
  | .u256 v, tail  => AsmCore.Process.FileBytes.unpack256 v tail
  | .u512 v, tail  => AsmCore.Process.FileBytes.unpack512 v tail
  | .u1024 v, tail => AsmCore.Process.FileBytes.unpack1024 v tail
  | .u2048 v, tail => AsmCore.Process.FileBytes.unpack2048 v tail
  | .u4096 v, tail => AsmCore.Process.FileBytes.unpack4096 v tail
  | .node _ l r, tail => AsmCore.Process.FileBytes.concat l.eval r.eval tail

private theorem unpack8_append (v : Nat) (tail : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack8 v tail =
      AsmCore.Process.FileBytes.unpack8 v [] ++ tail := rfl

private theorem unpack8_length (v : Nat) (tail : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack8 v tail).length = 8 + tail.length := by
  simp [AsmCore.Process.FileBytes.unpack8]; omega

private theorem unpackPair_append {f : Nat → List (BitVec 8) → List (BitVec 8)} {base : Nat}
    (hf : ∀ v tail, f v tail = f v [] ++ tail) (v : Nat) (tail : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpackPair f base v tail =
      AsmCore.Process.FileBytes.unpackPair f base v [] ++ tail := by
  unfold AsmCore.Process.FileBytes.unpackPair
  rw [hf (Nat.mod v base), hf (Nat.div v base), hf (Nat.mod v base) (f (Nat.div v base) []),
      List.append_assoc]

private theorem unpackPair_length {f : Nat → List (BitVec 8) → List (BitVec 8)} {n base : Nat}
    (hf : ∀ v tail, (f v tail).length = n + tail.length) (v : Nat) (tail : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpackPair f base v tail).length = (n + n) + tail.length := by
  unfold AsmCore.Process.FileBytes.unpackPair
  rw [hf, hf]; omega

private theorem unpack16_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack16 v t = AsmCore.Process.FileBytes.unpack16 v [] ++ t :=
  unpackPair_append unpack8_append v t
private theorem unpack32_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack32 v t = AsmCore.Process.FileBytes.unpack32 v [] ++ t :=
  unpackPair_append unpack16_append v t
private theorem unpack64_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack64 v t = AsmCore.Process.FileBytes.unpack64 v [] ++ t :=
  unpackPair_append unpack32_append v t
private theorem unpack128_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack128 v t = AsmCore.Process.FileBytes.unpack128 v [] ++ t :=
  unpackPair_append unpack64_append v t
private theorem unpack256_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack256 v t = AsmCore.Process.FileBytes.unpack256 v [] ++ t :=
  unpackPair_append unpack128_append v t
private theorem unpack512_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack512 v t = AsmCore.Process.FileBytes.unpack512 v [] ++ t :=
  unpackPair_append unpack256_append v t
private theorem unpack1024_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack1024 v t = AsmCore.Process.FileBytes.unpack1024 v [] ++ t :=
  unpackPair_append unpack512_append v t
private theorem unpack2048_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack2048 v t = AsmCore.Process.FileBytes.unpack2048 v [] ++ t :=
  unpackPair_append unpack1024_append v t
private theorem unpack4096_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack4096 v t = AsmCore.Process.FileBytes.unpack4096 v [] ++ t :=
  unpackPair_append unpack2048_append v t

private theorem unpack16_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack16 v t).length = 16 + t.length :=
  unpackPair_length unpack8_length v t
private theorem unpack32_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack32 v t).length = 32 + t.length :=
  unpackPair_length unpack16_length v t
private theorem unpack64_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack64 v t).length = 64 + t.length :=
  unpackPair_length unpack32_length v t
private theorem unpack128_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack128 v t).length = 128 + t.length :=
  unpackPair_length unpack64_length v t
private theorem unpack256_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack256 v t).length = 256 + t.length :=
  unpackPair_length unpack128_length v t
private theorem unpack512_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack512 v t).length = 512 + t.length :=
  unpackPair_length unpack256_length v t
private theorem unpack1024_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack1024 v t).length = 1024 + t.length :=
  unpackPair_length unpack512_length v t
private theorem unpack2048_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack2048 v t).length = 2048 + t.length :=
  unpackPair_length unpack1024_length v t
private theorem unpack4096_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack4096 v t).length = 4096 + t.length :=
  unpackPair_length unpack2048_length v t

private theorem ChunkTree.eval_append :
    ∀ (t : ChunkTree) (tail : List (BitVec 8)), t.eval tail = t.eval [] ++ tail
  | .u8 v, t => unpack8_append v t
  | .u16 v, t => unpack16_append v t
  | .u32 v, t => unpack32_append v t
  | .u64 v, t => unpack64_append v t
  | .u128 v, t => unpack128_append v t
  | .u256 v, t => unpack256_append v t
  | .u512 v, t => unpack512_append v t
  | .u1024 v, t => unpack1024_append v t
  | .u2048 v, t => unpack2048_append v t
  | .u4096 v, t => unpack4096_append v t
  | .node _ l r, t => by
    simp only [ChunkTree.eval, AsmCore.Process.FileBytes.concat]
    rw [ChunkTree.eval_append l, ChunkTree.eval_append r,
        ChunkTree.eval_append l (r.eval []), List.append_assoc]

private theorem ChunkTree.eval_length :
    ∀ (t : ChunkTree) (tail : List (BitVec 8)),
      t.valid = true → (t.eval tail).length = t.len + tail.length
  | .u8 v, t, _ => unpack8_length v t
  | .u16 v, t, _ => unpack16_length v t
  | .u32 v, t, _ => unpack32_length v t
  | .u64 v, t, _ => unpack64_length v t
  | .u128 v, t, _ => unpack128_length v t
  | .u256 v, t, _ => unpack256_length v t
  | .u512 v, t, _ => unpack512_length v t
  | .u1024 v, t, _ => unpack1024_length v t
  | .u2048 v, t, _ => unpack2048_length v t
  | .u4096 v, t, _ => unpack4096_length v t
  | .node len l r, t, hv => by
    simp only [ChunkTree.valid, Bool.and_eq_true, Nat.beq_eq] at hv
    rcases hv with ⟨⟨hlen, hvl⟩, hvr⟩
    simp only [ChunkTree.eval, AsmCore.Process.FileBytes.concat, ChunkTree.len]
    rw [ChunkTree.eval_length l _ hvl, ChunkTree.eval_length r _ hvr]
    omega

/-- Drop `n` bytes from `t.eval tail` without unpacking any skipped left subtree. -/
private noncomputable def ChunkTree.dropList : Nat → ChunkTree → List (BitVec 8) → List (BitVec 8)
  | 0, t, tail => t.eval tail
  | n, .node _ l r, tail =>
    if n ≥ l.len then r.dropList (n - l.len) tail
    else l.dropList n (r.eval tail)
  | n, t, tail =>
    if n ≥ t.len then FastElfCore.fastDropBytes (n - t.len) tail
    else FastElfCore.fastDropBytes n (t.eval tail)

private theorem ChunkTree.dropList_eq_drop :
    ∀ (t : ChunkTree) (n : Nat) (tail : List (BitVec 8)),
      t.valid = true → (t.eval tail).drop n = t.dropList n tail
  | t, 0, tail, _ => by simp [ChunkTree.dropList]
  | .node len l r, n + 1, tail, hv => by
    simp only [ChunkTree.valid, Bool.and_eq_true, Nat.beq_eq] at hv
    rcases hv with ⟨⟨_, hvl⟩, hvr⟩
    simp only [ChunkTree.eval, AsmCore.Process.FileBytes.concat, ChunkTree.dropList]
    rw [ChunkTree.eval_append l (r.eval tail), List.drop_append]
    have hll : (l.eval []).length = l.len := by simpa using ChunkTree.eval_length l [] hvl
    split
    · next hge =>
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
      exact ChunkTree.dropList_eq_drop r (n + 1 - l.len) tail hvr
    · next hlt =>
      rw [hll, show n + 1 - l.len = 0 by omega, List.drop_zero, ← List.drop_append_of_le_length (by rw [hll]; omega)]
      rw [← ChunkTree.eval_append l (r.eval tail)]
      exact ChunkTree.dropList_eq_drop l (n + 1) (r.eval tail) hvl
  | .u8 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u8 v) tail, List.drop_append]
      have hll : ((ChunkTree.u8 v).eval []).length = (ChunkTree.u8 v).len := by
        simpa using ChunkTree.eval_length (.u8 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u16 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u16 v) tail, List.drop_append]
      have hll : ((ChunkTree.u16 v).eval []).length = (ChunkTree.u16 v).len := by
        simpa using ChunkTree.eval_length (.u16 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u32 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u32 v) tail, List.drop_append]
      have hll : ((ChunkTree.u32 v).eval []).length = (ChunkTree.u32 v).len := by
        simpa using ChunkTree.eval_length (.u32 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u64 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u64 v) tail, List.drop_append]
      have hll : ((ChunkTree.u64 v).eval []).length = (ChunkTree.u64 v).len := by
        simpa using ChunkTree.eval_length (.u64 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u128 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u128 v) tail, List.drop_append]
      have hll : ((ChunkTree.u128 v).eval []).length = (ChunkTree.u128 v).len := by
        simpa using ChunkTree.eval_length (.u128 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u256 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u256 v) tail, List.drop_append]
      have hll : ((ChunkTree.u256 v).eval []).length = (ChunkTree.u256 v).len := by
        simpa using ChunkTree.eval_length (.u256 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u512 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u512 v) tail, List.drop_append]
      have hll : ((ChunkTree.u512 v).eval []).length = (ChunkTree.u512 v).len := by
        simpa using ChunkTree.eval_length (.u512 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u1024 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u1024 v) tail, List.drop_append]
      have hll : ((ChunkTree.u1024 v).eval []).length = (ChunkTree.u1024 v).len := by
        simpa using ChunkTree.eval_length (.u1024 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u2048 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u2048 v) tail, List.drop_append]
      have hll : ((ChunkTree.u2048 v).eval []).length = (ChunkTree.u2048 v).len := by
        simpa using ChunkTree.eval_length (.u2048 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u4096 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u4096 v) tail, List.drop_append]
      have hll : ((ChunkTree.u4096 v).eval []).length = (ChunkTree.u4096 v).len := by
        simpa using ChunkTree.eval_length (.u4096 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl

/-- Take the first `n` bytes from `t.eval tail` without unpacking any unneeded right subtree. -/
private def ChunkTree.takeList : Nat → ChunkTree → List (BitVec 8) → List (BitVec 8)
  | 0, _, _ => []
  | n, .node _ l r, tail =>
    if n ≤ l.len then l.takeList n []
    else l.eval (r.takeList (n - l.len) tail)
  | n, .u4096 v, tail =>
    if n ≤ 64 then
      (AsmCore.Process.FileBytes.unpack64
        (Nat.mod (Nat.mod (Nat.mod (Nat.mod (Nat.mod (Nat.mod v
          AsmCore.Process.FileBytes.base2048)
          AsmCore.Process.FileBytes.base1024)
          AsmCore.Process.FileBytes.base512)
          AsmCore.Process.FileBytes.base256)
          AsmCore.Process.FileBytes.base128)
          AsmCore.Process.FileBytes.base64) []).take n
    else (AsmCore.Process.FileBytes.unpack4096 v tail).take n
  | n, t, tail => (t.eval tail).take n

private theorem take_unpackPair_le {f : Nat → List (BitVec 8) → List (BitVec 8)} {half base : Nat}
    (hf_app : ∀ v tail, f v tail = f v [] ++ tail)
    (hf_len : ∀ v tail, (f v tail).length = half + tail.length)
    (v : Nat) (tail : List (BitVec 8)) {n : Nat} (hn : n ≤ half) :
    (AsmCore.Process.FileBytes.unpackPair f base v tail).take n = (f (Nat.mod v base) []).take n := by
  unfold AsmCore.Process.FileBytes.unpackPair
  rw [hf_app (Nat.mod v base), List.take_append_of_le_length]
  have h0 : (f (Nat.mod v base) []).length = half := by simpa using hf_len (Nat.mod v base) []
  omega

private theorem ChunkTree.takeList_eq_take :
    ∀ (t : ChunkTree) (n : Nat) (tail : List (BitVec 8)),
      t.valid = true → (t.eval tail).take n = t.takeList n tail
  | _, 0, _, _ => by simp [ChunkTree.takeList]
  | .node len l r, n + 1, tail, hv => by
    simp only [ChunkTree.valid, Bool.and_eq_true, Nat.beq_eq] at hv
    rcases hv with ⟨⟨_, hvl⟩, hvr⟩
    simp only [ChunkTree.eval, AsmCore.Process.FileBytes.concat, ChunkTree.takeList]
    have hll : (l.eval []).length = l.len := by simpa using ChunkTree.eval_length l [] hvl
    split
    · next hle =>
      rw [ChunkTree.eval_append l (r.eval tail), List.take_append_of_le_length (by omega)]
      exact ChunkTree.takeList_eq_take l (n + 1) [] hvl
    · next hgt =>
      rw [ChunkTree.eval_append l (r.eval tail), List.take_append,
          List.take_of_length_le (by omega), hll,
          ← ChunkTree.eval_append l ((r.eval tail).take (n + 1 - l.len)),
          ChunkTree.takeList_eq_take r (n + 1 - l.len) tail hvr]
  | .u4096 v, n + 1, tail, _ => by
    simp only [ChunkTree.eval, ChunkTree.takeList]
    split
    · next hle =>
      rw [AsmCore.Process.FileBytes.unpack4096,
          take_unpackPair_le unpack2048_append unpack2048_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack2048,
          take_unpackPair_le unpack1024_append unpack1024_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack1024,
          take_unpackPair_le unpack512_append unpack512_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack512,
          take_unpackPair_le unpack256_append unpack256_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack256,
          take_unpackPair_le unpack128_append unpack128_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack128,
          take_unpackPair_le unpack64_append unpack64_length _ _ (by omega)]
    · rfl
  | .u8 _, _ + 1, _, _ => rfl
  | .u16 _, _ + 1, _, _ => rfl
  | .u32 _, _ + 1, _, _ => rfl
  | .u64 _, _ + 1, _, _ => rfl
  | .u128 _, _ + 1, _, _ => rfl
  | .u256 _, _ + 1, _, _ => rfl
  | .u512 _, _ + 1, _, _ => rfl
  | .u1024 _, _ + 1, _, _ => rfl
  | .u2048 _, _ + 1, _, _ => rfl

private theorem eval_node_fn (len : Nat) (l r : ChunkTree)
    (f g : List (BitVec 8) → List (BitVec 8)) (hl : l.eval = f) (hr : r.eval = g) :
    (ChunkTree.node len l r).eval = AsmCore.Process.FileBytes.concat f g := by
  subst hl; subst hr; funext tail; rfl

private theorem eval_u8_fn (v : Nat) : (ChunkTree.u8 v).eval = AsmCore.Process.FileBytes.unpack8 v := by funext t; rfl
private theorem eval_u16_fn (v : Nat) : (ChunkTree.u16 v).eval = AsmCore.Process.FileBytes.unpack16 v := by funext t; rfl
private theorem eval_u32_fn (v : Nat) : (ChunkTree.u32 v).eval = AsmCore.Process.FileBytes.unpack32 v := by funext t; rfl
private theorem eval_u64_fn (v : Nat) : (ChunkTree.u64 v).eval = AsmCore.Process.FileBytes.unpack64 v := by funext t; rfl
private theorem eval_u128_fn (v : Nat) : (ChunkTree.u128 v).eval = AsmCore.Process.FileBytes.unpack128 v := by funext t; rfl
private theorem eval_u256_fn (v : Nat) : (ChunkTree.u256 v).eval = AsmCore.Process.FileBytes.unpack256 v := by funext t; rfl
private theorem eval_u512_fn (v : Nat) : (ChunkTree.u512 v).eval = AsmCore.Process.FileBytes.unpack512 v := by funext t; rfl
private theorem eval_u1024_fn (v : Nat) : (ChunkTree.u1024 v).eval = AsmCore.Process.FileBytes.unpack1024 v := by funext t; rfl
private theorem eval_u2048_fn (v : Nat) : (ChunkTree.u2048 v).eval = AsmCore.Process.FileBytes.unpack2048 v := by funext t; rfl
private theorem eval_u4096_fn (v : Nat) : (ChunkTree.u4096 v).eval = AsmCore.Process.FileBytes.unpack4096 v := by funext t; rfl

open Lean Meta Elab Term in
private meta partial def parseFileBytesTree (e : Expr) : MetaM (Expr × Nat × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.concat 2 then
    let f := ec.getArg! 0
    let g := ec.getArg! 1
    let (lt, ll, hl) ← parseFileBytesTree f
    let (rt, rl, hr) ← parseFileBytesTree g
    let tot := ll + rl
    let totE := mkRawNatLit tot
    let nodeE := mkApp3 (mkConst ``ChunkTree.node) totE lt rt
    let prf := mkAppN (mkConst ``eval_node_fn) #[totE, lt, rt, f, g, hl, hr]
    return (nodeE, tot, prf)
  let mkLeaf (ctor eqLem : Name) (n : Nat) (v : Expr) : Expr × Nat × Expr :=
    (mkApp (mkConst ctor) v, n, mkApp (mkConst eqLem) v)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack4096 1 then
    return mkLeaf ``ChunkTree.u4096 ``eval_u4096_fn 4096 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack2048 1 then
    return mkLeaf ``ChunkTree.u2048 ``eval_u2048_fn 2048 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack1024 1 then
    return mkLeaf ``ChunkTree.u1024 ``eval_u1024_fn 1024 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack512 1 then
    return mkLeaf ``ChunkTree.u512 ``eval_u512_fn 512 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack256 1 then
    return mkLeaf ``ChunkTree.u256 ``eval_u256_fn 256 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack128 1 then
    return mkLeaf ``ChunkTree.u128 ``eval_u128_fn 128 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack64 1 then
    return mkLeaf ``ChunkTree.u64 ``eval_u64_fn 64 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack32 1 then
    return mkLeaf ``ChunkTree.u32 ``eval_u32_fn 32 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack16 1 then
    return mkLeaf ``ChunkTree.u16 ``eval_u16_fn 16 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack8 1 then
    return mkLeaf ``ChunkTree.u8 ``eval_u8_fn 8 (ec.getArg! 0)
  throwError "parseFileBytesTree: unexpected FileBytes node `{ec}`"

open Lean Meta Elab Term in
local elab "cli_elf_chunk_tree%" : term => do
  let some val := (← getConstInfo ``cliElfBytes).value?
    | throwError "cli_elf_chunk_tree%: cliElfBytes has no value"
  let vc := val.cleanupAnnotations
  unless vc.isApp do throwError "cli_elf_chunk_tree%: expected application"
  let (treeExpr, _, _) ← parseFileBytesTree vc.appFn!
  return treeExpr

open Lean Meta Elab Term in
local elab "cli_elf_tree_eq_proof%" : term => do
  let some val := (← getConstInfo ``cliElfBytes).value?
    | throwError "cli_elf_tree_eq_proof%: cliElfBytes has no value"
  let vc := val.cleanupAnnotations
  unless vc.isApp do throwError "cli_elf_tree_eq_proof%: expected application"
  let (_, _, fnEq) ← parseFileBytesTree vc.appFn!
  let hApp ← mkAppM ``congrFun #[fnEq, vc.appArg!]
  mkAppM ``Eq.symm #[hApp]

private def cliElfTree : ChunkTree := cli_elf_chunk_tree%

private theorem cliElfTree_valid : cliElfTree.valid = true := by rfl

private theorem cliElfBytes_eq_tree : cliElfBytes = cliElfTree.eval [] := by
  exact cli_elf_tree_eq_proof%

private theorem cliElfBytes_length : cliElfBytes.length = 1523448 := by
  rw [cliElfBytes_eq_tree, ChunkTree.eval_length cliElfTree [] cliElfTree_valid]
  rfl

private theorem cliElfBytes_take64 : cliElfBytes.take 64 = cliElfTree.takeList 64 [] := by
  rw [cliElfBytes_eq_tree, ChunkTree.takeList_eq_take cliElfTree 64 [] cliElfTree_valid]

/-! ## 2. Packed-`Nat` Bytes, Leaf-Aligned Slicing, & Depth-6 `StrTree` -/

private def natBytesLE : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | n + 1, v => BitVec.ofNat 8 (v % 256) :: natBytesLE n (v / 256)

private theorem natBytesLE_length : ∀ (n v : Nat), (natBytesLE n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [natBytesLE, natBytesLE_length n]

private theorem natBytesLE_add :
    ∀ (a b v : Nat), natBytesLE (a + b) v = natBytesLE a (v % 256 ^ a) ++ natBytesLE b (v / 256 ^ a)
  | 0, b, v => by simp [natBytesLE]
  | a + 1, b, v => by
    rw [Nat.succ_add]
    simp only [natBytesLE, List.cons_append]
    have hpow : 256 ^ (a + 1) = 256 * 256 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod1 : (v % 256 ^ (a + 1)) % 256 = v % 256 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hmod2 : (v % 256 ^ (a + 1)) / 256 = (v / 256) % 256 ^ a := by
      rw [hpow, Nat.mul_comm 256 (256 ^ a), Nat.mod_mul_left_div_self]
    have hdiv : v / 256 ^ (a + 1) = (v / 256) / 256 ^ a := by
      rw [hpow, Nat.div_div_eq_div_mul]
    rw [hmod1, hmod2, hdiv, natBytesLE_add a b (v / 256)]

private theorem natBytesLE_mod (n v : Nat) : natBytesLE n (v % 256 ^ n) = natBytesLE n v := by
  have h := natBytesLE_add n 0 v
  simp only [Nat.add_zero, natBytesLE, List.append_nil] at h
  exact h.symm

private theorem natBytesLE_getElem? :
    ∀ (n v k : Nat),
      (natBytesLE n v)[k]? =
        if k < n then some (BitVec.ofNat 8 ((v / 256 ^ k) % 256)) else none
  | 0, _, k => by simp [natBytesLE]
  | n + 1, v, 0 => by simp [natBytesLE]
  | n + 1, v, k + 1 => by
    simp only [natBytesLE, List.getElem?_cons_succ, natBytesLE_getElem? n (v / 256) k]
    have hdiv : (v / 256) / 256 ^ k = v / 256 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv]
    by_cases hk : k < n
    · have hk1 : k + 1 < n + 1 := Nat.succ_lt_succ hk
      simp [hk, hk1]
    · have hk1 : ¬(k + 1 < n + 1) := by omega
      simp [hk, hk1]

private theorem natBytesLE_drop (n k v : Nat) (hk : k ≤ n) :
    (natBytesLE n v).drop k = natBytesLE (n - k) (v / 256 ^ k) := by
  have hsplit : n = k + (n - k) := by omega
  have h0 : (natBytesLE n v).drop k = (natBytesLE (k + (n - k)) v).drop k := by rw [← hsplit]
  rw [h0, natBytesLE_add k (n - k) v, List.drop_append,
      List.drop_eq_nil_of_le (by rw [natBytesLE_length]; exact Nat.le_refl k), List.nil_append,
      natBytesLE_length, Nat.sub_self, List.drop_zero]

private theorem natBytesLE_take (n k v : Nat) (hk : k ≤ n) :
    (natBytesLE n v).take k = natBytesLE k v := by
  have hsplit : n = k + (n - k) := by omega
  have h0 : (natBytesLE n v).take k = (natBytesLE (k + (n - k)) v).take k := by rw [← hsplit]
  rw [h0, natBytesLE_add k (n - k) v,
      List.take_append_of_le_length (by rw [natBytesLE_length]; exact Nat.le_refl k),
      List.take_of_length_le (by rw [natBytesLE_length]; exact Nat.le_refl k)]
  exact natBytesLE_mod k v

private theorem pow256_eq_pow2 (k : Nat) : 256 ^ k = 2 ^ (8 * k) := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private theorem nat_land_eq_and (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem nat_shr_eq_shiftRight (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
private theorem nat_shl_eq_shiftLeft (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl

private theorem nat_div_256pow_eq_shr (v k : Nat) : v / 256 ^ k = Nat.shiftRight v (k * 8) := by
  rw [nat_shr_eq_shiftRight, pow256_eq_pow2, Nat.mul_comm 8 k, Nat.shiftRight_eq_div_pow]

private theorem nat_land_eq_mod_of_succ {a m k : Nat} (hm : m + 1 = 2 ^ k) :
    Nat.land a m = a % 2 ^ k := by
  have h : m = 2 ^ k - 1 := by omega
  rw [h, nat_land_eq_and, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv8_ofNat_mod (n : Nat) : BitVec.ofNat 8 (n % 256) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem unpack8_eq_natBytesLE (v : Nat) (tail : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack8 v tail = natBytesLE 8 v ++ tail := by
  simp only [AsmCore.Process.FileBytes.unpack8, natBytesLE, List.cons_append, List.nil_append, bv8_ofNat_mod]
  simp only [Nat.div_div_eq_div_mul]
  rfl

private theorem unpackPair_eq_natBytesLE {f : Nat → List (BitVec 8) → List (BitVec 8)} {half base : Nat}
    (hbase : base = 256 ^ half)
    (hf : ∀ v tail, f v tail = natBytesLE half v ++ tail) (v : Nat) (tail : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpackPair f base v tail = natBytesLE (half + half) v ++ tail := by
  unfold AsmCore.Process.FileBytes.unpackPair
  change f (v % base) (f (v / base) tail) = _
  rw [hbase, hf, hf, ← List.append_assoc, ← natBytesLE_add]

set_option exponentiation.threshold 32768 in
private theorem base8_eq : AsmCore.Process.FileBytes.base8 = 256 ^ 8 := rfl
set_option exponentiation.threshold 32768 in
private theorem base16_eq : AsmCore.Process.FileBytes.base16 = 256 ^ 16 := by
  change AsmCore.Process.FileBytes.base8 * AsmCore.Process.FileBytes.base8 = _; rw [base8_eq, ← Nat.pow_add]
set_option exponentiation.threshold 32768 in
private theorem base32_eq : AsmCore.Process.FileBytes.base32 = 256 ^ 32 := by
  change AsmCore.Process.FileBytes.base16 * AsmCore.Process.FileBytes.base16 = _; rw [base16_eq, ← Nat.pow_add]
set_option exponentiation.threshold 32768 in
private theorem base64_eq : AsmCore.Process.FileBytes.base64 = 256 ^ 64 := by
  change AsmCore.Process.FileBytes.base32 * AsmCore.Process.FileBytes.base32 = _; rw [base32_eq, ← Nat.pow_add]
set_option exponentiation.threshold 32768 in
private theorem base128_eq : AsmCore.Process.FileBytes.base128 = 256 ^ 128 := by
  change AsmCore.Process.FileBytes.base64 * AsmCore.Process.FileBytes.base64 = _; rw [base64_eq, ← Nat.pow_add]
set_option exponentiation.threshold 32768 in
private theorem base256_eq : AsmCore.Process.FileBytes.base256 = 256 ^ 256 := by
  change AsmCore.Process.FileBytes.base128 * AsmCore.Process.FileBytes.base128 = _; rw [base128_eq, ← Nat.pow_add]
set_option exponentiation.threshold 32768 in
private theorem base512_eq : AsmCore.Process.FileBytes.base512 = 256 ^ 512 := by
  change AsmCore.Process.FileBytes.base256 * AsmCore.Process.FileBytes.base256 = _; rw [base256_eq, ← Nat.pow_add]
set_option exponentiation.threshold 32768 in
private theorem base1024_eq : AsmCore.Process.FileBytes.base1024 = 256 ^ 1024 := by
  change AsmCore.Process.FileBytes.base512 * AsmCore.Process.FileBytes.base512 = _; rw [base512_eq, ← Nat.pow_add]
set_option exponentiation.threshold 32768 in
private theorem base2048_eq : AsmCore.Process.FileBytes.base2048 = 256 ^ 2048 := by
  change AsmCore.Process.FileBytes.base1024 * AsmCore.Process.FileBytes.base1024 = _; rw [base1024_eq, ← Nat.pow_add]

private theorem unpack16_eq_natBytesLE (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack16 v t = natBytesLE 16 v ++ t :=
  unpackPair_eq_natBytesLE base8_eq unpack8_eq_natBytesLE v t
private theorem unpack32_eq_natBytesLE (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack32 v t = natBytesLE 32 v ++ t :=
  unpackPair_eq_natBytesLE base16_eq unpack16_eq_natBytesLE v t
private theorem unpack64_eq_natBytesLE (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack64 v t = natBytesLE 64 v ++ t :=
  unpackPair_eq_natBytesLE base32_eq unpack32_eq_natBytesLE v t
private theorem unpack128_eq_natBytesLE (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack128 v t = natBytesLE 128 v ++ t :=
  unpackPair_eq_natBytesLE base64_eq unpack64_eq_natBytesLE v t
private theorem unpack256_eq_natBytesLE (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack256 v t = natBytesLE 256 v ++ t :=
  unpackPair_eq_natBytesLE base128_eq unpack128_eq_natBytesLE v t
private theorem unpack512_eq_natBytesLE (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack512 v t = natBytesLE 512 v ++ t :=
  unpackPair_eq_natBytesLE base256_eq unpack256_eq_natBytesLE v t
private theorem unpack1024_eq_natBytesLE (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack1024 v t = natBytesLE 1024 v ++ t :=
  unpackPair_eq_natBytesLE base512_eq unpack512_eq_natBytesLE v t
private theorem unpack2048_eq_natBytesLE (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack2048 v t = natBytesLE 2048 v ++ t :=
  unpackPair_eq_natBytesLE base1024_eq unpack1024_eq_natBytesLE v t
private theorem unpack4096_eq_natBytesLE (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack4096 v t = natBytesLE 4096 v ++ t :=
  unpackPair_eq_natBytesLE base2048_eq unpack2048_eq_natBytesLE v t

open Lean in
local elab "mask_bits% " k:num : term => return mkRawNatLit ((1 <<< k.getNat) - 1)

private def maskPow : Nat → Nat
  | 0 => 0xffffffffffffffff
  | 1 => mask_bits% 128
  | 2 => mask_bits% 256
  | 3 => mask_bits% 512
  | 4 => mask_bits% 1024
  | 5 => mask_bits% 2048
  | 6 => mask_bits% 4096
  | 7 => mask_bits% 8192
  | _ => mask_bits% 16384

set_option exponentiation.threshold 32768 in
private theorem maskPow3_succ : maskPow 3 + 1 = 2 ^ 512 := by
  have h : maskPow 3 + 1 = AsmCore.Process.FileBytes.base64 := rfl
  rw [h, base64_eq, pow256_eq_pow2]
set_option exponentiation.threshold 32768 in
private theorem maskPow4_succ : maskPow 4 + 1 = 2 ^ 1024 := by
  have h : maskPow 4 + 1 = AsmCore.Process.FileBytes.base128 := rfl
  rw [h, base128_eq, pow256_eq_pow2]
set_option exponentiation.threshold 32768 in
private theorem maskPow5_succ : maskPow 5 + 1 = 2 ^ 2048 := by
  have h : maskPow 5 + 1 = AsmCore.Process.FileBytes.base256 := rfl
  rw [h, base256_eq, pow256_eq_pow2]
set_option exponentiation.threshold 32768 in
private theorem maskPow6_succ : maskPow 6 + 1 = 2 ^ 4096 := by
  have h : maskPow 6 + 1 = AsmCore.Process.FileBytes.base512 := rfl
  rw [h, base512_eq, pow256_eq_pow2]
set_option exponentiation.threshold 32768 in
private theorem maskPow7_succ : maskPow 7 + 1 = 2 ^ 8192 := by
  have h : maskPow 7 + 1 = AsmCore.Process.FileBytes.base1024 := rfl
  rw [h, base1024_eq, pow256_eq_pow2]
set_option exponentiation.threshold 32768 in
private theorem maskPow8_succ : maskPow 8 + 1 = 2 ^ 16384 := by
  have h : maskPow 8 + 1 = AsmCore.Process.FileBytes.base2048 := rfl
  rw [h, base2048_eq, pow256_eq_pow2]

private def bitsPow : Nat → Nat
  | 0 => 64
  | 1 => 128
  | 2 => 256
  | 3 => 512
  | 4 => 1024
  | 5 => 2048
  | 6 => 4096
  | 7 => 8192
  | _ => 16384

private def bytesPow : Nat → Nat
  | 0 => 8
  | 1 => 16
  | 2 => 32
  | 3 => 64
  | 4 => 128
  | 5 => 256
  | 6 => 512
  | 7 => 1024
  | 8 => 2048
  | _ => 4096

private def unpack64sPow : Nat → Nat → List Nat → List Nat
  | 0, v, acc => v :: acc
  | 1, v, acc => v :: acc
  | 2, v, acc => v :: acc
  | 3, v, acc => v :: acc
  | k + 1, v, acc =>
    unpack64sPow k (Nat.land v (maskPow k)) (unpack64sPow k (Nat.shiftRight v (bitsPow k)) acc)

private def eval64s : List Nat → List (BitVec 8)
  | [] => []
  | c :: cs => natBytesLE 64 c ++ eval64s cs

private theorem eval64s_append (xs ys : List Nat) :
    eval64s (xs ++ ys) = eval64s xs ++ eval64s ys := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp [eval64s, ih, List.append_assoc]

private theorem eval64s_length (xs : List Nat) : (eval64s xs).length = 64 * xs.length := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp [eval64s, natBytesLE_length, ih]; omega

private theorem eval64s_drop (xs : List Nat) (k : Nat) :
    (eval64s xs).drop (64 * k) = eval64s (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp [eval64s]
    | cons c cs =>
      simp only [eval64s, List.drop_succ_cons]
      rw [show 64 * (k + 1) = 64 + 64 * k by omega, List.drop_append,
          List.drop_eq_nil_of_le (by rw [natBytesLE_length]; omega), List.nil_append,
          natBytesLE_length, Nat.add_sub_cancel_left]
      exact ih cs

private theorem unpack64sPow_step (k : Nat) (hk : 3 ≤ k) (v : Nat) (acc : List Nat) :
    unpack64sPow (k + 1) v acc =
      unpack64sPow k (Nat.land v (maskPow k)) (unpack64sPow k (Nat.shiftRight v (bitsPow k)) acc) := by
  match k, hk with
  | k' + 3, _ => rfl

private theorem unpack64sPow_eval :
    ∀ (k : Nat), 3 ≤ k → k ≤ 9 → ∀ (v : Nat) (acc : List Nat),
      eval64s (unpack64sPow k v acc) = natBytesLE (bytesPow k) v ++ eval64s acc
  | 3, _, _, v, acc => rfl
  | 4, _, _, v, acc => by
    rw [unpack64sPow_step 3 (by omega), unpack64sPow_eval 3 (by omega) (by omega),
        unpack64sPow_eval 3 (by omega) (by omega)]
    simp only [bytesPow, bitsPow]
    rw [nat_land_eq_mod_of_succ maskPow3_succ, show (512 : Nat) = 8 * 64 by decide,
        ← pow256_eq_pow2 64, Nat.mul_comm 8 64,
        ← nat_div_256pow_eq_shr v 64, ← List.append_assoc, ← natBytesLE_add 64 64 v]
  | 5, _, _, v, acc => by
    rw [unpack64sPow_step 4 (by omega), unpack64sPow_eval 4 (by omega) (by omega),
        unpack64sPow_eval 4 (by omega) (by omega)]
    simp only [bytesPow, bitsPow]
    rw [nat_land_eq_mod_of_succ maskPow4_succ, show (1024 : Nat) = 8 * 128 by decide,
        ← pow256_eq_pow2 128, Nat.mul_comm 8 128,
        ← nat_div_256pow_eq_shr v 128, ← List.append_assoc, ← natBytesLE_add 128 128 v]
  | 6, _, _, v, acc => by
    rw [unpack64sPow_step 5 (by omega), unpack64sPow_eval 5 (by omega) (by omega),
        unpack64sPow_eval 5 (by omega) (by omega)]
    simp only [bytesPow, bitsPow]
    rw [nat_land_eq_mod_of_succ maskPow5_succ, show (2048 : Nat) = 8 * 256 by decide,
        ← pow256_eq_pow2 256, Nat.mul_comm 8 256,
        ← nat_div_256pow_eq_shr v 256, ← List.append_assoc, ← natBytesLE_add 256 256 v]
  | 7, _, _, v, acc => by
    rw [unpack64sPow_step 6 (by omega), unpack64sPow_eval 6 (by omega) (by omega),
        unpack64sPow_eval 6 (by omega) (by omega)]
    simp only [bytesPow, bitsPow]
    rw [nat_land_eq_mod_of_succ maskPow6_succ, show (4096 : Nat) = 8 * 512 by decide,
        ← pow256_eq_pow2 512, Nat.mul_comm 8 512,
        ← nat_div_256pow_eq_shr v 512, ← List.append_assoc, ← natBytesLE_add 512 512 v]
  | 8, _, _, v, acc => by
    rw [unpack64sPow_step 7 (by omega), unpack64sPow_eval 7 (by omega) (by omega),
        unpack64sPow_eval 7 (by omega) (by omega)]
    simp only [bytesPow, bitsPow]
    rw [nat_land_eq_mod_of_succ maskPow7_succ, show (8192 : Nat) = 8 * 1024 by decide,
        ← pow256_eq_pow2 1024, Nat.mul_comm 8 1024,
        ← nat_div_256pow_eq_shr v 1024, ← List.append_assoc, ← natBytesLE_add 1024 1024 v]
  | 9, _, _, v, acc => by
    rw [unpack64sPow_step 8 (by omega), unpack64sPow_eval 8 (by omega) (by omega),
        unpack64sPow_eval 8 (by omega) (by omega)]
    simp only [bytesPow, bitsPow]
    rw [nat_land_eq_mod_of_succ maskPow8_succ, show (16384 : Nat) = 8 * 2048 by decide,
        ← pow256_eq_pow2 2048, Nat.mul_comm 8 2048,
        ← nat_div_256pow_eq_shr v 2048, ← List.append_assoc, ← natBytesLE_add 2048 2048 v]
  | 0, h1, _, _, _ | 1, h1, _, _, _ | 2, h1, _, _, _ | _ + 10, _, h1, _, _ => by omega

private def ChunkTree.sliceAlignOk (lo hi : Nat) : ChunkTree → Nat → Bool
  | .node len l r, base =>
    if Nat.ble (base + len) lo || Nat.ble hi base then true
    else l.sliceAlignOk lo hi base && r.sliceAlignOk lo hi (base + l.len)
  | t, base =>
    Nat.ble (base + t.len) lo || Nat.ble hi base ||
    (Nat.ble lo base && Nat.ble (base + t.len) hi)

private def ChunkTree.sliceLeaves (lo hi : Nat) : ChunkTree → Nat → List (Nat × Nat) → List (Nat × Nat)
  | .node len l r, base, acc =>
    if Nat.ble (base + len) lo || Nat.ble hi base then acc
    else l.sliceLeaves lo hi base (r.sliceLeaves lo hi (base + l.len) acc)
  | .u8 v, base, acc => if Nat.ble (base + 8) lo || Nat.ble hi base then acc else (0, v) :: acc
  | .u16 v, base, acc => if Nat.ble (base + 16) lo || Nat.ble hi base then acc else (1, v) :: acc
  | .u32 v, base, acc => if Nat.ble (base + 32) lo || Nat.ble hi base then acc else (2, v) :: acc
  | .u64 v, base, acc => if Nat.ble (base + 64) lo || Nat.ble hi base then acc else (3, v) :: acc
  | .u128 v, base, acc => if Nat.ble (base + 128) lo || Nat.ble hi base then acc else (4, v) :: acc
  | .u256 v, base, acc => if Nat.ble (base + 256) lo || Nat.ble hi base then acc else (5, v) :: acc
  | .u512 v, base, acc => if Nat.ble (base + 512) lo || Nat.ble hi base then acc else (6, v) :: acc
  | .u1024 v, base, acc => if Nat.ble (base + 1024) lo || Nat.ble hi base then acc else (7, v) :: acc
  | .u2048 v, base, acc => if Nat.ble (base + 2048) lo || Nat.ble hi base then acc else (8, v) :: acc
  | .u4096 v, base, acc => if Nat.ble (base + 4096) lo || Nat.ble hi base then acc else (9, v) :: acc

private def evalLeaves : List (Nat × Nat) → List (BitVec 8)
  | [] => []
  | (p, v) :: rest => natBytesLE (bytesPow p) v ++ evalLeaves rest

private theorem list_drop_take_append {α : Type} (xs ys : List α) (lo hi base : Nat) :
    ((xs ++ ys).drop (lo - base)).take (hi - max lo base) =
      ((xs.drop (lo - base)).take (hi - max lo base)) ++
      ((ys.drop (lo - (base + xs.length))).take (hi - max lo (base + xs.length))) := by
  rw [List.drop_append, List.take_append]
  congr 1
  have h1 : lo - base - xs.length = lo - (base + xs.length) := by omega
  have h2 : hi - max lo base - (xs.drop (lo - base)).length = hi - max lo (base + xs.length) := by
    rw [List.length_drop]; omega
  rw [h1, h2]

private theorem ChunkTree.sliceLeaves_acc (lo hi : Nat) :
    ∀ (t : ChunkTree) (base : Nat) (acc : List (Nat × Nat)),
      t.sliceLeaves lo hi base acc = t.sliceLeaves lo hi base [] ++ acc
  | .node len l r, base, acc => by
    simp only [ChunkTree.sliceLeaves]
    split
    · simp
    · rw [ChunkTree.sliceLeaves_acc lo hi l base,
          ChunkTree.sliceLeaves_acc lo hi r (base + l.len),
          ChunkTree.sliceLeaves_acc lo hi l base (r.sliceLeaves lo hi (base + l.len) []),
          List.append_assoc]
  | .u8 _, _, _ | .u16 _, _, _ | .u32 _, _, _ | .u64 _, _, _ | .u128 _, _, _
  | .u256 _, _, _ | .u512 _, _, _ | .u1024 _, _, _ | .u2048 _, _, _ | .u4096 _, _, _ => by
    simp only [ChunkTree.sliceLeaves]
    split <;> simp

private theorem evalLeaves_append (xs ys : List (Nat × Nat)) :
    evalLeaves (xs ++ ys) = evalLeaves xs ++ evalLeaves ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [evalLeaves, ih, List.append_assoc]

private theorem leaf_slice_eval (n p v lo hi base : Nat)
    (heval : natBytesLE (bytesPow p) v = natBytesLE n v) (hn : n = bytesPow p)
    (ha : (Nat.ble (base + n) lo || Nat.ble hi base ||
           (Nat.ble lo base && Nat.ble (base + n) hi)) = true) :
    evalLeaves (if Nat.ble (base + n) lo || Nat.ble hi base then [] else [(p, v)]) =
      ((natBytesLE n v).drop (lo - base)).take (hi - max lo base) := by
  by_cases hout : (Nat.ble (base + n) lo || Nat.ble hi base) = true
  · simp only [hout, ↓reduceIte, evalLeaves]
    simp only [Bool.or_eq_true, Nat.ble_eq] at hout
    rcases hout with h1 | h2
    · rw [List.drop_eq_nil_of_le (by rw [natBytesLE_length]; omega), List.take_nil]
    · rw [show hi - max lo base = 0 by omega, List.take_zero]
  · simp only [hout, Bool.false_eq_true, ↓reduceIte, evalLeaves, List.append_nil]
    simp only [hout, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at ha
    rw [heval, show lo - base = 0 by omega, List.drop_zero,
        List.take_of_length_le (by rw [natBytesLE_length]; omega)]

private theorem ChunkTree.sliceLeaves_eval (lo hi : Nat) :
    ∀ (t : ChunkTree) (base : Nat),
      t.valid = true → t.sliceAlignOk lo hi base = true →
      evalLeaves (t.sliceLeaves lo hi base []) =
        ((t.eval []).drop (lo - base)).take (hi - max lo base)
  | .node len l r, base, hv, ha => by
    have hv' := hv
    simp only [ChunkTree.valid, Bool.and_eq_true, Nat.beq_eq] at hv
    rcases hv with ⟨⟨hlen, hvl⟩, hvr⟩
    have hll : (l.eval []).length = l.len := by simpa using ChunkTree.eval_length l [] hvl
    simp only [ChunkTree.sliceLeaves, ChunkTree.sliceAlignOk] at ha ⊢
    by_cases hout : (Nat.ble (base + len) lo || Nat.ble hi base) = true
    · simp only [hout, ↓reduceIte, evalLeaves]
      simp only [Bool.or_eq_true, Nat.ble_eq] at hout
      have htot : ((ChunkTree.node len l r).eval []).length = len := by
        simpa [ChunkTree.len] using ChunkTree.eval_length (.node len l r) [] hv'
      rcases hout with h1 | h2
      · rw [List.drop_eq_nil_of_le (by rw [htot]; omega), List.take_nil]
      · rw [show hi - max lo base = 0 by omega, List.take_zero]
    · simp only [hout, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      simp only [Bool.and_eq_true] at ha
      rw [ChunkTree.sliceLeaves_acc, evalLeaves_append,
          ChunkTree.sliceLeaves_eval lo hi l base hvl ha.1,
          ChunkTree.sliceLeaves_eval lo hi r (base + l.len) hvr ha.2]
      simp only [ChunkTree.eval, AsmCore.Process.FileBytes.concat]
      rw [ChunkTree.eval_append l (r.eval []), list_drop_take_append, hll]
  | .u8 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack8_eq_natBytesLE, List.append_nil] using leaf_slice_eval 8 0 v lo hi base rfl rfl ha
  | .u16 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack16_eq_natBytesLE, List.append_nil] using leaf_slice_eval 16 1 v lo hi base rfl rfl ha
  | .u32 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack32_eq_natBytesLE, List.append_nil] using leaf_slice_eval 32 2 v lo hi base rfl rfl ha
  | .u64 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack64_eq_natBytesLE, List.append_nil] using leaf_slice_eval 64 3 v lo hi base rfl rfl ha
  | .u128 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack128_eq_natBytesLE, List.append_nil] using leaf_slice_eval 128 4 v lo hi base rfl rfl ha
  | .u256 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack256_eq_natBytesLE, List.append_nil] using leaf_slice_eval 256 5 v lo hi base rfl rfl ha
  | .u512 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack512_eq_natBytesLE, List.append_nil] using leaf_slice_eval 512 6 v lo hi base rfl rfl ha
  | .u1024 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack1024_eq_natBytesLE, List.append_nil] using leaf_slice_eval 1024 7 v lo hi base rfl rfl ha
  | .u2048 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack2048_eq_natBytesLE, List.append_nil] using leaf_slice_eval 2048 8 v lo hi base rfl rfl ha
  | .u4096 v, base, _, ha => by
    simpa [ChunkTree.sliceLeaves, ChunkTree.eval, unpack4096_eq_natBytesLE, List.append_nil] using leaf_slice_eval 4096 9 v lo hi base rfl rfl ha

private def leavesTo64s : List (Nat × Nat) → List Nat
  | [] => []
  | (p, v) :: rest => unpack64sPow p v (leavesTo64s rest)

private def allLeavesGe64 : List (Nat × Nat) → Bool
  | [] => true
  | (p, _) :: rest => Nat.ble 3 p && Nat.ble p 9 && allLeavesGe64 rest

private theorem leavesTo64s_eval :
    ∀ (xs : List (Nat × Nat)), allLeavesGe64 xs = true → eval64s (leavesTo64s xs) = evalLeaves xs
  | [], _ => rfl
  | (p, v) :: rest, h => by
    simp only [allLeavesGe64, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [leavesTo64s, evalLeaves]
    rw [unpack64sPow_eval p h.1.1 h.1.2, leavesTo64s_eval rest h.2]

/-- Depth-6 binary tree of 4096-byte packed `Nat` leaves covering `.strtab`. -/
private inductive StrTree where
  | empty
  | leaf (v : Nat)
  | node (l r : StrTree)

private def StrTree.getChunk : Nat → StrTree → Nat → Nat
  | 0, .leaf v, _ => v
  | d + 1, .node l r, idx =>
    bif Nat.beq (Nat.land (Nat.shiftRight idx d) 1) 0 then
      l.getChunk d idx
    else
      r.getChunk d idx
  | _, _, _ => 0

private def StrTree.getChunk6 (t : StrTree) (idx : Nat) : Nat :=
  FastElfCore.withNat idx fun i => t.getChunk 6 i

private def StrTree.eval4096 : Nat → StrTree → List (BitVec 8)
  | 0, .leaf v => natBytesLE 4096 v
  | 0, .empty => []
  | d + 1, .node l r => l.eval4096 d ++ r.eval4096 d
  | _, _ => []

private def StrTree.fullLeft : Nat → StrTree → Bool
  | 0, .leaf _ => true
  | d + 1, .node l r => l.fullLeft d && r.fullLeft d
  | _, _ => false

private def StrTree.shapeOk : Nat → StrTree → Bool
  | 0, .leaf _ => true
  | 0, .empty => true
  | _ + 1, .empty => true
  | d + 1, .node l r =>
    match r with
    | .empty => l.shapeOk d
    | _ => l.fullLeft d && r.shapeOk d
  | _, _ => false

private theorem StrTree.eval4096_full_len :
    ∀ (d : Nat) (t : StrTree), t.fullLeft d = true → (t.eval4096 d).length = 2 ^ d * 4096
  | 0, .leaf _, _ => by simp [StrTree.eval4096, natBytesLE_length]
  | 0, .empty, h => by cases h
  | 0, .node _ _, h => by cases h
  | d + 1, .node l r, h => by
    simp only [StrTree.fullLeft, Bool.and_eq_true] at h
    simp only [StrTree.eval4096, List.length_append,
      StrTree.eval4096_full_len d l h.1, StrTree.eval4096_full_len d r h.2]
    rw [Nat.pow_succ]; omega
  | _ + 1, .empty, h => by cases h
  | _ + 1, .leaf _, h => by cases h

private theorem StrTree.fullLeft_imp_shapeOk :
    ∀ (k : Nat) (u : StrTree), u.fullLeft k = true → u.shapeOk k = true
  | 0, .leaf _, _ => rfl
  | 0, .empty, h => by cases h
  | 0, .node _ _, h => by cases h
  | _ + 1, .empty, h => by cases h
  | _ + 1, .leaf _, h => by cases h
  | k + 1, .node a b, h => by
    simp only [StrTree.fullLeft, Bool.and_eq_true] at h
    cases b with
    | empty => cases k <;> cases h.2
    | leaf v => simp [StrTree.shapeOk, h.1, StrTree.fullLeft_imp_shapeOk k (.leaf v) h.2]
    | node x y => simp [StrTree.shapeOk, h.1, StrTree.fullLeft_imp_shapeOk k (.node x y) h.2]

private theorem StrTree.eval4096_empty (k : Nat) : StrTree.empty.eval4096 k = [] := by
  cases k <;> rfl

private theorem StrTree.eval4096_le_pow :
    ∀ (k : Nat) (u : StrTree), u.shapeOk k = true → (u.eval4096 k).length ≤ 2 ^ k * 4096
  | 0, .empty, _ => by simp [StrTree.eval4096]
  | 0, .leaf v, _ => by simp [StrTree.eval4096, natBytesLE_length]
  | 0, .node _ _, h => by cases h
  | _ + 1, .empty, _ => by simp [StrTree.eval4096]
  | _ + 1, .leaf _, h => by cases h
  | k + 1, .node u1 u2, hu => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [StrTree.shapeOk] at hu
    simp only [StrTree.eval4096, List.length_append, hpow, Nat.add_mul]
    cases u2 with
    | empty =>
      rw [StrTree.eval4096_empty, List.length_nil, Nat.add_zero]
      exact Nat.le_trans (StrTree.eval4096_le_pow k u1 hu) (Nat.le_add_right _ _)
    | leaf v =>
      simp only [Bool.and_eq_true] at hu
      have h1 := StrTree.eval4096_full_len k u1 hu.1
      have h2 := StrTree.eval4096_le_pow k (.leaf v) hu.2
      rw [h1]; exact Nat.add_le_add_left h2 _
    | node a b =>
      simp only [Bool.and_eq_true] at hu
      have h1 := StrTree.eval4096_full_len k u1 hu.1
      have h2 := StrTree.eval4096_le_pow k (.node a b) hu.2
      rw [h1]; exact Nat.add_le_add_left h2 _

private theorem StrTree.getChunk_sub_pow (d idx : Nat) (hge : 2 ^ d ≤ idx) :
    ∀ (k : Nat) (u : StrTree), k ≤ d → u.getChunk k idx = u.getChunk k (idx - 2 ^ d)
  | 0, .empty, _ => rfl
  | 0, .leaf _, _ => rfl
  | 0, .node _ _, _ => rfl
  | _ + 1, .empty, _ => rfl
  | _ + 1, .leaf _, _ => rfl
  | k + 1, .node u1 u2, hkd => by
    have hbit_eq : Nat.land (Nat.shiftRight idx k) 1 = Nat.land (Nat.shiftRight (idx - 2 ^ d) k) 1 := by
      rw [nat_land_eq_and, nat_land_eq_and, nat_shr_eq_shiftRight, nat_shr_eq_shiftRight,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.and_one_is_mod]
      have hpow : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have heven : 2 ∣ 2 ^ (d - k) := by
        have hdk : 1 ≤ d - k := by omega
        rw [show d - k = (d - k - 1) + 1 by omega, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      have h1 : idx = (idx - 2 ^ d) + 2 ^ k * 2 ^ (d - k) := by rw [← hpow]; omega
      have h2 : idx / 2 ^ k = (idx - 2 ^ d) / 2 ^ k + 2 ^ (d - k) := by
        conv => lhs; rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      rw [h2]
      rcases heven with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left]
    simp only [StrTree.getChunk, hbit_eq]
    cases Nat.beq (Nat.land (Nat.shiftRight (idx - 2 ^ d) k) 1) 0
    · exact StrTree.getChunk_sub_pow d idx hge k u2 (by omega)
    · exact StrTree.getChunk_sub_pow d idx hge k u1 (by omega)

private theorem StrTree.eval4096_drop_chunk :
    ∀ (d : Nat) (t : StrTree) (idx : Nat),
      t.shapeOk d = true → (idx + 1) * 4096 ≤ (t.eval4096 d).length →
      ((t.eval4096 d).drop (idx * 4096)).take 4096 = natBytesLE 4096 (t.getChunk d idx)
  | 0, .leaf v, idx, _, hlen => by
    simp only [StrTree.eval4096, natBytesLE_length] at hlen
    have h0 : idx = 0 := by omega
    subst h0
    simp [StrTree.eval4096, StrTree.getChunk, List.take_of_length_le, natBytesLE_length]
  | 0, .empty, _, _, hlen => by simp [StrTree.eval4096] at hlen
  | 0, .node _ _, _, hsh, _ => by cases hsh
  | d + 1, .empty, _, _, hlen => by simp [StrTree.eval4096] at hlen
  | d + 1, .leaf _, _, hsh, _ => by cases hsh
  | d + 1, .node l r, idx, hsh, hlen => by
    simp only [StrTree.eval4096, List.length_append] at hlen ⊢
    have hbit : (Nat.land (Nat.shiftRight idx d) 1) = (idx / 2 ^ d) % 2 := by
      rw [nat_land_eq_and, nat_shr_eq_shiftRight, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hpow2 : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
    have hmax := StrTree.eval4096_le_pow (d + 1) (.node l r) hsh
    simp only [StrTree.eval4096, List.length_append] at hmax
    have hlt2 : idx < 2 ^ (d + 1) := by omega
    have hdiv2 : idx / 2 ^ d < 2 := by
      rw [hpow2] at hlt2
      exact Nat.div_lt_of_lt_mul hlt2
    have hbound :
        (Nat.beq (Nat.land (Nat.shiftRight idx d) 1) 0 = true → idx < 2 ^ d) ∧
        (Nat.beq (Nat.land (Nat.shiftRight idx d) 1) 0 = false → 2 ^ d ≤ idx) := by
      constructor
      · intro hb
        have h0 : (idx / 2 ^ d) % 2 = 0 := by rw [← hbit]; exact Nat.eq_of_beq_eq_true hb
        have hq : idx / 2 ^ d = 0 := by generalize idx / 2 ^ d = q at hdiv2 h0 ⊢; omega
        exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos d)).mp hq
      · intro hb
        have hne : (idx / 2 ^ d) % 2 ≠ 0 := by
          intro hz; rw [← hbit] at hz; rw [hz] at hb; cases hb
        have hq : idx / 2 ^ d = 1 := by generalize idx / 2 ^ d = q at hdiv2 hne ⊢; omega
        have hmul := Nat.div_mul_le_self idx (2 ^ d)
        rw [hq, Nat.one_mul] at hmul; exact hmul
    have hsplit : (r = .empty ∧ l.shapeOk d = true) ∨ (l.fullLeft d = true ∧ r.shapeOk d = true) := by
      simp only [StrTree.shapeOk] at hsh
      cases r with
      | empty => exact Or.inl ⟨rfl, hsh⟩
      | leaf _ => exact Or.inr (Bool.and_eq_true _ _ |>.mp hsh)
      | node _ _ => exact Or.inr (Bool.and_eq_true _ _ |>.mp hsh)
    rcases hsplit with ⟨rfl, hsh_l⟩ | ⟨hfl, hsh_r⟩
    · simp only [StrTree.eval4096_empty, List.length_nil, Nat.add_zero, List.append_nil] at hlen ⊢
      have hll_le := StrTree.eval4096_le_pow d l hsh_l
      have hidx_lt : idx < 2 ^ d := by omega
      have hb0 : Nat.beq (Nat.land (Nat.shiftRight idx d) 1) 0 = true := by
        rw [hbit, Nat.div_eq_of_lt hidx_lt]; rfl
      simp only [StrTree.getChunk, hb0, Bool.cond_true]
      exact StrTree.eval4096_drop_chunk d l idx hsh_l hlen
    · have hll := StrTree.eval4096_full_len d l hfl
      have hsh_l := StrTree.fullLeft_imp_shapeOk d l hfl
      cases hcb : Nat.beq (Nat.land (Nat.shiftRight idx d) 1) 0 with
      | true =>
        have hlt := hbound.1 hcb
        have h1 : (idx + 1) * 4096 ≤ (l.eval4096 d).length := by
          rw [hll]; exact Nat.mul_le_mul_right 4096 hlt
        have h1' : idx * 4096 ≤ (l.eval4096 d).length := Nat.le_trans (Nat.mul_le_mul_right 4096 (Nat.le_succ idx)) h1
        have h1'' : 4096 ≤ ((l.eval4096 d).drop (idx * 4096)).length := by
          rw [List.length_drop, Nat.add_mul, Nat.one_mul] at *; exact Nat.le_sub_of_add_le' h1
        simp only [StrTree.getChunk, hcb, Bool.cond_true]
        rw [List.drop_append_of_le_length h1', List.take_append_of_le_length h1'']
        exact StrTree.eval4096_drop_chunk d l idx hsh_l h1
      | false =>
        have hge := hbound.2 hcb
        have h1 : (l.eval4096 d).length ≤ idx * 4096 := by
          rw [hll]; exact Nat.mul_le_mul_right 4096 hge
        have h2 : (idx - 2 ^ d + 1) * 4096 ≤ (r.eval4096 d).length := by
          rw [hll] at hlen
          have hadd : (idx - 2 ^ d + 1) + 2 ^ d = idx + 1 := by omega
          have hmul : (idx - 2 ^ d + 1) * 4096 + 2 ^ d * 4096 = (idx + 1) * 4096 := by
            rw [← Nat.add_mul, hadd]
          exact Nat.le_of_add_le_add_left (a := 2 ^ d * 4096) (by rw [Nat.add_comm (2 ^ d * 4096), hmul]; exact hlen)
        simp only [StrTree.getChunk, hcb, Bool.cond_false]
        rw [List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append, hll]
        have hsub : idx * 4096 - 2 ^ d * 4096 = (idx - 2 ^ d) * 4096 := by rw [Nat.sub_mul]
        rw [hsub, StrTree.getChunk_sub_pow d idx hge d r (Nat.le_refl d)]
        exact StrTree.eval4096_drop_chunk d r (idx - 2 ^ d) hsh_r h2

/-- Check that `t.eval4096 d` agrees with `evalLeaves xs` on the prefix `xs` (matching 43 `u4096`
leaves plus the final `u2048 + u1024` leaf). -/
private def StrTree.matchLeaves : Nat → StrTree → List (Nat × Nat) → Option (List (Nat × Nat))
  | _, .empty, [] => some []
  | 0, .leaf v, (9, x) :: rest => bif Nat.beq v x then some rest else none
  | 0, .leaf v, [(8, x1), (7, x2)] =>
    bif Nat.beq (Nat.land v (mask_bits% 16384)) x1 &&
        Nat.beq (Nat.land (Nat.shiftRight v 16384) (mask_bits% 8192)) x2 then
      some []
    else none
  | d + 1, .node l r, xs =>
    match l.matchLeaves d xs with
    | none => none
    | some xs1 => r.matchLeaves d xs1
  | _, _, _ => none

private theorem StrTree.matchLeaves_nil :
    ∀ (d : Nat) (t : StrTree) (rest : List (Nat × Nat)),
      t.matchLeaves d [] = some rest → rest = [] ∧ t.eval4096 d = []
  | d, .empty, rest, h => by
    cases d with
    | zero => simp only [StrTree.matchLeaves, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    | succ d => simp only [StrTree.matchLeaves, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | 0, .leaf _, _, h => by cases h
  | _ + 1, .leaf _, _, h => by cases h
  | 0, .node _ _, _, h => by cases h
  | d + 1, .node l r, rest, h => by
    simp only [StrTree.matchLeaves] at h
    cases hl : l.matchLeaves d [] with
    | none => rw [hl] at h; cases h
    | some xs1 =>
      rw [hl] at h
      obtain ⟨rfl, hel⟩ := StrTree.matchLeaves_nil d l xs1 hl
      obtain ⟨rfl, her⟩ := StrTree.matchLeaves_nil d r rest h
      exact ⟨rfl, by simp [StrTree.eval4096, hel, her]⟩

set_option exponentiation.threshold 32768 in
private theorem StrTree.matchLeaves_leaf0 (v : Nat) :
    ∀ (xs rest : List (Nat × Nat)),
      (StrTree.leaf v).matchLeaves 0 xs = some rest →
      (rest = [] ∧ ∃ pad, natBytesLE 4096 v = evalLeaves xs ++ pad) ∨
      natBytesLE 4096 v ++ evalLeaves rest = evalLeaves xs
  | [], _, h => by cases h
  | (9, x1) :: rest', rest, h => by
    simp only [StrTree.matchLeaves] at h
    cases hb : Nat.beq v x1 with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h; cases h
      have heq := Nat.eq_of_beq_eq_true hb; subst heq
      exact Or.inr rfl
  | [(8, x1), (7, x2)], rest, h => by
    simp only [StrTree.matchLeaves] at h
    cases hb : (Nat.beq (Nat.land v (mask_bits% 16384)) x1 &&
        Nat.beq (Nat.land (Nat.shiftRight v 16384) (mask_bits% 8192)) x2) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h; cases h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      rcases hb with ⟨h1, h2⟩
      refine Or.inl ⟨rfl, natBytesLE 1024 (v / 256 ^ 3072), ?_⟩
      simp only [evalLeaves, bytesPow, List.append_nil]
      rw [show (4096 : Nat) = 2048 + (1024 + 1024) by decide,
          natBytesLE_add 2048 (1024 + 1024) v, natBytesLE_add 1024 1024 (v / 256 ^ 2048)]
      rw [pow256_eq_pow2 2048, pow256_eq_pow2 1024]
      have hm1 : v % 2 ^ (8 * 2048) = Nat.land v (mask_bits% 16384) := by
        change v % 2 ^ 16384 = Nat.land v (maskPow 8)
        exact (nat_land_eq_mod_of_succ (k := 16384) maskPow8_succ).symm
      have hm2 : (v / 2 ^ (8 * 2048)) % 2 ^ (8 * 1024) =
          Nat.land (Nat.shiftRight v 16384) (mask_bits% 8192) := by
        change (v / 2 ^ 16384) % 2 ^ 8192 = Nat.land (Nat.shiftRight v 16384) (maskPow 7)
        rw [nat_land_eq_mod_of_succ (k := 8192) maskPow7_succ, nat_shr_eq_shiftRight,
            Nat.shiftRight_eq_div_pow]
      have hdiv3 : v / 2 ^ (8 * 2048) / 2 ^ (8 * 1024) = v / 256 ^ 3072 := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, pow256_eq_pow2]
      rw [hm1, hm2, hdiv3, h1, h2, List.append_assoc]
  | (8, _) :: [], _, h => by cases h
  | (8, _) :: (0, _) :: _, _, h | (8, _) :: (1, _) :: _, _, h | (8, _) :: (2, _) :: _, _, h
  | (8, _) :: (3, _) :: _, _, h | (8, _) :: (4, _) :: _, _, h | (8, _) :: (5, _) :: _, _, h
  | (8, _) :: (6, _) :: _, _, h | (8, _) :: (_ + 8, _) :: _, _, h => by cases h
  | (8, _) :: (7, _) :: _ :: _, _, h => by cases h
  | (0, _) :: _, _, h | (1, _) :: _, _, h | (2, _) :: _, _, h | (3, _) :: _, _, h
  | (4, _) :: _, _, h | (5, _) :: _, _, h | (6, _) :: _, _, h | (7, _) :: _, _, h
  | (_ + 10, _) :: _, _, h => by cases h

private theorem StrTree.matchLeaves_spec :
    ∀ (d : Nat) (t : StrTree) (xs rest : List (Nat × Nat)),
      t.matchLeaves d xs = some rest →
      (rest = [] ∧ ∃ pad, t.eval4096 d = evalLeaves xs ++ pad) ∨
      t.eval4096 d ++ evalLeaves rest = evalLeaves xs
  | d, .empty, [], rest, h => by
    obtain ⟨rfl, he⟩ := StrTree.matchLeaves_nil d .empty rest h
    exact Or.inr (by simp [he, evalLeaves])
  | d, .empty, _ :: _, _, h => by cases d <;> cases h
  | 0, .leaf v, xs, rest, h => StrTree.matchLeaves_leaf0 v xs rest h
  | _ + 1, .leaf _, _, _, h => by cases h
  | 0, .node _ _, _, _, h => by cases h
  | d + 1, .node l r, xs, rest, h => by
    simp only [StrTree.matchLeaves] at h
    cases hl : l.matchLeaves d xs with
    | none => rw [hl] at h; cases h
    | some xs1 =>
      rw [hl] at h
      rcases StrTree.matchLeaves_spec d l xs xs1 hl with ⟨rfl, pad1, he1⟩ | he1
      · obtain ⟨rfl, her⟩ := StrTree.matchLeaves_nil d r rest h
        exact Or.inl ⟨rfl, pad1, by simp [StrTree.eval4096, he1, her]⟩
      · rcases StrTree.matchLeaves_spec d r xs1 rest h with ⟨rfl, pad2, he2⟩ | he2
        · exact Or.inl ⟨rfl, pad2, by simp [StrTree.eval4096, he2, ← List.append_assoc, he1]⟩
        · exact Or.inr (by simp [StrTree.eval4096, List.append_assoc, he2, he1])

private theorem StrTree.getByte_eq (t : StrTree) (hsh : t.shapeOk 6 = true)
    (abs : Nat) (habs : (abs / 4096 + 1) * 4096 ≤ (t.eval4096 6).length) :
    ((t.eval4096 6)[abs]?.getD 0#8).toFin.val =
      Nat.land (Nat.shiftRight (t.getChunk6 (Nat.shiftRight abs 12))
        (Nat.shiftLeft (Nat.land abs 4095) 3)) 255 := by
  have hidx : Nat.shiftRight abs 12 = abs / 4096 := by
    rw [nat_shr_eq_shiftRight, Nat.shiftRight_eq_div_pow]
  have hrem : Nat.land abs 4095 = abs % 4096 := nat_land_eq_mod_of_succ (k := 12) rfl
  have hshl : Nat.shiftLeft (abs % 4096) 3 = (abs % 4096) * 8 := by
    rw [nat_shl_eq_shiftLeft, Nat.shiftLeft_eq]
  have hlt : abs % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hdrop := StrTree.eval4096_drop_chunk 6 t (abs / 4096) hsh habs
  have hget : (t.eval4096 6)[abs]? = (((t.eval4096 6).drop (abs / 4096 * 4096)).take 4096)[abs % 4096]? := by
    rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
    congr 1; omega
  rw [hget, hdrop, natBytesLE_getElem?, ite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
  simp only [Option.getD_some, BitVec.toFin_ofNat, Fin.val_ofNat, StrTree.getChunk6,
    FastElfCore.withNat_eq, hidx, hrem, hshl]
  rw [nat_div_256pow_eq_shr, nat_land_eq_mod_of_succ (k := 8) rfl, show (2 : Nat) ^ 8 = 256 by decide,
      Nat.mod_mod]

private def isMlKemCand4096 (t : StrTree) (off : Nat) : Bool :=
  FastElfCore.withNat (off + 1501) fun p =>
  FastElfCore.withNat (Nat.land p 4095) fun rem =>
  FastElfCore.withNat (t.getChunk6 (Nat.shiftRight p 12)) fun c =>
  bif Nat.blt rem 4092 then
    FastElfCore.withNat (Nat.land (Nat.shiftRight c (Nat.shiftLeft rem 3)) 0xffffffffff) fun w5 =>
      Nat.beq (Nat.land w5 255) 81 || Nat.beq (Nat.shiftRight w5 32) 81
  else
    Nat.beq (Nat.land (Nat.shiftRight c (Nat.shiftLeft rem 3)) 255) 81 ||
    Nat.beq (Nat.land (Nat.shiftRight (t.getChunk6 (Nat.shiftRight (p + 4) 12))
      (Nat.shiftLeft (Nat.land (p + 4) 4095) 3)) 255) 81

private theorem isMlKemCand4096_eq (t : StrTree) (off : Nat) :
    isMlKemCand4096 t off =
      (Nat.beq (Nat.land (Nat.shiftRight (t.getChunk6 (Nat.shiftRight (off + 1501) 12))
          (Nat.shiftLeft (Nat.land (off + 1501) 4095) 3)) 255) 81 ||
       Nat.beq (Nat.land (Nat.shiftRight (t.getChunk6 (Nat.shiftRight (off + 1505) 12))
          (Nat.shiftLeft (Nat.land (off + 1505) 4095) 3)) 255) 81) := by
  unfold isMlKemCand4096
  simp only [FastElfCore.withNat_eq, show off + 1501 + 4 = off + 1505 by omega]
  by_cases hrem : Nat.blt (Nat.land (off + 1501) 4095) 4092 = true
  · simp only [hrem, Bool.cond_true]
    have hremLt : (off + 1501) % 4096 < 4092 := by
      have h1 := Nat.blt_eq.mp hrem
      rwa [nat_land_eq_mod_of_succ (k := 12) rfl] at h1
    have hdivEq : Nat.shiftRight (off + 1505) 12 = Nat.shiftRight (off + 1501) 12 := by
      rw [nat_shr_eq_shiftRight, nat_shr_eq_shiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      show (off + 1505) / 4096 = (off + 1501) / 4096
      omega
    have hremEq : Nat.land (off + 1505) 4095 = Nat.land (off + 1501) 4095 + 4 := by
      rw [nat_land_eq_mod_of_succ (k := 12) rfl, nat_land_eq_mod_of_succ (k := 12) rfl]
      show (off + 1505) % 4096 = (off + 1501) % 4096 + 4
      omega
    rw [hdivEq, hremEq]
    let c := t.getChunk6 (Nat.shiftRight (off + 1501) 12)
    let sh := Nat.shiftLeft (Nat.land (off + 1501) 4095) 3
    have hsh4 : Nat.shiftLeft (Nat.land (off + 1501) 4095 + 4) 3 = sh + 32 := by
      simp only [sh, nat_shl_eq_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [hsh4]
    have hl1 : Nat.land (Nat.land (Nat.shiftRight c sh) 0xffffffffff) 255 =
        Nat.land (Nat.shiftRight c sh) 255 := by
      rw [nat_land_eq_mod_of_succ (k := 40) rfl, nat_land_eq_mod_of_succ (k := 8) rfl,
          nat_land_eq_mod_of_succ (k := 8) rfl]
      rw [show (2 : Nat) ^ 40 = 2 ^ 8 * 2 ^ 32 by decide, Nat.mod_mul_right_mod]
    have hl2 : Nat.shiftRight (Nat.land (Nat.shiftRight c sh) 0xffffffffff) 32 =
        Nat.land (Nat.shiftRight c (sh + 32)) 255 := by
      rw [nat_land_eq_mod_of_succ (k := 40) rfl, nat_land_eq_mod_of_succ (k := 8) rfl,
          nat_shr_eq_shiftRight, nat_shr_eq_shiftRight, nat_shr_eq_shiftRight,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul,
          show (2 : Nat) ^ 40 = 2 ^ 8 * 2 ^ 32 by decide, Nat.mod_mul_left_div_self]
    dsimp only [c, sh] at hl1 hl2
    rw [hl1, hl2]
  · simp only [Bool.eq_false_iff.mpr hrem, Bool.cond_false]

/-- Extract 128 bytes at `abs` from `t` (only called on the ~17 candidate offsets). -/
private def StrTree.slice128 (t : StrTree) (abs : Nat) : List (BitVec 8) :=
  let idx := Nat.shiftRight abs 12
  let rem := Nat.land abs 4095
  if Nat.ble (rem + 128) 4096 then
    AsmCore.Process.FileBytes.unpack128
      (Nat.shiftRight (t.getChunk6 idx) (Nat.shiftLeft rem 3)) []
  else
    let loLen := 4096 - rem
    let v0 := Nat.shiftRight (t.getChunk6 idx) (Nat.shiftLeft rem 3)
    let v1 := t.getChunk6 (idx + 1)
    (AsmCore.Process.FileBytes.unpack128 v0 []).take loLen ++
    (AsmCore.Process.FileBytes.unpack128 v1 []).take (128 - loLen)

private theorem StrTree.slice128_eq (t : StrTree) (hsh : t.shapeOk 6 = true)
    (abs : Nat) (habs : ((abs + 127) / 4096 + 1) * 4096 ≤ (t.eval4096 6).length) :
    t.slice128 abs = ((t.eval4096 6).drop abs).take 128 := by
  unfold StrTree.slice128
  have hidx : Nat.shiftRight abs 12 = abs / 4096 := by rw [nat_shr_eq_shiftRight, Nat.shiftRight_eq_div_pow]
  have hrem : Nat.land abs 4095 = abs % 4096 := nat_land_eq_mod_of_succ (k := 12) rfl
  have hshl : Nat.shiftLeft (abs % 4096) 3 = (abs % 4096) * 8 := by rw [nat_shl_eq_shiftLeft, Nat.shiftLeft_eq]
  simp only [hidx, hrem, hshl, StrTree.getChunk6, FastElfCore.withNat_eq,
    unpack128_eq_natBytesLE, List.append_nil]
  have hbase : abs = abs / 4096 * 4096 + abs % 4096 := by omega
  have hle0 : (abs / 4096 + 1) * 4096 ≤ (t.eval4096 6).length :=
    Nat.le_trans (Nat.mul_le_mul_right 4096 (Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_add_right abs 127)))) habs
  have hc0 := StrTree.eval4096_drop_chunk 6 t (abs / 4096) hsh hle0
  split
  · next hle =>
    have hle' : abs % 4096 + 128 ≤ 4096 := Nat.ble_eq.mp hle
    have hdrop1 : ((t.eval4096 6).drop abs).take 128 =
        ((((t.eval4096 6).drop (abs / 4096 * 4096)).take 4096).drop (abs % 4096)).take 128 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop, ← hbase]
    rw [hdrop1, hc0, natBytesLE_drop 4096 (abs % 4096) _ (by omega),
        natBytesLE_take (4096 - abs % 4096) 128 _ (by omega), nat_div_256pow_eq_shr]
  · next hgt =>
    have hgt' : 4096 < abs % 4096 + 128 := by
      have : ¬(abs % 4096 + 128 ≤ 4096) := fun h => hgt (Nat.ble_eq.mpr h)
      omega
    have hlo : 4096 - abs % 4096 ≤ 128 := by omega
    have hdiv1 : abs / 4096 + 1 ≤ (abs + 127) / 4096 := by
      have hdm := Nat.div_add_mod abs 4096
      have h1 : (abs / 4096 + 1) * 4096 ≤ abs + 127 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (abs / 4096) 4096]; omega
      exact (Nat.le_div_iff_mul_le (by decide)).mpr h1
    have hle1 : (abs / 4096 + 1 + 1) * 4096 ≤ (t.eval4096 6).length :=
      Nat.le_trans (Nat.mul_le_mul_right 4096 (Nat.succ_le_succ hdiv1)) habs
    have hc1 := StrTree.eval4096_drop_chunk 6 t (abs / 4096 + 1) hsh hle1
    have hsplit : ((t.eval4096 6).drop abs).take 128 =
        ((t.eval4096 6).drop abs).take (4096 - abs % 4096) ++
        ((t.eval4096 6).drop (abs + (4096 - abs % 4096))).take (128 - (4096 - abs % 4096)) := by
      have h128 : (128 : Nat) = (4096 - abs % 4096) + (128 - (4096 - abs % 4096)) := by omega
      have h0 : ((t.eval4096 6).drop abs).take 128 =
          ((t.eval4096 6).drop abs).take ((4096 - abs % 4096) + (128 - (4096 - abs % 4096))) := by
        rw [← h128]
      rw [h0, List.take_add, List.drop_drop]
    rw [hsplit]
    congr 1
    · have hp1 : ((t.eval4096 6).drop abs).take (4096 - abs % 4096) =
          (((t.eval4096 6).drop (abs / 4096 * 4096)).take 4096).drop (abs % 4096) := by
        rw [List.drop_take, List.drop_drop, ← hbase]
      rw [hp1, hc0, natBytesLE_drop 4096 (abs % 4096) _ (by omega),
          natBytesLE_take 128 (4096 - abs % 4096) _ hlo, nat_div_256pow_eq_shr]
    · have habs1 : abs + (4096 - abs % 4096) = (abs / 4096 + 1) * 4096 := by omega
      rw [habs1]
      have hp2 : ((t.eval4096 6).drop ((abs / 4096 + 1) * 4096)).take (128 - (4096 - abs % 4096)) =
          (((t.eval4096 6).drop ((abs / 4096 + 1) * 4096)).take 4096).take (128 - (4096 - abs % 4096)) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [hp2, hc1, natBytesLE_take 4096 (128 - (4096 - abs % 4096)) _ (by omega),
          natBytesLE_take 128 (128 - (4096 - abs % 4096)) _ (by omega)]

/-! ## 3. `SymTrie` ↔ Filtered Sorted List, Zero-`List` 8-Way Symtab Scan, & Candidate Verification -/

private def symTriePrefInv : SymTrie → Nat → Nat → Prop
  | .empty, _, _ => True
  | .leaf k _, bit, pref => k / 2 ^ bit = pref
  | .branch _ _, 0, _ => False
  | .branch l r, bit + 1, pref => symTriePrefInv l bit (2 * pref) ∧ symTriePrefInv r bit (2 * pref + 1)

private theorem symTrieInsert_empty (bit off : Nat) (v : BitVec 64) :
    SymTrie.insertAt bit off v .empty = some (.leaf off [v]) := by
  cases bit <;> rfl

private theorem div_pow_bit_split {x bit pref : Nat} (h : x / 2 ^ (bit + 1) = pref) :
    (Nat.beq ((x >>> bit) &&& 1) 0 = true → x / 2 ^ bit = 2 * pref) ∧
    (Nat.beq ((x >>> bit) &&& 1) 0 = false → x / 2 ^ bit = 2 * pref + 1) := by
  have hbit : ((x >>> bit) &&& 1) = (x / 2 ^ bit) % 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hdiv : (x / 2 ^ bit) / 2 = pref := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact h
  constructor
  · intro hb
    have h0 : (x / 2 ^ bit) % 2 = 0 := by rw [← hbit]; exact Nat.eq_of_beq_eq_true hb
    omega
  · intro hb
    have hne : (x / 2 ^ bit) % 2 ≠ 0 := by
      intro hz; rw [← hbit] at hz; simp [hz] at hb
    omega

private def symTrieInsertTotal : Nat → Nat → BitVec 64 → SymTrie → SymTrie
  | 0, off, v, .empty => .leaf off [v]
  | 0, _, v, .leaf k vs => .leaf k (v :: vs)
  | 0, _, _, .branch l r => .branch l r
  | _ + 1, off, v, .empty => .leaf off [v]
  | bit + 1, off, v, .branch l r =>
    bif Nat.beq ((off >>> bit) &&& 1) 0 then
      .branch (symTrieInsertTotal bit off v l) r
    else
      .branch l (symTrieInsertTotal bit off v r)
  | bit + 1, off, v, .leaf k vs =>
    bif Nat.beq off k then
      .leaf k (v :: vs)
    else
      match Nat.beq ((k >>> bit) &&& 1) 0, Nat.beq ((off >>> bit) &&& 1) 0 with
      | true,  true  => .branch (symTrieInsertTotal bit off v (.leaf k vs)) .empty
      | true,  false => .branch (.leaf k vs) (.leaf off [v])
      | false, true  => .branch (.leaf off [v]) (.leaf k vs)
      | false, false => .branch .empty (symTrieInsertTotal bit off v (.leaf k vs))

private theorem symTrieInsertTotal_spec :
    ∀ (bit pref off : Nat) (v : BitVec 64) (tr : SymTrie),
      off / 2 ^ bit = pref → symTriePrefInv tr bit pref →
      SymTrie.insertAt bit off v tr = some (symTrieInsertTotal bit off v tr) ∧
        symTriePrefInv (symTrieInsertTotal bit off v tr) bit pref
  | 0, pref, off, v, .empty, hoff, _ => ⟨rfl, hoff⟩
  | 0, pref, off, v, .leaf k vs, hoff, hk => by
    have heq : off = k := by
      change k / 2 ^ 0 = pref at hk
      rw [Nat.pow_zero, Nat.div_one] at hoff hk
      exact hoff.trans hk.symm
    subst heq; exact ⟨by simp [SymTrie.insertAt, symTrieInsertTotal], hk⟩
  | 0, _, _, _, .branch _ _, _, hinv => hinv.elim
  | _ + 1, pref, off, v, .empty, hoff, _ => ⟨rfl, hoff⟩
  | bit + 1, pref, off, v, .branch l r, hoff, ⟨hl, hr⟩ => by
    have hs := div_pow_bit_split hoff
    unfold SymTrie.insertAt symTrieInsertTotal
    cases hb : Nat.beq ((off >>> bit) &&& 1) 0 with
    | true =>
      simp only [Bool.cond_true]
      obtain ⟨heq, hinv'⟩ := symTrieInsertTotal_spec bit (2 * pref) off v l (hs.1 hb) hl
      rw [heq]; exact ⟨rfl, hinv', hr⟩
    | false =>
      simp only [Bool.cond_false]
      obtain ⟨heq, hinv'⟩ := symTrieInsertTotal_spec bit (2 * pref + 1) off v r (hs.2 hb) hr
      rw [heq]; exact ⟨rfl, hl, hinv'⟩
  | bit + 1, pref, off, v, .leaf k vs, hoff, hk => by
    have hso := div_pow_bit_split hoff
    have hsk := div_pow_bit_split hk
    unfold SymTrie.insertAt symTrieInsertTotal
    cases hok : Nat.beq off k with
    | true => simp only [Bool.cond_true, true_and]; exact hk
    | false =>
      simp only [Bool.cond_false]
      cases hkb : Nat.beq ((k >>> bit) &&& 1) 0 <;> cases hob : Nat.beq ((off >>> bit) &&& 1) 0
      · simp only [Bool.cond_false]
        obtain ⟨heq, hinv'⟩ := symTrieInsertTotal_spec bit (2 * pref + 1) off v (.leaf k vs) (hso.2 hob) (hsk.2 hkb)
        rw [heq]; exact ⟨rfl, trivial, hinv'⟩
      · simp only [Bool.cond_false, Bool.cond_true, symTrieInsert_empty, Option.map, true_and]
        exact ⟨hso.1 hob, hsk.2 hkb⟩
      · simp only [Bool.cond_true, Bool.cond_false, symTrieInsert_empty, Option.map, true_and]
        exact ⟨hsk.1 hkb, hso.2 hob⟩
      · simp only [Bool.cond_true]
        obtain ⟨heq, hinv'⟩ := symTrieInsertTotal_spec bit (2 * pref) off v (.leaf k vs) (hso.1 hob) (hsk.1 hkb)
        rw [heq]; exact ⟨rfl, hinv', trivial⟩

private def insertSorted (off : Nat) (v : BitVec 64) :
    List (Nat × List (BitVec 64)) → List (Nat × List (BitVec 64))
  | [] => [(off, [v])]
  | (k, vs) :: rest =>
    bif Nat.beq off k then (k, v :: vs) :: rest
    else bif Nat.blt off k then (off, [v]) :: (k, vs) :: rest
    else (k, vs) :: insertSorted off v rest

private theorem toListAux_append :
    ∀ (tr : SymTrie) (acc : List (Nat × List (BitVec 64))),
      tr.toListAux acc = tr.toListAux [] ++ acc
  | .empty, _ => rfl
  | .leaf _ _, _ => rfl
  | .branch l r, acc => by
    simp only [SymTrie.toListAux]
    rw [toListAux_append l, toListAux_append r, toListAux_append l (r.toListAux []), List.append_assoc]

private theorem symTriePrefInv_keys :
    ∀ (tr : SymTrie) (bit pref : Nat),
      symTriePrefInv tr bit pref →
      ∀ kv ∈ tr.toListAux [], kv.1 / 2 ^ bit = pref
  | .empty, _, _, _, _, h => by cases h
  | .leaf k vs, _, _, hk, kv, h => by
    simp only [SymTrie.toListAux, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact hk
  | .branch _ _, 0, _, hinv, _, _ => hinv.elim
  | .branch l r, bit + 1, pref, ⟨hl, hr⟩, kv, h => by
    simp only [SymTrie.toListAux] at h
    rw [toListAux_append, List.mem_append] at h
    rcases h with h1 | h2
    · have := symTriePrefInv_keys l bit (2 * pref) hl kv h1
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, this]; omega
    · have := symTriePrefInv_keys r bit (2 * pref + 1) hr kv h2
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, this]; omega

private theorem insertSorted_append_left (off : Nat) (v : BitVec 64) :
    ∀ (xs ys : List (Nat × List (BitVec 64))),
      (∀ kv ∈ ys, off < kv.1) →
      insertSorted off v (xs ++ ys) = insertSorted off v xs ++ ys
  | [], [], _ => rfl
  | [], (k, vs) :: ys, hlt => by
    have h1 : off < k := hlt (k, vs) (List.Mem.head _)
    have hne : Nat.beq off k = false := by
      cases hb : Nat.beq off k with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) (by omega)
    have hblt : Nat.blt off k = true := Nat.blt_eq.mpr h1
    simp [insertSorted, hne, hblt]
  | (k, vs) :: xs, ys, hlt => by
    simp only [List.cons_append, insertSorted]
    cases Nat.beq off k
    · simp only [Bool.cond_false]
      cases Nat.blt off k
      · simp only [Bool.cond_false, List.cons_append]
        rw [insertSorted_append_left off v xs ys hlt]
      · simp only [Bool.cond_true, List.cons_append]
    · simp only [Bool.cond_true, List.cons_append]

private theorem insertSorted_append_right (off : Nat) (v : BitVec 64) :
    ∀ (xs ys : List (Nat × List (BitVec 64))),
      (∀ kv ∈ xs, kv.1 < off) →
      insertSorted off v (xs ++ ys) = xs ++ insertSorted off v ys
  | [], _, _ => rfl
  | (k, vs) :: xs, ys, hlt => by
    have h1 : k < off := hlt (k, vs) (List.Mem.head _)
    have hne : Nat.beq off k = false := by
      cases hb : Nat.beq off k with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) (by omega)
    have hblt : Nat.blt off k = false := by
      cases hb : Nat.blt off k with
      | false => rfl
      | true => have := Nat.blt_eq.mp hb; omega
    simp only [List.cons_append, insertSorted, hne, hblt, Bool.cond_false]
    rw [insertSorted_append_right off v xs ys (fun kv hkv => hlt kv (List.Mem.tail _ hkv))]

private theorem lt_of_div_lt {a b m : Nat} (hm : 0 < m) (h : a / m < b / m) : a < b := by
  have h1 : a < (a / m + 1) * m := by
    have hdm := Nat.div_add_mod a m
    have hlt := Nat.mod_lt a hm
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / m) m]; omega
  have h2 : (b / m) * m ≤ b := Nat.div_mul_le_self b m
  have h3 : (a / m + 1) * m ≤ (b / m) * m := Nat.mul_le_mul_right m h
  omega

private theorem symTrieInsertTotal_toList :
    ∀ (bit pref off : Nat) (v : BitVec 64) (tr : SymTrie),
      off / 2 ^ bit = pref → symTriePrefInv tr bit pref →
      (symTrieInsertTotal bit off v tr).toListAux [] = insertSorted off v (tr.toListAux [])
  | 0, pref, off, v, .empty, _, _ => rfl
  | 0, pref, off, v, .leaf k vs, hoff, hk => by
    have heq : off = k := by
      change k / 2 ^ 0 = pref at hk
      rw [Nat.pow_zero, Nat.div_one] at hoff hk
      exact hoff.trans hk.symm
    subst heq; simp [symTrieInsertTotal, SymTrie.toListAux, insertSorted]
  | 0, _, _, _, .branch _ _, _, hinv => hinv.elim
  | _ + 1, _, _, _, .empty, _, _ => rfl
  | bit + 1, pref, off, v, .branch l r, hoff, ⟨hl, hr⟩ => by
    have hs := div_pow_bit_split hoff
    simp only [symTrieInsertTotal, SymTrie.toListAux]
    rw [toListAux_append l (r.toListAux [])]
    cases hb : Nat.beq ((off >>> bit) &&& 1) 0 with
    | true =>
      have ho := hs.1 hb
      simp only [Bool.cond_true, SymTrie.toListAux]
      rw [toListAux_append, symTrieInsertTotal_toList bit (2 * pref) off v l ho hl]
      rw [insertSorted_append_left off v (l.toListAux []) (r.toListAux [])]
      intro kv hkv
      have hkr := symTriePrefInv_keys r bit (2 * pref + 1) hr kv hkv
      exact lt_of_div_lt (Nat.two_pow_pos bit) (by rw [ho, hkr]; omega)
    | false =>
      have ho := hs.2 hb
      simp only [Bool.cond_false, SymTrie.toListAux]
      rw [toListAux_append, symTrieInsertTotal_toList bit (2 * pref + 1) off v r ho hr]
      rw [insertSorted_append_right off v (l.toListAux []) (r.toListAux [])]
      intro kv hkv
      have hkl := symTriePrefInv_keys l bit (2 * pref) hl kv hkv
      exact lt_of_div_lt (Nat.two_pow_pos bit) (by rw [ho, hkl]; omega)
  | bit + 1, pref, off, v, .leaf k vs, hoff, hk => by
    have hso := div_pow_bit_split hoff
    have hsk := div_pow_bit_split hk
    simp only [symTrieInsertTotal, SymTrie.toListAux, insertSorted]
    cases hok : Nat.beq off k with
    | true => simp [SymTrie.toListAux]
    | false =>
      simp only [Bool.cond_false]
      cases hkb : Nat.beq ((k >>> bit) &&& 1) 0 <;> cases hob : Nat.beq ((off >>> bit) &&& 1) 0
      · simp only [SymTrie.toListAux]
        have := symTrieInsertTotal_toList bit (2 * pref + 1) off v (.leaf k vs) (hso.2 hob) (hsk.2 hkb)
        simpa [SymTrie.toListAux, insertSorted, hok] using this
      · have ho := hso.1 hob
        have hk' := hsk.2 hkb
        have hlt : off < k := lt_of_div_lt (Nat.two_pow_pos bit) (by rw [ho, hk']; omega)
        have hblt : Nat.blt off k = true := Nat.blt_eq.mpr hlt
        simp [SymTrie.toListAux, hblt]
      · have ho := hso.2 hob
        have hk' := hsk.1 hkb
        have hlt : k < off := lt_of_div_lt (Nat.two_pow_pos bit) (by rw [ho, hk']; omega)
        have hblt : Nat.blt off k = false := by
          cases hb : Nat.blt off k with
          | false => rfl
          | true => have := Nat.blt_eq.mp hb; omega
        simp [SymTrie.toListAux, hblt]
      · simp only [SymTrie.toListAux]
        rw [toListAux_append, List.append_nil]
        have := symTrieInsertTotal_toList bit (2 * pref) off v (.leaf k vs) (hso.1 hob) (hsk.1 hkb)
        simpa [SymTrie.toListAux, insertSorted, hok] using this

private def isStrictSorted : List (Nat × List (BitVec 64)) → Prop
  | [] => True
  | (k, _) :: rest => (∀ kv ∈ rest, k < kv.1) ∧ isStrictSorted rest

private theorem insertSorted_of_lt_all (off : Nat) (v : BitVec 64) :
    ∀ xs, (∀ kv ∈ xs, off < kv.1) → insertSorted off v xs = (off, [v]) :: xs
  | [], _ => rfl
  | (k, vs) :: rest, hlt => by
    have h1 : off < k := hlt (k, vs) (List.Mem.head _)
    have hne : Nat.beq off k = false := by
      cases hb : Nat.beq off k with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) (by omega)
    have hblt : Nat.blt off k = true := Nat.blt_eq.mpr h1
    simp [insertSorted, hne, hblt]

private theorem insertSorted_filter (p : Nat → Bool) (off : Nat) (v : BitVec 64) :
    ∀ xs, isStrictSorted xs →
      (insertSorted off v xs).filter (fun kv => p kv.1) =
        if p off then insertSorted off v (xs.filter (fun kv => p kv.1))
        else xs.filter (fun kv => p kv.1)
  | [], _ => by cases hp : p off <;> simp [insertSorted, hp]
  | (k, vs) :: rest, ⟨hgt, hss⟩ => by
    simp only [insertSorted]
    cases heq : Nat.beq off k with
    | true =>
      have hok := Nat.eq_of_beq_eq_true heq; subst hok
      cases hp : p off <;> simp [List.filter, hp, insertSorted]
    | false =>
      simp only [Bool.cond_false]
      cases hlt : Nat.blt off k with
      | true =>
        have hok := Nat.blt_eq.mp hlt
        cases hp : p off with
        | false =>
          cases hpk : p k <;> simp [List.filter, hp, hpk]
        | true =>
          cases hpk : p k with
          | true => simp [List.filter, hp, hpk, insertSorted, heq, hlt]
          | false =>
            simp only [Bool.cond_true, List.filter, hp, hpk, ↓reduceIte]
            rw [insertSorted_of_lt_all off v (rest.filter (fun kv => p kv.1))]
            intro kv hkv
            exact Nat.lt_trans hok (hgt kv (List.mem_filter.mp hkv).1)
      | false =>
        simp only [Bool.cond_false]
        cases hpk : p k with
        | true =>
          simp only [List.filter, hpk, insertSorted_filter p off v rest hss]
          cases hp : p off <;> simp [insertSorted, heq, hlt]
        | false =>
          simp only [List.filter, hpk, insertSorted_filter p off v rest hss]

private theorem symTrie_toList_sorted :
    ∀ (tr : SymTrie) (bit pref : Nat),
      symTriePrefInv tr bit pref → isStrictSorted (tr.toListAux [])
  | .empty, _, _, _ => trivial
  | .leaf _ _, _, _, _ => ⟨(fun _ h => by cases h), trivial⟩
  | .branch _ _, 0, _, hinv => hinv.elim
  | .branch l r, bit + 1, pref, ⟨hl, hr⟩ => by
    simp only [SymTrie.toListAux]
    rw [toListAux_append]
    have hsl := symTrie_toList_sorted l bit (2 * pref) hl
    have hsr := symTrie_toList_sorted r bit (2 * pref + 1) hr
    have hlt_lr : ∀ a ∈ l.toListAux [], ∀ b ∈ r.toListAux [], a.1 < b.1 := by
      intro a ha b hb
      have h1 := symTriePrefInv_keys l bit (2 * pref) hl a ha
      have h2 := symTriePrefInv_keys r bit (2 * pref + 1) hr b hb
      exact lt_of_div_lt (Nat.two_pow_pos bit) (by rw [h1, h2]; omega)
    generalize l.toListAux [] = xs at hsl hlt_lr
    generalize r.toListAux [] = ys at hsr hlt_lr
    induction xs with
    | nil => exact hsr
    | cons x xs ih =>
      rcases hsl with ⟨hxgt, hxss⟩
      refine ⟨fun kv hkv => ?_, ih hxss (fun a ha => hlt_lr a (List.Mem.tail _ ha))⟩
      change kv ∈ xs ++ ys at hkv
      rw [List.mem_append] at hkv
      rcases hkv with h1 | h2
      · exact hxgt kv h1
      · exact hlt_lr x (List.Mem.head _) kv h2

private theorem collectFuncSyms_add (strSize depth : Nat) :
    ∀ (n1 n2 : Nat) (cur : List (BitVec 8)) (tr : SymTrie),
      (match collectFuncSyms strSize depth n1 cur tr with
       | none => none
       | some (tr1, cur1) => collectFuncSyms strSize depth n2 cur1 tr1) =
      collectFuncSyms strSize depth (n1 + n2) cur tr
  | 0, n2, cur, tr => by simp [collectFuncSyms]
  | n1 + 1, n2, cur, tr => by
    rw [Nat.succ_add]
    have hstep : ∀ m, collectFuncSyms strSize depth (m + 1) cur tr =
        match FastElfCore.drop4Raw cur with
        | [] => none
        | b4 :: s5 =>
          bif Nat.beq (b4.toFin.val &&& 0xf) 2 then
            match s5 with
            | [] => none
            | _ :: s6 =>
              bif FastElfCore.headU16NonZeroB s6 then
                bif Nat.beq (FastElfCore.headU32B cur) 0 then
                  collectFuncSyms strSize depth m (FastElfCore.drop24Raw cur) tr
                else bif Nat.blt (FastElfCore.headU32B cur) strSize then
                  match tr.insertAt depth (FastElfCore.headU32B cur) (headU64B (FastElfCore.drop8Raw cur)) with
                  | none => none
                  | some tr' => collectFuncSyms strSize depth m (FastElfCore.drop24Raw cur) tr'
                else none
              else collectFuncSyms strSize depth m (FastElfCore.drop24Raw cur) tr
          else collectFuncSyms strSize depth m (FastElfCore.drop24Raw cur) tr := by
      intro m; conv => lhs; unfold collectFuncSyms
      simp only [FastElfCore.withList_eq, FastElfCore.withNat_eq]
      cases hd4 : FastElfCore.drop4Raw cur with
      | nil => rfl
      | cons b4 s5 =>
        dsimp only
        cases h1 : Nat.beq (b4.toFin.val &&& 0xf) 2 with
        | false => rfl
        | true =>
          simp only [Bool.cond_true]
          cases s5 with
          | nil => rfl
          | cons _ s6 =>
            dsimp only
            cases h2 : FastElfCore.headU16NonZeroB s6 with
            | false => rfl
            | true => simp only [Bool.cond_true]; rfl
    rw [hstep n1, hstep (n1 + n2)]
    cases hd4 : FastElfCore.drop4Raw cur with
    | nil => rfl
    | cons b4 s5 =>
      dsimp only
      cases h1 : Nat.beq (b4.toFin.val &&& 0xf) 2 with
      | false =>
        simp only [Bool.cond_false]
        exact collectFuncSyms_add strSize depth n1 n2 _ tr
      | true =>
        simp only [Bool.cond_true]
        cases s5 with
        | nil => rfl
        | cons _ s6 =>
          dsimp only
          cases h2 : FastElfCore.headU16NonZeroB s6 with
          | false =>
            simp only [Bool.cond_false]
            exact collectFuncSyms_add strSize depth n1 n2 _ tr
          | true =>
            simp only [Bool.cond_true]
            cases h3 : Nat.beq (FastElfCore.headU32B cur) 0 with
            | true =>
              simp only [Bool.cond_true]
              exact collectFuncSyms_add strSize depth n1 n2 _ tr
            | false =>
              simp only [Bool.cond_false]
              cases h4 : Nat.blt (FastElfCore.headU32B cur) strSize with
              | false => simp only [Bool.cond_false]
              | true =>
                simp only [Bool.cond_true]
                cases hi : tr.insertAt depth (FastElfCore.headU32B cur) (headU64B (FastElfCore.drop8Raw cur)) with
                | none => rfl
                | some tr' =>
                  dsimp only
                  exact collectFuncSyms_add strSize depth n1 n2 _ tr'

private theorem drop4Raw_eq_drop (xs : List (BitVec 8)) :
    FastElfCore.drop4Raw xs = xs.drop 4 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

private theorem drop8Raw_eq_drop (xs : List (BitVec 8)) :
    FastElfCore.drop8Raw xs = xs.drop 8 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem drop8StepRaw_eq_drop (xs : List (BitVec 8)) :
    FastElfCore.drop8StepRaw xs = xs.drop 8 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem drop16Raw_eq_drop (xs : List (BitVec 8)) :
    FastElfCore.drop16Raw xs = xs.drop 16 := by
  unfold FastElfCore.drop16Raw FastElfCore.pairStep
  cases h : FastElfCore.drop8StepRaw xs with
  | nil =>
    rw [drop8StepRaw_eq_drop] at h
    have h16 : (xs.drop 8).drop 8 = [] := by simp [h]
    rw [List.drop_drop] at h16
    exact h16.symm
  | cons a t =>
    dsimp only
    rw [drop8StepRaw_eq_drop, ← h, drop8StepRaw_eq_drop, List.drop_drop]

private theorem drop24Raw_eq_drop (xs : List (BitVec 8)) :
    FastElfCore.drop24Raw xs = xs.drop 24 := by
  unfold FastElfCore.drop24Raw
  rw [drop16Raw_eq_drop]
  cases h : xs.drop 16 with
  | nil =>
    have h24 : (xs.drop 16).drop 8 = [] := by simp [h]
    rw [List.drop_drop] at h24
    exact h24.symm
  | cons a t =>
    dsimp only
    rw [drop8StepRaw_eq_drop, ← h, List.drop_drop]

private theorem collectFuncSyms_cur_drop (strSize depth : Nat) :
    ∀ (n : Nat) (cur : List (BitVec 8)) (tr tr' : SymTrie) (rem : List (BitVec 8)),
      collectFuncSyms strSize depth n cur tr = some (tr', rem) →
      rem = cur.drop (24 * n)
  | 0, cur, _, _, rem, h => by cases h; simp
  | n + 1, cur, tr, tr', rem, h => by
    unfold collectFuncSyms at h
    simp only [FastElfCore.withList_eq, FastElfCore.withNat_eq, drop24Raw_eq_drop] at h
    have h24 : (cur.drop 24).drop (24 * n) = cur.drop (24 * (n + 1)) := by
      rw [List.drop_drop]; congr 1; omega
    cases hd4 : FastElfCore.drop4Raw cur with
    | nil => rw [hd4] at h; cases h
    | cons b4 s5 =>
      rw [hd4] at h
      cases h1 : Nat.beq (b4.toFin.val &&& 0xf) 2 with
      | false =>
        simp only [h1, Bool.cond_false] at h
        exact (collectFuncSyms_cur_drop strSize depth n _ tr tr' rem h).trans h24
      | true =>
        simp only [h1, Bool.cond_true] at h
        cases s5 with
        | nil => cases h
        | cons _ s6 =>
          cases h2 : FastElfCore.headU16NonZeroB s6 with
          | false =>
            simp only [h2, Bool.cond_false] at h
            exact (collectFuncSyms_cur_drop strSize depth n _ tr tr' rem h).trans h24
          | true =>
            simp only [h2, Bool.cond_true] at h
            cases h3 : Nat.beq (FastElfCore.headU32B cur) 0 with
            | true =>
              simp only [h3, Bool.cond_true] at h
              exact (collectFuncSyms_cur_drop strSize depth n _ tr tr' rem h).trans h24
            | false =>
              simp only [h3, Bool.cond_false] at h
              cases h4 : Nat.blt (FastElfCore.headU32B cur) strSize with
              | false => simp only [h4, Bool.cond_false] at h; cases h
              | true =>
                simp only [h4, Bool.cond_true] at h
                cases hi : tr.insertAt depth (FastElfCore.headU32B cur) (headU64B (FastElfCore.drop8Raw cur)) with
                | none => rw [hi] at h; cases h
                | some tr1 =>
                  rw [hi] at h
                  exact (collectFuncSyms_cur_drop strSize depth n _ tr1 tr' rem h).trans h24

private def stepSym1 (strSize : Nat) (st : StrTree) (w0 w1 : Nat)
    (acc : List (Nat × List (BitVec 64))) : Option (List (Nat × List (BitVec 64))) :=
  FastElfCore.withNat w0 fun w0 =>
  bif Nat.beq (Nat.land (Nat.shiftRight w0 32) 15) 2 then
    bif Nat.beq (Nat.land (Nat.shiftRight w0 48) 65535) 0 then some acc
    else
      FastElfCore.withNat (Nat.land w0 0xffffffff) fun stName =>
      bif Nat.beq stName 0 then some acc
      else bif Nat.blt stName strSize then
        bif isMlKemCand4096 st stName then
          some (insertSorted stName (BitVec.ofNat 64 (Nat.land w1 0xffffffffffffffff)) acc)
        else some acc
      else none
  else some acc

private def stepSym8 (strSize : Nat) (st : StrTree) (c0 c1 c2 : Nat)
    (acc : List (Nat × List (BitVec 64))) : Option (List (Nat × List (BitVec 64))) :=
  match stepSym1 strSize st c0 (Nat.shiftRight c0 64) acc with
  | none => none
  | some acc =>
  match stepSym1 strSize st (Nat.shiftRight c0 192) (Nat.shiftRight c0 256) acc with
  | none => none
  | some acc =>
  match stepSym1 strSize st (Nat.shiftRight c0 384) (Nat.shiftRight c0 448) acc with
  | none => none
  | some acc =>
  match stepSym1 strSize st (Nat.shiftRight c1 64) (Nat.shiftRight c1 128) acc with
  | none => none
  | some acc =>
  match stepSym1 strSize st (Nat.shiftRight c1 256) (Nat.shiftRight c1 320) acc with
  | none => none
  | some acc =>
  match stepSym1 strSize st (Nat.shiftRight c1 448) c2 acc with
  | none => none
  | some acc =>
  match stepSym1 strSize st (Nat.shiftRight c2 128) (Nat.shiftRight c2 192) acc with
  | none => none
  | some acc =>
    stepSym1 strSize st (Nat.shiftRight c2 320) (Nat.shiftRight c2 384) acc

private def stepSym8Loop (strSize : Nat) (st : StrTree) :
    Nat → List Nat → List (Nat × List (BitVec 64)) → Option (List (Nat × List (BitVec 64)))
  | 0, _, acc => some acc
  | k + 1, c0 :: c1 :: c2 :: rest, acc =>
    match stepSym8 strSize st c0 c1 c2 acc with
    | none => none
    | some acc' => stepSym8Loop strSize st k rest acc'
  | _ + 1, _, _ => none

private theorem bv8_toFin_val_ofNat (n : Nat) : (BitVec.ofNat 8 n).toFin.val = n % 256 := by
  simp [BitVec.toFin_ofNat]

private theorem nat_or_shift (k a b : Nat) (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hnot : ¬(k ≤ i) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have heven : 2 ∣ 2 ^ (k - i) := by
      have hki : 1 ≤ k - i := by omega
      rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rcases heven with ⟨q, hq⟩
    rw [hq, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
    have hmod2 : (a / 2 ^ i + 2 * (b * q)) % 2 = (a / 2 ^ i) % 2 := by omega
    rw [hmod2]
  · have hge : k ≤ i := by omega
    have ha' : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    simp only [ha', hge, decide_true, Bool.true_and, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem nat_or_shift_8 (a b : Nat) (ha : a < 256) : (a ||| (b <<< 8)) = a + b * 256 :=
  nat_or_shift 8 a b ha
private theorem nat_or_shift_16 (a b : Nat) (ha : a < 65536) : (a ||| (b <<< 16)) = a + b * 65536 :=
  nat_or_shift 16 a b ha
private theorem nat_or_shift_24 (a b : Nat) (ha : a < 16777216) : (a ||| (b <<< 24)) = a + b * 16777216 :=
  nat_or_shift 24 a b ha
private theorem nat_or_shift_32 (a b : Nat) (ha : a < 4294967296) : (a ||| (b <<< 32)) = a + b * 4294967296 :=
  nat_or_shift 32 a b ha

private theorem headU32B_natBytesLE4 (w : Nat) (tail : List (BitVec 8)) :
    FastElfCore.headU32B (natBytesLE 4 w ++ tail) = Nat.land w 0xffffffff := by
  simp only [natBytesLE, List.cons_append, List.nil_append, FastElfCore.headU32B, bv8_toFin_val_ofNat]
  rw [nat_or_shift_8 _ _ (Nat.mod_lt _ (by decide))]
  rw [nat_or_shift_16 _ _ (by have := Nat.mod_lt w (by decide : 0 < 256); have := Nat.mod_lt (w / 256) (by decide : 0 < 256); omega)]
  rw [nat_or_shift_24 _ _ (by
    have := Nat.mod_lt w (by decide : 0 < 256)
    have := Nat.mod_lt (w / 256) (by decide : 0 < 256)
    have := Nat.mod_lt (w / 256 / 256) (by decide : 0 < 256); omega)]
  rw [nat_land_eq_mod_of_succ (k := 32) rfl]
  omega

private theorem headU64B_natBytesLE8 (w : Nat) (tail : List (BitVec 8)) :
    headU64B (natBytesLE 8 w ++ tail) = BitVec.ofNat 64 (Nat.land w 0xffffffffffffffff) := by
  unfold headU64B
  have h8 : natBytesLE 8 w = natBytesLE 4 (w % 256 ^ 4) ++ natBytesLE 4 (w / 256 ^ 4) :=
    natBytesLE_add 4 4 w
  rw [h8, List.append_assoc]
  rw [headU32B_natBytesLE4, drop4Raw_eq_drop, List.drop_append,
      List.drop_eq_nil_of_le (by rw [natBytesLE_length]; exact Nat.le_refl 4), List.nil_append,
      natBytesLE_length, Nat.sub_self, List.drop_zero, headU32B_natBytesLE4]
  apply congrArg (BitVec.ofNat 64)
  rw [nat_land_eq_mod_of_succ (k := 32) rfl, nat_land_eq_mod_of_succ (k := 32) rfl,
      nat_land_eq_mod_of_succ (k := 64) rfl]
  rw [nat_or_shift_32 _ _ (by have := Nat.mod_lt (w % 256 ^ 4) (by decide : 0 < 2 ^ 32); omega)]
  have h1 : (w % 256 ^ 4) % 2 ^ 32 = w % 4294967296 := by
    change (w % 4294967296) % 4294967296 = w % 4294967296
    exact Nat.mod_mod _ _
  have h2 : (w / 256 ^ 4) % 2 ^ 32 = (w / 4294967296) % 4294967296 := rfl
  rw [h1, h2, show (2 : Nat) ^ 64 = 4294967296 * 4294967296 by decide]
  have hmod := Nat.div_add_mod (w % (4294967296 * 4294967296)) 4294967296
  have ha : (w % (4294967296 * 4294967296)) % 4294967296 = w % 4294967296 := Nat.mod_mul_right_mod w _ _
  have hb : (w % (4294967296 * 4294967296)) / 4294967296 = (w / 4294967296) % 4294967296 := Nat.mod_mul_left_div_self w _ _
  omega

/-- Single-step correspondence: `collectFuncSyms` on 24 bytes `(natBytesLE 8 w0 ++ natBytesLE 8 w1 ++ natBytesLE 8 w2 ++ tail)`
matches `stepSym1` on the candidate-filtered sorted list! -/
private theorem collectFuncSyms_step1_nat (strSize depth : Nat) (hsz : strSize ≤ 2 ^ depth)
    (st : StrTree) (w0 w1 w2 : Nat) (tail : List (BitVec 8))
    (tr : SymTrie) (hinv : symTriePrefInv tr depth 0) (hbd : ∀ kv ∈ tr.toListAux [], kv.1 < strSize)
    (acc' : List (Nat × List (BitVec 64)))
    (hstep : stepSym1 strSize st w0 w1 ((tr.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) = some acc') :
    ∃ tr',
      collectFuncSyms strSize depth 1 (natBytesLE 8 w0 ++ natBytesLE 8 w1 ++ natBytesLE 8 w2 ++ tail) tr =
        some (tr', tail) ∧
      symTriePrefInv tr' depth 0 ∧
      (∀ kv ∈ tr'.toListAux [], kv.1 < strSize) ∧
      (tr'.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1) = acc' := by
  let cur := natBytesLE 8 w0 ++ natBytesLE 8 w1 ++ natBytesLE 8 w2 ++ tail
  have hdrop24 : FastElfCore.drop24Raw cur = tail := by
    rw [drop24Raw_eq_drop]
    simp only [cur, List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [natBytesLE_length]; omega), List.nil_append,
        natBytesLE_length, show (24 - 8 : Nat) = 16 by decide,
        List.drop_append, List.drop_eq_nil_of_le (by rw [natBytesLE_length]; omega), List.nil_append,
        natBytesLE_length, show (16 - 8 : Nat) = 8 by decide,
        List.drop_append, List.drop_eq_nil_of_le (by rw [natBytesLE_length]; exact Nat.le_refl 8), List.nil_append,
        natBytesLE_length, Nat.sub_self, List.drop_zero]
  have hw0_split : natBytesLE 8 w0 = natBytesLE 4 (w0 % 256 ^ 4) ++ natBytesLE 4 (w0 / 256 ^ 4) := by
    rw [← natBytesLE_add 4 4 w0]
  have hcur_u32 : FastElfCore.headU32B cur = Nat.land w0 0xffffffff := by
    simp only [cur, hw0_split, List.append_assoc]
    rw [headU32B_natBytesLE4]
    rw [nat_land_eq_mod_of_succ (k := 32) rfl, nat_land_eq_mod_of_succ (k := 32) rfl,
        show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_mod]
  have hcur_drop4 : FastElfCore.drop4Raw cur = natBytesLE 4 (w0 / 256 ^ 4) ++ (natBytesLE 8 w1 ++ natBytesLE 8 w2 ++ tail) := by
    rw [drop4Raw_eq_drop]
    simp only [cur, hw0_split, List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [natBytesLE_length]; exact Nat.le_refl 4), List.nil_append,
        natBytesLE_length, Nat.sub_self, List.drop_zero]
  have hcur_u64 : headU64B (FastElfCore.drop8Raw cur) = BitVec.ofNat 64 (Nat.land w1 0xffffffffffffffff) := by
    rw [drop8Raw_eq_drop]
    simp only [cur, List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [natBytesLE_length]; exact Nat.le_refl 8), List.nil_append,
        natBytesLE_length, Nat.sub_self, List.drop_zero]
    exact headU64B_natBytesLE8 w1 _
  have hb4_val : (((w0 / 256 ^ 4) % 256) &&& 0xf) = Nat.land (Nat.shiftRight w0 32) 15 := by
    rw [nat_shr_eq_shiftRight, Nat.shiftRight_eq_div_pow, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
        ← nat_land_eq_and, nat_land_eq_mod_of_succ (k := 4) rfl, nat_land_eq_mod_of_succ (k := 4) rfl,
        show (256 : Nat) = 2 ^ 4 * 2 ^ 4 by decide, Nat.mod_mul_right_mod]
  have hs6_val : ∀ s : List (BitVec 8),
      FastElfCore.headU16NonZeroB
        (BitVec.ofNat 8 (w0 / 256 ^ 4 / 256 / 256 % 256) ::
         BitVec.ofNat 8 (w0 / 256 ^ 4 / 256 / 256 / 256 % 256) :: s) =
      !(Nat.beq (Nat.land (Nat.shiftRight w0 48) 65535) 0) := by
    intro s
    unfold FastElfCore.headU16NonZeroB
    simp only [bv8_toFin_val_ofNat]
    rw [nat_or_shift_8 _ _ (Nat.mod_lt _ (by decide))]
    congr 1; congr 1
    rw [nat_shr_eq_shiftRight, Nat.shiftRight_eq_div_pow, nat_land_eq_mod_of_succ (k := 16) rfl,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    have h48 : 256 ^ 4 * 256 * 256 = 2 ^ 48 := by decide
    have h56 : 256 ^ 4 * 256 * 256 * 256 = 2 ^ 48 * 256 := by decide
    rw [h48, h56, ← Nat.div_div_eq_div_mul]
    have hm := Nat.div_add_mod ((w0 / 2 ^ 48) % 65536) 256
    have ha : ((w0 / 2 ^ 48) % 65536) % 256 = (w0 / 2 ^ 48) % 256 := by
      rw [show (65536 : Nat) = 256 * 256 by decide, Nat.mod_mul_right_mod]
    have hb : ((w0 / 2 ^ 48) % 65536) / 256 = (w0 / 2 ^ 48 / 256) % 256 := by
      rw [show (65536 : Nat) = 256 * 256 by decide, Nat.mod_mul_left_div_self]
    rw [show (2 : Nat) ^ 16 = 65536 by decide]
    omega
  change ∃ tr', collectFuncSyms strSize depth 1 cur tr = some (tr', tail) ∧ _
  unfold collectFuncSyms
  simp only [FastElfCore.withList_eq, FastElfCore.withNat_eq, hdrop24, hcur_drop4, hcur_u32, hcur_u64,
    collectFuncSyms]
  have hnb4 : natBytesLE 4 (w0 / 256 ^ 4) =
      [BitVec.ofNat 8 (w0 / 256 ^ 4 % 256),
       BitVec.ofNat 8 (w0 / 256 ^ 4 / 256 % 256),
       BitVec.ofNat 8 (w0 / 256 ^ 4 / 256 / 256 % 256),
       BitVec.ofNat 8 (w0 / 256 ^ 4 / 256 / 256 / 256 % 256)] := rfl
  rw [hnb4]
  simp only [List.cons_append, List.nil_append, bv8_toFin_val_ofNat, Nat.mod_mod, hb4_val, hs6_val]
  unfold stepSym1 at hstep
  simp only [FastElfCore.withNat_eq] at hstep
  cases hinfo : Nat.beq (Nat.land (Nat.shiftRight w0 32) 15) 2 with
  | false =>
    simp only [hinfo, Bool.cond_false, Option.some.injEq] at hstep ⊢
    exact ⟨tr, rfl, hinv, hbd, hstep⟩
  | true =>
    simp only [hinfo, Bool.cond_true] at hstep ⊢
    cases hsh : Nat.beq (Nat.land (Nat.shiftRight w0 48) 65535) 0 with
    | true =>
      simp only [hsh, Bool.not_true, Bool.cond_false, Bool.cond_true, Option.some.injEq] at hstep ⊢
      exact ⟨tr, rfl, hinv, hbd, hstep⟩
    | false =>
      simp only [hsh, Bool.not_false, Bool.cond_true, Bool.cond_false] at hstep ⊢
      let stName := Nat.land w0 0xffffffff
      change (bif Nat.beq stName 0 then _ else bif Nat.blt stName strSize then _ else none) = some acc' at hstep
      cases h0 : Nat.beq stName 0 with
      | true =>
        simp only [h0, Bool.cond_true, Option.some.injEq] at hstep ⊢
        exact ⟨tr, rfl, hinv, hbd, hstep⟩
      | false =>
        simp only [h0, Bool.cond_false] at hstep ⊢
        cases hlt : Nat.blt stName strSize with
        | false => simp only [hlt, Bool.cond_false] at hstep; cases hstep
        | true =>
          simp only [hlt, Bool.cond_true] at hstep ⊢
          have hstLt : stName < strSize := Nat.blt_eq.mp hlt
          have hdiv0 : stName / 2 ^ depth = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hstLt hsz)
          obtain ⟨hins, hinv'⟩ :=
            symTrieInsertTotal_spec depth 0 stName (BitVec.ofNat 64 (Nat.land w1 0xffffffffffffffff)) tr hdiv0 hinv
          rw [hins]
          refine ⟨symTrieInsertTotal depth stName (BitVec.ofNat 64 (Nat.land w1 0xffffffffffffffff)) tr, rfl, hinv', ?_, ?_⟩
          · intro kv hkv
            rw [symTrieInsertTotal_toList depth 0 stName _ tr hdiv0 hinv] at hkv
            have hmem : ∀ (xs : List (Nat × List (BitVec 64))) (x : Nat × List (BitVec 64)),
                x ∈ insertSorted stName (BitVec.ofNat 64 (Nat.land w1 0xffffffffffffffff)) xs →
                x.1 = stName ∨ ∃ y ∈ xs, y.1 = x.1 := by
              intro xs
              induction xs with
              | nil =>
                intro x hx
                simp only [insertSorted, List.mem_cons, List.not_mem_nil, or_false] at hx
                subst hx; exact Or.inl rfl
              | cons p ps ih =>
                intro x hx
                simp only [insertSorted] at hx
                cases heq : Nat.beq stName p.1 with
                | true =>
                  simp only [heq, Bool.cond_true, List.mem_cons] at hx
                  rcases hx with rfl | hm
                  · exact Or.inl (Nat.eq_of_beq_eq_true heq).symm
                  · exact Or.inr ⟨x, List.Mem.tail _ hm, rfl⟩
                | false =>
                  simp only [heq, Bool.cond_false] at hx
                  cases hlt' : Nat.blt stName p.1 with
                  | true =>
                    simp only [hlt', Bool.cond_true, List.mem_cons] at hx
                    rcases hx with rfl | rfl | hm
                    · exact Or.inl rfl
                    · exact Or.inr ⟨p, List.Mem.head _, rfl⟩
                    · exact Or.inr ⟨x, List.Mem.tail _ hm, rfl⟩
                  | false =>
                    simp only [hlt', Bool.cond_false, List.mem_cons] at hx
                    rcases hx with rfl | hm
                    · exact Or.inr ⟨p, List.Mem.head _, rfl⟩
                    · rcases ih x hm with h1 | ⟨y, hy, h1⟩
                      · exact Or.inl h1
                      · exact Or.inr ⟨y, List.Mem.tail _ hy, h1⟩
            rcases hmem (tr.toListAux []) kv hkv with h1 | ⟨kv', hkv', h1⟩
            · rw [h1]; exact hstLt
            · rw [← h1]; exact hbd kv' hkv'
          · rw [symTrieInsertTotal_toList depth 0 stName _ tr hdiv0 hinv,
                insertSorted_filter (fun k => isMlKemCand4096 st k) stName _ _ (symTrie_toList_sorted tr depth 0 hinv)]
            cases hc : isMlKemCand4096 st (Nat.land w0 0xffffffff) with
            | true =>
              rw [hc] at hstep
              simp only [Bool.cond_true, Option.some.injEq] at hstep
              simpa only [stName, hc, ↓reduceIte] using hstep
            | false =>
              rw [hc] at hstep
              simp only [Bool.cond_false, Option.some.injEq] at hstep
              simpa only [stName, hc, Bool.false_eq_true, ↓reduceIte] using hstep

private theorem collectFuncSyms_step8_nat (strSize depth : Nat) (hsz : strSize ≤ 2 ^ depth)
    (st : StrTree) (c0 c1 c2 : Nat) (tail : List (BitVec 8))
    (tr : SymTrie) (hinv : symTriePrefInv tr depth 0) (hbd : ∀ kv ∈ tr.toListAux [], kv.1 < strSize)
    (acc' : List (Nat × List (BitVec 64)))
    (hstep : stepSym8 strSize st c0 c1 c2 ((tr.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) = some acc') :
    ∃ tr',
      collectFuncSyms strSize depth 8 (natBytesLE 64 c0 ++ natBytesLE 64 c1 ++ natBytesLE 64 c2 ++ tail) tr =
        some (tr', tail) ∧
      symTriePrefInv tr' depth 0 ∧
      (∀ kv ∈ tr'.toListAux [], kv.1 < strSize) ∧
      (tr'.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1) = acc' := by
  have hsplit64 : ∀ c, natBytesLE 64 c =
      natBytesLE 8 c ++ natBytesLE 8 (Nat.shiftRight c 64) ++
      natBytesLE 8 (Nat.shiftRight c 128) ++ natBytesLE 8 (Nat.shiftRight c 192) ++
      natBytesLE 8 (Nat.shiftRight c 256) ++ natBytesLE 8 (Nat.shiftRight c 320) ++
      natBytesLE 8 (Nat.shiftRight c 384) ++ natBytesLE 8 (Nat.shiftRight c 448) := by
    intro c
    have h8 : ∀ a b v, natBytesLE (a + b) v = natBytesLE a v ++ natBytesLE b (Nat.shiftRight v (a * 8)) := by
      intro a b v; rw [natBytesLE_add, natBytesLE_mod, nat_div_256pow_eq_shr]
    rw [show (64 : Nat) = 8 + 56 by decide, h8 8 56 c,
        show (56 : Nat) = 8 + 48 by decide, h8 8 48 _,
        show (48 : Nat) = 8 + 40 by decide, h8 8 40 _,
        show (40 : Nat) = 8 + 32 by decide, h8 8 32 _,
        show (32 : Nat) = 8 + 24 by decide, h8 8 24 _,
        show (24 : Nat) = 8 + 16 by decide, h8 8 16 _,
        show (16 : Nat) = 8 + 8 by decide, h8 8 8 _]
    simp only [List.append_assoc]
    rfl
  rw [hsplit64 c0, hsplit64 c1, hsplit64 c2]
  simp only [List.append_assoc]
  unfold stepSym8 at hstep
  cases hs0 : stepSym1 strSize st c0 (Nat.shiftRight c0 64) ((tr.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
  | none => rw [hs0] at hstep; cases hstep
  | some a1 =>
    rw [hs0] at hstep; dsimp only at hstep
    obtain ⟨t1, hc1, hi1, hb1, hf1⟩ := collectFuncSyms_step1_nat strSize depth hsz st c0 (Nat.shiftRight c0 64) (Nat.shiftRight c0 128) _ tr hinv hbd a1 hs0
    rw [← hf1] at hstep
    cases hs1 : stepSym1 strSize st (Nat.shiftRight c0 192) (Nat.shiftRight c0 256) ((t1.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
    | none => rw [hs1] at hstep; cases hstep
    | some a2 =>
      rw [hs1] at hstep; dsimp only at hstep
      obtain ⟨t2, hc2, hi2, hb2, hf2⟩ := collectFuncSyms_step1_nat strSize depth hsz st (Nat.shiftRight c0 192) (Nat.shiftRight c0 256) (Nat.shiftRight c0 320) _ t1 hi1 hb1 a2 hs1
      rw [← hf2] at hstep
      cases hs2 : stepSym1 strSize st (Nat.shiftRight c0 384) (Nat.shiftRight c0 448) ((t2.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
      | none => rw [hs2] at hstep; cases hstep
      | some a3 =>
        rw [hs2] at hstep; dsimp only at hstep
        obtain ⟨t3, hc3, hi3, hb3, hf3⟩ := collectFuncSyms_step1_nat strSize depth hsz st (Nat.shiftRight c0 384) (Nat.shiftRight c0 448) c1 _ t2 hi2 hb2 a3 hs2
        rw [← hf3] at hstep
        cases hs3 : stepSym1 strSize st (Nat.shiftRight c1 64) (Nat.shiftRight c1 128) ((t3.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
        | none => rw [hs3] at hstep; cases hstep
        | some a4 =>
          rw [hs3] at hstep; dsimp only at hstep
          obtain ⟨t4, hc4, hi4, hb4, hf4⟩ := collectFuncSyms_step1_nat strSize depth hsz st (Nat.shiftRight c1 64) (Nat.shiftRight c1 128) (Nat.shiftRight c1 192) _ t3 hi3 hb3 a4 hs3
          rw [← hf4] at hstep
          cases hs4 : stepSym1 strSize st (Nat.shiftRight c1 256) (Nat.shiftRight c1 320) ((t4.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
          | none => rw [hs4] at hstep; cases hstep
          | some a5 =>
            rw [hs4] at hstep; dsimp only at hstep
            obtain ⟨t5, hc5, hi5, hb5, hf5⟩ := collectFuncSyms_step1_nat strSize depth hsz st (Nat.shiftRight c1 256) (Nat.shiftRight c1 320) (Nat.shiftRight c1 384) _ t4 hi4 hb4 a5 hs4
            rw [← hf5] at hstep
            cases hs5 : stepSym1 strSize st (Nat.shiftRight c1 448) c2 ((t5.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
            | none => rw [hs5] at hstep; cases hstep
            | some a6 =>
              rw [hs5] at hstep; dsimp only at hstep
              obtain ⟨t6, hc6, hi6, hb6, hf6⟩ := collectFuncSyms_step1_nat strSize depth hsz st (Nat.shiftRight c1 448) c2 (Nat.shiftRight c2 64) _ t5 hi5 hb5 a6 hs5
              rw [← hf6] at hstep
              cases hs6 : stepSym1 strSize st (Nat.shiftRight c2 128) (Nat.shiftRight c2 192) ((t6.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
              | none => rw [hs6] at hstep; cases hstep
              | some a7 =>
                rw [hs6] at hstep; dsimp only at hstep
                obtain ⟨t7, hc7, hi7, hb7, hf7⟩ := collectFuncSyms_step1_nat strSize depth hsz st (Nat.shiftRight c2 128) (Nat.shiftRight c2 192) (Nat.shiftRight c2 256) _ t6 hi6 hb6 a7 hs6
                rw [← hf7] at hstep
                obtain ⟨t8, hc8, hi8, hb8, hf8⟩ := collectFuncSyms_step1_nat strSize depth hsz st (Nat.shiftRight c2 320) (Nat.shiftRight c2 384) (Nat.shiftRight c2 448) tail t7 hi7 hb7 acc' hstep
                refine ⟨t8, ?_, hi8, hb8, hf8⟩
                have hchain : ∀ (a b : Nat) (bs : List (BitVec 8)) (t0 t1' t2' : SymTrie) (bs1 bs2 : List (BitVec 8)),
                    collectFuncSyms strSize depth a bs t0 = some (t1', bs1) →
                    collectFuncSyms strSize depth b bs1 t1' = some (t2', bs2) →
                    collectFuncSyms strSize depth (a + b) bs t0 = some (t2', bs2) := by
                  intro a b bs t0 t1' t2' bs1 bs2 ha hb
                  rw [← collectFuncSyms_add, ha]; exact hb
                simp only [List.append_assoc] at hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8
                exact hchain 1 7 _ _ _ _ _ _ hc1
                  (hchain 1 6 _ _ _ _ _ _ hc2
                    (hchain 1 5 _ _ _ _ _ _ hc3
                      (hchain 1 4 _ _ _ _ _ _ hc4
                        (hchain 1 3 _ _ _ _ _ _ hc5
                          (hchain 1 2 _ _ _ _ _ _ hc6
                            (hchain 1 1 _ _ _ _ _ _ hc7 hc8))))))

private theorem collectFuncSyms_step8Loop_nat (strSize depth : Nat) (hsz : strSize ≤ 2 ^ depth)
    (st : StrTree) :
    ∀ (k : Nat) (cs : List Nat) (tail : List (BitVec 8)) (tr : SymTrie),
      symTriePrefInv tr depth 0 → (∀ kv ∈ tr.toListAux [], kv.1 < strSize) →
      ∀ (acc' : List (Nat × List (BitVec 64))),
      stepSym8Loop strSize st k cs ((tr.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) = some acc' →
      ∃ tr',
        collectFuncSyms strSize depth (8 * k) (eval64s cs ++ tail) tr =
          some (tr', eval64s (cs.drop (3 * k)) ++ tail) ∧
        symTriePrefInv tr' depth 0 ∧
        (∀ kv ∈ tr'.toListAux [], kv.1 < strSize) ∧
        (tr'.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1) = acc'
  | 0, cs, tail, tr, hinv, hbd, acc', h => by
    cases h; exact ⟨tr, rfl, hinv, hbd, rfl⟩
  | k + 1, cs, tail, tr, hinv, hbd, acc', h => by
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
    · simp [stepSym8Loop] at h
    · simp [stepSym8Loop] at h
    · simp [stepSym8Loop] at h
    · simp only [stepSym8Loop] at h
      cases hs : stepSym8 strSize st c0 c1 c2 _ with
      | none => rw [hs] at h; cases h
      | some a1 =>
        rw [hs] at h
        simp only [eval64s, List.append_assoc]
        obtain ⟨t1, hc1, hi1, hb1, hf1⟩ :=
          collectFuncSyms_step8_nat strSize depth hsz st c0 c1 c2 (eval64s rest ++ tail) tr hinv hbd a1 hs
        rw [← hf1] at h
        obtain ⟨t2, hc2, hi2, hb2, hf2⟩ :=
          collectFuncSyms_step8Loop_nat strSize depth hsz st k rest tail t1 hi1 hb1 acc' h
        refine ⟨t2, ?_, hi2, hb2, hf2⟩
        rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← collectFuncSyms_add]
        simp only [List.append_assoc] at hc1
        rw [hc1]
        have hdrop3 : (c0 :: c1 :: c2 :: rest).drop (3 * (k + 1)) = rest.drop (3 * k) := by
          rw [show 3 * (k + 1) = (3 * k) + 1 + 1 + 1 by omega]
          simp [List.drop_succ_cons]
        rw [hdrop3]; exact hc2

private def updateCountsPre (rem : Nat) (cur : List (BitVec 8)) (vals : List (BitVec 64)) :
    List (Nat × List (BitVec 8) × BitVec 64) → List Nat → Option (List Nat)
  | [], [] => some []
  | (patLen, pat, expAddr) :: ts, c :: cs =>
    bif Nat.ble patLen rem && fastStartsWith pat cur then
      match vals with
      | [v] =>
        if v == expAddr && c == 0 then
          (updateCountsPre rem cur vals ts cs).map ((c + 1) :: ·)
        else none
      | _ => none
    else
      (updateCountsPre rem cur vals ts cs).map (c :: ·)
  | _, _ => none

private theorem updateCountsPre_eq (rem : Nat) (cur : List (BitVec 8)) (vals : List (BitVec 64)) :
    ∀ (ts : List (List (BitVec 8) × BitVec 64)) (cs : List Nat),
      updateCountsForBucket rem cur vals ts cs =
        updateCountsPre rem cur vals (ts.map fun p => (p.1.length, p.1, p.2)) cs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (pat, expAddr) :: ts, c :: cs => by
    simp only [updateCountsForBucket, updateCountsPre, List.map_cons]
    rw [updateCountsPre_eq rem cur vals ts cs]
    cases hble : Nat.ble pat.length rem <;> cases hsw : fastStartsWith pat cur
    · have hnot : ¬ (pat.length ≤ rem) := by
        intro h; have := Nat.ble_eq.mpr h; rw [hble] at this; exact Bool.false_ne_true this
      simp [hnot]
    · have hnot : ¬ (pat.length ≤ rem) := by
        intro h; have := Nat.ble_eq.mpr h; rw [hble] at this; exact Bool.false_ne_true this
      simp [hnot]
    · simp
    · have hle : pat.length ≤ rem := Nat.ble_eq.mp hble
      simp [hle]; rfl

private theorem updateCountsPre_length (rem : Nat) (cur : List (BitVec 8)) (vals : List (BitVec 64)) :
    ∀ (ts : List (Nat × List (BitVec 8) × BitVec 64)) (cs cs' : List Nat),
      updateCountsPre rem cur vals ts cs = some cs' → cs.length = cs'.length
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | (patLen, pat, expAddr) :: ts, c :: cs, cs', h => by
    simp only [updateCountsPre] at h
    cases hcond : (Nat.ble patLen rem && fastStartsWith pat cur)
    · simp only [hcond, Bool.cond_false] at h
      cases hu : updateCountsPre rem cur vals ts cs with
      | none => rw [hu] at h; cases h
      | some rs => rw [hu] at h; cases h; simp [updateCountsPre_length rem cur vals ts cs rs hu]
    · simp only [hcond, Bool.cond_true] at h
      cases vals with
      | nil => cases h
      | cons v vs =>
        cases vs with
        | cons _ _ => cases h
        | nil =>
          by_cases hvc : (v == expAddr && c == 0) = true
          · simp only [hvc, ↓reduceIte] at h
            cases hu : updateCountsPre rem cur [v] ts cs with
            | none => rw [hu] at h; cases h
            | some rs =>
              rw [hu] at h; simp only [Option.map_some, Option.some.injEq] at h
              subst h; simp [updateCountsPre_length rem cur [v] ts cs rs hu]
          · simp only [hvc] at h
            cases h

private theorem fastStartsWith_getElem? :
    ∀ (pat cur : List (BitVec 8)) (k : Nat),
      fastStartsWith pat cur = true → k < pat.length →
      (cur[k]?.getD 0#8).toFin.val = (pat[k]?.getD 0#8).toFin.val
  | [], _, _, _, hk => by cases hk
  | p :: ps, [], _, h, _ => by cases h
  | p :: ps, c :: cs, 0, h, _ => by
    unfold fastStartsWith at h
    cases hb : Nat.beq p.toFin.val c.toFin.val with
    | false => rw [hb] at h; cases h
    | true => exact (Nat.eq_of_beq_eq_true hb).symm
  | p :: ps, c :: cs, k + 1, h, hk => by
    unfold fastStartsWith at h
    cases hb : Nat.beq p.toFin.val c.toFin.val with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      exact fastStartsWith_getElem? ps cs k h (Nat.lt_of_succ_lt_succ hk)

private theorem fastStartsWith_take :
    ∀ (pat cur : List (BitVec 8)) (n : Nat),
      pat.length ≤ n → fastStartsWith pat cur = fastStartsWith pat (cur.take n)
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => by simp [fastStartsWith]
  | p :: ps, c :: cs, 0, h => by simp at h
  | p :: ps, c :: cs, n + 1, h => by
    simp only [List.take_succ_cons, fastStartsWith]
    cases Nat.beq p.toFin.val c.toFin.val
    · rfl
    · exact fastStartsWith_take ps cs n (Nat.le_of_succ_le_succ h)

private theorem updateCountsPre_congr_cur (rem : Nat) (cur1 cur2 : List (BitVec 8))
    (vals : List (BitVec 64)) :
    ∀ (ts : List (Nat × List (BitVec 8) × BitVec 64)) (cs : List Nat),
      (∀ t ∈ ts, fastStartsWith t.2.1 cur1 = fastStartsWith t.2.1 cur2) →
      updateCountsPre rem cur1 vals ts cs = updateCountsPre rem cur2 vals ts cs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | (patLen, pat, expAddr) :: ts, c :: cs, hsw => by
    simp only [updateCountsPre, hsw _ (List.Mem.head _)]
    rw [updateCountsPre_congr_cur rem cur1 cur2 vals ts cs (fun t ht => hsw t (List.Mem.tail _ ht))]

private theorem updateCountsPre_skip_false (rem : Nat) (cur : List (BitVec 8))
    (vals : List (BitVec 64)) :
    ∀ (ts : List (Nat × List (BitVec 8) × BitVec 64)) (cs : List Nat),
      ts.length = cs.length →
      (∀ t ∈ ts, fastStartsWith t.2.1 cur = false) →
      updateCountsPre rem cur vals ts cs = some cs
  | [], [], _, _ => rfl
  | (patLen, pat, expAddr) :: ts, c :: cs, hlen, hf => by
    simp only [updateCountsPre, hf _ (List.Mem.head _), Bool.and_false, Bool.cond_false]
    rw [updateCountsPre_skip_false rem cur vals ts cs (Nat.succ.inj hlen)
      (fun t ht => hf t (List.Mem.tail _ ht))]
    rfl

private def checkCandsWithStrTree (strSize : Nat) (st : StrTree)
    (targets : List (Nat × List (BitVec 8) × BitVec 64)) :
    Nat → List (Nat × List (BitVec 64)) → List Nat → Bool
  | _, [], counts => counts.all (· == 1)
  | prevOff, (off, vals) :: rest, counts =>
    bif Nat.blt off prevOff || !Nat.blt off strSize then false
    else
      match updateCountsPre (strSize - off) (st.slice128 (off + 1489)) vals targets counts with
      | none => false
      | some counts' => checkCandsWithStrTree strSize st targets off rest counts'

private theorem walkSortedStrtab_eq_checkCands
    (strSize : Nat) (st : StrTree) (strBytes : List (BitVec 8))
    (targets : List (List (BitVec 8) × BitVec 64))
    (targetsPre : List (Nat × List (BitVec 8) × BitVec 64))
    (hteq : (targets.map fun p => (p.1.length, p.1, p.2)) = targetsPre)
    (hskip : ∀ off < strSize, isMlKemCand4096 st off = false →
      ∀ t ∈ targetsPre, fastStartsWith t.2.1 (strBytes.drop off) = false)
    (hslice : ∀ off < strSize,
      ∀ t ∈ targetsPre, fastStartsWith t.2.1 (strBytes.drop off) = fastStartsWith t.2.1 (st.slice128 (off + 1489))) :
    ∀ (prevOff : Nat) (xs : List (Nat × List (BitVec 64))) (counts : List Nat),
      targetsPre.length = counts.length →
      isStrictSorted xs →
      (∀ kv ∈ xs, prevOff ≤ kv.1 ∧ kv.1 < strSize) →
      walkSortedStrtab strSize targets prevOff (strBytes.drop prevOff) xs counts =
        checkCandsWithStrTree strSize st targetsPre prevOff (xs.filter (fun kv => isMlKemCand4096 st kv.1)) counts
  | _, [], counts, _, _, _ => rfl
  | prevOff, (off, vals) :: rest, counts, hlen, ⟨hgt, hss⟩, hbd => by
    have hoff_ge : prevOff ≤ off := (hbd (off, vals) (List.Mem.head _)).1
    have hoff_lt : off < strSize := (hbd (off, vals) (List.Mem.head _)).2
    have hnot1 : ¬(off < prevOff) := by omega
    have hnot2 : ¬(off ≥ strSize) := by omega
    have hdrop : FastElfCore.fastDropBytes (off - prevOff) (strBytes.drop prevOff) = strBytes.drop off := by
      rw [FastElfCore.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hoff_ge]
    have hbd_rest : ∀ kv ∈ rest, off ≤ kv.1 ∧ kv.1 < strSize := fun kv hkv =>
      ⟨Nat.le_of_lt (hgt kv hkv), (hbd kv (List.Mem.tail _ hkv)).2⟩
    unfold walkSortedStrtab
    simp only [hnot1, hnot2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      FastElfCore.withList_eq, hdrop, updateCountsPre_eq, hteq]
    cases hc : isMlKemCand4096 st off with
    | false =>
      simp only [List.filter, hc]
      rw [updateCountsPre_skip_false (strSize - off) (strBytes.drop off) vals targetsPre counts hlen
        (hskip off hoff_lt hc)]
      dsimp only
      rw [walkSortedStrtab_eq_checkCands strSize st strBytes targets targetsPre hteq hskip hslice off rest counts hlen hss hbd_rest]
      -- Show `checkCandsWithStrTree ... off (rest.filter ...) counts = checkCandsWithStrTree ... prevOff (rest.filter ...) counts`
      cases hrf : rest.filter (fun kv => isMlKemCand4096 st kv.1) with
      | nil => rfl
      | cons p rs =>
        have hpmem : p ∈ rest := (List.mem_filter.mp (by rw [hrf]; exact List.Mem.head _)).1
        have hp_gt : off < p.1 := hgt p hpmem
        have hp_lt : p.1 < strSize := (hbd p (List.Mem.tail _ hpmem)).2
        have hb1 : Nat.blt p.1 off = false := by
          cases h : Nat.blt p.1 off with | false => rfl | true => have := Nat.blt_eq.mp h; omega
        have hb2 : Nat.blt p.1 prevOff = false := by
          cases h : Nat.blt p.1 prevOff with | false => rfl | true => have := Nat.blt_eq.mp h; omega
        have hb3 : Nat.blt p.1 strSize = true := Nat.blt_eq.mpr hp_lt
        simp [checkCandsWithStrTree, hb1, hb2, hb3]
    | true =>
      simp only [List.filter, hc]
      have hb1 : Nat.blt off prevOff = false := by
        cases h : Nat.blt off prevOff with | false => rfl | true => have := Nat.blt_eq.mp h; omega
      have hb2 : Nat.blt off strSize = true := Nat.blt_eq.mpr hoff_lt
      simp only [checkCandsWithStrTree, hb1, hb2, Bool.not_true, Bool.or_self, Bool.cond_false]
      rw [updateCountsPre_congr_cur (strSize - off) (strBytes.drop off) (st.slice128 (off + 1489))
        vals targetsPre counts (hslice off hoff_lt)]
      cases hupd : updateCountsPre (strSize - off) (st.slice128 (off + 1489)) vals targetsPre counts with
      | none => rfl
      | some counts' =>
        have hlen' : targetsPre.length = counts'.length :=
          hlen.trans (updateCountsPre_length _ _ _ _ _ _ hupd)
        exact walkSortedStrtab_eq_checkCands strSize st strBytes targets targetsPre hteq hskip hslice
          off rest counts' hlen' hss hbd_rest

private theorem drop_drop_take_shdr (eShoff symStart n : Nat) (hge : symStart ≤ eShoff) :
    ((cliElfBytes.drop symStart).drop (eShoff - symStart)).take n =
      (cliElfTree.dropList eShoff []).take n := by
  rw [List.drop_drop, Nat.add_sub_cancel' hge,
      cliElfBytes_eq_tree, ChunkTree.dropList_eq_drop cliElfTree eShoff [] cliElfTree_valid]

private def cliEhdrSummary (ehdr : List (BitVec 8)) : Nat × Nat × Nat :=
  (AsmCore.Process.listReadU64LE ehdr 40,
   AsmCore.Process.listReadU16LE ehdr 58,
   AsmCore.Process.listReadU16LE ehdr 60)

private def cliShdrSummary (shTable : List (BitVec 8)) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) × Nat × Nat × Nat × Nat :=
  let strSh := shTable.drop (20 * 64)
  (AsmCore.Process.findSymtabShdr 21 shTable,
   AsmCore.Process.listReadU32LE strSh 4,
   AsmCore.Process.listReadU64LE strSh 8,
   AsmCore.Process.listReadU64LE strSh 24,
   AsmCore.Process.listReadU64LE strSh 32)

private theorem cli_ehdr_summary :
    cliEhdrSummary (cliElfTree.takeList 64 []) = (1522104, 64, 21) := rfl

set_option maxRecDepth 20000 in
private theorem cli_shdr_summary :
    cliShdrSummary ((cliElfTree.dropList 1522104 []).take (21 * 64)) =
      (some (0, 1197456, 147336, 20, 5504, 24), 3, 0, 1344977, 177127) := rfl

private def asciiNatsToBv8Nul : List Nat → List (BitVec 8)
  | [] => [0#8]
  | n :: ns => BitVec.ofNat 8 n :: asciiNatsToBv8Nul ns

private theorem asciiNulBytes_of_asciiNats (s : String) (ns : List Nat)
    (hAscii : AtomSep.ObjLink.FastStrCore.allAsciiNats ns = true)
    (hEq : s = String.ofList (AtomSep.ObjLink.FastStrCore.asciiNatsToChars ns)) :
    asciiNulBytes s = asciiNatsToBv8Nul ns := by
  rw [hEq]; clear hEq s; unfold asciiNulBytes; rw [String.toList_ofList]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [AtomSep.ObjLink.FastStrCore.allAsciiNats, Bool.and_eq_true] at hAscii
    have hn : n < 128 := by simpa [Nat.blt_eq] using hAscii.1
    have hval : (Char.ofNat n).toNat = n := by
      have hv : n.isValidChar := Or.inl (by omega)
      simp [Char.ofNat, Char.ofNatAux, hv]
    simp only [AtomSep.ObjLink.FastStrCore.asciiNatsToChars, List.map_cons,
      List.cons_append, hval, asciiNatsToBv8Nul, ih hAscii.2]

open Lean Meta Elab Term in
local elab "str_nats% " s:str : term => do
  let natTy : Expr := Lean.mkConst `Nat
  let nilE : Expr := Lean.mkApp (Lean.mkConst `List.nil [Lean.Level.zero]) natTy
  let consC : Expr := Lean.mkConst `List.cons [Lean.Level.zero]
  let mut acc : Expr := nilE
  for c in s.getString.toList.reverse do
    acc := Lean.mkApp3 consC natTy (Lean.mkRawNatLit c.toNat) acc
  return acc

open Lean Meta Elab Term in
local elab "str_nul_bytes% " s:str : term => do
  let bytes := s.getString.toList.map (fun c => c.toNat) ++ [0]
  let bv8 : Expr := Lean.mkApp (Lean.mkConst `BitVec) (Lean.mkRawNatLit 8)
  let nilE : Expr := Lean.mkApp (Lean.mkConst `List.nil [Lean.Level.zero]) bv8
  let consC : Expr := Lean.mkConst `List.cons [Lean.Level.zero]
  let mut acc : Expr := nilE
  for b in bytes.reverse do
    let bE : Expr := Lean.mkApp2 (Lean.mkConst `BitVec.ofNat) (Lean.mkRawNatLit 8) (Lean.mkRawNatLit b)
    acc := Lean.mkApp3 consC bv8 bE acc
  return acc

private theorem ascii_kyberEncaps :
    asciiNulBytes kyberEncapsSym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulate" :=
  asciiNulBytes_of_asciiNats kyberEncapsSym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulate") rfl rfl
private theorem ascii_kyberDecaps :
    asciiNulBytes kyberDecapsSym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" :=
  asciiNulBytes_of_asciiNats kyberDecapsSym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate") rfl rfl
private theorem ascii_mlkemFromSeed :
    asciiNulBytes mlkemFromSeedSym = str_nul_bytes% "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seed" :=
  asciiNulBytes_of_asciiNats mlkemFromSeedSym (str_nats% "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seed") rfl rfl
private theorem ascii_mlkemEncaps1 :
    asciiNulBytes mlkemEncaps1Sym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1" :=
  asciiNulBytes_of_asciiNats mlkemEncaps1Sym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1") rfl rfl
private theorem ascii_mlkemDecaps :
    asciiNulBytes mlkemDecapsSym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key" :=
  asciiNulBytes_of_asciiNats mlkemDecapsSym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key") rfl rfl
private theorem ascii_kyberKeyGen :
    asciiNulBytes kyberKeyGenSym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair" :=
  asciiNulBytes_of_asciiNats kyberKeyGenSym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair") rfl rfl

private def cliTargetsPre : List (Nat × List (BitVec 8) × BitVec 64) :=
  [(68, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulate", 0x2d95bc#64),
   (68, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate", 0x2d95ac#64),
   (104, str_nul_bytes% "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seed", 0x2d5588#64),
   (75, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1", 0x2d61c4#64),
   (89, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key", 0x2d9598#64),
   (74, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair", 0x2d95cc#64)]

private theorem cliTargetsPre_eq :
    ([(asciiNulBytes kyberEncapsSym, 0x2d95bc#64),
      (asciiNulBytes kyberDecapsSym, 0x2d95ac#64),
      (asciiNulBytes mlkemFromSeedSym, 0x2d5588#64),
      (asciiNulBytes mlkemEncaps1Sym, 0x2d61c4#64),
      (asciiNulBytes mlkemDecapsSym, 0x2d9598#64),
      (asciiNulBytes kyberKeyGenSym, 0x2d95cc#64)].map fun p => (p.1.length, p.1, p.2)) =
      cliTargetsPre := by
  rw [ascii_kyberEncaps, ascii_kyberDecaps, ascii_mlkemFromSeed,
      ascii_mlkemEncaps1, ascii_mlkemDecaps, ascii_kyberKeyGen]
  rfl

private theorem cliTargetsPre_props :
    ∀ t ∈ cliTargetsPre,
      t.2.1.length ≤ 128 ∧
      ((12 < t.2.1.length ∧ (t.2.1[12]?.getD 0#8).toFin.val = 81) ∨
       (16 < t.2.1.length ∧ (t.2.1[16]?.getD 0#8).toFin.val = 81)) := by
  intro t ht
  simp only [cliTargetsPre, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inr ⟨by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩

open Lean Meta Elab Term in
private meta partial def collectStr4096Leaves (e : Expr) (lo hi base : Nat)
    (acc : Array (Nat × Nat)) : MetaM (Array (Nat × Nat) × Nat) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.concat 2 then
    let (acc, ll) ← collectStr4096Leaves ec.appFn!.appArg! lo hi base acc
    let (acc, rl) ← collectStr4096Leaves ec.appArg! lo hi (base + ll) acc
    return (acc, ll + rl)
  else
    let fn := ec.getAppFn
    let v := ec.appArg!
    let (p, n) :=
      if fn.isConstOf ``AsmCore.Process.FileBytes.unpack4096 then (9, 4096)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack2048 then (8, 2048)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack1024 then (7, 1024)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack512 then (6, 512)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack256 then (5, 256)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack128 then (4, 128)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack64 then (3, 64)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack32 then (2, 32)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack16 then (1, 16)
      else (0, 8)
    if base + n ≤ lo || hi ≤ base then return (acc, n)
    else
      let some natVal := v.nat? | throwError "collectStr4096Leaves: expected nat lit"
      return (acc.push (p, natVal), n)

open Lean in
private meta def buildStrTreeExpr (chunks : Array Nat) : Nat → Nat → Expr
  | 0, idx =>
    if h : idx < chunks.size then mkApp (mkConst ``StrTree.leaf) (mkRawNatLit chunks[idx])
    else mkConst ``StrTree.empty
  | d + 1, idx =>
    if idx * (1 <<< (d + 1)) ≥ chunks.size then mkConst ``StrTree.empty
    else mkApp2 (mkConst ``StrTree.node) (buildStrTreeExpr chunks d (idx * 2)) (buildStrTreeExpr chunks d (idx * 2 + 1))

open Lean Meta Elab Term in
local elab "cli_str4096%" : term => do
  let some val := (← getConstInfo ``cliElfBytes).value?
    | throwError "cli_str4096%: cliElfBytes has no value"
  let (leaves, _) ← collectStr4096Leaves val.cleanupAnnotations.appFn! 1343488 1522688 0 #[]
  let mut chunks : Array Nat := #[]
  for (p, v) in leaves do
    if p == 9 then chunks := chunks.push v
  if h : 44 < leaves.size then
    let v2048 := leaves[43].2
    let v1024 := leaves[44].2
    chunks := chunks.push (v2048 + (v1024 <<< (2048 * 8)))
  return buildStrTreeExpr chunks 6 0

private noncomputable def cliStr4096 : StrTree := cli_str4096%

private theorem cliStr4096_shapeOk : cliStr4096.shapeOk 6 = true := by exact_refl_true

private def matchLeavesOk (d : Nat) (st : StrTree) (leaves : List (Nat × Nat)) : Bool :=
  match st.matchLeaves d leaves with
  | some [] => true
  | _ => false

private theorem cliStr4096_match_ok :
    matchLeavesOk 6 cliStr4096 (cliElfTree.sliceLeaves 1343488 1522688 0 []) = true := by
  exact_refl_true

private theorem cliStr4096_match :
    cliStr4096.matchLeaves 6 (cliElfTree.sliceLeaves 1343488 1522688 0 []) = some [] := by
  have h := cliStr4096_match_ok
  unfold matchLeavesOk at h
  cases hm : cliStr4096.matchLeaves 6 (cliElfTree.sliceLeaves 1343488 1522688 0 []) with
  | none => rw [hm] at h; cases h
  | some rs =>
    rw [hm] at h
    cases rs with
    | nil => rfl
    | cons _ _ => cases h

private theorem cliElfTree_symAlign : cliElfTree.sliceAlignOk 1196032 1347584 0 = true := by exact_refl_true
private theorem cliElfTree_strAlign : cliElfTree.sliceAlignOk 1343488 1522688 0 = true := by exact_refl_true
private theorem cliElfTree_symGe64 : allLeavesGe64 (cliElfTree.sliceLeaves 1196032 1347584 0 []) = true := by exact_refl_true

private def cliSymtabFastCheck (st : StrTree) (sym64s : List Nat) : Bool :=
  match sym64s with
  | cHead :: rest =>
    match stepSym1 177127 st (Nat.shiftRight cHead 128) (Nat.shiftRight cHead 192) [] with
    | none => false
    | some acc =>
    match stepSym1 177127 st (Nat.shiftRight cHead 320) (Nat.shiftRight cHead 384) acc with
    | none => false
    | some acc =>
    match stepSym8Loop 177127 st 767 rest acc with
    | none => false
    | some acc =>
      match rest.drop (767 * 3) with
      | cLast :: _ =>
        match stepSym1 177127 st cLast (Nat.shiftRight cLast 64) acc with
        | none => false
        | some cands =>
          checkCandsWithStrTree 177127 st cliTargetsPre 0 cands [0, 0, 0, 0, 0, 0]
      | _ => false
  | _ => false

set_option maxRecDepth 200000 in
private theorem cli_symtab_body_ok :
    cliSymtabFastCheck cliStr4096 ((leavesTo64s (cliElfTree.sliceLeaves 1196032 1347584 0 [])).drop 22) = true := by
  exact_refl_true

private theorem cliStr4096_eval_prefix :
    ∃ pad, cliStr4096.eval4096 6 = ((cliElfBytes.drop 1343488).take 179200) ++ pad := by
  have h1 := StrTree.matchLeaves_spec 6 cliStr4096 (cliElfTree.sliceLeaves 1343488 1522688 0 []) [] cliStr4096_match
  have h2 := ChunkTree.sliceLeaves_eval 1343488 1522688 cliElfTree 0 cliElfTree_valid cliElfTree_strAlign
  simp only [Nat.sub_zero, Nat.max_eq_left (Nat.zero_le _)] at h2
  rw [← cliElfBytes_eq_tree] at h2
  rw [h2] at h1
  rcases h1 with ⟨_, pad, heq⟩ | heq
  · exact ⟨pad, heq⟩
  · simp only [evalLeaves, List.append_nil] at heq
    exact ⟨[], by simpa using heq⟩

private theorem cliSym64s_eval :
    eval64s ((leavesTo64s (cliElfTree.sliceLeaves 1196032 1347584 0 [])).drop 22) =
      (cliElfBytes.drop 1197440).take 150144 := by
  have h1 := ChunkTree.sliceLeaves_eval 1196032 1347584 cliElfTree 0 cliElfTree_valid cliElfTree_symAlign
  simp only [Nat.sub_zero, Nat.max_eq_left (Nat.zero_le _)] at h1
  rw [← cliElfBytes_eq_tree, ← leavesTo64s_eval _ cliElfTree_symGe64] at h1
  have h2 := eval64s_drop (leavesTo64s (cliElfTree.sliceLeaves 1196032 1347584 0 [])) 22
  rw [h1, List.drop_take, List.drop_drop] at h2
  exact h2.symm

private theorem cliSymtabFastCheck_sound
    (elfBytes : List (BitVec 8)) (st : StrTree) (sym64s : List Nat)
    (hlen : elfBytes.length = 1523448)
    (hshape : st.shapeOk 6 = true)
    (hstr_prefix : ∃ pad, st.eval4096 6 = ((elfBytes.drop 1343488).take 179200) ++ pad)
    (hsym_eval : eval64s sym64s = (elfBytes.drop 1197440).take 150144) :
    cliSymtabFastCheck st sym64s = true →
    ∃ tr,
      collectFuncSyms 177127 20 6139 (elfBytes.drop 0x124590) .empty =
        some (tr, (elfBytes.drop 0x124590).drop (24 * 6139)) ∧
      walkSortedStrtab 177127
        [(asciiNulBytes kyberEncapsSym, 0x2d95bc#64),
         (asciiNulBytes kyberDecapsSym, 0x2d95ac#64),
         (asciiNulBytes mlkemFromSeedSym, 0x2d5588#64),
         (asciiNulBytes mlkemEncaps1Sym, 0x2d61c4#64),
         (asciiNulBytes mlkemDecapsSym, 0x2d9598#64),
         (asciiNulBytes kyberKeyGenSym, 0x2d95cc#64)]
        0 (elfBytes.drop 1344977) (tr.toListAux []) [0, 0, 0, 0, 0, 0] = true := by
  intro hok
  have hsym_at : elfBytes.drop 0x124590 = (eval64s sym64s).drop 16 ++ elfBytes.drop 1347584 := by
    rw [hsym_eval, List.drop_take, List.drop_drop]
    have hadd : (elfBytes.drop 1197456).take 150128 ++ (elfBytes.drop 1197456).drop 150128 =
        elfBytes.drop 1197456 := List.take_append_drop _ _
    rw [List.drop_drop] at hadd
    simpa using hadd.symm
  unfold cliSymtabFastCheck at hok
  cases hcs : sym64s with
  | nil => rw [hcs] at hok; cases hok
  | cons cHead rest =>
    rw [hcs] at hok; dsimp only at hok
    have hsz : 177127 ≤ 2 ^ 20 := by decide
    have hcHead_drop : (eval64s (cHead :: rest)).drop 16 ++ elfBytes.drop 1347584 =
        natBytesLE 8 (Nat.shiftRight cHead 128) ++ natBytesLE 8 (Nat.shiftRight cHead 192) ++
        natBytesLE 8 (Nat.shiftRight cHead 256) ++ natBytesLE 8 (Nat.shiftRight cHead 320) ++
        natBytesLE 8 (Nat.shiftRight cHead 384) ++ natBytesLE 8 (Nat.shiftRight cHead 448) ++
        (eval64s rest ++ elfBytes.drop 1347584) := by
      simp only [eval64s, List.append_assoc]
      rw [List.drop_append_of_le_length (by rw [natBytesLE_length]; omega)]
      rw [natBytesLE_drop 64 16 cHead (by decide), nat_div_256pow_eq_shr]
      have h8 : ∀ a b v, natBytesLE (a + b) v = natBytesLE a v ++ natBytesLE b (Nat.shiftRight v (a * 8)) := by
        intro a b v; rw [natBytesLE_add, natBytesLE_mod, nat_div_256pow_eq_shr]
      rw [show (64 - 16 : Nat) = 8 + 40 by decide, h8 8 40 _,
          show (40 : Nat) = 8 + 32 by decide, h8 8 32 _,
          show (32 : Nat) = 8 + 24 by decide, h8 8 24 _,
          show (24 : Nat) = 8 + 16 by decide, h8 8 16 _,
          show (16 : Nat) = 8 + 8 by decide, h8 8 8 _]
      simp only [List.append_assoc]
      rfl
    cases hs1 : stepSym1 177127 st (Nat.shiftRight cHead 128) (Nat.shiftRight cHead 192) [] with
    | none => rw [hs1] at hok; cases hok
    | some a1 =>
      rw [hs1] at hok; dsimp only at hok
      obtain ⟨t1, hc1, hi1, hb1, hf1⟩ := collectFuncSyms_step1_nat 177127 20 hsz st
        (Nat.shiftRight cHead 128) (Nat.shiftRight cHead 192) (Nat.shiftRight cHead 256)
        (natBytesLE 8 (Nat.shiftRight cHead 320) ++ natBytesLE 8 (Nat.shiftRight cHead 384) ++
         natBytesLE 8 (Nat.shiftRight cHead 448) ++ (eval64s rest ++ elfBytes.drop 1347584))
        .empty trivial (fun _ h => by cases h) a1 hs1
      rw [← hf1] at hok
      cases hs2 : stepSym1 177127 st (Nat.shiftRight cHead 320) (Nat.shiftRight cHead 384) ((t1.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
      | none => rw [hs2] at hok; cases hok
      | some a2 =>
        rw [hs2] at hok; dsimp only at hok
        obtain ⟨t2, hc2, hi2, hb2, hf2⟩ := collectFuncSyms_step1_nat 177127 20 hsz st
          (Nat.shiftRight cHead 320) (Nat.shiftRight cHead 384) (Nat.shiftRight cHead 448)
          (eval64s rest ++ elfBytes.drop 1347584)
          t1 hi1 hb1 a2 hs2
        rw [← hf2] at hok
        cases hloop : stepSym8Loop 177127 st 767 rest ((t2.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
        | none => rw [hloop] at hok; cases hok
        | some a3 =>
          rw [hloop] at hok; dsimp only at hok
          obtain ⟨t3, hc3, hi3, hb3, hf3⟩ := collectFuncSyms_step8Loop_nat 177127 20 hsz st
            767 rest (elfBytes.drop 1347584) t2 hi2 hb2 a3 hloop
          cases hdrop : rest.drop (767 * 3) with
          | nil => rw [hdrop] at hok; cases hok
          | cons cLast rest2 =>
            rw [hdrop] at hok; dsimp only at hok
            rw [← hf3] at hok
            cases hsLast : stepSym1 177127 st cLast (Nat.shiftRight cLast 64) ((t3.toListAux []).filter (fun kv => isMlKemCand4096 st kv.1)) with
            | none => rw [hsLast] at hok; cases hok
            | some cands =>
              rw [hsLast] at hok; dsimp only at hok
              have hcLast_split : eval64s (cLast :: rest2) ++ elfBytes.drop 1347584 =
                  natBytesLE 8 cLast ++ natBytesLE 8 (Nat.shiftRight cLast 64) ++
                  natBytesLE 8 (Nat.shiftRight cLast 128) ++
                  (natBytesLE 40 (Nat.shiftRight cLast 192) ++ eval64s rest2 ++ elfBytes.drop 1347584) := by
                simp only [eval64s, List.append_assoc]
                have h8 : ∀ a b v, natBytesLE (a + b) v = natBytesLE a v ++ natBytesLE b (Nat.shiftRight v (a * 8)) := by
                  intro a b v; rw [natBytesLE_add, natBytesLE_mod, nat_div_256pow_eq_shr]
                rw [show (64 : Nat) = 8 + 56 by decide, h8 8 56 cLast,
                    show (56 : Nat) = 8 + 48 by decide, h8 8 48 _,
                    show (48 : Nat) = 8 + 40 by decide, h8 8 40 _]
                simp only [List.append_assoc]
                rfl
              obtain ⟨t4, hc4, hi4, hb4, hf4⟩ := collectFuncSyms_step1_nat 177127 20 hsz st
                cLast (Nat.shiftRight cLast 64) (Nat.shiftRight cLast 128)
                (natBytesLE 40 (Nat.shiftRight cLast 192) ++ eval64s rest2 ++ elfBytes.drop 1347584)
                t3 hi3 hb3 cands hsLast
              have hfull : collectFuncSyms 177127 20 6139 (elfBytes.drop 0x124590) .empty =
                  some (t4, natBytesLE 40 (Nat.shiftRight cLast 192) ++ eval64s rest2 ++ elfBytes.drop 1347584) := by
                rw [hsym_at, hcs, hcHead_drop]
                have hchain : ∀ (a b : Nat) (bs : List (BitVec 8)) (u0 u1 u2 : SymTrie) (bs1 bs2 : List (BitVec 8)),
                    collectFuncSyms 177127 20 a bs u0 = some (u1, bs1) →
                    collectFuncSyms 177127 20 b bs1 u1 = some (u2, bs2) →
                    collectFuncSyms 177127 20 (a + b) bs u0 = some (u2, bs2) := by
                  intro a b bs u0 u1 u2 bs1 bs2 ha hb
                  rw [← collectFuncSyms_add, ha]; exact hb
                rw [show (3 * 767 : Nat) = 767 * 3 by decide, hdrop, hcLast_split] at hc3
                simp only [List.append_assoc] at hc1 hc2 hc3 hc4
                exact hchain 1 6138 _ _ _ _ _ _ hc1
                  (hchain 1 6137 _ _ _ _ _ _ hc2
                    (hchain (8 * 767) 1 _ _ _ _ _ _ hc3 hc4))
              have hrem := collectFuncSyms_cur_drop 177127 20 6139 _ .empty t4 _ hfull
              rw [hrem] at hfull
              refine ⟨t4, hfull, ?_⟩
              obtain ⟨pad, hstr_eq⟩ := hstr_prefix
              have hmod : ∀ (d : Nat) (t : StrTree), (t.eval4096 d).length % 4096 = 0 := by
                intro d t
                induction d generalizing t with
                | zero =>
                  cases t with
                  | empty => simp [StrTree.eval4096]
                  | leaf v => simp [StrTree.eval4096, natBytesLE_length]
                  | node _ _ => simp [StrTree.eval4096]
                | succ d ih =>
                  cases t with
                  | empty => simp [StrTree.eval4096]
                  | leaf _ => simp [StrTree.eval4096]
                  | node l r =>
                    simp only [StrTree.eval4096, List.length_append]
                    have hl := ih l; have hr := ih r; omega
              have hstr_mod := hmod 6 st
              have hstr_len : (st.eval4096 6).length ≥ 179200 := by
                rw [hstr_eq, List.length_append, List.length_take, List.length_drop, hlen]
                omega
              have hstr_byte : ∀ (off k : Nat), off < 177127 → k ≤ 20 →
                  ((elfBytes.drop 1344977).drop off)[k]? = (st.eval4096 6)[off + 1489 + k]? := by
                intro off k hoff hk
                rw [List.getElem?_drop, List.getElem?_drop, hstr_eq, List.getElem?_append_left,
                    List.getElem?_take_of_lt (by omega), List.getElem?_drop]
                · congr 1; omega
                · rw [List.length_take, List.length_drop, hlen]; omega
              have hskip : ∀ off < 177127, isMlKemCand4096 st off = false →
                  ∀ t ∈ cliTargetsPre, fastStartsWith t.2.1 ((elfBytes.drop 1344977).drop off) = false := by
                intro off hoff hcand t ht
                cases hsw : fastStartsWith t.2.1 ((elfBytes.drop 1344977).drop off) with
                | false => rfl
                | true =>
                  exfalso
                  obtain ⟨_, hq⟩ := cliTargetsPre_props t ht
                  rw [isMlKemCand4096_eq] at hcand
                  simp only [Bool.or_eq_false_iff] at hcand
                  rcases hq with ⟨h12lt, h12⟩ | ⟨h16lt, h16⟩
                  · have he := fastStartsWith_getElem? t.2.1 _ 12 hsw h12lt
                    rw [h12, hstr_byte off 12 hoff (by omega)] at he
                    rw [StrTree.getByte_eq st hshape (off + 1489 + 12) (by omega)] at he
                    rw [show off + 1489 + 12 = off + 1501 by omega] at he
                    have hbeq : Nat.beq (Nat.land (Nat.shiftRight (st.getChunk6 (Nat.shiftRight (off + 1501) 12))
                        (Nat.shiftLeft (Nat.land (off + 1501) 4095) 3)) 255) 81 = true :=
                      Nat.beq_eq.mpr he
                    rw [hbeq] at hcand; exact Bool.noConfusion hcand.1
                  · have he := fastStartsWith_getElem? t.2.1 _ 16 hsw h16lt
                    rw [h16, hstr_byte off 16 hoff (by omega)] at he
                    rw [StrTree.getByte_eq st hshape (off + 1489 + 16) (by omega)] at he
                    rw [show off + 1489 + 16 = off + 1505 by omega] at he
                    have hbeq : Nat.beq (Nat.land (Nat.shiftRight (st.getChunk6 (Nat.shiftRight (off + 1505) 12))
                        (Nat.shiftLeft (Nat.land (off + 1505) 4095) 3)) 255) 81 = true :=
                      Nat.beq_eq.mpr he
                    rw [hbeq] at hcand; exact Bool.noConfusion hcand.2
              have hslice : ∀ off < 177127,
                  ∀ t ∈ cliTargetsPre,
                    fastStartsWith t.2.1 ((elfBytes.drop 1344977).drop off) =
                      fastStartsWith t.2.1 (st.slice128 (off + 1489)) := by
                intro off hoff t ht
                obtain ⟨hlen_t, _⟩ := cliTargetsPre_props t ht
                rw [fastStartsWith_take t.2.1 _ 128 hlen_t]
                rw [StrTree.slice128_eq st hshape (off + 1489) (by omega)]
                congr 1
                rw [hstr_eq, List.drop_append_of_le_length (by rw [List.length_take, List.length_drop, hlen]; omega),
                    List.take_append_of_le_length (by rw [List.length_drop, List.length_take, List.length_drop, hlen]; omega),
                    List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop, List.drop_drop]
                congr 2; omega
              have hwalk := walkSortedStrtab_eq_checkCands 177127 st (elfBytes.drop 1344977)
                _ cliTargetsPre cliTargetsPre_eq hskip hslice 0 (t4.toListAux []) [0, 0, 0, 0, 0, 0] rfl
                (symTrie_toList_sorted t4 20 0 hi4)
                (fun kv hkv => ⟨Nat.zero_le _, hb4 kv hkv⟩)
              simp only [List.drop_zero] at hwalk
              rw [hwalk, hf4]
              exact hok

private theorem fastCheckSampleNttSymtab_reduce
    (elfBytes ehdr shTable : List (BitVec 8)) (pl : AtomSep.ObjLink.LinkPlacement)
    (hlen : elfBytes.length = 1523448)
    (hehdr : elfBytes.take 64 = ehdr)
    (hehdrSum : cliEhdrSummary ehdr = (1522104, 64, 21))
    (hshTable : ((elfBytes.drop 0x124590).drop (1522104 - 0x124590)).take (21 * 64) = shTable)
    (hshdrSum : cliShdrSummary shTable =
      (some (0, 1197456, 147336, 20, 5504, 24), 3, 0, 1344977, 177127))
    (h0 : pl.symAddr kyberEncapsSym = 0x2d95bc#64)
    (h1 : pl.symAddr kyberDecapsSym = 0x2d95ac#64)
    (h2 : pl.symAddr mlkemFromSeedSym = 0x2d5588#64)
    (h3 : pl.symAddr mlkemEncaps1Sym = 0x2d61c4#64)
    (h4 : pl.symAddr mlkemDecapsSym = 0x2d9598#64)
    (h5 : pl.symAddr kyberKeyGenSym = 0x2d95cc#64)
    (hbody :
      ∃ tr,
        collectFuncSyms 177127 20 6139 (elfBytes.drop 0x124590) .empty =
          some (tr, (elfBytes.drop 0x124590).drop (24 * 6139)) ∧
        walkSortedStrtab 177127
          [(asciiNulBytes kyberEncapsSym, 0x2d95bc#64),
           (asciiNulBytes kyberDecapsSym, 0x2d95ac#64),
           (asciiNulBytes mlkemFromSeedSym, 0x2d5588#64),
           (asciiNulBytes mlkemEncaps1Sym, 0x2d61c4#64),
           (asciiNulBytes mlkemDecapsSym, 0x2d9598#64),
           (asciiNulBytes kyberKeyGenSym, 0x2d95cc#64)]
          0 (elfBytes.drop 1344977) (tr.toListAux []) [0, 0, 0, 0, 0, 0] = true) :
    fastCheckSampleNttSymtab elfBytes 1523448 0x124590 pl = true := by
  have he1 : AsmCore.Process.listReadU64LE ehdr 40 = 1522104 := congrArg Prod.fst hehdrSum
  have he2 : AsmCore.Process.listReadU16LE ehdr 58 = 64 := congrArg (fun p => p.2.1) hehdrSum
  have he3 : AsmCore.Process.listReadU16LE ehdr 60 = 21 := congrArg (fun p => p.2.2) hehdrSum
  have hs0 : AsmCore.Process.findSymtabShdr 21 shTable = some (0, 1197456, 147336, 20, 5504, 24) :=
    congrArg Prod.fst hshdrSum
  have hs1 : AsmCore.Process.listReadU32LE (shTable.drop (20 * 64)) 4 = 3 :=
    congrArg (fun p => p.2.1) hshdrSum
  have hs2 : AsmCore.Process.listReadU64LE (shTable.drop (20 * 64)) 8 = 0 :=
    congrArg (fun p => p.2.2.1) hshdrSum
  have hs3 : AsmCore.Process.listReadU64LE (shTable.drop (20 * 64)) 24 = 1344977 :=
    congrArg (fun p => p.2.2.2.1) hshdrSum
  have hs4 : AsmCore.Process.listReadU64LE (shTable.drop (20 * 64)) 32 = 177127 :=
    congrArg (fun p => p.2.2.2.2) hshdrSum
  suffices ∀ (nLoc nGlob : Nat), nLoc = 5504 → nGlob = 635 →
      AsmCore.Process.findSymtabShdr 21 shTable = some (0, 1197456, 147336, 20, nLoc, 24) →
      fastCheckSampleNttSymtab elfBytes 1523448 0x124590 pl = true from
    this 5504 635 rfl rfl hs0
  intro nLoc nGlob hnLoc hnGlob hs0'
  unfold fastCheckSampleNttSymtab
  rw [FastElfCore.fastLenAndDropBytes_eq, hlen, FastElfCore.fastTake_eq_take, hehdr]
  dsimp only
  rw [he1, he2, he3]
  rw [FastElfCore.fastDropBytes_eq_drop, FastElfCore.fastTake_eq_take, hshTable, hs0']
  dsimp only
  rw [hs1, hs2, hs3, hs4, h0, h1, h2, h3, h4, h5]
  have hif1 : ((1523448 != 1523448 || decide (1523448 < 64) || decide (0x124590 > 1523448)) = true) = False := by decide
  have hif2 : ((1522104 == 0 || 21 == 0 || 64 != 64 || decide (1522104 < 0x124590) || decide (1522104 + 21 * 64 > 1523448)) = true) = False := by decide
  have hif3 : (((0 &&& 0x800) != 0 || 24 != 24 || 147336 % 24 != 0 || decide (nLoc > 147336 / 24) ||
      1197456 != 0x124590 || decide (0x124590 + 147336 / 24 * 24 > 1344977) ||
      decide (20 ≥ 21) || 3 != 3 || (0 &&& 0x800) != 0 ||
      decide (1344977 + 177127 > 1523448)) = true) = False := by subst hnLoc; decide
  have hdepth : (if 177127 ≤ 1048576 then 20 else 32) = 20 := by decide
  have hglobEq : 147336 / 24 - nLoc = nGlob := by omega
  have hgap : 1344977 - (0x124590 + 147336 / 24 * 24) = 185 := by decide
  simp only [hif1, hif2, hif3, ↓reduceIte]
  rw [hdepth, hglobEq, hgap]
  rcases hbody with ⟨tr, hcol, hwalk⟩
  have hsum : nLoc + nGlob = 6139 := by omega
  have hsplit := collectFuncSyms_add 177127 20 nLoc nGlob (elfBytes.drop 0x124590) .empty
  rw [hsum, hcol] at hsplit
  cases h1c : collectFuncSyms 177127 20 nLoc (elfBytes.drop 0x124590) .empty with
  | none => rw [h1c] at hsplit; cases hsplit
  | some p1 =>
    rcases p1 with ⟨tr1, atGlob⟩
    rw [h1c] at hsplit; dsimp only at hsplit ⊢
    rw [hsplit]; dsimp only
    simp only [FastElfCore.withList_eq, FastElfCore.fastDropBytes_eq_drop, List.drop_drop]
    rw [show 0x124590 + 24 * 6139 + 185 = 1344977 by decide]
    exact hwalk

/-- Kernel-verified `.symtab` + `.strtab` witness for the 5 `SampleNTT` entry points in
`cliElfBytes` (`0-sorry`). -/
theorem libsignalCliBin_symtab_ok :
    fastCheckSampleNttSymtab cliElfBytes 1523448 0x124590 libsignalCliBinPl = true :=
  fastCheckSampleNttSymtab_reduce
    cliElfBytes (cliElfTree.takeList 64 []) ((cliElfTree.dropList 1522104 []).take (21 * 64))
    libsignalCliBinPl
    cliElfBytes_length cliElfBytes_take64 cli_ehdr_summary
    (drop_drop_take_shdr 1522104 0x124590 (21 * 64) (by decide))
    cli_shdr_summary
    sym_kyberEncaps sym_kyberDecaps sym_mlkemFromSeed sym_mlkemEncaps1 sym_mlkemDecaps sym_kyberKeyGen
    (cliSymtabFastCheck_sound cliElfBytes cliStr4096 _
      cliElfBytes_length cliStr4096_shapeOk cliStr4096_eval_prefix cliSym64s_eval
      cli_symtab_body_ok)

end LibsignalBinary.Proofs.CliElfSymtab
