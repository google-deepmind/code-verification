/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash24CallDecomp
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthDefs
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControlOps
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableRehashPure
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableResizePure
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Core.BV.BitOpsEval
import ProofLib.Arm64.BV.SimdEval

/-!
# Shared ProofLib V5 Base for `RawTableInner::reserve_rehash` (`24 B`, `bl hash_one`)

Internal V5 infrastructure imported **privately** by `RawTableReserveRehash24CallInPlace`,
`RawTableReserveRehash24CallResize`, and `RawTableReserveRehash24Call`:
1. `MidProg` / `MidBlockCtx` setup and the 6 external callee `V4CallSpec`s (`hash_one`,
   `no_alloc_shim`, `alloc`, `memset`, `dealloc`, `memmove`).
2. `bvRbit`/`bvClz` and V5 SIMD `arm64RawSimdEval` bridges to `Pure.SwissTable` control-byte ops
   (`pureCmltZero8b`, `pureCmgeZero8b`, `rehashCtrlWord64_leBytes64`).
3. 24-byte `ptsTo` split/join/reclaim helpers (`[16, 8]` and `[8, 8, 8]`) for bitwise entry moves
   and in-place 3-word swaps.
4. Control-byte slice & bucket address arithmetic and the shared exit block (`B26 → B50`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections.Rehash24CallV5

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.SwissTable
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash24CallDecomp

/-! ## 1. `MidProg`, `MidBlockCtx`, & External Callee `V4CallSpec`s -/

/-- Symbol ID of the entry function inside our single-function `MidProg`. -/
@[expose] def rt24SelfSym : SymId := 10

/-- Single-function `MidProg` containing `rawTableReserveRehash24Call_l2`. -/
@[expose] def rt24Prog : MidProg :=
  MidProg.add MidProg.empty rt24SelfSym
    { fn := rawTableReserveRehash24Call_l2, cc := 0 }

/-- Construct a `MidBlockCtx` for `rawTableReserveRehash24Call_l2`. -/
@[expose] def mkRt24Ctx (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := rt24Prog
  ext := ext
  cfg := cfg
  onExit := onExit
  fn := rawTableReserveRehash24Call_l2
  ab := ab
  post := post
  tailPost := post

/-- External V4 call spec for `bl hash_one(hasherPtr, elemPtr) -> hash k` (`ccId = 1`). -/
@[expose] def rt24HashOneV4Spec {K V : Type} (entryRep : BitVec 64 → K → V → SepProp)
    (hash : K → BitVec 64) (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (k : K) (v : V) (elemPtr : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 hp, .int .w64 ep] =>
        ⌜hp = hasherPtr ∧ ep = elemPtr⌝ ∗ HasherEnv ∗ entryRep elemPtr k v
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [.int .w64 h] => ⌜h = hash k⌝ ∗ HasherEnv ∗ entryRep elemPtr k v
    | _ => ⌜False⌝

/-- External V4 call spec for `bl __rust_no_alloc_shim_is_unstable_v2()` (`ccId = 2`). -/
@[expose] def rt24NoAllocShimV4Spec : V4CallSpec SepProp where
  cc := 2
  pre := fun args => match args with | [] => emp | _ => ⌜False⌝
  post := fun _ rets => match rets with | [] => emp | _ => ⌜False⌝

/-- External V4 call spec for `bl __rust_alloc(req, 8) -> ptr` (`ccId = 1`). -/
@[expose] def rt24AllocV4Spec {B : Type} (Pool : B → SepProp)
    (Block : BitVec 64 → Nat → SepProp) (ValidAlloc : BitVec 64 → Nat → Prop)
    (afterAlloc : B → Nat → B) (b : B) (req : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 sz, .int .w64 al] =>
        ⌜sz = BitVec.ofNat 64 req ∧ al = 8#64⌝ ∗ Pool b
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [.int .w64 p] =>
        ⌜ValidAlloc p req⌝ ∗ Block p req ∗ ptsToUninit p req ∗ Pool (afterAlloc b req)
    | _ => ⌜False⌝

/-- External V4 call spec for `bl memset(dst, c, n)` over `ptsToUninit dst n` (`ccId = 3`). -/
@[expose] def rt24MemsetUninitV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 n] =>
        ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [] =>
        ptsTo dst .full (List.replicate n.toNat (c.truncate 8))
    | _, _ => ⌜False⌝

/-- External V4 call spec for `bl __rust_dealloc(ptr, req, 8)` (`ccId = 3`). -/
@[expose] def rt24DeallocV4Spec {B : Type} (Pool : B → SepProp)
    (Block : BitVec 64 → Nat → SepProp) (afterDealloc : B → Nat → B)
    (b : B) (ptr : BitVec 64) (req : Nat) : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    match args with
    | [.int .w64 p, .int .w64 sz, .int .w64 al] =>
        ⌜p = ptr ∧ sz = BitVec.ofNat 64 req ∧ al = 8#64⌝ ∗
        Block ptr req ∗ ptsToUninit ptr req ∗ Pool b
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [] => Pool (afterDealloc b req)
    | _ => ⌜False⌝

/-- External V4 call spec for disjoint `bl memmove(dst, src, n)` (`ccId = 3`). -/
@[expose] def rt24MemmoveV4Spec (dstBs srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜dstBs.length = n.toNat ∧ srcBs.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo dst .full dstBs ∗ ptsTo src .full srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [] =>
        ptsTo dst .full srcBs ∗ ptsTo src .full srcBs
    | _, _ => ⌜False⌝

/-- Bundled external call memberships in `ext` for `rawTableReserveRehash24Call_l2`. -/
structure Rt24ExtCalls {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (allocOps : RawTableAllocOps B onExit pl) (ext : Arm64EnvCtx) : Prop where
  hashOne : ∀ (k : K) (v : V) (elemPtr : BitVec 64),
    ext.calls 0 1 (rt24HashOneV4Spec entryRep hash hasherPtr HasherEnv k v elemPtr)
  noAllocShim : ext.calls 1 2 rt24NoAllocShimV4Spec
  alloc : ∀ (b : B) (req : Nat), allocOps.CanAlloc b req →
    ext.calls 2 1
      (rt24AllocV4Spec allocOps.Pool allocOps.Block allocOps.ValidAlloc allocOps.afterAlloc b req)
  memset : ext.calls 3 3 rt24MemsetUninitV4Spec
  dealloc : ∀ (b : B) (ptr : BitVec 64) (req : Nat),
    allocOps.ValidAlloc ptr req → allocOps.CanDealloc b req →
    ext.calls 4 3 (rt24DeallocV4Spec allocOps.Pool allocOps.Block allocOps.afterDealloc b ptr req)
  memmove : ∀ (dstBs srcBs : List (BitVec 8)),
    ext.calls 5 3 (rt24MemmoveV4Spec dstBs srcBs)

/-! ## 2. Pure Bit-Manipulation & V5 SIMD Bridges -/

/-- V5's `bvRbit` on 64-bit bitvectors equals `Pure.SwissTable.rbit64`. -/
theorem bvRbit_eq_rbit64 (x : BitVec 64) : bvRbit x = rbit64 x := by
  have hr : rbit64 x = x.reverse := AtomSep.BV.reverseBits_eq_reverse x
  rw [hr]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bvRbit_getLsbD x hj, BitVec.getLsbD_reverse, BitVec.getMsbD]
  simp [hj]

private theorem bvClz_go_eq_clz64_loop (x : BitVec 64) :
    ∀ k : Nat, bvClz.go x k = clz64.loop x k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold bvClz.go clz64.loop
    split
    · rfl
    · exact ih

/-- V5's `bvClz` on 64-bit bitvectors equals `Pure.SwissTable.clz64`. -/
theorem bvClz_eq_clz64 (x : BitVec 64) : bvClz x = clz64 x :=
  bvClz_go_eq_clz64_loop x 64

/-- `leWord64 bs off` is definitionally `AsmCore.word64OfBytesLE bs off`. -/
theorem word64OfBytesLE_eq_leWord64 (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word64OfBytesLE bs off = leWord64 bs off := rfl

/-- V5 `cmlt v.8b, v.8b, #0` (rawId 1034) produces `pureCmltZero8b`. -/
theorem simd_cmlt8b_eq_pure (vn : BitVec 128) :
    Arm64.mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128) =
      pureCmltZero8b vn := rfl

/-- V5 `cmge v.8b, v.8b, #0` (rawId 1160) produces `pureCmgeZero8b`. -/
theorem simd_cmge8b_eq_pure (vn : BitVec 128) :
    Arm64.mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128) =
      pureCmgeZero8b vn := rfl

/-- `Arm64.zipSimdLanes false 8 a b (· ||| ·)` truncated to 64 bits is bitwise OR of low 64 bits. -/
theorem simd_orr8b_truncate64 (a b : BitVec 128) :
    (Arm64.zipSimdLanes false 8 a b (fun x y => x ||| y)).truncate 64 =
      a.truncate 64 ||| b.truncate 64 := by
  rw [AtomSep.zipSimdLanes_false_8]
  dsimp only [List.range, List.range.loop, List.foldl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbyte : ∀ (k : Nat), k < 8 →
      (((a >>> (k * 8) &&& 255#128 ||| b >>> (k * 8) &&& 255#128) &&& 255#128) <<< (k * 8)).getLsbD i =
        if k * 8 ≤ i ∧ i < k * 8 + 8 then (a.getLsbD i || b.getLsbD i) else false := by
    intro k hk
    have h255 : ∀ m : Nat, (255#128 : BitVec 128).getLsbD m = decide (m < 8) := by
      intro m
      by_cases hm : m < 8
      · simp only [hm, decide_true]
        match m, hm with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
      · simp only [hm, decide_false]
        have : 255 < 2 ^ m := by
          have h8 : 2 ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt this]
    simp only [BitVec.getLsbD_shiftLeft, show i < 128 by omega, decide_true, Bool.true_and,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, h255]
    by_cases hge : k * 8 ≤ i
    · by_cases hlt : i < k * 8 + 8
      · have hsub : i - k * 8 < 8 := by omega
        have hadd : k * 8 + (i - k * 8) = i := by omega
        simp [show ¬(i < k * 8) by omega, hge, hlt, hsub, hadd]
      · have hsub : ¬(i - k * 8 < 8) := by omega
        simp [show ¬(i < k * 8) by omega, hge, hlt, hsub]
    · simp [show i < k * 8 by omega, hge]
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or, hbyte 0 (by omega), hbyte 1 (by omega),
    hbyte 2 (by omega), hbyte 3 (by omega), hbyte 4 (by omega), hbyte 5 (by omega),
    hbyte 6 (by omega), hbyte 7 (by omega)]
  have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hq with h | h | h | h | h | h | h | h <;>
    simp [show (i < 8) ↔ i / 8 = 0 by omega,
          show (8 ≤ i ∧ i < 16) ↔ i / 8 = 1 by omega,
          show (16 ≤ i ∧ i < 24) ↔ i / 8 = 2 by omega,
          show (24 ≤ i ∧ i < 32) ↔ i / 8 = 3 by omega,
          show (32 ≤ i ∧ i < 40) ↔ i / 8 = 4 by omega,
          show (40 ≤ i ∧ i < 48) ↔ i / 8 = 5 by omega,
          show (48 ≤ i ∧ i < 56) ↔ i / 8 = 6 by omega,
          show (56 ≤ i) ↔ i / 8 = 7 by omega, h]

/-! ## 3. Address & Offset Arithmetic Helpers (`elemSize = 24`) -/

/-- `ctrl + idx * (-24) - 24 = swissBucketAddr 24 ctrl idx`. -/
theorem bucketAddr24_madd_sub (ctrl : BitVec 64) (idx : Nat) :
    (ctrl + BitVec.ofNat 64 idx * 0xffffffffffffffe8#64) + 0xffffffffffffffe8#64 =
      swissBucketAddr 24 ctrl idx := by
  unfold swissBucketAddr
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.ofNat_mul]
  bv_omega

/-- `ctrl + idx * (-24) - 8 = swissBucketAddr 24 ctrl idx + 16#64`. -/
theorem bucketAddr24_madd_sub8 (ctrl : BitVec 64) (idx : Nat) :
    (ctrl + BitVec.ofNat 64 idx * 0xffffffffffffffe8#64) + 0xfffffffffffffff8#64 =
      swissBucketAddr 24 ctrl idx + 16#64 := by
  unfold swissBucketAddr
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.ofNat_mul]
  bv_omega

/-- `ctrl + idx * (-24) - 16 = swissBucketAddr 24 ctrl idx + 8#64`. -/
theorem bucketAddr24_madd_sub16 (ctrl : BitVec 64) (idx : Nat) :
    (ctrl + BitVec.ofNat 64 idx * 0xffffffffffffffe8#64) + 0xfffffffffffffff0#64 =
      swissBucketAddr 24 ctrl idx + 8#64 := by
  unfold swissBucketAddr
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.ofNat_mul]
  bv_omega

/-- `ctrl + (idx + 1) * (-24) = swissBucketAddr 24 ctrl idx`. -/
theorem bucketAddr24_succ_madd (ctrl : BitVec 64) (idx : Nat) :
    ctrl + BitVec.ofNat 64 (idx + 1) * 0xffffffffffffffe8#64 =
      swissBucketAddr 24 ctrl idx := by
  unfold swissBucketAddr
  rw [BitVec.ofNat_mul]
  bv_omega

/-- `ctrl + (0 - idx * 24) - 24 = swissBucketAddr 24 ctrl idx`. -/
theorem bucketAddr24_mneg_sub (ctrl : BitVec 64) (idx : Nat) :
    ctrl + (0#64 - BitVec.ofNat 64 idx * 24#64) - 24#64 =
      swissBucketAddr 24 ctrl idx := by
  unfold swissBucketAddr
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.ofNat_mul]
  bv_omega

/-- Mirror control-byte write address for `setCtrl`. -/
theorem mirror_write_addr24_eq (ctrl : BitVec 64) (buckets idx : Nat) :
    ctrl + ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (buckets - 1)) + 8#64 =
      ctrl + BitVec.ofNat 64 (mirrorWriteOffset buckets idx) := by
  unfold mirrorWriteOffset groupBeforeOffset
  have h1 : BitVec.ofNat 64 (((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (buckets - 1)).toNat + 8) =
      ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (buckets - 1)) + 8#64 := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
    rfl
  rw [h1]; bv_omega

/-- `h2Tag h = (h >>> 57).truncate 8`. -/
theorem h2Tag_eq_lshr57_trunc8 (h : BitVec 64) :
    (h >>> 57#64).truncate 8 = h2Tag h := by
  unfold h2Tag
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.getLsbD_ushiftRight, hi]

/-- Byte slice update at length-1 equals `List.set`. -/
theorem take_append_singleton_drop_eq_set {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (x : α) :
    xs.take i ++ [x] ++ xs.drop (i + 1) = xs.set i x := by
  apply List.ext_getElem
  · simp; omega
  · intro n hn1 hn2
    have htk : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
    have hlen_lhs : (xs.take i ++ [x] ++ xs.drop (i + 1)).length = xs.length := by
      simp [htk]; omega
    have hn : n < xs.length := hlen_lhs ▸ hn1
    have hassoc : (xs.take i ++ [x] ++ xs.drop (i + 1))[n]'hn1 =
        (xs.take i ++ (x :: xs.drop (i + 1)))[n]'(by simpa [List.append_assoc] using hn1) := by
      congr 1; rw [List.append_assoc, List.singleton_append]
    rw [hassoc]
    by_cases hlt : n < i
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_set_ne (by omega)]
    · by_cases heq : n = i
      · subst heq
        rw [List.getElem_append_right (by omega), List.getElem_set_self]
        simp [htk]
      · rw [List.getElem_append_right (by omega), List.getElem_set_ne (by omega)]
        have hpos : n - (xs.take i).length = (n - i - 1) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega

/-! ## 4. 24-Byte `ptsTo` Split, Join, Move, & Swap Helpers -/

/-- Split a 24-byte `ptsTo` slice into `[0..16)` (`leBytes128`) and `[16..24)` (`ptsToU64`). -/
theorem ptsTo24_split_16_8 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 24) :
    ptsTo p .full bs ⊢
      ptsTo p .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
      ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16) := by
  have h16 : (bs.take 16).length = 16 := by simp [List.length_take, hlen]
  have h8 : (bs.drop 16).length = 8 := by simp [List.length_drop, hlen]
  have hle16 : leBytes128 (AsmCore.word128OfBytesLE bs 0) = bs.take 16 := by
    simpa [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have hle8 : leBytes64 (AsmCore.word64OfBytesLE bs 16) = bs.drop 16 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega)
    simpa [List.take_of_length_le (Nat.le_of_eq h8)] using h
  unfold ptsToU64
  rw [hle16, hle8]
  have hsplit : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  conv => lhs; rw [hsplit]
  rw [ptsTo_append (by omega), h16]
  exact Entails.rfl

/-- Reassemble `leBytes128` at `p` + `ptsToU64` at `p + 16` back into `ptsTo p .full bs`. -/
theorem ptsTo24_join_16_8 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 24) :
    (ptsTo p .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
     ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16)) ⊢
      ptsTo p .full bs := by
  have h16 : (bs.take 16).length = 16 := by simp [List.length_take, hlen]
  have h8 : (bs.drop 16).length = 8 := by simp [List.length_drop, hlen]
  have hle16 : leBytes128 (AsmCore.word128OfBytesLE bs 0) = bs.take 16 := by
    simpa [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have hle8 : leBytes64 (AsmCore.word64OfBytesLE bs 16) = bs.drop 16 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega)
    simpa [List.take_of_length_le (Nat.le_of_eq h8)] using h
  unfold ptsToU64
  rw [hle16, hle8]
  have hsplit : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  conv => rhs; rw [hsplit]
  rw [ptsTo_append (by omega), h16]
  exact Entails.rfl

/-- Split `ptsToUninit p 24` into `ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8`. -/
theorem ptsToUninit24_split_16_8 (p : BitVec 64) :
    ptsToUninit p 24 ⊢ ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 := by
  have h := ptsToUninit_split p 16 8 (by decide)
  rw [show (16 : Nat) + 8 = 24 by decide] at h
  rw [h]
  exact Entails.rfl

/-- Reclaim `ptsTo p .full (leBytes128 v128) ∗ ptsToU64 (p + 16#64) .full v64` into `|==> ptsToUninit p 24`. -/
theorem ptsTo24_16_8_to_uninit (p : BitVec 64) (v128 : BitVec 128) (v64 : BitVec 64) :
    (ptsTo p .full (leBytes128 v128) ∗ ptsToU64 (p + 16#64) .full v64) ⊢ |==> ptsToUninit p 24 := by
  have h1 : ptsTo p .full (leBytes128 v128) ⊢ |==> ptsToUninit p 16 := by
    have hlen : (leBytes128 v128).length = 16 := by simp [leBytes128]
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  have h2 : ptsToU64 (p + 16#64) .full v64 ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    unfold ptsToU64
    have hlen : (leBytes64 v64).length = 8 := by simp [leBytes64]
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  refine Entails.trans (Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)) (bupd_mono ?_)
  have h := ptsToUninit_split p 16 8 (by decide)
  rw [show (16 : Nat) + 8 = 24 by decide] at h
  rw [h]
  exact Entails.rfl

/-- Split a 24-byte `ptsTo` slice into three contiguous `u64` words at `+0`, `+8`, `+16`. -/
theorem ptsTo24_split_8_8_8 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 24) :
    ptsTo p .full bs ⊢
      ptsToU64 p .full (AsmCore.word64OfBytesLE bs 0) ∗
      ptsToU64 (p + 8#64) .full (AsmCore.word64OfBytesLE bs 8) ∗
      ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16) := by
  have h0 : (bs.take 8).length = 8 := by simp [List.length_take, hlen]
  have h1 : ((bs.drop 8).take 8).length = 8 := by simp [List.length_take, List.length_drop, hlen]
  have h2 : (bs.drop 16).length = 8 := by simp [List.length_drop, hlen]
  have heq0 : leBytes64 (AsmCore.word64OfBytesLE bs 0) = bs.take 8 := by
    simpa [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have heq1 : leBytes64 (AsmCore.word64OfBytesLE bs 8) = (bs.drop 8).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 8) (by omega)
  have heq2 : leBytes64 (AsmCore.word64OfBytesLE bs 16) = bs.drop 16 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega)
    simpa [List.take_of_length_le (Nat.le_of_eq h2)] using h
  unfold ptsToU64
  rw [heq0, heq1, heq2]
  have hsplit : bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ bs.drop 16) := by
    have hdrop16 : (bs.drop 8).drop 8 = bs.drop 16 := by rw [List.drop_drop]
    rw [← hdrop16, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  rw [ptsTo_append (by simp [h0, h1, h2]), h0, ptsTo_append (by omega), h1,
    show p + 8#64 + 8#64 = p + 16#64 by bv_omega]
  exact Entails.rfl

/-- Reassemble three contiguous `u64` words at `+0`, `+8`, `+16` back into `ptsTo p .full bs`. -/
theorem ptsTo24_join_8_8_8 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 24) :
    (ptsToU64 p .full (AsmCore.word64OfBytesLE bs 0) ∗
     ptsToU64 (p + 8#64) .full (AsmCore.word64OfBytesLE bs 8) ∗
     ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16)) ⊢
      ptsTo p .full bs := by
  have h0 : (bs.take 8).length = 8 := by simp [List.length_take, hlen]
  have h1 : ((bs.drop 8).take 8).length = 8 := by simp [List.length_take, List.length_drop, hlen]
  have h2 : (bs.drop 16).length = 8 := by simp [List.length_drop, hlen]
  have heq0 : leBytes64 (AsmCore.word64OfBytesLE bs 0) = bs.take 8 := by
    simpa [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have heq1 : leBytes64 (AsmCore.word64OfBytesLE bs 8) = (bs.drop 8).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 8) (by omega)
  have heq2 : leBytes64 (AsmCore.word64OfBytesLE bs 16) = bs.drop 16 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega)
    simpa [List.take_of_length_le (Nat.le_of_eq h2)] using h
  unfold ptsToU64
  rw [heq0, heq1, heq2]
  have hsplit : bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ bs.drop 16) := by
    have hdrop16 : (bs.drop 8).drop 8 = bs.drop 16 := by rw [List.drop_drop]
    rw [← hdrop16, List.take_append_drop, List.take_append_drop]
  conv => rhs; rw [hsplit]
  rw [ptsTo_append (by simp [h0, h1, h2]), h0, ptsTo_append (by omega), h1,
    show p + 8#64 + 8#64 = p + 16#64 by bv_omega]
  exact Entails.rfl

/-! ## 5. Shared Exit Block (`B26 → B50`) -/

/-- Shared normal-exit lemma: `B26` sets `x0 = -1#64` and returns through `B50`, reclaiming the
    four 8-byte slots of `ab 0` into `midAllocaRes`. -/
theorem rt24_b26_exit {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {R : SepProp} (s0 s1 s2 s3 : SepProp)
    (h0 : s0 ⊢ |==> ptsToUninit (ab 0) 8)
    (h1 : s1 ⊢ |==> ptsToUninit (ab 0 + 8#64) 8)
    (h2 : s2 ⊢ |==> ptsToUninit (ab 0 + 16#64) 8)
    (h3 : s3 ⊢ |==> ptsToUninit (ab 0 + 24#64) 8)
    (hpost : R ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    (s0 ∗ s1 ∗ s2 ∗ s3 ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab
        (fun vs => |==> (midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab ∗
          post vs))).wpBlk 26 [] := by
  have hallocas : rawTableReserveRehash24Call_l2.allocas = [{ size := 32, align := 16 }] := by
    decide
  have hrecl : (s0 ∗ s1 ∗ s2 ∗ s3) ⊢
      |==> midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab := by
    have hall : (s0 ∗ s1 ∗ s2 ∗ s3) ⊢
        |==> (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
              ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8) := by
      refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 h3))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
      exact bupd_sepConj _ _
    refine Entails.trans hall (bupd_mono ?_)
    have hsplit32 : ptsToUninit (ab 0) 32 =
        (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
         ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8) := by
      have hA := ptsToUninit_split (ab 0) 8 24 (by decide)
      have hB := ptsToUninit_split (ab 0 + 8#64) 8 16 (by decide)
      have hC := ptsToUninit_split (ab 0 + 16#64) 8 8 (by decide)
      rw [show (8 : Nat) + 24 = 32 by decide] at hA
      rw [show (8 : Nat) + 16 = 24 by decide, show ab 0 + 8#64 + 8#64 = ab 0 + 16#64 by bv_omega] at hB
      rw [show (8 : Nat) + 8 = 16 by decide, show ab 0 + 16#64 + 8#64 = ab 0 + 24#64 by bv_omega] at hC
      rw [hA, hB, hC]
    rw [hallocas, midAllocaRes_singleton, ← hsplit32]
    refine Entails.trans (assert_pure_left (ptsToUninit_va_bound (by decide))) ?_
    refine pure_sepConj_elim_left fun hva => ?_
    change ptsToUninit (ab 0) 32 ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 32 ∗ emp)
    refine pure_sepConj_intro_left (by unfold USER_VA_LIMIT at hva; omega) ?_
    sep_perm
  prog_steps
  dsimp only [mkRt24Ctx, L2.Fact.resolveAlias, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine Entails.trans (by sep_perm : (s0 ∗ s1 ∗ s2 ∗ s3 ∗ R) ⊢ (s0 ∗ s1 ∗ s2 ∗ s3) ∗ R) ?_
  refine Entails.trans (sepConj_mono hrecl (Entails.trans hpost (bupd_intro _))) (bupd_sepConj _ _)

end VerifiedLibraries.RustStd.Collections.Rehash24CallV5

end
