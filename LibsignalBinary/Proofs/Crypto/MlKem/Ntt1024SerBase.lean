/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
public meta import Lean
public meta import ProofLib.Arm64

/-!
# Shared Serialization Memory & Bit-Level Bridges (`Ntt1024SerBase`)

Reusable chunk-prefix memory framing, `512`-byte `ldp` input slicing, polymorphic
`compressChunkVec_flatten_eq_compressAndEncode` (`d ∈ {4, 5, 10, 11}`), and W-register
bit-width collapse lemmas shared by `Ntt1024Ser5`, `Ntt1024Ser11`, and `Ntt1024DecompLoops`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase

open Arm64
open AtomSep (Dfrac SepProp MachineRegs ptsTo ptsTo_append ptsToUninit)
open CryptoGames.MLKEM (Poly Poly16 bytesToPoly16 compressCoeff compressAndEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 PolyVec128 ext_lane16 ext_lane32 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdCmltZero8h simdSqdmulh4s simdTrn1_8h
  lane16_simdAdd8h lane16_simdCmltZero8h lane16_simdTrn1_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonCompress8h lane16_neonCompress8h neonCompressLane16_of_mod
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeChunkVec byteEncodeChunk_eq_append_half byteEncodeChunkVec_eq_append_half
  byteEncode_eq_flatten_chunks
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  word128_readSlice16_eq_polyVec128
)

/-! ## 1. Goal-State Extraction Meta Tactics (`let_goal_rb`, `let_goal_pts`) -/

open Lean Meta Elab Tactic in
elab "let_goal_rb" id:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, rbExpr) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? (ty.getArg! 2) (ty.getArg! 2)
    | throwError "let_goal_rb: no regsOwn in goal"
  let (_, gIntro) ← (← g.define id.getId (mkConst ``MachineRegs) rbExpr).intro1P
  replaceMainGoal [gIntro]

open Lean Meta Elab Tactic in
elab "let_goal_pts" id:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some ptsExpr := (ty.getArg! 2).find? (fun sub => sub.cleanupAnnotations.isAppOfArity ``ptsTo 3)
    | throwError "let_goal_pts: no ptsTo in goal"
  let bsExpr := ptsExpr.cleanupAnnotations.getArg! 2
  let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkRawNatLit 8))
  let (_, gIntro) ← (← g.define id.getId listBv8Ty bsExpr).intro1P
  replaceMainGoal [gIntro]

open Lean Meta Elab Tactic in
elab "unfold_local_lets" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← zetaReduce (← instantiateMVars (← g.getType))
  replaceMainGoal [← g.replaceTargetDefEq t]

/-! ## 2. Chunk-Prefix Output Memory & `512`-Byte `ldp` Input Slicing -/

theorem polyBounded16_imp_compress_bounds {B : Int} {p : Poly16}
    (hB : B < 3329) (hb : PolyBounded16 B p) :
    ∀ i < 256, -3329 ≤ (p.getD i 0#16).toInt ∧ (p.getD i 0#16).toInt < 3329 := by
  intro i hi
  obtain ⟨hlo, hhi⟩ := hb.2 i hi
  exact ⟨by omega, by omega⟩

@[expose] def chunkPrefixBytes (chunks : Nat → List (BitVec 8)) : Nat → List (BitVec 8)
  | 0 => []
  | c + 1 => chunkPrefixBytes chunks c ++ chunks c

@[simp] theorem chunkPrefixBytes_zero (chunks : Nat → List (BitVec 8)) :
    chunkPrefixBytes chunks 0 = [] := rfl

theorem chunkPrefixBytes_succ (chunks : Nat → List (BitVec 8)) (c : Nat) :
    chunkPrefixBytes chunks (c + 1) = chunkPrefixBytes chunks c ++ chunks c := rfl

theorem chunkPrefixBytes_length {stride : Nat} (chunks : Nat → List (BitVec 8))
    (hstride : ∀ j, (chunks j).length = stride) :
    ∀ c : Nat, (chunkPrefixBytes chunks c).length = stride * c
  | 0 => by simp
  | c + 1 => by
    rw [chunkPrefixBytes_succ, List.length_append, chunkPrefixBytes_length chunks hstride c,
        hstride c, Nat.mul_succ]

theorem chunkPrefixBytes_eq_flatten_range (chunks : Nat → List (BitVec 8)) :
    ∀ n : Nat, chunkPrefixBytes chunks n = ((List.range n).map chunks).flatten
  | 0 => rfl
  | n + 1 => by
    rw [chunkPrefixBytes_succ, chunkPrefixBytes_eq_flatten_range chunks n,
        List.range_succ, List.map_append, List.flatten_append]
    simp

theorem ptsTo_chunkPrefixBytes_snoc {stride : Nat} (base : BitVec 64)
    (chunks : Nat → List (BitVec 8)) (hstride : ∀ j, (chunks j).length = stride)
    (c : Nat) (hc : stride * (c + 1) ≤ 2 ^ 64) :
    (ptsTo base .full (chunkPrefixBytes chunks c) ∗
     ptsTo (base + BitVec.ofNat 64 (stride * c)) .full (chunks c)) =
    ptsTo base .full (chunkPrefixBytes chunks (c + 1)) := by
  rw [chunkPrefixBytes_succ]
  have hl1 : (chunkPrefixBytes chunks c).length = stride * c :=
    chunkPrefixBytes_length chunks hstride c
  have hl2 : (chunks c).length = stride := hstride c
  rw [ptsTo_append (by rw [hl1, hl2, ← Nat.mul_succ]; exact hc), hl1]

theorem ptsToUninit_init_chunks (base : BitVec 64) (stride : Nat)
    (chunks : Nat → List (BitVec 8)) (hbnd : stride * 16 ≤ 2 ^ 64) :
    ptsToUninit base (stride * 16) =
      (ptsTo base .full (chunkPrefixBytes chunks 0) ∗ uninitSlots base 0 stride 16) := by
  have h1 : ptsToUninit base (stride * 16) = uninitSlots base 0 stride 16 := by
    simpa [BitVec.add_zero] using ptsToUninit_eq_uninitSlots base 0 stride 16 (by omega)
  rw [h1, chunkPrefixBytes_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]

theorem uninitSlots_step_stride (base : BitVec 64) (stride c : Nat) (hc : c < 16) :
    uninitSlots base (stride * c) stride (16 - c) =
      (ptsToUninit (base + BitVec.ofNat 64 (stride * c)) stride ∗
       uninitSlots base (stride * (c + 1)) stride (16 - (c + 1))) := by
  rw [show 16 - c = (16 - (c + 1)) + 1 by omega]
  dsimp only [uninitSlots]
  rw [Nat.mul_succ]

theorem ptsTo_focus_slice32 (inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hbs : bs.length = 512) (c : Nat) (hc : c < 16) :
    ptsTo inPtr dq bs =
      (ptsTo inPtr dq (bs.take (32 * c)) ∗
       ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) dq (AtomSep.Pure.readSlice bs (32 * c) 32) ∗
       ptsTo (inPtr + BitVec.ofNat 64 (32 * (c + 1))) dq (bs.drop (32 * (c + 1)))) := by
  have hbs_eq : bs =
      (bs.take (32 * c) ++ AtomSep.Pure.readSlice bs (32 * c) 32) ++ bs.drop (32 * (c + 1)) := by
    dsimp only [AtomSep.Pure.readSlice]
    have h1 : (bs.take (32 * (c + 1))).take (32 * c) = bs.take (32 * c) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (bs.take (32 * (c + 1))).drop (32 * c) = (bs.drop (32 * c)).take 32 := by
      rw [List.drop_take, show 32 * (c + 1) - 32 * c = 32 by omega]
    calc bs
        = bs.take (32 * (c + 1)) ++ bs.drop (32 * (c + 1)) := (List.take_append_drop _ bs).symm
      _ = ((bs.take (32 * (c + 1))).take (32 * c) ++ (bs.take (32 * (c + 1))).drop (32 * c)) ++
            bs.drop (32 * (c + 1)) := by rw [List.take_append_drop (32 * c)]
      _ = (bs.take (32 * c) ++ (bs.drop (32 * c)).take 32) ++ bs.drop (32 * (c + 1)) := by
            rw [h1, h2]
  have hl1 : (bs.take (32 * c)).length = 32 * c := by rw [List.length_take]; omega
  have hl2 : (AtomSep.Pure.readSlice bs (32 * c) 32).length = 32 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hl3 : (bs.drop (32 * (c + 1))).length = 512 - 32 * (c + 1) := by
    rw [List.length_drop]; omega
  nth_rw 1 [hbs_eq]
  rw [ptsTo_append (by rw [List.length_append, hl1, hl2, hl3]; omega),
      ptsTo_append (by rw [hl1, hl2]; omega)]
  simp only [List.length_append, hl1, hl2, show 32 * c + 32 = 32 * (c + 1) by omega]
  sep_perm

theorem word128_readSlice32_lo {bs : List (BitVec 8)} (hbs : bs.length = 512)
    (c : Nat) (hc : c < 16) :
    Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs (32 * c) 32) 0 =
      PolyVec128 (bytesToPoly16 bs) ⟨2 * c, by omega⟩ := by
  rw [← word128_readSlice16_eq_polyVec128 hbs ⟨2 * c, by omega⟩]
  dsimp only
  apply AtomSep.Pure.eq_of_lane8_eq; intro k hk
  have hl32 : (AtomSep.Pure.readSlice bs (32 * c) 32).length = 32 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hl16 : (AtomSep.Pure.readSlice bs (16 * (2 * c)) 16).length = 16 :=
    AtomSep.Pure.readSlice_length (by omega)
  rw [← AtomSep.Pure.getD_leBytes128 _ k, ← AtomSep.Pure.getD_leBytes128 _ k,
      AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by omega)]
  simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk,
        List.getElem?_drop, show 16 * (2 * c) = 32 * c by omega, show k < 32 by omega]

theorem word128_readSlice32_hi {bs : List (BitVec 8)} (hbs : bs.length = 512)
    (c : Nat) (hc : c < 16) :
    Arm64.word128OfBytesLE (AtomSep.Pure.readSlice bs (32 * c) 32) 16 =
      PolyVec128 (bytesToPoly16 bs) ⟨2 * c + 1, by omega⟩ := by
  rw [← word128_readSlice16_eq_polyVec128 hbs ⟨2 * c + 1, by omega⟩]
  dsimp only
  apply AtomSep.Pure.eq_of_lane8_eq; intro k hk
  have hl32 : (AtomSep.Pure.readSlice bs (32 * c) 32).length = 32 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hl16 : (AtomSep.Pure.readSlice bs (16 * (2 * c + 1)) 16).length = 16 :=
    AtomSep.Pure.readSlice_length (by omega)
  rw [← AtomSep.Pure.getD_leBytes128 _ k, ← AtomSep.Pure.getD_leBytes128 _ k,
      AtomSep.Pure.leBytes128_word128OfBytesLE (off := 16) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by omega)]
  simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk,
        List.getElem?_drop, show 16 + k < 32 by omega,
        show 32 * c + (16 + k) = 16 * (2 * c + 1) + k by omega]

private theorem array_map_getD_nat (f : Array Nat) (g : Nat → Nat) (idx : Nat)
    (hidx : idx < f.size) : (f.map g).getD idx 0 = g (f.getD idx 0) := by
  simp [Array.getD, hidx]

theorem compressChunkVec_flatten_eq_compressAndEncode {d : Nat}
    (hd : d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11)
    {inBytes : List (BitVec 8)} {f : Poly}
    (hf : f.size = 256)
    (hbnd : ∀ i < 256,
      -3329 ≤ ((bytesToPoly16 inBytes).getD i 0#16).toInt ∧
      ((bytesToPoly16 inBytes).getD i 0#16).toInt < 3329)
    (hrep : PolyRepresents (bytesToPoly16 inBytes) f) :
    chunkPrefixBytes
      (fun c =>
        byteEncodeChunkVec d
          (neonCompress8h d (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * (c % 16), by omega⟩))
          (neonCompress8h d (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * (c % 16) + 1, by omega⟩)))
      16 = compressAndEncode d f := by
  have hd1 : 1 ≤ d := by rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hd16 : d ≤ 16 := by rcases hd with rfl | rfl | rfl | rfl <;> omega
  rw [chunkPrefixBytes_eq_flatten_range, compressAndEncode,
      byteEncode_eq_flatten_chunks d hd16 (f.map (compressCoeff d))]
  congr 1
  apply List.map_congr_left
  intro c hc_mem
  have hc : c < 16 := List.mem_range.mp hc_mem
  simp only [Nat.mod_eq_of_lt hc]
  rw [byteEncodeChunkVec_eq_append_half, byteEncodeChunk_eq_append_half]
  have h0 : lane16 (neonCompress8h d (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * c, by omega⟩)) =
      fun j : Fin 8 => BitVec.ofNat 16 ((f.map (compressCoeff d)).getD (16 * c + j.val) 0) := by
    funext j
    have hidx : 16 * c + j.val < 256 := by omega
    rw [lane16_neonCompress8h hd1 hd16, lane16_polyVec128]
    dsimp only
    rw [show 8 * (2 * c) + j.val = 16 * c + j.val by omega,
        array_map_getD_nat f (compressCoeff d) (16 * c + j.val) (by omega),
        ← neonCompressLane16_of_mod hd (hbnd _ hidx).1 (hbnd _ hidx).2 (hrep.2 _ hidx),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 : lane16 (neonCompress8h d (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * c + 1, by omega⟩)) =
      fun j : Fin 8 => BitVec.ofNat 16 ((f.map (compressCoeff d)).getD (16 * c + (8 + j.val)) 0) := by
    funext j
    have hidx : 16 * c + (8 + j.val) < 256 := by omega
    rw [lane16_neonCompress8h hd1 hd16, lane16_polyVec128]
    dsimp only
    rw [show 8 * (2 * c + 1) + j.val = 16 * c + (8 + j.val) by omega,
        array_map_getD_nat f (compressCoeff d) (16 * c + (8 + j.val)) (by omega),
        ← neonCompressLane16_of_mod hd (hbnd _ hidx).1 (hbnd _ hidx).2 (hrep.2 _ hidx),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h0, h1]

/-! ## 3. Shared Lane-Extraction & W-Register Bit-Width Collapse Lemmas -/

theorem lane32_and_local (a b : BitVec 128) (j : Fin 4) :
    lane32 (a &&& b) j = lane32 a j &&& lane32 b j := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane32, hk]

theorem getSimdLane16_eq_zext (v : BitVec 128) (idx : Nat) (hidx : idx < 8) :
    getSimdLane v 16 idx = (lane16 v ⟨idx, hidx⟩).zeroExtend 128 := by
  dsimp only [getSimdLane]
  rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
  exact Ntt1024Base.shr_and16_eq_zext v ⟨idx, hidx⟩

theorem umov16_eq_zext64 (v : BitVec 128) (idx : Nat) (hidx : idx < 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.truncate 64 (getSimdLane v 16 idx))) =
      (lane16 v ⟨idx, hidx⟩).zeroExtend 64 := by
  rw [getSimdLane16_eq_zext v idx hidx]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases hb16 : b < 16
  · simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hb, hb16]
  · simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hb]

theorem trunc64_zext128_16 (x : BitVec 16) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 x) = BitVec.zeroExtend 64 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hi]

theorem trunc32_zext64_32 (y : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 y) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hi]

theorem trunc8_zext64_32 (y : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 y) = BitVec.truncate 8 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hi]

theorem trunc32_zext64_16 (x : BitVec 16) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = BitVec.zeroExtend 32 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hi]

theorem trunc16_zext64_32 (y : BitVec 32) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 y) = BitVec.truncate 16 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hi]

theorem trunc8_zext64_16 (x : BitVec 16) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hi]

theorem ext16b_self_8_eq (v : BitVec 128) :
    BitVec.truncate 128 ((v ++ v) >>> 64) = (v >>> 64) ||| (v <<< 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft]
  by_cases h64 : i < 64
  · simp [hi, h64, show 64 + i < 128 by omega]
  · rw [BitVec.getLsbD_of_ge v (64 + i) (by omega), show 64 + i - 128 = i - 64 by omega]
    simp [hi, h64, show ¬ (64 + i < 128) by omega]

theorem atomsep_cmltZero8h_eq (vn : BitVec 128) :
    mapSimdLanes true 16 vn
      (fun a => if a.getLsbD 15 = true then 65535#128 else 0#128) =
      simdCmltZero8h vn := by
  apply ext_lane16; intro i
  rw [Ntt1024Base.lane16_mapSimdLanes, lane16_simdCmltZero8h]
  set x := lane16 vn i
  have hmsb : (x.zeroExtend 128).getLsbD 15 = decide (x.toInt < 0) := by
    have h1 : (x.zeroExtend 128).getLsbD 15 = x.msb := by
      simp [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend]
    rw [h1, BitVec.msb_eq_toInt]
  by_cases hlt : x.toInt < 0
  · have hm : (x.zeroExtend 128).getLsbD 15 = true := by simpa [hlt] using hmsb
    rw [hm]; simp [hlt]
  · have hm : (x.zeroExtend 128).getLsbD 15 = false := by simpa [hlt] using hmsb
    rw [hm]; simp [hlt]

theorem atomsep_add8h_eq (vn vm : BitVec 128) :
    zipSimdLanes true 16 vn vm (fun a b => a + b) = simdAdd8h vn vm := by
  apply ext_lane16; intro i
  rw [Ntt1024Base.lane16_zipSimdLanes, lane16_simdAdd8h]
  apply BitVec.eq_of_toNat_eq
  have := (lane16 vn i).isLt; have := (lane16 vm i).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]; omega

theorem atomsep_add4s_eq (vn vm : BitVec 128) :
    zipSimdLanes true 32 vn vm (fun a b => a + b) = Ntt1024Base.simdAdd4s vn vm := by
  apply ext_lane32; intro i
  rw [Ntt1024Base.lane32_zipSimdLanes, Ntt1024Base.lane32_simdAdd4s]
  apply BitVec.eq_of_toNat_eq
  have := (lane32 vn i).isLt; have := (lane32 vm i).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]; omega

theorem atomsep_shl4s_eq (vn : BitVec 128) (sh : Nat) (hsh : sh < 32) :
    mapSimdLanes true 32 vn (fun lane => lane <<< sh) = Ntt1024Base.simdShl4s vn sh := by
  apply ext_lane32; intro i
  rw [Ntt1024Base.lane32_mapSimdLanes, Ntt1024Base.lane32_simdShl4s]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases hks : k < sh
  · simp [hk, hks]
  · simp [BitVec.zeroExtend, hk, hks, show k < 128 by omega, show k - sh < 128 by omega]

theorem atomsep_ushr4s_eq (vn : BitVec 128) (sh : Nat) (hsh : sh < 32) :
    mapSimdLanes true 32 vn (fun lane => lane >>> sh) = Ntt1024Base.simdUshr4s vn sh := by
  apply ext_lane32; intro i
  rw [Ntt1024Base.lane32_mapSimdLanes, Ntt1024Base.lane32_simdUshr4s]
  apply BitVec.eq_of_getElem_eq; intro k hk
  simp [BitVec.zeroExtend, show sh + k < 128 by omega]

theorem atomsep_sqdmulh4s_eq (vn vm : BitVec 128) :
    AtomSep.Pure.simdSqdmulh32 vn vm = simdSqdmulh4s vn vm := by
  let s0 : AtomSep.SimdRegs := ⟨vn, vm, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128⟩
  let rb : MachineRegs := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    ⟨false, false, false, false⟩, 0#32, s0⟩
  have h := Ntt1024Base.evalPure_simdSqdmulh4s 0#64 1#5 0#5 2#5 rb
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?] at h
  simp (config := { decide := true }) only [↓reduceIte] at h
  rw [AtomSep.evalSimdThreeSameExt_sqdmulh_4s] at h
  exact congrArg (fun x => x.2.simd.v2) (Option.some.inj h)

theorem atomsep_trn1_8h_eq (vn vm : BitVec 128) :
    AtomSep.evalSimdPermuteVal true 1#2 2#3 vn vm = simdTrn1_8h vn vm := by
  rw [AtomSep.evalSimdPermuteVal_trn1_8h]
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_trn1 _ _ hi, Ntt1024Base.pure_lane16_eq (simdTrn1_8h _ _) ⟨i, hi⟩,
      lane16_simdTrn1_8h]
  by_cases hev : i % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    rw [Ntt1024Base.pure_lane16_eq vn ⟨i, hi⟩]
    exact congrArg (lane16 vn) (Fin.ext (by dsimp only; omega))
  · simp only [hev, beq_iff_eq, ↓reduceIte]
    rw [Ntt1024Base.pure_lane16_eq vm ⟨i - 1, by omega⟩]
    exact congrArg (lane16 vm) (Fin.ext (by dsimp only; omega))

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
