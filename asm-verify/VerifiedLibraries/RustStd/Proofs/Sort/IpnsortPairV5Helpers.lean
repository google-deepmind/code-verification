/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairAtoms
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared ProofLib V5 Helpers for Pair `VerifiedLibraries.RustStd.Proofs.Sort`

Provides reusable V5 proof infrastructure shared across all 10 pair-sort proof modules
(`(u32, u32)` and `(u32, usize)`):

1. `abiCallOk_of_false_pre` and `progArchN` `V4ArchSysFrame` / `BufRawSound` instances.
2. Pointer-offset, shift, bitfield-insert, and 64/128-bit little-endian bridge helpers
   (`ofNat64_add_ofNat`, `ofNat64_sub_ofNat`, `ptr_add_add`, `bv64_shl{,1,3,4}`, `bv64_shr`,
   `bv64_ne`, `bvInsertBits64_1_62_ofNat`, `bvClz64_eq_countLeadingZeros`,
   `leBytes64_bvInsertBits_32`).
3. Raw byte-buffer `BufCell.read`/`BufCell.write` lemmas (`bufCell_read_raw_w{32,64,128}`,
   `bufCell_write_raw_w{32,64,128}`, `bufCell_write_uninit_w128`, `val_encodeLE_w128`,
   `updateBytes_eq_writeSlice`), plus 4-way/8-way 16-byte `ptsToUninit`/`ptsTo` split/merge
   lemmas (`ptsToUninit_split{4,8}`, `ptsTo_merge{4,8}`).
4. Fuel-free generic heapsort `BufReaches` driver (`heapsort_buf_driver_ok`).

Imported **privately** by the pair-sort proof modules so `ProofLib.Arm64.V5` stays out of
downstream callers' public `.olean` cones.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure

/-! ## 1. Vacuous-Precondition Helper & `progArchN` Instances -/

theorem abiCallOk_of_false_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec}
    (hf : ∀ rb, spec.pre rb ⊢ ⌜False⌝) : AbiCallOk onExit entry ctx spec :=
  AbiCallOk.def_iff.mpr fun rb R _ _ => by
    have h1 : ctx ∗ regsOwn rb ∗ StackBelow rb.sp R ∗ spec.pre rb ⊢
        ⌜False⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp R) :=
      Entails.trans
        (sepConj_mono (.refl _) (sepConj_mono (.refl _) (sepConj_mono (.refl _) (hf rb))))
        (by sep_perm)
    exact Reaches.mono_pre h1 (Reaches.pure_left False.elim)

instance instV4ArchSysFrameProgArchN {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) (d : Nat)
    [HasSyscallFrame A .erased] :
    V4ArchSysFrame (progArchN A .erased P ext cfg onExit d) := by
  have h := instV4ArchSysFrameProgArch A P ext cfg onExit
  cases h; constructor <;> assumption

instance instBufRawSoundEmptyProgArchN {Prop_ : Type} {A : V4Arch Prop_}
    {lm : LeakModel} {P : MidProg} {ext : A.EnvCtx} {cfg cfg' : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop} {d : Nat}
    [hRaw : BufRawSound BufRawSem.empty A cfg'] :
    BufRawSound BufRawSem.empty (progArchN A lm P ext cfg onExit d) cfg' := by
  cases hRaw; constructor <;> assumption

/-! ## 2. Pointer, Shift, Bitfield, & Encode/Decode Helpers -/

theorem ofNat64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem ofNat64_sub_ofNat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hadd := ofNat64_add_ofNat (a - b) b
  rw [Nat.sub_add_cancel h] at hadd
  rw [← hadd]
  bv_omega

theorem ptr_add_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ofNat64_add_ofNat]

theorem bv64_shl (s k : Nat) : BitVec.ofNat 64 k <<< s = BitVec.ofNat 64 (2 ^ s * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

theorem bv64_shl1 (k : Nat) : BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := bv64_shl 1 k
theorem bv64_shl3 (k : Nat) : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := bv64_shl 3 k
theorem bv64_shl4 (k : Nat) : BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (16 * k) := bv64_shl 4 k

theorem bv64_shr {s k : Nat} (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k >>> s = BitVec.ofNat 64 (k / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hk)]

theorem bv64_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun heq => by
  have := congrArg BitVec.toNat heq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

theorem bvInsertBits64_1_62_ofNat {k : Nat} (hk : k < 2 ^ 62) :
    ProofLib.V4.bvInsertBits 1 62 1#64 (BitVec.ofNat 64 k) = BitVec.ofNat 64 (2 * k + 1) := by
  unfold ProofLib.V4.bvInsertBits
  dsimp only
  have hm : BitVec.ofNat 64 (2 ^ 62 - 1) = BitVec.allOnes 64 >>> (64 - 62) := by decide
  rw [hm]
  exact bv64_bfi_two_mul_add_one hk

theorem bvClz64_eq_countLeadingZeros (x : BitVec 64) :
    ProofLib.V4.bvClz x = Arm64.countLeadingZeros x := by
  have hgo : ∀ k, ProofLib.V4.bvClz.go x k = AsmCore.countLeadingZeros.loop x k := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih => simp only [ProofLib.V4.bvClz.go, AsmCore.countLeadingZeros.loop, ih]
  exact hgo 64

theorem leBytes64_bvInsertBits_32 (lo hi : BitVec 32) :
    Arm64.leBytes64 (ProofLib.V4.bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64)) =
      Arm64.leBytes32 lo ++ Arm64.leBytes32 hi := by
  have hbits : ProofLib.V4.bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64) =
      hi ++ lo := by
    unfold ProofLib.V4.bvInsertBits
    dsimp only
    have hm1 : (BitVec.ofNat 64 (2 ^ 32 - 1) <<< 32) = 0xffffffff00000000#64 := by decide
    have hm2 : BitVec.ofNat 64 (2 ^ 32 - 1) = 0x00000000ffffffff#64 := by decide
    rw [hm1, hm2]
    apply BitVec.eq_of_getLsbD_eq
    intro i hlt
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, hlt, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · have hc1 : (0xffffffff00000000#64).getLsbD i = false := by
        have : ∀ j : Fin 32, (0xffffffff00000000#64).getLsbD j.val = false := by decide
        exact this ⟨i, h32⟩
      simp [h32, hc1]
    · have hc1 : (0xffffffff00000000#64).getLsbD i = true := by
        have : ∀ j : Fin 32, (0xffffffff00000000#64).getLsbD (j.val + 32) = true := by decide
        simpa [show i - 32 + 32 = i by omega] using this ⟨i - 32, by omega⟩
      have hc2 : (0x00000000ffffffff#64).getLsbD (i - 32) = true := by
        have : ∀ j : Fin 32, (0x00000000ffffffff#64).getLsbD j.val = true := by decide
        exact this ⟨i - 32, by omega⟩
      simp [h32, hc1, hc2, show i - 32 < 32 by omega, show i - 32 < 64 by omega]
  rw [hbits]
  apply List.ext_getElem (by simp)
  intro idx hidx _
  simp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append]
  have hidx8 : idx < 8 := by simpa [Arm64.leBytes64] using hidx
  have hex : ∀ k < 4, (hi ++ lo).extractLsb' (8 * k) 8 = lo.extractLsb' (8 * k) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show 8 * k + j < 32 by omega,
      ↓reduceIte]
  have hexHi : ∀ k < 4, (hi ++ lo).extractLsb' (32 + 8 * k) 8 = hi.extractLsb' (8 * k) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬ (32 + 8 * k + j < 32) by omega, ↓reduceIte,
      show 32 + 8 * k + j - 32 = 8 * k + j by omega]
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | idx
  · simpa using hex 0 (by omega)
  · simpa using hex 1 (by omega)
  · simpa using hex 2 (by omega)
  · simpa using hex 3 (by omega)
  · simpa using hexHi 0 (by omega)
  · simpa using hexHi 1 (by omega)
  · simpa using hexHi 2 (by omega)
  · simpa using hexHi 3 (by omega)
  · omega

theorem val_encodeLE_w128 (x : BitVec 128) :
    Val.encodeLE .w128 (.v128 x) = Arm64.leBytes128 x :=
  ProofLib.V4.Tactics.val_encodeLE_w128 x

theorem val_decodeLE_w128_leBytes128 (v : BitVec 128) :
    Val.decodeLE .w128 (Arm64.leBytes128 v) = .v128 v := by
  unfold Val.decodeLE
  dsimp only
  congr 1
  exact AtomSep.Pure.word128OfBytesLE_leBytes128 v

theorem updateBytes_eq_writeSlice (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) :
    updateBytes bs off patch = writeSlice bs off patch := rfl

/-! ## 3. Raw Byte-Buffer `BufCell` Read/Write & 16-Byte Split/Merge Helpers -/

theorem bufCell_read_raw_w32 (base addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {off : Nat} (hAddr : addr = base + BitVec.ofNat 64 off)
    (hFit : off + 4 ≤ bs.length) (hBound : bs.length ≤ 2 ^ 64) :
    (BufCell.init base dq bs).read addr .w32 =
      some (.int .w32 (AsmCore.word32OfBytesLE bs off)) := by
  subst hAddr
  unfold BufCell.read
  have hoff : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
    have heq : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hoff, MemW.bytes]
  have hcond : bs.length ≤ 2 ^ 64 ∧ off + 4 ≤ bs.length := ⟨hBound, hFit⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [drop_take_eq_readSlice, ← leBytes32_word32OfBytesLE_eq_readSlice hFit,
    val_decodeLE_w32_leBytes32]

theorem bufCell_read_raw_w64 (base addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {off : Nat} (hAddr : addr = base + BitVec.ofNat 64 off)
    (hFit : off + 8 ≤ bs.length) (hBound : bs.length ≤ 2 ^ 64) :
    (BufCell.init base dq bs).read addr .w64 =
      some (.int .w64 (AsmCore.word64OfBytesLE bs off)) := by
  subst hAddr
  unfold BufCell.read
  have hoff : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
    have heq : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hoff, MemW.bytes]
  have hcond : bs.length ≤ 2 ^ 64 ∧ off + 8 ≤ bs.length := ⟨hBound, hFit⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [drop_take_eq_readSlice, ← leBytes64_word64OfBytesLE_eq_readSlice hFit,
    val_decodeLE_w64_leBytes64]

theorem bufCell_read_raw_w128 (base addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {off : Nat} (hAddr : addr = base + BitVec.ofNat 64 off)
    (hFit : off + 16 ≤ bs.length) (hBound : bs.length ≤ 2 ^ 64) :
    (BufCell.init base dq bs).read addr .w128 =
      some (.v128 (AsmCore.word128OfBytesLE bs off)) := by
  subst hAddr
  unfold BufCell.read
  have hoff : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
    have heq : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hoff, MemW.bytes]
  have hcond : bs.length ≤ 2 ^ 64 ∧ off + 16 ≤ bs.length := ⟨hBound, hFit⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [drop_take_eq_readSlice, ← leBytes128_word128OfBytesLE_eq_readSlice hFit,
    val_decodeLE_w128_leBytes128]

theorem bufCell_write_raw_w32 (base addr : BitVec 64) (bs : List (BitVec 8))
    {off : Nat} (v : BitVec 32) (hAddr : addr = base + BitVec.ofNat 64 off)
    (hFit : off + 4 ≤ bs.length) (hBound : bs.length ≤ 2 ^ 64) :
    (BufCell.init base .full bs).write addr .w32 (.int .w32 v) =
      some [BufCell.init base .full (writeSlice bs off (AsmCore.leBytes32 v))] := by
  subst hAddr
  unfold BufCell.write
  have hoff : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
    have heq : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hoff, MemW.bytes]
  have hcond : bs.length ≤ 2 ^ 64 ∧ off + 4 ≤ bs.length := ⟨hBound, hFit⟩
  simp only [hcond, and_self, ↓reduceIte, val_encodeLE_w32, updateBytes_eq_writeSlice]

theorem bufCell_write_raw_w64 (base addr : BitVec 64) (bs : List (BitVec 8))
    {off : Nat} (v : BitVec 64) (hAddr : addr = base + BitVec.ofNat 64 off)
    (hFit : off + 8 ≤ bs.length) (hBound : bs.length ≤ 2 ^ 64) :
    (BufCell.init base .full bs).write addr .w64 (.int .w64 v) =
      some [BufCell.init base .full (writeSlice bs off (AsmCore.leBytes64 v))] := by
  subst hAddr
  unfold BufCell.write
  have hoff : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
    have heq : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hoff, MemW.bytes]
  have hcond : bs.length ≤ 2 ^ 64 ∧ off + 8 ≤ bs.length := ⟨hBound, hFit⟩
  simp only [hcond, and_self, ↓reduceIte, val_encodeLE_w64, updateBytes_eq_writeSlice]

theorem bufCell_write_raw_w128 (base addr : BitVec 64) (bs : List (BitVec 8))
    {off : Nat} (v : BitVec 128) (hAddr : addr = base + BitVec.ofNat 64 off)
    (hFit : off + 16 ≤ bs.length) (hBound : bs.length ≤ 2 ^ 64) :
    (BufCell.init base .full bs).write addr .w128 (.v128 v) =
      some [BufCell.init base .full (writeSlice bs off (AsmCore.leBytes128 v))] := by
  subst hAddr
  unfold BufCell.write
  have hoff : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
    have heq : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hoff, MemW.bytes]
  have hcond : bs.length ≤ 2 ^ 64 ∧ off + 16 ≤ bs.length := ⟨hBound, hFit⟩
  simp only [hcond, and_self, ↓reduceIte, val_encodeLE_w128, updateBytes_eq_writeSlice]

theorem bufCell_write_uninit_w128 (base : BitVec 64) (v : BitVec 128) :
    (BufCell.uninit base 16).write base .w128 (.v128 v) =
      some [BufCell.init base .full (AsmCore.leBytes128 v)] := by
  unfold BufCell.write
  simp [BitVec.sub_self, MemW.bytes, val_encodeLE_w128]

theorem ptsToUninit_split4 (dst : BitVec 64) :
    ptsToUninit dst 64 =
      (ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 16 ∗
       ptsToUninit (dst + 32#64) 16 ∗ ptsToUninit (dst + 48#64) 16) := by
  have h1 : ptsToUninit dst 64 = (ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 48) := by
    simpa using ptsToUninit_add (addr := dst) (m := 16) (n := 48) (by omega)
  have h2 : ptsToUninit (dst + 16#64) 48 =
      (ptsToUninit (dst + 16#64) 16 ∗ ptsToUninit (dst + 32#64) 32) := by
    simpa [ptr_add_add] using ptsToUninit_add (addr := dst + 16#64) (m := 16) (n := 32) (by omega)
  have h3 : ptsToUninit (dst + 32#64) 32 =
      (ptsToUninit (dst + 32#64) 16 ∗ ptsToUninit (dst + 48#64) 16) := by
    simpa [ptr_add_add] using ptsToUninit_add (addr := dst + 32#64) (m := 16) (n := 16) (by omega)
  rw [h1, h2, h3]

theorem ptsToUninit_split8 (dst : BitVec 64) :
    ptsToUninit dst 128 =
      (ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 16 ∗
       ptsToUninit (dst + 32#64) 16 ∗ ptsToUninit (dst + 48#64) 16 ∗
       ptsToUninit (dst + 64#64) 16 ∗ ptsToUninit (dst + 80#64) 16 ∗
       ptsToUninit (dst + 96#64) 16 ∗ ptsToUninit (dst + 112#64) 16) := by
  have h0 : ptsToUninit dst 128 = (ptsToUninit dst 64 ∗ ptsToUninit (dst + 64#64) 64) := by
    simpa using ptsToUninit_add (addr := dst) (n := 64) (m := 64) (by omega)
  rw [h0, ptsToUninit_split4 dst, ptsToUninit_split4 (dst + 64#64)]
  simp only [ptr_add_add, sepConj_assoc]

theorem ptsTo_merge4 (dst : BitVec 64) {c0 c1 c2 c3 : List (BitVec 8)}
    (h0 : c0.length = 16) (h1 : c1.length = 16) (h2 : c2.length = 16) (h3 : c3.length = 16) :
    (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1 ∗
     ptsTo (dst + 32#64) .full c2 ∗ ptsTo (dst + 48#64) .full c3) =
      ptsTo dst .full (c0 ++ c1 ++ c2 ++ c3) := by
  have m1 : ptsTo dst .full (c0 ++ c1) = (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1) := by
    simpa [h0] using ptsTo_append (addr := dst) (dq := .full) (bs1 := c0) (bs2 := c1) (by omega)
  have m2 : ptsTo dst .full (c0 ++ c1 ++ c2) =
      (ptsTo dst .full (c0 ++ c1) ∗ ptsTo (dst + 32#64) .full c2) := by
    simpa [h0, h1] using
      ptsTo_append (addr := dst) (dq := .full) (bs1 := c0 ++ c1) (bs2 := c2) (by simp [h0, h1, h2])
  have m3 : ptsTo dst .full (c0 ++ c1 ++ c2 ++ c3) =
      (ptsTo dst .full (c0 ++ c1 ++ c2) ∗ ptsTo (dst + 48#64) .full c3) := by
    simpa [h0, h1, h2] using
      ptsTo_append (addr := dst) (dq := .full) (bs1 := c0 ++ c1 ++ c2) (bs2 := c3)
        (by simp [h0, h1, h2, h3])
  rw [m3, m2, m1]; simp only [sepConj_assoc]

theorem ptsTo_merge8 (dst : BitVec 64) {u0 u1 u2 u3 d0 d1 d2 d3 : List (BitVec 8)}
    (hu0 : u0.length = 16) (hu1 : u1.length = 16) (hu2 : u2.length = 16) (hu3 : u3.length = 16)
    (hd0 : d0.length = 16) (hd1 : d1.length = 16) (hd2 : d2.length = 16) (hd3 : d3.length = 16) :
    (ptsTo dst .full u0 ∗ ptsTo (dst + 16#64) .full u1 ∗
     ptsTo (dst + 32#64) .full u2 ∗ ptsTo (dst + 48#64) .full u3 ∗
     ptsTo (dst + 64#64) .full d0 ∗ ptsTo (dst + 80#64) .full d1 ∗
     ptsTo (dst + 96#64) .full d2 ∗ ptsTo (dst + 112#64) .full d3) =
      ptsTo dst .full (u0 ++ u1 ++ u2 ++ u3 ++ d0 ++ d1 ++ d2 ++ d3) := by
  have mL := ptsTo_merge4 dst hu0 hu1 hu2 hu3
  have mR : (ptsTo (dst + 64#64) .full d0 ∗ ptsTo (dst + 80#64) .full d1 ∗
      ptsTo (dst + 96#64) .full d2 ∗ ptsTo (dst + 112#64) .full d3) =
      ptsTo (dst + 64#64) .full (d0 ++ d1 ++ d2 ++ d3) := by
    simpa [ptr_add_add] using ptsTo_merge4 (dst + 64#64) hd0 hd1 hd2 hd3
  have mAll : ptsTo dst .full ((u0 ++ u1 ++ u2 ++ u3) ++ (d0 ++ d1 ++ d2 ++ d3)) =
      (ptsTo dst .full (u0 ++ u1 ++ u2 ++ u3) ∗ ptsTo (dst + 64#64) .full (d0 ++ d1 ++ d2 ++ d3)) := by
    simpa [hu0, hu1, hu2, hu3] using
      ptsTo_append (addr := dst) (dq := .full) (bs1 := u0 ++ u1 ++ u2 ++ u3)
        (bs2 := d0 ++ d1 ++ d2 ++ d3) (by simp [hu0, hu1, hu2, hu3, hd0, hd1, hd2, hd3])
  have hassoc : (u0 ++ u1 ++ u2 ++ u3) ++ (d0 ++ d1 ++ d2 ++ d3) =
      u0 ++ u1 ++ u2 ++ u3 ++ d0 ++ d1 ++ d2 ++ d3 := by
    simp [List.append_assoc]
  rw [← hassoc, mAll, ← mL, ← mR]; simp only [sepConj_assoc]

/-! ## 4. Generic Fuel-Free Heapsort `BufReaches` Driver -/

/-- Generic fuel-free induction driver for Rust 1.98.1 `heapsort` loops over a raw byte buffer
    of `n` elements of stride `s`. -/
theorem heapsort_buf_driver_ok {α : Type} (ord : SortOrder α) (s n : Nat) (bsInit : List (BitVec 8))
    (decode : List (BitVec 8) → List α) (decodeAt : List (BitVec 8) → Nat → α)
    (hlenInit : bsInit.length = s * n)
    (hdec_len : ∀ bs, bs.length = s * n → (decode bs).length = n)
    (hdec_get : ∀ bs k (hk : k < n) (hb : bs.length = s * n),
      (decode bs)[k]'(by rw [hdec_len bs hb]; exact hk) = decodeAt bs k)
    (hswap_len : ∀ bs i j, bs.length = s * n → i < n → j < n → (swapSlice s bs i j).length = s * n)
    (hswap_dec : ∀ bs i j (_ : bs.length = s * n) (_ : i < n) (_ : j < n),
      decode (swapSlice s bs i j) = listSwap (decode bs) i j)
    (R2 : Nat → List (BitVec 8) → Prop)
    (R5 : Nat → Nat → List (BitVec 8) → Prop)
    (R9 : Nat → Nat → Nat → List (BitVec 8) → Prop)
    (h2_zero : ∀ bs, bs.length = bsInit.length →
      List.Perm (decode bs) (decode bsInit) → List.Pairwise ord.le (decode bs) → R2 0 bs)
    (h2_ph1 : ∀ m bs, n ≤ m → m < n + n / 2 → bs.length = s * n → R5 m (m - n) bs → R2 (m + 1) bs)
    (h2_ph2 : ∀ m bs, m < n → bs.length = s * n → R5 m 0 (swapSlice s bs 0 m) → R2 (m + 1) bs)
    (h5_step : ∀ m node bs, m < n + n / 2 → node < n → bs.length = s * n →
      (if min n m ≤ 2 * node + 1 then R2 m bs else R9 m (min n m) node bs) → R5 m node bs)
    (h9_step : ∀ m hi node bs, m < n + n / 2 → hi ≤ n → 2 * node + 1 < hi → bs.length = s * n →
      letI := ord.decLt
      let c :=
        if _ : 2 * node + 2 < hi then
          if ord.lt (decodeAt bs (2 * node + 1)) (decodeAt bs (2 * node + 2)) then 2 * node + 2
          else 2 * node + 1
        else 2 * node + 1
      (ord.le (decodeAt bs c) (decodeAt bs node) → R2 m bs → R9 m hi node bs) ∧
      (ord.lt (decodeAt bs node) (decodeAt bs c) →
        (if hi ≤ 2 * c + 1 then R2 m (swapSlice s bs node c)
         else R9 m hi c (swapSlice s bs node c)) →
        R9 m hi node bs)) :
    R2 (n + n / 2) bsInit := by
  have hSift : ∀ m lo hi (P : List (BitVec 8) → Prop), m < n + n / 2 → hi ≤ n →
      (∀ a b, a.length = s * n → b.length = s * n → List.Perm (decode b) (decode a) →
        (∀ k, hi ≤ k → k < n → decodeAt b k = decodeAt a k) → P a → P b) →
      (∀ bs', bs'.length = s * n → IsMaxHeap ord (decode bs') lo hi → P bs' → R2 m bs') →
      ∀ d node bs, d = hi - node → bs.length = s * n → 2 * node + 1 < hi →
        SiftInv ord (decode bs) lo hi node → P bs → R9 m hi node bs := by
    intro m lo hi P hm hhi hPres hCont d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro node bs hd hbl hc1 hsift hP
      letI := ord.decLt
      let c :=
        if _ : 2 * node + 2 < hi then
          if ord.lt (decodeAt bs (2 * node + 1)) (decodeAt bs (2 * node + 2)) then 2 * node + 2
          else 2 * node + 1
        else 2 * node + 1
      have hc_or : c = 2 * node + 1 ∨ c = 2 * node + 2 := by
        dsimp only [c]; split <;> (try split) <;> first | exact Or.inl rfl | exact Or.inr rfl
      have hcb : c < hi := by dsimp only [c]; split <;> (try split) <;> omega
      have hmax : ∀ d', d' = 1 ∨ d' = 2 →
          ∀ (_ : 2 * node + d' < hi) (hd' : 2 * node + d' < (decode bs).length)
            (hc' : c < (decode bs).length), ord.le (decode bs)[2 * node + d'] (decode bs)[c] := by
        intro d' hd' hlt' _ hc'; revert hc'; rcases hd' with rfl | rfl
        · dsimp only [c]; split
          · split
            · rename_i _ hlt; intro _
              rw [hdec_get bs _ (by omega) hbl, hdec_get bs _ (by omega) hbl]
              exact ord.le_of_lt hlt
            · intro _; exact ord.le_refl _
          · intro _; exact ord.le_refl _
        · dsimp only [c]; rw [dite_eq_left_of_eq_true (eq_true hlt')]; split
          · intro _; exact ord.le_refl _
          · rename_i hnot; intro _
            rw [hdec_get bs _ (by omega) hbl, hdec_get bs _ (by omega) hbl]
            exact (ord.not_lt_iff_le _ _).mp hnot
      have h9 := h9_step m hi node bs hm hhi hc1 hbl
      by_cases hlt : ord.lt (decodeAt bs node) (decodeAt bs c)
      · refine h9.2 hlt ?_
        let bs' := swapSlice s bs node c
        have hbl' := hswap_len bs node c hbl (by omega) (by omega)
        have hdec' := hswap_dec bs node c hbl (by omega) (by omega)
        have hP' : P bs' := hPres bs bs' hbl hbl' (hdec' ▸ listSwap_perm _ _ _)
          (fun idx hi1 hi2 => by
            rw [← hdec_get bs' idx hi2 hbl', ← hdec_get bs idx hi2 hbl]
            have hg : (decode bs')[idx]'(by rw [hdec_len bs' hbl']; exact hi2) =
                (listSwap (decode bs) node c)[idx]'(by rw [listSwap_length, hdec_len bs hbl]; exact hi2) := by
              grind
            rw [hg, listSwap_getElem _ (by rw [hdec_len bs hbl]; omega)
              (by rw [hdec_len bs hbl]; omega) (by rw [hdec_len bs hbl]; exact hi2)]
            simp only [show idx ≠ c by omega, show idx ≠ node by omega, ↓reduceIte]) hP
        have hsift' : SiftInv ord (decode bs') lo hi c := by
          rw [hdec']
          exact siftInv_swap_step ord (decode bs) hsift hc_or hcb hmax
            (fun _ _ => by rw [hdec_get bs node (by omega) hbl, hdec_get bs c (by omega) hbl]; exact hlt)
            (by rw [hdec_len bs hbl]; omega) (by rw [hdec_len bs hbl]; omega)
        by_cases hdone : hi ≤ 2 * c + 1
        · dsimp only [c] at hdone ⊢; simp only [hdone, ↓reduceIte]
          exact hCont bs' hbl' (siftInv_done_no_child ord _ hsift' hdone) hP'
        · dsimp only [c] at hdone ⊢; simp only [hdone, ↓reduceIte]
          exact ih (hi - c) (by omega) c bs' rfl hbl' (by omega) hsift' hP'
      · have hge := (ord.not_lt_iff_le _ _).mp hlt
        exact h9.1 hge (hCont bs hbl
          (siftInv_done_ge_child ord _ hsift hcb hmax
            (fun _ _ => by rw [hdec_get bs c (by omega) hbl, hdec_get bs node (by omega) hbl]; exact hge))
          hP)
  have hBlk2 : ∀ m bs, m ≤ n + n / 2 → bs.length = s * n →
      (m ≤ n → HeapsortPhase2Inv ord (decode bsInit) (decode bs) m) →
      (n < m → List.Perm (decode bs) (decode bsInit) ∧ IsMaxHeap ord (decode bs) (m - n) n) →
      R2 m bs := by
    intro m
    induction m with
    | zero =>
      intro bs _ hbl hp2 _
      rcases hp2 (Nat.zero_le _) with ⟨_, _, hperm, _, _, hsort⟩
      exact h2_zero bs (by omega) hperm
        (pairwise_iff_forall_lt.mpr fun a b _ hb hab => hsort a b (Nat.zero_le _) hab hb)
    | succ m ih =>
      intro bs hm hbl hp2 hp1
      have hBlk5 : ∀ lo hi node bs1, hi = min n m → bs1.length = s * n → node < n →
          (node < hi → SiftInv ord (decode bs1) lo hi node) →
          ∀ (P : List (BitVec 8) → Prop), P bs1 →
          (∀ a b, a.length = s * n → b.length = s * n → List.Perm (decode b) (decode a) →
            (∀ k, hi ≤ k → k < n → decodeAt b k = decodeAt a k) → P a → P b) →
          (∀ bs', bs'.length = s * n → (node < hi → IsMaxHeap ord (decode bs') lo hi) →
            P bs' → R2 m bs') →
          R5 m node bs1 := fun lo hi node bs1 hhi hbl1 hnode hsift P hP1 hPres hCont => by
        refine h5_step m node bs1 (by omega) hnode hbl1 ?_
        rw [← hhi]
        by_cases hdone : hi ≤ 2 * node + 1
        · simp only [hdone, ↓reduceIte]
          exact hCont bs1 hbl1 (fun hlt => siftInv_done_no_child ord _ (hsift hlt) hdone) hP1
        · simp only [hdone, ↓reduceIte]
          exact hSift m lo hi P (by omega) (by omega) hPres
            (fun bs' hbl' hheap' hP' => hCont bs' hbl' (fun _ => hheap') hP')
            (hi - node) node bs1 rfl hbl1 (by omega) (hsift (by omega)) hP1
      by_cases hph1 : n ≤ m
      · rcases hp1 (by omega) with ⟨hperm, hheap⟩
        exact h2_ph1 m bs hph1 (by omega) hbl <| hBlk5 (m - n) n (m - n) bs (by omega) hbl (by omega)
          (fun _ => ⟨Nat.le_refl _, by omega, by rw [hdec_len bs hbl]; exact Nat.le_refl _,
            fun j hj _ => hheap j (by omega), fun _ _ => by omega⟩)
          (fun x => List.Perm (decode x) (decode bsInit)) hperm (fun _ _ _ _ hp _ h => hp.trans h)
          (fun bs' hbl' hheap' hperm' => ih bs' (by omega) hbl'
            (fun hmn => ⟨by rw [hdec_len bs' hbl']; omega,
              by rw [hdec_len bs' hbl', hdec_len bsInit hlenInit], hperm',
              by simpa [show m - n = 0 by omega, show m = n by omega] using hheap' (by omega),
              fun _ _ _ _ hb2 => by rw [hdec_len bs' hbl'] at hb2; omega,
              fun _ _ _ _ hb => by rw [hdec_len bs' hbl'] at hb; omega⟩)
            (fun _ => ⟨hperm', hheap' (by omega)⟩))
      · have hsw := heapsort_phase2_swap ord (by omega : 0 < m + 1) (hp2 (by omega))
          (by rw [hdec_len bs hbl]; omega) (by rw [hdec_len bs hbl]; omega)
        simp only [Nat.add_sub_cancel] at hsw
        rcases hsw with ⟨hperm', hsift', hpart', hsort'⟩
        let bs1 := swapSlice s bs 0 m
        have hbl1 := hswap_len bs 0 m hbl (by omega) (by omega)
        have hdec1 := hswap_dec bs 0 m hbl (by omega) (by omega)
        let P2 (x : List (BitVec 8)) := List.Perm (decode x) (decode bsInit) ∧
          (∀ a b (_ : a < m) (_ : m ≤ b) (hb2 : b < (decode x).length),
            ord.le ((decode x)[a]'(by omega)) ((decode x)[b]'hb2)) ∧
          (∀ a b (_ : m ≤ a) (_ : a < b) (hb : b < (decode x).length),
            ord.le ((decode x)[a]'(by omega)) ((decode x)[b]'hb))
        have hP2_pres : ∀ a b, a.length = s * n → b.length = s * n →
            List.Perm (decode b) (decode a) →
            (∀ k, m ≤ k → k < n → decodeAt b k = decodeAt a k) → P2 a → P2 b :=
          fun a b ha hb hp hfix ⟨hpa, hparta, hsorta⟩ => by
            have hla := hdec_len a ha; have hlb := hdec_len b hb
            have hmem : ∀ idx (_ : idx < m), ∃ (j : Nat) (_ : j < m),
                (decode b)[idx]'(by omega) = (decode a)[j]'(by omega) := fun idx hidx => by
              have hdrop : (decode b).drop m = (decode a).drop m :=
                List.ext_getElem (by simp [hla, hlb]) fun k hk1 _ => by
                  have hk' : m + k < n := by simp [hlb] at hk1; omega
                  simp only [List.getElem_drop, hdec_get b (m + k) hk' hb,
                    hdec_get a (m + k) hk' ha]
                  exact hfix (m + k) (by omega) hk'
              have hsub : List.Perm ((decode b).take m) ((decode a).take m) := by
                rw [← List.take_append_drop m (decode b), ← List.take_append_drop m (decode a),
                  hdrop] at hp
                letI : DecidableEq α := fun x y => Classical.propDecidable (x = y)
                rw [List.perm_iff_count] at hp ⊢
                intro x; have hx := hp x; simp only [List.count_append] at hx; omega
              have hmem_b : (decode b)[idx]'(by omega) ∈ (decode b).take m :=
                List.mem_iff_getElem.mpr ⟨idx, by simp [hlb]; omega, by simp⟩
              rcases List.mem_iff_getElem.mp (hsub.subset hmem_b) with ⟨j, hj, hjeq⟩
              exact ⟨j, by simp [hla] at hj; omega, by simpa using hjeq.symm⟩
            refine ⟨hp.trans hpa, fun x y hx hy1 _ => ?_, fun x y hx hxy _ => ?_⟩
            · rcases hmem x hx with ⟨j, hj, hxeq⟩
              rw [hxeq, hdec_get b y (by omega) hb, hfix y hy1 (by omega),
                ← hdec_get a y (by omega) ha]
              exact hparta j y hj hy1 (by omega)
            · rw [hdec_get b x (by omega) hb, hdec_get b y (by omega) hb,
                hfix x hx (by omega), hfix y (by omega) (by omega),
                ← hdec_get a x (by omega) ha, ← hdec_get a y (by omega) ha]
              exact hsorta x y hx hxy (by omega)
        exact h2_ph2 m bs (by omega) hbl <| hBlk5 0 m 0 bs1 (by omega) hbl1 (by omega)
          (fun hpos => by rw [hdec1]; exact hsift' hpos)
          P2 (by dsimp only [P2]; exact ⟨hdec1 ▸ hperm',
            fun x y hx hy1 hy2 => by grind, fun x y hx hxy hy => by grind⟩) hP2_pres
          (fun bs' hbl' hheap' ⟨hp', hpa', hso'⟩ => ih bs' (by omega) hbl'
            (fun _ => ⟨by rw [hdec_len bs' hbl']; omega,
              by rw [hdec_len bs' hbl', hdec_len bsInit hlenInit], hp',
              fun j _ => if hm0 : 0 < m then hheap' hm0 j (Nat.zero_le _)
                else fun _ _ _ _ _ => by omega, hpa', hso'⟩) (fun _ => by omega))
  have hinit : IsMaxHeap ord (decode bsInit) (n + n / 2 - n) n :=
    fun _ _ _ hd _ _ _ => by rcases hd with rfl | rfl <;> omega
  exact hBlk2 (n + n / 2) bsInit (Nat.le_refl _) hlenInit
    (fun hle => ⟨by rw [hdec_len bsInit hlenInit]; omega, rfl, .refl _,
      by rw [show n + n / 2 - n = 0 by omega] at hinit
         rw [show n + n / 2 = n by omega]; exact hinit,
      fun _ _ _ _ hb2 => by rw [hdec_len bsInit hlenInit] at hb2; omega,
      fun _ _ _ _ hb => by rw [hdec_len bsInit hlenInit] at hb; omega⟩)
    (fun _ => ⟨.refl _, hinit⟩)

end VerifiedLibraries.RustStd.Sort

end
