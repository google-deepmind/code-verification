/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.Tier1.Mem2Reg
public import VerifiedLibraries.Musl.Proofs.Pure.Memmove
import ProofLib.Core.V5.Tier1.Tactics

/-!
# ProofLib V5 Tier-1 `memmove` Helpers (`VerifiedLibraries.Musl.Proofs.MemmoveHelpers`)

Shared pure window models, `Mem2Reg` scratch-alloca promotion plan, `BitVec` alignment lemmas,
and `BufReaches` load/store steppers shared by the single-buffer overlapping (`MemmoveInBuf`)
and disjoint (`MemmoveUninit`) ProofLib V5 proofs of `compiler_rt.memmove.memmoveFast`:
- `zigMemmoveScratchFields`, `zigMemmovePlanFor` (promotes all `8 × 16` B scratch alloca slots)
- `DstBytesWindow`, `dstBytesWindow_{empty,full,length,write}`
- `buf_load_init_slice`, `buf_store_inbuf_window`, `buf_store_dst_window`
- `bv64_sub_nat`, `bv64_lsr1_fin64`, `bv64_lsr1_and4`, `bv64_lsr1_and16`,
  `bv64_add_zero_off`, `bv64_add_neg16`, `bv64_ofNat_beq_false`, `d1_align_down_eq_le`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Proofs

open AtomSep AtomSep.Pure
open ProofLib.V4 ProofLib.Core.V5
open VerifiedLibraries.Musl.Pure

public section

/-! ## 1. `Mem2Reg` Plan Promoting the 128-Byte Scratch Alloca (`8 × .w128`) -/

/-- All 8 contiguous 16-byte scratch spill slots of `memmoveFast`'s 128-byte local alloca. -/
@[expose] def zigMemmoveScratchFields : List PromotedField :=
  [⟨0, 0, .w128⟩, ⟨0, 16, .w128⟩, ⟨0, 32, .w128⟩, ⟨0, 48, .w128⟩,
   ⟨0, 64, .w128⟩, ⟨0, 80, .w128⟩, ⟨0, 96, .w128⟩, ⟨0, 112, .w128⟩]

/-- `Mem2RegPlan` promoting every 16-byte slot of `memmoveFast`'s 128-byte scratch alloca into pure
    registers (`kept := []`), with inter-block `AbsPtr` invariants inferred from `fn`. -/
@[expose] def zigMemmovePlanFor (fn : V4Fn) : Mem2RegPlan where
  fields := zigMemmoveScratchFields
  kept := []
  entryAbs := inferEntryAbs fn []
  retArities := []

/-! ## 2. Pure Disjoint Destination Window (`DstBytesWindow`) -/

/-- Pure destination buffer state where `oldDst[lo .. hi)` holds `srcBs[lo .. hi)`. -/
@[expose] def DstBytesWindow (oldDst srcBs : List (BitVec 8)) (lo hi : Nat) : List (BitVec 8) :=
  writeSlice oldDst lo (readSlice srcBs lo (hi - lo))

theorem dstBytesWindow_empty (oldDst srcBs : List (BitVec 8)) (k : Nat) :
    DstBytesWindow oldDst srcBs k k = oldDst := by
  unfold DstBytesWindow
  rw [Nat.sub_self, readSlice_zero_eq, writeSlice_nil_eq]

theorem dstBytesWindow_full {oldDst srcBs : List (BitVec 8)}
    (hlen : oldDst.length = srcBs.length) :
    DstBytesWindow oldDst srcBs 0 srcBs.length = srcBs := by
  unfold DstBytesWindow writeSlice
  rw [Nat.sub_zero, List.take_zero, List.nil_append, readSlice_zero_exact rfl,
      Nat.zero_add, ← hlen, List.drop_length, List.append_nil]

theorem dstBytesWindow_length {oldDst srcBs : List (BitVec 8)} {lo hi : Nat}
    (hlen : oldDst.length = srcBs.length) (hlo : lo ≤ hi) (hhi : hi ≤ srcBs.length) :
    (DstBytesWindow oldDst srcBs lo hi).length = srcBs.length := by
  unfold DstBytesWindow
  rw [writeSlice_length (by rw [readSlice_length (by omega)]; omega), hlen]

theorem dstBytesWindow_write {oldDst srcBs : List (BitVec 8)} {lo hi off w : Nat}
    (hlen : oldDst.length = srcBs.length)
    (hlo_hi : lo ≤ hi) (hhi : hi ≤ srcBs.length) (hoff : off + w ≤ srcBs.length)
    (htouch1 : off ≤ hi) (htouch2 : lo ≤ off + w) :
    writeSlice (DstBytesWindow oldDst srcBs lo hi) off (readSlice srcBs off w) =
      DstBytesWindow oldDst srcBs (min lo off) (max hi (off + w)) := by
  have hlen_in := dstBytesWindow_length hlen hlo_hi hhi
  have hlen_w : (readSlice srcBs off w).length = w := readSlice_length hoff
  have hlen_old : (readSlice srcBs lo (hi - lo)).length = hi - lo := readSlice_length (by omega)
  have hlen_new : (readSlice srcBs (min lo off) (max hi (off + w) - min lo off)).length =
      max hi (off + w) - min lo off := readSlice_length (by omega)
  have hwb_lhs : off + (readSlice srcBs off w).length ≤ (DstBytesWindow oldDst srcBs lo hi).length := by
    omega
  have hwb_old : lo + (readSlice srcBs lo (hi - lo)).length ≤ oldDst.length := by omega
  have hwb_rhs : min lo off +
      (readSlice srcBs (min lo off) (max hi (off + w) - min lo off)).length ≤ oldDst.length := by
    omega
  refine eq_of_length_eq_of_getD_eq ?_ fun i hi1 => ?_
  · rw [writeSlice_length hwb_lhs, hlen_in, dstBytesWindow_length hlen (by omega) (by omega)]
  · have hi_lt : i < oldDst.length := by rwa [writeSlice_length hwb_lhs, hlen_in, ← hlen] at hi1
    rw [getD_writeSlice hwb_lhs (by omega)]
    unfold DstBytesWindow
    rw [getD_writeSlice hwb_rhs hi_lt, getD_writeSlice hwb_old hi_lt]
    by_cases c1 : i < off
    · simp only [c1, ↓reduceIte]
      by_cases c3 : i < min lo off
      · have d1 : i < lo := by omega
        simp only [c3, d1, ↓reduceIte]
      · have c4 : i < min lo off +
            (readSlice srcBs (min lo off) (max hi (off + w) - min lo off)).length := by omega
        have d1 : ¬ (i < lo) := by omega
        have d2 : i < lo + (readSlice srcBs lo (hi - lo)).length := by omega
        simp only [c3, c4, d1, d2, ↓reduceIte]
        rw [getD_readSlice (by omega) (by omega), getD_readSlice (by omega) (by omega)]
        congr 1; omega
    · simp only [c1, ↓reduceIte]
      by_cases c2 : i < off + (readSlice srcBs off w).length
      · have c3 : ¬ (i < min lo off) := by omega
        have c4 : i < min lo off +
            (readSlice srcBs (min lo off) (max hi (off + w) - min lo off)).length := by omega
        simp only [c2, c3, c4, ↓reduceIte]
        rw [getD_readSlice (by omega) (by omega), getD_readSlice (by omega) (by omega)]
        congr 1; omega
      · have c3 : ¬ (i < min lo off) := by omega
        simp only [c2, c3, ↓reduceIte]
        by_cases c4 : i < min lo off +
            (readSlice srcBs (min lo off) (max hi (off + w) - min lo off)).length
        · have d1 : ¬ (i < lo) := by omega
          have d2 : i < lo + (readSlice srcBs lo (hi - lo)).length := by omega
          simp only [c4, d1, d2, ↓reduceIte]
          rw [getD_readSlice (by omega) (by omega), getD_readSlice (by omega) (by omega)]
          congr 1; omega
        · have d1 : ¬ (i < lo) := by omega
          have d2 : ¬ (i < lo + (readSlice srcBs lo (hi - lo)).length) := by omega
          simp only [c4, d1, d2, ↓reduceIte]

/-! ## 3. Shared `BitVec` & Alignment Arithmetic Helpers -/

theorem bv64_sub_nat {n : BitVec 64} {c : Nat} (hc : c ≤ n.toNat) :
    n - BitVec.ofNat 64 c = BitVec.ofNat 64 (n.toNat - c) := by
  conv => lhs; lhs; rw [bv64_toNat_self n]
  exact bv64_sub_eq_ofNat hc

theorem bv64_lsr1_fin64 {n : BitVec 64} (hn : n.toNat < 64) :
    n >>> 1 = BitVec.ofNat 64 (n.toNat / 2) := by
  conv => lhs; lhs; rw [bv64_toNat_self n]
  exact lsr1_fin64 hn

theorem bv64_lsr1_and4 {n : BitVec 64} (hn : n.toNat < 16) :
    (n >>> 1) &&& 4#64 = BitVec.ofNat 64 (((n.toNat / 2) / 4) * 4) := by
  conv => lhs; lhs; lhs; rw [bv64_toNat_self n]
  exact lsr1_and4_fin16 hn

theorem bv64_lsr1_and16 {n : BitVec 64} (hn : n.toNat < 64) :
    (n >>> 1) &&& 16#64 = BitVec.ofNat 64 (((n.toNat / 2) / 16) * 16) := by
  conv => lhs; lhs; lhs; rw [bv64_toNat_self n]
  exact lsr1_and16_fin64 hn

theorem bv64_add_zero_off (x : BitVec 64) : x = x + BitVec.ofNat 64 0 := by
  change x = x + 0#64; exact (BitVec.add_zero x).symm

theorem bv64_add_neg16 {base : BitVec 64} {off : Nat} (h16 : 16 ≤ off) :
    (base + BitVec.ofNat 64 off) + 18446744073709551600#64 = base + BitVec.ofNat 64 (off - 16) := by
  have hneg : (18446744073709551600#64 : BitVec 64) = -16#64 := by decide
  rw [hneg, ← BitVec.sub_eq_add_neg]; exact bv64_add_sub_ofNat h16

theorem bv64_ofNat_beq_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact hne this

theorem d1_align_down_eq_le {dst : BitVec 64} {n : Nat}
    (hn_ge : 64 ≤ n) (hn_lt : n < 2 ^ 64) (hdst_le : dst.toNat + n ≤ 2 ^ 64) :
    (BitVec.ofNat 64 n + dst) &&& 0xfffffffffffffff0#64 =
      dst + BitVec.ofNat 64 (n - (dst.toNat + n) % 16) := by
  rcases Nat.lt_or_eq_of_le hdst_le with hlt | heq
  · exact d1_align_down_eq hn_ge hlt
  · have hmod : (dst.toNat + n) % 16 = 0 := by rw [heq]
    rw [hmod, Nat.sub_zero]
    have hsum : BitVec.ofNat 64 n + dst = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero,
          Nat.mod_eq_of_lt hn_lt, Nat.add_comm, heq]
    rw [hsum, BitVec.add_comm, hsum]; decide

/-! ## 4. Tier-1 `BufReaches` Window Load & Store Steppers -/

/-- Step a `BufReaches` load at `base + off` from cell `idx` (`BufCell.init base dq bs`),
    producing `Val.decodeLE mw (readSlice bs off mw.bytes)`. -/
theorem buf_load_init_slice {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {mw : MemW} {addrVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {Q : StepOutcome → BufMem → Prop} {raw : BufRawSem} {m : BufMem}
    (idx : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hAt : m[idx]? = some (.init base dq bs))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLen : bs.length ≤ 2 ^ 64)
    (hBnd : off + mw.bytes ≤ bs.length)
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (Val.decodeLE mw (readSlice bs off mw.bytes) :: env) regs k) Q raw) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.load mw addrVar) :: rest) env regs k) Q raw :=
  buf_step_load_at idx hAddr hAt (BufCell.read_init_at base dq bs off mw hLen hBnd) hCont

/-- Step a `BufReaches` store at `buf + (dstOff + off)` into a single-buffer `InBufWindow` cell. -/
theorem buf_store_inbuf_window {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {mw : MemW} {addrVar valVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {Q : StepOutcome → BufMem → Prop} {raw : BufRawSem}
    {buf : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff lo hi off : Nat}
    (hAddr : (envGet env addrVar).as64 = buf + BitVec.ofNat 64 (dstOff + off))
    (hVal : envGet env valVar = Val.decodeLE mw (readSlice bufBytes (srcOff + off) mw.bytes))
    (hLen64 : bufBytes.length ≤ 2 ^ 64)
    (hBnds : lo ≤ hi ∧ dstOff + hi ≤ bufBytes.length ∧ srcOff + hi ≤ bufBytes.length ∧
      dstOff + off + mw.bytes ≤ bufBytes.length ∧ srcOff + off + mw.bytes ≤ bufBytes.length ∧
      off ≤ hi ∧ lo ≤ off + mw.bytes)
    (hCont : BufFuncMReaches
      [.init buf .full (InBufWindow bufBytes dstOff srcOff (min lo off) (max hi (off + mw.bytes)))]
      (evalPromotedOps symAddr ab tls rest env regs k) Q raw) :
    BufFuncMReaches [.init buf .full (InBufWindow bufBytes dstOff srcOff lo hi)]
      (evalPromotedOps symAddr ab tls (.orig (.store mw addrVar valVar) :: rest) env regs k)
      Q raw := by
  obtain ⟨hlo_hi, hdst_hi, hsrc_hi, hdst_off, hsrc_off, htouch1, htouch2⟩ := hBnds
  have hWinLen : (InBufWindow bufBytes dstOff srcOff lo hi).length = bufBytes.length :=
    inBufWindow_length hlo_hi hdst_hi hsrc_hi
  have hWrite := BufCell.write_init_at buf (InBufWindow bufBytes dstOff srcOff lo hi)
    (dstOff + off) mw (envGet env valVar) (by omega) (by omega)
  have hEnc : Val.encodeLE mw (envGet env valVar) = readSlice bufBytes (srcOff + off) mw.bytes := by
    rw [hVal]; exact Val.encodeLE_decodeLE mw (readSlice_length hsrc_off)
  have hUpd : updateBytes (InBufWindow bufBytes dstOff srcOff lo hi) (dstOff + off)
      (Val.encodeLE mw (envGet env valVar)) =
      InBufWindow bufBytes dstOff srcOff (min lo off) (max hi (off + mw.bytes)) := by
    rw [hEnc]
    exact inBufWindow_write hlo_hi hdst_hi hsrc_hi hdst_off hsrc_off htouch1 htouch2
  refine buf_step_store_at_eq 0 hAddr rfl rfl hWrite ?_ hCont
  simp only [BufMem.replaceAt_singleton_zero, hUpd]

/-- Step a `BufReaches` store at `dst + off` into cell `0` (`DstBytesWindow`) of a 2-cell
    `[dst, src]` buffer memory. -/
theorem buf_store_dst_window {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {mw : MemW} {addrVar valVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {Q : StepOutcome → BufMem → Prop} {raw : BufRawSem}
    {dst src : BitVec 64} {dq : Dfrac} {oldDst srcBs : List (BitVec 8)} {lo hi off : Nat}
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = Val.decodeLE mw (readSlice srcBs off mw.bytes))
    (hLen : oldDst.length = srcBs.length) (hLen64 : srcBs.length ≤ 2 ^ 64)
    (hBnds : lo ≤ hi ∧ hi ≤ srcBs.length ∧ off + mw.bytes ≤ srcBs.length ∧
      off ≤ hi ∧ lo ≤ off + mw.bytes)
    (hCont : BufFuncMReaches
      [.init dst .full (DstBytesWindow oldDst srcBs (min lo off) (max hi (off + mw.bytes))),
       .init src dq srcBs]
      (evalPromotedOps symAddr ab tls rest env regs k) Q raw) :
    BufFuncMReaches [.init dst .full (DstBytesWindow oldDst srcBs lo hi), .init src dq srcBs]
      (evalPromotedOps symAddr ab tls (.orig (.store mw addrVar valVar) :: rest) env regs k)
      Q raw := by
  obtain ⟨hlo_hi, hhi, hoff, htouch1, htouch2⟩ := hBnds
  have hWinLen : (DstBytesWindow oldDst srcBs lo hi).length = srcBs.length :=
    dstBytesWindow_length hLen hlo_hi hhi
  have hWrite := BufCell.write_init_at dst (DstBytesWindow oldDst srcBs lo hi)
    off mw (envGet env valVar) (by omega) (by omega)
  have hEnc : Val.encodeLE mw (envGet env valVar) = readSlice srcBs off mw.bytes := by
    rw [hVal]; exact Val.encodeLE_decodeLE mw (readSlice_length hoff)
  have hUpd : updateBytes (DstBytesWindow oldDst srcBs lo hi) off
      (Val.encodeLE mw (envGet env valVar)) =
      DstBytesWindow oldDst srcBs (min lo off) (max hi (off + mw.bytes)) := by
    rw [hEnc]
    exact dstBytesWindow_write hLen hlo_hi hhi hoff htouch1 htouch2
  refine buf_step_store_at_eq 0 hAddr rfl rfl hWrite ?_ hCont
  simp only [BufMem.replaceAt_singleton_zero, hUpd]

/-- Step a 16-byte `BufReaches` load at `base + off` from cell `idx` (`BufCell.init base dq bs`),
    producing a concrete `.v128 (word128OfBytesLE bs off)` so `buf_pure` reduces `regStore`
    (`normStoreVal .w128 (.v128 _)`) directly. -/
theorem buf_load_init_w128 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {addrVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {Q : StepOutcome → BufMem → Prop} {raw : BufRawSem} {m : BufMem}
    (idx : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hAt : m[idx]? = some (.init base dq bs))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLen : bs.length ≤ 2 ^ 64)
    (hBnd : off + 16 ≤ bs.length)
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (AsmCore.word128OfBytesLE bs off) :: env) regs k) Q raw) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.load .w128 addrVar) :: rest) env regs k) Q raw :=
  buf_step_load_at idx hAddr hAt (BufCell.read_init_w128 base dq bs off hLen hBnd) hCont

/-- Step a 16-byte `BufReaches` store of `.v128 (word128OfBytesLE bufBytes (srcOff + off))` into a
    single-buffer `InBufWindow` cell. -/
theorem buf_store_inbuf_window_w128 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {addrVar valVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {Q : StepOutcome → BufMem → Prop} {raw : BufRawSem}
    {buf : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff lo hi off : Nat}
    (hAddr : (envGet env addrVar).as64 = buf + BitVec.ofNat 64 (dstOff + off))
    (hVal : envGet env valVar = .v128 (AsmCore.word128OfBytesLE bufBytes (srcOff + off)))
    (hLen64 : bufBytes.length ≤ 2 ^ 64)
    (hBnds : lo ≤ hi ∧ dstOff + hi ≤ bufBytes.length ∧ srcOff + hi ≤ bufBytes.length ∧
      dstOff + off + 16 ≤ bufBytes.length ∧ srcOff + off + 16 ≤ bufBytes.length ∧
      off ≤ hi ∧ lo ≤ off + 16)
    (hCont : BufFuncMReaches
      [.init buf .full (InBufWindow bufBytes dstOff srcOff (min lo off) (max hi (off + 16)))]
      (evalPromotedOps symAddr ab tls rest env regs k) Q raw) :
    BufFuncMReaches [.init buf .full (InBufWindow bufBytes dstOff srcOff lo hi)]
      (evalPromotedOps symAddr ab tls (.orig (.store .w128 addrVar valVar) :: rest) env regs k)
      Q raw := by
  obtain ⟨hlo_hi, hdst_hi, hsrc_hi, hdst_off, hsrc_off, htouch1, htouch2⟩ := hBnds
  have hWinLen : (InBufWindow bufBytes dstOff srcOff lo hi).length = bufBytes.length :=
    inBufWindow_length hlo_hi hdst_hi hsrc_hi
  have hWrite := BufCell.write_init_at buf (InBufWindow bufBytes dstOff srcOff lo hi)
    (dstOff + off) .w128 (envGet env valVar) (by omega) (by simp only [MemW.bytes]; omega)
  have hEnc : Val.encodeLE .w128 (envGet env valVar) = readSlice bufBytes (srcOff + off) 16 := by
    rw [hVal]
    exact leBytes128_word128OfBytesLE hsrc_off
  have hUpd : updateBytes (InBufWindow bufBytes dstOff srcOff lo hi) (dstOff + off)
      (Val.encodeLE .w128 (envGet env valVar)) =
      InBufWindow bufBytes dstOff srcOff (min lo off) (max hi (off + 16)) := by
    rw [hEnc]
    exact inBufWindow_write hlo_hi hdst_hi hsrc_hi hdst_off hsrc_off htouch1 htouch2
  refine buf_step_store_at_eq 0 hAddr rfl rfl hWrite ?_ hCont
  simp only [BufMem.replaceAt_singleton_zero, hUpd]

/-- Step a 16-byte `BufReaches` store of `.v128 (word128OfBytesLE srcBs off)` into cell `0`
    (`DstBytesWindow`) of a 2-cell `[dst, src]` buffer memory. -/
theorem buf_store_dst_window_w128 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {addrVar valVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {Q : StepOutcome → BufMem → Prop} {raw : BufRawSem}
    {dst src : BitVec 64} {dq : Dfrac} {oldDst srcBs : List (BitVec 8)} {lo hi off : Nat}
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = .v128 (AsmCore.word128OfBytesLE srcBs off))
    (hLen : oldDst.length = srcBs.length) (hLen64 : srcBs.length ≤ 2 ^ 64)
    (hBnds : lo ≤ hi ∧ hi ≤ srcBs.length ∧ off + 16 ≤ srcBs.length ∧
      off ≤ hi ∧ lo ≤ off + 16)
    (hCont : BufFuncMReaches
      [.init dst .full (DstBytesWindow oldDst srcBs (min lo off) (max hi (off + 16))),
       .init src dq srcBs]
      (evalPromotedOps symAddr ab tls rest env regs k) Q raw) :
    BufFuncMReaches [.init dst .full (DstBytesWindow oldDst srcBs lo hi), .init src dq srcBs]
      (evalPromotedOps symAddr ab tls (.orig (.store .w128 addrVar valVar) :: rest) env regs k)
      Q raw := by
  obtain ⟨hlo_hi, hhi, hoff, htouch1, htouch2⟩ := hBnds
  have hWinLen : (DstBytesWindow oldDst srcBs lo hi).length = srcBs.length :=
    dstBytesWindow_length hLen hlo_hi hhi
  have hWrite := BufCell.write_init_at dst (DstBytesWindow oldDst srcBs lo hi)
    off .w128 (envGet env valVar) (by omega) (by simp only [MemW.bytes]; omega)
  have hEnc : Val.encodeLE .w128 (envGet env valVar) = readSlice srcBs off 16 := by
    rw [hVal]
    exact leBytes128_word128OfBytesLE hoff
  have hUpd : updateBytes (DstBytesWindow oldDst srcBs lo hi) off
      (Val.encodeLE .w128 (envGet env valVar)) =
      DstBytesWindow oldDst srcBs (min lo off) (max hi (off + 16)) := by
    rw [hEnc]
    exact dstBytesWindow_write hLen hlo_hi hhi hoff htouch1 htouch2
  refine buf_step_store_at_eq 0 hAddr rfl rfl hWrite ?_ hCont
  simp only [BufMem.replaceAt_singleton_zero, hUpd]

/-- `word128OfBytesLE` equality from `readSlice` equality. -/
theorem word128OfBytesLE_eq_of_readSlice_eq {bs1 bs2 : List (BitVec 8)} {off : Nat}
    (h : readSlice bs1 off 16 = readSlice bs2 off 16) :
    AsmCore.word128OfBytesLE bs1 off = AsmCore.word128OfBytesLE bs2 off := by
  have hget : ∀ k < 16, bs1.getD (off + k) 0#8 = bs2.getD (off + k) 0#8 := fun k hk => by
    have hk' := congrArg (fun l => l.getD k 0#8) h
    simp only [readSlice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk,
      List.getElem?_drop] at hk'
    exact hk'
  simp only [AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  have h0 := hget 0 (by decide); have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide); have h3 := hget 3 (by decide)
  have h4 := hget 4 (by decide); have h5 := hget 5 (by decide)
  have h6 := hget 6 (by decide); have h7 := hget 7 (by decide)
  have h8 := hget 8 (by decide); have h9 := hget 9 (by decide)
  have h10 := hget 10 (by decide); have h11 := hget 11 (by decide)
  have h12 := hget 12 (by decide); have h13 := hget 13 (by decide)
  have h14 := hget 14 (by decide); have h15 := hget 15 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

end

end VerifiedLibraries.Musl.Proofs
