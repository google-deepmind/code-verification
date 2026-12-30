/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.MemmoveAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.MemmoveV4
import VerifiedLibraries.Musl.Proofs.MemmoveHelpers
import VerifiedLibraries.Musl.Proofs.Pure.Memmove

/-!
# Disjoint Uninitialized ProofLib V5 Tier-1 Proof (`VerifiedLibraries.Musl.Proofs.MemmoveUninit`)

Verifies disjoint `memmove(dst, src, n)` from read-only `ptsTo src dq srcBytes` into uninitialized
`ptsToUninit dst n` against the out-of-source generated certificate
`VerifiedLibraries.Musl.Generated.MemmoveV4` (`zigMemmove_lowerSound`, `NoTpidr`):
1. Promotes all `8 × 16` B slots of the 128-byte local scratch alloca into pure registers via
   `Mem2Reg` (`zigMemmovePlanFor zigMemmove_l2`, `kept := []`).
2. Executes all six paths (`n = 0`, `1..3`, `4..15`, `16..63`, forward `D2` loop, backward `D1`
   loop) purely in `BufReaches` over `[BufCell.init dst .full oldDst, BufCell.init src dq srcBytes]`.
3. Materializes `ptsToUninit dst n` via `Reaches.materialize_uninit` to export
   `zigMemmove_uninit_v4_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Proofs

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.MemmoveV4

public section

@[expose] def zigMemmoveUninitV4Spec (dq : Dfrac) (srcBytes : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜srcBytes.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧
          src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗
        ptsTo src dq srcBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 ret] =>
        ptsTo dst .full srcBytes ∗
        ptsTo src dq srcBytes ∗
        ⌜ret = dst⌝
    | _, _ => ⌜False⌝

end

/-! ## Private Tier-1 `Mem2Reg` + `BufReaches` Proof -/

private def zigMemmoveInitV4Spec (dq : Dfrac) (oldDst srcBytes : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜oldDst.length = n.toNat ∧
          srcBytes.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧
          src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo dst .full oldDst ∗
        ptsTo src dq srcBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 ret] =>
        ptsTo dst .full srcBytes ∗
        ptsTo src dq srcBytes ∗
        ⌜ret = dst⌝
    | _, _ => ⌜False⌝

private def zigMemmoveUninitPlan : Mem2RegPlan := zigMemmovePlanFor zigMemmove_l2

private theorem zigMemmoveUninitPlan_valid :
    checkMem2Reg zigMemmove_l2 zigMemmoveUninitPlan = true := by
  decide

section Helpers

variable {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}

private abbrev uninitPfn : PromotedFn := promoteFn zigMemmove_l2 zigMemmoveUninitPlan

private abbrev uninitStop (dst src : BitVec 64) (dq : Dfrac) (srcBytes : List (BitVec 8)) :
    StepOutcome → BufMem → Prop :=
  fun out m' =>
    (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧
    m' = [.init dst .full srcBytes, .init src dq srcBytes]

private theorem memmove_init_blk7
    {dst src : BitVec 64} {dq : Dfrac} {srcBytes : List (BitVec 8)} {regs : RegEnv} :
    BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 7
      [.int .w64 dst] regs
      [.init dst .full srcBytes, .init src dq srcBytes] := by
  buf_enter
  buf_pure
  exact ⟨⟨regs, rfl⟩, rfl⟩

private theorem memmove_init_blk3
    {dst src n : BitVec 64} {dq : Dfrac} {oldDst srcBytes : List (BitVec 8)} {regs : RegEnv}
    (hold : oldDst.length = n.toNat) (hlen : srcBytes.length = n.toNat)
    (hn_lo : 1 ≤ n.toNat) (hn_hi : n.toNat ≤ 3) :
    BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 3
      [.int .w64 dst, .int .w64 src, .int .w64 n] regs
      [.init dst .full oldDst, .init src dq srcBytes] := by
  have hlenEq : oldDst.length = srcBytes.length := by omega
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by have := n.isLt; omega
  have hhalf : n >>> 1 = BitVec.ofNat 64 (n.toNat / 2) := bv64_lsr1_fin64 (by omega)
  have hn1 : n - 1#64 = BitVec.ofNat 64 (n.toNat - 1) := bv64_sub_nat (c := 1) (by omega)
  buf_enter; buf_pure
  refine buf_load_init_slice 1 rfl (off := 0) (bv64_add_zero_off src) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 1 rfl (off := n.toNat - 1)
    (by simp only [envGet, List.getD_cons_zero, hn1]) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 1 rfl (off := n.toNat / 2)
    (by simp only [envGet, List.getD_cons_zero, hhalf]) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  conv => arg 1; rw [← dstBytesWindow_empty oldDst srcBytes 0]
  refine buf_store_dst_window (off := 0) (bv64_add_zero_off dst) rfl hlenEq hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_dst_window (off := n.toNat / 2)
    (by simp only [envGet, List.getD_cons_zero, hhalf]) rfl hlenEq hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_dst_window (off := n.toNat - 1)
    (by simp only [envGet, List.getD_cons_zero, hn1]) rfl hlenEq hlen64
    (by simp only [MemW.bytes]; omega) ?_
  have hlo : min (min (min 0 0) (n.toNat / 2)) (n.toNat - 1) = 0 := by omega
  have hhi : max (max (max 0 (0 + MemW.w8.bytes)) (n.toNat / 2 + MemW.w8.bytes))
      (n.toNat - 1 + MemW.w8.bytes) = srcBytes.length := by simp only [MemW.bytes]; omega
  rw [hlo, hhi, dstBytesWindow_full hlenEq]
  buf_pure
  exact ⟨⟨regs, rfl⟩, rfl⟩

private theorem memmove_init_blk6
    {dst src n : BitVec 64} {dq : Dfrac} {oldDst srcBytes : List (BitVec 8)} {regs : RegEnv}
    (hold : oldDst.length = n.toNat) (hlen : srcBytes.length = n.toNat)
    (hn_lo : 4 ≤ n.toNat) (hn_hi : n.toNat ≤ 15) :
    BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 6
      [.int .w64 dst, .int .w64 src, .int .w64 n] regs
      [.init dst .full oldDst, .init src dq srcBytes] := by
  have hlenEq : oldDst.length = srcBytes.length := by omega
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by have := n.isLt; omega
  let k4 := ((n.toNat / 2) / 4) * 4; let m4 := n.toNat - 4 - k4
  have hcb := caseB_bounds hn_lo hn_hi
  have hlast_bv : n - 4#64 = BitVec.ofNat 64 (n.toNat - 4) := bv64_sub_nat (c := 4) (by omega)
  have hk4_bv : (n >>> 1) &&& 4#64 = BitVec.ofNat 64 k4 := bv64_lsr1_and4 (by omega)
  have hm4_bv : (n - 4#64) - ((n >>> 1) &&& 4#64) = BitVec.ofNat 64 m4 := by
    rw [hlast_bv, hk4_bv]; exact bv64_sub_eq_ofNat (by omega)
  buf_enter; buf_pure
  refine buf_load_init_slice 1 rfl (off := 0) (bv64_add_zero_off src) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 1 rfl (off := n.toNat - 4)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 1 rfl (off := k4)
    (by simp only [envGet, List.getD_cons_zero, hk4_bv]) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 1 rfl (off := m4)
    (by simp only [envGet, List.getD_cons_zero, hm4_bv]) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  conv => arg 1; rw [← dstBytesWindow_empty oldDst srcBytes 0]
  refine buf_store_dst_window (off := 0) (bv64_add_zero_off dst) rfl hlenEq hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_dst_window (off := k4)
    (by simp only [envGet, List.getD_cons_zero, hk4_bv]) rfl hlenEq hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_dst_window (off := m4)
    (by simp only [envGet, List.getD_cons_zero, hm4_bv]) rfl hlenEq hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_dst_window (off := n.toNat - 4)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) rfl hlenEq hlen64
    (by simp only [MemW.bytes]; omega) ?_
  have hlo : min (min (min (min 0 0) k4) m4) (n.toNat - 4) = 0 := by omega
  have hhi : max (max (max (max 0 (0 + MemW.w32.bytes)) (k4 + MemW.w32.bytes))
      (m4 + MemW.w32.bytes)) (n.toNat - 4 + MemW.w32.bytes) = srcBytes.length := by
    simp only [MemW.bytes]; omega
  rw [hlo, hhi, dstBytesWindow_full hlenEq]
  buf_br
  exact memmove_init_blk7

private theorem memmove_init_blk5
    {dst src n : BitVec 64} {dq : Dfrac} {oldDst srcBytes : List (BitVec 8)}
    (hold : oldDst.length = n.toNat) (hlen : srcBytes.length = n.toNat)
    (hn_lo : 16 ≤ n.toNat) (hn_hi : n.toNat ≤ 63) :
    BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 5
      [.int .w64 dst, .int .w64 src, .int .w64 n] (initRegs zigMemmoveUninitPlan)
      [.init dst .full oldDst, .init src dq srcBytes] := by
  have hlenEq : oldDst.length = srcBytes.length := by omega
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by have := n.isLt; omega
  let k16 := ((n.toNat / 2) / 16) * 16; let m16 := n.toNat - 16 - k16
  have hcc := caseC_bounds hn_lo hn_hi
  have hlast_bv : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hk16_bv : (n >>> 1) &&& 16#64 = BitVec.ofNat 64 k16 := bv64_lsr1_and16 (by omega)
  have hm16_bv : (n - 16#64) - ((n >>> 1) &&& 16#64) = BitVec.ofNat 64 m16 := by
    rw [hlast_bv, hk16_bv]; exact bv64_sub_eq_ofNat (by omega)
  buf_enter; buf_pure
  refine buf_load_init_w128 1 rfl (off := 0) (bv64_add_zero_off src) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 1 rfl (off := n.toNat - 16)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 1 rfl (off := k16)
    (by simp only [envGet, List.getD_cons_zero, hk16_bv]) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 1 rfl (off := m16)
    (by simp only [envGet, List.getD_cons_zero, hm16_bv]) hlen64 (by omega) ?_
  conv => arg 1; rw [← dstBytesWindow_empty oldDst srcBytes 0]
  refine buf_store_dst_window_w128 (off := 0) (bv64_add_zero_off dst) rfl hlenEq hlen64
    (by omega) ?_
  buf_pure
  refine buf_store_dst_window_w128 (off := k16)
    (by simp only [envGet, List.getD_cons_zero, hk16_bv]) rfl hlenEq hlen64 (by omega) ?_
  buf_pure
  refine buf_store_dst_window_w128 (off := m16)
    (by simp only [envGet, List.getD_cons_zero, hm16_bv]) rfl hlenEq hlen64 (by omega) ?_
  buf_pure
  refine buf_store_dst_window_w128 (off := n.toNat - 16)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) rfl hlenEq hlen64 (by omega) ?_
  have hlo : min (min (min (min 0 0) k16) m16) (n.toNat - 16) = 0 := by omega
  have hhi : max (max (max (max 0 (0 + 16)) (k16 + 16)) (m16 + 16)) (n.toNat - 16 + 16) =
      srcBytes.length := by omega
  rw [hlo, hhi, dstBytesWindow_full hlenEq]
  buf_pure
  exact ⟨⟨_, rfl⟩, rfl⟩

private theorem memmove_init_d1
    {dst src n : BitVec 64} {dq : Dfrac} {oldDst srcBytes : List (BitVec 8)}
    (hold : oldDst.length = n.toNat) (hlen : srcBytes.length = n.toNat)
    (hdst_le : dst.toNat + n.toNat ≤ 2 ^ 64) (hn_ge : 64 ≤ n.toNat) :
    BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 9
      [.int .w64 dst, .int .w64 src, .int .w64 n, .int .w64 (ab 0 + 128#64)]
      (initRegs zigMemmoveUninitPlan)
      [.init dst .full oldDst, .init src dq srcBytes] := by
  have hn_lt : n.toNat < 2 ^ 64 := n.isLt
  have hlenEq : oldDst.length = srcBytes.length := by omega
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by omega
  let span := n.toNat - (dst.toNat + n.toNat) % 16
  let cnt := span / 16; let rem := span % 16
  have hspan_ge : 49 ≤ span := by omega
  have hspan_le : span ≤ n.toNat := by omega
  have hcnt_pos : 1 ≤ cnt := by omega
  have hcnt_lt : cnt < 2 ^ 64 := by omega
  have hrem_lt : rem < 16 := by omega
  have hspan_eq : rem + 16 * cnt = span := by omega
  have hlast_bv : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hend_bv : (n + dst) &&& 18446744073709551600#64 = dst + BitVec.ofNat 64 span := by
    conv => lhs; lhs; lhs; rw [bv64_toNat_self n]
    exact d1_align_down_eq_le hn_ge hn_lt hdst_le
  have hspan_bv : ((n + dst) &&& 18446744073709551600#64) - dst = BitVec.ofNat 64 span := by
    rw [hend_bv]; exact bv64_add_sub_left dst _
  have hcnt_bv : (((n + dst) &&& 18446744073709551600#64) - dst) >>> 4 = BitVec.ofNat 64 cnt := by
    rw [hspan_bv]; exact lsr4_ofNat_eq (by omega)
  let qFirst := Val.v128 (AsmCore.word128OfBytesLE srcBytes 0)
  let qLast := Val.v128 (AsmCore.word128OfBytesLE srcBytes (n.toNat - 16))
  -- Block 12 epilogue
  have hBlk12 : ∀ (regs : RegEnv),
      regGet regs 5 = some qFirst → regGet regs 4 = some qLast →
      BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 12
        [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] regs
        [.init dst .full (DstBytesWindow oldDst srcBytes rem span), .init src dq srcBytes] := by
    intro regs hR5 hR4
    buf_enter; buf_pure
    refine buf_step_regLoad_val hR5 ?_
    buf_pure
    refine buf_step_regLoad_val hR4 ?_
    refine buf_store_dst_window_w128 (off := 0) (bv64_add_zero_off dst) rfl hlenEq hlen64
      (by omega) ?_
    buf_pure
    refine buf_store_dst_window_w128 (off := n.toNat - 16)
      (by simp only [envGet, List.getD_cons_zero, hlast_bv]) rfl hlenEq hlen64 (by omega) ?_
    have hlo : min (min rem 0) (n.toNat - 16) = 0 := by omega
    have hhi : max (max span (0 + 16)) (n.toNat - 16 + 16) = srcBytes.length := by omega
    rw [hlo, hhi, dstBytesWindow_full hlenEq]
    buf_pure
    exact ⟨⟨regs, rfl⟩, rfl⟩
  -- Block 11 backward loop
  have hLoop : ∀ (r : Nat) (regs : RegEnv),
      1 ≤ r → r ≤ cnt →
      regGet regs 5 = some qFirst → regGet regs 4 = some qLast →
      BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 11
        [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64),
         .int .w64 (BitVec.ofNat 64 r),
         .int .w64 (dst + BitVec.ofNat 64 (rem + 16 * (r - 1))),
         .int .w64 (src + BitVec.ofNat 64 (rem + 16 * (r - 1)))] regs
        [.init dst .full (DstBytesWindow oldDst srcBytes (rem + 16 * r) span),
         .init src dq srcBytes] := by
    intro r
    induction r with
    | zero => intro _ h; omega
    | succ r' ih =>
      intro regs _ hr_hi hR5 hR4
      have hr_lt : r' + 1 < 2 ^ 64 := by omega
      let off := rem + 16 * r'
      have hoff_eq : rem + 16 * (r' + 1 - 1) = off := by omega
      buf_enter; buf_pure
      refine buf_load_init_w128 1 rfl (off := off)
        (by simp only [envGet, hoff_eq]; rfl) hlen64 (by omega) ?_
      buf_pure
      refine buf_store_dst_window_w128 (off := off)
        (by simp only [envGet, hoff_eq]; rfl) rfl hlenEq hlen64 (by omega) ?_
      have hmin : min (rem + 16 * (r' + 1)) off = off := by omega
      have hmax : max span (off + 16) = span := by omega
      rw [hmin, hmax]
      buf_pure; buf_branch
      · rename_i hT
        have hne : r' + 1 ≠ 1 := by intro h1; rw [h1] at hT; simp at hT
        have hr_sub : BitVec.ofNat 64 (r' + 1) - 1#64 = BitVec.ofNat 64 r' :=
          bv64_sub_eq_ofNat (c := 1) (by omega)
        have hd_next : (dst + BitVec.ofNat 64 (rem + 16 * (r' + 1 - 1))) + 18446744073709551600#64 =
            dst + BitVec.ofNat 64 (rem + 16 * (r' - 1)) := by
          rw [bv64_add_neg16 (by omega)]; congr 2; omega
        have hs_next : (src + BitVec.ofNat 64 (rem + 16 * (r' + 1 - 1))) + 18446744073709551600#64 =
            src + BitVec.ofNat 64 (rem + 16 * (r' - 1)) := by
          rw [bv64_add_neg16 (by omega)]; congr 2; omega
        rw [hr_sub, hd_next, hs_next]
        exact ih regs (by omega) (by omega) hR5 hR4
      · rename_i hF
        have hr0 : r' = 0 := by
          by_cases h0 : r' = 0
          · exact h0
          · exfalso
            have hbv := bv64_ofNat_beq_false hr_lt (by decide) (by omega : r' + 1 ≠ 1)
            simp [bne, hbv] at hF
        have hoff_rem : off = rem := by omega
        rw [hoff_rem]
        exact hBlk12 regs hR5 hR4
  -- Block 9 prologue → Block 10 → Block 11 loop
  buf_enter; buf_pure
  refine buf_load_init_w128 1 rfl (off := 0) (bv64_add_zero_off src) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 1 rfl (off := n.toNat - 16)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) hlen64 (by omega) ?_
  buf_pure; buf_branch
  · rename_i hT
    exfalso
    have hbv := bv64_ofNat_beq_false hcnt_lt (by decide) (by omega : cnt ≠ 0)
    rw [hcnt_bv, hbv] at hT
    exact Bool.false_ne_true hT
  · buf_enter; buf_pure
    have hd0 : ((n + dst) &&& 18446744073709551600#64) - 16#64 =
        dst + BitVec.ofNat 64 (rem + 16 * (cnt - 1)) := by
      rw [hend_bv, bv64_add_sub_ofNat (c := 16) (by omega)]; congr 2; omega
    simp only [hcnt_bv, hd0, bv64_add_sub_left]
    have h := hLoop cnt [none, none, none, none, some qLast, some qFirst, none, none]
      hcnt_pos (Nat.le_refl cnt) rfl rfl
    rwa [hspan_eq, dstBytesWindow_empty] at h

private theorem memmove_init_d2
    {dst src n : BitVec 64} {dq : Dfrac} {oldDst srcBytes : List (BitVec 8)}
    (hold : oldDst.length = n.toNat) (hlen : srcBytes.length = n.toNat)
    (hn_ge : 64 ≤ n.toNat) :
    BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 13
      [.int .w64 dst, .int .w64 src, .int .w64 n, .int .w64 (ab 0 + 128#64)]
      (initRegs zigMemmoveUninitPlan)
      [.init dst .full oldDst, .init src dq srcBytes] := by
  have hn_lt : n.toNat < 2 ^ 64 := n.isLt
  have hlenEq : oldDst.length = srcBytes.length := by omega
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by omega
  let head := 16 - src.toNat % 16; let cnt := (n.toNat - head) / 16
  have hhead_lo : 1 ≤ head := by omega
  have hhead_hi : head ≤ 16 := by omega
  have hcnt_pos : 1 ≤ cnt := by omega
  have hlast_bv : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hhead_bv : 16#64 - (src &&& 15#64) = BitVec.ofNat 64 head := d2_head_eq src
  have hrem_bv : n - BitVec.ofNat 64 head = BitVec.ofNat 64 (n.toNat - head) := bv64_sub_nat (c := head) (by omega)
  have hcnt_bv : BitVec.ofNat 64 (n.toNat - head) >>> 4 = BitVec.ofNat 64 cnt := lsr4_ofNat_eq (by omega)
  let qFirst := Val.v128 (AsmCore.word128OfBytesLE srcBytes 0)
  let qLast := Val.v128 (AsmCore.word128OfBytesLE srcBytes (n.toNat - 16))
  -- Block 15 epilogue
  have hBlk15 : ∀ (regs : RegEnv),
      regGet regs 6 = some qFirst → regGet regs 7 = some qLast →
      BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 15
        [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] regs
        [.init dst .full (DstBytesWindow oldDst srcBytes head (head + 16 * cnt)),
         .init src dq srcBytes] := by
    intro regs hR6 hR7
    buf_enter; buf_pure
    refine buf_step_regLoad_val hR6 ?_
    buf_pure
    refine buf_step_regLoad_val hR7 ?_
    buf_pure
    refine buf_store_dst_window_w128 (off := n.toNat - 16)
      (by simp only [envGet, List.getD_cons_zero, hlast_bv]) rfl hlenEq hlen64 (by omega) ?_
    refine buf_store_dst_window_w128 (off := 0) (bv64_add_zero_off dst) rfl hlenEq hlen64
      (by omega) ?_
    have hlo : min (min head (n.toNat - 16)) 0 = 0 := by omega
    have hhi : max (max (head + 16 * cnt) (n.toNat - 16 + 16)) (0 + 16) = srcBytes.length := by omega
    rw [hlo, hhi, dstBytesWindow_full hlenEq]
    buf_pure
    exact ⟨⟨regs, rfl⟩, rfl⟩
  -- Block 14 forward loop
  have hLoop : ∀ (r : Nat) (regs : RegEnv),
      1 ≤ r → r ≤ cnt →
      regGet regs 6 = some qFirst → regGet regs 7 = some qLast →
      BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 14
        [.int .w64 dst, .int .w64 src, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64),
         .int .w64 (BitVec.ofNat 64 (head + 16 * (cnt - r))),
         .int .w64 (BitVec.ofNat 64 r)] regs
        [.init dst .full (DstBytesWindow oldDst srcBytes head (head + 16 * (cnt - r))),
         .init src dq srcBytes] := by
    intro r
    induction r with
    | zero => intro _ h; omega
    | succ r' ih =>
      intro regs _ hr_hi hR6 hR7
      have hr_lt : r' + 1 < 2 ^ 64 := by omega
      let off := head + 16 * (cnt - (r' + 1))
      buf_enter; buf_pure
      refine buf_load_init_w128 1 rfl (off := off) rfl hlen64 (by omega) ?_
      buf_pure
      refine buf_store_dst_window_w128 (off := off) rfl rfl hlenEq hlen64 (by omega) ?_
      have hmin : min head off = head := by omega
      have hmax : max (head + 16 * (cnt - (r' + 1))) (off + 16) = off + 16 := by omega
      rw [hmin, hmax]
      buf_pure; buf_branch
      · rename_i hT
        have hne : r' + 1 ≠ 1 := by intro h1; rw [h1] at hT; simp at hT
        have hr_sub : BitVec.ofNat 64 (r' + 1) - 1#64 = BitVec.ofNat 64 r' :=
          bv64_sub_eq_ofNat (c := 1) (by omega)
        have hoff_next : BitVec.ofNat 64 (head + 16 * (cnt - (r' + 1))) + 16#64 =
            BitVec.ofNat 64 (head + 16 * (cnt - r')) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
          congr 1; omega
        have hoff_hi : off + 16 = head + 16 * (cnt - r') := by omega
        rw [hr_sub, hoff_next, hoff_hi]
        exact ih regs (by omega) (by omega) hR6 hR7
      · rename_i hF
        have hr0 : r' = 0 := by
          by_cases h0 : r' = 0
          · exact h0
          · exfalso
            have hbv := bv64_ofNat_beq_false hr_lt (by decide) (by omega : r' + 1 ≠ 1)
            simp [bne, hbv] at hF
        have hoff_fin : off + 16 = head + 16 * cnt := by omega
        rw [hoff_fin]
        exact hBlk15 regs hR6 hR7
  -- Block 13 prologue
  buf_enter; buf_pure
  refine buf_load_init_w128 1 rfl (off := 0) (bv64_add_zero_off src) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 1 rfl (off := n.toNat - 16)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) hlen64 (by omega) ?_
  buf_pure
  simp only [hhead_bv, hrem_bv, hcnt_bv]
  have hhead0 : head + 16 * (cnt - cnt) = head := by simp
  have h := hLoop cnt [none, none, none, none, none, none, some qFirst, some qLast]
    hcnt_pos (Nat.le_refl cnt) rfl rfl
  rwa [hhead0, dstBytesWindow_empty] at h

private theorem memmove_init_entry
    {dst src n : BitVec 64} {dq : Dfrac} {oldDst srcBytes : List (BitVec 8)}
    (hold : oldDst.length = n.toNat) (hlen : srcBytes.length = n.toNat)
    (hdst_le : dst.toNat + n.toNat ≤ 2 ^ 64) :
    BufReaches uninitPfn symAddr ab 0#64 (uninitStop dst src dq srcBytes) 0
      [.int .w64 dst, .int .w64 src, .int .w64 n] (initRegs zigMemmoveUninitPlan)
      [.init dst .full oldDst, .init src dq srcBytes] := by
  buf_enter; buf_pure; buf_branch
  · rename_i hgt15
    have hn_ge16 : 16 ≤ n.toNat := by
      simp only [BitVec.ult_iff_toNat_lt] at hgt15; change 15 < n.toNat at hgt15; omega
    buf_enter; buf_pure; buf_branch
    · rename_i hgt63
      have hn_ge64 : 64 ≤ n.toNat := by
        simp only [BitVec.ult_iff_toNat_lt] at hgt63; change 63 < n.toNat at hgt63; omega
      buf_enter; buf_pure; buf_branch
      · exact memmove_init_d2 hold hlen hn_ge64
      · exact memmove_init_d1 hold hlen hdst_le hn_ge64
    · rename_i hle63
      have hn_le63 : n.toNat ≤ 63 := by
        simp only [BitVec.ult_iff_toNat_lt] at hle63; change ¬ (63 < n.toNat) at hle63; omega
      exact memmove_init_blk5 hold hlen hn_ge16 hn_le63
  · rename_i hle15
    have hn_le15 : n.toNat ≤ 15 := by
      simp only [BitVec.ult_iff_toNat_lt] at hle15; change ¬ (15 < n.toNat) at hle15; omega
    buf_enter; buf_pure; buf_branch
    · rename_i hgt3
      have hn_ge4 : 4 ≤ n.toNat := by
        simp only [BitVec.ult_iff_toNat_lt] at hgt3; change 3 < n.toNat at hgt3; omega
      exact memmove_init_blk6 hold hlen hn_ge4 hn_le15
    · rename_i hle3
      have hn_le3 : n.toNat ≤ 3 := by
        simp only [BitVec.ult_iff_toNat_lt] at hle3; change ¬ (3 < n.toNat) at hle3; omega
      buf_enter; buf_pure; buf_branch
      · rename_i heq0
        have hn0 : n.toNat = 0 := by simp only [beq_iff_eq] at heq0; rw [heq0]; rfl
        have hEq : oldDst = srcBytes := by
          rw [hn0] at hold hlen
          cases oldDst <;> cases srcBytes <;> simp at hold hlen ⊢
        rw [hEq]
        exact memmove_init_blk7
      · rename_i hne0
        have hn_ge1 : 1 ≤ n.toNat := by
          simp only [beq_iff_eq] at hne0
          have : n.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h); omega
        exact memmove_init_blk3 hold hlen hn_ge1 hn_le3

end Helpers

public section

/-- Arbitrary-`CodeAtom` `AbiCallOk` proof for disjoint uninitialized `memmove` via ProofLib V5
    Tier 1 (`Mem2Reg` + `BufReaches`, `abiCallOk_of_funcIR_buf_noTpidr` +
    `Reaches.materialize_uninit`). -/
theorem zigMemmove_uninit_v4_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dq : Dfrac) (srcBytes : List (BitVec 8))
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec tplCc3_1 144 (zigMemmoveUninitV4Spec dq srcBytes)) := by
  let ctx := CodeAtomLoaded atom pl
  let pl' := constAtomAddrPlacement atom.id pl
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) zigMemmove_ccTable
  have hCodeCanon : ctx ⊢ CodeAtomLoaded u_zigMemmoveAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  have hVen : ctx ⊢ AtomVeneersLoaded u_zigMemmoveAtom pl' :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := zigMemmove_lowerSound onExit pl' ctx envCtx hCodeCanon hVen
  have hInit : ∀ oldDst : List (BitVec 8),
      AbiCallOk onExit (pl.atomAddr atom.id) ctx
        (V4CallSpec.toAbiSpec tplCc3_1 144 (zigMemmoveInitV4Spec dq oldDst srcBytes)) := by
    intro oldDst
    have hAbi : AbiCallOk onExit (pl.atomAddr atom.id) ctx
        (V4CallSpec.toAbiSpec zigMemmove_cc
          (zigMemmove_hints.frameSize + zigMemmove_hints.maxCalleeStack)
          (zigMemmoveInitV4Spec dq oldDst srcBytes)) := by
      refine abiCallOk_of_funcIR_buf_noTpidr (plan := zigMemmoveUninitPlan)
        zigMemmoveUninitPlan_valid rfl hLower (zigMemmoveInitV4Spec dq oldDst srcBytes) ?_
      intro args ab
      dsimp only [zigMemmoveInitV4Spec]
      split
      · rename_i dst src n
        refine pure_sepConj_elim_left fun ⟨hold, hlen, hdst_le, _⟩ => ?_
        refine bufWitness_intro (F := emp) (memmove_init_entry (dq := dq) hold hlen hdst_le) ?_ ?_
        · simp only [interpBufMem, interpBufCell]
          change (ptsTo dst .full oldDst ∗ ptsTo src dq srcBytes) ⊢
            (ptsTo dst .full oldDst ∗ ptsTo src dq srcBytes ∗ emp) ∗ emp
          sep_perm
        · simp only [interpBufMem, interpBufCell]
          change ((ptsTo dst .full srcBytes ∗ ptsTo src dq srcBytes ∗ emp) ∗ emp) ⊢
            ptsTo dst .full srcBytes ∗ ptsTo src dq srcBytes ∗ ⌜True⌝
          exact Entails.trans (pure_sepConj_intro_left trivial Entails.rfl) (by sep_perm)
      · exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
    exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  change Reaches onExit (pl.atomAddr atom.id)
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜srcBytes.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
        rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
       ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBytes)) _
  refine Reaches.assert_pure
    (φ := srcBytes.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hlen, hdst_le, hsrc_le⟩ => ?_
  refine Reaches.mono_pre
    (by sep_cancel : _ ⊢ ptsToUninit rb.x0 rb.x2.toNat ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x1 dq srcBytes)) ?_
  refine Reaches.materialize_uninit rb.x0 rb.x2.toNat fun oldDst hold => ?_
  have hBase := (AbiCallOk.def_iff.mp (hInit oldDst)) rb cap hsp hcap
  refine Reaches.mono_pre ?_ hBase
  change (ptsTo rb.x0 .full oldDst ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x1 dq srcBytes)) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜oldDst.length = rb.x2.toNat ∧ srcBytes.length = rb.x2.toNat ∧
        rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
       ptsTo rb.x0 .full oldDst ∗ ptsTo rb.x1 dq srcBytes))
  have hp : oldDst.length = rb.x2.toNat ∧ srcBytes.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64 :=
    ⟨hold, hlen, hdst_le, hsrc_le⟩
  exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)

end

end VerifiedLibraries.Musl.Proofs
