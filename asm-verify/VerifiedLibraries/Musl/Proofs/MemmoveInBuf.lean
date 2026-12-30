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
# Overlapping Single-Buffer ProofLib V5 Tier-1 Proof (`VerifiedLibraries.Musl.Proofs.MemmoveInBuf`)

Verifies arbitrary overlapping or non-overlapping shifts `(dstOff, srcOff, n)` inside a single
buffer `ptsTo buf .full bufBytes` against the out-of-source generated certificate
`VerifiedLibraries.Musl.Generated.MemmoveV4` (`zigMemmove_lowerSound`, `NoTpidr`):
1. Promotes all `8 × 16` B slots of the 128-byte local scratch alloca into pure registers via
   `Mem2Reg` (`zigMemmovePlanFor zigMemmove_l2`, `kept := []`).
2. Executes all six paths (`n = 0`, `1..3`, `4..15`, `16..63`, forward `D2` loop, backward `D1`
   loop) purely in `BufReaches` over a single mutable cell `[BufCell.init buf .full bufBytes]`.
3. Exports `zigMemmove_inbuf_v4_ok` via `abiCallOk_of_funcIR_buf_noTpidr`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Proofs

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.MemmoveV4

public section

@[expose] def zigMemmoveInBufV4Spec (buf : BitVec 64) (bufBytes : List (BitVec 8))
    (dstOff srcOff : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜dst = buf + BitVec.ofNat 64 dstOff ∧
          src = buf + BitVec.ofNat 64 srcOff ∧
          dstOff + n.toNat ≤ bufBytes.length ∧
          srcOff + n.toNat ≤ bufBytes.length ∧
          buf.toNat + bufBytes.length ≤ 2 ^ 64⌝ ∗
        ptsTo buf .full bufBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 _, .int .w64 n], [.int .w64 ret] =>
        ptsTo buf .full
          (AtomSep.Pure.writeSlice bufBytes dstOff
            (AtomSep.Pure.readSlice bufBytes srcOff n.toNat)) ∗
        ⌜ret = dst⌝
    | _, _ => ⌜False⌝

end

/-! ## Private Tier-1 `Mem2Reg` + `BufReaches` Proof -/

private def zigMemmoveInBufPlan : Mem2RegPlan := zigMemmovePlanFor zigMemmove_l2

private theorem zigMemmoveInBufPlan_valid :
    checkMem2Reg zigMemmove_l2 zigMemmoveInBufPlan = true := by
  decide

section Helpers

variable {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}

private abbrev inbufPfn : PromotedFn := promoteFn zigMemmove_l2 zigMemmoveInBufPlan

private abbrev inbufStop (buf dst : BitVec 64) (bufBytes : List (BitVec 8))
    (dstOff srcOff nNat : Nat) : StepOutcome → BufMem → Prop :=
  fun out m' =>
    (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧
    m' = [.init buf .full (writeSlice bufBytes dstOff (readSlice bufBytes srcOff nNat))]

private theorem zigMemmove_inbuf_blk7
    {buf dst : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff nNat : Nat}
    {regs : RegEnv} :
    BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff nNat) 7
      [.int .w64 dst] regs
      [.init buf .full (writeSlice bufBytes dstOff (readSlice bufBytes srcOff nNat))] := by
  buf_enter
  buf_pure
  exact ⟨⟨regs, rfl⟩, rfl⟩

private theorem zigMemmove_inbuf_blk3
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {regs : RegEnv}
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hlen64 : bufBytes.length ≤ 2 ^ 64)
    (hn_lo : 1 ≤ n.toNat) (hn_hi : n.toNat ≤ 3) :
    BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 3
      [.int .w64 dst, .int .w64 src, .int .w64 n] regs
      [.init buf .full bufBytes] := by
  have hhalf : n >>> 1 = BitVec.ofNat 64 (n.toNat / 2) := bv64_lsr1_fin64 (by omega)
  have hn1 : n - 1#64 = BitVec.ofNat 64 (n.toNat - 1) := bv64_sub_nat (c := 1) (by omega)
  buf_enter; buf_pure
  refine buf_load_init_slice 0 rfl (off := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 0 rfl (off := srcOff + (n.toNat - 1))
    (by simp only [envGet, hsrc, hn1, bv64_off_add]; rfl) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 0 rfl (off := srcOff + n.toNat / 2)
    (by simp only [envGet, hsrc, hhalf, bv64_off_add]; rfl) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  conv => arg 1; rw [← inBufWindow_empty bufBytes dstOff srcOff 0]
  refine buf_store_inbuf_window (off := 0)
    (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl hlen64 (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_inbuf_window (off := n.toNat / 2)
    (by simp only [envGet, hdst, hhalf, bv64_off_add]; rfl) rfl hlen64 (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_inbuf_window (off := n.toNat - 1)
    (by simp only [envGet, hdst, hn1, bv64_off_add]; rfl) rfl hlen64 (by simp only [MemW.bytes]; omega) ?_
  have hlo : min (min (min 0 0) (n.toNat / 2)) (n.toNat - 1) = 0 := by omega
  have hhi : max (max (max 0 (0 + MemW.w8.bytes)) (n.toNat / 2 + MemW.w8.bytes))
      (n.toNat - 1 + MemW.w8.bytes) = n.toNat := by simp only [MemW.bytes]; omega
  rw [hlo, hhi, inBufWindow_full]
  buf_pure
  exact ⟨⟨regs, rfl⟩, rfl⟩

private theorem zigMemmove_inbuf_blk6
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {regs : RegEnv}
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hlen64 : bufBytes.length ≤ 2 ^ 64)
    (hn_lo : 4 ≤ n.toNat) (hn_hi : n.toNat ≤ 15) :
    BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 6
      [.int .w64 dst, .int .w64 src, .int .w64 n] regs
      [.init buf .full bufBytes] := by
  let m4 := ((n.toNat / 2) / 4) * 4; let k4 := n.toNat - 4 - m4
  obtain ⟨hm4_bnd, hk4_bnd, hm4_le4, hk4_le, hmax_le, hn4_le, hmax_eq⟩ := caseB_bounds hn_lo hn_hi
  have hn4 : n - 4#64 = BitVec.ofNat 64 (n.toNat - 4) := bv64_sub_nat (c := 4) (by omega)
  have hm4_bv : (n >>> 1) &&& 4#64 = BitVec.ofNat 64 m4 := bv64_lsr1_and4 (by omega)
  have hk4_bv : (n - 4#64) - ((n >>> 1) &&& 4#64) = BitVec.ofNat 64 k4 := by
    rw [hn4, hm4_bv]; exact bv64_sub_eq_ofNat (n := n.toNat - 4) (c := m4) (by omega)
  buf_enter; buf_pure
  refine buf_load_init_slice 0 rfl (off := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 0 rfl (off := srcOff + (n.toNat - 4))
    (by simp only [envGet, hsrc, hn4, bv64_off_add]; rfl) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 0 rfl (off := srcOff + m4)
    (by simp only [envGet, hsrc, hm4_bv, bv64_off_add]; rfl) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_load_init_slice 0 rfl (off := srcOff + k4)
    (by simp only [envGet, hsrc, hk4_bv, bv64_off_add]; rfl) hlen64
    (by simp only [MemW.bytes]; omega) ?_
  conv => arg 1; rw [← inBufWindow_empty bufBytes dstOff srcOff 0]
  refine buf_store_inbuf_window (off := 0)
    (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl hlen64 (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_inbuf_window (off := m4)
    (by simp only [envGet, hdst, hm4_bv, bv64_off_add]; rfl) rfl hlen64 (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_inbuf_window (off := k4)
    (by simp only [envGet, hdst, hk4_bv, bv64_off_add]; rfl) rfl hlen64 (by simp only [MemW.bytes]; omega) ?_
  buf_pure
  refine buf_store_inbuf_window (off := n.toNat - 4)
    (by simp only [envGet, hdst, hn4, bv64_off_add]; rfl) rfl hlen64 (by simp only [MemW.bytes]; omega) ?_
  have hlo : min (min (min (min 0 0) m4) k4) (n.toNat - 4) = 0 := by omega
  have hhi : max (max (max (max 0 (0 + MemW.w32.bytes)) (m4 + MemW.w32.bytes))
      (k4 + MemW.w32.bytes)) (n.toNat - 4 + MemW.w32.bytes) = n.toNat := by
    simp only [MemW.bytes]; omega
  rw [hlo, hhi, inBufWindow_full]
  buf_br
  exact zigMemmove_inbuf_blk7

private theorem zigMemmove_inbuf_blk5
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hlen64 : bufBytes.length ≤ 2 ^ 64)
    (hn_lo : 16 ≤ n.toNat) (hn_hi : n.toNat ≤ 63) :
    BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 5
      [.int .w64 dst, .int .w64 src, .int .w64 n] (initRegs zigMemmoveInBufPlan)
      [.init buf .full bufBytes] := by
  let m16 := ((n.toNat / 2) / 16) * 16; let k16 := n.toNat - 16 - m16
  obtain ⟨hm16_bnd, hk16_bnd, hm16_le16, hk16_le, hmax_le, hn16_le, hmax_eq⟩ := caseC_bounds hn_lo hn_hi
  have hn16 : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hm16_bv : (n >>> 1) &&& 16#64 = BitVec.ofNat 64 m16 := bv64_lsr1_and16 (by omega)
  have hk16_bv : (n - 16#64) - ((n >>> 1) &&& 16#64) = BitVec.ofNat 64 k16 := by
    rw [hn16, hm16_bv]; exact bv64_sub_eq_ofNat (n := n.toNat - 16) (c := m16) (by omega)
  buf_enter; buf_pure
  refine buf_load_init_w128 0 rfl (off := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 0 rfl (off := srcOff + (n.toNat - 16))
    (by simp only [envGet, hsrc, hn16, bv64_off_add]; rfl) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 0 rfl (off := srcOff + m16)
    (by simp only [envGet, hsrc, hm16_bv, bv64_off_add]; rfl) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 0 rfl (off := srcOff + k16)
    (by simp only [envGet, hsrc, hk16_bv, bv64_off_add]; rfl) hlen64 (by omega) ?_
  conv => arg 1; rw [← inBufWindow_empty bufBytes dstOff srcOff 0]
  refine buf_store_inbuf_window_w128 (off := 0)
    (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl hlen64 (by omega) ?_
  buf_pure
  refine buf_store_inbuf_window_w128 (off := m16)
    (by simp only [envGet, hdst, hm16_bv, bv64_off_add]; rfl) rfl hlen64 (by omega) ?_
  buf_pure
  refine buf_store_inbuf_window_w128 (off := k16)
    (by simp only [envGet, hdst, hk16_bv, bv64_off_add]; rfl) rfl hlen64 (by omega) ?_
  buf_pure
  refine buf_store_inbuf_window_w128 (off := n.toNat - 16)
    (by simp only [envGet, hdst, hn16, bv64_off_add]; rfl) rfl hlen64 (by omega) ?_
  have hlo : min (min (min (min 0 0) m16) k16) (n.toNat - 16) = 0 := by omega
  have hhi : max (max (max (max 0 (0 + 16)) (m16 + 16))
      (k16 + 16)) (n.toNat - 16 + 16) = n.toNat := by omega
  rw [hlo, hhi, inBufWindow_full]
  buf_pure
  exact ⟨⟨_, rfl⟩, rfl⟩

private theorem zigMemmove_inbuf_d2
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hlen64 : bufBytes.length ≤ 2 ^ 64)
    (hn_ge : 64 ≤ n.toNat) (hle : dstOff ≤ srcOff) :
    BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 13
      [.int .w64 dst, .int .w64 src, .int .w64 n, .int .w64 (ab 0 + 128#64)]
      (initRegs zigMemmoveInBufPlan)
      [.init buf .full bufBytes] := by
  let head := 16 - src.toNat % 16; let cnt0 := (n.toNat - head) / 16; let hiEnd := head + 16 * cnt0
  have hhead_lo : 1 ≤ head := by omega
  have hhead_hi : head ≤ 16 := by omega
  have hcnt0_ge : 3 ≤ cnt0 := by omega
  have hhiEnd_lo : n.toNat - 16 ≤ hiEnd := by omega
  have hhiEnd_hi : hiEnd ≤ n.toNat := by omega
  have hn16 : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hhead_bv : 16#64 - (src &&& 15#64) = BitVec.ofNat 64 head := d2_head_eq src
  have hrem_bv : n - BitVec.ofNat 64 head = BitVec.ofNat 64 (n.toNat - head) := bv64_sub_nat (c := head) (by omega)
  have hcnt0_bv : BitVec.ofNat 64 (n.toNat - head) >>> 4 = BitVec.ofNat 64 cnt0 :=
    lsr4_ofNat_eq (by have := n.isLt; omega)
  let qFirst := Val.v128 (AsmCore.word128OfBytesLE bufBytes (srcOff + 0))
  let qLast := Val.v128 (AsmCore.word128OfBytesLE bufBytes (srcOff + (n.toNat - 16)))
  -- Block 15 epilogue
  have hBlk15 : ∀ (regs : RegEnv),
      regGet regs 6 = some qFirst → regGet regs 7 = some qLast →
      BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 15
        [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] regs
        [.init buf .full (InBufWindow bufBytes dstOff srcOff head hiEnd)] := by
    intro regs hR6 hR7
    buf_enter; buf_pure
    refine buf_step_regLoad_val hR6 ?_
    buf_pure
    refine buf_step_regLoad_val hR7 ?_
    buf_pure
    refine buf_store_inbuf_window_w128 (off := n.toNat - 16)
      (by simp only [envGet, hdst, hn16, bv64_off_add]; rfl) rfl hlen64 (by omega) ?_
    refine buf_store_inbuf_window_w128 (off := 0)
      (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl hlen64 (by omega) ?_
    have hlo : min (min head (n.toNat - 16)) 0 = 0 := by omega
    have hhi : max (max hiEnd (n.toNat - 16 + 16)) (0 + 16) = n.toNat := by omega
    rw [hlo, hhi, inBufWindow_full]
    buf_pure
    exact ⟨⟨regs, rfl⟩, rfl⟩
  -- Block 14 loop
  have hLoop : ∀ (rem off : Nat) (regs : RegEnv),
      1 ≤ rem → head ≤ off → off + 16 * rem = hiEnd →
      regGet regs 6 = some qFirst → regGet regs 7 = some qLast →
      BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 14
        [.int .w64 dst, .int .w64 src, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64),
         .int .w64 (BitVec.ofNat 64 off), .int .w64 (BitVec.ofNat 64 rem)] regs
        [.init buf .full (InBufWindow bufBytes dstOff srcOff head off)] := by
    intro rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ rem' ih =>
      intro off regs _ hoff_ge hoff_eq hR6 hR7
      have hrem_lt : rem' + 1 < 2 ^ 64 := by have := n.isLt; omega
      have hwin_len := inBufWindow_length (bufBs := bufBytes) (dstOff := dstOff) (srcOff := srcOff)
        hoff_ge (by omega) (by omega)
      buf_enter; buf_pure
      refine buf_load_init_w128 0 rfl (off := srcOff + off)
        (by simp only [envGet, hsrc, bv64_off_add]; rfl) (by rw [hwin_len]; exact hlen64)
        (by rw [hwin_len]; omega) ?_
      have hread : AsmCore.word128OfBytesLE (InBufWindow bufBytes dstOff srcOff head off) (srcOff + off) =
          AsmCore.word128OfBytesLE bufBytes (srcOff + off) :=
        word128OfBytesLE_eq_of_readSlice_eq
          (inBufWindow_read_fwd hle hoff_ge (by omega) (by omega) (Nat.le_refl off))
      buf_pure
      refine buf_store_inbuf_window_w128 (off := off)
        (by simp only [envGet, hdst, bv64_off_add]; rfl)
        (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, hread])
        hlen64 (by omega) ?_
      have hmin : min head off = head := Nat.min_eq_left hoff_ge
      have hmax : max off (off + 16) = off + 16 := by omega
      rw [hmin, hmax]
      buf_pure; buf_branch
      · rename_i hT
        have hne : rem' + 1 ≠ 1 := by
          intro h1; rw [h1] at hT; simp at hT
        have hrem_sub : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' :=
          bv64_sub_eq_ofNat (n := rem' + 1) (c := 1) (by omega)
        have hoff_add : BitVec.ofNat 64 off + 16#64 = BitVec.ofNat 64 (off + 16) := by
          rw [← BitVec.ofNat_add]
        rw [hrem_sub, hoff_add]
        exact ih (off + 16) regs (by omega) (by omega) (by omega) hR6 hR7
      · rename_i hF
        have h0 : rem' = 0 := by
          by_cases h0 : rem' = 0
          · exact h0
          · exfalso
            have hbv := bv64_ofNat_beq_false hrem_lt (by decide) (by omega : rem' + 1 ≠ 1)
            simp [bne, hbv] at hF
        have hhi : off + 16 = hiEnd := by omega
        rw [hhi]
        exact hBlk15 regs hR6 hR7
  -- Block 13 prologue
  buf_enter; buf_pure
  refine buf_load_init_w128 0 rfl (off := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 0 rfl (off := srcOff + (n.toNat - 16))
    (by simp only [envGet, hsrc, hn16, bv64_off_add]; rfl) hlen64 (by omega) ?_
  buf_pure
  simp only [hhead_bv, hrem_bv, hcnt0_bv]
  conv => arg 9; rw [← inBufWindow_empty bufBytes dstOff srcOff head]
  exact hLoop cnt0 head _ (by omega) (Nat.le_refl head) rfl rfl rfl

private theorem zigMemmove_inbuf_d1
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hbuf_bnd : buf.toNat + bufBytes.length ≤ 2 ^ 64)
    (hn_ge : 64 ≤ n.toNat) (hlt : srcOff < dstOff) :
    BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 9
      [.int .w64 dst, .int .w64 src, .int .w64 n, .int .w64 (ab 0 + 128#64)]
      (initRegs zigMemmoveInBufPlan)
      [.init buf .full bufBytes] := by
  have hlen64 : bufBytes.length ≤ 2 ^ 64 := by omega
  have hdst_toNat : dst.toNat = buf.toNat + dstOff := by
    rw [hdst, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  let span := n.toNat - (dst.toNat + n.toNat) % 16
  let cnt0 := span / 16; let loEnd := span % 16
  have hspan_lo : n.toNat - 15 ≤ span := by omega
  have hspan_hi : span ≤ n.toNat := by omega
  have hspan_lt : span < 2 ^ 64 := by have := n.isLt; omega
  have hcnt0_ge : 3 ≤ cnt0 := by omega
  have hcnt0_lt : cnt0 < 2 ^ 64 := by omega
  have hloEnd_lt : loEnd < 16 := Nat.mod_lt _ (by decide)
  have hn16 : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have halign_eq : (n + dst) &&& 18446744073709551600#64 = dst + BitVec.ofNat 64 span := by
    conv => lhs; lhs; lhs; rw [bv64_toNat_self n]
    exact d1_align_down_eq_le hn_ge n.isLt (by omega)
  have hspan_bv : ((n + dst) &&& 18446744073709551600#64) - dst = BitVec.ofNat 64 span := by
    rw [halign_eq]; exact bv64_add_sub_left dst (BitVec.ofNat 64 span)
  have hcnt0_bv : (BitVec.ofNat 64 span) >>> 4 = BitVec.ofNat 64 cnt0 := lsr4_ofNat_eq hspan_lt
  let qFirst := Val.v128 (AsmCore.word128OfBytesLE bufBytes (srcOff + 0))
  let qLast := Val.v128 (AsmCore.word128OfBytesLE bufBytes (srcOff + (n.toNat - 16)))
  -- Block 12 epilogue
  have hBlk12 : ∀ (regs : RegEnv),
      regGet regs 5 = some qFirst → regGet regs 4 = some qLast →
      BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 12
        [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] regs
        [.init buf .full (InBufWindow bufBytes dstOff srcOff loEnd span)] := by
    intro regs hR5 hR4
    buf_enter; buf_pure
    refine buf_step_regLoad_val hR5 ?_
    buf_pure
    refine buf_step_regLoad_val hR4 ?_
    refine buf_store_inbuf_window_w128 (off := 0)
      (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl hlen64 (by omega) ?_
    buf_pure
    refine buf_store_inbuf_window_w128 (off := n.toNat - 16)
      (by simp only [envGet, hdst, hn16, bv64_off_add]; rfl) rfl hlen64 (by omega) ?_
    have hlo : min (min loEnd 0) (n.toNat - 16) = 0 := by omega
    have hhi : max (max span (0 + 16)) (n.toNat - 16 + 16) = n.toNat := by omega
    rw [hlo, hhi, inBufWindow_full]
    buf_pure
    exact ⟨⟨regs, rfl⟩, rfl⟩
  -- Block 11 backward loop
  have hLoop : ∀ (rem lo : Nat) (regs : RegEnv),
      1 ≤ rem → 16 * rem ≤ lo → lo ≤ span → lo - 16 * rem = loEnd →
      regGet regs 5 = some qFirst → regGet regs 4 = some qLast →
      BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 11
        [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64),
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 (dst + BitVec.ofNat 64 (lo - 16)),
         .int .w64 (src + BitVec.ofNat 64 (lo - 16))] regs
        [.init buf .full (InBufWindow bufBytes dstOff srcOff lo span)] := by
    intro rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ rem' ih =>
      intro lo regs _ hlo_ge hlo_le hlo_eq hR5 hR4
      have hrem_lt : rem' + 1 < 2 ^ 64 := by omega
      have hwin_len := inBufWindow_length (bufBs := bufBytes) (dstOff := dstOff) (srcOff := srcOff)
        hlo_le (by omega) (by omega)
      buf_enter; buf_pure
      refine buf_load_init_w128 0 rfl (off := srcOff + (lo - 16))
        (by simp only [envGet, hsrc, bv64_off_add]; rfl) (by rw [hwin_len]; exact hlen64)
        (by rw [hwin_len]; omega) ?_
      have hread : AsmCore.word128OfBytesLE (InBufWindow bufBytes dstOff srcOff lo span) (srcOff + (lo - 16)) =
          AsmCore.word128OfBytesLE bufBytes (srcOff + (lo - 16)) :=
        word128OfBytesLE_eq_of_readSlice_eq
          (inBufWindow_read_bwd (by omega) hlo_le (by omega) (by omega) (by omega))
      buf_pure
      refine buf_store_inbuf_window_w128 (off := lo - 16)
        (by simp only [envGet, hdst, bv64_off_add]; rfl)
        (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, hread])
        hlen64 (by omega) ?_
      have hmin : min lo (lo - 16) = lo - 16 := by omega
      have hmax : max span (lo - 16 + 16) = span := by omega
      rw [hmin, hmax]
      buf_pure; buf_branch
      · rename_i hT
        have hne : rem' + 1 ≠ 1 := by
          intro h1; rw [h1] at hT; simp at hT
        have hrem_sub : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' :=
          bv64_sub_eq_ofNat (n := rem' + 1) (c := 1) (by omega)
        have hdst_step := bv64_add_neg16 (base := dst) (off := lo - 16) (by omega)
        have hsrc_step := bv64_add_neg16 (base := src) (off := lo - 16) (by omega)
        rw [hrem_sub, hdst_step, hsrc_step]
        exact ih (lo - 16) regs (by omega) (by omega) (by omega) (by omega) hR5 hR4
      · rename_i hF
        have h0 : rem' = 0 := by
          by_cases h0 : rem' = 0
          · exact h0
          · exfalso
            have hbv := bv64_ofNat_beq_false hrem_lt (by decide) (by omega : rem' + 1 ≠ 1)
            simp [bne, hbv] at hF
        have hlo_fin : lo - 16 = loEnd := by omega
        rw [hlo_fin]
        exact hBlk12 regs hR5 hR4
  -- Block 9 prologue → Block 10 → Block 11 loop
  buf_enter; buf_pure
  refine buf_load_init_w128 0 rfl (off := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) hlen64 (by omega) ?_
  buf_pure
  refine buf_load_init_w128 0 rfl (off := srcOff + (n.toNat - 16))
    (by simp only [envGet, hsrc, hn16, bv64_off_add]; rfl) hlen64 (by omega) ?_
  buf_pure; buf_branch
  · rename_i hT
    exfalso
    have hbv := bv64_ofNat_beq_false hcnt0_lt (by decide) (by omega : cnt0 ≠ 0)
    rw [hspan_bv, hcnt0_bv, hbv] at hT
    exact Bool.false_ne_true hT
  · buf_enter; buf_pure
    have hdst_init : ((n + dst) &&& 18446744073709551600#64) - 16#64 =
        dst + BitVec.ofNat 64 (span - 16) := by
      rw [halign_eq]; exact bv64_add_sub_ofNat (c := 16) (by omega)
    have hsrc_init : src + ((((n + dst) &&& 18446744073709551600#64) - 16#64) - dst) =
        src + BitVec.ofNat 64 (span - 16) := by rw [hdst_init, bv64_add_sub_left]
    rw [hsrc_init, hdst_init, hspan_bv, hcnt0_bv]
    conv => arg 9; rw [← inBufWindow_empty bufBytes dstOff srcOff span]
    exact hLoop cnt0 span _ (by omega) (by omega) (Nat.le_refl span) (by omega) rfl rfl

private theorem zigMemmove_inbuf_entry
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hbuf_bnd : buf.toNat + bufBytes.length ≤ 2 ^ 64) :
    BufReaches inbufPfn symAddr ab 0#64 (inbufStop buf dst bufBytes dstOff srcOff n.toNat) 0
      [.int .w64 dst, .int .w64 src, .int .w64 n] (initRegs zigMemmoveInBufPlan)
      [.init buf .full bufBytes] := by
  have hlen64 : bufBytes.length ≤ 2 ^ 64 := by omega
  buf_enter; buf_pure; buf_branch
  · rename_i h15T
    have hn16 : 16 ≤ n.toNat := by
      simp only [BitVec.ult_iff_toNat_lt] at h15T; change 15 < n.toNat at h15T; omega
    buf_enter; buf_pure; buf_branch
    · rename_i h63T
      have hn64 : 64 ≤ n.toNat := by
        simp only [BitVec.ult_iff_toNat_lt] at h63T; change 63 < n.toNat at h63T; omega
      have hdst_toNat : dst.toNat = buf.toNat + dstOff := by
        rw [hdst, BitVec.toNat_add, BitVec.toNat_ofNat]
        change (buf.toNat + dstOff % 2 ^ 64) % 2 ^ 64 = buf.toNat + dstOff
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsrc_toNat : src.toNat = buf.toNat + srcOff := by
        rw [hsrc, BitVec.toNat_add, BitVec.toNat_ofNat]
        change (buf.toNat + srcOff % 2 ^ 64) % 2 ^ 64 = buf.toNat + srcOff
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      buf_enter; buf_pure; buf_branch
      · rename_i hgeT
        have hle : dstOff ≤ srcOff := by simp only [BitVec.ule_iff_toNat_le] at hgeT; omega
        exact zigMemmove_inbuf_d2 hdst hsrc hdst_bnd hsrc_bnd hlen64 hn64 hle
      · rename_i hgeF
        have hlt : srcOff < dstOff := by simp only [BitVec.ule_iff_toNat_le] at hgeF; omega
        exact zigMemmove_inbuf_d1 hdst hsrc hdst_bnd hsrc_bnd hbuf_bnd hn64 hlt
    · rename_i h63F
      have hn63 : n.toNat ≤ 63 := by
        simp only [BitVec.ult_iff_toNat_lt] at h63F; change ¬ (63 < n.toNat) at h63F; omega
      exact zigMemmove_inbuf_blk5 hdst hsrc hdst_bnd hsrc_bnd hlen64 hn16 hn63
  · rename_i h15F
    have hn15 : n.toNat ≤ 15 := by
      simp only [BitVec.ult_iff_toNat_lt] at h15F; change ¬ (15 < n.toNat) at h15F; omega
    buf_enter; buf_pure; buf_branch
    · rename_i h3T
      have hn4 : 4 ≤ n.toNat := by
        simp only [BitVec.ult_iff_toNat_lt] at h3T; change 3 < n.toNat at h3T; omega
      exact zigMemmove_inbuf_blk6 hdst hsrc hdst_bnd hsrc_bnd hlen64 hn4 hn15
    · rename_i h3F
      have hn3 : n.toNat ≤ 3 := by
        simp only [BitVec.ult_iff_toNat_lt] at h3F; change ¬ (3 < n.toNat) at h3F; omega
      buf_enter; buf_pure; buf_branch
      · rename_i h0T
        have hn0 : n.toNat = 0 := by simp only [beq_iff_eq] at h0T; rw [h0T]; rfl
        have hBytesZ : bufBytes = writeSlice bufBytes dstOff (readSlice bufBytes srcOff n.toNat) := by
          rw [hn0, readSlice_zero_eq, writeSlice_nil_eq]
        conv => arg 9; rw [hBytesZ]
        exact zigMemmove_inbuf_blk7
      · rename_i h0F
        have hn1 : 1 ≤ n.toNat := by
          simp only [beq_iff_eq] at h0F
          have : n.toNat ≠ 0 := fun h => h0F (BitVec.eq_of_toNat_eq h); omega
        exact zigMemmove_inbuf_blk3 hdst hsrc hdst_bnd hsrc_bnd hlen64 hn1 hn3

end Helpers

public section

/-- Arbitrary-`CodeAtom` `AbiCallOk` proof for overlapping single-buffer `memmove` via ProofLib V5
    Tier 1 (`Mem2Reg` + `BufReaches`, `abiCallOk_of_funcIR_buf_noTpidr`). -/
theorem zigMemmove_inbuf_v4_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (buf : BitVec 64) (bufBytes : List (BitVec 8))
    (dstOff srcOff : Nat)
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec tplCc3_1 144 (zigMemmoveInBufV4Spec buf bufBytes dstOff srcOff)) := by
  let ctx := CodeAtomLoaded atom pl
  let pl' := constAtomAddrPlacement atom.id pl
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) zigMemmove_ccTable
  have hCodeCanon : ctx ⊢ CodeAtomLoaded u_zigMemmoveAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  have hVen : ctx ⊢ AtomVeneersLoaded u_zigMemmoveAtom pl' :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := zigMemmove_lowerSound onExit pl' ctx envCtx hCodeCanon hVen
  have hAbi : AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (V4CallSpec.toAbiSpec zigMemmove_cc
        (zigMemmove_hints.frameSize + zigMemmove_hints.maxCalleeStack)
        (zigMemmoveInBufV4Spec buf bufBytes dstOff srcOff)) := by
    refine abiCallOk_of_funcIR_buf_noTpidr (plan := zigMemmoveInBufPlan)
      zigMemmoveInBufPlan_valid rfl hLower (zigMemmoveInBufV4Spec buf bufBytes dstOff srcOff) ?_
    intro args ab
    dsimp only [zigMemmoveInBufV4Spec]
    split
    · rename_i dst src n
      refine pure_sepConj_elim_left fun ⟨hdst, hsrc, hdst_bnd, hsrc_bnd, hbuf_bnd⟩ => ?_
      refine bufWitness_intro (F := emp)
        (zigMemmove_inbuf_entry hdst hsrc hdst_bnd hsrc_bnd hbuf_bnd) ?_ ?_
      · simp only [interpBufMem, interpBufCell]
        change ptsTo buf .full bufBytes ⊢ (ptsTo buf .full bufBytes ∗ emp) ∗ emp
        sep_perm
      · simp only [interpBufMem, interpBufCell]
        change ((ptsTo buf .full _ ∗ emp) ∗ emp) ⊢ ptsTo buf .full _ ∗ ⌜True⌝
        exact Entails.trans (pure_sepConj_intro_left trivial Entails.rfl) (by sep_perm)
    · exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

end

end VerifiedLibraries.Musl.Proofs
