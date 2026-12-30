/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.MemcpyV4

/-!
# Musl `memcpy` Proof (`VerifiedLibraries.Musl.Proofs.Memcpy`)

Verifies `memcpyAtom` across all five size paths (`n = 0`, `1 ≤ n ≤ 3`, `4 ≤ n ≤ 15`,
`16 ≤ n ≤ 63`, and `n ≥ 64` aligned 16-byte SIMD loop) against `memcpySpec` and
`memcpyUninitSpec` (for arbitrary `dq : Dfrac`) using ProofLib V5 Tier 1 (`BufReaches` +
`Mem2RegPlan.empty`) over the out-of-source generated `NoTpidr` certificate (`Generated/MemcpyV4`),
and registers `@[fn_spec "memcpy"]` contracts.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.MemcpyV4

/-! ## 1. Pure Slice-Overwrite & Bitvector Arithmetic Helpers -/

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (hbnd : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  unfold updateBytes
  rw [List.length_append, List.length_append, List.length_take_of_le (by omega), List.length_drop]
  omega

private theorem updateBytes_copy_prefix {curBs srcBs : List (BitVec 8)} {k off w : Nat}
    (hlen : curBs.length = srcBs.length)
    (hpref : curBs.take k = srcBs.take k)
    (hk_le : k ≤ srcBs.length) (hoff_le : off ≤ k) (hbnd : off + w ≤ srcBs.length) :
    (updateBytes curBs off ((srcBs.drop off).take w)).take (max k (off + w)) =
      srcBs.take (max k (off + w)) := by
  have hrl : ((srcBs.drop off).take w).length = w := by simp; omega
  have hlen' : (updateBytes curBs off ((srcBs.drop off).take w)).length = srcBs.length := by
    rw [updateBytes_length (by rw [hrl]; omega), hlen]
  have hmax_le : max k (off + w) ≤ srcBs.length := by omega
  apply List.ext_getElem
  · simp [hlen', hmax_le]
  · intro i hi1 hi2
    have hi : i < max k (off + w) := by simp [hmax_le] at hi2; exact hi2
    have hcur_eq : ∀ j (hj : j < k), curBs[j]'(by omega) = srcBs[j]'(by omega) := fun j hj => by
      have h := congrArg (fun l => l[j]?) hpref
      simp [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem (by omega : j < curBs.length),
            List.getElem?_eq_getElem (by omega : j < srcBs.length)] at h
      exact h
    have htlen : (curBs.take off).length = off := by simp [hlen]; omega
    simp only [List.getElem_take, updateBytes]
    by_cases h1 : i < off
    · rw [List.getElem_append_left (by simp [htlen]; omega),
          List.getElem_append_left (by omega), List.getElem_take]
      exact hcur_eq i (by omega)
    · by_cases h2 : i < off + w
      · rw [List.getElem_append_left (by simp [htlen, hrl]; omega),
            List.getElem_append_right (by omega)]
        simp only [htlen, List.getElem_take, List.getElem_drop]; congr 1; omega
      · rw [List.getElem_append_right (by simp [htlen, hrl]; omega)]
        simp only [List.length_append, htlen, hrl, List.getElem_drop]
        have hidx : off + w + (i - (off + w)) = i := by omega
        simp only [hidx]; exact hcur_eq i (by omega)

private theorem eq_of_take_length {curBs srcBs : List (BitVec 8)}
    (hlen : curBs.length = srcBs.length)
    (hpref : curBs.take srcBs.length = srcBs.take srcBs.length) :
    curBs = srcBs := by
  have h1 : curBs.take srcBs.length = curBs := by rw [← hlen, List.take_length]
  rw [h1, List.take_length] at hpref; exact hpref

private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; arg 1; rw [(Nat.sub_add_cancel hle).symm]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem bv64_ult_const_true {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat) (h : (BitVec.ofNat 64 c).ult x = true) :
    c + 1 ≤ len := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, decide_eq_true_eq] at h; omega

private theorem bv64_ult_const_false {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat) (h : ¬((BitVec.ofNat 64 c).ult x = true)) :
    len ≤ c := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, decide_eq_true_eq] at h; omega

private theorem bv64_and_15_lt (x : BitVec 64) : (x &&& 15#64).toNat < 16 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 4 - 1) < 16
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x.toNat (by decide)

private theorem bv64_ofNat_lsr4 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> 4 = BitVec.ofNat 64 (a / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha)]

private theorem offsets_1_3_fin :
    ∀ k : Fin 4, 1 ≤ k.val →
      let n := k.val; let off1 := (BitVec.ofNat 64 n >>> 1).toNat; let off2 := n - 1
      off1 + 1 ≤ n ∧ off2 + 1 ≤ n ∧ off1 ≤ 1 ∧ off2 ≤ max 1 (off1 + 1) ∧
      max (max (max 0 (0 + 1)) (off1 + 1)) (off2 + 1) = n := by decide

private theorem offsets_4_15_fin :
    ∀ k : Fin 16, 4 ≤ k.val →
      let n := k.val; let off1 := ((BitVec.ofNat 64 n >>> 1) &&& 4#64).toNat
      let off3 := n - 4; let off2 := off3 - off1
      off1 ≤ off3 ∧ off1 ≤ 4 ∧ off1 + 4 ≤ n ∧ off2 ≤ max 4 (off1 + 4) ∧ off2 + 4 ≤ n ∧
      off3 ≤ max (max 4 (off1 + 4)) (off2 + 4) ∧ off3 + 4 ≤ n ∧
      max (max (max (max 0 (0 + 4)) (off1 + 4)) (off2 + 4)) (off3 + 4) = n := by decide

private theorem offsets_16_63_fin :
    ∀ k : Fin 64, 16 ≤ k.val →
      let n := k.val; let off1 := ((BitVec.ofNat 64 n >>> 1) &&& 16#64).toNat
      let off3 := n - 16; let off2 := off3 - off1
      off1 ≤ off3 ∧ off1 ≤ 16 ∧ off1 + 16 ≤ n ∧ off2 ≤ max 16 (off1 + 16) ∧ off2 + 16 ≤ n ∧
      off3 ≤ max (max 16 (off1 + 16)) (off2 + 16) ∧ off3 + 16 ≤ n ∧
      max (max (max (max 0 (0 + 16)) (off1 + 16)) (off2 + 16)) (off3 + 16) = n := by decide

private theorem ge64_arith {n low : Nat} (hn : 64 ≤ n) (hlow : low < 16) :
    let head := 16 - low; let rem := n - head; let extra := rem / 16 - 1
    head ≤ 16 ∧ head ≤ n ∧ rem / 16 = extra + 1 ∧
    head + 16 * (extra + 1) ≤ n ∧ n - 16 ≤ head + 16 * (extra + 1) :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem bufCell_write_copy (dst : BitVec 64) (curBs srcBs : List (BitVec 8))
    (off : Nat) (w : MemW)
    (hBound : curBs.length ≤ 2 ^ 64) (hRange : off + w.bytes ≤ curBs.length)
    (hSrcRange : off + w.bytes ≤ srcBs.length) :
    (BufCell.init dst .full curBs).write (dst + BitVec.ofNat 64 off) w
        (Val.decodeLE w ((srcBs.drop off).take w.bytes)) =
      some [.init dst .full (updateBytes curBs off ((srcBs.drop off).take w.bytes))] := by
  rw [BufCell.write_init_at dst curBs off w _ hBound hRange,
    Val.encodeLE_decodeLE w (by simp; omega)]

private theorem bufCell_write_copy_zero (dst : BitVec 64) (curBs srcBs : List (BitVec 8))
    (w : MemW)
    (hBound : curBs.length ≤ 2 ^ 64) (hRange : w.bytes ≤ curBs.length)
    (hSrcRange : w.bytes ≤ srcBs.length) :
    (BufCell.init dst .full curBs).write dst w
        (Val.decodeLE w (srcBs.take w.bytes)) =
      some [.init dst .full (updateBytes curBs 0 ((srcBs.drop 0).take w.bytes))] := by
  rw [BufCell.write_init_zero dst curBs w _ hBound hRange,
    Val.encodeLE_decodeLE w (by simp; omega), List.drop_zero]

/-! ## 2. ProofLib V5 Tier 1 (`BufReaches`) Verification of All Five `memcpy_l2` Paths -/

private def memcpyV4Spec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
      ⌜dstBs.length = n.toNat ∧ srcBs.length = n.toNat ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full dstBs ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [.int .w64 ret0] =>
      ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜ret0 = dst⌝
    | _, _ => ⌜False⌝

private theorem memcpy_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) (dst src n : BitVec 64)
    (hdst_len : dstBs.length = n.toNat) (hsrc_len : srcBs.length = n.toNat) :
    BufReaches (promoteFn memcpy_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧
        m' = [.init dst .full srcBs, .init src dq srcBs])
      0 [.int .w64 dst, .int .w64 src, .int .w64 n] (initRegs Mem2RegPlan.empty)
      [.init dst .full dstBs, .init src dq srcBs] := by
  let pfn := promoteFn memcpy_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧
    m' = [.init dst .full srcBs, .init src dq srcBs]
  have hn_eq : n = BitVec.ofNat 64 srcBs.length := hsrc_len ▸ bv64_eq_ofNat_toNat n
  have hn_lt : srcBs.length < 2 ^ 64 := hsrc_len ▸ n.isLt
  have hlenEq : dstBs.length = srcBs.length := hdst_len.trans hsrc_len.symm
  have hStepInv : ∀ (curBs : List (BitVec 8)) (k off w : Nat),
      curBs.length = srcBs.length → curBs.take k = srcBs.take k →
      k ≤ srcBs.length → off ≤ k → off + w ≤ srcBs.length →
      let curBs' := updateBytes curBs off ((srcBs.drop off).take w)
      curBs'.length = srcBs.length ∧
      curBs'.take (max k (off + w)) = srcBs.take (max k (off + w)) := fun curBs k off w hl hp hk ho hb =>
    ⟨(updateBytes_length (by simp [hl]; omega)).trans hl,
      updateBytes_copy_prefix hl hp hk ho hb⟩
  -- Block 6: shared return block
  have hBlk6 : ∀ curBs : List (BitVec 8),
      curBs.length = srcBs.length → curBs.take srcBs.length = srcBs.take srcBs.length →
      BufReaches pfn symAddr ab 0#64 Stop 6 [.int .w64 dst] []
        [.init dst .full curBs, .init src dq srcBs] := by
    intro curBs hl hp
    buf_enter; buf_pure
    exact ⟨⟨[], rfl⟩, by rw [eq_of_take_length hl hp]⟩
  -- Block 10: `n ≥ 64` tail (last 16 bytes + return)
  have hBlk10 : ∀ (k : Nat) (curBs : List (BitVec 8)),
      16 ≤ srcBs.length → srcBs.length - 16 ≤ k → k ≤ srcBs.length →
      curBs.length = srcBs.length → curBs.take k = srcBs.take k →
      BufReaches pfn symAddr ab 0#64 Stop 10
        [.int .w64 dst, .int .w64 src, .int .w64 n] []
        [.init dst .full curBs, .init src dq srcBs] := by
    intro k curBs hn_lo hk_lo hk_hi hl hp
    have htail_bv : n - 16#64 = BitVec.ofNat 64 (srcBs.length - 16) := hn_eq ▸ bv64_ofNat_sub hn_lo
    let bs' := updateBytes curBs (srcBs.length - 16) ((srcBs.drop (srcBs.length - 16)).take 16)
    obtain ⟨hl', hp'⟩ := hStepInv curBs k (srcBs.length - 16) 16 hl hp hk_hi hk_lo (by omega)
    rw [show max k (srcBs.length - 16 + 16) = srcBs.length by omega] at hp'
    buf_enter; buf_pure
    buf_load 1
    · rw [htail_bv]
      exact BufCell.read_init_at src dq srcBs (srcBs.length - 16) .w128 (by omega) (by dsimp [MemW.bytes]; omega)
    buf_pure
    buf_store 0
    · rw [htail_bv]
      exact bufCell_write_copy dst curBs srcBs (srcBs.length - 16) .w128 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
    buf_pure
    exact ⟨⟨[], rfl⟩, by simp only [List.cons_append, List.nil_append]; rw [eq_of_take_length hl' hp']⟩
  -- Block 9: `n ≥ 64` aligned 16-byte SIMD loop
  have hBlk9 : ∀ (extra curOff k : Nat) (curBs : List (BitVec 8)),
      16 ≤ srcBs.length → k ≤ srcBs.length → curOff ≤ k →
      curOff + 16 * (extra + 1) ≤ srcBs.length →
      srcBs.length - 16 ≤ curOff + 16 * (extra + 1) →
      curBs.length = srcBs.length → curBs.take k = srcBs.take k →
      BufReaches pfn symAddr ab 0#64 Stop 9
        [.int .w64 dst, .int .w64 src, .int .w64 n,
         .int .w64 (BitVec.ofNat 64 (extra + 1)),
         .int .w64 (dst + BitVec.ofNat 64 curOff),
         .int .w64 (src + BitVec.ofNat 64 curOff)]
        [] [.init dst .full curBs, .init src dq srcBs] := by
    intro extra
    induction extra with
    | zero =>
      intro curOff k curBs hn_lo hk_le hcur_le hloop_bnd htail_le hl hp
      let bs' := updateBytes curBs curOff ((srcBs.drop curOff).take 16)
      obtain ⟨hl', hp'⟩ := hStepInv curBs k curOff 16 hl hp hk_le hcur_le (by omega)
      buf_enter; buf_pure
      buf_load 1
      · exact BufCell.read_init_at src dq srcBs curOff .w128 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · exact bufCell_write_copy dst curBs srcBs curOff .w128 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_branch
      · rename_i hT; simp at hT
      · exact hBlk10 (max k (curOff + 16)) bs' hn_lo (by omega) (by omega) hl' hp'
    | succ extra' ih =>
      intro curOff k curBs hn_lo hk_le hcur_le hloop_bnd htail_le hl hp
      let bs' := updateBytes curBs curOff ((srcBs.drop curOff).take 16)
      obtain ⟨hl', hp'⟩ := hStepInv curBs k curOff 16 hl hp hk_le hcur_le (by omega)
      buf_enter; buf_pure
      buf_load 1
      · exact BufCell.read_init_at src dq srcBs curOff .w128 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · exact bufCell_write_copy dst curBs srcBs curOff .w128 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_branch
      · have hsub : BitVec.ofNat 64 (extra' + 1 + 1) - 1#64 = BitVec.ofNat 64 (extra' + 1) := by
          simpa using bv64_ofNat_sub (a := extra' + 1 + 1) (b := 1) (by omega)
        have hdst_next : dst + BitVec.ofNat 64 curOff + 16#64 = dst + BitVec.ofNat 64 (curOff + 16) := by simp
        have hsrc_next : src + BitVec.ofNat 64 curOff + 16#64 = src + BitVec.ofNat 64 (curOff + 16) := by simp
        rw [hsub, hdst_next, hsrc_next]
        exact ih (curOff + 16) (max k (curOff + 16)) bs' hn_lo (by omega) (by omega)
          (by omega) (by omega) hl' hp'
      · rename_i hF
        exfalso
        have hEq : BitVec.ofNat 64 (extra' + 1 + 1) = 1#64 := by simpa using hF
        have ht := congrArg BitVec.toNat hEq
        simp [Nat.mod_eq_of_lt (by omega : extra' + 1 + 1 < 2 ^ 64)] at ht
  -- Entry dispatch tree (`0` → `{1, 4}` → `{2, 7, 5, 8}` → `{6, 3}`)
  buf_enter; buf_pure
  buf_branch
  · -- `16 ≤ n` → Block 4
    rename_i hgt15
    have hge16 : 16 ≤ srcBs.length := bv64_ult_const_true (c := 15) (by decide) hsrc_len hgt15
    buf_enter; buf_pure
    buf_branch
    · -- `64 ≤ n` → Block 8 → Block 9 → Block 10
      rename_i hgt63
      have hn_lo : 64 ≤ srcBs.length := bv64_ult_const_true (c := 63) (by decide) hsrc_len hgt63
      let low := (src &&& 15#64).toNat; let head := 16 - low
      let rem := srcBs.length - head; let extra := rem / 16 - 1
      have hlow_lt : low < 16 := bv64_and_15_lt src
      obtain ⟨hhead_le16, hhead_le_n, hiters_eq, hloop_bnd, htail_le⟩ := ge64_arith hn_lo hlow_lt
      have hhead_bv : 16#64 - (src &&& 15#64) = BitVec.ofNat 64 head := by
        rw [bv64_eq_ofNat_toNat (src &&& 15#64)]; exact bv64_ofNat_sub (Nat.le_of_lt hlow_lt)
      have hrem_bv : n - BitVec.ofNat 64 head = BitVec.ofNat 64 rem := hn_eq ▸ bv64_ofNat_sub hhead_le_n
      have hiters_bv : (n - (16#64 - (src &&& 15#64))) >>> 4 =
          BitVec.ofNat 64 (extra + 1) := by rw [hhead_bv, hrem_bv, bv64_ofNat_lsr4 (by omega), hiters_eq]
      let bs1 := updateBytes dstBs 0 ((srcBs.drop 0).take 16)
      have h1 := hStepInv dstBs 0 0 16 hlenEq (by simp) (by omega) (by omega) (by omega)
      have hl1 : bs1.length = srcBs.length := h1.1
      have hp1 : bs1.take (max 0 (0 + 16)) = srcBs.take (max 0 (0 + 16)) := h1.2
      buf_enter; buf_pure
      buf_load 1
      · exact BufCell.read_init_zero src dq srcBs .w128 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · exact bufCell_write_copy_zero dst dstBs srcBs .w128 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      rw [hiters_bv, hhead_bv]
      exact hBlk9 extra head (max 0 (0 + 16)) bs1 (by omega) (by omega) (by omega)
        hloop_bnd htail_le hl1 hp1
    · -- `16 ≤ n ≤ 63` → Block 5 → Block 6
      rename_i hle63_b
      have hn_hi : srcBs.length ≤ 63 := bv64_ult_const_false (c := 63) (by decide) hsrc_len hle63_b
      let off1 := ((BitVec.ofNat 64 srcBs.length >>> 1) &&& 16#64).toNat
      let off3 := srcBs.length - 16; let off2 := off3 - off1
      have hfin := offsets_16_63_fin ⟨srcBs.length, by omega⟩ hge16; dsimp only at hfin
      rcases hfin with ⟨hoff1_le3, hoff1_le16, hoff1_bnd, hoff2_le, hoff2_bnd, hoff3_le, hoff3_bnd, hmax_end⟩
      have hoff1_bv : (n >>> 1) &&& 16#64 = BitVec.ofNat 64 off1 := by rw [hn_eq]; exact bv64_eq_ofNat_toNat _
      have hoff3_bv : n - 16#64 = BitVec.ofNat 64 off3 := hn_eq ▸ bv64_ofNat_sub hge16
      have hoff2_bv : (n - 16#64) - ((n >>> 1) &&& 16#64) = BitVec.ofNat 64 off2 := by
        rw [hoff3_bv, hoff1_bv]; exact bv64_ofNat_sub hoff1_le3
      let bs1 := updateBytes dstBs 0 ((srcBs.drop 0).take 16)
      have h1 := hStepInv dstBs 0 0 16 hlenEq (by simp) (by omega) (by omega) (by omega)
      have hl1 : bs1.length = srcBs.length := h1.1
      have hp1 : bs1.take (max 0 (0 + 16)) = srcBs.take (max 0 (0 + 16)) := h1.2
      let bs2 := updateBytes bs1 off1 ((srcBs.drop off1).take 16)
      have h2 := hStepInv bs1 (max 0 (0 + 16)) off1 16 hl1 hp1 (by omega) (by omega) hoff1_bnd
      have hl2 : bs2.length = srcBs.length := h2.1
      have hp2 : bs2.take (max (max 0 (0 + 16)) (off1 + 16)) = srcBs.take (max (max 0 (0 + 16)) (off1 + 16)) := h2.2
      let bs3 := updateBytes bs2 off2 ((srcBs.drop off2).take 16)
      have h3 := hStepInv bs2 (max (max 0 (0 + 16)) (off1 + 16)) off2 16 hl2 hp2 (by omega) (by omega) hoff2_bnd
      have hl3 : bs3.length = srcBs.length := h3.1
      have hp3 : bs3.take (max (max (max 0 (0 + 16)) (off1 + 16)) (off2 + 16)) = srcBs.take (max (max (max 0 (0 + 16)) (off1 + 16)) (off2 + 16)) := h3.2
      let bs4 := updateBytes bs3 off3 ((srcBs.drop off3).take 16)
      have h4 := hStepInv bs3 (max (max (max 0 (0 + 16)) (off1 + 16)) (off2 + 16)) off3 16 hl3 hp3 (by omega) (by omega) hoff3_bnd
      have hl4 : bs4.length = srcBs.length := h4.1
      have hp4 : bs4.take srcBs.length = srcBs.take srcBs.length := by
        rw [← hmax_end]; exact h4.2
      buf_enter; buf_pure
      buf_load 1
      · exact BufCell.read_init_zero src dq srcBs .w128 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_load 1
      · rw [hoff3_bv]
        exact BufCell.read_init_at src dq srcBs off3 .w128 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · exact bufCell_write_copy_zero dst dstBs srcBs .w128 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_load 1
      · rw [hoff1_bv]
        exact BufCell.read_init_at src dq srcBs off1 .w128 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · rw [hoff1_bv]
        exact bufCell_write_copy dst bs1 srcBs off1 .w128 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_load 1
      · rw [hoff2_bv]
        exact BufCell.read_init_at src dq srcBs off2 .w128 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · rw [hoff2_bv]
        exact bufCell_write_copy dst bs2 srcBs off2 .w128 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · rw [hoff3_bv]
        exact bufCell_write_copy dst bs3 srcBs off3 .w128 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      exact hBlk6 bs4 hl4 hp4
  · -- `n ≤ 15` → Block 1
    rename_i hle15_b
    have hle15 : srcBs.length ≤ 15 := bv64_ult_const_false (c := 15) (by decide) hsrc_len hle15_b
    buf_enter; buf_pure
    buf_branch
    · -- `4 ≤ n ≤ 15` → Block 7
      rename_i hgt3
      have hn_lo : 4 ≤ srcBs.length := bv64_ult_const_true (c := 3) (by decide) hsrc_len hgt3
      let off1 := ((BitVec.ofNat 64 srcBs.length >>> 1) &&& 4#64).toNat
      let off3 := srcBs.length - 4; let off2 := off3 - off1
      have hfin := offsets_4_15_fin ⟨srcBs.length, by omega⟩ hn_lo; dsimp only at hfin
      rcases hfin with ⟨hoff1_le3, hoff1_le4, hoff1_bnd, hoff2_le, hoff2_bnd, hoff3_le, hoff3_bnd, hmax_end⟩
      have hoff1_bv : (n >>> 1) &&& 4#64 = BitVec.ofNat 64 off1 := by rw [hn_eq]; exact bv64_eq_ofNat_toNat _
      have hoff3_bv : n - 4#64 = BitVec.ofNat 64 off3 := hn_eq ▸ bv64_ofNat_sub hn_lo
      have hoff2_bv : (n - 4#64) - ((n >>> 1) &&& 4#64) = BitVec.ofNat 64 off2 := by
        rw [hoff3_bv, hoff1_bv]; exact bv64_ofNat_sub hoff1_le3
      let bs1 := updateBytes dstBs 0 ((srcBs.drop 0).take 4)
      have h1 := hStepInv dstBs 0 0 4 hlenEq (by simp) (by omega) (by omega) (by omega)
      have hl1 : bs1.length = srcBs.length := h1.1
      have hp1 : bs1.take (max 0 (0 + 4)) = srcBs.take (max 0 (0 + 4)) := h1.2
      let bs2 := updateBytes bs1 off1 ((srcBs.drop off1).take 4)
      have h2 := hStepInv bs1 (max 0 (0 + 4)) off1 4 hl1 hp1 (by omega) (by omega) hoff1_bnd
      have hl2 : bs2.length = srcBs.length := h2.1
      have hp2 : bs2.take (max (max 0 (0 + 4)) (off1 + 4)) = srcBs.take (max (max 0 (0 + 4)) (off1 + 4)) := h2.2
      let bs3 := updateBytes bs2 off2 ((srcBs.drop off2).take 4)
      have h3 := hStepInv bs2 (max (max 0 (0 + 4)) (off1 + 4)) off2 4 hl2 hp2 (by omega) (by omega) hoff2_bnd
      have hl3 : bs3.length = srcBs.length := h3.1
      have hp3 : bs3.take (max (max (max 0 (0 + 4)) (off1 + 4)) (off2 + 4)) = srcBs.take (max (max (max 0 (0 + 4)) (off1 + 4)) (off2 + 4)) := h3.2
      let bs4 := updateBytes bs3 off3 ((srcBs.drop off3).take 4)
      have h4 := hStepInv bs3 (max (max (max 0 (0 + 4)) (off1 + 4)) (off2 + 4)) off3 4 hl3 hp3 (by omega) (by omega) hoff3_bnd
      have hl4 : bs4.length = srcBs.length := h4.1
      have hp4 : bs4.take srcBs.length = srcBs.take srcBs.length := by
        rw [← hmax_end]; exact h4.2
      buf_enter; buf_pure
      buf_load 1
      · exact BufCell.read_init_zero src dq srcBs .w32 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · exact bufCell_write_copy_zero dst dstBs srcBs .w32 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_load 1
      · rw [hoff1_bv]
        exact BufCell.read_init_at src dq srcBs off1 .w32 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · rw [hoff1_bv]
        exact bufCell_write_copy dst bs1 srcBs off1 .w32 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_load 1
      · rw [hoff2_bv]
        exact BufCell.read_init_at src dq srcBs off2 .w32 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_load 1
      · rw [hoff3_bv]
        exact BufCell.read_init_at src dq srcBs off3 .w32 (by omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · rw [hoff2_bv]
        exact bufCell_write_copy dst bs2 srcBs off2 .w32 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      buf_store 0
      · rw [hoff3_bv]
        exact bufCell_write_copy dst bs3 srcBs off3 .w32 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
      buf_pure
      exact ⟨⟨[], rfl⟩, by
        simp only [List.cons_append, List.nil_append]
        exact congrArg (fun x => [BufCell.init dst .full x, BufCell.init src dq srcBs]) (eq_of_take_length hl4 hp4)⟩
    · -- `n ≤ 3` → Block 2
      rename_i hle3_b
      have hle3 : srcBs.length ≤ 3 := bv64_ult_const_false (c := 3) (by decide) hsrc_len hle3_b
      buf_enter; buf_pure
      buf_branch
      · -- `n = 0` → Block 6
        rename_i hzero
        have hlen0 : srcBs.length = 0 := by simpa [LawfulBEq.eq_of_beq hzero] using hsrc_len
        exact hBlk6 dstBs hlenEq (by simp [hlen0])
      · -- `1 ≤ n ≤ 3` → Block 3
        rename_i hnz
        have hn_lo : 1 ≤ srcBs.length := Nat.pos_of_ne_zero fun hz => by
          have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hsrc_len, hz]; rfl)
          rw [hn0] at hnz; contradiction
        let off1 := (BitVec.ofNat 64 srcBs.length >>> 1).toNat
        let off2 := srcBs.length - 1
        have hfin := offsets_1_3_fin ⟨srcBs.length, by omega⟩ hn_lo; dsimp only at hfin
        rcases hfin with ⟨hoff1_bnd, hoff2_bnd, hoff1_le, hoff2_le, hmax_end⟩
        have hoff1_bv : n >>> 1 = BitVec.ofNat 64 off1 := by rw [hn_eq]; exact bv64_eq_ofNat_toNat _
        have hoff2_bv : n - 1#64 = BitVec.ofNat 64 off2 := hn_eq ▸ bv64_ofNat_sub hn_lo
        let bs1 := updateBytes dstBs 0 ((srcBs.drop 0).take 1)
        have h1 := hStepInv dstBs 0 0 1 hlenEq (by simp) (by omega) (by omega) (by omega)
        have hl1 : bs1.length = srcBs.length := h1.1
        have hp1 : bs1.take (max 0 (0 + 1)) = srcBs.take (max 0 (0 + 1)) := h1.2
        let bs2 := updateBytes bs1 off1 ((srcBs.drop off1).take 1)
        have h2 := hStepInv bs1 (max 0 (0 + 1)) off1 1 hl1 hp1 (by omega) (by omega) hoff1_bnd
        have hl2 : bs2.length = srcBs.length := h2.1
        have hp2 : bs2.take (max (max 0 (0 + 1)) (off1 + 1)) = srcBs.take (max (max 0 (0 + 1)) (off1 + 1)) := h2.2
        let bs3 := updateBytes bs2 off2 ((srcBs.drop off2).take 1)
        have h3 := hStepInv bs2 (max (max 0 (0 + 1)) (off1 + 1)) off2 1 hl2 hp2 (by omega) (by omega) hoff2_bnd
        have hl3 : bs3.length = srcBs.length := h3.1
        have hp3 : bs3.take srcBs.length = srcBs.take srcBs.length := by
          rw [← hmax_end]; exact h3.2
        buf_enter
        buf_load 1
        · exact BufCell.read_init_zero src dq srcBs .w8 (by omega) (by dsimp [MemW.bytes]; omega)
        buf_pure
        buf_load 1
        · rw [hoff2_bv]
          exact BufCell.read_init_at src dq srcBs off2 .w8 (by omega) (by dsimp [MemW.bytes]; omega)
        buf_store 0
        · exact bufCell_write_copy_zero dst dstBs srcBs .w8 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
        buf_pure
        buf_load 1
        · rw [hoff1_bv]
          exact BufCell.read_init_at src dq srcBs off1 .w8 (by omega) (by dsimp [MemW.bytes]; omega)
        buf_pure
        buf_store 0
        · rw [hoff1_bv]
          exact bufCell_write_copy dst bs1 srcBs off1 .w8 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
        buf_pure
        buf_store 0
        · rw [hoff2_bv]
          exact bufCell_write_copy dst bs2 srcBs off2 .w8 (by omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega)
        buf_pure
        exact ⟨⟨[], rfl⟩, by
          simp only [List.cons_append, List.nil_append]
          exact congrArg (fun x => [BufCell.init dst .full x, BufCell.init src dq srcBs]) (eq_of_take_length hl3 hp3)⟩

private theorem memcpy_l2_ct_ok :
    checkV4FnCt memcpy_l2 [true, true, true] true = true := by
  decide +kernel

/-- Zero-reproof V5 CT lift of `memcpy_bufReaches`: upgrades the entire 62-instruction
    `compiler_rt.memcpyFast` body into `.traced` `wpTracedFn` pinned to `canonicalV4IrDelta`
    depending only on `(dst, src, n)` (both `dstBs` and `srcBs` remain completely secret). -/
private theorem memcpy_wpTracedFn_ct
    (envCtx : Arm64EnvCtx) (callRec : TracedCallHandler SepProp AsmCore.RegWidth)
    (callInd : TracedCallIndEnv SepProp AsmCore.RegWidth)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (ab : AllocaId → BitVec 64) (dq : Dfrac)
    (dstBs srcBs : List (BitVec 8)) (dst src n : BitVec 64)
    (hdst_len : dstBs.length = n.toNat) (hsrc_len : srcBs.length = n.toNat)
    (F : SepProp) (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List Arm64.Effect → Prop)
    (hPost : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F) ⊢ post [.int .w64 dst]) :
    (AtomSep.Effects.ctUnboundedCtx ∗ ditOwn .discarded true ∗ ptsTo dst .full dstBs ∗ ptsTo src dq srcBs ∗ F) ⊢
      wpTracedFn arm64TracedArch envCtx ({} : Arm64CallCfg) callRec callInd memcpy_l2 ab
        (fun rs delta =>
          ⌜delta = canonicalV4IrDelta memcpy_l2 (arm64V4Arch.symAddr envCtx) ab 0#64
            [some (.int .w64 dst), some (.int .w64 src), some (.int .w64 n)]⌝ ∗ post rs)
        (fun rs delta =>
          ⌜delta = canonicalV4IrDelta memcpy_l2 (arm64V4Arch.symAddr envCtx) ab 0#64
            [some (.int .w64 dst), some (.int .w64 src), some (.int .w64 n)]⌝ ∗ tailPost rs)
        onExit [.int .w64 dst, .int .w64 src, .int .w64 n] [] := by
  have h := bufReaches_to_wpTracedFn_ct (envCtx := envCtx) (cfg := ({} : Arm64CallCfg))
    (raw := BufRawSem.empty) (callRec := callRec) (callInd := callInd)
    (fn := memcpy_l2) (ab := ab) (entryPub := [true, true, true])
    (args := [.int .w64 dst, .int .w64 src, .int .w64 n])
    (rets := [.int .w64 dst])
    (m₀ := [.init dst .full dstBs, .init src dq srcBs])
    (m₁ := [.init dst .full srcBs, .init src dq srcBs])
    (F := F) (post := post) (tailPost := tailPost) (onExit := onExit)
    hCallMono memcpy_l2_ct_ok rfl
    (memcpy_bufReaches (arm64V4Arch.symAddr envCtx) ab dq dstBs srcBs dst src n hdst_len hsrc_len)
    (by
      refine Entails.trans ?_ hPost
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
      sep_perm)
  refine Entails.trans ?_ h
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
  sep_perm

/-! ## 3. Top-Level `memcpy` Atom & `@[fn_spec "memcpy"]` Contracts -/

public section

/-- `memcpyAtom` satisfies `memcpySpec dq dstBs srcBs`. -/
theorem memcpy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memcpy_ccTable
  have hLower := memcpy_lowerSound onExit pl (CodeAtomLoaded memcpyAtom pl) envCtx
    (Entails.refl _) (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty _) rfl (by dsimp only [memcpySpec, memcpy_hints]; omega) hLower
    (memcpyV4Spec dq dstBs srcBs) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun args ab => ?_
  dsimp only [memcpyV4Spec]
  split
  · rename_i dst src n
    refine pure_sepConj_elim_left fun ⟨hdst_len, hsrc_len, _, _⟩ => ?_
    refine bufWitness_intro (m₀ := [.init dst .full dstBs, .init src dq srcBs])
      (m₁ := [.init dst .full srcBs, .init src dq srcBs])
      (F := emp) (rets := [.int .w64 dst])
      (memcpy_bufReaches envCtx.symAddr ab dq dstBs srcBs dst src n hdst_len hsrc_len)
      (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
          exact sepConj_mono_right _ (pure_sepConj_intro_right trivial (Entails.refl _)))
  · exact pure_elim False.elim

/-- `memcpyAtom` satisfies `memcpyUninitSpec dq srcBs`. -/
theorem memcpy_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  intro rb cap hsp hcap
  dsimp only [memcpyUninitSpec]
  refine Reaches.mono_pre
    (P' := ptsToUninit rb.x0 rb.x2.toNat ∗
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ⌜srcBs.length = rb.x2.toNat ∧
          rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo rb.x1 dq srcBs)) (by sep_perm) ?_
  refine Reaches.materialize_uninit rb.x0 rb.x2.toNat fun dstBs hdst_len => ?_
  refine Reaches.mono_pre ?_ (memcpy_atom_ok onExit pl dq dstBs srcBs rb cap hsp hcap)
  dsimp only [memcpySpec]
  refine Entails.trans (Q := ⌜srcBs.length = rb.x2.toNat ∧
        rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs))
    (by sep_perm) (pure_sepConj_elim_left fun h =>
      Entails.trans (pure_sepConj_intro_left (And.intro hdst_len h) Entails.rfl) (by sep_perm))

@[fn_spec "memcpy"]
theorem memcpy_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  rw [hsym]; exact memcpy_uninit_atom_ok onExit pl dq srcBs

@[fn_spec "memcpy"]
theorem memcpy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  rw [hsym]; exact memcpy_atom_ok onExit pl dq dstBs srcBs

end

end VerifiedLibraries.Musl
