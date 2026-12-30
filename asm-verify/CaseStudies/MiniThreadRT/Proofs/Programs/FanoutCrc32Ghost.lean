/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32Steps
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.Steps

import ProofLib.Arm64.Concurrent.Lib.Ipm
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater
import Iris.BI.Instances

/-!
# Chunk Helpers & MPMC Ghost Protocol for `fanout_crc32`

Provides:
1. Pure chunk-slice, byte-splitting, `g_seen` byte-array, and `g_got` `uint32_t`-array
   separation-logic focusing lemmas (plus `ptsToMsg_of_ptsToBytes24`).
2. The MPMC token-conservation ghost-state protocol (`FanoutExtra`, `FanoutHandle`,
   `AcctInv`, `jobsGhost`, `resGhost`, `workerPost`, `seenResInv`) and all channel
   view-shifts proving every `mt_panic` branch in `fanout_crc32` is unreachable.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

private theorem bupd_to_fupd {Extra : Nat → Iris.GFunctor} {E : CoPset} {P : MtIPropFor Extra} :
    Iris.BI.Entails (iprop(|==> P) : MtIPropFor Extra) (Iris.fupd E E P) :=
  AtomSep.MtIris.bupd_fupd

private theorem inv_alloc_ns_fupd {Extra : Nat → Iris.GFunctor} (N : AtomSep.MtIris.Namespace) (E : CoPset)
    (P : MtIPropFor Extra) :
    Iris.BI.Entails (BIBase.later P) (Iris.fupd E E (AtomSep.MtIris.inv N.mask P)) :=
  AtomSep.MtIris.inv_alloc_ns N E P

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans BI.sep_and (BI.pure_elim_left h)

/-! ## 1. Byte Splitting, `ptsToMsg`, & Chunk Arithmetic Helpers -/

public theorem ptsToBytes_split_at {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs =
      iprop(ptsToBytes addr dq (bs.take k) ∗
            ptsToBytes (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [ptsToBytes_append addr dq (bs.take k) (bs.drop k)
    (by simp [List.length_take, List.length_drop]; omega)]
  have hlenk : (bs.take k).length = k := by simp [List.length_take]; omega
  rw [hlenk]

public theorem ptsToBytes_split_half {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (q : Qp) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr (.own q) bs ⊢
      iprop(ptsToBytes addr (.own (Qp.half q)) bs ∗
            ptsToBytes addr (.own (Qp.half q)) bs) := by
  rw [← ptsToBytes_op, show (DFrac.own (Qp.half q) • DFrac.own (Qp.half q)) = DFrac.own q by
    show DFrac.own (Qp.half q + Qp.half q) = DFrac.own q; rw [Qp.half_add_half]]

public theorem ptsToBytes_split_main_workers {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    let dqM : DFrac := .own (Qp.half 1)
    let dqW : DFrac := .own (Qp.half (Qp.half (Qp.half 1)))
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(ptsToBytes addr dqM bs ∗
            ptsToBytes addr dqW bs ∗
            ptsToBytes addr dqW bs ∗
            ptsToBytes addr dqW bs ∗
            ptsToBytes addr dqW bs) := by
  dsimp only
  mt_start as hAll
  mt_apply (entails_cut (ptsToBytes_split_half addr 1 bs))
  mt_splitl [hAll]; · mt_exact hAll
  mt_intro ⟨hM, hRest⟩
  mt_apply (entails_cut (ptsToBytes_split_half addr (Qp.half 1) bs))
  mt_splitl [hRest]; · mt_exact hRest
  mt_intro ⟨hQ1, hQ2⟩
  mt_apply (entails_cut (ptsToBytes_split_half addr (Qp.half (Qp.half 1)) bs))
  mt_splitl [hQ1]; · mt_exact hQ1
  mt_intro ⟨hW0, hW1⟩
  mt_apply (entails_cut (ptsToBytes_split_half addr (Qp.half (Qp.half 1)) bs))
  mt_splitl [hQ2]; · mt_exact hQ2
  mt_intro ⟨hW2, hW3⟩
  mt_frame

public theorem ptsToBytes8_to_ptsTo64 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (h8 : bs.length = 8) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ v : BitVec 64, ptsTo64 addr (.own 1) v) := by
  have hle : bs = leBytes64 (Arm64.word64OfBytesLE bs 0) := by
    match bs, h8 with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      have hget : Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 =
          ((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0)) := rfl
      rw [hget]; unfold leBytes64
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi,
          show i < 32 by omega, decide_true, Bool.true_and, ↓reduceIte]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : 8 + i < 32 := by omega
        have h2 : ¬ (8 + i < 8) := by omega
        have h3 : 8 + i - 8 = i := by omega
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h3,
          decide_true, Bool.true_and, ↓reduceIte]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : 16 + i < 32 := by omega
        have h2 : ¬ (16 + i < 8) := by omega
        have h3 : ¬ (16 + i - 8 < 8) := by omega
        have h4 : 16 + i - 8 - 8 = i := by omega
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h3, h4,
          decide_true, Bool.true_and, ↓reduceIte]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : 24 + i < 32 := by omega
        have h2 : ¬ (24 + i < 8) := by omega
        have h3 : ¬ (24 + i - 8 < 8) := by omega
        have h4 : ¬ (24 + i - 8 - 8 < 8) := by omega
        have h5 : 24 + i - 8 - 8 - 8 = i := by omega
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h3, h4, h5,
          decide_true, Bool.true_and, ↓reduceIte]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : ¬ (32 + i < 32) := by omega
        have h2 : 32 + i - 32 = i := by omega
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2,
          decide_true, Bool.true_and, ↓reduceIte]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : ¬ (40 + i < 32) := by omega
        have h2 : ¬ (40 + i - 32 < 8) := by omega
        have h3 : 40 + i - 32 - 8 = i := by omega
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h3,
          decide_true, Bool.true_and, ↓reduceIte]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : ¬ (48 + i < 32) := by omega
        have h2 : ¬ (48 + i - 32 < 8) := by omega
        have h3 : ¬ (48 + i - 32 - 8 < 8) := by omega
        have h4 : 48 + i - 32 - 8 - 8 = i := by omega
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h3, h4,
          decide_true, Bool.true_and, ↓reduceIte]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : ¬ (56 + i < 32) := by omega
        have h2 : ¬ (56 + i - 32 < 8) := by omega
        have h3 : ¬ (56 + i - 32 - 8 < 8) := by omega
        have h4 : ¬ (56 + i - 32 - 8 - 8 < 8) := by omega
        have h5 : 56 + i - 32 - 8 - 8 - 8 = i := by omega
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h3, h4, h5,
          decide_true, Bool.true_and, ↓reduceIte]
  mt_start as hB
  mt_exists (Arm64.word64OfBytesLE bs 0)
  rw [← ptsToBytes_leBytes64_eq, ← hle]
  mt_exact hB

public theorem ptsToMsg_of_ptsToBytes24 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (h24 : bs.length = 24) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ m : MtMsg, ptsToMsg addr (.own 1) m) := by
  have hsplit : ptsToBytes (Extra := Extra) addr (.own 1) bs =
      iprop(ptsToBytes addr (.own 1) (bs.take 8) ∗
            ptsToBytes (addr + 8#64) (.own 1) ((bs.drop 8).take 8) ∗
            ptsToBytes (addr + 16#64) (.own 1) (bs.drop 16)) := by
    rw [ptsToBytes_split_at addr (.own 1) bs 8 (by omega) (by omega),
        ptsToBytes_split_at (addr + 8#64) (.own 1) (bs.drop 8) 8
          (by simp [List.length_drop, h24]) (by simp [List.length_drop, h24]),
        show addr + 8#64 + 8#64 = addr + 16#64 by bv_omega,
        List.drop_drop]
  mt_start as hB
  mt_apply (entails_cut (A := ptsToBytes (Extra := Extra) addr (.own 1) bs)
    (B := iprop(ptsToBytes addr (.own 1) (bs.take 8) ∗
                ptsToBytes (addr + 8#64) (.own 1) ((bs.drop 8).take 8) ∗
                ptsToBytes (addr + 16#64) (.own 1) (bs.drop 16)))
    (by rw [hsplit]))
  mt_splitl [hB]; · mt_exact hB
  mt_intro ⟨h0, ⟨h1, h2⟩⟩
  mt_apply (entails_cut (ptsToBytes8_to_ptsTo64 addr (bs.take 8) (by simp [List.length_take, h24])))
  mt_splitl [h0]; · mt_exact h0
  mt_intro ⟨%a, ha⟩
  mt_apply (entails_cut (ptsToBytes8_to_ptsTo64 (addr + 8#64) ((bs.drop 8).take 8)
    (by simp [List.length_take, List.length_drop, h24])))
  mt_splitl [h1]; · mt_exact h1
  mt_intro ⟨%b, hb⟩
  mt_apply (entails_cut (ptsToBytes8_to_ptsTo64 (addr + 16#64) (bs.drop 16)
    (by simp [List.length_drop, h24])))
  mt_splitl [h2]; · mt_exact h2
  mt_intro ⟨%c, hc⟩
  mt_exists (a, b, c)
  rw [ptsToMsg_def]
  mt_frame

public theorem ptsToBytes_split64_32 {Extra : Nat → Iris.GFunctor}
    (sp : BitVec 64) (stk64 : List (BitVec 8)) (h64 : stk64.length = 64) :
    ptsToBytes (Extra := Extra) (sp - 64#64) (.own 1) stk64 =
      iprop(ptsToBytes (sp - 64#64) (.own 1) (stk64.take 32) ∗
            ptsToBytes (sp - 32#64) (.own 1) (stk64.drop 32)) := by
  rw [ptsToBytes_split_at (sp - 64#64) (.own 1) stk64 32 (by omega) (by omega),
      show sp - 64#64 + 32#64 = sp - 32#64 by bv_omega]

public theorem ptsToBytes_join64_32 {Extra : Nat → Iris.GFunctor}
    (sp : BitVec 64) (lo hi : List (BitVec 8)) (hlo : lo.length = 32) (hhi : hi.length = 32) :
    iprop(ptsToBytes (Extra := Extra) (sp - 64#64) (.own 1) lo ∗
          ptsToBytes (sp - 32#64) (.own 1) hi) =
      ptsToBytes (sp - 64#64) (.own 1) (lo ++ hi) := by
  rw [ptsToBytes_append (sp - 64#64) (.own 1) lo hi (by omega), hlo,
      show sp - 64#64 + 32#64 = sp - 32#64 by bv_omega]

/-! ## 2. Chunk Slices, `g_seen`, `g_got` (`uint32_t` Array), and Pigeonhole Lemmas -/

@[expose] public def chunkLen (len i : Nat) : Nat :=
  Nat.min (i * 1024 + 1024) len - i * 1024

@[expose] public def chunkSlice (dataBytes : List (BitVec 8)) (len i : Nat) : List (BitVec 8) :=
  (dataBytes.drop (i * 1024)).take (chunkLen len i)

public theorem chunkSlice_length {dataBytes : List (BitVec 8)} {len i : Nat}
    (hlen : len ≤ dataBytes.length) :
    (chunkSlice dataBytes len i).length = chunkLen len i := by
  simp only [chunkSlice, chunkLen, List.length_take, List.length_drop]
  have hmin : Nat.min (i * 1024 + 1024) len ≤ len := Nat.min_le_right _ _
  omega

public theorem bv_csel_chunkLen (len i : Nat) (hlen : len ≤ 65536) (hi : i < 64)
    (hlt : i * 1024 < len) :
    (if (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 ((i + 1) * 1024)) then
      BitVec.ofNat 64 len else BitVec.ofNat 64 ((i + 1) * 1024)) +
      (0#64 - BitVec.ofNat 64 (i * 1024)) =
      BitVec.ofNat 64 (chunkLen len i) := by
  have hult : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 ((i + 1) * 1024)) =
      decide (len < (i + 1) * 1024) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (i + 1) * 1024 < 2 ^ 64)]
  rw [hult]
  unfold chunkLen
  split
  · rename_i hlt'
    have h1 : len < (i + 1) * 1024 := of_decide_eq_true hlt'
    have h2 : min (i * 1024 + 1024) len - i * 1024 = len - i * 1024 := by omega
    rw [h2]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rename_i hge'
    have h1 : ¬ (len < (i + 1) * 1024) := of_decide_eq_false (Bool.eq_false_iff.mpr hge')
    have h2 : min (i * 1024 + 1024) len - i * 1024 = 1024 := by omega
    rw [h2]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

public theorem nchunks_lsr10 (len : Nat) (hlen : len ≤ 65536) :
    ((BitVec.ofNat 64 len + 0x3ff#64) >>> 10) = BitVec.ofNat 64 ((len + 1023) / 1024) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : len + 1023 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (len + 1023) / 1024 < 2 ^ 64)]

public theorem chunk_lt_len (len i : Nat) (hi : i < (len + 1023) / 1024) :
    i * 1024 < len := by
  omega

public theorem nchunks_le_64 (len : Nat) (hlen : len ≤ 65536) :
    (len + 1023) / 1024 ≤ 64 := by
  omega

/-- Focus the `i`-th 1024-byte chunk inside `ptsToBytes dataAddr dq dataBytes`, with a wand to
    reassemble the full buffer unchanged. -/
public theorem ptsToBytes_focus_chunk {Extra : Nat → Iris.GFunctor}
    (dataAddr : BitVec 64) (dq : DFrac) (dataBytes : List (BitVec 8)) (len i : Nat)
    (hdata_len : dataBytes.length = 65536) (hlen : len ≤ 65536)
    (hi : i * 1024 ≤ len) :
    ptsToBytes (Extra := Extra) dataAddr dq dataBytes ⊢
      iprop(ptsToBytes (dataAddr + BitVec.ofNat 64 (i * 1024)) dq (chunkSlice dataBytes len i) ∗
            (ptsToBytes (dataAddr + BitVec.ofNat 64 (i * 1024)) dq (chunkSlice dataBytes len i) -∗
              ptsToBytes dataAddr dq dataBytes)) := by
  have h1 : i * 1024 ≤ dataBytes.length := by omega
  have hmin : Nat.min (i * 1024 + 1024) len ≤ len := Nat.min_le_right _ _
  have h2 : chunkLen len i ≤ (dataBytes.drop (i * 1024)).length := by
    simp only [List.length_drop, chunkLen]; omega
  have hsp1 := ptsToBytes_split_at (Extra := Extra) dataAddr dq dataBytes (i * 1024) h1 (by omega)
  have hsp2 := ptsToBytes_split_at (Extra := Extra) (dataAddr + BitVec.ofNat 64 (i * 1024)) dq
    (dataBytes.drop (i * 1024)) (chunkLen len i) h2 (by simp [List.length_drop]; omega)
  have heq : ptsToBytes (Extra := Extra) dataAddr dq dataBytes =
      iprop(ptsToBytes dataAddr dq (dataBytes.take (i * 1024)) ∗
            (ptsToBytes (dataAddr + BitVec.ofNat 64 (i * 1024)) dq (chunkSlice dataBytes len i) ∗
             ptsToBytes (dataAddr + BitVec.ofNat 64 (i * 1024) + BitVec.ofNat 64 (chunkLen len i)) dq
               ((dataBytes.drop (i * 1024)).drop (chunkLen len i)))) := by
    rw [hsp1, hsp2]; rfl
  rw [heq]
  mt_start as ⟨hPre, ⟨hMid, hPost⟩⟩
  mt_splitl [hMid]; · mt_exact hMid
  mt_intro hMid'; mt_frame

/-- Focus a single byte at index `idx < bs.length` inside `ptsToBytes base (.own 1) bs` for reading
    and writing `bs.set idx newVal`. -/
public theorem ptsToBytes_focus_byte {Extra : Nat → Iris.GFunctor}
    (base : BitVec 64) (bs : List (BitVec 8)) (idx : Nat)
    (hidx : idx < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
      iprop(ptsToBytes (base + BitVec.ofNat 64 idx) (.own 1) [bs[idx]] ∗
            (∀ b' : BitVec 8,
              ptsToBytes (base + BitVec.ofNat 64 idx) (.own 1) [b'] -∗
              ptsToBytes base (.own 1) (bs.set idx b'))) := by
  have hsp1 := ptsToBytes_split_at (Extra := Extra) base (.own 1) bs idx (by omega) hlen
  have hdrop : bs.drop idx = bs[idx] :: bs.drop (idx + 1) := by
    rw [List.drop_eq_getElem_cons hidx]
  have hsp2 : ptsToBytes (Extra := Extra) (base + BitVec.ofNat 64 idx) (.own 1) (bs.drop idx) =
      iprop(ptsToBytes (base + BitVec.ofNat 64 idx) (.own 1) [bs[idx]] ∗
            ptsToBytes (base + BitVec.ofNat 64 idx + 1#64) (.own 1) (bs.drop (idx + 1))) := by
    rw [hdrop]
    exact ptsToBytes_append _ _ [bs[idx]] (bs.drop (idx + 1)) (by simp [List.length_drop]; omega)
  rw [hsp1, hsp2]
  mt_start as ⟨hPre, ⟨hCell, hPost⟩⟩
  mt_splitl [hCell]; · mt_exact hCell
  mt_intro %b' hCell'
  have hlen_t : (bs.take idx).length = idx := by simp [List.length_take]; omega
  have hset : bs.set idx b' = bs.take idx ++ [b'] ++ bs.drop (idx + 1) := by
    refine List.ext_getElem (by simp [hlen_t, List.length_drop]; omega) fun k hk1 hk2 => ?_
    simp only [List.getElem_set]
    by_cases hlt : k < idx
    · have hne : idx ≠ k := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp [hlen_t]; omega),
          List.getElem_append_left (by omega), List.getElem_take]
    · by_cases heq : k = idx
      · subst heq
        simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp [hlen_t]),
            List.getElem_append_right (by omega)]
        simp [hlen_t]
      · have hne : idx ≠ k := by omega
        simp only [hne, ↓reduceIte]
        rw [List.getElem_append_right (by simp [hlen_t]; omega)]
        simp [hlen_t, List.getElem_drop, show idx + 1 + (k - (idx + 1)) = k by omega]
  rw [hset, List.append_assoc,
      ptsToBytes_append base (.own 1) (bs.take idx) ([b'] ++ bs.drop (idx + 1))
        (by simp [hlen_t, List.length_drop]; omega),
      hlen_t,
      ptsToBytes_append (base + BitVec.ofNat 64 idx) (.own 1) [b'] (bs.drop (idx + 1))
        (by simp [List.length_drop]; omega)]
  mt_frame

@[expose] public def u32ArrayBytes : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | x :: xs => leBytes32 x ++ u32ArrayBytes xs

public theorem u32ArrayBytes_length (xs : List (BitVec 32)) :
    (u32ArrayBytes xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [u32ArrayBytes, ih]; omega

public theorem u32ArrayBytes_append (xs ys : List (BitVec 32)) :
    u32ArrayBytes (xs ++ ys) = u32ArrayBytes xs ++ u32ArrayBytes ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [u32ArrayBytes, ih, List.append_assoc]

private theorem list_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

public theorem u32ArrayBytes_replicate_zero (n : Nat) :
    u32ArrayBytes (List.replicate n 0#32) = List.replicate (4 * n) 0#8 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, u32ArrayBytes, ih]
    have h4 : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [h4, list_replicate_add]; rfl

public def ptsToU32s {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 32)) : MtIPropFor Extra :=
  ptsToBytes addr dq (u32ArrayBytes xs)

public theorem ptsToU32s_of_ptsToBytes_zero {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (n : Nat) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate (4 * n) 0#8) =
      ptsToU32s addr dq (List.replicate n 0#32) := by
  rw [ptsToU32s, u32ArrayBytes_replicate_zero]

public theorem ptsToU32s_cons {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (x : BitVec 32) (xs : List (BitVec 32))
    (hlen : 4 * (xs.length + 1) ≤ 2 ^ 64) :
    ptsToU32s (Extra := Extra) addr dq (x :: xs) =
      iprop(ptsTo32 addr dq x ∗ ptsToU32s (addr + 4#64) dq xs) := by
  unfold ptsToU32s
  rw [u32ArrayBytes, ptsToBytes_append addr dq (leBytes32 x) (u32ArrayBytes xs)
    (by simp [u32ArrayBytes_length]; omega),
    leBytes32_length, ptsToBytes_leBytes32_eq]

public theorem ptsToU32s_take_drop {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (n : Nat) (xs : List (BitVec 32))
    (hn : n ≤ xs.length) (hlen : 4 * xs.length ≤ 2 ^ 64) :
    ptsToU32s (Extra := Extra) addr dq xs ⊢
      iprop(ptsToU32s addr dq (xs.take n) ∗
            ptsToU32s (addr + BitVec.ofNat 64 (4 * n)) dq (xs.drop n)) := by
  induction n generalizing addr xs with
  | zero =>
    simp only [List.take_zero, List.drop_zero]
    rw [show addr + BitVec.ofNat 64 (4 * 0) = addr by bv_omega]
    have hnil : ptsToU32s (Extra := Extra) addr dq [] = iprop(emp) := by
      have h0 := ptsToU32s_of_ptsToBytes_zero (Extra := Extra) addr dq 0
      simp only [Nat.mul_zero, List.replicate_zero] at h0
      rw [← h0, ptsToBytes_nil]
    rw [hnil]
    mt_start as h; mt_splitl []; · mt_frame
    mt_exact h
  | succ k ih =>
    cases xs with
    | nil => simp at hn
    | cons x rest =>
      simp only [List.take_succ_cons, List.drop_succ_cons]
      rw [ptsToU32s_cons addr dq x rest (by simpa using hlen),
          ptsToU32s_cons addr dq x (rest.take k) (by simp [List.length_take]; omega)]
      have hih := ih (addr + 4#64) rest (by simpa using hn) (by simp at hlen; omega)
      have haddr : addr + 4#64 + BitVec.ofNat 64 (4 * k) = addr + BitVec.ofNat 64 (4 * (k + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr] at hih
      mt_start as ⟨hx, hrest⟩
      mt_apply (entails_cut hih); mt_splitl [hrest]; · mt_exact hrest
      mt_intro ⟨ht, hd⟩
      mt_frame

public theorem ptsToU32s_focus_elem {Extra : Nat → Iris.GFunctor}
    (base : BitVec 64) (xs : List (BitVec 32)) (idx : Nat)
    (hidx : idx < xs.length) (hlen : 4 * xs.length ≤ 2 ^ 64) :
    ptsToU32s (Extra := Extra) base (.own 1) xs ⊢
      iprop(ptsTo32 (base + (BitVec.ofNat 64 idx <<< 2)) (.own 1) xs[idx] ∗
            (∀ v' : BitVec 32,
              ptsTo32 (base + (BitVec.ofNat 64 idx <<< 2)) (.own 1) v' -∗
              ptsToU32s base (.own 1) (xs.set idx v'))) := by
  have hshl : (BitVec.ofNat 64 idx <<< 2) = BitVec.ofNat 64 (4 * idx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx * 2 ^ 2 < 2 ^ 64)]
    omega
  rw [hshl]
  have hxs : xs = xs.take idx ++ [xs[idx]] ++ xs.drop (idx + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hidx,
      List.take_append_drop]
  have hlen_t : (xs.take idx).length = idx := by simp [List.length_take]; omega
  have hsplit : ∀ (v : BitVec 32),
      ptsToU32s (Extra := Extra) base (.own 1) (xs.take idx ++ [v] ++ xs.drop (idx + 1)) =
        iprop(ptsToU32s base (.own 1) (xs.take idx) ∗
              ptsTo32 (base + BitVec.ofNat 64 (4 * idx)) (.own 1) v ∗
              ptsToU32s (base + BitVec.ofNat 64 (4 * idx) + 4#64) (.own 1) (xs.drop (idx + 1))) := by
    intro v
    unfold ptsToU32s
    rw [List.append_assoc, u32ArrayBytes_append, u32ArrayBytes_append,
        ptsToBytes_append base (.own 1) (u32ArrayBytes (xs.take idx)) _
          (by simp [u32ArrayBytes_length, hlen_t, List.length_drop]; omega),
        u32ArrayBytes_length, hlen_t,
        ptsToBytes_append (base + BitVec.ofNat 64 (4 * idx)) (.own 1) (u32ArrayBytes [v]) _
          (by simp [u32ArrayBytes, u32ArrayBytes_length, List.length_drop]; omega),
        show u32ArrayBytes [v] = leBytes32 v by simp [u32ArrayBytes],
        leBytes32_length, ptsToBytes_leBytes32_eq]
  conv => lhs; rw [hxs, hsplit xs[idx]]
  mt_start as ⟨hPre, ⟨hCell, hPost⟩⟩
  mt_splitl [hCell]; · mt_exact hCell
  mt_intro %v' hCell'
  have hset : xs.set idx v' = xs.take idx ++ [v'] ++ xs.drop (idx + 1) := by
    refine List.ext_getElem (by simp [hlen_t, List.length_drop]; omega) fun k hk1 hk2 => ?_
    simp only [List.getElem_set]
    by_cases hlt : k < idx
    · have hne : idx ≠ k := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp [hlen_t]; omega),
          List.getElem_append_left (by omega), List.getElem_take]
    · by_cases heq : k = idx
      · subst heq
        simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp [hlen_t]),
            List.getElem_append_right (by omega)]
        simp [hlen_t]
      · have hne : idx ≠ k := by omega
        simp only [hne, ↓reduceIte]
        rw [List.getElem_append_right (by simp [hlen_t]; omega)]
        simp [hlen_t, List.getElem_drop, show idx + 1 + (k - (idx + 1)) = k by omega]
  rw [hset, hsplit v']
  mt_frame

@[expose] public def countNonZero (seen : List (BitVec 8)) : Nat → Nat
  | 0 => 0
  | n + 1 => countNonZero seen n + if seen[n]?.getD 0#8 == 0#8 then 0 else 1

public theorem countNonZero_le (seen : List (BitVec 8)) (n : Nat) :
    countNonZero seen n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countNonZero]
    split <;> omega

public theorem countNonZero_replicate_zero (m n : Nat) :
    countNonZero (List.replicate m 0#8) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countNonZero, ih]
    by_cases h : k < m
    · rw [List.getElem?_replicate]; simp [h]
    · rw [List.getElem?_replicate]; simp [h]

public theorem countNonZero_set_one {seen : List (BitVec 8)} {n idx : Nat}
    (hidx_n : idx < n) (hidx_len : idx < seen.length) (hzero : seen[idx] = 0#8) :
    countNonZero (seen.set idx 1#8) n = countNonZero seen n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [countNonZero]
    by_cases heq : k = idx
    · subst heq
      have hne_rec : ∀ m ≤ k, countNonZero (seen.set k 1#8) m = countNonZero seen m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [countNonZero, ihj (by omega)]
          have hget : (seen.set k 1#8)[j]? = seen[j]? := List.getElem?_set_ne (by omega)
          rw [hget]
      rw [hne_rec k (Nat.le_refl _), List.getElem?_set_self hidx_len,
        List.getElem?_eq_getElem hidx_len, hzero]
      simp
    · have hget : (seen.set idx 1#8)[k]? = seen[k]? := List.getElem?_set_ne (by omega)
      rw [ih (by omega), hget]
      split <;> omega

public theorem countNonZero_eq_all_nonzero {seen : List (BitVec 8)} {n : Nat}
    (hfull : countNonZero seen n = n) :
    ∀ k, k < n → seen[k]?.getD 0#8 ≠ 0#8 := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [countNonZero] at hfull
    have hle := countNonZero_le seen m
    have hm_nz : (seen[m]?.getD 0#8 == 0#8) = false := by
      cases h : (seen[m]?.getD 0#8 == 0#8)
      · rfl
      · rw [h] at hfull; simp at hfull; omega
    have hrec : countNonZero seen m = m := by rw [hm_nz] at hfull; simp at hfull; omega
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact beq_eq_false_iff_ne.mp hm_nz
    · exact ih hrec k (by omega)

/-! ## 3. Ghost-State Protocol (`FanoutExtra`, `AcctInv`, `jobsGhost`, `resGhost`, `seenResInv`) -/

/-- Minimal user-camera bundle for `fanout_crc32`:
    - `GhostVarUR Nat`: channel sent/closed/pushed/popped + per-worker in-flight + runtime base.
    - `AuthSetUR Nat`: unique per-chunk tokens `γ.tok` + runtime base.
    - `ExclTokUR`: runtime base.
    - `MonoNatUR`: monotone popped-job count `γ.jPop` with persistent lower bounds `monoNatLb`. -/
public abbrev FanoutExtra : Nat → Iris.GFunctor :=
  consExtra (GhostVarUR Nat)
    (consExtra (AuthSetUR Nat)
      (consExtra ExclTokUR
        (consExtra MonoNatUR emptyExtra)))

@[ext] public structure FanoutHandle where
  tok : GName      -- AuthSetUR Nat: unique chunk tokens `0 .. nchunks - 1`
  jSent : GName    -- GhostVarUR Nat: jobs pushed into `g_jobs`
  jClosed : GName  -- GhostVarUR Nat: 0 = open, 1 = closed
  jPop : GName     -- MonoNatUR: jobs popped from `g_jobs` (half in jobsGhost, half in AcctInv)
  rPush : GName    -- GhostVarUR Nat: results pushed into `g_results` (half in resGhost, half in AcctInv)
  rPop : GName     -- GhostVarUR Nat: results popped from `g_results` (half in resGhost, half in main)
  w0 : GName       -- GhostVarUR Nat: worker 0 in-flight (0 or 1)
  w1 : GName       -- GhostVarUR Nat: worker 1 in-flight (0 or 1)
  w2 : GName       -- GhostVarUR Nat: worker 2 in-flight (0 or 1)
  w3 : GName       -- GhostVarUR Nat: worker 3 in-flight (0 or 1)

@[expose] public def FanoutHandle.workerGName (γ : FanoutHandle) : Fin 4 → GName
  | ⟨0, _⟩ => γ.w0
  | ⟨1, _⟩ => γ.w1
  | ⟨2, _⟩ => γ.w2
  | ⟨3, _⟩ => γ.w3

@[expose] public def ValidJob (dataAddr : BitVec 64) (len nchunks : Nat) (m : MtMsg) : Prop :=
  ∃ i : Nat, i < nchunks ∧
    m = (BitVec.ofNat 64 i, dataAddr + BitVec.ofNat 64 (i * 1024), BitVec.ofNat 64 (chunkLen len i))

@[expose] public def ValidRes (dataBytes : List (BitVec 8)) (len nchunks : Nat) (m : MtMsg) : Prop :=
  ∃ i : Nat, i < nchunks ∧
    m.1 = BitVec.ofNat 64 i ∧
    m.2.1 = (crc32Update 0#32 (chunkSlice dataBytes len i)).zeroExtend 64

/-- Timeless shared conservation invariant coupling `g_jobs` pops, `g_results` pushes, and the 4
    workers' in-flight counters: `jPop = rPush + b0 + b1 + b2 + b3` and `jPop ≤ nchunks`. -/
public def acctBody (γ : FanoutHandle) (nchunks : Nat) : MtIPropFor FanoutExtra :=
  iprop(∃ (jPop rPush b0 b1 b2 b3 : Nat),
    ⌜jPop = rPush + b0 + b1 + b2 + b3 ∧ jPop ≤ nchunks⌝ ∗
    monoNatAuth γ.jPop (.own (Qp.half 1)) jPop ∗
    ghostHalf γ.rPush rPush ∗
    ghostHalf γ.w0 b0 ∗
    ghostHalf γ.w1 b1 ∗
    ghostHalf γ.w2 b2 ∗
    ghostHalf γ.w3 b3)

public instance instTimelessAcctBody (γ : FanoutHandle) (nchunks : Nat) :
    Timeless (acctBody γ nchunks) := by
  unfold acctBody ghostHalf
  refine @Iris.BI.exists_timeless _ _ _ _ fun jPop =>
    @Iris.BI.exists_timeless _ _ _ _ fun rPush =>
    @Iris.BI.exists_timeless _ _ _ _ fun b0 =>
    @Iris.BI.exists_timeless _ _ _ _ fun b1 =>
    @Iris.BI.exists_timeless _ _ _ _ fun b2 =>
    @Iris.BI.exists_timeless _ _ _ _ fun b3 => ?_
  haveI : Timeless (iprop(⌜jPop = rPush + b0 + b1 + b2 + b3 ∧ jPop ≤ nchunks⌝) : MtIPropFor FanoutExtra) :=
    Iris.BI.pure_timeless _
  haveI : Timeless (monoNatAuth (Extra := FanoutExtra) γ.jPop (.own (Qp.half 1)) jPop) :=
    instTimelessMonoNatAuth _ _ _
  haveI : Timeless (ghostVar (Extra := FanoutExtra) γ.rPush (.own (Qp.half 1)) rPush) :=
    instTimelessGhostVar _ _ _
  haveI : Timeless (ghostVar (Extra := FanoutExtra) γ.w0 (.own (Qp.half 1)) b0) :=
    instTimelessGhostVar _ _ _
  haveI : Timeless (ghostVar (Extra := FanoutExtra) γ.w1 (.own (Qp.half 1)) b1) :=
    instTimelessGhostVar _ _ _
  haveI : Timeless (ghostVar (Extra := FanoutExtra) γ.w2 (.own (Qp.half 1)) b2) :=
    instTimelessGhostVar _ _ _
  haveI : Timeless (ghostVar (Extra := FanoutExtra) γ.w3 (.own (Qp.half 1)) b3) :=
    instTimelessGhostVar _ _ _
  exact @Iris.BI.sep_timeless _ _ _ _ ‹_›
    (@Iris.BI.sep_timeless _ _ _ _ ‹_›
      (@Iris.BI.sep_timeless _ _ _ _ ‹_›
        (@Iris.BI.sep_timeless _ _ _ _ ‹_›
          (@Iris.BI.sep_timeless _ _ _ _ ‹_›
            (@Iris.BI.sep_timeless _ _ _ _ ‹_› ‹_›)))))

public def AcctInv (N : AtomSep.MtIris.Namespace) (γ : FanoutHandle) (nchunks : Nat) : MtIPropFor FanoutExtra :=
  AtomSep.MtIris.inv N.mask (acctBody γ nchunks)

public instance instPersistentAcctInv (N : AtomSep.MtIris.Namespace) (γ : FanoutHandle) (nchunks : Nat) :
    Persistent (AcctInv N γ nchunks) := by
  unfold AcctInv; infer_instance

/-- Higher-order ghost invariant of `g_jobs`. -/
public def jobsGhost (γ : FanoutHandle) (dataAddr : BitVec 64) (len nchunks : Nat)
    (q : List MtMsg) (closed : Bool) : MtIPropFor FanoutExtra :=
  iprop(∃ (sent popped : Nat),
    ⌜sent = popped + q.length ∧ sent ≤ nchunks ∧ (closed = true → sent = nchunks)⌝ ∗
    ghostHalf γ.jSent sent ∗
    ghostHalf γ.jClosed (if closed then 1 else 0) ∗
    monoNatAuth γ.jPop (.own (Qp.half 1)) popped ∗
    sepBigMt (q.map fun m => iprop(setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidJob dataAddr len nchunks m⌝)))

/-- Higher-order ghost invariant of `g_results`. -/
public def resGhost (γ : FanoutHandle) (dataBytes : List (BitVec 8)) (len nchunks : Nat)
    (q : List MtMsg) (_closed : Bool) : MtIPropFor FanoutExtra :=
  iprop(∃ (rPush rPop : Nat),
    ⌜rPush = rPop + q.length⌝ ∗
    ghostHalf γ.rPush rPush ∗
    ghostHalf γ.rPop rPop ∗
    sepBigMt (q.map fun m => iprop(setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidRes dataBytes len nchunks m⌝)))

/-- Per-worker WaitGroup postcondition `Q w`: worker `w` has zero in-flight jobs AND observed
    `g_jobs` closed & empty (`jPop ≥ nchunks`). -/
public def workerPost (γ : FanoutHandle) (nchunks : Nat) (w : Fin 4) : MtIPropFor FanoutExtra :=
  iprop(ghostHalf (γ.workerGName w) 0 ∗ monoNatLb γ.jPop nchunks)

public theorem workerPost_eq (γ : FanoutHandle) (nchunks : Nat) (w : Fin 4) :
    workerPost γ nchunks w = iprop(ghostHalf (γ.workerGName w) 0 ∗ monoNatLb γ.jPop nchunks) := by
  rfl

private theorem sepBigMt_append {Extra : Nat → Iris.GFunctor} (xs ys : List (MtIPropFor Extra)) :
    sepBigMt (xs ++ ys) = iprop(sepBigMt xs ∗ sepBigMt ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sepBigMt_nil]
    exact (uPred_eq_of_equiv emp_sep).symm
  | cons x xs ih =>
    simp only [List.cons_append, sepBigMt_cons, ih]
    exact (uPred_eq_of_equiv sep_assoc).symm

private theorem mint_tokens_aux {Extra : Nat → Iris.GFunctor} [InConstG Extra (AuthSetUR Nat)]
    (γTok : GName) :
    ∀ k : Nat,
      setAuth (Extra := Extra) γTok (fun i => i < 0) ⊢
        |==> iprop(setAuth γTok (fun i => i < k) ∗
                   bigSepFin k (fun j => setElem γTok j.val)) := by
  intro k
  induction k with
  | zero =>
    mt_start as h; mt_modintro; rw [bigSepFin_zero]; mt_splitl [h]; · mt_exact h
    mt_frame
  | succ m ih =>
    mt_start as h
    mt_apply (entails_cut ih); mt_splitl [h]; · mt_exact h
    mt_intro hM; mt_mod hM as hM'; mt_cases hM' as ⟨hAuth, hToks⟩
    have hfresh : ¬ (m < m) := Nat.lt_irrefl m
    mt_apply (entails_cut (setAuth_insert (Extra := Extra) γTok (S := fun i => i < m) (k := m) hfresh))
    mt_splitl [hAuth]; · mt_exact hAuth
    mt_intro hIns; mt_mod hIns as hIns'; mt_cases hIns' as ⟨hAuth', hElem⟩
    mt_modintro
    mt_splitl [hAuth']
    · rw [← setAuth_congr (Extra := Extra) γTok (S1 := fun x => x < m ∨ x = m) (S2 := fun x => x < m + 1)
        (fun x => by omega)]
      mt_exact hAuth'
    · have hshift : ∀ (n : Nat) (P : Nat → MtIPropFor Extra),
          iprop(bigSepFin n (fun j => P j.val) ∗ P n) ⊢
            bigSepFin (n + 1) (fun j => P j.val) := by
        intro n P
        induction n generalizing P with
        | zero =>
          simp only [bigSepFin_zero, bigSepFin_succ]
          mt_start as ⟨_, hP⟩; mt_splitl [hP]; · mt_exact hP
          mt_frame
        | succ r ihr =>
          rw [bigSepFin_succ, bigSepFin_succ]
          mt_start as ⟨⟨h0, hRest⟩, hLast⟩
          mt_splitl [h0]; · mt_exact h0
          have heq1 : (fun i : Fin r => P i.succ.val) = (fun i : Fin r => P (i.val + 1)) := rfl
          have heq2 : (fun i : Fin (r + 1) => P i.succ.val) = (fun i : Fin (r + 1) => P (i.val + 1)) := rfl
          rw [heq2]
          mt_apply (ihr (fun x => P (x + 1)))
          mt_splitl [hRest]
          · rw [← heq1]; mt_exact hRest
          · mt_exact hLast
      mt_apply (hshift m (fun x => setElem (Extra := Extra) γTok x))
      mt_splitl [hToks]; · mt_exact hToks
      mt_exact hElem

/-- Allocate the entire `fanout_crc32` ghost state (`AcctInv`, initial `jobsGhost`/`resGhost`,
    main's handles, the 4 workers' in-flight halves, and the `nchunks` unique chunk tokens). -/
public theorem fanout_ghost_alloc (N_acct : AtomSep.MtIris.Namespace) (E : CoPset)
    (dataAddr : BitVec 64) (dataBytes : List (BitVec 8)) (len nchunks : Nat) :
    Iris.BI.Entails (iprop(emp) : MtIPropFor FanoutExtra)
      (Iris.fupd E E iprop(∃ γ : FanoutHandle,
        AcctInv N_acct γ nchunks ∗
        jobsGhost γ dataAddr len nchunks [] false ∗
        resGhost γ dataBytes len nchunks [] false ∗
        ghostHalf γ.jSent 0 ∗
        ghostHalf γ.jClosed 0 ∗
        ghostHalf γ.rPop 0 ∗
        ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
        bigSepFin nchunks (fun i => setElem γ.tok i.val))) := by
  mt_start
  mt_apply (entails_cut ((setAuth_alloc (Extra := FanoutExtra) (fun i : Nat => i < 0)).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM0; mt_mod hM0 as hR0; mt_cases hR0 as ⟨%γTok, hAuth0⟩
  mt_apply (entails_cut ((mint_tokens_aux (Extra := FanoutExtra) γTok nchunks).trans (bupd_to_fupd (E := E))))
  mt_splitl [hAuth0]; · mt_exact hAuth0
  mt_intro hM1; mt_mod hM1 as hR1; mt_cases hR1 as ⟨_, hToks⟩
  mt_apply (entails_cut ((ghostHalf_alloc (Extra := FanoutExtra) 0).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM2; mt_mod hM2 as hR2; mt_cases hR2 as ⟨%γJSent, ⟨hJSIn, hJSOut⟩⟩
  mt_apply (entails_cut ((ghostHalf_alloc (Extra := FanoutExtra) 0).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM3; mt_mod hM3 as hR3; mt_cases hR3 as ⟨%γJCl, ⟨hJCIn, hJCOut⟩⟩
  mt_apply (entails_cut ((monoNat_alloc (Extra := FanoutExtra) 0).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM4; mt_mod hM4 as hR4; mt_cases hR4 as ⟨%γJPop, hJPFull⟩
  mt_apply (entails_cut (monoNat_auth_split (Extra := FanoutExtra) γJPop dfrac_half_op_half 0))
  mt_splitl [hJPFull]; · mt_exact hJPFull
  mt_intro ⟨hJP1, hJP2⟩
  mt_apply (entails_cut ((ghostHalf_alloc (Extra := FanoutExtra) 0).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM5; mt_mod hM5 as hR5; mt_cases hR5 as ⟨%γRPush, ⟨hRP1, hRP2⟩⟩
  mt_apply (entails_cut ((ghostHalf_alloc (Extra := FanoutExtra) 0).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM6; mt_mod hM6 as hR6; mt_cases hR6 as ⟨%γRPop, ⟨hRPo1, hRPo2⟩⟩
  mt_apply (entails_cut ((ghostHalf_alloc (Extra := FanoutExtra) 0).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM7; mt_mod hM7 as hR7; mt_cases hR7 as ⟨%γW0, ⟨hW0In, hW0Out⟩⟩
  mt_apply (entails_cut ((ghostHalf_alloc (Extra := FanoutExtra) 0).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM8; mt_mod hM8 as hR8; mt_cases hR8 as ⟨%γW1, ⟨hW1In, hW1Out⟩⟩
  mt_apply (entails_cut ((ghostHalf_alloc (Extra := FanoutExtra) 0).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM9; mt_mod hM9 as hR9; mt_cases hR9 as ⟨%γW2, ⟨hW2In, hW2Out⟩⟩
  mt_apply (entails_cut ((ghostHalf_alloc (Extra := FanoutExtra) 0).trans (bupd_to_fupd (E := E))))
  mt_splitl []; · mt_frame
  mt_intro hM10; mt_mod hM10 as hR10; mt_cases hR10 as ⟨%γW3, ⟨hW3In, hW3Out⟩⟩
  let γ : FanoutHandle := ⟨γTok, γJSent, γJCl, γJPop, γRPush, γRPop, γW0, γW1, γW2, γW3⟩
  have hBody : iprop(monoNatAuth (Extra := FanoutExtra) γ.jPop (.own (Qp.half 1)) 0 ∗ ghostHalf γ.rPush 0 ∗
      ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0) ⊢
      BIBase.later (acctBody γ nchunks) := by
    mt_start as ⟨hJP, ⟨hRP, ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩⟩⟩
    mt_modintro; unfold acctBody
    mt_exists 0, 0, 0, 0, 0, 0
    mt_splitl []; · mt_pure; omega
    mt_frame
  mt_apply (entails_cut (hBody.trans (inv_alloc_ns_fupd N_acct E (acctBody γ nchunks))))
  mt_splitl [hJP2, hRP2, hW0In, hW1In, hW2In, hW3In]; · mt_frame
  mt_intro hInvM; mt_mod hInvM as hInv0; mt_cases hInv0 as #hAcct
  mt_modintro; mt_exists γ
  mt_splitl []
  · unfold AcctInv; mt_exact hAcct
  mt_splitl [hJSIn, hJCIn, hJP1]
  · unfold jobsGhost; mt_exists 0, 0
    mt_splitl []; · mt_pure; exact ⟨rfl, Nat.zero_le _, fun h => Bool.noConfusion h⟩
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, sepBigMt_nil]
    mt_frame
  mt_splitl [hRP1, hRPo1]
  · unfold resGhost; mt_exists 0, 0
    mt_splitl []; · mt_pure; rfl
    simp only [List.map_nil, sepBigMt_nil]; mt_frame
  mt_frame

/-! ### Channel View-Shift Lemmas -/

public theorem jobs_send_shift {E : CoPset} {γ : FanoutHandle}
    {dataAddr : BitVec 64} {len nchunks i : Nat} (hi : i < nchunks) (hn : nchunks ≤ 64)
    (q : List MtMsg) (closed : Bool) :
    let msg : MtMsg :=
      (BitVec.ofNat 64 i, dataAddr + BitVec.ofNat 64 (i * 1024), BitVec.ofNat 64 (chunkLen len i))
    Iris.BI.Entails
      iprop((ghostHalf (Extra := FanoutExtra) γ.jSent i ∗ ghostHalf γ.jClosed 0 ∗ setElem γ.tok i) ∗
            jobsGhost γ dataAddr len nchunks q closed)
      (Iris.fupd E E iprop(jobsGhost γ dataAddr len nchunks (q ++ [msg]) closed ∗
                           (ghostHalf γ.jSent (i + 1) ∗ ghostHalf γ.jClosed 0))) := by
  dsimp only
  unfold jobsGhost
  mt_start as ⟨⟨hSentOut, ⟨hClOut, hTok⟩⟩, ⟨%sent, ⟨%popped, ⟨%hp, ⟨hSentIn, ⟨hClIn, ⟨hPop, hQ⟩⟩⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree γ.jSent i sent))
  mt_splitl [hSentOut, hSentIn]; · mt_frame
  mt_intro %heq_s ⟨hSentOut, hSentIn⟩; subst heq_s
  mt_apply (pure_observe (ghostHalf_agree γ.jClosed 0 (if closed then 1 else 0)))
  mt_splitl [hClOut, hClIn]; · mt_frame
  mt_intro %heq_c ⟨hClOut, hClIn⟩
  have hclosed_false : closed = false := by cases closed <;> simp_all
  subst hclosed_false
  mt_apply (entails_cut ((ghostHalf_update γ.jSent i i (i + 1)).trans (bupd_to_fupd (E := E))))
  mt_splitl [hSentOut, hSentIn]; · mt_frame
  mt_intro hU; mt_mod hU as hU'; mt_cases hU' as ⟨hSentOut', hSentIn'⟩
  mt_modintro
  mt_splitl [hSentIn', hClIn, hPop, hQ, hTok]
  · mt_exists (i + 1), popped
    mt_splitl []
    · mt_pure; simp [List.length_append]; omega
    · rw [List.map_append, sepBigMt_append]
      simp only [List.map_cons, List.map_nil, sepBigMt_cons, sepBigMt_nil]
      have htoNat : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [htoNat]
      mt_frame
      mt_splitl []
      · mt_pure; exact ⟨i, hi, rfl⟩
      · mt_frame
  · mt_frame

public theorem jobs_close_shift {E : CoPset} {γ : FanoutHandle}
    {dataAddr : BitVec 64} {len nchunks : Nat} (q : List MtMsg) (closed : Bool) :
    Iris.BI.Entails
      iprop((ghostHalf (Extra := FanoutExtra) γ.jSent nchunks ∗ ghostHalf γ.jClosed 0) ∗
            jobsGhost γ dataAddr len nchunks q closed)
      (Iris.fupd E E iprop(jobsGhost γ dataAddr len nchunks q true ∗
                           (ghostHalf γ.jSent nchunks ∗ ghostHalf γ.jClosed 1))) := by
  unfold jobsGhost
  mt_start as ⟨⟨hSentOut, hClOut⟩, ⟨%sent, ⟨%popped, ⟨%hp, ⟨hSentIn, ⟨hClIn, ⟨hPop, hQ⟩⟩⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree γ.jSent nchunks sent))
  mt_splitl [hSentOut, hSentIn]; · mt_frame
  mt_intro %heq_s ⟨hSentOut, hSentIn⟩; subst heq_s
  mt_apply (pure_observe (ghostHalf_agree γ.jClosed 0 (if closed then 1 else 0)))
  mt_splitl [hClOut, hClIn]; · mt_frame
  mt_intro %heq_c ⟨hClOut, hClIn⟩
  have hclosed_false : closed = false := by cases closed <;> simp_all
  subst hclosed_false
  mt_apply (entails_cut ((ghostHalf_update γ.jClosed 0 0 1).trans (bupd_to_fupd (E := E))))
  mt_splitl [hClOut, hClIn]; · mt_frame
  mt_intro hU; mt_mod hU as hU'; mt_cases hU' as ⟨hClOut', hClIn'⟩
  mt_modintro
  mt_splitl [hSentIn, hClIn', hPop, hQ]
  · mt_exists nchunks, popped
    mt_splitl []
    · mt_pure; exact ⟨hp.1, hp.2.1, fun _ => rfl⟩
    · simp only [↓reduceIte]; mt_frame
  · mt_frame

private theorem acct_inc_worker {E : CoPset} (γ : FanoutHandle) (nchunks popped : Nat)
    (hpop_le : popped + 1 ≤ nchunks) (w : Fin 4) :
    Iris.BI.Entails
      iprop(acctBody γ nchunks ∗ monoNatAuth γ.jPop (.own (Qp.half 1)) popped ∗
            ghostHalf (γ.workerGName w) 0)
      (Iris.fupd E E iprop(acctBody γ nchunks ∗
                           monoNatAuth γ.jPop (.own (Qp.half 1)) (popped + 1) ∗
                           ghostHalf (γ.workerGName w) 1)) := by
  unfold acctBody
  mt_start as ⟨⟨%jPop, ⟨%rPush, ⟨%b0, ⟨%b1, ⟨%b2, ⟨%b3, ⟨%hinv, ⟨hPop2, ⟨hRP, ⟨hB0, ⟨hB1, ⟨hB2, hB3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨hPop1, hWOut⟩⟩
  mt_apply (pure_observe (monoNat_auth_agree γ.jPop (.own (Qp.half 1)) (.own (Qp.half 1)) popped jPop))
  mt_splitl [hPop1, hPop2]; · mt_frame
  mt_intro %heq_p ⟨hPop1, hPop2⟩; subst heq_p
  mt_apply (entails_cut ((monoNat_update_2 γ.jPop dfrac_half_op_half (n := popped) (n' := popped + 1) (by omega)).trans (bupd_to_fupd (E := E))))
  mt_splitl [hPop1, hPop2]; · mt_frame
  mt_intro hUpP; mt_mod hUpP as hUpP'; mt_cases hUpP' as ⟨hPop1', hPop2'⟩
  rcases w with ⟨w, hw⟩
  match w with
  | 0 =>
    mt_apply (pure_observe (ghostHalf_agree γ.w0 0 b0))
    mt_splitl [hWOut, hB0]; · mt_frame
    mt_intro %hb ⟨hWOut, hB0⟩; subst hb
    mt_apply (entails_cut ((ghostHalf_update γ.w0 0 0 1).trans (bupd_to_fupd (E := E))))
    mt_splitl [hWOut, hB0]; · mt_frame
    mt_intro hUW; mt_mod hUW as hUW'; mt_cases hUW' as ⟨hWOut', hB0'⟩
    mt_modintro; mt_splitl [hPop2', hRP, hB0', hB1, hB2, hB3]
    · mt_exists (popped + 1), rPush, 1, b1, b2, b3
      mt_splitl []; · mt_pure; omega
      mt_frame
    mt_frame
  | 1 =>
    mt_apply (pure_observe (ghostHalf_agree γ.w1 0 b1))
    mt_splitl [hWOut, hB1]; · mt_frame
    mt_intro %hb ⟨hWOut, hB1⟩; subst hb
    mt_apply (entails_cut ((ghostHalf_update γ.w1 0 0 1).trans (bupd_to_fupd (E := E))))
    mt_splitl [hWOut, hB1]; · mt_frame
    mt_intro hUW; mt_mod hUW as hUW'; mt_cases hUW' as ⟨hWOut', hB1'⟩
    mt_modintro; mt_splitl [hPop2', hRP, hB0, hB1', hB2, hB3]
    · mt_exists (popped + 1), rPush, b0, 1, b2, b3
      mt_splitl []; · mt_pure; omega
      mt_frame
    mt_frame
  | 2 =>
    mt_apply (pure_observe (ghostHalf_agree γ.w2 0 b2))
    mt_splitl [hWOut, hB2]; · mt_frame
    mt_intro %hb ⟨hWOut, hB2⟩; subst hb
    mt_apply (entails_cut ((ghostHalf_update γ.w2 0 0 1).trans (bupd_to_fupd (E := E))))
    mt_splitl [hWOut, hB2]; · mt_frame
    mt_intro hUW; mt_mod hUW as hUW'; mt_cases hUW' as ⟨hWOut', hB2'⟩
    mt_modintro; mt_splitl [hPop2', hRP, hB0, hB1, hB2', hB3]
    · mt_exists (popped + 1), rPush, b0, b1, 1, b3
      mt_splitl []; · mt_pure; omega
      mt_frame
    mt_frame
  | 3 =>
    mt_apply (pure_observe (ghostHalf_agree γ.w3 0 b3))
    mt_splitl [hWOut, hB3]; · mt_frame
    mt_intro %hb ⟨hWOut, hB3⟩; subst hb
    mt_apply (entails_cut ((ghostHalf_update γ.w3 0 0 1).trans (bupd_to_fupd (E := E))))
    mt_splitl [hWOut, hB3]; · mt_frame
    mt_intro hUW; mt_mod hUW as hUW'; mt_cases hUW' as ⟨hWOut', hB3'⟩
    mt_modintro; mt_splitl [hPop2', hRP, hB0, hB1, hB2, hB3']
    · mt_exists (popped + 1), rPush, b0, b1, b2, 1
      mt_splitl []; · mt_pure; omega
      mt_frame
    mt_frame
  | _ + 4 => omega

private theorem acct_dec_worker {E : CoPset} (γ : FanoutHandle) (nchunks rPush : Nat)
    (w : Fin 4) :
    Iris.BI.Entails
      iprop(acctBody γ nchunks ∗ ghostHalf γ.rPush rPush ∗ ghostHalf (γ.workerGName w) 1)
      (Iris.fupd E E iprop(acctBody γ nchunks ∗ ghostHalf γ.rPush (rPush + 1) ∗
                           ghostHalf (γ.workerGName w) 0)) := by
  unfold acctBody
  mt_start as ⟨⟨%jPop, ⟨%rPush2, ⟨%b0, ⟨%b1, ⟨%b2, ⟨%b3, ⟨%hinv, ⟨hJP, ⟨hRP2, ⟨hB0, ⟨hB1, ⟨hB2, hB3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨hRP1, hWOut⟩⟩
  mt_apply (pure_observe (ghostHalf_agree γ.rPush rPush rPush2))
  mt_splitl [hRP1, hRP2]; · mt_frame
  mt_intro %heq_r ⟨hRP1, hRP2⟩; subst heq_r
  mt_apply (entails_cut ((ghostHalf_update γ.rPush rPush rPush (rPush + 1)).trans (bupd_to_fupd (E := E))))
  mt_splitl [hRP1, hRP2]; · mt_frame
  mt_intro hUpR; mt_mod hUpR as hUpR'; mt_cases hUpR' as ⟨hRP1', hRP2'⟩
  rcases w with ⟨w, hw⟩
  match w with
  | 0 =>
    mt_apply (pure_observe (ghostHalf_agree γ.w0 1 b0))
    mt_splitl [hWOut, hB0]; · mt_frame
    mt_intro %hb ⟨hWOut, hB0⟩; subst hb
    mt_apply (entails_cut ((ghostHalf_update γ.w0 1 1 0).trans (bupd_to_fupd (E := E))))
    mt_splitl [hWOut, hB0]; · mt_frame
    mt_intro hUW; mt_mod hUW as hUW'; mt_cases hUW' as ⟨hWOut', hB0'⟩
    mt_modintro; mt_splitl [hJP, hRP2', hB0', hB1, hB2, hB3]
    · mt_exists jPop, (rPush + 1), 0, b1, b2, b3
      mt_splitl []; · mt_pure; omega
      mt_frame
    mt_frame
  | 1 =>
    mt_apply (pure_observe (ghostHalf_agree γ.w1 1 b1))
    mt_splitl [hWOut, hB1]; · mt_frame
    mt_intro %hb ⟨hWOut, hB1⟩; subst hb
    mt_apply (entails_cut ((ghostHalf_update γ.w1 1 1 0).trans (bupd_to_fupd (E := E))))
    mt_splitl [hWOut, hB1]; · mt_frame
    mt_intro hUW; mt_mod hUW as hUW'; mt_cases hUW' as ⟨hWOut', hB1'⟩
    mt_modintro; mt_splitl [hJP, hRP2', hB0, hB1', hB2, hB3]
    · mt_exists jPop, (rPush + 1), b0, 0, b2, b3
      mt_splitl []; · mt_pure; omega
      mt_frame
    mt_frame
  | 2 =>
    mt_apply (pure_observe (ghostHalf_agree γ.w2 1 b2))
    mt_splitl [hWOut, hB2]; · mt_frame
    mt_intro %hb ⟨hWOut, hB2⟩; subst hb
    mt_apply (entails_cut ((ghostHalf_update γ.w2 1 1 0).trans (bupd_to_fupd (E := E))))
    mt_splitl [hWOut, hB2]; · mt_frame
    mt_intro hUW; mt_mod hUW as hUW'; mt_cases hUW' as ⟨hWOut', hB2'⟩
    mt_modintro; mt_splitl [hJP, hRP2', hB0, hB1, hB2', hB3]
    · mt_exists jPop, (rPush + 1), b0, b1, 0, b3
      mt_splitl []; · mt_pure; omega
      mt_frame
    mt_frame
  | 3 =>
    mt_apply (pure_observe (ghostHalf_agree γ.w3 1 b3))
    mt_splitl [hWOut, hB3]; · mt_frame
    mt_intro %hb ⟨hWOut, hB3⟩; subst hb
    mt_apply (entails_cut ((ghostHalf_update γ.w3 1 1 0).trans (bupd_to_fupd (E := E))))
    mt_splitl [hWOut, hB3]; · mt_frame
    mt_intro hUW; mt_mod hUW as hUW'; mt_cases hUW' as ⟨hWOut', hB3'⟩
    mt_modintro; mt_splitl [hJP, hRP2', hB0, hB1, hB2, hB3']
    · mt_exists jPop, (rPush + 1), b0, b1, b2, 0
      mt_splitl []; · mt_pure; omega
      mt_frame
    mt_frame
  | _ + 4 => omega

private theorem acct_observe_all_done (γ : FanoutHandle) (nchunks rPush : Nat) :
    iprop(acctBody γ nchunks ∗ ghostHalf γ.rPush rPush ∗
          ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
          monoNatLb γ.jPop nchunks) ⊢
      iprop(acctBody γ nchunks ∗ ghostHalf γ.rPush rPush ∗ ⌜rPush = nchunks⌝) := by
  unfold acctBody
  mt_start as ⟨⟨%jPop, ⟨%rPush2, ⟨%b0, ⟨%b1, ⟨%b2, ⟨%b3, ⟨%hinv, ⟨hJP, ⟨hRP2, ⟨hB0, ⟨hB1, ⟨hB2, hB3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
               ⟨hRP1, ⟨hW0, ⟨hW1, ⟨hW2, ⟨hW3, #hLb⟩⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree γ.rPush rPush rPush2))
  mt_splitl [hRP1, hRP2]; · mt_frame
  mt_intro %heq_r ⟨hRP1, hRP2⟩; subst heq_r
  mt_apply (pure_observe (ghostHalf_agree γ.w0 0 b0))
  mt_splitl [hW0, hB0]; · mt_frame
  mt_intro %hb0 ⟨hW0, hB0⟩; subst hb0
  mt_apply (pure_observe (ghostHalf_agree γ.w1 0 b1))
  mt_splitl [hW1, hB1]; · mt_frame
  mt_intro %hb1 ⟨hW1, hB1⟩; subst hb1
  mt_apply (pure_observe (ghostHalf_agree γ.w2 0 b2))
  mt_splitl [hW2, hB2]; · mt_frame
  mt_intro %hb2 ⟨hW2, hB2⟩; subst hb2
  mt_apply (pure_observe (ghostHalf_agree γ.w3 0 b3))
  mt_splitl [hW3, hB3]; · mt_frame
  mt_intro %hb3 ⟨hW3, hB3⟩; subst hb3
  mt_apply (pure_observe (monoNat_lb_valid γ.jPop (.own (Qp.half 1)) jPop nchunks))
  mt_splitl [hJP]; · mt_frame
  mt_intro %hlb ⟨hJP, _⟩
  mt_splitl [hJP, hRP2, hB0, hB1, hB2, hB3]
  · mt_exists jPop, rPush, 0, 0, 0, 0
    mt_splitl []; · mt_pure; exact hinv
    mt_frame
  mt_splitl [hRP1]; · mt_exact hRP1
  mt_pure; omega

public theorem jobs_recv_some_shift {N_acct : AtomSep.MtIris.Namespace} {E : CoPset} {γ : FanoutHandle}
    {dataAddr : BitVec 64} {len nchunks : Nat} (hsub : N_acct.mask ⊆ E) (w : Fin 4)
    (m : MtMsg) (q' : List MtMsg) (closed : Bool) :
    Iris.BI.Entails
      iprop((AcctInv N_acct γ nchunks ∗ ghostHalf (γ.workerGName w) 0) ∗
            jobsGhost γ dataAddr len nchunks (m :: q') closed)
      (Iris.fupd E E iprop(jobsGhost γ dataAddr len nchunks q' closed ∗
                           (ghostHalf (γ.workerGName w) 1 ∗ setElem γ.tok m.1.toNat ∗
                            ⌜ValidJob dataAddr len nchunks m⌝))) := by
  unfold jobsGhost AcctInv
  mt_start as ⟨⟨#hAcct, hWOut⟩, ⟨%sent, ⟨%popped, ⟨%hp, ⟨hSentIn, ⟨hClIn, ⟨hPop1, hQ⟩⟩⟩⟩⟩⟩⟩
  have hQeq : sepBigMt (List.map (fun m => iprop(setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidJob dataAddr len nchunks m⌝)) (m :: q')) =
      iprop((setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidJob dataAddr len nchunks m⌝) ∗
            sepBigMt (List.map (fun m => iprop(setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidJob dataAddr len nchunks m⌝)) q')) := rfl
  mt_apply (entails_cut (A := sepBigMt (List.map (fun m => iprop(setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidJob dataAddr len nchunks m⌝)) (m :: q')))
    (B := iprop((setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidJob dataAddr len nchunks m⌝) ∗
                sepBigMt (List.map (fun m => iprop(setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidJob dataAddr len nchunks m⌝)) q')))
    (by rw [hQeq]))
  mt_splitl [hQ]; · mt_exact hQ
  mt_intro ⟨⟨hTok, %hVal⟩, hQ'⟩
  have hpop_lt : popped + 1 ≤ nchunks := by simp at hp; omega
  mt_inv hAcct as hBody, hClose
  mt_apply (entails_cut (acct_inc_worker (E := E \ N_acct.mask) γ nchunks popped hpop_lt w))
  mt_splitl [hBody, hPop1, hWOut]; · mt_frame
  mt_intro hUp; mt_mod hUp as hUp'; mt_cases hUp' as ⟨hBody', ⟨hPop1', hWOut'⟩⟩
  mt_specialize hClose with hBody'
  mt_mod hClose as hClDone
  mt_modintro
  mt_splitl [hSentIn, hClIn, hPop1', hQ']
  · mt_exists sent, (popped + 1)
    mt_splitl []; · mt_pure; exact ⟨by simp at hp; omega, hp.2.1, hp.2.2⟩
    mt_frame
  mt_frame; mt_pure; exact hVal

public theorem jobs_recv_closed_shift {N_acct : AtomSep.MtIris.Namespace} {E : CoPset} {γ : FanoutHandle}
    {dataAddr : BitVec 64} {len nchunks : Nat} (w : Fin 4) :
    Iris.BI.Entails
      iprop((AcctInv N_acct γ nchunks ∗ ghostHalf (γ.workerGName w) 0) ∗
            jobsGhost γ dataAddr len nchunks [] true)
      (Iris.fupd E E iprop(jobsGhost γ dataAddr len nchunks [] true ∗ workerPost γ nchunks w)) := by
  unfold jobsGhost
  mt_start as ⟨⟨#hA0, hWOut⟩, ⟨%sent, ⟨%popped, ⟨%hp, ⟨hSentIn, ⟨hClIn, ⟨hPop, hQ⟩⟩⟩⟩⟩⟩⟩
  have hpop_eq : popped = nchunks := by simp at hp; omega
  subst hpop_eq
  mt_apply (entails_cut (monoNat_lb_get γ.jPop (.own (Qp.half 1)) popped))
  mt_splitl [hPop]; · mt_exact hPop
  mt_intro ⟨hPop, #hLb⟩
  mt_modintro
  mt_splitl [hSentIn, hClIn, hPop, hQ]
  · mt_exists sent, popped
    mt_splitl []; · mt_pure; exact hp
    mt_frame
  · unfold workerPost; mt_frame

public theorem res_send_shift {N_acct : AtomSep.MtIris.Namespace} {E : CoPset} {γ : FanoutHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat} (hsub : N_acct.mask ⊆ E) (w : Fin 4)
    (msg : MtMsg) (hval : ValidRes dataBytes len nchunks msg) (q : List MtMsg) (closed : Bool) :
    Iris.BI.Entails
      iprop((AcctInv N_acct γ nchunks ∗ ghostHalf (γ.workerGName w) 1 ∗ setElem γ.tok msg.1.toNat) ∗
            resGhost γ dataBytes len nchunks q closed)
      (Iris.fupd E E iprop(resGhost γ dataBytes len nchunks (q ++ [msg]) closed ∗
                           ghostHalf (γ.workerGName w) 0)) := by
  unfold resGhost AcctInv
  mt_start as ⟨⟨#hAcct, ⟨hWOut, hTok⟩⟩, ⟨%rPush, ⟨%rPop, ⟨%hrp, ⟨hRP1, ⟨hRPo, hQ⟩⟩⟩⟩⟩⟩
  mt_inv hAcct as hBody, hClose
  mt_apply (entails_cut (acct_dec_worker (E := E \ N_acct.mask) γ nchunks rPush w))
  mt_splitl [hBody, hRP1, hWOut]; · mt_frame
  mt_intro hUp; mt_mod hUp as hUp'; mt_cases hUp' as ⟨hBody', ⟨hRP1', hWOut'⟩⟩
  mt_specialize hClose with hBody'
  mt_mod hClose as hClDone
  mt_modintro
  mt_splitl [hRP1', hRPo, hQ, hTok]
  · mt_exists (rPush + 1), rPop
    mt_splitl []; · mt_pure; simp [List.length_append]; omega
    rw [List.map_append, sepBigMt_append]
    simp only [List.map_cons, List.map_nil, sepBigMt_cons, sepBigMt_nil]
    mt_frame; mt_splitl []; · mt_pure; exact hval
    mt_frame
  mt_exact hWOut'

public theorem res_close_shift {E : CoPset} {γ : FanoutHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat} (q : List MtMsg) (closed : Bool) :
    Iris.BI.Entails
      iprop((emp : MtIPropFor FanoutExtra) ∗ resGhost γ dataBytes len nchunks q closed)
      (Iris.fupd E E iprop(resGhost γ dataBytes len nchunks q true ∗ emp)) := by
  mt_start as ⟨_, hR⟩; mt_modintro; mt_splitl [hR]; · mt_exact hR
  mt_frame

public theorem res_recv_some_shift {N_acct : AtomSep.MtIris.Namespace} {E : CoPset} {γ : FanoutHandle}
    {dataBytes : List (BitVec 8)} {len nchunks count : Nat}
    (m : MtMsg) (q' : List MtMsg) (closed : Bool) :
    Iris.BI.Entails
      iprop((AcctInv N_acct γ nchunks ∗ ghostHalf γ.rPop count ∗
             ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
             monoNatLb γ.jPop nchunks) ∗
            resGhost γ dataBytes len nchunks (m :: q') closed)
      (Iris.fupd E E iprop(resGhost γ dataBytes len nchunks q' closed ∗
                           (ghostHalf γ.rPop (count + 1) ∗
                            ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
                            setElem γ.tok m.1.toNat ∗ ⌜ValidRes dataBytes len nchunks m⌝))) := by
  unfold resGhost
  mt_start as ⟨⟨#hA0, ⟨hRPoOut, ⟨hW0, ⟨hW1, ⟨hW2, ⟨hW3, #hLb0⟩⟩⟩⟩⟩⟩, ⟨%rPush, ⟨%rPop, ⟨%hrp, ⟨hRP, ⟨hRPoIn, hQ⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (A := sepBigMt (List.map (fun m => iprop(setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidRes dataBytes len nchunks m⌝)) (m :: q')))
    (B := iprop((setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidRes dataBytes len nchunks m⌝) ∗
                sepBigMt (List.map (fun m => iprop(setElem (Extra := FanoutExtra) γ.tok m.1.toNat ∗ ⌜ValidRes dataBytes len nchunks m⌝)) q')))
    .rfl)
  mt_splitl [hQ]; · mt_exact hQ
  mt_intro ⟨⟨hTok, %hVal⟩, hQ'⟩
  mt_apply (pure_observe (ghostHalf_agree γ.rPop count rPop))
  mt_splitl [hRPoOut, hRPoIn]; · mt_frame
  mt_intro %heq ⟨hRPoOut, hRPoIn⟩; subst heq
  mt_apply (entails_cut ((ghostHalf_update γ.rPop count count (count + 1)).trans (bupd_to_fupd (E := E))))
  mt_splitl [hRPoOut, hRPoIn]; · mt_frame
  mt_intro hU; mt_mod hU as hU'; mt_cases hU' as ⟨hRPoOut', hRPoIn'⟩
  mt_modintro
  mt_splitl [hRP, hRPoIn', hQ']
  · mt_exists rPush, (count + 1)
    mt_splitl []; · mt_pure; simp at hrp; omega
    mt_frame
  mt_frame; mt_pure; exact hVal

public theorem res_recv_closed_shift {N_acct : AtomSep.MtIris.Namespace} {E : CoPset} {γ : FanoutHandle}
    {dataBytes : List (BitVec 8)} {len nchunks count : Nat} (hsub : N_acct.mask ⊆ E) :
    Iris.BI.Entails
      iprop((AcctInv N_acct γ nchunks ∗ ghostHalf γ.rPop count ∗
             ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
             monoNatLb γ.jPop nchunks) ∗
            resGhost γ dataBytes len nchunks [] true)
      (Iris.fupd E E iprop(resGhost γ dataBytes len nchunks [] true ∗ ⌜count = nchunks⌝)) := by
  unfold resGhost AcctInv
  mt_start as ⟨⟨#hAcct, ⟨hRPoOut, ⟨hW0, ⟨hW1, ⟨hW2, ⟨hW3, #hLb⟩⟩⟩⟩⟩⟩, ⟨%rPush, ⟨%rPop, ⟨%hrp, ⟨hRP1, ⟨hRPoIn, hQ⟩⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree γ.rPop count rPop))
  mt_splitl [hRPoOut, hRPoIn]; · mt_frame
  mt_intro %heq_pop ⟨hRPoOut, hRPoIn⟩; subst heq_pop
  mt_inv hAcct as hBody, hClose
  mt_apply (entails_cut (acct_observe_all_done γ nchunks rPush))
  mt_splitl [hBody, hRP1, hW0, hW1, hW2, hW3]; · mt_frame
  mt_intro ⟨hBody', ⟨hRP1, %hrp_eq⟩⟩
  have hcount : count = nchunks := by simp at hrp; omega
  mt_specialize hClose with hBody'
  mt_mod hClose as hClDone
  mt_modintro
  mt_splitl [hRP1, hRPoIn, hQ]
  · mt_exists rPush, count
    mt_splitl []; · mt_pure; exact hrp
    mt_frame
  mt_pure; exact hcount

/-! ### `g_seen` / `g_got` Token-Indexed Invariant (`seenResInv`) -/

public def seenSlot (γTok : GName) (dataBytes : List (BitVec 8)) (len : Nat)
    (seen : List (BitVec 8)) (got : List (BitVec 32)) (k : Nat) : MtIPropFor FanoutExtra :=
  if seen[k]?.getD 0#8 == 0#8 then iprop(emp)
  else iprop(setElem γTok k ∗ ⌜got[k]?.getD 0#32 = crc32Update 0#32 (chunkSlice dataBytes len k)⌝)

public def seenResInv (γTok : GName) (dataBytes : List (BitVec 8)) (len nchunks : Nat)
    (seen : List (BitVec 8)) (got : List (BitVec 32)) : MtIPropFor FanoutExtra :=
  bigSepFin nchunks (fun k => seenSlot γTok dataBytes len seen got k.val)

public theorem seenResInv_init (γTok : GName) (dataBytes : List (BitVec 8)) (len nchunks : Nat) :
    (iprop(emp) : MtIPropFor FanoutExtra) ⊢
      seenResInv γTok dataBytes len nchunks (List.replicate 64 0#8) (List.replicate 64 0#32) := by
  unfold seenResInv
  have haux : ∀ m (P : Fin m → MtIPropFor FanoutExtra), (∀ i, iprop(emp) ⊢ P i) →
      (iprop(emp) : MtIPropFor FanoutExtra) ⊢ bigSepFin m P := by
    intro m
    induction m with
    | zero => intro P _; simp [bigSepFin_zero]
    | succ r ih =>
      intro P hP
      simp only [bigSepFin_succ]
      mt_start; mt_splitl []
      · mt_apply (hP 0); mt_frame
      · mt_apply (ih (fun j => P j.succ) (fun j => hP j.succ)); mt_frame
  refine haux nchunks _ fun k => ?_
  unfold seenSlot
  have hget : (List.replicate 64 0#8)[k.val]?.getD 0#8 = 0#8 := by
    by_cases h : k.val < 64
    · rw [List.getElem?_replicate]; simp [h]
    · rw [List.getElem?_replicate]; simp [h]
  rw [hget]; simp only [beq_self_eq_true, ↓reduceIte]; exact .rfl

private theorem bigSepFin_update_idx {Extra : Nat → Iris.GFunctor}
    {n : Nat} {P Q : Fin n → MtIPropFor Extra} (i : Fin n)
    (hother : ∀ j : Fin n, j ≠ i → P j ⊢ Q j) :
    bigSepFin n P ⊢ iprop(P i ∗ (Q i -∗ bigSepFin n Q)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [bigSepFin_succ]
    cases i using Fin.cases with
    | zero =>
      mt_start as ⟨h0, hRest⟩
      mt_splitl [h0]; · mt_exact h0
      mt_intro hQ0; mt_splitl [hQ0]; · mt_exact hQ0
      mt_apply (bigSepFin_mono fun j => hother j.succ (Fin.succ_ne_zero j))
      mt_exact hRest
    | succ j =>
      mt_start as ⟨h0, hRest⟩
      mt_apply (entails_cut (ih j (fun k hk => hother k.succ (fun h => hk (Fin.succ_inj.mp h)))))
      mt_splitl [hRest]; · mt_exact hRest
      mt_intro ⟨hPj, hK⟩
      mt_splitl [hPj]; · mt_exact hPj
      mt_intro hQj
      mt_splitl [h0]
      · mt_apply (hother 0 (Fin.succ_ne_zero j).symm); mt_exact h0
      · mt_specialize hK with hQj; mt_exact hK

/-- Inserting a fresh chunk result `(idx, crc)` into `seenResInv` proves `seen[idx] = 0#8`
    (otherwise duplicate `setElem γTok idx` contradicts `setElem_exclusive`) and updates `seen`
    and `got` at `idx`. -/
public theorem seenResInv_insert (γTok : GName) (dataBytes : List (BitVec 8))
    (len nchunks idx : Nat) (seen : List (BitVec 8)) (got : List (BitVec 32))
    (hidx_n : idx < nchunks) (hseen_len : seen.length = 64) (hgot_len : got.length = 64)
    (hn : nchunks ≤ 64) :
    iprop(seenResInv γTok dataBytes len nchunks seen got ∗ setElem γTok idx) ⊢
      iprop(⌜seen[idx]'(by omega) = 0#8⌝ ∗
            seenResInv γTok dataBytes len nchunks
              (seen.set idx 1#8)
              (got.set idx (crc32Update 0#32 (chunkSlice dataBytes len idx)))) := by
  unfold seenResInv
  let iFin : Fin nchunks := ⟨idx, hidx_n⟩
  have hupd := bigSepFin_update_idx (n := nchunks)
    (P := fun k : Fin nchunks => seenSlot γTok dataBytes len seen got k.val)
    (Q := fun k : Fin nchunks => seenSlot γTok dataBytes len (seen.set idx 1#8)
      (got.set idx (crc32Update 0#32 (chunkSlice dataBytes len idx))) k.val) iFin
    fun j hj => by
      have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
      unfold seenSlot
      rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_ne (Ne.symm hne)]
  mt_start as ⟨hInv, hTok⟩
  mt_apply (entails_cut hupd); mt_splitl [hInv]; · mt_exact hInv
  mt_intro ⟨hSlot, hK⟩
  by_cases hz : seen[idx]'(by omega) = 0#8
  · mt_splitl []; · mt_pure; exact hz
    mt_apply hK
    have hslot_new : seenSlot γTok dataBytes len (seen.set idx 1#8)
        (got.set idx (crc32Update 0#32 (chunkSlice dataBytes len idx))) iFin.val =
        iprop(setElem γTok idx ∗ ⌜True⌝) := by
      unfold seenSlot
      rw [show iFin.val = idx from rfl, List.getElem?_set_self (by omega),
          List.getElem?_set_self (by omega)]
      simp only [Option.getD_some, show (1#8 == 0#8) = false by decide, Bool.false_eq_true, ↓reduceIte,
        eq_self]
    rw [hslot_new]
    mt_splitl [hTok]; · mt_exact hTok
    mt_pure; trivial
  · have hslot_eq : seenSlot γTok dataBytes len seen got iFin.val =
        iprop(setElem γTok idx ∗
              ⌜got[idx]?.getD 0#32 = crc32Update 0#32 (chunkSlice dataBytes len idx)⌝) := by
      unfold seenSlot
      rw [show iFin.val = idx from rfl, List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ↓reduceIte]
    mt_apply (entails_cut (A := seenSlot γTok dataBytes len seen got iFin.val)
      (B := iprop(setElem γTok idx ∗
        ⌜got[idx]?.getD 0#32 = crc32Update 0#32 (chunkSlice dataBytes len idx)⌝))
      (by rw [hslot_eq]))
    mt_splitl [hSlot]; · mt_exact hSlot
    mt_intro ⟨hTok2, %hG⟩
    mt_apply (pure_observe (setElem_exclusive γTok idx))
    mt_splitl [hTok, hTok2]; · mt_frame
    mt_intro %hFalse _
    exact False.elim hFalse

public theorem seenResInv_all_got (γTok : GName) (dataBytes : List (BitVec 8))
    (len nchunks : Nat) (seen : List (BitVec 8)) (got : List (BitVec 32))
    (hfull : countNonZero seen nchunks = nchunks) :
    seenResInv γTok dataBytes len nchunks seen got ⊢
      ⌜∀ k, k < nchunks → got[k]?.getD 0#32 = crc32Update 0#32 (chunkSlice dataBytes len k)⌝ := by
  have hall_nz := countNonZero_eq_all_nonzero hfull
  unfold seenResInv
  have haux : ∀ (m : Nat) (P : Fin m → MtIPropFor FanoutExtra) (Φ : Fin m → Prop),
      (∀ i, P i ⊢ ⌜Φ i⌝) → bigSepFin m P ⊢ ⌜∀ i, Φ i⌝ := by
    intro m
    induction m with
    | zero =>
      intro P Φ _
      exact pure_intro fun i => Fin.elim0 i
    | succ r ih =>
      intro P Φ hP
      simp only [bigSepFin_succ]
      refine (sep_mono (hP 0) (ih _ _ fun j => hP j.succ)).trans ?_
      refine pure_elim_sep_l fun h0 => ?_
      refine pure_elim' fun hrest => pure_intro fun i => ?_
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact hrest j
  refine (haux nchunks _
    (fun i => got[i.val]?.getD 0#32 = crc32Update 0#32 (chunkSlice dataBytes len i.val))
    fun i => ?_).trans (pure_elim' fun h => pure_intro fun k hk => h ⟨k, hk⟩)
  unfold seenSlot
  have hnz := hall_nz i.val i.isLt
  rw [beq_eq_false_iff_ne.mpr hnz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact sep_elim_right

end CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32
