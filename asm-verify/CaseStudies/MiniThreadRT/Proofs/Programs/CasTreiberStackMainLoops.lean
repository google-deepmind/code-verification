/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackWorkers
import ProofLib.Arm64.Concurrent.Lib.Ipm
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
import Iris.BI.DerivedLaws
import ProofLib.Arm64.BV.EvalPure
import ProofLib.Core.BV.FlagsCore

/-!
# `c_main` Helper Loops, Buffer Carvers, & Post-Wait Verification (`CasTreiberStackMainLoops`)

Provides:
- `cMainWords` (all 132 linked instructions of `c_main` at `0x1010494`), disjoint namespaces
  (`N_head`, `N_handoff`, `N_wg_push`, `N_wg_pop`), and chunk-partition arithmetic (`chunkPt`).
- Stack/BSS carving helpers (`ptsToBytes_split_96`, `ptsToBytes_split_nodes`,
  `ptsToBytes_split_args`, `ptsToBytes_split_stacks`, `ptsToBytes_split_u64s_m`,
  `ptsToBytes_to_u64_list`).
- `c_main_epilogue_spec` (`0x101067c..0x1010694`).
- `c_main_init_loop_spec` (`0x10104e8..0x1010504` -> `0x1010508`).
- `c_main_after_pop_wait_spec` (`0x101060c..0x1010694`: aggregate loop + final atomic load +
  all 4 panic-check branches proved not-taken + epilogue).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. Linked `c_main` Words, Disjoint Namespaces, & Pure Partition/List Helpers -/

public abbrev cMainWords : List (BitVec 32) :=
  [ 0xf81a0ffe#32, 0xd503201f#32, 0x10181440#32, 0x52a00021#32
  , 0xa9016ffc#32, 0xa90267fa#32, 0xa9035ff8#32, 0xa90457f6#32
  , 0xa9054ff4#32, 0x97ffff49#32, 0xd343fc18#32, 0xb4000df8#32
  , 0xaa0003f3#32, 0xaa1f03f9#32, 0xaa1f03f7#32, 0x12800008#32
  , 0xd503201f#32, 0x10181269#32, 0x9000008a#32, 0x911b014a#32
  , 0xaa1803eb#32, 0xf840852c#32, 0xb9000148#32, 0xf100056b#32
  , 0xf81f814c#32, 0x8b190199#32, 0xca170197#32, 0x9100414a#32
  , 0x54ffff21#32, 0xd503201f#32, 0x10080d20#32, 0x12800001#32
  , 0x97ffff45#32, 0xd503201f#32, 0x10180cf4#32, 0xaa1403e0#32
  , 0x97ffff4a#32, 0xd503201f#32, 0x10180fa0#32, 0x97ffff47#32
  , 0xf100827f#32, 0x52800088#32, 0xaa1f03fb#32, 0xaa1f03fc#32
  , 0xd503201f#32, 0x10200f13#32, 0xd0000215#32, 0x911e42b5#32
  , 0x9a88331a#32, 0xd503201f#32, 0x10fff2d6#32, 0x9ada0b68#32
  , 0x8b1b031b#32, 0xaa1403e0#32, 0x52800021#32, 0x9ada0b69#32
  , 0xa900227c#32, 0x9100079c#32, 0xf9000a69#32, 0x97ffff35#32
  , 0xaa1603e0#32, 0xaa1303e1#32, 0xaa1503e2#32, 0x97ffff47#32
  , 0xeb1c035f#32, 0x91006273#32, 0x91400ab5#32, 0x54fffe01#32
  , 0xd503201f#32, 0x10180880#32, 0x97ffff35#32, 0xd503201f#32
  , 0x10200bb3#32, 0xd0000254#32, 0x911e4294#32, 0xd503201f#32
  , 0x10180af5#32, 0xd503201f#32, 0x10fff176#32, 0xaa1a03fb#32
  , 0xaa1503e0#32, 0x52800021#32, 0x97ffff1e#32, 0xaa1603e0#32
  , 0xaa1303e1#32, 0xaa1403e2#32, 0x97ffff30#32, 0xf100077b#32
  , 0x91006273#32, 0x91400a94#32, 0x54fffec1#32, 0xd503201f#32
  , 0x101808e0#32, 0x97ffff1e#32, 0xaa1f03f3#32, 0xaa1f03f4#32
  , 0xaa1f03f5#32, 0xd503201f#32, 0x10180528#32, 0xd503201f#32
  , 0x101805e9#32, 0xd503201f#32, 0x101806aa#32, 0xf840850b#32
  , 0xf100075a#32, 0xf840852c#32, 0xf840854d#32, 0x8b150175#32
  , 0x8b140194#32, 0xca1301b3#32, 0x54ffff21#32, 0xd503201f#32
  , 0x100802e0#32, 0x97fffef6#32, 0x3100041f#32, 0x540001c1#32
  , 0xeb1802bf#32, 0x54000181#32, 0xeb19029f#32, 0x54000141#32
  , 0xeb17027f#32, 0x54000101#32, 0xa9454ff4#32, 0xa94457f6#32
  , 0xa9435ff8#32, 0xa94267fa#32, 0xa9416ffc#32, 0xf84607fe#32
  , 0xd65f03c0#32, 0xd503201f#32, 0x10f7d5e0#32, 0x97fffeba#32 ]

public abbrev N_head    : AtomSep.MtIris.Namespace := nsLeft nsRoot
public abbrev N_handoff : AtomSep.MtIris.Namespace := nsLeft (nsRight nsRoot)
public abbrev N_wg_push : AtomSep.MtIris.Namespace := nsLeft (nsRight (nsRight nsRoot))
public abbrev N_wg_pop  : AtomSep.MtIris.Namespace := nsRight (nsRight (nsRight nsRoot))

public theorem n_handoff_sub_diff_head :
    N_handoff.mask ⊆ (⊤ : CoPset) \ N_head.mask := by
  intro p hp
  exact CoPset.in_diff.mpr ⟨CoPset.subseteq_top p hp, fun hl =>
    nsDisjoint nsRoot p ⟨hl, nsLeft_sub (nsRight nsRoot) p hp⟩⟩

@[expose] public def chunkPt (n W w : Nat) : Nat := (w * n) / W

public theorem chunkPt_zero (n W : Nat) : chunkPt n W 0 = 0 := by
  simp [chunkPt]

public theorem chunkPt_end (n W : Nat) (hW : 0 < W) : chunkPt n W W = n := by
  simp [chunkPt, Nat.mul_div_cancel_left n hW]

public theorem chunkPt_mono (n W w : Nat) : chunkPt n W w ≤ chunkPt n W (w + 1) := by
  unfold chunkPt
  exact Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ w))

public theorem chunkPt_le (n W w : Nat) (hW : 0 < W) (hw : w ≤ W) : chunkPt n W w ≤ n := by
  unfold chunkPt
  calc (w * n) / W ≤ (W * n) / W := Nat.div_le_div_right (Nat.mul_le_mul_right n hw)
    _ = n := Nat.mul_div_cancel_left n hW

public def flattenFin : (m : Nat) → (Fin m → List Nat) → List Nat
  | 0, _ => []
  | m + 1, f => f 0 ++ flattenFin m (fun i => f i.succ)

public theorem flattenFin_length (m : Nat) (f : Fin m → List Nat) :
    (flattenFin m f).length = sumFin m (fun w => (f w).length) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [flattenFin, List.length_append, sumFin, ih]

public theorem mem_flattenFin {m : Nat} {f : Fin m → List Nat} {k : Nat}
    (h : k ∈ flattenFin m f) : ∃ w : Fin m, k ∈ f w := by
  induction m with
  | zero => cases h
  | succ m ih =>
    simp only [flattenFin, List.mem_append] at h
    cases h with
    | inl h0 => exact ⟨0, h0⟩
    | inr hr =>
      obtain ⟨w, hw⟩ := ih hr
      exact ⟨w.succ, hw⟩

public def sumFinU64 : (m : Nat) → (Fin m → BitVec 64) → BitVec 64
  | 0, _ => 0#64
  | m + 1, f => f 0 + sumFinU64 m (fun i => f i.succ)

public def xorFinU64 : (m : Nat) → (Fin m → BitVec 64) → BitVec 64
  | 0, _ => 0#64
  | m + 1, f => f 0 ^^^ xorFinU64 m (fun i => f i.succ)

public theorem sumU64_flattenFin (m : Nat) (f : Fin m → List Nat) (v : Nat → BitVec 64) :
    sumU64 ((flattenFin m f).map v) = sumFinU64 m (fun w => sumU64 ((f w).map v)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [flattenFin, List.map_append, sumU64_append, sumFinU64, ih]

public theorem xorU64_flattenFin (m : Nat) (f : Fin m → List Nat) (v : Nat → BitVec 64) :
    xorU64 ((flattenFin m f).map v) = xorFinU64 m (fun w => xorU64 ((f w).map v)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [flattenFin, List.map_append, xorU64_append, xorFinU64, ih]

public theorem map_getD_range (vals : List (BitVec 64)) :
    (List.range vals.length).map (fun k => vals.getD k 0#64) = vals := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    simp [List.getD, hi2]

public theorem sepBigMt_append {Extra : Nat → Iris.GFunctor} (l1 l2 : List (MtIPropFor Extra)) :
    sepBigMt (Extra := Extra) (l1 ++ l2) = iprop(sepBigMt l1 ∗ sepBigMt l2) := by
  induction l1 with
  | nil => rw [List.nil_append, sepBigMt_nil]; exact eq_of_equiv_mt BI.emp_sep.symm
  | cons a rest ih =>
    simp only [List.cons_append, sepBigMt_cons, ih]
    exact eq_of_equiv_mt BI.sep_assoc.symm
where
  eq_of_equiv_mt {P Q : MtIPropFor Extra} (h : P ⊣⊢ Q) : P = Q := by
    cases P; cases Q; congr 1; funext n x; exact propext ⟨h.mp n x, h.mpr n x⟩

private theorem bv64_add_add (a b c d : BitVec 64) (h : b + c = d := by decide) :
    a + b + c = a + d := by rw [BitVec.add_assoc, h]

private theorem bv64_step_stride (base : BitVec 64) (s i : Nat) :
    base + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * i) = base + BitVec.ofNat 64 (s * (i + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem nodeValAddr_shift (base : BitVec 64) (i : Nat) :
    nodeValAddr (base + 16#64) i = nodeValAddr base (i + 1) :=
  bv64_step_stride base 16 i

private theorem nodeNextAddr_shift (base : BitVec 64) (i : Nat) :
    nodeNextAddr (base + 16#64) i = nodeNextAddr base (i + 1) := by
  unfold nodeNextAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1
  rw [Nat.mul_add, Nat.mul_one]; congr 1; omega

private theorem bv64_add_zero_mul (base : BitVec 64) (s : Nat) :
    base + BitVec.ofNat 64 (s * 0) = base := by
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

private theorem mod16_sub_const {sp c : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hc : c.toNat % 16 = 0 := by decide) : (sp - c).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; omega

/-! ## 2. Buffer & Stack Carving Helpers -/

public theorem ptsToBytes_split_96 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 96) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64,
        ptsTo64 addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1 ∗
        ptsTo64 (addr + 16#64) (.own 1) v2 ∗ ptsTo64 (addr + 24#64) (.own 1) v3 ∗
        ptsTo64 (addr + 32#64) (.own 1) v4 ∗ ptsTo64 (addr + 40#64) (.own 1) v5 ∗
        ptsTo64 (addr + 48#64) (.own 1) v6 ∗ ptsTo64 (addr + 56#64) (.own 1) v7 ∗
        ptsTo64 (addr + 64#64) (.own 1) v8 ∗ ptsTo64 (addr + 72#64) (.own 1) v9 ∗
        ptsTo64 (addr + 80#64) (.own 1) v10 ∗ ptsTo64 (addr + 88#64) (.own 1) v11) := by
  rw [ptsToBytes_split_at (Extra := Extra) addr (.own 1) bs 48 (by omega) (by omega)]
  refine (BI.sep_mono (ptsToBytes_split_48 addr (bs.take 48) (by simp [hlen]))
    (ptsToBytes_split_48 (addr + 48#64) (bs.drop 48) (by simp [hlen]))).trans ?_
  rw [bv64_add_add addr 48#64 8#64 56#64, bv64_add_add addr 48#64 16#64 64#64,
      bv64_add_add addr 48#64 24#64 72#64, bv64_add_add addr 48#64 32#64 80#64,
      bv64_add_add addr 48#64 40#64 88#64]
  mt_start as ⟨⟨%v0, ⟨%v1, ⟨%v2, ⟨%v3, ⟨%v4, ⟨%v5, ⟨a0, ⟨a1, ⟨a2, ⟨a3, ⟨a4, a5⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
               ⟨%v6, ⟨%v7, ⟨%v8, ⟨%v9, ⟨%v10, ⟨%v11, ⟨a6, ⟨a7, ⟨a8, ⟨a9, ⟨a10, a11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_exists v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11
  mt_splitl [a0]; · mt_exact a0
  mt_splitl [a1]; · mt_exact a1
  mt_splitl [a2]; · mt_exact a2
  mt_splitl [a3]; · mt_exact a3
  mt_splitl [a4]; · mt_exact a4
  mt_splitl [a5]; · mt_exact a5
  mt_splitl [a6]; · mt_exact a6
  mt_splitl [a7]; · mt_exact a7
  mt_splitl [a8]; · mt_exact a8
  mt_splitl [a9]; · mt_exact a9
  mt_splitl [a10]; · mt_exact a10
  mt_exact a11

public theorem ptsToBytes_split_nodes {Extra : Nat → Iris.GFunctor}
    (base : BitVec 64) (n : Nat) (bs : List (BitVec 8)) (hlen : 16 * n ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
      bigSepFin n (fun i => iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
        ptsTo64 (nodeValAddr base i.val) (.own 1) ov ∗
        ptsTo32 (nodeNextAddr base i.val) (.own 1) onx)) := by
  induction n generalizing base bs with
  | zero =>
    rw [bigSepFin_zero]; mt_start as _; mt_frame
  | succ k ih =>
    rw [bigSepFin_succ]
    rw [ptsToBytes_split_at (Extra := Extra) base (.own 1) bs 16 (by omega) hb]
    have hhead : ptsToBytes (Extra := Extra) base (.own 1) (bs.take 16) ⊢
        iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
          ptsTo64 (nodeValAddr base 0) (.own 1) ov ∗
          ptsTo32 (nodeNextAddr base 0) (.own 1) onx) := by
      refine (ptsToBytes_split_16 base (bs.take 16) (by simp; omega)).trans ?_
      mt_start as ⟨%v0, ⟨%v1, ⟨h0, h1⟩⟩⟩
      mt_apply (entails_cut (ptsTo64_to_ptsTo32 (base + 8#64) (.own 1) v1))
      mt_splitl [h1]; · mt_exact h1
      mt_intro ⟨hnx, _⟩
      mt_exists v0, (v1.truncate 32)
      unfold nodeValAddr nodeNextAddr
      simp only [Nat.mul_zero]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      mt_splitl [h0]; · mt_exact h0
      mt_exact hnx
    have htail : ptsToBytes (Extra := Extra) (base + 16#64) (.own 1) (bs.drop 16) ⊢
        bigSepFin k (fun i => iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
          ptsTo64 (nodeValAddr base i.succ.val) (.own 1) ov ∗
          ptsTo32 (nodeNextAddr base i.succ.val) (.own 1) onx)) := by
      refine (ih (base + 16#64) (bs.drop 16) (by simp; omega) (by simp; omega)).trans ?_
      refine (bigSepFin_congr (fun i => ?_)).mp
      rw [Fin.val_succ, nodeValAddr_shift, nodeNextAddr_shift]; exact .rfl
    exact BI.sep_mono hhead htail

public theorem ptsToBytes_split_args {Extra : Nat → Iris.GFunctor}
    (base : BitVec 64) (m : Nat) (bs : List (BitVec 8)) (hlen : 24 * m ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
      bigSepFin m (fun i => iprop(∃ v0 v1 v2 : BitVec 64,
        ptsTo64 (base + BitVec.ofNat 64 (24 * i.val)) (.own 1) v0 ∗
        ptsTo64 (base + BitVec.ofNat 64 (24 * i.val) + 8#64) (.own 1) v1 ∗
        ptsTo64 (base + BitVec.ofNat 64 (24 * i.val) + 16#64) (.own 1) v2)) := by
  induction m generalizing base bs with
  | zero => rw [bigSepFin_zero]; mt_start as _; mt_frame
  | succ k ih =>
    rw [bigSepFin_succ]
    rw [ptsToBytes_split_at (Extra := Extra) base (.own 1) bs 24 (by omega) hb]
    have hhead : ptsToBytes (Extra := Extra) base (.own 1) (bs.take 24) ⊢
        iprop(∃ v0 v1 v2 : BitVec 64,
          ptsTo64 (base + BitVec.ofNat 64 (24 * 0)) (.own 1) v0 ∗
          ptsTo64 (base + BitVec.ofNat 64 (24 * 0) + 8#64) (.own 1) v1 ∗
          ptsTo64 (base + BitVec.ofNat 64 (24 * 0) + 16#64) (.own 1) v2) := by
      have ht24 : (bs.take 24).length = 24 := by simp; omega
      rw [ptsToBytes_split_at (Extra := Extra) base (.own 1) (bs.take 24) 16 (by omega) (by omega)]
      refine (BI.sep_mono (ptsToBytes_split_16 base ((bs.take 24).take 16) (by simp [ht24]))
        (ptsToBytes_split_8 (base + 16#64) ((bs.take 24).drop 16) (by simp [ht24]) (by simp [ht24]))).trans ?_
      rw [bv64_add_zero_mul base 24]
      mt_start as ⟨⟨%v0, ⟨%v1, ⟨h0, h1⟩⟩⟩, ⟨%v2, ⟨h2, _⟩⟩⟩
      mt_exists v0, v1, v2
      mt_splitl [h0]; · mt_exact h0
      mt_splitl [h1]; · mt_exact h1
      mt_exact h2
    have htail : ptsToBytes (Extra := Extra) (base + 24#64) (.own 1) (bs.drop 24) ⊢
        bigSepFin k (fun i => iprop(∃ v0 v1 v2 : BitVec 64,
          ptsTo64 (base + BitVec.ofNat 64 (24 * i.succ.val)) (.own 1) v0 ∗
          ptsTo64 (base + BitVec.ofNat 64 (24 * i.succ.val) + 8#64) (.own 1) v1 ∗
          ptsTo64 (base + BitVec.ofNat 64 (24 * i.succ.val) + 16#64) (.own 1) v2)) := by
      refine (ih (base + 24#64) (bs.drop 24) (by simp; omega) (by simp; omega)).trans ?_
      refine (bigSepFin_congr (fun i => ?_)).mp
      rw [Fin.val_succ, bv64_step_stride base 24 i.val]; exact .rfl
    exact BI.sep_mono hhead htail

public theorem ptsToBytes_split_stacks {Extra : Nat → Iris.GFunctor}
    (base : BitVec 64) (m : Nat) (bs : List (BitVec 8)) (hlen : 8192 * m ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
      bigSepFin m (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
        ptsToBytes (base + BitVec.ofNat 64 (8192 * i.val)) (.own 1) sbs)) := by
  induction m generalizing base bs with
  | zero => rw [bigSepFin_zero]; mt_start as _; mt_frame
  | succ k ih =>
    rw [bigSepFin_succ]
    rw [ptsToBytes_split_at (Extra := Extra) base (.own 1) bs 8192 (by omega) hb]
    have hhead : ptsToBytes (Extra := Extra) base (.own 1) (bs.take 8192) ⊢
        iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
          ptsToBytes (base + BitVec.ofNat 64 (8192 * 0)) (.own 1) sbs) := by
      rw [bv64_add_zero_mul base 8192]
      mt_start as h0
      mt_exists (bs.take 8192)
      mt_splitl []; · mt_pure; simp; omega
      mt_exact h0
    have htail : ptsToBytes (Extra := Extra) (base + 8192#64) (.own 1) (bs.drop 8192) ⊢
        bigSepFin k (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
          ptsToBytes (base + BitVec.ofNat 64 (8192 * i.succ.val)) (.own 1) sbs)) := by
      refine (ih (base + 8192#64) (bs.drop 8192) (by simp; omega) (by simp; omega)).trans ?_
      refine (bigSepFin_congr (fun i => ?_)).mp
      rw [Fin.val_succ, bv64_step_stride base 8192 i.val]; exact .rfl
    exact BI.sep_mono hhead htail

public theorem ptsToBytes_split_u64s_m {Extra : Nat → Iris.GFunctor}
    (base : BitVec 64) (m : Nat) (bs : List (BitVec 8)) (hlen : 8 * m ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
      bigSepFin m (fun i => iprop(∃ v : BitVec 64,
        ptsTo64 (base + BitVec.ofNat 64 (8 * i.val)) (.own 1) v)) := by
  induction m generalizing base bs with
  | zero => rw [bigSepFin_zero]; mt_start as _; mt_frame
  | succ k ih =>
    rw [bigSepFin_succ]
    refine (ptsToBytes_split_8 base bs (by omega) hb).trans ?_
    mt_start as ⟨%v0, ⟨h0, hrest⟩⟩
    mt_splitl [h0]
    · mt_exists v0
      rw [Fin.val_zero, bv64_add_zero_mul base 8]
      mt_exact h0
    · mt_apply (show ptsToBytes (Extra := Extra) (base + 8#64) (.own 1) (bs.drop 8) ⊢
          bigSepFin k (fun i => iprop(∃ v : BitVec 64,
            ptsTo64 (base + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) v)) by
        refine (ih (base + 8#64) (bs.drop 8) (by simp; omega) (by simp; omega)).trans ?_
        refine (bigSepFin_congr (fun i => ?_)).mp
        rw [Fin.val_succ, bv64_step_stride base 8 i.val]; exact .rfl)
      mt_exact hrest

public theorem ptsToBytes_to_u64_list {Extra : Nat → Iris.GFunctor}
    (base : BitVec 64) (n : Nat) (bs : List (BitVec 8)) (hlen : 8 * n ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
      iprop(∃ vals : List (BitVec 64), ⌜vals.length = n⌝ ∗
        bigSepFin n (fun i => ptsTo64 (base + BitVec.ofNat 64 (8 * i.val)) (.own 1) (vals.getD i.val 0#64))) := by
  induction n generalizing base bs with
  | zero =>
    mt_start as _
    mt_exists ([] : List (BitVec 64))
    mt_splitl []; · mt_pure; rfl
    rw [bigSepFin_zero]; mt_frame
  | succ k ih =>
    refine (ptsToBytes_split_8 base bs (by omega) hb).trans ?_
    mt_start as ⟨%v0, ⟨h0, hrest⟩⟩
    mt_apply (entails_cut (ih (base + 8#64) (bs.drop 8) (by simp; omega) (by simp; omega)))
    mt_splitl [hrest]; · mt_exact hrest
    mt_intro ⟨%vs, ⟨%hvsLen, htail⟩⟩
    mt_exists (v0 :: vs)
    mt_splitl []; · mt_pure; simp [hvsLen]
    rw [bigSepFin_succ]
    mt_splitl [h0]
    · simp only [Fin.val_zero, List.getD_cons_zero]
      rw [bv64_add_zero_mul base 8]
      mt_exact h0
    · mt_apply (show bigSepFin k (fun i => ptsTo64 (Extra := Extra) ((base + 8#64) + BitVec.ofNat 64 (8 * i.val)) (.own 1) (vs.getD i.val 0#64)) ⊢
          bigSepFin k (fun i => ptsTo64 (base + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) ((v0 :: vs).getD i.succ.val 0#64)) by
        refine (bigSepFin_congr (fun i => ?_)).mp
        rw [Fin.val_succ, bv64_step_stride base 8 i.val]; simp [List.getD])
      mt_exact htail

/-! ## 3. O(1) Local Stepping Macros & Pure-Instruction Evaluators -/

private theorem wpStop_cw_pure {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {word : BitVec 32}
    {rb rb' : MachineRegs} (idx : Nat)
    (hget : ws[idx]? = some word)
    (hpc : pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc :=
  (BI.sep_mono_left (codeWords_lookup idx hget hpc)).trans (wpStop_pure_step halign heval)

local macro "cm_step " hCW:ident "," htr:ident "," hreg:ident "," idx:num "," hev:term : tactic => do
  let hregPat ← `(mtPat| $hreg:ident)
  `(tactic| (
    apply MtEnvsEntails.apply_entails (wpStop_cw_pure (base := cMainPc) (ws := cMainWords) $idx rfl (by decide) (by decide) $hev)
    mt_splitl []; (focus mt_exact $hCW)
    mt_splitl []; (focus mt_exact $htr)
    mt_splitl [$hreg]; (focus mt_exact $hreg)
    mt_intro $hregPat))

private theorem ev_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) :=
  evalPureWord?_of_dec (inst := .nop) (by decide) rfl rfl

private theorem ev_mov_zero (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .ORR rd .xzr .xzr .LSL 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd 0#64) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      readReg_W64, writeReg_W64, readReg64_xzr, BitVec.zero_or]
    simp)

private theorem ev_adr (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (imm target : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.adr false rd imm))
    (htgt : pc + imm = target) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd target) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, Bool.false_eq_true, ↓reduceIte, htgt])

private theorem ev_add64 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .ADD rd rn rm .LSL 0)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + rb.readReg64 rm)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, writeReg_W64]
    simp)

private theorem ev_eor64 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .EOR rd rn rm .LSL 0)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn ^^^ rb.readReg64 rm)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, writeReg_W64]
    simp)

private theorem ev_add_imm16 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9100414a#32 rb = some (pc + 4#64, rb.writeReg64 .x10 (rb.readReg64 .x10 + 16#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x10 .x10 16#12 false) (by decide) rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Bool.false_eq_true, ↓reduceIte, readReg_W64, writeReg_W64]
    rfl)

private theorem ev_bl (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bl off)) (htgt : pc + off = target) :
    evalPureWord? pc word rb = some (target, rb.writeReg64 .x30 (pc + 4#64)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, htgt])

private theorem ev_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.readReg64 .x30, rb) :=
  evalPureWord?_of_dec (inst := .ret .x30) (by decide) rfl rfl

private theorem ev_subs_reg_1 (pc : BitVec 64) (word : BitVec 32) (r : Reg) (rb : MachineRegs) (rem : Nat)
    (hdec : Arm64.decode word = some (.addSubImm .W64 .SUBS r r 1#12 false))
    (hr : rb.readReg64 r = BitVec.ofNat 64 (rem + 1)) (hrem : rem + 1 < 2 ^ 64) :
    ∃ ps : PState, ps.z = decide (rem = 0) ∧
      evalPureWord? pc word rb =
        some (pc + 4#64, (rb.writeReg64 r (BitVec.ofNat 64 rem)).setPState ps) := by
  have hsub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
    rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show (1#64 : BitVec 64) + (-1#64) = 0#64 by decide, BitVec.add_zero]
  have hz : (BitVec.ofNat 64 (rem + 1) == 1#64) = decide (rem = 0) := by
    by_cases h : rem = 0
    · subst h; decide
    · have hne : BitVec.ofNat 64 (rem + 1) ≠ 1#64 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 by decide,
          Nat.mod_eq_of_lt hrem] at this; omega
      simp [h, beq_false_of_ne hne]
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 (rem + 1)) 1#64, ?_, evalPureWord?_of_dec hdec rfl ?_⟩
  · rw [AtomSep.subPState_z, hz]
  · simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Bool.false_eq_true, ↓reduceIte, readReg_W64, hr, writeReg_W64]
    simp [AtomSep.subPState]; rw [hsub]

private theorem ev_bne (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bCond .NE off)) :
    evalPureWord? pc word rb =
      some (if rb.pstate.z then pc + 4#64 else pc + off, rb) :=
  evalPureWord?_of_dec hdec rfl (by
    by_cases hz : rb.pstate.z <;> simp only [AtomSep.evalPureInstr?, ConditionHolds, hz, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false])

private theorem ev_cmn_w0_1 (pc : BitVec 64) (rb : MachineRegs) :
    ∃ ps : PState, ps.z = decide (rb.x0.truncate 32 = tsEmpty) ∧
      evalPureWord? pc 0x3100041f#32 rb = some (pc + 4#64, rb.setPState ps) := by
  have hdec : Arm64.decode 0x3100041f#32 = some (.addSubImm .W32 .ADDS .xzr .x0 1#12 false) := by decide
  refine ⟨AtomSep.addPState (rb.x0.truncate 32) 1#32, ?_, evalPureWord?_of_dec hdec rfl ?_⟩
  · rw [AtomSep.addPState_z, cmn_w_1_z_iff]
  · simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Bool.false_eq_true, ↓reduceIte, readReg_W32, readReg64_x0,
      writeReg_W32, writeReg64_xzr]
    simp [AtomSep.addPState]

private theorem ev_cmp_eq (pc : BitVec 64) (word : BitVec 32) (rn rm : Reg) (v : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0))
    (hrn : rb.readReg64 rn = v) (hrm : rb.readReg64 rm = v) :
    ∃ ps : PState, ps.z = true ∧
      evalPureWord? pc word rb = some (pc + 4#64, rb.setPState ps) := by
  refine ⟨AtomSep.subPState v v, by rw [AtomSep.subPState_z]; simp, evalPureWord?_of_dec hdec rfl ?_⟩
  simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
    AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, hrn, hrm, writeReg_W64, writeReg64_xzr]
  simp [AtomSep.subPState]

-- Hoisted pure evaluation lemmas
private theorem ev_cm_23 (pc : BitVec 64) (rb : MachineRegs) (rem : Nat)
    (hr : rb.readReg64 .x11 = BitVec.ofNat 64 (rem + 1)) (hrem : rem + 1 < 2 ^ 64) :
    ∃ ps : PState, ps.z = decide (rem = 0) ∧
      evalPureWord? pc 0xf100056b#32 rb =
        some (pc + 4#64, (rb.writeReg64 .x11 (BitVec.ofNat 64 rem)).setPState ps) :=
  ev_subs_reg_1 pc 0xf100056b#32 .x11 rb rem (by decide) hr hrem
private theorem ev_cm_25 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b190199#32 rb = some (pc + 4#64, rb.writeReg64 .x25 (rb.readReg64 .x12 + rb.readReg64 .x25)) :=
  ev_add64 pc 0x8b190199#32 .x25 .x12 .x25 rb (by decide)
private theorem ev_cm_26 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xca170197#32 rb = some (pc + 4#64, rb.writeReg64 .x23 (rb.readReg64 .x12 ^^^ rb.readReg64 .x23)) :=
  ev_eor64 pc 0xca170197#32 .x23 .x12 .x23 rb (by decide)
private theorem ev_cm_28 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54ffff21#32 rb = some (if rb.pstate.z then pc + 4#64 else pc + (-28#64), rb) :=
  ev_bne pc 0x54ffff21#32 (-28#64) rb (by decide)
private theorem ev_cm_94 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f3#32 rb = some (pc + 4#64, rb.writeReg64 .x19 0#64) :=
  ev_mov_zero pc 0xaa1f03f3#32 .x19 rb (by decide)
private theorem ev_cm_95 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f4#32 rb = some (pc + 4#64, rb.writeReg64 .x20 0#64) :=
  ev_mov_zero pc 0xaa1f03f4#32 .x20 rb (by decide)
private theorem ev_cm_96 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f5#32 rb = some (pc + 4#64, rb.writeReg64 .x21 0#64) :=
  ev_mov_zero pc 0xaa1f03f5#32 .x21 rb (by decide)
private theorem ev_cm_98 (rb : MachineRegs) :
    evalPureWord? 0x101061c#64 0x10180528#32 rb = some (0x101061c#64 + 4#64, rb.writeReg64 .x8 gPopCntAddr) :=
  ev_adr 0x101061c#64 0x10180528#32 .x8 (gPopCntAddr - 0x101061c#64) gPopCntAddr rb (by decide) (by decide)
private theorem ev_cm_100 (rb : MachineRegs) :
    evalPureWord? 0x1010624#64 0x101805e9#32 rb = some (0x1010624#64 + 4#64, rb.writeReg64 .x9 gPopSumAddr) :=
  ev_adr 0x1010624#64 0x101805e9#32 .x9 (gPopSumAddr - 0x1010624#64) gPopSumAddr rb (by decide) (by decide)
private theorem ev_cm_102 (rb : MachineRegs) :
    evalPureWord? 0x101062c#64 0x101806aa#32 rb = some (0x101062c#64 + 4#64, rb.writeReg64 .x10 gPopXorAddr) :=
  ev_adr 0x101062c#64 0x101806aa#32 .x10 (gPopXorAddr - 0x101062c#64) gPopXorAddr rb (by decide) (by decide)
private theorem ev_cm_104 (pc : BitVec 64) (rb : MachineRegs) (rem : Nat)
    (hr : rb.readReg64 .x26 = BitVec.ofNat 64 (rem + 1)) (hrem : rem + 1 < 2 ^ 64) :
    ∃ ps : PState, ps.z = decide (rem = 0) ∧
      evalPureWord? pc 0xf100075a#32 rb =
        some (pc + 4#64, (rb.writeReg64 .x26 (BitVec.ofNat 64 rem)).setPState ps) :=
  ev_subs_reg_1 pc 0xf100075a#32 .x26 rb rem (by decide) hr hrem
private theorem ev_cm_107 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b150175#32 rb = some (pc + 4#64, rb.writeReg64 .x21 (rb.readReg64 .x11 + rb.readReg64 .x21)) :=
  ev_add64 pc 0x8b150175#32 .x21 .x11 .x21 rb (by decide)
private theorem ev_cm_108 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b140194#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x12 + rb.readReg64 .x20)) :=
  ev_add64 pc 0x8b140194#32 .x20 .x12 .x20 rb (by decide)
private theorem ev_cm_109 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xca1301b3#32 rb = some (pc + 4#64, rb.writeReg64 .x19 (rb.readReg64 .x13 ^^^ rb.readReg64 .x19)) :=
  ev_eor64 pc 0xca1301b3#32 .x19 .x13 .x19 rb (by decide)
private theorem ev_cm_112 (rb : MachineRegs) :
    evalPureWord? 0x1010654#64 0x100802e0#32 rb = some (0x1010654#64 + 4#64, rb.writeReg64 .x0 gHeadAddr) :=
  ev_adr 0x1010654#64 0x100802e0#32 .x0 (gHeadAddr - 0x1010654#64) gHeadAddr rb (by decide) (by decide)
private theorem ev_cm_113 (rb : MachineRegs) :
    evalPureWord? 0x1010658#64 0x97fffef6#32 rb = some (mtAtomicU64LoadPc, rb.writeReg64 .x30 (0x1010658#64 + 4#64)) :=
  ev_bl 0x1010658#64 0x97fffef6#32 (mtAtomicU64LoadPc - 0x1010658#64) mtAtomicU64LoadPc rb (by decide) (by decide)
private theorem ev_cm_115 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x540001c1#32 rb = some (if rb.pstate.z then pc + 4#64 else pc + 56#64, rb) :=
  ev_bne pc 0x540001c1#32 56#64 rb (by decide)
private theorem ev_cm_116 (pc : BitVec 64) (v : BitVec 64) (rb : MachineRegs)
    (hrn : rb.readReg64 .x21 = v) (hrm : rb.readReg64 .x24 = v) :
    ∃ ps : PState, ps.z = true ∧
      evalPureWord? pc 0xeb1802bf#32 rb = some (pc + 4#64, rb.setPState ps) :=
  ev_cmp_eq pc 0xeb1802bf#32 .x21 .x24 v rb (by decide) hrn hrm
private theorem ev_cm_117 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54000181#32 rb = some (if rb.pstate.z then pc + 4#64 else pc + 48#64, rb) :=
  ev_bne pc 0x54000181#32 48#64 rb (by decide)
private theorem ev_cm_118 (pc : BitVec 64) (v : BitVec 64) (rb : MachineRegs)
    (hrn : rb.readReg64 .x20 = v) (hrm : rb.readReg64 .x25 = v) :
    ∃ ps : PState, ps.z = true ∧
      evalPureWord? pc 0xeb19029f#32 rb = some (pc + 4#64, rb.setPState ps) :=
  ev_cmp_eq pc 0xeb19029f#32 .x20 .x25 v rb (by decide) hrn hrm
private theorem ev_cm_119 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54000141#32 rb = some (if rb.pstate.z then pc + 4#64 else pc + 40#64, rb) :=
  ev_bne pc 0x54000141#32 40#64 rb (by decide)
private theorem ev_cm_120 (pc : BitVec 64) (v : BitVec 64) (rb : MachineRegs)
    (hrn : rb.readReg64 .x19 = v) (hrm : rb.readReg64 .x23 = v) :
    ∃ ps : PState, ps.z = true ∧
      evalPureWord? pc 0xeb17027f#32 rb = some (pc + 4#64, rb.setPState ps) :=
  ev_cmp_eq pc 0xeb17027f#32 .x19 .x23 v rb (by decide) hrn hrm
private theorem ev_cm_121 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54000101#32 rb = some (if rb.pstate.z then pc + 4#64 else pc + 32#64, rb) :=
  ev_bne pc 0x54000101#32 32#64 rb (by decide)

/-! ## 4. Shared `c_main` Epilogue (`0x101067c..0x1010694`) -/

public theorem c_main_epilogue_spec
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {rb0 rbE : MachineRegs}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hspE : rbE.sp = rb0.sp - 96#64) :
    iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
          regsOwnAt tid rbE ∗
          ptsTo64 (rb0.sp - 96#64) (.own 1) rb0.x30 ∗
          ptsTo64 (rb0.sp - 96#64 + 16#64) (.own 1) rb0.x28 ∗
          ptsTo64 (rb0.sp - 96#64 + 24#64) (.own 1) rb0.x27 ∗
          ptsTo64 (rb0.sp - 96#64 + 32#64) (.own 1) rb0.x26 ∗
          ptsTo64 (rb0.sp - 96#64 + 40#64) (.own 1) rb0.x25 ∗
          ptsTo64 (rb0.sp - 96#64 + 48#64) (.own 1) rb0.x24 ∗
          ptsTo64 (rb0.sp - 96#64 + 56#64) (.own 1) rb0.x23 ∗
          ptsTo64 (rb0.sp - 96#64 + 64#64) (.own 1) rb0.x22 ∗
          ptsTo64 (rb0.sp - 96#64 + 72#64) (.own 1) rb0.x21 ∗
          ptsTo64 (rb0.sp - 96#64 + 80#64) (.own 1) rb0.x20 ∗
          ptsTo64 (rb0.sp - 96#64 + 88#64) (.own 1) rb0.x19 ∗
          (∀ rb' : MachineRegs, regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid ⊤ rb0.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x101067c#64 := by
  mt_start as ⟨#hCW, ⟨#htr, ⟨hreg, ⟨hs0, ⟨hs2, ⟨hs3, ⟨hs4, ⟨hs5, ⟨hs6, ⟨hs7, ⟨hs8, ⟨hs9, ⟨hs10, ⟨hs11, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hsp96 : (rb0.sp - 96#64).toNat % 16 = 0 := mod16_sub_const hsp0
  -- 0x101067c: ldp x20, x19, [sp, #0x50]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x101067c#64) (word := 0xa9454ff4#32)
    (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 80#64) (ea := rb0.sp - 96#64 + 80#64)
    (dq := .own 1) (v1 := rb0.x20) (v2 := rb0.x19) (rb := rbE)
    (by decide) (by decide) (fun _ => by rw [hspE]; exact hsp96) (by reg_proj [hspE]))
  rw [bv64_add_add (rb0.sp - 96#64) 80#64 8#64 88#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 122 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs10]; · mt_exact hs10
  mt_splitl [hs11]; · mt_exact hs11
  mt_intro hreg hs10 hs11
  let r1 := (rbE.writeReg64 .x20 rb0.x20).writeReg64 .x19 rb0.x19
  -- 0x1010680: ldp x22, x21, [sp, #0x40]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x1010680#64) (word := 0xa94457f6#32)
    (rt1 := .x22) (rt2 := .x21) (rn := .sp) (off := 64#64) (ea := rb0.sp - 96#64 + 64#64)
    (dq := .own 1) (v1 := rb0.x22) (v2 := rb0.x21) (rb := r1)
    (by decide) (by decide) (fun _ => by reg_proj [r1, hspE]; exact hsp96) (by reg_proj [r1, hspE]))
  rw [bv64_add_add (rb0.sp - 96#64) 64#64 8#64 72#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 123 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs8]; · mt_exact hs8
  mt_splitl [hs9]; · mt_exact hs9
  mt_intro hreg hs8 hs9
  let r2 := (r1.writeReg64 .x22 rb0.x22).writeReg64 .x21 rb0.x21
  -- 0x1010684: ldp x24, x23, [sp, #0x30]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x1010684#64) (word := 0xa9435ff8#32)
    (rt1 := .x24) (rt2 := .x23) (rn := .sp) (off := 48#64) (ea := rb0.sp - 96#64 + 48#64)
    (dq := .own 1) (v1 := rb0.x24) (v2 := rb0.x23) (rb := r2)
    (by decide) (by decide) (fun _ => by reg_proj [r2, r1, hspE]; exact hsp96) (by reg_proj [r2, r1, hspE]))
  rw [bv64_add_add (rb0.sp - 96#64) 48#64 8#64 56#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 124 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs6]; · mt_exact hs6
  mt_splitl [hs7]; · mt_exact hs7
  mt_intro hreg hs6 hs7
  let r3 := (r2.writeReg64 .x24 rb0.x24).writeReg64 .x23 rb0.x23
  -- 0x1010688: ldp x26, x25, [sp, #0x20]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x1010688#64) (word := 0xa94267fa#32)
    (rt1 := .x26) (rt2 := .x25) (rn := .sp) (off := 32#64) (ea := rb0.sp - 96#64 + 32#64)
    (dq := .own 1) (v1 := rb0.x26) (v2 := rb0.x25) (rb := r3)
    (by decide) (by decide) (fun _ => by reg_proj [r3, r2, r1, hspE]; exact hsp96) (by reg_proj [r3, r2, r1, hspE]))
  rw [bv64_add_add (rb0.sp - 96#64) 32#64 8#64 40#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 125 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_intro hreg hs4 hs5
  let r4 := (r3.writeReg64 .x26 rb0.x26).writeReg64 .x25 rb0.x25
  -- 0x101068c: ldp x28, x27, [sp, #0x10]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x101068c#64) (word := 0xa9416ffc#32)
    (rt1 := .x28) (rt2 := .x27) (rn := .sp) (off := 16#64) (ea := rb0.sp - 96#64 + 16#64)
    (dq := .own 1) (v1 := rb0.x28) (v2 := rb0.x27) (rb := r4)
    (by decide) (by decide) (fun _ => by reg_proj [r4, r3, r2, r1, hspE]; exact hsp96) (by reg_proj [r4, r3, r2, r1, hspE]))
  rw [bv64_add_add (rb0.sp - 96#64) 16#64 8#64 24#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 126 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_intro hreg hs2 hs3
  let r5 := (r4.writeReg64 .x28 rb0.x28).writeReg64 .x27 rb0.x27
  -- 0x1010690: ldr x30, [sp], #0x60
  apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x1010690#64) (word := 0xf84607fe#32)
    (rt := .x30) (rn := .sp) (off := 96#64) (ea := rb0.sp - 96#64)
    (dq := .own 1) (v := rb0.x30) (rb := r5)
    (by decide) (by decide) (fun _ => by reg_proj [r5, r4, r3, r2, r1, hspE]; exact hsp96)
    (by reg_proj [r5, r4, r3, r2, r1, hspE]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 127 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs0]; · mt_exact hs0
  mt_intro hreg hs0
  let r6 := (r5.writeReg64 .sp (rb0.sp - 96#64 + 96#64)).writeReg64 .x30 rb0.x30
  -- 0x1010694: ret
  cm_step hCW, htr, hreg, 128, (ev_ret 0x1010694#64 r6)
  rw [show r6.readReg64 .x30 = rb0.x30 by reg_proj [r6]]
  mt_specialize hK with %r6 hreg
  mt_exact hK

/-! ## 5. Loop 1: Node Initialization + Sequential Sum/XOR (`0x10104e8..0x1010504`) -/

private theorem c_main_init_loop_gen
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} :
    ∀ (rem : Nat) (baseD baseN : BitVec 64) (vs : List (BitVec 64))
      (accS accX : BitVec 64) (rbL : MachineRegs),
      vs.length = rem + 1 → rem + 1 ≤ 8192 →
      rbL.x8.truncate 32 = -1#32 →
      rbL.x9 = baseD → rbL.x10 = baseN + 8#64 →
      rbL.x11 = BitVec.ofNat 64 (rem + 1) →
      rbL.x25 = accS → rbL.x23 = accX →
      iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
            regsOwnAt tid rbL ∗ exclMonAt tid none ∗
            bigSepFin (rem + 1) (fun i => ptsTo64 (baseD + BitVec.ofNat 64 (8 * i.val)) (.own 1) (vs.getD i.val 0#64)) ∗
            bigSepFin (rem + 1) (fun i => iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
              ptsTo64 (nodeValAddr baseN i.val) (.own 1) ov ∗
              ptsTo32 (nodeNextAddr baseN i.val) (.own 1) onx)) ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.sp = rbL.sp ∧ rb'.x19 = rbL.x19 ∧ rb'.x24 = rbL.x24 ∧
               rb'.x25 = sumU64 vs + accS ∧ rb'.x23 = xorU64 vs ^^^ accX⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              bigSepFin (rem + 1) (fun i => ptsTo64 (nodeValAddr baseN i.val) (.own 1) (vs.getD i.val 0#64)) -∗
              bigSepFin (rem + 1) (fun i => ptsTo32 (nodeNextAddr baseN i.val) (.own 1) (-1#32)) -∗
              wpStop Program.pureMem stop tid ⊤ 0x1010508#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x10104e8#64 := by
  intro rem
  induction rem with
  | zero =>
    intro baseD baseN vs accS accX rbL hvsLen _ hx8L hx9L hx10L hx11L hx25L hx23L
    match vs with
    | [] => simp at hvsLen
    | [v0] =>
      mt_start as ⟨#hCW, ⟨#htr, ⟨hreg, ⟨hex, ⟨hds, ⟨hns, hK⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (show bigSepFin (Extra := Extra) 1
          (fun i => ptsTo64 (baseD + BitVec.ofNat 64 (8 * i.val)) (.own 1) ([v0].getD i.val 0#64)) ⊢
          ptsTo64 baseD (.own 1) v0 by
        rw [bigSepFin_succ, bigSepFin_zero]; simp only [Fin.val_zero, List.getD_cons_zero]
        rw [bv64_add_zero_mul baseD 8]; exact BI.sep_emp.mp))
      mt_splitl [hds]; · mt_exact hds
      mt_intro hd0
      mt_apply (entails_cut (show bigSepFin (Extra := Extra) 1
          (fun i => iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
            ptsTo64 (nodeValAddr baseN i.val) (.own 1) ov ∗
            ptsTo32 (nodeNextAddr baseN i.val) (.own 1) onx)) ⊢
          iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
            ptsTo64 (nodeValAddr baseN 0) (.own 1) ov ∗
            ptsTo32 (nodeNextAddr baseN 0) (.own 1) onx) by
        rw [bigSepFin_succ, bigSepFin_zero]; exact BI.sep_emp.mp))
      mt_splitl [hns]; · mt_exact hns
      mt_intro ⟨%ov0, ⟨%onx0, ⟨hv0, hnx0⟩⟩⟩
      -- 0x10104e8: ldr x12, [x9], #8
      apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x10104e8#64) (word := 0xf840852c#32)
        (rt := .x12) (rn := .x9) (off := 8#64) (ea := baseD)
        (dq := .own 1) (v := v0) (rb := rbL)
        (by decide) (by decide) (fun h => by cases h) (by reg_proj [hx9L]))
      mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 21 rfl (by decide)); mt_exact hCW
      mt_splitl []; · mt_exact htr
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hd0]; · mt_exact hd0
      mt_intro hreg _
      let r1 := (rbL.writeReg64 .x9 (baseD + 8#64)).writeReg64 .x12 v0
      -- 0x10104ec: str w8, [x10]
      apply MtEnvsEntails.apply_entails (wpStop_str32_offset (Extra := Extra) (pc := 0x10104ec#64) (word := 0xb9000148#32)
        (rt := .x8) (rn := .x10) (off := 0#64) (ea := nodeNextAddr baseN 0)
        (old := onx0) (rb := r1) (r := none)
        (by decide) (by decide) (by decide) (by reg_proj [r1, hx10L]; unfold nodeNextAddr; rw [BitVec.add_zero]))
      mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 22 rfl (by decide)); mt_exact hCW
      mt_splitl []; · mt_exact htr
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hex]; · mt_exact hex
      mt_splitl [hnx0]; · mt_exact hnx0
      mt_intro hreg hex hnx0
      -- 0x10104f0: subs x11, x11, #1
      obtain ⟨ps1, hps1, hevalSub⟩ := ev_cm_23 0x10104f0#64 r1 0
        (by reg_proj [r1, hx11L]) (by omega)
      cm_step hCW, htr, hreg, 23, hevalSub
      let r2 := (r1.writeReg64 .x11 0#64).setPState ps1
      -- 0x10104f4: stur x12, [x10, #-8]
      apply MtEnvsEntails.apply_entails (wpStop_str64_unscaled (Extra := Extra) (pc := 0x10104f4#64) (word := 0xf81f814c#32)
        (rt := .x12) (rn := .x10) (off := -8#64) (ea := nodeValAddr baseN 0)
        (old := ov0) (rb := r2) (r := none)
        (by decide) (by decide) (fun h => by cases h)
        (by reg_proj [r2, r1, hx10L]; unfold nodeValAddr; rw [bv64_add_zero_mul, BitVec.add_assoc, show (8#64 : BitVec 64) + (-8#64) = 0#64 by decide, BitVec.add_zero]))
      mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 24 rfl (by decide)); mt_exact hCW
      mt_splitl []; · mt_exact htr
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hex]; · mt_exact hex
      mt_splitl [hv0]; · mt_exact hv0
      mt_intro hreg hex hv0
      -- 0x10104f8..0x1010500: add x25, x12, x25; eor x23, x12, x23; add x10, x10, #0x10
      cm_step hCW, htr, hreg, 25, (ev_cm_25 0x10104f8#64 r2)
      let r3 := r2.writeReg64 .x25 (r2.readReg64 .x12 + r2.readReg64 .x25)
      cm_step hCW, htr, hreg, 26, (ev_cm_26 0x10104fc#64 r3)
      let r4 := r3.writeReg64 .x23 (r3.readReg64 .x12 ^^^ r3.readReg64 .x23)
      cm_step hCW, htr, hreg, 27, (ev_add_imm16 0x1010500#64 r4)
      let r5 := r4.writeReg64 .x10 (r4.readReg64 .x10 + 16#64)
      -- 0x1010504: b.ne 0x10104e8 (NOT taken since ps1.z = true)
      have hbne_f : evalPureWord? 0x1010504#64 0x54ffff21#32 r5 = some (0x1010508#64, r5) := by
        rw [ev_cm_28 0x1010504#64 r5]
        have hz : r5.pstate.z = true := by rw [show r5.pstate = ps1 by reg_proj [r5, r4, r3, r2], hps1]; rfl
        rw [hz]; rfl
      cm_step hCW, htr, hreg, 28, hbne_f
      have hmeta : r5.sp = rbL.sp ∧ r5.x19 = rbL.x19 ∧ r5.x24 = rbL.x24 ∧
          r5.x25 = sumU64 [v0] + accS ∧ r5.x23 = xorU64 [v0] ^^^ accX := by
        refine ⟨by reg_proj [r5, r4, r3, r2, r1], by reg_proj [r5, r4, r3, r2, r1], by reg_proj [r5, r4, r3, r2, r1], ?_, ?_⟩
        · reg_proj [r5, r4, r3, r2, r1, hx25L]; simp only [sumU64, List.foldl_cons, List.foldl_nil, BitVec.zero_add]
        · reg_proj [r5, r4, r3, r2, r1, hx23L]; simp only [xorU64, List.foldl_cons, List.foldl_nil, BitVec.zero_xor]
      mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hmeta))
      mt_splitl []; · exact MtEnvsEntails.emp_intro
      mt_intro hMetaP
      have hVpack : ptsTo64 (Extra := Extra) (nodeValAddr baseN 0) (.own 1) (r2.readReg64 .x12) ⊢
          bigSepFin 1 (fun i => ptsTo64 (nodeValAddr baseN i.val) (.own 1) ([v0].getD i.val 0#64)) := by
        rw [bigSepFin_succ, bigSepFin_zero]; simp only [Fin.val_zero, List.getD_cons_zero]
        rw [show r2.readReg64 .x12 = v0 by reg_proj [r2, r1]]; exact BI.sep_emp.mpr
      have hNpack : ptsTo32 (Extra := Extra) (nodeNextAddr baseN 0) (.own 1) ((r1.readReg64 .x8).truncate 32) ⊢
          bigSepFin 1 (fun i => ptsTo32 (nodeNextAddr baseN i.val) (.own 1) (-1#32)) := by
        rw [bigSepFin_succ, bigSepFin_zero]; simp only [Fin.val_zero]
        rw [show (r1.readReg64 .x8).truncate 32 = -1#32 by reg_proj [r1, hx8L]]; exact BI.sep_emp.mpr
      mt_apply (entails_cut hVpack); mt_splitl [hv0]; · mt_exact hv0
      mt_intro hVs
      mt_apply (entails_cut hNpack); mt_splitl [hnx0]; · mt_exact hnx0
      mt_intro hNs
      mt_specialize hK with %r5 hMetaP hreg hex hVs hNs
      mt_exact hK
    | _ :: _ :: _ => simp at hvsLen
  | succ rem' ih =>
    intro baseD baseN vs accS accX rbL hvsLen hle hx8L hx9L hx10L hx11L hx25L hx23L
    match vs with
    | [] => simp at hvsLen
    | v0 :: vs' =>
      have hvs'Len : vs'.length = rem' + 1 := by simp at hvsLen; omega
      mt_start as ⟨#hCW, ⟨#htr, ⟨hreg, ⟨hex, ⟨hds, ⟨hns, hK⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (show bigSepFin (Extra := Extra) (rem' + 2)
          (fun i => ptsTo64 (baseD + BitVec.ofNat 64 (8 * i.val)) (.own 1) ((v0 :: vs').getD i.val 0#64)) ⊢
          iprop(ptsTo64 baseD (.own 1) v0 ∗
            bigSepFin (rem' + 1) (fun i => ptsTo64 (baseD + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) ((v0 :: vs').getD i.succ.val 0#64))) by
        rw [bigSepFin_succ]; simp only [Fin.val_zero, List.getD_cons_zero]
        rw [bv64_add_zero_mul baseD 8]))
      mt_splitl [hds]; · mt_exact hds
      mt_intro ⟨hd0, hds'⟩
      mt_apply (entails_cut (show bigSepFin (Extra := Extra) (rem' + 2)
          (fun i => iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
            ptsTo64 (nodeValAddr baseN i.val) (.own 1) ov ∗
            ptsTo32 (nodeNextAddr baseN i.val) (.own 1) onx)) ⊢
          iprop((∃ (ov : BitVec 64) (onx : BitVec 32),
            ptsTo64 (nodeValAddr baseN 0) (.own 1) ov ∗
            ptsTo32 (nodeNextAddr baseN 0) (.own 1) onx) ∗
            bigSepFin (rem' + 1) (fun i => iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
              ptsTo64 (nodeValAddr baseN i.succ.val) (.own 1) ov ∗
              ptsTo32 (nodeNextAddr baseN i.succ.val) (.own 1) onx))) by
        rw [bigSepFin_succ]; exact .rfl))
      mt_splitl [hns]; · mt_exact hns
      mt_intro ⟨⟨%ov0, ⟨%onx0, ⟨hv0, hnx0⟩⟩⟩, hns'⟩
      -- 0x10104e8: ldr x12, [x9], #8
      apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x10104e8#64) (word := 0xf840852c#32)
        (rt := .x12) (rn := .x9) (off := 8#64) (ea := baseD)
        (dq := .own 1) (v := v0) (rb := rbL)
        (by decide) (by decide) (fun h => by cases h) (by reg_proj [hx9L]))
      mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 21 rfl (by decide)); mt_exact hCW
      mt_splitl []; · mt_exact htr
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hd0]; · mt_exact hd0
      mt_intro hreg _
      let r1 := (rbL.writeReg64 .x9 (baseD + 8#64)).writeReg64 .x12 v0
      -- 0x10104ec: str w8, [x10]
      apply MtEnvsEntails.apply_entails (wpStop_str32_offset (Extra := Extra) (pc := 0x10104ec#64) (word := 0xb9000148#32)
        (rt := .x8) (rn := .x10) (off := 0#64) (ea := nodeNextAddr baseN 0)
        (old := onx0) (rb := r1) (r := none)
        (by decide) (by decide) (by decide) (by reg_proj [r1, hx10L]; unfold nodeNextAddr; rw [BitVec.add_zero]))
      mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 22 rfl (by decide)); mt_exact hCW
      mt_splitl []; · mt_exact htr
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hex]; · mt_exact hex
      mt_splitl [hnx0]; · mt_exact hnx0
      mt_intro hreg hex hnx0
      -- 0x10104f0: subs x11, x11, #1
      obtain ⟨ps1, hps1, hevalSub⟩ := ev_cm_23 0x10104f0#64 r1 (rem' + 1)
        (by reg_proj [r1, hx11L]) (by omega)
      cm_step hCW, htr, hreg, 23, hevalSub
      let r2 := (r1.writeReg64 .x11 (BitVec.ofNat 64 (rem' + 1))).setPState ps1
      -- 0x10104f4: stur x12, [x10, #-8]
      apply MtEnvsEntails.apply_entails (wpStop_str64_unscaled (Extra := Extra) (pc := 0x10104f4#64) (word := 0xf81f814c#32)
        (rt := .x12) (rn := .x10) (off := -8#64) (ea := nodeValAddr baseN 0)
        (old := ov0) (rb := r2) (r := none)
        (by decide) (by decide) (fun h => by cases h)
        (by reg_proj [r2, r1, hx10L]; unfold nodeValAddr; rw [bv64_add_zero_mul, BitVec.add_assoc, show (8#64 : BitVec 64) + (-8#64) = 0#64 by decide, BitVec.add_zero]))
      mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 24 rfl (by decide)); mt_exact hCW
      mt_splitl []; · mt_exact htr
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hex]; · mt_exact hex
      mt_splitl [hv0]; · mt_exact hv0
      mt_intro hreg hex hv0
      -- 0x10104f8..0x1010500: add x25, x12, x25; eor x23, x12, x23; add x10, x10, #0x10
      cm_step hCW, htr, hreg, 25, (ev_cm_25 0x10104f8#64 r2)
      let r3 := r2.writeReg64 .x25 (r2.readReg64 .x12 + r2.readReg64 .x25)
      cm_step hCW, htr, hreg, 26, (ev_cm_26 0x10104fc#64 r3)
      let r4 := r3.writeReg64 .x23 (r3.readReg64 .x12 ^^^ r3.readReg64 .x23)
      cm_step hCW, htr, hreg, 27, (ev_add_imm16 0x1010500#64 r4)
      let r5 := r4.writeReg64 .x10 (r4.readReg64 .x10 + 16#64)
      -- 0x1010504: b.ne 0x10104e8 (TAKEN since rem' + 1 ≠ 0)
      have hbne_t : evalPureWord? 0x1010504#64 0x54ffff21#32 r5 = some (0x10104e8#64, r5) := by
        rw [ev_cm_28 0x1010504#64 r5]
        have hz : r5.pstate.z = false := by rw [show r5.pstate = ps1 by reg_proj [r5, r4, r3, r2], hps1]; rfl
        rw [hz]; rfl
      cm_step hCW, htr, hreg, 28, hbne_t
      have hds_shift : bigSepFin (rem' + 1) (fun i => ptsTo64 (Extra := Extra) (baseD + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) ((v0 :: vs').getD i.succ.val 0#64)) ⊢
          bigSepFin (rem' + 1) (fun i => ptsTo64 ((baseD + 8#64) + BitVec.ofNat 64 (8 * i.val)) (.own 1) (vs'.getD i.val 0#64)) := by
        refine (bigSepFin_congr (fun i => ?_)).mp
        rw [Fin.val_succ, ← bv64_step_stride baseD 8 i.val]; simp [List.getD]
      have hns_shift : bigSepFin (rem' + 1) (fun i => iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
            ptsTo64 (Extra := Extra) (nodeValAddr baseN i.succ.val) (.own 1) ov ∗
            ptsTo32 (nodeNextAddr baseN i.succ.val) (.own 1) onx)) ⊢
          bigSepFin (rem' + 1) (fun i => iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
            ptsTo64 (nodeValAddr (baseN + 16#64) i.val) (.own 1) ov ∗
            ptsTo32 (nodeNextAddr (baseN + 16#64) i.val) (.own 1) onx)) := by
        refine (bigSepFin_congr (fun i => ?_)).mp
        rw [Fin.val_succ, ← nodeValAddr_shift, ← nodeNextAddr_shift]; exact .rfl
      have hx10_next : r5.x10 = (baseN + 16#64) + 8#64 := by
        reg_proj [r5, r4, r3, r2, r1, hx10L]
        rw [BitVec.add_assoc, BitVec.add_comm 8#64 16#64, ← BitVec.add_assoc]
      apply MtEnvsEntails.apply_entails (ih (baseD + 8#64) (baseN + 16#64) vs' (v0 + accS) (v0 ^^^ accX) r5
        hvs'Len (by omega)
        (by reg_proj [r5, r4, r3, r2, r1, hx8L])
        (by reg_proj [r5, r4, r3, r2, r1])
        hx10_next
        (by reg_proj [r5, r4, r3, r2])
        (by reg_proj [r5, r4, r3, r2, r1, hx25L])
        (by reg_proj [r5, r4, r3, r2, r1, hx23L]))
      mt_splitl []; · mt_exact hCW
      mt_splitl []; · mt_exact htr
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hex]; · mt_exact hex
      mt_splitl [hds']; · apply MtEnvsEntails.apply_entails hds_shift; mt_exact hds'
      mt_splitl [hns']; · apply MtEnvsEntails.apply_entails hns_shift; mt_exact hns'
      mt_intro %rbF %hmetaF hreg hex hVs' hNs'
      obtain ⟨hspF, hx19F, hx24F, hx25F, hx23F⟩ := hmetaF
      have hmeta_all : rbF.sp = rbL.sp ∧ rbF.x19 = rbL.x19 ∧ rbF.x24 = rbL.x24 ∧
          rbF.x25 = sumU64 (v0 :: vs') + accS ∧ rbF.x23 = xorU64 (v0 :: vs') ^^^ accX := by
        refine ⟨by rw [hspF]; reg_proj [r5, r4, r3, r2, r1],
                by rw [hx19F]; reg_proj [r5, r4, r3, r2, r1],
                by rw [hx24F]; reg_proj [r5, r4, r3, r2, r1], ?_, ?_⟩
        · rw [hx25F, sumU64_cons, ← BitVec.add_assoc, BitVec.add_comm (sumU64 vs') v0]
        · rw [hx23F, xorU64_cons, ← BitVec.xor_assoc, BitVec.xor_comm (xorU64 vs') v0]
      mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hmeta_all))
      mt_splitl []; · exact MtEnvsEntails.emp_intro
      mt_intro hMetaP
      have hVun : iprop(ptsTo64 (Extra := Extra) (nodeValAddr baseN 0) (.own 1) (r2.readReg64 .x12) ∗
          bigSepFin (rem' + 1) (fun i => ptsTo64 (nodeValAddr (baseN + 16#64) i.val) (.own 1) (vs'.getD i.val 0#64))) ⊢
          bigSepFin (rem' + 2) (fun i => ptsTo64 (nodeValAddr baseN i.val) (.own 1) ((v0 :: vs').getD i.val 0#64)) := by
        conv => rhs; rw [bigSepFin_succ]
        refine BI.sep_mono ?_ ?_
        · simp only [Fin.val_zero, List.getD_cons_zero]
          rw [show r2.readReg64 .x12 = v0 by reg_proj [r2, r1]]
        · refine (bigSepFin_congr (fun i => ?_)).mp
          rw [Fin.val_succ, nodeValAddr_shift]; simp [List.getD]
      have hNun : iprop(ptsTo32 (Extra := Extra) (nodeNextAddr baseN 0) (.own 1) ((r1.readReg64 .x8).truncate 32) ∗
          bigSepFin (rem' + 1) (fun i => ptsTo32 (nodeNextAddr (baseN + 16#64) i.val) (.own 1) (-1#32))) ⊢
          bigSepFin (rem' + 2) (fun i => ptsTo32 (nodeNextAddr baseN i.val) (.own 1) (-1#32)) := by
        conv => rhs; rw [bigSepFin_succ]
        refine BI.sep_mono ?_ ?_
        · simp only [Fin.val_zero]
          rw [show (r1.readReg64 .x8).truncate 32 = -1#32 by reg_proj [r1, hx8L]]
        · refine (bigSepFin_congr (fun i => ?_)).mp
          rw [Fin.val_succ, nodeNextAddr_shift]; exact .rfl
      mt_apply (entails_cut hVun); mt_splitl [hv0, hVs']; · mt_splitl [hv0]; · mt_exact hv0
                                                            mt_exact hVs'
      mt_intro hVsAll
      mt_apply (entails_cut hNun); mt_splitl [hnx0, hNs']; · mt_splitl [hnx0]; · mt_exact hnx0
                                                             mt_exact hNs'
      mt_intro hNsAll
      mt_specialize hK with %rbF hMetaP hreg hex hVsAll hNsAll
      mt_exact hK

public theorem c_main_init_loop_spec
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    (n : Nat) (vals : List (BitVec 64)) (hvalsLen : vals.length = n)
    (hn_pos : 0 < n) (hn_le : n ≤ 8192)
    (rb : MachineRegs)
    (hx8 : rb.x8.truncate 32 = -1#32)
    (hx9 : rb.x9 = gDataAddr)
    (hx10 : rb.x10 = gNodesAddr + 8#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 n)
    (hx25 : rb.x25 = 0#64)
    (hx23 : rb.x23 = 0#64) :
    iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          bigSepFin n (fun i => ptsTo64 (gDataAddr + BitVec.ofNat 64 (8 * i.val)) (.own 1) (vals.getD i.val 0#64)) ∗
          bigSepFin n (fun i => iprop(∃ (ov : BitVec 64) (onx : BitVec 32),
            ptsTo64 (nodeValAddr gNodesAddr i.val) (.own 1) ov ∗
            ptsTo32 (nodeNextAddr gNodesAddr i.val) (.own 1) onx)) ∗
          (∀ rb' : MachineRegs,
            ⌜rb'.sp = rb.sp ∧ rb'.x19 = rb.x19 ∧ rb'.x24 = rb.x24 ∧
             rb'.x25 = sumU64 vals ∧ rb'.x23 = xorU64 vals⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            bigSepFin n (fun i => ptsTo64 (nodeValAddr gNodesAddr i.val) (.own 1) (vals.getD i.val 0#64)) -∗
            bigSepFin n (fun i => ptsTo32 (nodeNextAddr gNodesAddr i.val) (.own 1) (-1#32)) -∗
            wpStop Program.pureMem stop tid ⊤ 0x1010508#64)) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x10104e8#64 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  mt_start as ⟨#hCW, ⟨#htr, ⟨hreg, ⟨hex, ⟨hds, ⟨hns, hK⟩⟩⟩⟩⟩⟩
  apply MtEnvsEntails.apply_entails (c_main_init_loop_gen m gDataAddr gNodesAddr vals 0#64 0#64 rb
    hvalsLen hn_le hx8 hx9 hx10 hx11 hx25 hx23)
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hds]; · mt_exact hds
  mt_splitl [hns]; · mt_exact hns
  mt_intro %rb' %hmeta' hreg hex hVs hNs
  have hmeta0 : rb'.sp = rb.sp ∧ rb'.x19 = rb.x19 ∧ rb'.x24 = rb.x24 ∧
      rb'.x25 = sumU64 vals ∧ rb'.x23 = xorU64 vals := by
    obtain ⟨a, b, c, d, e⟩ := hmeta'
    exact ⟨a, b, c, by simpa using d, by simpa using e⟩
  mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hmeta0))
  mt_splitl []; · exact MtEnvsEntails.emp_intro
  mt_intro hMP
  mt_specialize hK with %rb' hMP hreg hex hVs hNs
  mt_exact hK

/-! ## 6. Post-Pop-Wait Aggregate Loop + Final Verification + Epilogue (`0x101060c..0x1010694`) -/

private theorem popWorkerPosts_unpack
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (g : CasGhost) (vals : List (BitVec 64)) (hW : 0 < g.workers) :
    bigSepFin (Extra := Extra) g.workers (PopWorkerPost g vals) ⊢
      iprop(∃ (popped : Fin g.workers → List Nat) (nexts : List (BitVec 32)),
        ⌜∀ w, ∀ k ∈ popped w, k < g.n⌝ ∗
        bigSepFin g.workers (fun w =>
          iprop(ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (BitVec.ofNat 64 (popped w).length) ∗
                ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (sumU64 ((popped w).map (fun k => vals.getD k 0#64))) ∗
                ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (xorU64 ((popped w).map (fun k => vals.getD k 0#64))))) ∗
        bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) (popped w).length) ∗
        sepBigMt ((flattenFin g.workers popped).map (setElem g.γPopped)) ∗
        shot g.γFrozen nexts ∗ shot g.γEmpty ()) := by
  have haux : ∀ (m : Nat) (γW : Fin m → Iris.GName) (baseC baseS baseX : BitVec 64),
      0 < m →
      bigSepFin (Extra := Extra) m (fun w =>
        iprop(∃ (p : List Nat) (nx : List (BitVec 32)),
          ⌜∀ k ∈ p, k < g.n⌝ ∗
          ptsTo64 (baseC + BitVec.ofNat 64 (8 * w.val)) (.own 1) (BitVec.ofNat 64 p.length) ∗
          ptsTo64 (baseS + BitVec.ofNat 64 (8 * w.val)) (.own 1) (sumU64 (p.map (fun k => vals.getD k 0#64))) ∗
          ptsTo64 (baseX + BitVec.ofNat 64 (8 * w.val)) (.own 1) (xorU64 (p.map (fun k => vals.getD k 0#64))) ∗
          ghostHalf (γW w) p.length ∗
          sepBigMt (p.map (setElem g.γPopped)) ∗
          shot g.γFrozen nx ∗ shot g.γEmpty ())) ⊢
      iprop(∃ (popped : Fin m → List Nat) (nexts : List (BitVec 32)),
        ⌜∀ w, ∀ k ∈ popped w, k < g.n⌝ ∗
        bigSepFin m (fun w =>
          iprop(ptsTo64 (baseC + BitVec.ofNat 64 (8 * w.val)) (.own 1) (BitVec.ofNat 64 (popped w).length) ∗
                ptsTo64 (baseS + BitVec.ofNat 64 (8 * w.val)) (.own 1) (sumU64 ((popped w).map (fun k => vals.getD k 0#64))) ∗
                ptsTo64 (baseX + BitVec.ofNat 64 (8 * w.val)) (.own 1) (xorU64 ((popped w).map (fun k => vals.getD k 0#64))))) ∗
        bigSepFin m (fun w => ghostHalf (γW w) (popped w).length) ∗
        sepBigMt ((flattenFin m popped).map (setElem g.γPopped)) ∗
        shot g.γFrozen nexts ∗ shot g.γEmpty ()) := by
    intro m
    induction m with
    | zero => intro _ _ _ _ hm; omega
    | succ k ih =>
      intro γW baseC baseS baseX _
      cases k with
      | zero =>
        rw [bigSepFin_succ, bigSepFin_zero]
        mt_start as ⟨⟨%p0, ⟨%nx0, ⟨%hp0, ⟨hc0, ⟨hs0, ⟨hx0, ⟨hw0, ⟨hsep0, ⟨#hshF, #hshE⟩⟩⟩⟩⟩⟩⟩⟩⟩, _⟩
        mt_exists (fun (_ : Fin 1) => p0), nx0
        mt_splitl []; · mt_pure; intro w k hk; exact hp0 k hk
        mt_splitl [hc0, hs0, hx0]
        · mt_apply (show iprop(ptsTo64 (Extra := Extra) (baseC + BitVec.ofNat 64 (8 * (0 : Fin 1).val)) (.own 1) (BitVec.ofNat 64 p0.length) ∗
              ptsTo64 (baseS + BitVec.ofNat 64 (8 * (0 : Fin 1).val)) (.own 1) (sumU64 (p0.map (fun k => vals.getD k 0#64))) ∗
              ptsTo64 (baseX + BitVec.ofNat 64 (8 * (0 : Fin 1).val)) (.own 1) (xorU64 (p0.map (fun k => vals.getD k 0#64)))) ⊢
              bigSepFin 1 (fun w =>
                iprop(ptsTo64 (baseC + BitVec.ofNat 64 (8 * w.val)) (.own 1) (BitVec.ofNat 64 p0.length) ∗
                      ptsTo64 (baseS + BitVec.ofNat 64 (8 * w.val)) (.own 1) (sumU64 (p0.map (fun k => vals.getD k 0#64))) ∗
                      ptsTo64 (baseX + BitVec.ofNat 64 (8 * w.val)) (.own 1) (xorU64 (p0.map (fun k => vals.getD k 0#64))))) by
            rw [bigSepFin_succ, bigSepFin_zero]; exact BI.sep_emp.mpr)
          mt_splitl [hc0]; · mt_exact hc0
          mt_splitl [hs0]; · mt_exact hs0
          mt_exact hx0
        mt_splitl [hw0]
        · mt_apply (show ghostHalf (Extra := Extra) (γW 0) p0.length ⊢
              bigSepFin 1 (fun w => ghostHalf (γW w) p0.length) by
            rw [bigSepFin_succ, bigSepFin_zero]; exact BI.sep_emp.mpr)
          mt_exact hw0
        simp only [flattenFin, List.append_nil]
        mt_splitl [hsep0]; · mt_exact hsep0
        mt_splitl []; · mt_exact hshF
        mt_exact hshE
      | succ k' =>
        rw [bigSepFin_succ]
        mt_start as ⟨⟨%p0, ⟨%nx0, ⟨%hp0, ⟨hc0, ⟨hs0, ⟨hx0, ⟨hw0, ⟨hsep0, ⟨#hshF, #hshE⟩⟩⟩⟩⟩⟩⟩⟩⟩, hrest⟩
        have hshift : bigSepFin (k' + 1) (fun i =>
            iprop(∃ (p : List Nat) (nx : List (BitVec 32)),
              ⌜∀ k ∈ p, k < g.n⌝ ∗
              ptsTo64 (Extra := Extra) (baseC + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) (BitVec.ofNat 64 p.length) ∗
              ptsTo64 (baseS + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) (sumU64 (p.map (fun k => vals.getD k 0#64))) ∗
              ptsTo64 (baseX + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) (xorU64 (p.map (fun k => vals.getD k 0#64))) ∗
              ghostHalf (γW i.succ) p.length ∗
              sepBigMt (p.map (setElem g.γPopped)) ∗
              shot g.γFrozen nx ∗ shot g.γEmpty ())) ⊢
            bigSepFin (k' + 1) (fun i =>
            iprop(∃ (p : List Nat) (nx : List (BitVec 32)),
              ⌜∀ k ∈ p, k < g.n⌝ ∗
              ptsTo64 ((baseC + 8#64) + BitVec.ofNat 64 (8 * i.val)) (.own 1) (BitVec.ofNat 64 p.length) ∗
              ptsTo64 ((baseS + 8#64) + BitVec.ofNat 64 (8 * i.val)) (.own 1) (sumU64 (p.map (fun k => vals.getD k 0#64))) ∗
              ptsTo64 ((baseX + 8#64) + BitVec.ofNat 64 (8 * i.val)) (.own 1) (xorU64 (p.map (fun k => vals.getD k 0#64))) ∗
              ghostHalf (γW i.succ) p.length ∗
              sepBigMt (p.map (setElem g.γPopped)) ∗
              shot g.γFrozen nx ∗ shot g.γEmpty ())) := by
          refine (bigSepFin_congr (fun i => ?_)).mp
          rw [Fin.val_succ, ← bv64_step_stride baseC 8 i.val, ← bv64_step_stride baseS 8 i.val,
              ← bv64_step_stride baseX 8 i.val]; exact .rfl
        mt_apply (entails_cut (hshift.trans (ih (fun i => γW i.succ) (baseC + 8#64) (baseS + 8#64) (baseX + 8#64) (by omega))))
        mt_splitl [hrest]; · mt_exact hrest
        mt_intro ⟨%popTail, ⟨%nxTail, ⟨%hpTail, ⟨hptsTail, ⟨hwTail, ⟨hsepTail, ⟨#hshFT, #hshET⟩⟩⟩⟩⟩⟩⟩
        let popAll : Fin (k' + 2) → List Nat := Fin.cases p0 popTail
        have hpts_back : bigSepFin (k' + 1) (fun i =>
            iprop(ptsTo64 (Extra := Extra) ((baseC + 8#64) + BitVec.ofNat 64 (8 * i.val)) (.own 1) (BitVec.ofNat 64 (popTail i).length) ∗
                  ptsTo64 ((baseS + 8#64) + BitVec.ofNat 64 (8 * i.val)) (.own 1) (sumU64 ((popTail i).map (fun k => vals.getD k 0#64))) ∗
                  ptsTo64 ((baseX + 8#64) + BitVec.ofNat 64 (8 * i.val)) (.own 1) (xorU64 ((popTail i).map (fun k => vals.getD k 0#64))))) ⊢
            bigSepFin (k' + 1) (fun i =>
            iprop(ptsTo64 (baseC + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) (BitVec.ofNat 64 (popAll i.succ).length) ∗
                  ptsTo64 (baseS + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) (sumU64 ((popAll i.succ).map (fun k => vals.getD k 0#64))) ∗
                  ptsTo64 (baseX + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) (xorU64 ((popAll i.succ).map (fun k => vals.getD k 0#64))))) := by
          refine (bigSepFin_congr (fun i => ?_)).mp
          rw [Fin.val_succ, bv64_step_stride baseC 8 i.val, bv64_step_stride baseS 8 i.val,
              bv64_step_stride baseX 8 i.val]; exact .rfl
        mt_apply (entails_cut hpts_back); mt_splitl [hptsTail]; · mt_exact hptsTail
        mt_intro hptsTail'
        mt_exists popAll, nx0
        mt_splitl []
        · mt_pure
          intro w k hk
          cases w using Fin.cases with
          | zero => exact hp0 k hk
          | succ w' => exact hpTail w' k hk
        mt_splitl [hc0, hs0, hx0, hptsTail']
        · mt_apply (show iprop((ptsTo64 (Extra := Extra) (baseC + BitVec.ofNat 64 (8 * (0 : Fin (k' + 2)).val)) (.own 1) (BitVec.ofNat 64 p0.length) ∗
              ptsTo64 (baseS + BitVec.ofNat 64 (8 * (0 : Fin (k' + 2)).val)) (.own 1) (sumU64 (p0.map (fun k => vals.getD k 0#64))) ∗
              ptsTo64 (baseX + BitVec.ofNat 64 (8 * (0 : Fin (k' + 2)).val)) (.own 1) (xorU64 (p0.map (fun k => vals.getD k 0#64)))) ∗
              bigSepFin (k' + 1) (fun i =>
                iprop(ptsTo64 (baseC + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) (BitVec.ofNat 64 (popAll i.succ).length) ∗
                      ptsTo64 (baseS + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) (sumU64 ((popAll i.succ).map (fun k => vals.getD k 0#64))) ∗
                      ptsTo64 (baseX + BitVec.ofNat 64 (8 * i.succ.val)) (.own 1) (xorU64 ((popAll i.succ).map (fun k => vals.getD k 0#64)))))) ⊢
              bigSepFin (k' + 2) (fun w =>
                iprop(ptsTo64 (baseC + BitVec.ofNat 64 (8 * w.val)) (.own 1) (BitVec.ofNat 64 (popAll w).length) ∗
                      ptsTo64 (baseS + BitVec.ofNat 64 (8 * w.val)) (.own 1) (sumU64 ((popAll w).map (fun k => vals.getD k 0#64))) ∗
                      ptsTo64 (baseX + BitVec.ofNat 64 (8 * w.val)) (.own 1) (xorU64 ((popAll w).map (fun k => vals.getD k 0#64))))) by
            conv => rhs; rw [bigSepFin_succ]
            exact .rfl)
          mt_splitl [hc0, hs0, hx0]
          · mt_splitl [hc0]; · mt_exact hc0
            mt_splitl [hs0]; · mt_exact hs0
            mt_exact hx0
          mt_exact hptsTail'
        mt_splitl [hw0, hwTail]
        · mt_apply (show iprop(ghostHalf (Extra := Extra) (γW 0) p0.length ∗
              bigSepFin (k' + 1) (fun i => ghostHalf (γW i.succ) (popTail i).length)) ⊢
              bigSepFin (k' + 2) (fun w => ghostHalf (γW w) (popAll w).length) by
            conv => rhs; rw [bigSepFin_succ]
            exact .rfl)
          mt_splitl [hw0]; · mt_exact hw0
          mt_exact hwTail
        have hfl : flattenFin (k' + 2) popAll = p0 ++ flattenFin (k' + 1) popTail := rfl
        rw [hfl, List.map_append, sepBigMt_append]
        mt_splitl [hsep0, hsepTail]
        · mt_splitl [hsep0]; · mt_exact hsep0
          mt_exact hsepTail
        mt_splitl []; · mt_exact hshF
        mt_exact hshE
  refine (bigSepFin_congr (fun w => by rw [PopWorkerPost_eq]; exact .rfl)).mp.trans
    (haux g.workers g.γWcnt gPopCntAddr gPopSumAddr gPopXorAddr hW)

private theorem c_main_agg_loop_spec
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} :
    ∀ (rem : Nat) (baseC baseS baseX : BitVec 64)
      (fC fS fX : Fin (rem + 1) → BitVec 64) (accC accS accX : BitVec 64) (rbL : MachineRegs),
      rem + 1 ≤ 4 →
      rbL.x8 = baseC → rbL.x9 = baseS → rbL.x10 = baseX →
      rbL.x26 = BitVec.ofNat 64 (rem + 1) →
      rbL.x21 = accC → rbL.x20 = accS → rbL.x19 = accX →
      iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗ regsOwnAt tid rbL ∗
            bigSepFin (rem + 1) (fun w =>
              iprop(ptsTo64 (baseC + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fC w) ∗
                    ptsTo64 (baseS + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fS w) ∗
                    ptsTo64 (baseX + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fX w))) ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.sp = rbL.sp ∧ rb'.x24 = rbL.x24 ∧ rb'.x25 = rbL.x25 ∧ rb'.x23 = rbL.x23 ∧
               rb'.x21 = sumFinU64 (rem + 1) fC + accC ∧
               rb'.x20 = sumFinU64 (rem + 1) fS + accS ∧
               rb'.x19 = xorFinU64 (rem + 1) fX ^^^ accX⌝ -∗
              regsOwnAt tid rb' -∗
              wpStop Program.pureMem stop tid ⊤ 0x1010650#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x1010630#64 := by
  intro rem
  induction rem with
  | zero =>
    intro baseC baseS baseX fC fS fX accC accS accX rbL _ hx8L hx9L hx10L hx26L hx21L hx20L hx19L
    mt_start as ⟨#hCW, ⟨#htr, ⟨hreg, ⟨hpts, hKA⟩⟩⟩⟩
    mt_apply (entails_cut (show bigSepFin (Extra := Extra) 1 (fun w =>
        iprop(ptsTo64 (baseC + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fC w) ∗
              ptsTo64 (baseS + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fS w) ∗
              ptsTo64 (baseX + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fX w))) ⊢
        iprop(ptsTo64 baseC (.own 1) (fC 0) ∗ ptsTo64 baseS (.own 1) (fS 0) ∗ ptsTo64 baseX (.own 1) (fX 0)) by
      rw [bigSepFin_succ, bigSepFin_zero]
      simp only [Fin.val_zero, bv64_add_zero_mul]
      exact BI.sep_emp.mp))
    mt_splitl [hpts]; · mt_exact hpts
    mt_intro ⟨hc0, ⟨hs0, hx0⟩⟩
    -- 0x1010630: ldr x11, [x8], #8
    apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x1010630#64) (word := 0xf840850b#32)
      (rt := .x11) (rn := .x8) (off := 8#64) (ea := baseC)
      (dq := .own 1) (v := fC 0) (rb := rbL)
      (by decide) (by decide) (fun h => by cases h) (by reg_proj [hx8L]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 103 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hc0]; · mt_exact hc0
    mt_intro hreg _
    let r1 := (rbL.writeReg64 .x8 (baseC + 8#64)).writeReg64 .x11 (fC 0)
    -- 0x1010634: subs x26, x26, #1
    obtain ⟨ps1, hps1, hevalSub⟩ := ev_cm_104 0x1010634#64 r1 0
      (by reg_proj [r1, hx26L]) (by omega)
    cm_step hCW, htr, hreg, 104, hevalSub
    let r2 := (r1.writeReg64 .x26 0#64).setPState ps1
    -- 0x1010638: ldr x12, [x9], #8
    apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x1010638#64) (word := 0xf840852c#32)
      (rt := .x12) (rn := .x9) (off := 8#64) (ea := baseS)
      (dq := .own 1) (v := fS 0) (rb := r2)
      (by decide) (by decide) (fun h => by cases h) (by reg_proj [r2, r1, hx9L]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 105 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hs0]; · mt_exact hs0
    mt_intro hreg _
    let r3 := (r2.writeReg64 .x9 (baseS + 8#64)).writeReg64 .x12 (fS 0)
    -- 0x101063c: ldr x13, [x10], #8
    apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x101063c#64) (word := 0xf840854d#32)
      (rt := .x13) (rn := .x10) (off := 8#64) (ea := baseX)
      (dq := .own 1) (v := fX 0) (rb := r3)
      (by decide) (by decide) (fun h => by cases h) (by reg_proj [r3, r2, r1, hx10L]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 106 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hx0]; · mt_exact hx0
    mt_intro hreg _
    let r4 := (r3.writeReg64 .x10 (baseX + 8#64)).writeReg64 .x13 (fX 0)
    -- 0x1010640..0x1010648: add x21, x11, x21; add x20, x12, x20; eor x19, x13, x19
    cm_step hCW, htr, hreg, 107, (ev_cm_107 0x1010640#64 r4)
    let r5 := r4.writeReg64 .x21 (r4.readReg64 .x11 + r4.readReg64 .x21)
    cm_step hCW, htr, hreg, 108, (ev_cm_108 0x1010644#64 r5)
    let r6 := r5.writeReg64 .x20 (r5.readReg64 .x12 + r5.readReg64 .x20)
    cm_step hCW, htr, hreg, 109, (ev_cm_109 0x1010648#64 r6)
    let r7 := r6.writeReg64 .x19 (r6.readReg64 .x13 ^^^ r6.readReg64 .x19)
    -- 0x101064c: b.ne 0x1010630 (NOT taken)
    have hbne_f : evalPureWord? 0x101064c#64 0x54ffff21#32 r7 = some (0x1010650#64, r7) := by
      rw [ev_cm_28 0x101064c#64 r7]
      have hz : r7.pstate.z = true := by rw [show r7.pstate = ps1 by reg_proj [r7, r6, r5, r4, r3, r2], hps1]; rfl
      rw [hz]; rfl
    cm_step hCW, htr, hreg, 110, hbne_f
    have hm : r7.sp = rbL.sp ∧ r7.x24 = rbL.x24 ∧ r7.x25 = rbL.x25 ∧ r7.x23 = rbL.x23 ∧
        r7.x21 = sumFinU64 1 fC + accC ∧ r7.x20 = sumFinU64 1 fS + accS ∧ r7.x19 = xorFinU64 1 fX ^^^ accX := by
      refine ⟨by reg_proj [r7, r6, r5, r4, r3, r2, r1], by reg_proj [r7, r6, r5, r4, r3, r2, r1],
              by reg_proj [r7, r6, r5, r4, r3, r2, r1], by reg_proj [r7, r6, r5, r4, r3, r2, r1], ?_, ?_, ?_⟩
      · reg_proj [r7, r6, r5, r4, r3, r2, r1, hx21L]; simp only [sumFinU64, BitVec.add_zero]
      · reg_proj [r7, r6, r5, r4, r3, r2, r1, hx20L]; simp only [sumFinU64, BitVec.add_zero]
      · reg_proj [r7, r6, r5, r4, r3, r2, r1, hx19L]; simp only [xorFinU64, BitVec.xor_zero]
    mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hm))
    mt_splitl []; · exact MtEnvsEntails.emp_intro
    mt_intro hMP
    mt_specialize hKA with %r7 hMP hreg
    mt_exact hKA
  | succ rem' ih =>
    intro baseC baseS baseX fC fS fX accC accS accX rbL hle hx8L hx9L hx10L hx26L hx21L hx20L hx19L
    mt_start as ⟨#hCW, ⟨#htr, ⟨hreg, ⟨hpts, hKA⟩⟩⟩⟩
    mt_apply (entails_cut (show bigSepFin (Extra := Extra) (rem' + 2) (fun w =>
        iprop(ptsTo64 (baseC + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fC w) ∗
              ptsTo64 (baseS + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fS w) ∗
              ptsTo64 (baseX + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fX w))) ⊢
        iprop((ptsTo64 baseC (.own 1) (fC 0) ∗ ptsTo64 baseS (.own 1) (fS 0) ∗ ptsTo64 baseX (.own 1) (fX 0)) ∗
              bigSepFin (rem' + 1) (fun w =>
                iprop(ptsTo64 (baseC + BitVec.ofNat 64 (8 * w.succ.val)) (.own 1) (fC w.succ) ∗
                      ptsTo64 (baseS + BitVec.ofNat 64 (8 * w.succ.val)) (.own 1) (fS w.succ) ∗
                      ptsTo64 (baseX + BitVec.ofNat 64 (8 * w.succ.val)) (.own 1) (fX w.succ)))) by
      conv => lhs; rw [bigSepFin_succ]
      simp only [Fin.val_zero, bv64_add_zero_mul]; exact .rfl))
    mt_splitl [hpts]; · mt_exact hpts
    mt_intro ⟨⟨hc0, ⟨hs0, hx0⟩⟩, hpts'⟩
    -- 0x1010630: ldr x11, [x8], #8
    apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x1010630#64) (word := 0xf840850b#32)
      (rt := .x11) (rn := .x8) (off := 8#64) (ea := baseC)
      (dq := .own 1) (v := fC 0) (rb := rbL)
      (by decide) (by decide) (fun h => by cases h) (by reg_proj [hx8L]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 103 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hc0]; · mt_exact hc0
    mt_intro hreg _
    let r1 := (rbL.writeReg64 .x8 (baseC + 8#64)).writeReg64 .x11 (fC 0)
    -- 0x1010634: subs x26, x26, #1
    obtain ⟨ps1, hps1, hevalSub⟩ := ev_cm_104 0x1010634#64 r1 (rem' + 1)
      (by reg_proj [r1, hx26L]) (by omega)
    cm_step hCW, htr, hreg, 104, hevalSub
    let r2 := (r1.writeReg64 .x26 (BitVec.ofNat 64 (rem' + 1))).setPState ps1
    -- 0x1010638: ldr x12, [x9], #8
    apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x1010638#64) (word := 0xf840852c#32)
      (rt := .x12) (rn := .x9) (off := 8#64) (ea := baseS)
      (dq := .own 1) (v := fS 0) (rb := r2)
      (by decide) (by decide) (fun h => by cases h) (by reg_proj [r2, r1, hx9L]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 105 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hs0]; · mt_exact hs0
    mt_intro hreg _
    let r3 := (r2.writeReg64 .x9 (baseS + 8#64)).writeReg64 .x12 (fS 0)
    -- 0x101063c: ldr x13, [x10], #8
    apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x101063c#64) (word := 0xf840854d#32)
      (rt := .x13) (rn := .x10) (off := 8#64) (ea := baseX)
      (dq := .own 1) (v := fX 0) (rb := r3)
      (by decide) (by decide) (fun h => by cases h) (by reg_proj [r3, r2, r1, hx10L]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 106 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hx0]; · mt_exact hx0
    mt_intro hreg _
    let r4 := (r3.writeReg64 .x10 (baseX + 8#64)).writeReg64 .x13 (fX 0)
    -- 0x1010640..0x1010648: add x21, x11, x21; add x20, x12, x20; eor x19, x13, x19
    cm_step hCW, htr, hreg, 107, (ev_cm_107 0x1010640#64 r4)
    let r5 := r4.writeReg64 .x21 (r4.readReg64 .x11 + r4.readReg64 .x21)
    cm_step hCW, htr, hreg, 108, (ev_cm_108 0x1010644#64 r5)
    let r6 := r5.writeReg64 .x20 (r5.readReg64 .x12 + r5.readReg64 .x20)
    cm_step hCW, htr, hreg, 109, (ev_cm_109 0x1010648#64 r6)
    let r7 := r6.writeReg64 .x19 (r6.readReg64 .x13 ^^^ r6.readReg64 .x19)
    -- 0x101064c: b.ne 0x1010630 (TAKEN)
    have hbne_t : evalPureWord? 0x101064c#64 0x54ffff21#32 r7 = some (0x1010630#64, r7) := by
      rw [ev_cm_28 0x101064c#64 r7]
      have hz : r7.pstate.z = false := by rw [show r7.pstate = ps1 by reg_proj [r7, r6, r5, r4, r3, r2], hps1]; rfl
      rw [hz]; rfl
    cm_step hCW, htr, hreg, 110, hbne_t
    have hpts_sh : bigSepFin (rem' + 1) (fun w =>
        iprop(ptsTo64 (Extra := Extra) (baseC + BitVec.ofNat 64 (8 * w.succ.val)) (.own 1) (fC w.succ) ∗
              ptsTo64 (baseS + BitVec.ofNat 64 (8 * w.succ.val)) (.own 1) (fS w.succ) ∗
              ptsTo64 (baseX + BitVec.ofNat 64 (8 * w.succ.val)) (.own 1) (fX w.succ))) ⊢
        bigSepFin (rem' + 1) (fun w =>
        iprop(ptsTo64 ((baseC + 8#64) + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fC w.succ) ∗
              ptsTo64 ((baseS + 8#64) + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fS w.succ) ∗
              ptsTo64 ((baseX + 8#64) + BitVec.ofNat 64 (8 * w.val)) (.own 1) (fX w.succ))) := by
      refine (bigSepFin_congr (fun i => ?_)).mp
      rw [Fin.val_succ, ← bv64_step_stride baseC 8 i.val, ← bv64_step_stride baseS 8 i.val,
          ← bv64_step_stride baseX 8 i.val]; exact .rfl
    apply MtEnvsEntails.apply_entails (ih (baseC + 8#64) (baseS + 8#64) (baseX + 8#64)
      (fun w => fC w.succ) (fun w => fS w.succ) (fun w => fX w.succ)
      (fC 0 + accC) (fS 0 + accS) (fX 0 ^^^ accX) r7 (by omega)
      (by reg_proj [r7, r6, r5, r4, r3, r2, r1])
      (by reg_proj [r7, r6, r5, r4, r3])
      (by reg_proj [r7, r6, r5, r4])
      (by reg_proj [r7, r6, r5, r4, r3, r2])
      (by reg_proj [r7, r6, r5, r4, r3, r2, r1, hx21L])
      (by reg_proj [r7, r6, r5, r4, r3, r2, r1, hx20L])
      (by reg_proj [r7, r6, r5, r4, r3, r2, r1, hx19L]))
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hpts']; · apply MtEnvsEntails.apply_entails hpts_sh; mt_exact hpts'
    mt_intro %rbF %hmetaF hreg
    obtain ⟨a, b, c, d, e, f, g'⟩ := hmetaF
    have hm_all : rbF.sp = rbL.sp ∧ rbF.x24 = rbL.x24 ∧ rbF.x25 = rbL.x25 ∧ rbF.x23 = rbL.x23 ∧
        rbF.x21 = sumFinU64 (rem' + 2) fC + accC ∧
        rbF.x20 = sumFinU64 (rem' + 2) fS + accS ∧
        rbF.x19 = xorFinU64 (rem' + 2) fX ^^^ accX := by
      refine ⟨by rw [a]; reg_proj [r7, r6, r5, r4, r3, r2, r1],
              by rw [b]; reg_proj [r7, r6, r5, r4, r3, r2, r1],
              by rw [c]; reg_proj [r7, r6, r5, r4, r3, r2, r1],
              by rw [d]; reg_proj [r7, r6, r5, r4, r3, r2, r1], ?_, ?_, ?_⟩
      · rw [e]; change (sumFinU64 (rem' + 1) fun w => fC w.succ) + (fC 0 + accC) =
          (fC 0 + sumFinU64 (rem' + 1) fun w => fC w.succ) + accC
        rw [← BitVec.add_assoc, BitVec.add_comm _ (fC 0)]
      · rw [f]; change (sumFinU64 (rem' + 1) fun w => fS w.succ) + (fS 0 + accS) =
          (fS 0 + sumFinU64 (rem' + 1) fun w => fS w.succ) + accS
        rw [← BitVec.add_assoc, BitVec.add_comm _ (fS 0)]
      · rw [g']; simp only [xorFinU64]; rw [← BitVec.xor_assoc, BitVec.xor_comm _ (fX 0)]
    mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hm_all))
    mt_splitl []; · exact MtEnvsEntails.emp_intro
    mt_intro hMP
    mt_specialize hKA with %rbF hMP hreg
    mt_exact hKA

private theorem cast_bigSepFin {Extra : Nat → Iris.GFunctor} {m n : Nat} (h : m = n)
    (P : Fin m → MtIPropFor Extra) :
    bigSepFin m P = bigSepFin n (fun w => P (w.cast h.symm)) := by
  subst h; rfl

private theorem cast_sumFin {m n : Nat} (h : m = n) (f : Fin m → Nat) :
    sumFin n (fun w => f (w.cast h.symm)) = sumFin m f := by
  subst h; rfl

private theorem cast_sumFinU64 {m n : Nat} (h : m = n) (f : Fin m → BitVec 64) :
    sumFinU64 n (fun w => f (w.cast h.symm)) = sumFinU64 m f := by
  subst h; rfl

private theorem cast_xorFinU64 {m n : Nat} (h : m = n) (f : Fin m → BitVec 64) :
    xorFinU64 n (fun w => f (w.cast h.symm)) = xorFinU64 m f := by
  subst h; rfl

private theorem c_main_verify_branches_spec
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {rb0 rbC0 : MachineRegs} {n : Nat} {vals : List (BitVec 64)}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hspC : rbC0.sp = rb0.sp - 96#64)
    (hhead : tsIdx rbC0.x0 = tsEmpty)
    (hx21 : rbC0.x21 = BitVec.ofNat 64 n) (hx24 : rbC0.x24 = BitVec.ofNat 64 n)
    (hx20 : rbC0.x20 = sumU64 vals) (hx25 : rbC0.x25 = sumU64 vals)
    (hx19 : rbC0.x19 = xorU64 vals) (hx23 : rbC0.x23 = xorU64 vals) :
    iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
          regsOwnAt tid rbC0 ∗
          ptsTo64 (rb0.sp - 96#64) (.own 1) rb0.x30 ∗
          ptsTo64 (rb0.sp - 96#64 + 16#64) (.own 1) rb0.x28 ∗
          ptsTo64 (rb0.sp - 96#64 + 24#64) (.own 1) rb0.x27 ∗
          ptsTo64 (rb0.sp - 96#64 + 32#64) (.own 1) rb0.x26 ∗
          ptsTo64 (rb0.sp - 96#64 + 40#64) (.own 1) rb0.x25 ∗
          ptsTo64 (rb0.sp - 96#64 + 48#64) (.own 1) rb0.x24 ∗
          ptsTo64 (rb0.sp - 96#64 + 56#64) (.own 1) rb0.x23 ∗
          ptsTo64 (rb0.sp - 96#64 + 64#64) (.own 1) rb0.x22 ∗
          ptsTo64 (rb0.sp - 96#64 + 72#64) (.own 1) rb0.x21 ∗
          ptsTo64 (rb0.sp - 96#64 + 80#64) (.own 1) rb0.x20 ∗
          ptsTo64 (rb0.sp - 96#64 + 88#64) (.own 1) rb0.x19 ∗
          (∀ rb' : MachineRegs, regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid ⊤ rb0.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x101065c#64 := by
  mt_start as ⟨#hCW, ⟨#htr, ⟨hreg, ⟨hs0, ⟨hs2, ⟨hs3, ⟨hs4, ⟨hs5, ⟨hs6, ⟨hs7, ⟨hs8, ⟨hs9, ⟨hs10, ⟨hs11, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x101065c: cmn w0, #1 ; 0x1010660: b.ne 0x1010698 (NOT taken)
  obtain ⟨ps0, hps0, hev0⟩ := ev_cmn_w0_1 0x101065c#64 rbC0
  cm_step hCW, htr, hreg, 114, hev0
  let rbB0 := rbC0.setPState ps0
  have hbne0 : evalPureWord? 0x1010660#64 0x540001c1#32 rbB0 = some (0x1010664#64, rbB0) := by
    rw [ev_cm_115 0x1010660#64 rbB0]
    have hz : rbB0.pstate.z = true := by
      rw [show rbB0.pstate = ps0 by reg_proj [rbB0], hps0, show rbC0.x0.truncate 32 = tsIdx rbC0.x0 from rfl, hhead]; rfl
    rw [hz]; rfl
  cm_step hCW, htr, hreg, 115, hbne0
  -- 0x1010664: cmp x21, x24 ; 0x1010668: b.ne 0x1010698 (NOT taken)
  obtain ⟨ps1, hps1, hev1⟩ := ev_cm_116 0x1010664#64 (BitVec.ofNat 64 n) rbB0
    (by reg_proj [rbB0, hx21]) (by reg_proj [rbB0, hx24])
  cm_step hCW, htr, hreg, 116, hev1
  let rbB1 := rbB0.setPState ps1
  have hbne1 : evalPureWord? 0x1010668#64 0x54000181#32 rbB1 = some (0x101066c#64, rbB1) := by
    rw [ev_cm_117 0x1010668#64 rbB1,
        show rbB1.pstate.z = true by rw [show rbB1.pstate = ps1 by reg_proj [rbB1], hps1]]; rfl
  cm_step hCW, htr, hreg, 117, hbne1
  -- 0x101066c: cmp x20, x25 ; 0x1010670: b.ne 0x1010698 (NOT taken)
  obtain ⟨ps2, hps2, hev2⟩ := ev_cm_118 0x101066c#64 (sumU64 vals) rbB1
    (by reg_proj [rbB1, rbB0, hx20]) (by reg_proj [rbB1, rbB0, hx25])
  cm_step hCW, htr, hreg, 118, hev2
  let rbB2 := rbB1.setPState ps2
  have hbne2 : evalPureWord? 0x1010670#64 0x54000141#32 rbB2 = some (0x1010674#64, rbB2) := by
    rw [ev_cm_119 0x1010670#64 rbB2,
        show rbB2.pstate.z = true by rw [show rbB2.pstate = ps2 by reg_proj [rbB2], hps2]]; rfl
  cm_step hCW, htr, hreg, 119, hbne2
  -- 0x1010674: cmp x19, x23 ; 0x1010678: b.ne 0x1010698 (NOT taken)
  obtain ⟨ps3, hps3, hev3⟩ := ev_cm_120 0x1010674#64 (xorU64 vals) rbB2
    (by reg_proj [rbB2, rbB1, rbB0, hx19]) (by reg_proj [rbB2, rbB1, rbB0, hx23])
  cm_step hCW, htr, hreg, 120, hev3
  let rbB3 := rbB2.setPState ps3
  have hbne3 : evalPureWord? 0x1010678#64 0x54000101#32 rbB3 = some (0x101067c#64, rbB3) := by
    rw [ev_cm_121 0x1010678#64 rbB3,
        show rbB3.pstate.z = true by rw [show rbB3.pstate = ps3 by reg_proj [rbB3], hps3]]; rfl
  cm_step hCW, htr, hreg, 121, hbne3
  apply MtEnvsEntails.apply_entails (c_main_epilogue_spec (rb0 := rb0) (rbE := rbB3) hsp0
    (by reg_proj [rbB3, rbB2, rbB1, rbB0, hspC]))
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs0]; · mt_exact hs0
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_splitl [hs6]; · mt_exact hs6
  mt_splitl [hs7]; · mt_exact hs7
  mt_splitl [hs8]; · mt_exact hs8
  mt_splitl [hs9]; · mt_exact hs9
  mt_splitl [hs10]; · mt_exact hs10
  mt_splitl [hs11]; · mt_exact hs11
  mt_exact hK

public theorem c_main_after_pop_wait_spec
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : CasGhost} {vals : List (BitVec 64)} {rb0 rb : MachineRegs}
    (hvalsLen : vals.length = g.n)
    (hW_pos : 0 < g.workers) (hW_le : g.workers ≤ 4)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp : rb.sp = rb0.sp - 96#64)
    (hx24 : rb.x24 = BitVec.ofNat 64 g.n)
    (hx25 : rb.x25 = sumU64 vals)
    (hx23 : rb.x23 = xorU64 vals)
    (hx26 : rb.x26 = BitVec.ofNat 64 g.workers) :
    iprop(rt.RuntimeCode ∗ codeWords cMainPc cMainWords ∗
          rt.AtomicU64 N_head gHeadAddr (headInv g) ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          bigSepFin g.workers (PopWorkerPost g vals) ∗
          ptsTo64 (rb0.sp - 96#64) (.own 1) rb0.x30 ∗
          ptsTo64 (rb0.sp - 96#64 + 16#64) (.own 1) rb0.x28 ∗
          ptsTo64 (rb0.sp - 96#64 + 24#64) (.own 1) rb0.x27 ∗
          ptsTo64 (rb0.sp - 96#64 + 32#64) (.own 1) rb0.x26 ∗
          ptsTo64 (rb0.sp - 96#64 + 40#64) (.own 1) rb0.x25 ∗
          ptsTo64 (rb0.sp - 96#64 + 48#64) (.own 1) rb0.x24 ∗
          ptsTo64 (rb0.sp - 96#64 + 56#64) (.own 1) rb0.x23 ∗
          ptsTo64 (rb0.sp - 96#64 + 64#64) (.own 1) rb0.x22 ∗
          ptsTo64 (rb0.sp - 96#64 + 72#64) (.own 1) rb0.x21 ∗
          ptsTo64 (rb0.sp - 96#64 + 80#64) (.own 1) rb0.x20 ∗
          ptsTo64 (rb0.sp - 96#64 + 88#64) (.own 1) rb0.x19 ∗
          (∀ rb' : MachineRegs, regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid ⊤ rb0.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x101060c#64 := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  mt_start as ⟨#hrt, ⟨#hCW, ⟨#hatom, ⟨#htr, ⟨hreg, ⟨hposts, ⟨hs0, ⟨hs2, ⟨hs3, ⟨hs4, ⟨hs5, ⟨hs6, ⟨hs7, ⟨hs8, ⟨hs9, ⟨hs10, ⟨hs11, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (popWorkerPosts_unpack g vals hW_pos)); mt_splitl [hposts]; · mt_exact hposts
  mt_intro ⟨%popped, ⟨%nexts, ⟨%hpopLt, ⟨hpts, ⟨hwcnts, ⟨hseps, ⟨#hshF, #hshE⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (sepBigMt_setElem_nodup (γ := g.γPopped) (flattenFin g.workers popped)))
  mt_splitl [hseps]; · mt_exact hseps
  mt_intro %hflatNodup
  -- 0x101060c..0x101062c: zero x19/x20/x21; load x8=gPopCnt, x9=gPopSum, x10=gPopXor
  cm_step hCW, htr, hreg, 94, (ev_cm_94 0x101060c#64 rb)
  let r94 := rb.writeReg64 .x19 0#64
  cm_step hCW, htr, hreg, 95, (ev_cm_95 0x1010610#64 r94)
  let r95 := r94.writeReg64 .x20 0#64
  cm_step hCW, htr, hreg, 96, (ev_cm_96 0x1010614#64 r95)
  let r96 := r95.writeReg64 .x21 0#64
  cm_step hCW, htr, hreg, 97, (ev_nop 0x1010618#64 r96)
  cm_step hCW, htr, hreg, 98, (ev_cm_98 r96)
  let r98 := r96.writeReg64 .x8 gPopCntAddr
  cm_step hCW, htr, hreg, 99, (ev_nop 0x1010620#64 r98)
  cm_step hCW, htr, hreg, 100, (ev_cm_100 r98)
  let r100 := r98.writeReg64 .x9 gPopSumAddr
  cm_step hCW, htr, hreg, 101, (ev_nop 0x1010628#64 r100)
  cm_step hCW, htr, hreg, 102, (ev_cm_102 r100)
  let rbAgg0 := r100.writeReg64 .x10 gPopXorAddr
  -- Run `c_main_agg_loop_spec` for `g.workers` iterations
  have hsumFin_bv : ∀ (m : Nat) (f : Fin m → Nat),
      sumFinU64 m (fun w => BitVec.ofNat 64 (f w)) = BitVec.ofNat 64 (sumFin m f) := by
    intro m f
    induction m with
    | zero => rfl
    | succ m ih => simp [sumFinU64, sumFin, ih, BitVec.ofNat_add]
  obtain ⟨wm, hwm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g.workers ≠ 0)
  have hpts_cast : bigSepFin g.workers (fun w =>
      iprop(ptsTo64 (Extra := Extra) (gPopCntAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (BitVec.ofNat 64 (popped w).length) ∗
            ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (sumU64 ((popped w).map (fun k => vals.getD k 0#64))) ∗
            ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (xorU64 ((popped w).map (fun k => vals.getD k 0#64))))) =
      bigSepFin (wm + 1) (fun w =>
      iprop(ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (BitVec.ofNat 64 (popped (w.cast hwm.symm)).length) ∗
            ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (sumU64 ((popped (w.cast hwm.symm)).map (fun k => vals.getD k 0#64))) ∗
            ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (xorU64 ((popped (w.cast hwm.symm)).map (fun k => vals.getD k 0#64))))) :=
    cast_bigSepFin hwm _
  apply MtEnvsEntails.apply_entails (c_main_agg_loop_spec wm gPopCntAddr gPopSumAddr gPopXorAddr
    (fun w => BitVec.ofNat 64 (popped (w.cast hwm.symm)).length)
    (fun w => sumU64 ((popped (w.cast hwm.symm)).map (fun k => vals.getD k 0#64)))
    (fun w => xorU64 ((popped (w.cast hwm.symm)).map (fun k => vals.getD k 0#64)))
    0#64 0#64 0#64 rbAgg0 (by omega)
    (by reg_proj [rbAgg0, r100, r98])
    (by reg_proj [rbAgg0, r100])
    (by reg_proj [rbAgg0])
    (by reg_proj [rbAgg0, r100, r98, r96, r95, r94, hx26, hwm])
    (by reg_proj [rbAgg0, r100, r98, r96])
    (by reg_proj [rbAgg0, r100, r98, r96, r95])
    (by reg_proj [rbAgg0, r100, r98, r96, r95, r94]))
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hpts]; · rw [← hpts_cast]; mt_exact hpts
  mt_intro %rbA %hmetaA hreg
  obtain ⟨hspA, hx24A, hx25A, hx23A, hx21A, hx20A, hx19A⟩ := hmetaA
  -- 0x1010650..0x1010658: nop; adr x0, gHeadAddr; bl mt_atomic_u64_load
  cm_step hCW, htr, hreg, 111, (ev_nop 0x1010650#64 rbA)
  cm_step hCW, htr, hreg, 112, (ev_cm_112 rbA)
  let r112 := rbA.writeReg64 .x0 gHeadAddr
  cm_step hCW, htr, hreg, 113, (ev_cm_113 r112)
  let rbLoad := r112.writeReg64 .x30 0x101065c#64
  apply MtEnvsEntails.apply_entails (rt.atomic_u64_load_spec (N := N_head) (pc := mtAtomicU64LoadPc) (a := gHeadAddr) (J := headInv g)
    (P_in := iprop(shot g.γFrozen nexts ∗ shot g.γEmpty () ∗
      bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) (popped w).length)))
    (P_out := fun v => iprop(⌜tsIdx v = tsEmpty ∧ sumFin g.workers (fun w => (popped w).length) = g.n⌝))
    (rb := rbLoad) rfl CoPset.subseteq_top (by reg_proj [rbLoad, r112])
    (fun v => ghost_final_load_check (g := g) (E := ⊤ \ N_head.mask) (v := v) (nexts := nexts) (f := fun w => (popped w).length)))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hwcnts]
  · mt_splitl []; · mt_exact hshF
    mt_splitl []; · mt_exact hshE
    mt_exact hwcnts
  mt_intro %headV hreg %hfinal
  rw [show rbLoad.x30 = 0x101065c#64 by reg_proj [rbLoad]]
  let rbC0 := rbLoad.writeReg64 .x0 headV
  obtain ⟨hheadEmpty, hsumLen⟩ := hfinal
  have hflatLen : (flattenFin g.workers popped).length = g.n := by
    rw [flattenFin_length]; exact hsumLen
  have hflatLt : ∀ k ∈ flattenFin g.workers popped, k < g.n := fun k hk => by
    obtain ⟨w, hw⟩ := mem_flattenFin hk
    exact hpopLt w k hw
  have hperm : (flattenFin g.workers popped).Perm (List.range g.n) :=
    perm_range_of_nodup_lt_length hflatNodup hflatLt hflatLen
  have hpermVals : ((flattenFin g.workers popped).map (fun k => vals.getD k 0#64)).Perm vals := by
    have h1 := hperm.map (fun k => vals.getD k 0#64)
    rw [← hvalsLen, map_getD_range vals] at h1
    exact h1
  have hx21_eq : rbA.x21 = BitVec.ofNat 64 g.n := by
    rw [hx21A, BitVec.add_zero, hsumFin_bv, cast_sumFin hwm (fun w => (popped w).length), hsumLen]
  have hx20_eq : rbA.x20 = sumU64 vals := by
    rw [hx20A, BitVec.add_zero,
      cast_sumFinU64 hwm (fun w => sumU64 ((popped w).map (fun k => vals.getD k 0#64))),
      ← sumU64_flattenFin g.workers popped (fun k => vals.getD k 0#64)]
    exact sumU64_perm hpermVals
  have hx19_eq : rbA.x19 = xorU64 vals := by
    rw [hx19A, BitVec.xor_zero,
      cast_xorFinU64 hwm (fun w => xorU64 ((popped w).map (fun k => vals.getD k 0#64))),
      ← xorU64_flattenFin g.workers popped (fun k => vals.getD k 0#64)]
    exact xorU64_perm hpermVals
  -- 4 panic-check branches + epilogue at 0x101065c..0x1010694
  apply MtEnvsEntails.apply_entails (c_main_verify_branches_spec (rb0 := rb0) (rbC0 := rbC0)
    (n := g.n) (vals := vals) hsp0
    (by reg_proj [rbC0, rbLoad, r112, hspA, rbAgg0, r100, r98, r96, r95, r94, hsp])
    (by reg_proj [rbC0]; exact hheadEmpty)
    (by reg_proj [rbC0, rbLoad, r112, hx21_eq])
    (by reg_proj [rbC0, rbLoad, r112, hx24A, rbAgg0, r100, r98, r96, r95, r94, hx24])
    (by reg_proj [rbC0, rbLoad, r112, hx20_eq])
    (by reg_proj [rbC0, rbLoad, r112, hx25A, rbAgg0, r100, r98, r96, r95, r94, hx25])
    (by reg_proj [rbC0, rbLoad, r112, hx19_eq])
    (by reg_proj [rbC0, rbLoad, r112, hx23A, rbAgg0, r100, r98, r96, r95, r94, hx23]))
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs0]; · mt_exact hs0
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_splitl [hs6]; · mt_exact hs6
  mt_splitl [hs7]; · mt_exact hs7
  mt_splitl [hs8]; · mt_exact hs8
  mt_splitl [hs9]; · mt_exact hs9
  mt_splitl [hs10]; · mt_exact hs10
  mt_splitl [hs11]; · mt_exact hs11
  mt_exact hK

end CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack
