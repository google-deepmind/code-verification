/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeBase
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeEnqueuePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeErasePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedErasePure

import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Nested-Group Collapse & Active-Ring Spatial Helpers for `nontrivial_free`

Provides:
1. `collapseAllFreeNestedGroup_sep`: collapses an all-free nested `GroupAt x86VmResources vg g`
   (`g.mapPages = 0`) into contiguous `X86.ptsToUninit g.groupAddr g.nestedBytes`;
2. `activeSlotSuffixSep_to_uninit` and `nestedSlot_collapse_to_free`: converts a parent
   `.nestedGroup` slot plus its collapsed child `ptsToUninit` back into a `.free (some phdr3)` slot;
3. `MetaSlot` link/mask focus lemmas and `sepList` pointwise-map reassembly helpers for
   active-ring enqueue (`B10`/`B76`), unlink (`B29`/`B80`/`B36`/`B81`), and `activate_group` (`B41`/`B42`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.NontrivialFree

open AtomSep (Dfrac VaGranularity)
open _root_.X86.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open scoped X86.SepNotation

private theorem bupd_both {P1 P2 Q1 Q2 : X86.SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  X86.Entails.trans (X86.sepConj_mono h1 h2) (X86.bupd_sepConj _ _)

/-! ## 1. Nested-Group Collapse to `X86.ptsToUninit` -/

/-- Collapse an all-free nested `GroupAt x86VmResources vg g` (`g.mapPages = 0`) into
    contiguous `X86.ptsToUninit g.groupAddr g.nestedBytes`. -/
public theorem collapseAllFreeNestedGroup_sep {vg : VaGranularity} (g : Pure.GroupDesc)
    (hmap0 : g.mapPages = 0)
    (hfit : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes)
    (h4 : 4 ≤ g.stride) (h64 : g.nestedBytes ≤ 2 ^ 64)
    (hsl_len : g.slots.length = g.lastIdx + 1)
    (hfree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3) :
    GroupAt x86VmResources vg g ⊢ |==> X86.ptsToUninit g.groupAddr g.nestedBytes := by
  have hstr64 : g.stride ≤ 2 ^ 64 := by
    have hm : (g.lastIdx + 1) * g.stride = g.lastIdx * g.stride + g.stride := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold GroupAt
  simp only [hmap0, Nat.lt_irrefl, ↓reduceIte]
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride)
  have hEndCan : g.slotEndAddr g.lastIdx = endAll := rfl
  have hUsed : g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride) =
      endAll + BitVec.ofNat 64 1 := by
    dsimp only [endAll]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hHdr := groupHdr_to_uninit12 g
  have hSlots := sepList_freeSlots_to_uninit g h4 hstr64 g.slots 0 (by rw [hsl_len]; omega) hfree
  simp only [Nat.zero_mul, Nat.add_zero, hsl_len] at hSlots
  rw [hEndCan, hUsed]
  by_cases h13 : 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes
  · simp only [h13, ↓reduceIte]
    have hCan : X86.ptsToU8 endAll .full 0#8 ⊢ |==> X86.ptsToUninit endAll 1 :=
      X86.ptsTo_to_uninit endAll [0#8]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (((X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
             GroupActiveIdxAt g ∗
             X86.ptsToUninit (g.groupAddr + 9#64) 3) ∗
            sepList (fun p => SlotAt g p.2 p.1) g.slots.zipIdx) ∗
           (X86.ptsToU8 endAll .full 0#8 ∗
            X86.ptsToUninit (endAll + BitVec.ofNat 64 1)
              (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))))) ?_
    refine X86.Entails.trans
      (bupd_both (bupd_both hHdr hSlots)
        (X86.Entails.trans (X86.sepConj_mono_left _ hCan) (X86.bupd_frame_r _ _)))
      (X86.bupd_mono ?_)
    have hTail : (X86.ptsToUninit endAll 1 ∗
        X86.ptsToUninit (endAll + BitVec.ofNat 64 1)
          (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))) =
        X86.ptsToUninit endAll (g.nestedBytes - (12 + (g.lastIdx + 1) * g.stride)) := by
      rw [← X86.ptsToUninit_add (by omega),
          show 1 + (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride)) =
            g.nestedBytes - (12 + (g.lastIdx + 1) * g.stride) by omega]
    have hMid : (X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 12) ((g.lastIdx + 1) * g.stride) ∗
        X86.ptsToUninit endAll (g.nestedBytes - (12 + (g.lastIdx + 1) * g.stride))) =
        X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 12) (g.nestedBytes - 12) := by
      have hE : (g.groupAddr + BitVec.ofNat 64 12) + BitVec.ofNat 64 ((g.lastIdx + 1) * g.stride) =
          endAll := by
        dsimp only [endAll]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [← hE, ← X86.ptsToUninit_add (by omega),
          show (g.lastIdx + 1) * g.stride + (g.nestedBytes - (12 + (g.lastIdx + 1) * g.stride)) =
            g.nestedBytes - 12 by omega]
    have hFull : (X86.ptsToUninit g.groupAddr 12 ∗
        X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 12) (g.nestedBytes - 12)) =
        X86.ptsToUninit g.groupAddr g.nestedBytes := by
      rw [← X86.ptsToUninit_add (by omega), show 12 + (g.nestedBytes - 12) = g.nestedBytes by omega]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit g.groupAddr 12 ∗
           (X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 12) ((g.lastIdx + 1) * g.stride) ∗
            (X86.ptsToUninit endAll 1 ∗
             X86.ptsToUninit (endAll + BitVec.ofNat 64 1)
               (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride)))))) ?_
    rw [hTail, hMid, hFull]
    exact X86.Entails.rfl
  · simp only [h13, ↓reduceIte]
    have hEq12 : g.nestedBytes = 12 + (g.lastIdx + 1) * g.stride := by omega
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
             GroupActiveIdxAt g ∗
             X86.ptsToUninit (g.groupAddr + 9#64) 3) ∗
            sepList (fun p => SlotAt g p.2 p.1) g.slots.zipIdx)) ?_
    refine X86.Entails.trans (bupd_both hHdr hSlots) (X86.bupd_mono ?_)
    rw [← X86.ptsToUninit_add (by omega), ← hEq12]
    exact X86.Entails.rfl

/-! ## 2. Parent `.nestedGroup` Slot Collapse to `.free (some phdr3)` -/

/-- Convert `activeSlotSuffixSep payloadEnd slotEnd remSlack` into `X86.ptsToUninit payloadEnd remSlack`. -/
public theorem activeSlotSuffixSep_to_uninit (payloadEnd slotEnd : BitVec 64) (remSlack : Nat)
    (hEnd : slotEnd = payloadEnd + BitVec.ofNat 64 remSlack) (h64 : remSlack ≤ 2 ^ 64) :
    activeSlotSuffixSep payloadEnd slotEnd remSlack ⊢ |==> X86.ptsToUninit payloadEnd remSlack := by
  unfold activeSlotSuffixSep
  by_cases h0 : remSlack = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, X86.ptsToUninit_zero]; exact X86.bupd_intro _
  · have h0f : (remSlack == 0) = false := beq_false_of_ne h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : remSlack ≤ 4
    · simp only [h4, ↓reduceIte]
      have h1 : X86.ptsToU8 payloadEnd .full 0#8 ⊢ |==> X86.ptsToUninit payloadEnd 1 :=
        X86.ptsTo_to_uninit payloadEnd [0#8]
      refine X86.Entails.trans (X86.sepConj_mono_left _ h1) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← X86.ptsToUninit_add (by omega), show 1 + (remSlack - 1) = remSlack by omega]
      exact X86.Entails.rfl
    · simp only [h4, ↓reduceIte]
      have hSub5 : slotEnd - 5#64 = payloadEnd + BitVec.ofNat 64 (remSlack - 5) := by
        rw [hEnd]
        have hr : remSlack = (remSlack - 5) + 5 := by omega
        conv => lhs; arg 1; arg 2; rw [hr]
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]; bv_omega
      have hLen5 : ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)).length = 5 := by
        simp [AsmCore.leBytes32]
      by_cases h5 : remSlack = 5
      · subst h5
        simp only [beq_self_eq_true, ↓reduceIte, hSub5, Nat.sub_self, BitVec.add_zero]
        simpa [show ([0#8] ++ AsmCore.leBytes32 5#32).length = 5 by simp [AsmCore.leBytes32]] using
          X86.ptsTo_to_uninit payloadEnd ([0#8] ++ AsmCore.leBytes32 5#32)
      · have h5f : (remSlack == 5) = false := beq_false_of_ne h5
        simp only [h5f, Bool.false_eq_true, ↓reduceIte, hSub5]
        have hFirst : X86.ptsToU8 payloadEnd .full 0#8 ⊢ |==> X86.ptsToUninit payloadEnd 1 :=
          X86.ptsTo_to_uninit payloadEnd [0#8]
        have hLast : X86.ptsTo (payloadEnd + BitVec.ofNat 64 (remSlack - 5)) .full
            ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ⊢
            |==> X86.ptsToUninit (payloadEnd + BitVec.ofNat 64 (remSlack - 5)) 5 := by
          simpa [hLen5] using
            X86.ptsTo_to_uninit (payloadEnd + BitVec.ofNat 64 (remSlack - 5))
              ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))
        refine X86.Entails.trans (bupd_both hFirst
          (X86.Entails.trans (X86.sepConj_mono_right _ hLast)
            (X86.bupd_frame_l _ _))) (X86.bupd_mono ?_)
        have hA1 : (X86.ptsToUninit payloadEnd 1 ∗ X86.ptsToUninit (payloadEnd + 1#64) (remSlack - 6)) =
            X86.ptsToUninit payloadEnd (remSlack - 5) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
              ← X86.ptsToUninit_add (by omega), show 1 + (remSlack - 6) = remSlack - 5 by omega]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToUninit payloadEnd 1 ∗ X86.ptsToUninit (payloadEnd + 1#64) (remSlack - 6)) ∗
               X86.ptsToUninit (payloadEnd + BitVec.ofNat 64 (remSlack - 5)) 5)) ?_
        rw [hA1, ← X86.ptsToUninit_add (by omega), show (remSlack - 5) + 5 = remSlack by omega]
        exact X86.Entails.rfl

/-- Concrete 3-byte free header preserved at `[pslot - 3 .. pslot)` when collapsing a nested child
    group at `(pg, pidx, poff)`. -/
@[expose] public def nestedCollapsedHdr3 (pg : Pure.GroupDesc) (pidx poff : Nat) :
    BitVec 8 × BitVec 16 :=
  if poff == 0 then
    ((BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8, BitVec.ofNat 16 (pidx * (pg.stride / 16)))
  else
    (0xe0#8, BitVec.ofNat 16 poff)

/-- Collapse a parent `.nestedGroup cgid parentReq poff` slot together with its child's
    `X86.ptsToUninit (pg.slotAddr pidx + 16 * poff) parentReq` into
    `SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff)))`. -/
public theorem nestedSlot_collapse_to_free (pg : Pure.GroupDesc) (pidx cgid parentReq poff : Nat)
    (hfit : 16 * poff + parentReq + 4 ≤ pg.stride) (h64 : pg.stride ≤ 2 ^ 64) :
    (SlotAt pg pidx (.nestedGroup cgid parentReq poff) ∗
     X86.ptsToUninit (pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff)) parentReq) ⊢
    |==> SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) := by
  let slot := pg.slotAddr pidx
  let slotEnd := pg.slotEndAddr pidx
  let remSlack := (pg.stride - Pure.IB) - (Pure.UNIT * poff + parentReq)
  let pEnd := slot + BitVec.ofNat 64 (Pure.UNIT * poff + parentReq)
  have hEndEq : slotEnd = pEnd + BitVec.ofNat 64 remSlack := by
    dsimp only [slotEnd, pEnd, slot, remSlack]
    unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT Pure.IB
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hSuf := activeSlotSuffixSep_to_uninit pEnd slotEnd remSlack hEndEq (by
    dsimp only [remSlack]; unfold Pure.IB Pure.UNIT; omega)
  have hJoinPaySuf : (X86.ptsToUninit (slot + BitVec.ofNat 64 (Pure.UNIT * poff)) parentReq ∗
      X86.ptsToUninit pEnd remSlack) =
      X86.ptsToUninit (slot + BitVec.ofNat 64 (Pure.UNIT * poff)) (parentReq + remSlack) := by
    have hPe : (slot + BitVec.ofNat 64 (Pure.UNIT * poff)) + BitVec.ofNat 64 parentReq = pEnd := by
      dsimp only [pEnd]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← hPe, ← X86.ptsToUninit_add (by dsimp only [remSlack]; unfold Pure.IB Pure.UNIT; omega)]
  unfold SlotAt nestedSlotPrefixSep nestedCollapsedHdr3
  dsimp only
  by_cases hOff0 : poff = 0
  · subst hOff0
    simp only [beq_self_eq_true, ↓reduceIte, Pure.UNIT, Nat.mul_zero, Nat.add_zero,
      BitVec.add_zero]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (activeSlotSuffixSep pEnd slotEnd remSlack ∗
           (X86.ptsTo (slot - 4#64) .full ([0#8, BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ++
              AsmCore.leBytes16 (BitVec.ofNat 16 (pidx * (pg.stride / 16)))) ∗
            X86.ptsToUninit slot parentReq))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hSuf) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    have hSum : parentReq + remSlack = pg.stride - 4 := by
      dsimp only [remSlack]; unfold Pure.IB Pure.UNIT; omega
    have hJ : (X86.ptsToUninit slot parentReq ∗ X86.ptsToUninit pEnd remSlack) =
        X86.ptsToUninit slot (pg.stride - 4) := by
      simpa [Pure.UNIT, hSum] using hJoinPaySuf
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (slot - 4#64) .full ([0#8, BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ++
              AsmCore.leBytes16 (BitVec.ofNat 16 (pidx * (pg.stride / 16)))) ∗
           (X86.ptsToUninit slot parentReq ∗ X86.ptsToUninit pEnd remSlack))) ?_
    rw [hJ]; exact X86.Entails.rfl
  · have hOffF : (poff == 0) = false := beq_false_of_ne hOff0
    simp only [hOffF, Bool.false_eq_true, ↓reduceIte]
    let p := slot + BitVec.ofNat 64 (Pure.UNIT * poff)
    let nestedHdr := [0#8, (BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8] ++
      AsmCore.leBytes16 (BitVec.ofNat 16 (pidx * (pg.stride / 16) + poff))
    have hHdrLen : nestedHdr.length = 4 := by simp [nestedHdr, AsmCore.leBytes16]
    have hHdrUn : X86.ptsTo (p - 4#64) .full nestedHdr ⊢ |==> X86.ptsToUninit (p - 4#64) 4 := by
      simpa [hHdrLen] using X86.ptsTo_to_uninit (p - 4#64) nestedHdr
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (p - 4#64) .full nestedHdr ∗ activeSlotSuffixSep pEnd slotEnd remSlack) ∗
           (X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 poff)) ∗
            X86.ptsToUninit slot (Pure.UNIT * poff - 4) ∗
            X86.ptsToUninit p parentReq))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (bupd_both hHdrUn hSuf)) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    have hPreJoin : (X86.ptsToUninit slot (Pure.UNIT * poff - 4) ∗ X86.ptsToUninit (p - 4#64) 4) =
        X86.ptsToUninit slot (Pure.UNIT * poff) := by
      have hPa : slot + BitVec.ofNat 64 (Pure.UNIT * poff - 4) = p - 4#64 := by
        dsimp only [p]; unfold Pure.UNIT
        have hr : 16 * poff = (16 * poff - 4) + 4 := by omega
        conv => rhs; arg 1; arg 2; rw [hr]
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]; bv_omega
      rw [← hPa, ← X86.ptsToUninit_add (by unfold Pure.UNIT; omega),
          show (Pure.UNIT * poff - 4) + 4 = Pure.UNIT * poff by unfold Pure.UNIT; omega]
    have hAllUn : (X86.ptsToUninit slot (Pure.UNIT * poff) ∗
        X86.ptsToUninit p (parentReq + remSlack)) = X86.ptsToUninit slot (pg.stride - 4) := by
      rw [← X86.ptsToUninit_add (by dsimp only [remSlack]; unfold Pure.UNIT Pure.IB; omega),
          show Pure.UNIT * poff + (parentReq + remSlack) = pg.stride - 4 by
            dsimp only [remSlack]; unfold Pure.UNIT Pure.IB; omega]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 poff)) ∗
           ((X86.ptsToUninit slot (Pure.UNIT * poff - 4) ∗ X86.ptsToUninit (p - 4#64) 4) ∗
            (X86.ptsToUninit p parentReq ∗ X86.ptsToUninit pEnd remSlack)))) ?_
    rw [hPreJoin, hJoinPaySuf, hAllUn]
    exact X86.Entails.rfl

/-! ## 3. `MetaSlot` Field Focus & `sepList` Congruence Helpers -/

public theorem sepList_congr {α : Type} {P : α → X86.SepProp} {xs ys : List α}
    (hlen : xs.length = ys.length)
    (hElem : ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), P (xs[i]'h1) = P (ys[i]'h2)) :
    sepList P xs = sepList P ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x tl ih =>
    cases ys with
    | nil => simp at hlen
    | cons y tl' =>
      simp only [sepList_cons]
      have h0 : P x = P y := by simpa using hElem 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      rw [h0, ih (Nat.succ.inj hlen) (fun i h1 h2 =>
        hElem (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))]

/-- Focus `prev` (`+0`) and `next` (`+8`) inside `MetaSlot g`. -/
public theorem metaSlot_focus_links (g : Pure.GroupDesc) :
    ∃ F : X86.SepProp,
      MetaSlot g =
        (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta) ∗
         X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ F) ∧
      ∀ (p' n' : BitVec 64),
        (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 p') ∗
         X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 n') ∗ F) =
          MetaSlot { g with prevMeta := p', nextMeta := n' } := by
  refine ⟨X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
    X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
    X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
    X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
      (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages), ?_, fun p' n' => ?_⟩
  · unfold MetaSlot X86.ptsToU64
    have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by simp [Pure.META_OFF_PREV]
    have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
    rw [h0, h8]
  · unfold MetaSlot X86.ptsToU64
    have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by simp [Pure.META_OFF_PREV]
    have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
    rw [h0, h8]

/-- Focus `availMask` (`+24`) and `freedMask` (`+28`) inside `MetaSlot g`. -/
public theorem metaSlot_focus_masks (g : Pure.GroupDesc) :
    ∃ F : X86.SepProp,
      MetaSlot g =
        (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
         X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ F) ∧
      ∀ (a' f' : BitVec 32),
        (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 a') ∗
         X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 f') ∗ F) =
          MetaSlot { g with availMask := a', freedMask := f' } := by
  refine ⟨X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
    X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
    X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
    X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
      (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages), ?_, fun a' f' => ?_⟩
  · unfold MetaSlot X86.ptsToU32
    have h24 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = g.metaAddr + 24#64 := rfl
    have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
    rw [h24, h28]; sep_perm
  · unfold MetaSlot X86.ptsToU32
    have h24 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = g.metaAddr + 24#64 := rfl
    have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
    rw [h24, h28]; sep_perm

/-! ## 4. Strengthened Induction Postcondition & `X86VaBounds` Preservation -/

/-- Strengthened `nontrivial_free` postcondition tracking that any meta address outside
    `st1.freeMetaRing` and `st1.groups` remains outside `st'.freeMetaRing` and `st'.groups`
    (needed across the recursive nested-group call so the caller's own `g.metaAddr` can be
    pushed onto `freeMetaRing` via `Pure.pushFreeMeta_inv`). -/
@[expose] public def nfPostStrong (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos : Nat)
    (rets : List ProofLib.V4.Val) : X86.SepProp :=
  match rets with
  | [.int .w64 miBase, .int .w64 miLen] =>
    ∃ₛ (st' : Pure.MallocngState),
      ⌜st'.allocTable = st1.allocTable ∧
        st'.metaAreas = st1.metaAreas ∧
        st'.availMetaAreas = st1.availMetaAreas ∧
        st'.availMetaAreaBrk = st1.availMetaAreaBrk ∧
        st'.brkStart = st1.brkStart ∧
        (st'.groups.map Pure.GroupDesc.physBytes).sum + miLen.toNat ≤
          (st1.groups.map Pure.GroupDesc.physBytes).sum ∧
        (∀ hg1 : gPos < st1.groups.length, (st1.groups[gPos]'hg1).sc = Pure.MMAP_SC →
          miLen.toNat = (st1.groups[gPos]'hg1).physBytes) ∧
        (∀ m : BitVec 64, m ∉ st1.freeMetaRing → m ∉ st1.groups.map Pure.GroupDesc.metaAddr →
          m ∉ st'.freeMetaRing ∧ m ∉ st'.groups.map Pure.GroupDesc.metaAddr)⌝ ∗
      (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
       sepList MetaSlot st'.groups ∗
       sepList (GroupAt x86VmResources vg) st'.groups ∗
       sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
       FreeMetaRingSep st'.freeMetaRing ∗
       X86.brkOwn st'.brkStart st'.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail) ∗
      (if miLen == 0#64 then X86.emp
       else
         ∃ₛ (Preg : X86.SepProp),
           ⌜X86.MunmapRegion Preg miBase miLen.toNat miLen.toNat ∧
            0 < miLen.toNat ∧
            miBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
            miLen.toNat % AsmCore.PAGE_SIZE = 0 ∧
            miBase.toNat + miLen.toNat ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
           Preg ∗ X86.mappedPageRange (miBase.toNat / AsmCore.PAGE_SIZE) (miLen.toNat / AsmCore.PAGE_SIZE) ∗
           X86.vmaTokenAt vg miBase miLen.toNat)
  | _ => ⌜False⌝

public theorem nfPostStrong_to_nfPost (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos : Nat)
    (rets : List ProofLib.V4.Val) :
    nfPostStrong vg pl physAvail slotsAvail st1 gPos rets ⊢
      nfPost vg pl physAvail slotsAvail st1 gPos rets := by
  unfold nfPostStrong nfPost
  cases rets with
  | nil => exact X86.Entails.rfl
  | cons r0 rs =>
    cases r0 with
    | int w0 b0 =>
      cases w0 with
      | w64 =>
        cases rs with
        | nil => exact X86.Entails.rfl
        | cons r1 rs1 =>
          cases r1 with
          | int w1 b1 =>
            cases w1 with
            | w64 =>
              cases rs1 with
              | nil =>
                refine X86.sepExists_elim fun st' => ?_
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ => ?_
                exact X86.pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ X86.Entails.rfl
              | cons _ _ => exact X86.Entails.rfl
            | _ => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl
      | _ => exact X86.Entails.rfl
    | _ => exact X86.Entails.rfl

/-- Strengthened open-step induction postcondition for `nontrivial_free` combining
    `NontrivialFreeCallPost` + exact `unmapPages * 4096` return length with the meta-freshness
    clause needed across recursive nested-group collapses. -/
@[expose] public def nfPostStepStrong (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st1.groups.length) (rets : List ProofLib.V4.Val) : X86.SepProp :=
  match rets with
  | [.int .w64 miBase, .int .w64 miLen] =>
    ∃ₛ (st' : Pure.MallocngState),
      ⌜(∃ unmapPages : Nat,
          miLen = BitVec.ofNat 64 (unmapPages * 4096) ∧
          unmapPages * 4096 < 2 ^ 64 ∧
          NontrivialFreeCallPost st1 (st1.groups[gPos]'hgPos) st' unmapPages) ∧
        (∀ m : BitVec 64, m ∉ st1.freeMetaRing → m ∉ st1.groups.map Pure.GroupDesc.metaAddr →
          m ∉ st'.freeMetaRing ∧ m ∉ st'.groups.map Pure.GroupDesc.metaAddr)⌝ ∗
      (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
       sepList MetaSlot st'.groups ∗
       sepList (GroupAt x86VmResources vg) st'.groups ∗
       sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
       FreeMetaRingSep st'.freeMetaRing ∗
       X86.brkOwn st'.brkStart st'.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail) ∗
      (if miLen == 0#64 then X86.emp
       else
         ∃ₛ (Preg : X86.SepProp),
           ⌜X86.MunmapRegion Preg miBase miLen.toNat miLen.toNat ∧
            0 < miLen.toNat ∧
            miBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
            miLen.toNat % AsmCore.PAGE_SIZE = 0 ∧
            miBase.toNat + miLen.toNat ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
           Preg ∗ X86.mappedPageRange (miBase.toNat / AsmCore.PAGE_SIZE) (miLen.toNat / AsmCore.PAGE_SIZE) ∗
           X86.vmaTokenAt vg miBase miLen.toNat)
  | _ => ⌜False⌝

public theorem nfPostStepStrong_to_nfPostStep (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st1.groups.length) (rets : List ProofLib.V4.Val) :
    nfPostStepStrong vg pl physAvail slotsAvail st1 gPos hgPos rets ⊢
      nfPostStep vg pl physAvail slotsAvail st1 gPos hgPos rets := by
  unfold nfPostStepStrong nfPostStep nontrivialFreeOpenStepFnSpec nontrivialFreeGenFnSpec
  cases rets with
  | nil => exact X86.Entails.rfl
  | cons r0 rs =>
    cases r0 with
    | int w0 b0 =>
      cases w0 with
      | w64 =>
        cases rs with
        | nil => exact X86.Entails.rfl
        | cons r1 rs1 =>
          cases r1 with
          | int w1 b1 =>
            cases w1 with
            | w64 =>
              cases rs1 with
              | nil =>
                refine X86.sepExists_elim fun st' => ?_
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                refine X86.pure_sepConj_elim_left fun ⟨hStep, _⟩ => ?_
                exact X86.pure_sepConj_intro_left hStep X86.Entails.rfl
              | cons _ _ => exact X86.Entails.rfl
            | _ => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl
      | _ => exact X86.Entails.rfl
    | _ => exact X86.Entails.rfl

public theorem nfPostStepStrong_to_nfPostStrong (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st1.groups.length) (rets : List ProofLib.V4.Val) :
    nfPostStepStrong vg pl physAvail slotsAvail st1 gPos hgPos rets ⊢
      nfPostStrong vg pl physAvail slotsAvail st1 gPos rets := by
  unfold nfPostStepStrong nfPostStrong
  cases rets with
  | nil => exact X86.Entails.rfl
  | cons r0 rs =>
    cases r0 with
    | int w0 b0 =>
      cases w0 with
      | w64 =>
        cases rs with
        | nil => exact X86.Entails.rfl
        | cons r1 rs1 =>
          cases r1 with
          | int w1 b1 =>
            cases w1 with
            | w64 =>
              cases rs1 with
              | nil =>
                refine X86.sepExists_elim fun st' => ?_
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                refine X86.pure_sepConj_elim_left fun ⟨⟨unmapPages, hMiEq, hMiLt, hCall⟩, hFresh⟩ => ?_
                have hMiNat : b1.toNat = unmapPages * 4096 := by
                  rw [hMiEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMiLt]
                refine X86.pure_sepConj_intro_left
                  ⟨hCall.allocTable_eq, hCall.metaAreas_eq, hCall.availMetaAreas_eq,
                   hCall.availMetaAreaBrk_eq, hCall.brkStart_eq,
                   by rw [hMiNat]; exact Nat.le_of_eq hCall.phys_sum,
                   fun hg1 hsc63 => by
                     rw [hMiNat, (hCall.mmap_unmap hsc63).1]; rfl,
                   hFresh⟩ X86.Entails.rfl
              | cons _ _ => exact X86.Entails.rfl
            | _ => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl
      | _ => exact X86.Entails.rfl
    | _ => exact X86.Entails.rfl

public theorem nfPostStepStrong_to_nfPost (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st1.groups.length) (rets : List ProofLib.V4.Val) :
    nfPostStepStrong vg pl physAvail slotsAvail st1 gPos hgPos rets ⊢
      nfPost vg pl physAvail slotsAvail st1 gPos rets :=
  X86.Entails.trans (nfPostStepStrong_to_nfPostStrong vg pl physAvail slotsAvail st1 gPos hgPos rets)
    (nfPostStrong_to_nfPost vg pl physAvail slotsAvail st1 gPos rets)

public theorem x86VaBounds_of_same_va {st st' : Pure.MallocngState} (hVa : X86VaBounds st)
    (hMa : st'.metaAreas = st.metaAreas) (hBrkC : st'.brkCur = st.brkCur)
    (hGrps : ∀ g' ∈ st'.groups, ∃ g ∈ st.groups,
      g'.metaAddr = g.metaAddr ∧ g'.groupAddr = g.groupAddr ∧
      g'.mapPages = g.mapPages ∧ g'.lastIdx = g.lastIdx ∧ g'.sc = g.sc) :
    X86VaBounds st' := by
  refine ⟨by rw [hMa]; exact hVa.1, fun g' hg' => ?_, by rw [hBrkC]; exact hVa.2.2⟩
  obtain ⟨g, hg, hma, ha, hm, hl, hsc⟩ := hGrps g' hg'
  have h := hVa.2.1 g hg
  have hp : g'.physBytes = g.physBytes := by simp [Pure.GroupDesc.physBytes, hm]
  have hs : g'.stride = g.stride := by simp [Pure.GroupDesc.stride, Pure.groupStride, hl, hm, hsc]
  refine ⟨by rw [hma]; exact h.1, ?_⟩
  rw [ha, hm, hp, hl, hs]; exact h.2

public theorem x86VaBounds_markVacatedSlotFreed {st : Pure.MallocngState} {gPos idx : Nat}
    (hVa : X86VaBounds st) :
    X86VaBounds (Pure.markVacatedSlotFreedState st gPos idx) := by
  unfold Pure.markVacatedSlotFreedState
  cases hget : st.groups[gPos]? with
  | none => exact hVa
  | some g =>
    refine x86VaBounds_of_same_va hVa rfl rfl fun g' hg' => ?_
    rcases List.mem_iff_getElem.mp hg' with ⟨k, hk, rfl⟩
    rw [List.length_set] at hk
    by_cases hkg : k = gPos
    · subst hkg
      have hgMem : g ∈ st.groups := List.mem_of_getElem? hget
      exact ⟨g, hgMem, by simp, by simp, by simp, by simp, by simp⟩
    · exact ⟨st.groups[k]'hk, List.getElem_mem hk,
        by simp [List.getElem_set_ne (Ne.symm hkg)], by simp [List.getElem_set_ne (Ne.symm hkg)],
        by simp [List.getElem_set_ne (Ne.symm hkg)], by simp [List.getElem_set_ne (Ne.symm hkg)],
        by simp [List.getElem_set_ne (Ne.symm hkg)]⟩

public theorem x86VaBounds_enqueueVacatedGroup {st : Pure.MallocngState} {gPos idx : Nat}
    (hVa : X86VaBounds st) :
    X86VaBounds (Pure.enqueueVacatedGroupState st gPos idx) := by
  unfold Pure.enqueueVacatedGroupState
  cases st.groups[gPos]? with
  | none => exact hVa
  | some g =>
    refine x86VaBounds_of_same_va hVa rfl rfl fun g' hg' => ?_
    rcases List.mem_map.mp hg' with ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · unfold Pure.enqueueGroupMap
      split
      · simp
      · split <;> simp

public theorem x86VaBounds_unlinkAndEraseMmapGroup {st : Pure.MallocngState} {gPos : Nat}
    {optRIdx : Option Nat} {usage' : List (BitVec 64)} (hVa : X86VaBounds st) :
    X86VaBounds (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage') := by
  unfold Pure.unlinkAndEraseMmapGroupState
  cases st.groups[gPos]? with
  | none => exact hVa
  | some g =>
    cases optRIdx with
    | none =>
      refine x86VaBounds_of_same_va hVa rfl rfl fun g' hg' => ?_
      exact ⟨g', (Pure.eraseAt_sublist st.groups gPos).subset hg', rfl, rfl, rfl, rfl, rfl⟩
    | some rIdx =>
      refine x86VaBounds_of_same_va hVa rfl rfl fun g' hg' => ?_
      rcases List.mem_map.mp hg' with ⟨x, hx, rfl⟩
      refine ⟨x, (Pure.eraseAt_sublist st.groups gPos).subset hx, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · unfold Pure.dequeueGroupMap
        split
        · simp
        · split <;> simp

public theorem x86VaBounds_unlinkAndEraseNestedGroup {st : Pure.MallocngState}
    {gPos pPos pidx : Nat} {phdr3 : BitVec 8 × BitVec 16} {optRIdx : Option Nat}
    {usage' : List (BitVec 64)} (hVa : X86VaBounds st) :
    X86VaBounds (Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage') := by
  unfold Pure.unlinkAndEraseNestedGroupState
  cases h1 : st.groups[gPos]? with
  | none => exact hVa
  | some g =>
    cases h2 : st.groups[pPos]? with
    | none => exact hVa
    | some pg =>
      have hSetMem : ∀ x ∈ Pure.eraseAt (st.groups.set pPos
          { pg with slots := pg.slots.set pidx (.free (some phdr3)) }) gPos,
          ∃ y ∈ st.groups, x.metaAddr = y.metaAddr ∧ x.groupAddr = y.groupAddr ∧
            x.mapPages = y.mapPages ∧ x.lastIdx = y.lastIdx ∧ x.sc = y.sc := by
        intro x hx
        have hxSet := (Pure.eraseAt_sublist _ gPos).subset hx
        rcases List.mem_iff_getElem.mp hxSet with ⟨k, hk, rfl⟩
        rw [List.length_set] at hk
        by_cases hkp : k = pPos
        · subst hkp
          exact ⟨pg, List.mem_of_getElem? h2, by simp, by simp, by simp, by simp, by simp⟩
        · exact ⟨st.groups[k]'hk, List.getElem_mem hk,
            by simp [List.getElem_set_ne (Ne.symm hkp)], by simp [List.getElem_set_ne (Ne.symm hkp)],
            by simp [List.getElem_set_ne (Ne.symm hkp)], by simp [List.getElem_set_ne (Ne.symm hkp)],
            by simp [List.getElem_set_ne (Ne.symm hkp)]⟩
      cases optRIdx with
      | none =>
        refine x86VaBounds_of_same_va hVa rfl rfl fun g' hg' => hSetMem g' hg'
      | some rIdx =>
        refine x86VaBounds_of_same_va hVa rfl rfl fun g' hg' => ?_
        rcases List.mem_map.mp hg' with ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hma, ha, hm, hl, hsc⟩ := hSetMem x hx
        refine ⟨y, hy, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · unfold Pure.dequeueGroupMap
          split
          · first | exact hma | exact ha | exact hm | exact hl | exact hsc
          · split <;> first | exact hma | exact ha | exact hm | exact hl | exact hsc

public theorem x86VaBounds_activateNewHead {st : Pure.MallocngState} {hPos : Nat}
    {hhPos : hPos < st.groups.length} (hVa : X86VaBounds st) :
    let hg := st.groups[hPos]'hhPos
    let mask := Pure.fullSlotMask32 hg.activeIdx
    X86VaBounds { st with groups := st.groups.set hPos { hg with
      availMask := hg.freedMask &&& mask
      freedMask := hg.freedMask &&& ~~~mask } } := by
  intro hg mask
  refine x86VaBounds_of_same_va hVa rfl rfl fun g' hg' => ?_
  rcases List.mem_iff_getElem.mp hg' with ⟨k, hk, rfl⟩
  rw [List.length_set] at hk
  by_cases hkh : k = hPos
  · subst hkh
    exact ⟨hg, List.getElem_mem hhPos, by simp [hg], by simp [hg], by simp [hg], by simp [hg], by simp [hg]⟩
  · exact ⟨st.groups[k]'hk, List.getElem_mem hk,
      by simp [List.getElem_set_ne (Ne.symm hkh)], by simp [List.getElem_set_ne (Ne.symm hkh)],
      by simp [List.getElem_set_ne (Ne.symm hkh)], by simp [List.getElem_set_ne (Ne.symm hkh)],
      by simp [List.getElem_set_ne (Ne.symm hkh)]⟩

public theorem x86VaBounds_updateCounters {st : Pure.MallocngState}
    {usage' : List (BitVec 64)} {unmapSeq' : List (BitVec 8)} {seq' : BitVec 8}
    (hVa : X86VaBounds st) :
    X86VaBounds { st with usageByClass := usage', unmapSeq := unmapSeq', seq := seq' } :=
  x86VaBounds_of_same_va hVa rfl rfl (fun g hg => ⟨g, hg, rfl, rfl, rfl, rfl, rfl⟩)

/-- `sepList (GroupAt x86VmResources vg)` is invariant under `Pure.enqueueGroupMap` (which only
    touches `prevMeta`, `nextMeta`, and `freedMask`). -/
public theorem sepList_groupAt_enqueue_eq (vg : VaGranularity) (gs : List Pure.GroupDesc)
    (gidNew idx : Nat) (ring' : List Nat) (ringAddrs' : List (BitVec 64)) :
    sepList (GroupAt x86VmResources vg) (gs.map (Pure.enqueueGroupMap gidNew idx ring' ringAddrs')) =
      sepList (GroupAt x86VmResources vg) gs := by
  refine sepList_congr (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map]
  unfold Pure.enqueueGroupMap
  split
  · unfold GroupAt; rfl
  · split
    · unfold GroupAt; rfl
    · rfl

/-- `sepList (GroupAt x86VmResources vg)` is invariant under `Pure.dequeueGroupMap` (which only
    touches `prevMeta` and `nextMeta`). -/
public theorem sepList_groupAt_dequeue_eq (vg : VaGranularity) (gs : List Pure.GroupDesc)
    (gid0 : Nat) (restAddrs : List (BitVec 64)) (rest : List Nat) :
    sepList (GroupAt x86VmResources vg) (gs.map (Pure.dequeueGroupMap gid0 restAddrs rest)) =
      sepList (GroupAt x86VmResources vg) gs := by
  refine sepList_congr (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map]
  unfold Pure.dequeueGroupMap
  split
  · unfold GroupAt; rfl
  · split
    · unfold GroupAt; rfl
    · rfl

/-! ## 5. Vacated-State Ring Facts & Enqueue/Unlink Spatial Witnesses -/

/-- Bundled pure ring facts extracted from `Pure.VacatedSlotState st gPos idx`. -/
public structure VacatedRingFacts (st : Pure.MallocngState) (gPos idx : Nat) (hgPos : gPos < st.groups.length) : Prop where
  hgid_nd : (st.groups.map Pure.GroupDesc.groupId).Nodup
  hmeta_nd : (st.groups.map Pure.GroupDesc.metaAddr).Nodup
  hinit1 : st.initDone = 1
  hrings_len : st.activeRings.length = 48
  husage_len : st.usageByClass.length = 48
  hunmap_len : st.unmapSeq.length = 32
  hbounces_len : st.bounces.length = 32
  hfmr_nz : ∀ m ∈ st.freeMetaRing, m ≠ 0#64
  hlast32 : (st.groups[gPos]'hgPos).lastIdx < 32
  hidx_le : idx ≤ (st.groups[gPos]'hgPos).lastIdx
  hidx32 : idx < 32
  hslots_len : (st.groups[gPos]'hgPos).slots.length = (st.groups[gPos]'hgPos).lastIdx + 1
  hav_false : (st.groups[gPos]'hgPos).availMask.getLsbD idx = false
  hfm_false : (st.groups[gPos]'hgPos).freedMask.getLsbD idx = false
  hsc_cases : (st.groups[gPos]'hgPos).sc < 48 ∨ (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC
  hstride_ge : (st.groups[gPos]'hgPos).sc < 48 →
    ((st.groups[gPos]'hgPos).lastIdx ≠ 0 ∨ (st.groups[gPos]'hgPos).mapPages = 0) →
    Pure.sizeClassStride (st.groups[gPos]'hgPos).sc ≤ (st.groups[gPos]'hgPos).stride
  hstride_lt31 : (st.groups[gPos]'hgPos).sc < 48 → (st.groups[gPos]'hgPos).stride < 2 ^ 31
  hmmap_shape : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
    (st.groups[gPos]'hgPos).lastIdx = 0 ∧ idx = 0 ∧ (st.groups[gPos]'hgPos).availMask = 0#32 ∧
    (st.groups[gPos]'hgPos).freedMask = 0#32 ∧ (st.groups[gPos]'hgPos).freeable = true ∧
    (st.groups[gPos]'hgPos).prevMeta = 0#64 ∧ (st.groups[gPos]'hgPos).nextMeta = 0#64 ∧
    0 < (st.groups[gPos]'hgPos).mapPages ∧ (st.groups[gPos]'hgPos).parentSlot = none
  hmask_ne0_in_ring : (st.groups[gPos]'hgPos).sc < 48 →
    ((st.groups[gPos]'hgPos).availMask ||| (st.groups[gPos]'hgPos).freedMask) ≠ 0#32 →
    ∀ hsc : (st.groups[gPos]'hgPos).sc < st.activeRings.length,
      (st.groups[gPos]'hgPos).groupId ∈ st.activeRings[(st.groups[gPos]'hgPos).sc]'hsc
  hzero_not_head_not_in_ring : (st.groups[gPos]'hgPos).sc < 48 →
    (st.groups[gPos]'hgPos).availMask = 0#32 → (st.groups[gPos]'hgPos).freedMask = 0#32 →
    activeRingHead st (st.groups[gPos]'hgPos).sc ≠ (st.groups[gPos]'hgPos).metaAddr →
    (st.groups[gPos]'hgPos).prevMeta = 0#64 ∧ (st.groups[gPos]'hgPos).nextMeta = 0#64 ∧
    ∀ hsc : (st.groups[gPos]'hgPos).sc < st.activeRings.length,
      (st.groups[gPos]'hgPos).groupId ∉ st.activeRings[(st.groups[gPos]'hgPos).sc]'hsc
  hhead_in_ring : (st.groups[gPos]'hgPos).sc < 48 →
    activeRingHead st (st.groups[gPos]'hgPos).sc = (st.groups[gPos]'hgPos).metaAddr →
    ∀ hsc : (st.groups[gPos]'hgPos).sc < st.activeRings.length,
      (st.groups[gPos]'hgPos).groupId ∈ st.activeRings[(st.groups[gPos]'hgPos).sc]'hsc
  hring_inv : ∀ (sc : Nat) (hsc : sc < st.activeRings.length),
    let ring := st.activeRings[sc]'hsc
    ring.Nodup ∧
    (∀ gid ∈ ring, ∃ k, ∃ hk : k < st.groups.length, (st.groups[k]'hk).groupId = gid ∧ (st.groups[k]'hk).sc = sc) ∧
    (∀ gid ∈ ring.drop 1, ∀ (k : Nat) (hk : k < st.groups.length), (st.groups[k]'hk).groupId = gid →
      (st.groups[k]'hk).availMask = 0#32 ∧ (st.groups[k]'hk).freedMask ≠ 0#32) ∧
    (∀ (i : Nat) (hi : i < ring.length), ∀ (k : Nat) (hk : k < st.groups.length),
      (st.groups[k]'hk).groupId = ring[i]'hi →
      let ringAddrs := ring.map fun gid =>
        match st.groups.find? (fun x => x.groupId == gid) with
        | some x => x.metaAddr | none => 0#64
      (st.groups[k]'hk).prevMeta = Pure.ringPrev ringAddrs i ∧
      (st.groups[k]'hk).nextMeta = Pure.ringNext ringAddrs i)

public theorem extract_vacatedRingFacts {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) :
    VacatedRingFacts st gPos idx hvac.1 := by
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  let g := st.groups[gPos]'hgPos
  let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : Pure.withDummyUserAlloc st gPos idx req off =
      { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 } := by
    simp [Pure.withDummyUserAlloc, hgPos, g, gw]
  rw [hwd] at hinv_w
  obtain ⟨h_init_le, _, _, _, h_usage, h_unmap, h_bounces, h_active, h_init0, _, _, _, _, _, _, _, _, _, _, _, _,
    _, h23, h24, h25, _, h27, _, h29, ⟨_, h30b⟩, _, ⟨_, _, _, h32_str⟩⟩ := hinv_w
  dsimp only at h_init_le h_usage h_unmap h_bounces h_active h_init0 h23 h24 h25 h27 h29 h30b h32_str
  have h_init1 : st.initDone = 1 := by
    by_cases h0 : st.initDone = 0
    · exfalso
      have hge := (h_init0 h0).2.2.2.2.2.1
      have hlen : (st.groups.set gPos gw).length = 0 := by simp [hge]
      rw [List.length_set] at hlen; exact absurd hlen (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgPos))
    · omega
  have hgid_nd : (st.groups.map Pure.GroupDesc.groupId).Nodup := by
    rwa [Pure.map_set_eq_of_eq Pure.GroupDesc.groupId st.groups gPos hgPos gw rfl] at h24
  have hmeta_nd : (st.groups.map Pure.GroupDesc.metaAddr).Nodup := by
    rwa [Pure.map_set_eq_of_eq Pure.GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at h25
  have hgw_mem : gw ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)
  have hgw_wf := h27 gw hgw_mem
  have hgw_str := h32_str gw hgw_mem
  obtain ⟨_, hg_meta_nz, _, _, _, hlast32, _, hfb, hsc_cases, hm63, _, _, _, _, _, _,
    hslots_len_w, _, _, hav_lt, hfm_lt, _, _, hmasks_all⟩ := hgw_wf
  dsimp only [gw] at hg_meta_nz hlast32 hfb hsc_cases hm63 hslots_len_w hav_lt hfm_lt
  have hslots_len : g.slots.length = g.lastIdx + 1 := by simpa using hslots_len_w
  have hidx_le : idx ≤ g.lastIdx := by
    have hidx' : idx < g.slots.length := hidx
    omega
  have hidx32 : idx < 32 := by omega
  have hgw_sl : gw.slots[idx]'(by simp [gw]; omega) = .userAlloc st.nextAllocId req off := by
    simp [gw, List.getElem_set_self]
  have hmasks_idx := hmasks_all idx (by simp [gw]; omega)
  rw [hgw_sl] at hmasks_idx
  dsimp only [gw] at hmasks_idx
  have hbit_f : ((g.availMask ||| g.freedMask).getLsbD idx || decide (g.activeIdx < idx)) = false := hmasks_idx.1
  have hav_f : g.availMask.getLsbD idx = false := by
    have := (Bool.or_eq_false_iff.mp hbit_f).1
    rw [BitVec.getLsbD_or] at this
    exact (Bool.or_eq_false_iff.mp this).1
  have hfm_f : g.freedMask.getLsbD idx = false := by
    have := (Bool.or_eq_false_iff.mp hbit_f).1
    rw [BitVec.getLsbD_or] at this
    exact (Bool.or_eq_false_iff.mp this).2
  have hfind_set : ∀ gid,
      (match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with
       | some x => x.metaAddr | none => 0#64) =
      (match st.groups.find? (fun x => x.groupId == gid) with
       | some x => x.metaAddr | none => 0#64) :=
    Pure.find_set_metaAddr_pub st.groups gPos hgPos gw rfl rfl
  have hring_inv : ∀ (sc : Nat) (hsc : sc < st.activeRings.length),
      let ring := st.activeRings[sc]'hsc
      ring.Nodup ∧
      (∀ gid ∈ ring, ∃ k, ∃ hk : k < st.groups.length, (st.groups[k]'hk).groupId = gid ∧ (st.groups[k]'hk).sc = sc) ∧
      (∀ gid ∈ ring.drop 1, ∀ (k : Nat) (hk : k < st.groups.length), (st.groups[k]'hk).groupId = gid →
        (st.groups[k]'hk).availMask = 0#32 ∧ (st.groups[k]'hk).freedMask ≠ 0#32) ∧
      (∀ (i : Nat) (hi : i < ring.length), ∀ (k : Nat) (hk : k < st.groups.length),
        (st.groups[k]'hk).groupId = ring[i]'hi →
        let ringAddrs := ring.map fun gid =>
          match st.groups.find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr | none => 0#64
        (st.groups[k]'hk).prevMeta = Pure.ringPrev ringAddrs i ∧
        (st.groups[k]'hk).nextMeta = Pure.ringNext ringAddrs i) := by
    intro sc hsc
    obtain ⟨rn1, rn2, rn3, rn4⟩ := h29 sc hsc
    refine ⟨rn1, fun gid hgid => ?_, fun gid hgid k hk hkid => ?_, fun i hi k hk hkid => ?_⟩
    · obtain ⟨x, hxMem, hxId, hxSc⟩ := rn2 gid hgid
      rcases List.mem_iff_getElem.mp hxMem with ⟨k, hk, rfl⟩
      rw [List.length_set] at hk
      by_cases hkg : k = gPos
      · subst k; simp [gw, g] at hxId hxSc; exact ⟨gPos, hgPos, hxId, hxSc⟩
      · rw [List.getElem_set_ne (Ne.symm hkg)] at hxId hxSc; exact ⟨k, hk, hxId, hxSc⟩
    · have hkMem : (st.groups.set gPos gw)[k]'(by simp [hk]) ∈ st.groups.set gPos gw := List.getElem_mem _
      by_cases hkg : k = gPos
      · subst k; simp only [List.getElem_set_self] at hkMem
        exact rn3 gid hgid gw hkMem hkid
      · rw [List.getElem_set_ne (Ne.symm hkg)] at hkMem
        exact rn3 gid hgid (st.groups[k]'hk) hkMem hkid
    · have hRA : (st.activeRings[sc]'hsc).map (fun gid =>
          match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr | none => 0#64) =
          (st.activeRings[sc]'hsc).map (fun gid =>
          match st.groups.find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr | none => 0#64) :=
        List.map_congr_left fun gid _ => hfind_set gid
      have hkMem : (st.groups.set gPos gw)[k]'(by simp [hk]) ∈ st.groups.set gPos gw := List.getElem_mem _
      by_cases hkg : k = gPos
      · subst k; simp only [List.getElem_set_self] at hkMem
        have h := rn4 i hi gw hkMem hkid
        dsimp only at h ⊢; rw [← hRA]; exact h
      · rw [List.getElem_set_ne (Ne.symm hkg)] at hkMem
        have h := rn4 i hi (st.groups[k]'hk) hkMem hkid
        dsimp only at h ⊢; rw [← hRA]; exact h
  have hfind_get : ∀ (k : Nat) (hk : k < st.groups.length),
      st.groups.find? (fun x => x.groupId == (st.groups[k]'hk).groupId) = some (st.groups[k]'hk) := by
    intro k hk
    cases hf : st.groups.find? (fun x => x.groupId == (st.groups[k]'hk).groupId) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf (st.groups[k]'hk) (List.getElem_mem hk)
      simp at this
    | some x =>
      have hxMem : x ∈ st.groups := List.mem_of_find?_eq_some hf
      have hxEq : x.groupId = (st.groups[k]'hk).groupId := by
        have hs := List.find?_some hf; exact beq_iff_eq.mp hs
      rcases List.mem_iff_getElem.mp hxMem with ⟨j, hj, rfl⟩
      have hjk : j = k := Classical.byContradiction fun hne => by
        have hpw := List.pairwise_iff_getElem.mp hgid_nd
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hpw j k (by simp [hj]) (by simp [hk]) hlt (by simp [hxEq])
        · exact hpw k j (by simp [hk]) (by simp [hj]) hgt (by simp [hxEq])
      subst hjk; rfl
  refine ⟨hgid_nd, hmeta_nd, h_init1, h_active, h_usage, h_unmap, h_bounces, fun m hm => (h23 m hm).1,
    hlast32, hidx_le, hidx32, hslots_len, hav_f, hfm_f, hsc_cases, ?_, ?_, ?_, ?_, ?_, ?_, hring_inv⟩
  · intro hsc48 hor
    have hEq := Pure.groupStride_multi_slot hsc48 hor
    dsimp only [Pure.GroupDesc.stride]; rw [hEq]; exact Nat.le_refl _
  · intro hsc48; exact hgw_str hsc48
  · intro hsc63
    have hm := hm63 hsc63
    have hnot := h30b gw hgw_mem (Or.inl (by dsimp only [gw]; rw [hsc63]; unfold Pure.MMAP_SC; decide))
    have hav0 : g.availMask = 0#32 := by
      have h0 : g.availMask.toNat < 2 := by rw [hm.1] at hav_lt; exact hav_lt
      apply BitVec.eq_of_toNat_eq
      have : g.availMask.getLsbD 0 = false := by rw [show idx = 0 by omega] at hav_f; exact hav_f
      simp [BitVec.getLsbD, Nat.testBit_zero] at this
      change g.availMask.toNat = 0; omega
    have hfm0 : g.freedMask = 0#32 := by
      have h0 : g.freedMask.toNat < 2 := by rw [hm.1] at hfm_lt; exact hfm_lt
      apply BitVec.eq_of_toNat_eq
      have : g.freedMask.getLsbD 0 = false := by rw [show idx = 0 by omega] at hfm_f; exact hfm_f
      simp [BitVec.getLsbD, Nat.testBit_zero] at this
      change g.freedMask.toNat = 0; omega
    exact ⟨hm.1, by omega, hav0, hfm0, hfb, hnot.1, hnot.2.1, hm.2.1, hm.2.2⟩
  · intro hsc48 hne0 hsc
    exact Classical.byContradiction fun hnotin => by
      have hnot := h30b gw hgw_mem (Or.inr fun _ => hnotin)
      have ⟨ha, hf⟩ := hnot.2.2 hsc48
      dsimp only [gw] at ha hf
      rw [ha, hf] at hne0; exact hne0 rfl
  · intro hsc48 hav0 hfm0 hheadNe
    have hnotin : ∀ hsc : g.sc < st.activeRings.length, g.groupId ∉ st.activeRings[g.sc]'hsc := by
      intro hsc hmem
      obtain ⟨_, _, rn3, _⟩ := hring_inv g.sc hsc
      cases hR : st.activeRings[g.sc]'hsc with
      | nil => rw [hR] at hmem; simp at hmem
      | cons hdId tl =>
        rw [hR] at hmem
        rcases List.mem_cons.mp hmem with rfl | htl
        · exfalso; apply hheadNe
          unfold activeRingHead
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, hR]
          simp [hfind_get gPos hgPos, g]
        · have hne := (rn3 g.groupId (by rw [hR]; exact htl) gPos hgPos rfl).2
          exact hne hfm0
    have hnot := h30b gw hgw_mem (Or.inr hnotin)
    exact ⟨hnot.1, hnot.2.1, hnotin⟩
  · intro hsc48 hheadEq hsc
    unfold activeRingHead at hheadEq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc] at hheadEq
    cases hR : st.activeRings[g.sc]'hsc with
    | nil => rw [hR] at hheadEq; simp at hheadEq; exact absurd hheadEq.symm hg_meta_nz
    | cons hdId tl =>
      rw [hR] at hheadEq; simp only [Option.getD_some, List.head?_cons] at hheadEq
      obtain ⟨_, rn2, _, _⟩ := hring_inv g.sc hsc
      obtain ⟨k, hk, hkId, _⟩ := rn2 hdId (by rw [hR]; simp)
      rw [← hkId] at hheadEq
      rw [hfind_get k hk] at hheadEq
      have hkg : k = gPos := Classical.byContradiction fun hne => by
        have hpw := List.pairwise_iff_getElem.mp hmeta_nd
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hpw k gPos (by simp [hk]) (by simp [hgPos]) hlt (by simpa [g] using hheadEq)
        · exact hpw gPos k (by simp [hgPos]) (by simp [hk]) hgt (by simpa [g] using hheadEq.symm)
      subst k; rw [hkId]; simp

/-! ## 6. Unified Spatial Ring Lemmas (Enqueue & Multi-Element Unlink) -/

private theorem ringPrev_eraseAt_eq (addrs : List (BitVec 64)) (rIdx j : Nat)
    (hLen2 : 2 ≤ addrs.length) (hrIdx : rIdx < addrs.length) (hj : j < addrs.length - 1) :
    let orig := if j < rIdx then j else j + 1
    let nextJ := if rIdx + 1 = addrs.length then 0 else rIdx
    Pure.ringPrev (Pure.eraseAt addrs rIdx) j =
      if j = nextJ then Pure.ringPrev addrs rIdx else Pure.ringPrev addrs orig := by
  intro orig nextJ
  have hlen : (Pure.eraseAt addrs rIdx).length = addrs.length - 1 := Pure.eraseAt_length hrIdx
  unfold Pure.ringPrev
  rw [hlen]
  have he1 : (Pure.eraseAt addrs rIdx).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h; have := congrArg List.length h; rw [hlen] at this; simp at this; omega
  have he2 : addrs.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h; subst h; simp at hLen2
  simp only [he1, he2, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
  have getE : ∀ (k : Nat) (hk : k < addrs.length - 1),
      (Pure.eraseAt addrs rIdx)[k]? = addrs[if k < rIdx then k else k + 1]? := by
    intro k hk
    have hk' : k < (Pure.eraseAt addrs rIdx).length := by omega
    rw [List.getElem?_eq_getElem hk']
    by_cases hlt : k < rIdx
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by omega : k < addrs.length)]
      exact congrArg some (Pure.getElem_eraseAt_lt addrs (by omega) hrIdx hlt hk')
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by omega : k + 1 < addrs.length)]
      have := Pure.getElem_eraseAt_gt addrs (p := k + 1) (by omega) hrIdx (by omega) (by simpa using hk')
      exact congrArg some this
  have hMod1 : (j + (addrs.length - 1) - 1) % (addrs.length - 1) < addrs.length - 1 :=
    Nat.mod_lt _ (by omega)
  rw [getE _ hMod1]
  by_cases hEq : j = nextJ
  · simp only [hEq, ↓reduceIte]
    dsimp only [nextJ] at hEq
    have hidx : (if (j + (addrs.length - 1) - 1) % (addrs.length - 1) < rIdx
        then (j + (addrs.length - 1) - 1) % (addrs.length - 1)
        else (j + (addrs.length - 1) - 1) % (addrs.length - 1) + 1) =
        (rIdx + addrs.length - 1) % addrs.length := by
      by_cases hlast : rIdx + 1 = addrs.length
      · have hj0 : j = 0 := by simp [hlast] at hEq; exact hEq
        rw [hj0]
        have hm1 : (0 + (addrs.length - 1) - 1) % (addrs.length - 1) = addrs.length - 2 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hm2 : (rIdx + addrs.length - 1) % addrs.length = addrs.length - 2 := by
          rw [show rIdx + addrs.length - 1 = addrs.length + (addrs.length - 2) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2]; split <;> omega
      · have hjr : j = rIdx := by simp [hlast] at hEq; exact hEq
        rw [hjr]
        by_cases hr0 : rIdx = 0
        · rw [hr0]
          have hm1 : (0 + (addrs.length - 1) - 1) % (addrs.length - 1) = addrs.length - 2 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hm2 : (0 + addrs.length - 1) % addrs.length = addrs.length - 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hm1, hm2]; split <;> omega
        · have hm1 : (rIdx + (addrs.length - 1) - 1) % (addrs.length - 1) = rIdx - 1 := by
            rw [show rIdx + (addrs.length - 1) - 1 = (addrs.length - 1) + (rIdx - 1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (rIdx + addrs.length - 1) % addrs.length = rIdx - 1 := by
            rw [show rIdx + addrs.length - 1 = addrs.length + (rIdx - 1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2]; split <;> omega
    rw [show nextJ = j from hEq.symm, hidx]
  · simp only [hEq, ↓reduceIte]
    dsimp only [nextJ] at hEq
    have hidx : (if (j + (addrs.length - 1) - 1) % (addrs.length - 1) < rIdx
        then (j + (addrs.length - 1) - 1) % (addrs.length - 1)
        else (j + (addrs.length - 1) - 1) % (addrs.length - 1) + 1) =
        ((if j < rIdx then j else j + 1) + addrs.length - 1) % addrs.length := by
      by_cases hj0 : j = 0
      · subst hj0
        have hrnotlast : rIdx + 1 ≠ addrs.length := fun h => hEq (by simp [h])
        have hm1 : (0 + (addrs.length - 1) - 1) % (addrs.length - 1) = addrs.length - 2 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hr0 : rIdx = 0
        · exfalso; apply hEq; simp [hr0]
        · have hm2 : (0 + addrs.length - 1) % addrs.length = addrs.length - 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hm1]; simp only [show 0 < rIdx by omega, ↓reduceIte, hm2]; split <;> omega
      · have hm1 : (j + (addrs.length - 1) - 1) % (addrs.length - 1) = j - 1 := by
          rw [show j + (addrs.length - 1) - 1 = (addrs.length - 1) + (j - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm1]
        by_cases hjlt : j < rIdx
        · have hm2 : (j + addrs.length - 1) % addrs.length = j - 1 := by
            rw [show j + addrs.length - 1 = addrs.length + (j - 1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hjlt, ↓reduceIte, hm2]; split <;> omega
        · have hne_r : j ≠ rIdx := fun h => hEq (by
            have : rIdx + 1 ≠ addrs.length := by omega
            simp [this, h])
          have hm2 : (j + 1 + addrs.length - 1) % addrs.length = j := by
            rw [show j + 1 + addrs.length - 1 = addrs.length + j by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hjlt, ↓reduceIte, hm2]; split <;> omega
    rw [hidx]

private theorem ringNext_eraseAt_eq (addrs : List (BitVec 64)) (rIdx j : Nat)
    (hLen2 : 2 ≤ addrs.length) (hrIdx : rIdx < addrs.length) (hj : j < addrs.length - 1) :
    let orig := if j < rIdx then j else j + 1
    let prevJ := if rIdx = 0 then addrs.length - 2 else rIdx - 1
    Pure.ringNext (Pure.eraseAt addrs rIdx) j =
      if j = prevJ then Pure.ringNext addrs rIdx else Pure.ringNext addrs orig := by
  intro orig prevJ
  have hlen : (Pure.eraseAt addrs rIdx).length = addrs.length - 1 := Pure.eraseAt_length hrIdx
  unfold Pure.ringNext
  rw [hlen]
  have he1 : (Pure.eraseAt addrs rIdx).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h; have := congrArg List.length h; rw [hlen] at this; simp at this; omega
  have he2 : addrs.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h; subst h; simp at hLen2
  simp only [he1, he2, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
  have getE : ∀ (k : Nat) (hk : k < addrs.length - 1),
      (Pure.eraseAt addrs rIdx)[k]? = addrs[if k < rIdx then k else k + 1]? := by
    intro k hk
    have hk' : k < (Pure.eraseAt addrs rIdx).length := by omega
    rw [List.getElem?_eq_getElem hk']
    by_cases hlt : k < rIdx
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by omega : k < addrs.length)]
      exact congrArg some (Pure.getElem_eraseAt_lt addrs (by omega) hrIdx hlt hk')
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by omega : k + 1 < addrs.length)]
      exact congrArg some (Pure.getElem_eraseAt_gt addrs (p := k + 1) (by omega) hrIdx (by omega) (by simpa using hk'))
  have hMod1 : (j + 1) % (addrs.length - 1) < addrs.length - 1 := Nat.mod_lt _ (by omega)
  rw [getE _ hMod1]
  by_cases hEq : j = prevJ
  · simp only [hEq, ↓reduceIte]
    dsimp only [prevJ] at hEq
    have hidx : (if (j + 1) % (addrs.length - 1) < rIdx
        then (j + 1) % (addrs.length - 1)
        else (j + 1) % (addrs.length - 1) + 1) =
        (rIdx + 1) % addrs.length := by
      by_cases hr0 : rIdx = 0
      · have hjl : j = addrs.length - 2 := by simp [hr0] at hEq; exact hEq
        rw [hjl, hr0]
        have hm1 : (addrs.length - 2 + 1) % (addrs.length - 1) = 0 := by
          rw [show addrs.length - 2 + 1 = addrs.length - 1 by omega, Nat.mod_self]
        have hm2 : (0 + 1) % addrs.length = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2]; split <;> omega
      · have hjl : j = rIdx - 1 := by simp [hr0] at hEq; exact hEq
        rw [hjl]
        by_cases hrlast : rIdx + 1 = addrs.length
        · have hm1 : (rIdx - 1 + 1) % (addrs.length - 1) = 0 := by
            rw [show rIdx - 1 + 1 = addrs.length - 1 by omega, Nat.mod_self]
          have hm2 : (rIdx + 1) % addrs.length = 0 := by rw [hrlast, Nat.mod_self]
          rw [hm1, hm2]; split <;> omega
        · have hm1 : (rIdx - 1 + 1) % (addrs.length - 1) = rIdx := by
            rw [show rIdx - 1 + 1 = rIdx by omega, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (rIdx + 1) % addrs.length = rIdx + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1, hm2]; split <;> omega
    rw [show prevJ = j from hEq.symm, hidx]
  · simp only [hEq, ↓reduceIte]
    dsimp only [prevJ] at hEq
    have hidx : (if (j + 1) % (addrs.length - 1) < rIdx
        then (j + 1) % (addrs.length - 1)
        else (j + 1) % (addrs.length - 1) + 1) =
        ((if j < rIdx then j else j + 1) + 1) % addrs.length := by
      by_cases hjl : j + 1 = addrs.length - 1
      · have hrne0 : rIdx ≠ 0 := fun h => hEq (by simp [h]; omega)
        have hm1 : (j + 1) % (addrs.length - 1) = 0 := by rw [hjl, Nat.mod_self]
        rw [hm1]
        by_cases hjlt : j < rIdx
        · exfalso; apply hEq; simp [hrne0]; omega
        · have hm2 : (j + 1 + 1) % addrs.length = 0 := by
            rw [show j + 1 + 1 = addrs.length by omega, Nat.mod_self]
          simp only [hjlt, ↓reduceIte, hm2]; split <;> omega
      · have hm1 : (j + 1) % (addrs.length - 1) = j + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1]
        by_cases hjlt : j < rIdx
        · have hlt1 : j + 1 < rIdx := by
            have : j ≠ rIdx - 1 := fun h => hEq (by simp [show rIdx ≠ 0 by omega, h])
            omega
          have hm2 : (j + 1) % addrs.length = j + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hjlt, hlt1, ↓reduceIte, hm2]
        · have hm2 : (j + 1 + 1) % addrs.length = j + 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hjlt, ↓reduceIte, hm2]; split <;> omega
    rw [hidx]

private theorem find_group_eq_of_nodup {gs : List Pure.GroupDesc}
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup) {k : Nat} (hk : k < gs.length) :
    gs.find? (fun x => x.groupId == (gs[k]'hk).groupId) = some (gs[k]'hk) := by
  cases hf : gs.find? (fun x => x.groupId == (gs[k]'hk).groupId) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf (gs[k]'hk) (List.getElem_mem hk)
    simp at this
  | some x =>
    have hxMem : x ∈ gs := List.mem_of_find?_eq_some hf
    have hxEq : x.groupId = (gs[k]'hk).groupId := by
      have hs := List.find?_some hf; exact beq_iff_eq.mp hs
    rcases List.mem_iff_getElem.mp hxMem with ⟨j, hj, rfl⟩
    have hjk : j = k := Classical.byContradiction fun hne => by
      have hpw := List.pairwise_iff_getElem.mp hnd
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hpw j k (by simp [hj]) (by simp [hk]) hlt (by simp [hxEq])
      · exact hpw k j (by simp [hk]) (by simp [hj]) hgt (by simp [hxEq])
    subst hjk; rfl

private theorem idxOf?_of_nodup {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (hnd : xs.Nodup) {i : Nat} (hi : i < xs.length) :
    xs.idxOf? (xs[i]'hi) = some i := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons a tl ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => simp [List.idxOf?, List.findIdx?_cons]
    | succ j =>
      have hj : j < tl.length := by simpa using hi
      have hne : (a == tl[j]'hj) = false := beq_false_of_ne fun h => hna (h ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?_cons, hne]
      have := ih hnd' hj
      simp only [List.idxOf?] at this
      rw [this]; rfl

/-- Spatial `MetaSlot` update for enqueuing `g` into an EMPTY `activeRings[g.sc]` (`B76 -> B11`). -/
public theorem sepList_metaSlot_enqueue_empty {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hEmpty : activeRingHead st (st.groups[gPos]'hvac.1).sc = 0#64) :
    let g := st.groups[gPos]'hvac.1
    let g' : Pure.GroupDesc := { g with prevMeta := g.metaAddr, nextMeta := g.metaAddr, freedMask := 1#32 <<< idx }
    (st.groups.set gPos g') = (Pure.enqueueVacatedGroupState st gPos idx).groups ∧
    ∀ hsc : g.sc < st.activeRings.length, st.activeRings[g.sc]'hsc = [] := by
  have vrf := extract_vacatedRingFacts hvac
  have hsc_len : (st.groups[gPos]'hvac.1).sc < st.activeRings.length := by
    have := vrf.hrings_len; omega
  let g := st.groups[gPos]'hvac.1
  have hRingNil : st.activeRings[g.sc]'hsc_len = [] := by
    cases hR : st.activeRings[g.sc]'hsc_len with
    | nil => rfl
    | cons hdId tl =>
      exfalso
      obtain ⟨_, rn2, _, _⟩ := vrf.hring_inv g.sc hsc_len
      obtain ⟨k, hk, hkId, _⟩ := rn2 hdId (by rw [hR]; simp)
      have hHead := hEmpty
      unfold activeRingHead at hHead
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len, hR] at hHead
      simp only [Option.getD_some, List.head?_cons] at hHead
      rw [← hkId, find_group_eq_of_nodup vrf.hgid_nd hk] at hHead
      have hgw_nz : (st.groups[k]'hk).metaAddr ≠ 0#64 := by
        obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
        let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
        have hwd : Pure.withDummyUserAlloc st gPos idx req off =
            { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 } := by
          simp [Pure.withDummyUserAlloc, hgPos, g, gw]
        rw [hwd] at hinv_w
        have h27 := hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hmem : (st.groups.set gPos gw)[k]'(by simp [hk]) ∈ st.groups.set gPos gw := List.getElem_mem _
        by_cases hkg : k = gPos
        · subst k; simp only [List.getElem_set_self] at hmem; exact (h27 _ hmem).2.1
        · rw [List.getElem_set_ne (Ne.symm hkg)] at hmem; exact (h27 _ hmem).2.1
      exact hgw_nz hHead
  refine ⟨?_, fun _ => hRingNil⟩
  unfold Pure.enqueueVacatedGroupState
  rw [List.getElem?_eq_getElem hvac.1]
  dsimp only
  have hgetD : st.activeRings.getD g.sc [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len, hRingNil]; rfl
  rw [hgetD]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  rw [List.getElem_map]
  simp only [List.nil_append, List.map_cons, List.map_nil, find_group_eq_of_nodup vrf.hgid_nd hvac.1]
  by_cases hig : i = gPos
  · subst i
    rw [List.getElem_set_self]
    unfold Pure.enqueueGroupMap
    simp [Pure.ringPrev_singleton, Pure.ringNext_singleton]
  · rw [List.getElem_set_ne (Ne.symm hig)]
    have hi' : i < st.groups.length := by simpa using hi1
    have hgidNe : (st.groups[i]'hi').groupId ≠ g.groupId := by
      have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
      rcases Nat.lt_or_gt_of_ne hig with hlt | hgt
      · exact fun h => hpw i gPos (by simp [hi']) (by simp [hvac.1]) hlt (by simpa [g] using h)
      · exact fun h => hpw gPos i (by simp [hvac.1]) (by simp [hi']) hgt (by simpa [g] using h.symm)
    unfold Pure.enqueueGroupMap
    have hbf : ((st.groups[i]'hi').groupId == (st.groups[gPos]'hvac.1).groupId) = false := beq_false_of_ne hgidNe
    have hbf2 : ((st.groups[gPos]'hvac.1).groupId == (st.groups[i]'hi').groupId) = false := beq_false_of_ne (Ne.symm hgidNe)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.idxOf?, List.findIdx?_cons,
      hbf2, List.findIdx?_nil, Option.map_none]

/-- Unified spatial `MetaSlot` update for enqueuing `g` into a NON-EMPTY `activeRings[g.sc]`
    (`B10 -> B11`), covering both 1-element and ≥2-element existing rings uniformly. -/
public theorem sepList_metaSlot_enqueue_nonempty {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hav0 : (st.groups[gPos]'hvac.1).availMask = 0#32)
    (hfm0 : (st.groups[gPos]'hvac.1).freedMask = 0#32)
    (hNonEmpty : activeRingHead st (st.groups[gPos]'hvac.1).sc ≠ 0#64)
    (hNotHead : activeRingHead st (st.groups[gPos]'hvac.1).sc ≠ (st.groups[gPos]'hvac.1).metaAddr) :
    let g := st.groups[gPos]'hvac.1
    let hd := activeRingHead st g.sc
    ∃ (tail : BitVec 64) (F : X86.SepProp),
      sepList MetaSlot st.groups =
        (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗
         X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗
         X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 0#32) ∗
         X86.ptsTo hd .full (AsmCore.leBytes64 tail) ∗
         X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 hd) ∗ F) ∧
      (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 tail) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 hd) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 (1#32 <<< idx)) ∗
       X86.ptsTo hd .full (AsmCore.leBytes64 g.metaAddr) ∗
       X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗ F) =
      sepList MetaSlot (Pure.enqueueVacatedGroupState st gPos idx).groups := by
  have vrf := extract_vacatedRingFacts hvac
  have hsc_len : (st.groups[gPos]'hvac.1).sc < st.activeRings.length := by
    have := vrf.hrings_len; omega
  let g := st.groups[gPos]'hvac.1
  obtain ⟨hgPrev0, hgNext0, hNotIn⟩ := vrf.hzero_not_head_not_in_ring hsc48 hav0 hfm0 hNotHead
  have hNotIn' := hNotIn hsc_len
  let ring := st.activeRings[g.sc]'hsc_len
  obtain ⟨rn1, rn2, _, rn4⟩ := vrf.hring_inv g.sc hsc_len
  have hRingNe : ring ≠ [] := by
    intro hNil; apply hNonEmpty
    unfold activeRingHead
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len]
    simp only [Option.getD_some]
    dsimp only [ring, g] at hNil
    rw [hNil]; rfl
  have hRingPos : 0 < ring.length := List.length_pos_iff.mpr hRingNe
  have hLastLt : ring.length - 1 < ring.length := by omega
  let ringAddrs := ring.map fun gid =>
    match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
  let ring' := ring ++ [g.groupId]
  let ringAddrs' := ring'.map fun gid =>
    match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
  have hRA'_eq : ringAddrs' = ringAddrs ++ [g.metaAddr] := by
    simp [ringAddrs', ring', ringAddrs, g, find_group_eq_of_nodup vrf.hgid_nd hvac.1]
  have hRA_ne : ringAddrs ≠ [] := by simp [ringAddrs, hRingNe]
  have hRA_len : ringAddrs.length = ring.length := by simp [ringAddrs]
  obtain ⟨hdPos, hhdPos, hhdId, _⟩ := rn2 (ring[0]'hRingPos) (List.getElem_mem hRingPos)
  obtain ⟨tlPos, htlPos, htlId, _⟩ := rn2 (ring[ring.length - 1]'hLastLt) (List.getElem_mem hLastLt)
  have hhd_ne_g : hdPos ≠ gPos := fun h => by
    subst h
    have hm : ring[0]'hRingPos ∈ ring := List.getElem_mem hRingPos
    rw [← hhdId] at hm; exact hNotIn' hm
  have htl_ne_g : tlPos ≠ gPos := fun h => by
    subst h
    have hm : ring[ring.length - 1]'hLastLt ∈ ring := List.getElem_mem hLastLt
    rw [← htlId] at hm; exact hNotIn' hm
  have hHdAddr : activeRingHead st g.sc = (st.groups[hdPos]'hhdPos).metaAddr := by
    unfold activeRingHead
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len]
    simp only [Option.getD_some]
    cases hR : ring with
    | nil => exact absurd hR hRingNe
    | cons a l =>
      have ha : (st.groups[hdPos]'hhdPos).groupId = a := by simpa [hR] using hhdId
      dsimp only [ring, g] at hR
      rw [hR]; simp only [List.head?_cons, ← ha, find_group_eq_of_nodup vrf.hgid_nd hhdPos]
  have hRA0 : ringAddrs.getD 0 0#64 = (st.groups[hdPos]'hhdPos).metaAddr := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < ringAddrs.length)]
    simp [ringAddrs, ← hhdId, find_group_eq_of_nodup vrf.hgid_nd hhdPos]
  have hRAlast : ringAddrs.getD (ringAddrs.length - 1) 0#64 = (st.groups[tlPos]'htlPos).metaAddr := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : ringAddrs.length - 1 < ringAddrs.length)]
    simp [ringAddrs, hRA_len, ← htlId, find_group_eq_of_nodup vrf.hgid_nd htlPos]
  have hHdLinks := rn4 0 hRingPos hdPos hhdPos hhdId
  have hTlLinks := rn4 (ring.length - 1) (by omega) tlPos htlPos htlId
  have hRA_isEmp : ringAddrs.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact hRA_ne
  have hHdPrev : (st.groups[hdPos]'hhdPos).prevMeta = (st.groups[tlPos]'htlPos).metaAddr := by
    have h1 : (st.groups[hdPos]'hhdPos).prevMeta = Pure.ringPrev ringAddrs 0 := hHdLinks.1
    rw [h1]; unfold Pure.ringPrev
    simp only [hRA_isEmp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : ringAddrs.length - 1 < ringAddrs.length)]
    exact hRAlast
  have hTlNext : (st.groups[tlPos]'htlPos).nextMeta = (st.groups[hdPos]'hhdPos).metaAddr := by
    have h2 : (st.groups[tlPos]'htlPos).nextMeta = Pure.ringNext ringAddrs (ring.length - 1) := hTlLinks.2
    rw [h2]; unfold Pure.ringNext
    simp only [hRA_isEmp, Bool.false_eq_true, ↓reduceIte,
      show ring.length - 1 + 1 = ringAddrs.length by omega, Nat.mod_self]
    exact hRA0
  have hNd' : ring'.Nodup := by
    rw [List.nodup_append]
    refine ⟨rn1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    intro hEq; rw [hEq, hb] at ha; exact hNotIn' ha
  have hEnqEq : (Pure.enqueueVacatedGroupState st gPos idx).groups =
      st.groups.map (Pure.enqueueGroupMap g.groupId idx ring' ringAddrs') := by
    unfold Pure.enqueueVacatedGroupState
    rw [List.getElem?_eq_getElem hvac.1]
    have hgetD : st.activeRings.getD g.sc [] = ring := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len]; rfl
    dsimp only [g, ring', ringAddrs'] at hgetD ⊢
    rw [hgetD]; rfl
  have hUpdOther : ∀ (k : Nat) (hk : k < st.groups.length), k ≠ gPos → k ≠ hdPos → k ≠ tlPos →
      Pure.enqueueGroupMap g.groupId idx ring' ringAddrs' (st.groups[k]'hk) = st.groups[k]'hk := by
    intro k hk hkg hkh hkt
    have hneId : (st.groups[k]'hk).groupId ≠ g.groupId := fun h => by
      have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
      rcases Nat.lt_or_gt_of_ne hkg with hlt | hgt
      · exact hpw k gPos (by simp [hk]) (by simp [hvac.1]) hlt (by simpa [g] using h)
      · exact hpw gPos k (by simp [hvac.1]) (by simp [hk]) hgt (by simpa [g] using h.symm)
    unfold Pure.enqueueGroupMap
    rw [beq_false_of_ne hneId]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hIdx : ring'.idxOf? (st.groups[k]'hk).groupId with
    | none => rfl
    | some j =>
      have hjLt : j < ring'.length := by
        have := List.idxOf?_eq_some_iff.mp hIdx
        exact this.1
      have hjEq : ring'[j]'hjLt = (st.groups[k]'hk).groupId := (List.idxOf?_eq_some_iff.mp hIdx).2.1
      have hjRing : j < ring.length := by
        by_cases hjL : j = ring.length
        · exfalso; apply hneId
          have : ring'[j]'hjLt = g.groupId := by simp [ring', hjL]
          exact hjEq.symm.trans this
        · simp [ring'] at hjLt; omega
      have hjEqR : ring[j]'hjRing = (st.groups[k]'hk).groupId := by
        simpa [ring', List.getElem_append_left hjRing] using hjEq
      have hjNe0 : j ≠ 0 := fun h0 => by
        subst h0; apply hkh
        have hid : (st.groups[k]'hk).groupId = (st.groups[hdPos]'hhdPos).groupId := by rw [← hjEqR, hhdId]
        have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
        exact Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hpw k hdPos (by simp [hk]) (by simp [hhdPos]) hlt (by simp [hid])
          · exact hpw hdPos k (by simp [hhdPos]) (by simp [hk]) hgt (by simp [hid])
      have hjNeLast : j + 1 ≠ ring.length := fun hL => by
        apply hkt
        have hjeq : j = ring.length - 1 := by omega
        subst hjeq
        have hid : (st.groups[k]'hk).groupId = (st.groups[tlPos]'htlPos).groupId := by rw [← hjEqR, htlId]
        have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
        exact Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hpw k tlPos (by simp [hk]) (by simp [htlPos]) hlt (by simp [hid])
          · exact hpw tlPos k (by simp [htlPos]) (by simp [hk]) hgt (by simp [hid])
      have hLinks := rn4 j hjRing k hk hjEqR.symm
      simp only [hRA'_eq]
      rw [Pure.ringPrev_append_old hRA_ne (by omega), Pure.ringNext_append_old hRA_ne (by omega)]
      simp only [hjNe0, hRA_len, hjNeLast, ↓reduceIte]
      have h1 : (st.groups[k]'hk).prevMeta = Pure.ringPrev ringAddrs j := hLinks.1
      have h2 : (st.groups[k]'hk).nextMeta = Pure.ringNext ringAddrs j := hLinks.2
      rw [← h1, ← h2]
  have hUpdG : Pure.enqueueGroupMap g.groupId idx ring' ringAddrs' g =
      { g with prevMeta := (st.groups[tlPos]'htlPos).metaAddr,
               nextMeta := (st.groups[hdPos]'hhdPos).metaAddr, freedMask := 1#32 <<< idx } := by
    unfold Pure.enqueueGroupMap
    simp only [beq_self_eq_true, ↓reduceIte, hRA'_eq, show ring'.length - 1 = ringAddrs.length by simp [ring', hRA_len]]
    rw [Pure.ringPrev_append_new, Pure.ringNext_append_new]
    simp only [hRA_isEmp, Bool.false_eq_true, ↓reduceIte, hRAlast, hRA0]
  have hMetaG : ∃ Fg : X86.SepProp,
      MetaSlot g = (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗
        X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗
        X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 0#32) ∗ Fg) ∧
      ∀ p' n' f', (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 p') ∗
        X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 n') ∗
        X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 f') ∗ Fg) =
        MetaSlot { g with prevMeta := p', nextMeta := n', freedMask := f' } := by
    refine ⟨X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
            X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
            X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
              (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages), ?_, ?_⟩
    · unfold MetaSlot X86.ptsToU64 X86.ptsToU32
      rw [hgPrev0, hgNext0, hfm0]
      have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by simp [Pure.META_OFF_PREV]
      have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
      have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
      rw [h0, h8, h28]; sep_perm
    · intro p' n' f'; unfold MetaSlot X86.ptsToU64 X86.ptsToU32
      have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by simp [Pure.META_OFF_PREV]
      have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
      have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
      rw [h0, h8, h28]; sep_perm
  obtain ⟨Fg, hMgO, hMgC⟩ := hMetaG
  refine ⟨(st.groups[tlPos]'htlPos).metaAddr, ?_⟩
  by_cases hSame : hdPos = tlPos
  · -- 1-element existing ring (`hdPos = tlPos ≠ gPos`)
    subst hSame
    have hLen1 : ring.length = 1 := by
      by_cases hl1 : ring.length = 1
      · exact hl1
      · exfalso
        have hpw := List.pairwise_iff_getElem.mp rn1
        exact hpw 0 (ring.length - 1) hRingPos (by omega) (by omega) (by rw [← hhdId, ← htlId])
    obtain ⟨F2, hEx2, hCl2⟩ := sepList_extract_two MetaSlot st.groups gPos hdPos hvac.1 hhdPos (Ne.symm hhd_ne_g)
    obtain ⟨Fhd, hMhdO, hMhdC⟩ := metaSlot_focus_links (st.groups[hdPos]'hhdPos)
    have hUpdHd : Pure.enqueueGroupMap g.groupId idx ring' ringAddrs' (st.groups[hdPos]'hhdPos) =
        { (st.groups[hdPos]'hhdPos) with prevMeta := g.metaAddr, nextMeta := g.metaAddr } := by
      have hneId : (st.groups[hdPos]'hhdPos).groupId ≠ g.groupId := fun h => hNotIn' (by rw [← h]; exact hhdId ▸ List.getElem_mem hRingPos)
      unfold Pure.enqueueGroupMap; rw [beq_false_of_ne hneId]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hIdx0 : ring'.idxOf? (st.groups[hdPos]'hhdPos).groupId = some 0 := by
        have h0eq : ring'[0]'(by simp [ring']) = (st.groups[hdPos]'hhdPos).groupId := by
          simp [ring', List.getElem_append_left hRingPos, hhdId]
        rw [← h0eq]; exact idxOf?_of_nodup hNd' (by simp [ring'])
      simp only [hIdx0, hRA'_eq]
      rw [Pure.ringPrev_append_old hRA_ne (by omega), Pure.ringNext_append_old hRA_ne (by omega)]
      simp [hRA_len, hLen1]
    let gEnq : Pure.GroupDesc := { g with
      prevMeta := (st.groups[hdPos]'hhdPos).metaAddr
      nextMeta := (st.groups[hdPos]'hhdPos).metaAddr
      freedMask := 1#32 <<< idx }
    let hdEnq : Pure.GroupDesc := { (st.groups[hdPos]'hhdPos) with
      prevMeta := g.metaAddr, nextMeta := g.metaAddr }
    have hEqGroups : (st.groups.set gPos gEnq).set hdPos hdEnq =
        (Pure.enqueueVacatedGroupState st gPos idx).groups := by
      rw [hEnqEq]
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      rw [List.getElem_map]
      by_cases hkh : k = hdPos
      · subst k; rw [List.getElem_set_self, hUpdHd]
      · rw [List.getElem_set_ne (Ne.symm hkh)]
        by_cases hkg : k = gPos
        · subst k; rw [List.getElem_set_self, hUpdG]
        · rw [List.getElem_set_ne (Ne.symm hkg), hUpdOther k (by simpa using hk1) hkg hkh hkh]
    refine ⟨Fg ∗ Fhd ∗ F2, ?_, ?_⟩
    · rw [hEx2, hMgO, hMhdO, hHdPrev, hTlNext, hHdAddr]; dsimp only [g]; sep_perm
    · rw [← hEqGroups, ← hCl2, ← hMgC, ← hMhdC, hHdAddr]; dsimp only [g]; sep_perm
  · -- ≥2-element existing ring (`gPos`, `hdPos`, `tlPos` pairwise distinct)
    have hLen2 : 2 ≤ ring.length := by
      by_cases hl1 : ring.length = 1
      · exfalso; apply hSame
        have hid : (st.groups[hdPos]'hhdPos).groupId = (st.groups[tlPos]'htlPos).groupId := by
          rw [hhdId, htlId]; congr 1; omega
        have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
        exact Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hpw hdPos tlPos (by simp [hhdPos]) (by simp [htlPos]) hlt (by simp [hid])
          · exact hpw tlPos hdPos (by simp [htlPos]) (by simp [hhdPos]) hgt (by simp [hid])
      · omega
    have hUpdHd : Pure.enqueueGroupMap g.groupId idx ring' ringAddrs' (st.groups[hdPos]'hhdPos) =
        { (st.groups[hdPos]'hhdPos) with prevMeta := g.metaAddr } := by
      have hneId : (st.groups[hdPos]'hhdPos).groupId ≠ g.groupId := fun h => hNotIn' (by rw [← h]; exact hhdId ▸ List.getElem_mem hRingPos)
      unfold Pure.enqueueGroupMap; rw [beq_false_of_ne hneId]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hIdx0 : ring'.idxOf? (st.groups[hdPos]'hhdPos).groupId = some 0 := by
        have h0eq : ring'[0]'(by simp [ring']) = (st.groups[hdPos]'hhdPos).groupId := by
          simp [ring', List.getElem_append_left hRingPos, hhdId]
        rw [← h0eq]; exact idxOf?_of_nodup hNd' (by simp [ring'])
      simp only [hIdx0, hRA'_eq]
      rw [Pure.ringPrev_append_old hRA_ne (by omega), Pure.ringNext_append_old hRA_ne (by omega)]
      simp only [↓reduceIte, show (0 : Nat) + 1 ≠ ringAddrs.length by omega]
      rw [← hHdLinks.2]
    have hUpdTl : Pure.enqueueGroupMap g.groupId idx ring' ringAddrs' (st.groups[tlPos]'htlPos) =
        { (st.groups[tlPos]'htlPos) with nextMeta := g.metaAddr } := by
      have hneId : (st.groups[tlPos]'htlPos).groupId ≠ g.groupId := fun h => hNotIn' (by rw [← h]; exact htlId ▸ List.getElem_mem (by omega))
      unfold Pure.enqueueGroupMap; rw [beq_false_of_ne hneId]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hIdxL : ring'.idxOf? (st.groups[tlPos]'htlPos).groupId = some (ring.length - 1) := by
        have hLeq : ring'[ring.length - 1]'(by simp [ring']; omega) = (st.groups[tlPos]'htlPos).groupId := by
          simp [ring', List.getElem_append_left (by omega : ring.length - 1 < ring.length), htlId]
        rw [← hLeq]; exact idxOf?_of_nodup hNd' (by simp [ring']; omega)
      simp only [hIdxL, hRA'_eq]
      rw [Pure.ringPrev_append_old hRA_ne (by omega), Pure.ringNext_append_old hRA_ne (by omega)]
      simp only [show ring.length - 1 ≠ 0 by omega, show ring.length - 1 + 1 = ringAddrs.length by omega, ↓reduceIte]
      rw [← hTlLinks.1]
    -- Extract 3 distinct elements (`gPos`, `hdPos`, `tlPos`) via `sepList_eraseAt` + `sepList_extract_two`
    let gs1 := Pure.eraseAt st.groups gPos
    have hgPosLt : gPos < st.groups.length := hvac.1
    have hhd1 : (if hdPos < gPos then hdPos else hdPos - 1) < gs1.length := by
      rw [Pure.eraseAt_length hvac.1]; split <;> omega
    have htl1 : (if tlPos < gPos then tlPos else tlPos - 1) < gs1.length := by
      rw [Pure.eraseAt_length hvac.1]; split <;> omega
    have hne1 : (if hdPos < gPos then hdPos else hdPos - 1) ≠ (if tlPos < gPos then tlPos else tlPos - 1) := by
      split <;> split <;> omega
    have hhdEq1 : gs1[if hdPos < gPos then hdPos else hdPos - 1]'hhd1 = st.groups[hdPos]'hhdPos := by
      by_cases hlt : hdPos < gPos
      · simp only [hlt, ↓reduceIte]
        exact Pure.getElem_eraseAt_lt st.groups hhdPos hvac.1 hlt (by simpa [hlt] using hhd1)
      · simp only [hlt, ↓reduceIte]
        exact Pure.getElem_eraseAt_gt st.groups hhdPos hvac.1 (by omega) (by simpa [hlt] using hhd1)
    have htlEq1 : gs1[if tlPos < gPos then tlPos else tlPos - 1]'htl1 = st.groups[tlPos]'htlPos := by
      by_cases hlt : tlPos < gPos
      · simp only [hlt, ↓reduceIte]
        exact Pure.getElem_eraseAt_lt st.groups htlPos hvac.1 hlt (by simpa [hlt] using htl1)
      · simp only [hlt, ↓reduceIte]
        exact Pure.getElem_eraseAt_gt st.groups htlPos hvac.1 (by omega) (by simpa [hlt] using htl1)
    have hExG := sepList_eraseAt MetaSlot st.groups gPos hvac.1
    obtain ⟨F3, hExHT, hClHT⟩ := sepList_extract_two MetaSlot gs1
      (if hdPos < gPos then hdPos else hdPos - 1) (if tlPos < gPos then tlPos else tlPos - 1) hhd1 htl1 hne1
    rw [hhdEq1, htlEq1] at hExHT
    obtain ⟨Fhd, hMhdO, hMhdC⟩ := metaSlot_focus_links (st.groups[hdPos]'hhdPos)
    obtain ⟨Ftl, hMtlO, hMtlC⟩ := metaSlot_focus_links (st.groups[tlPos]'htlPos)
    have hEqGroups :
        let g' := { g with prevMeta := (st.groups[tlPos]'htlPos).metaAddr,
                           nextMeta := (st.groups[hdPos]'hhdPos).metaAddr, freedMask := 1#32 <<< idx }
        let hd' := { (st.groups[hdPos]'hhdPos) with prevMeta := g.metaAddr }
        let tl' := { (st.groups[tlPos]'htlPos) with nextMeta := g.metaAddr }
        Pure.eraseAt (Pure.enqueueVacatedGroupState st gPos idx).groups gPos =
          ((gs1.set (if hdPos < gPos then hdPos else hdPos - 1) hd').set
            (if tlPos < gPos then tlPos else tlPos - 1) tl') ∧
        ((Pure.enqueueVacatedGroupState st gPos idx).groups[gPos]'(by rw [hEnqEq]; simp [hvac.1])) = g' := by
      refine ⟨?_, ?_⟩
      · rw [hEnqEq, ← Pure.eraseAt_map]
        apply List.ext_getElem (by simp [gs1])
        intro j hj1 hj2
        rw [List.getElem_map]
        by_cases hjtl : j = (if tlPos < gPos then tlPos else tlPos - 1)
        · subst j; rw [List.getElem_set_self, htlEq1, hUpdTl]
        · rw [List.getElem_set_ne (Ne.symm hjtl)]
          by_cases hjhd : j = (if hdPos < gPos then hdPos else hdPos - 1)
          · subst j; rw [List.getElem_set_self, hhdEq1, hUpdHd]
          · rw [List.getElem_set_ne (Ne.symm hjhd)]
            have hjGs1 : j < gs1.length := by simpa using hj2
            have hLenGs1 : gs1.length = st.groups.length - 1 := Pure.eraseAt_length hvac.1
            have hgPosLt : gPos < st.groups.length := hvac.1
            let orig := if j < gPos then j else j + 1
            have horigLt : orig < st.groups.length := by dsimp only [orig]; split <;> omega
            have hgetO : gs1[j]'hjGs1 = st.groups[orig]'horigLt := by
              by_cases hjlt : j < gPos
              · simp only [orig, hjlt, ↓reduceIte]
                exact Pure.getElem_eraseAt_lt st.groups (by omega) hvac.1 hjlt hjGs1
              · simp only [orig, hjlt, ↓reduceIte]
                exact Pure.getElem_eraseAt_gt st.groups (p := j + 1) (by omega) hvac.1 (by omega) (by simpa using hjGs1)
            rw [hgetO]; exact hUpdOther orig horigLt
              (by dsimp only [orig]; split <;> omega)
              (by dsimp only [orig]; split <;> split at hjhd <;> omega)
              (by dsimp only [orig]; split <;> split at hjtl <;> omega)
      · simp only [hEnqEq, List.getElem_map]; exact hUpdG
    refine ⟨X86.ptsTo ((st.groups[hdPos]'hhdPos).metaAddr + 8#64) .full (AsmCore.leBytes64 (st.groups[hdPos]'hhdPos).nextMeta) ∗
            X86.ptsTo (st.groups[tlPos]'htlPos).metaAddr .full (AsmCore.leBytes64 (st.groups[tlPos]'htlPos).prevMeta) ∗
            Fg ∗ Fhd ∗ Ftl ∗ F3, ?_, ?_⟩
    · rw [hExG, hExHT, hMgO, hMhdO, hMtlO, hHdPrev, hTlNext, hHdAddr]; sep_perm
    · have hExEnq := sepList_eraseAt MetaSlot (Pure.enqueueVacatedGroupState st gPos idx).groups gPos
        (by rw [hEnqEq]; simp [hvac.1])
      rw [hExEnq, hEqGroups.2, hEqGroups.1, ← hClHT, ← hMgC, ← hMhdC, ← hMtlC, hHdAddr]; sep_perm

private theorem unlink_prevJ_lt {n rIdx : Nat} (h2 : 2 ≤ n) (hr : rIdx < n) :
    (if rIdx = 0 then n - 2 else rIdx - 1) < n - 1 := by
  split <;> omega

private theorem unlink_nextJ_lt {n rIdx : Nat} (h2 : 2 ≤ n) (hr : rIdx < n) :
    (if rIdx + 1 = n then 0 else rIdx) < n - 1 := by
  split <;> omega

private theorem unlink_orig_lt {j rIdx n : Nat} (hj : j < n - 1) :
    (if j < rIdx then j else j + 1) < n := by
  split <;> omega

private theorem unlink_orig_ne {j rIdx : Nat} :
    (if j < rIdx then j else j + 1) ≠ rIdx := by
  split <;> omega

private theorem unlink_prev_mod {n rIdx : Nat} (h2 : 2 ≤ n) (hr : rIdx < n) :
    let prevJ := if rIdx = 0 then n - 2 else rIdx - 1
    (rIdx + n - 1) % n = (if prevJ < rIdx then prevJ else prevJ + 1) := by
  dsimp only
  by_cases hr0 : rIdx = 0
  · subst hr0
    rw [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    simp only [↓reduceIte, show ¬(n - 2 < 0) by omega]
    omega
  · rw [show rIdx + n - 1 = n + (rIdx - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hr0, ↓reduceIte, show rIdx - 1 < rIdx by omega]

private theorem unlink_next_mod {n rIdx : Nat} (h2 : 2 ≤ n) (hr : rIdx < n) :
    let nextJ := if rIdx + 1 = n then 0 else rIdx
    (rIdx + 1) % n = (if nextJ < rIdx then nextJ else nextJ + 1) := by
  dsimp only
  by_cases hrl : rIdx + 1 = n
  · rw [hrl, Nat.mod_self]
    simp only [↓reduceIte, show 0 < rIdx by omega]
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [hrl, ↓reduceIte, show ¬(rIdx < rIdx) by omega]

private theorem unlink_prevOrig_succ_mod {n rIdx : Nat} (h2 : 2 ≤ n) (hr : rIdx < n) :
    let prevJ := if rIdx = 0 then n - 2 else rIdx - 1
    let prevOrig := if prevJ < rIdx then prevJ else prevJ + 1
    (prevOrig + 1) % n = rIdx := by
  dsimp only
  by_cases hr0 : rIdx = 0
  · subst hr0
    simp only [↓reduceIte, show ¬(n - 2 < 0) by omega]
    rw [show n - 2 + 1 + 1 = n by omega, Nat.mod_self]
  · simp only [hr0, ↓reduceIte, show rIdx - 1 < rIdx by omega]
    rw [show rIdx - 1 + 1 = rIdx by omega, Nat.mod_eq_of_lt hr]

private theorem unlink_nextOrig_pred_mod {n rIdx : Nat} (h2 : 2 ≤ n) (hr : rIdx < n) :
    let nextJ := if rIdx + 1 = n then 0 else rIdx
    let nextOrig := if nextJ < rIdx then nextJ else nextJ + 1
    (nextOrig + n - 1) % n = rIdx := by
  dsimp only
  by_cases hrl : rIdx + 1 = n
  · simp only [hrl, ↓reduceIte, show 0 < rIdx by omega]
    rw [show 0 + n - 1 = rIdx by omega, Nat.mod_eq_of_lt hr]
  · simp only [hrl, ↓reduceIte, show ¬(rIdx < rIdx) by omega]
    rw [show rIdx + 1 + n - 1 = n + rIdx by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hr]

private theorem unlink_erase_pos_lt {x gPos len : Nat} (hx : x < len) (hgPos : gPos < len) (hne : x ≠ gPos) :
    (if x < gPos then x else x - 1) < len - 1 := by
  split <;> omega

private theorem unlink_orig_eq_pos {k x gPos : Nat}
    (heq : (if k < gPos then k else k + 1) = x) :
    k = (if x < gPos then x else x - 1) := by
  split at heq <;> split <;> omega

private theorem unlink_pos_eq_inj {a b gPos : Nat} (ha : a ≠ gPos) (hb : b ≠ gPos)
    (h : (if a < gPos then a else a - 1) = (if b < gPos then b else b - 1)) : a = b := by
  split at h <;> split at h <;> omega

/-- Unified spatial `MetaSlot` update for unlinking `g` from a multi-element (`≥ 2`) `activeRings[g.sc]`
    (`B80`), working uniformly for both 2-element and ≥3-element rings. -/
public theorem sepList_metaSlot_unlink_multi {st : Pure.MallocngState} {gPos idx rIdx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hsc_len : (st.groups[gPos]'hvac.1).sc < st.activeRings.length)
    (hrIdx : rIdx < (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc_len).length)
    (hrEq : (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc_len)[rIdx]'hrIdx = (st.groups[gPos]'hvac.1).groupId)
    (hLen2 : 2 ≤ (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc_len).length) :
    let g := st.groups[gPos]'hvac.1
    let ring := st.activeRings[g.sc]'hsc_len
    let rest := Pure.eraseAt ring rIdx
    let restAddrs := rest.map fun gid =>
      match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
    let gs' := Pure.eraseAt st.groups gPos
    ∃ F : X86.SepProp,
      sepList MetaSlot gs' =
        (X86.ptsTo (g.prevMeta + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗
         X86.ptsTo g.nextMeta .full (AsmCore.leBytes64 g.metaAddr) ∗ F) ∧
      (X86.ptsTo (g.prevMeta + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       X86.ptsTo g.nextMeta .full (AsmCore.leBytes64 g.prevMeta) ∗ F) =
      sepList MetaSlot (gs'.map (Pure.dequeueGroupMap g.groupId restAddrs rest)) := by
  intro g ring rest restAddrs gs'
  have vrf := extract_vacatedRingFacts hvac
  let ringAddrs := ring.map fun gid =>
    match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
  have hrIdx' : rIdx < ring.length := hrIdx
  have hLen2' : 2 ≤ ring.length := hLen2
  have hgPos' : gPos < st.groups.length := hvac.1
  have hRestAddrsEq : restAddrs = Pure.eraseAt ringAddrs rIdx := by
    simp [restAddrs, rest, ringAddrs, Pure.eraseAt_map]
  obtain ⟨rn1, rn2, _, rn4⟩ := vrf.hring_inv g.sc hsc_len
  have hRestNd : rest.Nodup := Pure.eraseAt_nodup rn1 rIdx
  have hRestLen : rest.length = ring.length - 1 := Pure.eraseAt_length hrIdx'
  have hRALen : ringAddrs.length = ring.length := by simp [ringAddrs]
  have hRALen2 : 2 ≤ ringAddrs.length := hRALen.symm ▸ hLen2'
  have hrIdxRA : rIdx < ringAddrs.length := hRALen.symm ▸ hrIdx'
  have hRAne : ringAddrs.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h
    have h0 : ringAddrs.length = 0 := by rw [h]; rfl
    omega
  have hGLinks := rn4 rIdx hrIdx gPos hvac.1 hrEq.symm
  let prevJ := if rIdx = 0 then ring.length - 2 else rIdx - 1
  let nextJ := if rIdx + 1 = ring.length then 0 else rIdx
  have hPrevJLt' : prevJ < ring.length - 1 := unlink_prevJ_lt hLen2' hrIdx'
  have hNextJLt' : nextJ < ring.length - 1 := unlink_nextJ_lt hLen2' hrIdx'
  have hPrevJLt : prevJ < rest.length := hRestLen.symm ▸ hPrevJLt'
  have hNextJLt : nextJ < rest.length := hRestLen.symm ▸ hNextJLt'
  have hPrevJRA : prevJ < ringAddrs.length - 1 := hRALen.symm ▸ hPrevJLt'
  have hNextJRA : nextJ < ringAddrs.length - 1 := hRALen.symm ▸ hNextJLt'
  let prevOrig := if prevJ < rIdx then prevJ else prevJ + 1
  let nextOrig := if nextJ < rIdx then nextJ else nextJ + 1
  have hPrevOrigLt : prevOrig < ring.length := unlink_orig_lt hPrevJLt'
  have hNextOrigLt : nextOrig < ring.length := unlink_orig_lt hNextJLt'
  have hRestPrev : rest[prevJ]'hPrevJLt = ring[prevOrig]'hPrevOrigLt := by
    by_cases hlt : prevJ < rIdx
    · simp only [prevOrig, hlt, ↓reduceIte]
      exact Pure.getElem_eraseAt_lt ring (Nat.lt_trans hlt hrIdx') hrIdx hlt hPrevJLt
    · simp only [prevOrig, hlt, ↓reduceIte]
      have hgt : rIdx < prevJ + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt hlt)
      exact Pure.getElem_eraseAt_gt ring (p := prevJ + 1) (by simpa [prevOrig, hlt] using hPrevOrigLt) hrIdx hgt (by simpa using hPrevJLt)
  have hRestNext : rest[nextJ]'hNextJLt = ring[nextOrig]'hNextOrigLt := by
    by_cases hlt : nextJ < rIdx
    · simp only [nextOrig, hlt, ↓reduceIte]
      exact Pure.getElem_eraseAt_lt ring (Nat.lt_trans hlt hrIdx') hrIdx hlt hNextJLt
    · simp only [nextOrig, hlt, ↓reduceIte]
      have hgt : rIdx < nextJ + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt hlt)
      exact Pure.getElem_eraseAt_gt ring (p := nextJ + 1) (by simpa [nextOrig, hlt] using hNextOrigLt) hrIdx hgt (by simpa using hNextJLt)
  obtain ⟨pG, hpG, hpId, _⟩ := rn2 (ring[prevOrig]'hPrevOrigLt) (List.getElem_mem hPrevOrigLt)
  obtain ⟨nG, hnG, hnId, _⟩ := rn2 (ring[nextOrig]'hNextOrigLt) (List.getElem_mem hNextOrigLt)
  have hpNeG : pG ≠ gPos := fun h => by
    subst h
    have hpw := List.pairwise_iff_getElem.mp rn1
    rcases Nat.lt_or_gt_of_ne (unlink_orig_ne (j := prevJ) (rIdx := rIdx)) with hlt | hgt
    · exact hpw prevOrig rIdx hPrevOrigLt hrIdx hlt (by rw [← hpId, hrEq])
    · exact hpw rIdx prevOrig hrIdx hPrevOrigLt hgt (by rw [hrEq, hpId])
  have hnNeG : nG ≠ gPos := fun h => by
    subst h
    have hpw := List.pairwise_iff_getElem.mp rn1
    rcases Nat.lt_or_gt_of_ne (unlink_orig_ne (j := nextJ) (rIdx := rIdx)) with hlt | hgt
    · exact hpw nextOrig rIdx hNextOrigLt hrIdx hlt (by rw [← hnId, hrEq])
    · exact hpw rIdx nextOrig hrIdx hNextOrigLt hgt (by rw [hrEq, hnId])
  have hGPrevAddr : g.prevMeta = (st.groups[pG]'hpG).metaAddr := by
    have h1 : g.prevMeta = Pure.ringPrev ringAddrs rIdx := hGLinks.1
    rw [h1]; unfold Pure.ringPrev
    simp only [hRAne, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
    have hmod : (rIdx + ringAddrs.length - 1) % ringAddrs.length = prevOrig := by
      rw [hRALen]; exact unlink_prev_mod hLen2' hrIdx'
    rw [hmod, List.getElem?_eq_getElem (hRALen.symm ▸ hPrevOrigLt)]
    simp [ringAddrs, ← hpId, find_group_eq_of_nodup vrf.hgid_nd hpG]
  have hGNextAddr : g.nextMeta = (st.groups[nG]'hnG).metaAddr := by
    have h2 : g.nextMeta = Pure.ringNext ringAddrs rIdx := hGLinks.2
    rw [h2]; unfold Pure.ringNext
    simp only [hRAne, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
    have hmod : (rIdx + 1) % ringAddrs.length = nextOrig := by
      rw [hRALen]; exact unlink_next_mod hLen2' hrIdx'
    rw [hmod, List.getElem?_eq_getElem (hRALen.symm ▸ hNextOrigLt)]
    simp [ringAddrs, ← hnId, find_group_eq_of_nodup vrf.hgid_nd hnG]
  have hPLinks := rn4 prevOrig hPrevOrigLt pG hpG hpId
  have hNLinks := rn4 nextOrig hNextOrigLt nG hnG hnId
  have hPNextAddr : (st.groups[pG]'hpG).nextMeta = g.metaAddr := by
    have h2 : (st.groups[pG]'hpG).nextMeta = Pure.ringNext ringAddrs prevOrig := hPLinks.2
    rw [h2]; unfold Pure.ringNext
    simp only [hRAne, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
    have hmod : (prevOrig + 1) % ringAddrs.length = rIdx := by
      rw [hRALen]; exact unlink_prevOrig_succ_mod hLen2' hrIdx'
    rw [hmod, List.getElem?_eq_getElem hrIdxRA]
    have hfindG : st.groups.find? (fun x => x.groupId == ring[rIdx]'hrIdx') = some g := by
      rw [hrEq]; exact find_group_eq_of_nodup vrf.hgid_nd hvac.1
    simp [ringAddrs, hfindG]
  have hNPrevAddr : (st.groups[nG]'hnG).prevMeta = g.metaAddr := by
    have h1 : (st.groups[nG]'hnG).prevMeta = Pure.ringPrev ringAddrs nextOrig := hNLinks.1
    rw [h1]; unfold Pure.ringPrev
    simp only [hRAne, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
    have hmod : (nextOrig + ringAddrs.length - 1) % ringAddrs.length = rIdx := by
      rw [hRALen]; exact unlink_nextOrig_pred_mod hLen2' hrIdx'
    rw [hmod, List.getElem?_eq_getElem hrIdxRA]
    have hfindG : st.groups.find? (fun x => x.groupId == ring[rIdx]'hrIdx') = some g := by
      rw [hrEq]; exact find_group_eq_of_nodup vrf.hgid_nd hvac.1
    simp [ringAddrs, hfindG]
  have hGsLen : gs'.length = st.groups.length - 1 := Pure.eraseAt_length hvac.1
  let pPos' := if pG < gPos then pG else pG - 1
  let nPos' := if nG < gPos then nG else nG - 1
  have hpPos' : pPos' < gs'.length := hGsLen.symm ▸ unlink_erase_pos_lt hpG hvac.1 hpNeG
  have hnPos' : nPos' < gs'.length := hGsLen.symm ▸ unlink_erase_pos_lt hnG hvac.1 hnNeG
  have hpEq' : gs'[pPos']'hpPos' = st.groups[pG]'hpG := by
    by_cases hlt : pG < gPos
    · simp only [pPos', hlt, ↓reduceIte]
      exact Pure.getElem_eraseAt_lt st.groups hpG hvac.1 hlt (by simpa [pPos', hlt] using hpPos')
    · simp only [pPos', hlt, ↓reduceIte]
      have hgt : gPos < pG := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hpNeG.symm
      exact Pure.getElem_eraseAt_gt st.groups hpG hvac.1 hgt (by simpa [pPos', hlt] using hpPos')
  have hnEq' : gs'[nPos']'hnPos' = st.groups[nG]'hnG := by
    by_cases hlt : nG < gPos
    · simp only [nPos', hlt, ↓reduceIte]
      exact Pure.getElem_eraseAt_lt st.groups hnG hvac.1 hlt (by simpa [nPos', hlt] using hnPos')
    · simp only [nPos', hlt, ↓reduceIte]
      have hgt : gPos < nG := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hnNeG.symm
      exact Pure.getElem_eraseAt_gt st.groups hnG hvac.1 hgt (by simpa [nPos', hlt] using hnPos')
  have hDeqAt : ∀ (k : Nat) (hk : k < gs'.length),
      k ≠ pPos' → k ≠ nPos' →
      Pure.dequeueGroupMap g.groupId restAddrs rest (gs'[k]'hk) = gs'[k]'hk := by
    intro k hk hkp hkn
    have hk' : k < st.groups.length - 1 := hGsLen ▸ hk
    let origG := if k < gPos then k else k + 1
    have horigG : origG < st.groups.length := unlink_orig_lt hk'
    have hgkEq : gs'[k]'hk = st.groups[origG]'horigG := by
      by_cases hklt : k < gPos
      · simp only [origG, hklt, ↓reduceIte]
        exact Pure.getElem_eraseAt_lt st.groups (Nat.lt_trans hklt hvac.1) hvac.1 hklt hk
      · simp only [origG, hklt, ↓reduceIte]
        have hgt : gPos < k + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt hklt)
        exact Pure.getElem_eraseAt_gt st.groups (p := k + 1) (by simpa [origG, hklt] using horigG) hvac.1 hgt (by simpa using hk)
    rw [hgkEq]
    have hneGid : (st.groups[origG]'horigG).groupId ≠ g.groupId := fun h => by
      have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
      rcases Nat.lt_or_gt_of_ne (unlink_orig_ne (j := k) (rIdx := gPos)) with hlt | hgt
      · exact hpw origG gPos (by simp [horigG]) (by simp [hvac.1]) hlt (by simpa [g] using h)
      · exact hpw gPos origG (by simp [hvac.1]) (by simp [horigG]) hgt (by simpa [g] using h.symm)
    unfold Pure.dequeueGroupMap
    rw [beq_false_of_ne hneGid]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hIdx : rest.idxOf? (st.groups[origG]'horigG).groupId with
    | none => rfl
    | some j =>
      have hjLt : j < rest.length := (List.idxOf?_eq_some_iff.mp hIdx).1
      have hjLt' : j < ring.length - 1 := hRestLen ▸ hjLt
      have hjRA : j < ringAddrs.length - 1 := hRALen.symm ▸ hjLt'
      have hjEq : rest[j]'hjLt = (st.groups[origG]'horigG).groupId := (List.idxOf?_eq_some_iff.mp hIdx).2.1
      have hjNeP : j ≠ prevJ := fun h => by
        subst h; apply hkp
        have hid : (st.groups[origG]'horigG).groupId = (st.groups[pG]'hpG).groupId := by
          rw [← hjEq, hRestPrev, hpId]
        have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
        have heqO : origG = pG := Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hpw origG pG (by simp [horigG]) (by simp [hpG]) hlt (by simp [hid])
          · exact hpw pG origG (by simp [hpG]) (by simp [horigG]) hgt (by simp [hid])
        exact unlink_orig_eq_pos heqO
      have hjNeN : j ≠ nextJ := fun h => by
        subst h; apply hkn
        have hid : (st.groups[origG]'horigG).groupId = (st.groups[nG]'hnG).groupId := by
          rw [← hjEq, hRestNext, hnId]
        have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
        have heqO : origG = nG := Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hpw origG nG (by simp [horigG]) (by simp [hnG]) hlt (by simp [hid])
          · exact hpw nG origG (by simp [hnG]) (by simp [horigG]) hgt (by simp [hid])
        exact unlink_orig_eq_pos heqO
      let oR := if j < rIdx then j else j + 1
      have hoRLt : oR < ring.length := unlink_orig_lt hjLt'
      have hRingJ : ring[oR]'hoRLt = (st.groups[origG]'horigG).groupId := by
        rw [← hjEq]
        by_cases hjlt : j < rIdx
        · simp only [oR, hjlt, ↓reduceIte]
          exact (Pure.getElem_eraseAt_lt ring (Nat.lt_trans hjlt hrIdx') hrIdx hjlt hjLt).symm
        · simp only [oR, hjlt, ↓reduceIte]
          have hgt : rIdx < j + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt hjlt)
          exact (Pure.getElem_eraseAt_gt ring (p := j + 1) (by simpa [oR, hjlt] using hoRLt) hrIdx hgt (by simpa using hjLt)).symm
      have hLinks := rn4 oR hoRLt origG horigG hRingJ.symm
      simp only [hRestAddrsEq]
      rw [ringPrev_eraseAt_eq ringAddrs rIdx j hRALen2 hrIdxRA hjRA,
          ringNext_eraseAt_eq ringAddrs rIdx j hRALen2 hrIdxRA hjRA]
      simp only [hRALen]
      have hneN' : j ≠ (if rIdx + 1 = ring.length then 0 else rIdx) := hjNeN
      have hneP' : j ≠ (if rIdx = 0 then ring.length - 2 else rIdx - 1) := hjNeP
      simp only [hneN', hneP', ↓reduceIte]
      have h1 : (st.groups[origG]'horigG).prevMeta = Pure.ringPrev ringAddrs oR := hLinks.1
      have h2 : (st.groups[origG]'horigG).nextMeta = Pure.ringNext ringAddrs oR := hLinks.2
      have hoEq : (if j < rIdx then j else j + 1) = oR := rfl
      rw [hoEq, ← h1, ← h2]
  by_cases hSame : pPos' = nPos'
  · -- 2-element ring (`pG = nG`, `prevJ = nextJ = 0`)
    have hPGeqNG : pG = nG := unlink_pos_eq_inj hpNeG hnNeG hSame
    have hPeqN : prevJ = nextJ := by
      have hid : rest[prevJ]'hPrevJLt = rest[nextJ]'hNextJLt := by
        rw [hRestPrev, hRestNext, ← hpId, ← hnId]
        cases hPGeqNG; rfl
      have hpw := List.pairwise_iff_getElem.mp hRestNd
      exact Classical.byContradiction fun hne => by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hpw prevJ nextJ hPrevJLt hNextJLt hlt hid
        · exact hpw nextJ prevJ hNextJLt hPrevJLt hgt hid.symm
    have hDeqP : Pure.dequeueGroupMap g.groupId restAddrs rest (st.groups[pG]'hpG) =
        { (st.groups[pG]'hpG) with prevMeta := g.prevMeta, nextMeta := g.nextMeta } := by
      have hneId : (st.groups[pG]'hpG).groupId ≠ g.groupId := fun h => by
        have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
        rcases Nat.lt_or_gt_of_ne hpNeG with hlt | hgt
        · exact hpw pG gPos (by simp [hpG]) (by simp [hgPos']) hlt (by simpa [g] using h)
        · exact hpw gPos pG (by simp [hgPos']) (by simp [hpG]) hgt (by simpa [g] using h.symm)
      unfold Pure.dequeueGroupMap; rw [beq_false_of_ne hneId]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hIdxP : rest.idxOf? (st.groups[pG]'hpG).groupId = some prevJ := by
        have heq : rest[prevJ]'hPrevJLt = (st.groups[pG]'hpG).groupId := by rw [hRestPrev, hpId]
        rw [← heq]; exact idxOf?_of_nodup hRestNd hPrevJLt
      simp only [hIdxP, hRestAddrsEq]
      rw [ringPrev_eraseAt_eq ringAddrs rIdx prevJ hRALen2 hrIdxRA hPrevJRA,
          ringNext_eraseAt_eq ringAddrs rIdx prevJ hRALen2 hrIdxRA hPrevJRA]
      simp only [hRALen]
      have h1 : g.prevMeta = Pure.ringPrev ringAddrs rIdx := hGLinks.1
      have h2 : g.nextMeta = Pure.ringNext ringAddrs rIdx := hGLinks.2
      dsimp only [prevJ] at hPeqN ⊢
      dsimp only [nextJ] at hPeqN
      simp only [hPeqN, ↓reduceIte]
      rw [← h1, ← h2]
    have hEx1 := sepList_extract MetaSlot gs' pPos' hpPos'
    obtain ⟨Fp, hMpO, hMpC⟩ := metaSlot_focus_links (st.groups[pG]'hpG)
    have hSetEq : gs'.set pPos' { (st.groups[pG]'hpG) with prevMeta := g.prevMeta, nextMeta := g.nextMeta } =
        gs'.map (Pure.dequeueGroupMap g.groupId restAddrs rest) := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      rw [List.getElem_map]
      by_cases hkp : k = pPos'
      · subst k; rw [List.getElem_set_self, hpEq', hDeqP]
      · rw [List.getElem_set_ne (Ne.symm hkp), hDeqAt k (by simpa using hk1) hkp (hSame ▸ hkp)]
    have hSetSep : sepList MetaSlot (gs'.set pPos' { (st.groups[pG]'hpG) with prevMeta := g.prevMeta, nextMeta := g.nextMeta }) =
        (MetaSlot { (st.groups[pG]'hpG) with prevMeta := g.prevMeta, nextMeta := g.nextMeta } ∗
         sepList MetaSlot (gs'.take pPos' ++ gs'.drop (pPos' + 1))) := by
      have := sepList_extract MetaSlot (gs'.set pPos' { (st.groups[pG]'hpG) with prevMeta := g.prevMeta, nextMeta := g.nextMeta })
        pPos' (by simp [hpPos'])
      simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
    refine ⟨Fp ∗ sepList MetaSlot (gs'.take pPos' ++ gs'.drop (pPos' + 1)), ?_, ?_⟩
    · rw [hEx1, hpEq', hMpO, hPNextAddr, hGPrevAddr, hGNextAddr]
      have hNp : (st.groups[pG]'hpG).prevMeta = g.metaAddr := by
        simpa [hPGeqNG] using hNPrevAddr
      rw [hNp]; simp only [hPGeqNG]; sep_perm
    · rw [← hSetEq, hSetSep, ← hMpC, hGPrevAddr, hGNextAddr]
      simp only [hPGeqNG]; sep_perm
  · -- ≥3-element ring (`pPos' ≠ nPos'`)
    have hPneN : prevJ ≠ nextJ := fun h => hSame (by
      have hid : (st.groups[pG]'hpG).groupId = (st.groups[nG]'hnG).groupId := by
        rw [hpId, hnId, ← hRestPrev, ← hRestNext]; simp [h]
      have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
      have heqG : pG = nG := Classical.byContradiction fun hne => by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hpw pG nG (by simp [hpG]) (by simp [hnG]) hlt (by simp [hid])
        · exact hpw nG pG (by simp [hnG]) (by simp [hpG]) hgt (by simp [hid])
      dsimp only [pPos', nPos']; rw [heqG])
    have hDeqP : Pure.dequeueGroupMap g.groupId restAddrs rest (st.groups[pG]'hpG) =
        { (st.groups[pG]'hpG) with nextMeta := g.nextMeta } := by
      have hneId : (st.groups[pG]'hpG).groupId ≠ g.groupId := fun h => hpNeG (by
        have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
        exact Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hpw pG gPos (by simp [hpG]) (by simp [hvac.1]) hlt (by simpa [g] using h)
          · exact hpw gPos pG (by simp [hvac.1]) (by simp [hpG]) hgt (by simpa [g] using h.symm))
      unfold Pure.dequeueGroupMap; rw [beq_false_of_ne hneId]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hIdxP : rest.idxOf? (st.groups[pG]'hpG).groupId = some prevJ := by
        have heq : rest[prevJ]'hPrevJLt = (st.groups[pG]'hpG).groupId := by rw [hRestPrev, hpId]
        rw [← heq]; exact idxOf?_of_nodup hRestNd hPrevJLt
      simp only [hIdxP, hRestAddrsEq]
      rw [ringPrev_eraseAt_eq ringAddrs rIdx prevJ hRALen2 hrIdxRA hPrevJRA,
          ringNext_eraseAt_eq ringAddrs rIdx prevJ hRALen2 hrIdxRA hPrevJRA]
      simp only [hRALen]
      have hneN' : (if rIdx = 0 then ring.length - 2 else rIdx - 1) ≠ (if rIdx + 1 = ring.length then 0 else rIdx) := hPneN
      dsimp only [prevJ]
      simp only [hneN', ↓reduceIte]
      have h1 : (st.groups[pG]'hpG).prevMeta = Pure.ringPrev ringAddrs prevOrig := hPLinks.1
      have h2 : g.nextMeta = Pure.ringNext ringAddrs rIdx := hGLinks.2
      have hpo : (if (if rIdx = 0 then ring.length - 2 else rIdx - 1) < rIdx
          then (if rIdx = 0 then ring.length - 2 else rIdx - 1)
          else (if rIdx = 0 then ring.length - 2 else rIdx - 1) + 1) = prevOrig := rfl
      rw [hpo, ← h1, ← h2]
    have hDeqN : Pure.dequeueGroupMap g.groupId restAddrs rest (st.groups[nG]'hnG) =
        { (st.groups[nG]'hnG) with prevMeta := g.prevMeta } := by
      have hneId : (st.groups[nG]'hnG).groupId ≠ g.groupId := fun h => hnNeG (by
        have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
        exact Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hpw nG gPos (by simp [hnG]) (by simp [hvac.1]) hlt (by simpa [g] using h)
          · exact hpw gPos nG (by simp [hvac.1]) (by simp [hnG]) hgt (by simpa [g] using h.symm))
      unfold Pure.dequeueGroupMap; rw [beq_false_of_ne hneId]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hIdxN : rest.idxOf? (st.groups[nG]'hnG).groupId = some nextJ := by
        have heq : rest[nextJ]'hNextJLt = (st.groups[nG]'hnG).groupId := by rw [hRestNext, hnId]
        rw [← heq]; exact idxOf?_of_nodup hRestNd hNextJLt
      simp only [hIdxN, hRestAddrsEq]
      rw [ringPrev_eraseAt_eq ringAddrs rIdx nextJ hRALen2 hrIdxRA hNextJRA,
          ringNext_eraseAt_eq ringAddrs rIdx nextJ hRALen2 hrIdxRA hNextJRA]
      simp only [hRALen]
      have hneP' : (if rIdx + 1 = ring.length then 0 else rIdx) ≠ (if rIdx = 0 then ring.length - 2 else rIdx - 1) := Ne.symm hPneN
      dsimp only [nextJ]
      simp only [hneP', ↓reduceIte]
      have h1 : g.prevMeta = Pure.ringPrev ringAddrs rIdx := hGLinks.1
      have h2 : (st.groups[nG]'hnG).nextMeta = Pure.ringNext ringAddrs nextOrig := hNLinks.2
      have hno : (if (if rIdx + 1 = ring.length then 0 else rIdx) < rIdx
          then (if rIdx + 1 = ring.length then 0 else rIdx)
          else (if rIdx + 1 = ring.length then 0 else rIdx) + 1) = nextOrig := rfl
      rw [hno, ← h1, ← h2]
    obtain ⟨F2, hEx2, hCl2⟩ := sepList_extract_two MetaSlot gs' pPos' nPos' hpPos' hnPos' hSame
    rw [hpEq', hnEq'] at hEx2
    obtain ⟨Fp, hMpO, hMpC⟩ := metaSlot_focus_links (st.groups[pG]'hpG)
    obtain ⟨Fn, hMnO, hMnC⟩ := metaSlot_focus_links (st.groups[nG]'hnG)
    have hSetEq : ((gs'.set pPos' { (st.groups[pG]'hpG) with nextMeta := g.nextMeta }).set
        nPos' { (st.groups[nG]'hnG) with prevMeta := g.prevMeta }) =
        gs'.map (Pure.dequeueGroupMap g.groupId restAddrs rest) := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      rw [List.getElem_map]
      by_cases hkn : k = nPos'
      · subst k; rw [List.getElem_set_self, hnEq', hDeqN]
      · rw [List.getElem_set_ne (Ne.symm hkn)]
        by_cases hkp : k = pPos'
        · subst k; rw [List.getElem_set_self, hpEq', hDeqP]
        · rw [List.getElem_set_ne (Ne.symm hkp), hDeqAt k (by simpa using hk1) hkp hkn]
    refine ⟨X86.ptsTo (st.groups[pG]'hpG).metaAddr .full (AsmCore.leBytes64 (st.groups[pG]'hpG).prevMeta) ∗
            X86.ptsTo ((st.groups[nG]'hnG).metaAddr + 8#64) .full (AsmCore.leBytes64 (st.groups[nG]'hnG).nextMeta) ∗
            Fp ∗ Fn ∗ F2, ?_, ?_⟩
    · rw [hEx2, hMpO, hMnO, hPNextAddr, hNPrevAddr, hGPrevAddr, hGNextAddr]; sep_perm
    · rw [← hSetEq, ← hCl2, ← hMpC, ← hMnC, hGPrevAddr, hGNextAddr]; sep_perm

end VerifiedLibraries.MallocngX86.NontrivialFree
